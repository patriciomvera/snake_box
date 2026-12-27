import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2613013 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10469859356) (lf 57349) (lf 57349)) (lf 1417261) (lf 1679555) (lf 1071984270166769830)) (node (node (lf 86321394720901) (lf 14362894422) (lf 86321394720901) (lf 86321394720901)) (lf 11289668610479358230546) (lf 6107603027) (lf 130857454665904)) (node (lf 954862087049461892) (lf 35738222026805) (lf 14832853147) (lf 1139548160517701820)) (node (lf 29140078370853) (lf 106115557171377) (lf 105785658228184424664186958) (lf 3293509))) (node (node (node (lf 2483200005) (lf 1925155) (lf 2483200005) (lf 2483200005)) (lf 15906218125) (lf 7315496973) (lf 16712016041)) (node (node (lf 44531361898505) (lf 14362001480) (lf 44531361898505) (lf 44531361898505)) (lf 103916265447573) (lf 46734747664404) (lf 1859795)) (node (lf 1476558856) (lf 95509714816837451367415836) (lf 68725987057741) (lf 3187075)) (node (lf 56628003282983) (lf 1859779) (lf 6510329936) (lf 3277149))) (node (node (node (lf 2617319431) (lf 138549740404776) (lf 2617319431) (lf 2617319431)) (lf 16040452263) (lf 7449731143) (lf 16980484269)) (node (node (lf 10403094675) (lf 123159664394326) (lf 10403094675) (lf 10403094675)) (lf 104465954128038) (lf 51682885648406) (lf 136905574121656)) (node (lf 88521223397525) (lf 139100905906333) (lf 123709890928845) (lf 3244315)) (node (lf 57727112241161) (lf 56629748359175) (lf 13060772241828601151522) (lf 3187075))) (node (node (node (lf 1140924423) (lf 13087801408) (lf 1140924423) (lf 1140924423)) (lf 106114751783057) (lf 53331750395977) (lf 17114718383)) (node (node (lf 3556941829) (lf 138553901154406) (lf 3556941829) (lf 3556941829)) (lf 1531963) (lf 136903762043093) (lf 16846119099)) (node (lf 51678791516174) (lf 17114341567) (lf 53332690034775) (lf 3260715)) (node (lf 8560081976655523119240) (lf 44535120437257) (lf 61029942616135) (lf 9664552976)))) (node (node (node (node (lf 9518817198302440767492) (lf 139648446742556) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315267629) (lf 1794255) (lf 66527500754985)) (node (node (lf 112710479093893) (lf 15436636262) (lf 112710479093893) (lf 112710479093893)) (lf 1532083) (lf 102157552558725185994768402) (lf 1007667)) (node (lf 5838659603) (lf 68723570860061) (lf 14698569883) (lf 69827176546398)) (node (lf 99517413531813) (lf 869299194305118368) (lf 140202833862871) (lf 3293511))) (node (node (node (lf 10000343173) (lf 98967321215016) (lf 10000343173) (lf 10000343173)) (lf 4228259887) (lf 14832738501) (lf 876643)) (node (node (lf 7674566190327676371080) (lf 1925192) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 9002857885867424759972) (lf 121510599237829) (lf 16980582645)) (node (lf 10404369013426366930962) (lf 103916399665309) (lf 51132995575837) (lf 3260675)) (node (lf 11745435815) (lf 11953832472922519257092) (lf 123710025179297) (lf 3342687))) (node (node (node (lf 4765048839) (lf 13087703092) (lf 4765048839) (lf 4765048839)) (lf 1450033) (lf 16040730831) (lf 15906480301)) (node (node (lf 12013723795) (lf 136353804124246) (lf 12013723795) (lf 12013723795)) (lf 104465551376534) (lf 119311441748119) (lf 2056315)) (node (lf 121506572230797) (lf 1564735) (lf 123709890863261) (lf 3227941)) (node (lf 468400752277372964) (lf 98531217821735768159698950) (lf 15235326117) (lf 85771570872336))) (node (node (node (lf 1140924421) (lf 123158187999296) (lf 1140924421) (lf 1140924421)) (lf 97318390276241) (lf 12396576851988690042896) (lf 131407143362735)) (node (node (lf 46732801122309) (lf 16912449643) (lf 46732801122309) (lf 46732801122309)) (lf 4228341811) (lf 136354006221012) (lf 68727664902236)) (node (lf 106113677893777) (lf 1144019871287689390) (lf 69825498701911) (lf 3211569)) (node (lf 385069) (lf 468414498119122952) (lf 495453140528414790) (lf 139647641436176)))) (node (node (node (node (lf 1204359) (lf 548899) (lf 1204359) (lf 1204359)) (lf 11879686309) (lf 1053962173398220994) (lf 16712016103)) (node (node (lf 918828892453707908) (lf 1925315) (lf 918828892453707908) (lf 918828892453707908)) (lf 33538661834773) (lf 14698602707) (lf 67076786634802)) (node (lf 5838659603) (lf 35738221912093) (lf 53332555817045) (lf 140204578824415)) (node (lf 12148088997) (lf 1597507) (lf 1008928926708973774) (lf 3244363))) (node (node (node (lf 11074117765) (lf 11274879016) (lf 11074117765) (lf 11074117765)) (lf 7449468967) (lf 15906480269) (lf 1925347)) (node (node (lf 7674638256168252833928) (lf 117661971955796) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 9002857885867424645268) (lf 8117540287063797563540) (lf 2072821)) (node (lf 102265051635858) (lf 106115557138589) (lf 105181121531399715726917660) (lf 3178761)) (node (lf 15503532199) (lf 13758931077) (lf 123709622460577) (lf 3309933))) (node (node (node (lf 13355786375) (lf 123157382692916) (lf 13355786375) (lf 13355786375)) (lf 35737416605737) (lf 16040845519) (lf 69826438291503)) (node (node (lf 1220629) (lf 15033262176) (lf 1220629) (lf 1220629)) (lf 12953526441) (lf 118211661586583) (lf 8523833435)) (node (lf 6936696433977169445004) (lf 69823350956079) (lf 139103053717661) (lf 3211559)) (node (lf 97318121824421) (lf 963883583311200390) (lf 15906414757) (lf 105562780467216))) (node (node (node (lf 4899086345) (lf 136352327729216) (lf 4899086345) (lf 4899086345)) (lf 11879686289) (lf 14027448465) (lf 16040960177)) (node (node (lf 117110136283283) (lf 138555109113976) (lf 117110136283283) (lf 117110136283283)) (lf 12685107355) (lf 6376104027) (lf 68726725247036)) (node (lf 105563922071696) (lf 4362584124) (lf 8523620447) (lf 3309875)) (node (lf 876603) (lf 745549) (lf 495452590436827174) (lf 105563585773596)))) (node (node (node (node (lf 1089541) (lf 14362001443) (lf 1089541) (lf 1089541)) (lf 11611185293) (lf 7315529805) (lf 136904835915945)) (node (node (lf 113809185431687) (lf 16913031292) (lf 113809185431687) (lf 113809185431687)) (lf 29140413874196) (lf 1744981) (lf 2007219)) (node (lf 1543675913) (lf 68723570810925) (lf 68725718605853) (lf 140204511576254)) (node (lf 11611185285) (lf 811075) (lf 53332690051153) (lf 3178833))) (node (node (node (lf 13221798021) (lf 126455112319016) (lf 13221798021) (lf 13221798021)) (lf 11879702671) (lf 6376005711) (lf 2072813)) (node (node (lf 3422724115) (lf 15772319828) (lf 3422724115) (lf 3422724115)) (lf 12416508055) (lf 9003002018649834291348) (lf 2007221)) (node (lf 1286173) (lf 139101174472861) (lf 123709890977949) (lf 3178773)) (node (lf 15503515783) (lf 47834058006599) (lf 1013431976714698912) (lf 3285391))) (node (node (node (lf 11208417415) (lf 136351522422836) (lf 11208417415) (lf 11208417415)) (lf 11215841098488869093392) (lf 1712209) (lf 17114718439)) (node (node (lf 46732801122323) (lf 139653010145376) (lf 46732801122323) (lf 46732801122323)) (lf 136902151184565) (lf 972895731106496662) (lf 16980599003)) (node (lf 8117414155484147122316) (lf 11732696719620923932718) (lf 9298167940976811278492) (lf 3326247)) (node (lf 128104984289445) (lf 40136939708425) (lf 1099005867595432100) (lf 116557896908816))) (node (node (node (lf 92918464454791) (lf 1597512) (lf 92918464454791) (lf 92918464454791)) (lf 12953460881) (lf 15101206673) (lf 130857723298000)) (node (lf 117110136283269) (lf 12550824091) (lf 8255168603) (lf 139104127525053)) (node (lf 319523) (lf 106115691421873) (lf 69825364418639) (lf 3277119)) (node (lf 1925293) (lf 876623) (lf 131407143297191) (lf 116558702215196))))) (node (node (node (node (node (lf 155655) (lf 15771861020) (lf 155655) (lf 155655)) (lf 3288703013) (lf 1794253) (lf 1071983720075411622)) (node (node (lf 112709673787525) (lf 15033172035) (lf 112709673787525) (lf 112709673787525)) (lf 1482931) (lf 5704933395) (lf 129757943038128)) (node (lf 954862087519248516) (lf 35738222026781) (lf 14967070931) (lf 9335178535360133824700)) (node (lf 29139809902597) (lf 106115557105825) (lf 123710025195735) (lf 3342661))) (node (node (node (lf 4630683653) (lf 16643981347) (lf 4630683653) (lf 4630683653)) (lf 8707709976289488437388) (lf 14027432133) (lf 1925227)) (node (node (lf 360314359609655304) (lf 15033172040) (lf 360314359609655304) (lf 360314359609655304)) (lf 101716973625493) (lf 50583239688212) (lf 1859763)) (node (lf 180232) (lf 106115557187765) (lf 53332555702301) (lf 3195139)) (node (lf 56627600613383) (lf 1613893) (lf 6510313552) (lf 3293533))) (node (node (node (lf 4764803079) (lf 139649252048936) (lf 4764803079) (lf 4764803079)) (lf 16040583343) (lf 7449862223) (lf 15906480301)) (node (node (lf 12013707411) (lf 126458199326806) (lf 12013707411) (lf 12013707411)) (lf 104465954128022) (lf 47834259308566) (lf 136905573990584)) (node (lf 103914654638235) (lf 7084401006900703232156) (lf 139103322218709) (lf 3293467)) (node (lf 26940786647049) (lf 56630687948871) (lf 1892579) (lf 3219847))) (node (node (node (lf 2751537159) (lf 12885491776) (lf 2751537159) (lf 2751537159)) (lf 12953460911) (lf 44535388905489) (lf 16040714415)) (node (node (lf 5704425477) (lf 139653412798566) (lf 5704425477) (lf 5704425477)) (lf 4228358203) (lf 136904298930391) (lf 9372081034554964132026)) (node (lf 51681207468054) (lf 140200686117039) (lf 69825498701915) (lf 3309867)) (node (lf 8560118005452542083208) (lf 57729259970569) (lf 61029808365639) (lf 15771762704)))) (node (node (node (node (lf 1106053) (lf 11274616867) (lf 1106053) (lf 1106053)) (lf 4094009381) (lf 1925327) (lf 57731273269289)) (node (node (lf 112711552835717) (lf 876611) (lf 112711552835717) (lf 112711552835717)) (lf 1466515) (lf 14430150867) (lf 811091)) (node (lf 188423) (lf 35738221977645) (lf 16846119067) (lf 69827176546366)) (node (lf 95119098552453) (lf 869299194305052832) (lf 140202833862863) (lf 3342663))) (node (node (node (lf 11074084997) (lf 105564391079976) (lf 11074084997) (lf 11074084997)) (lf 3288719375) (lf 15906480325) (lf 1007723)) (node (node (lf 7674638247921714299016) (lf 16643981384) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 9002857885867424759956) (lf 121510599237781) (lf 2040053)) (node (lf 102814874558611) (lf 139100906021045) (lf 68725718556701) (lf 3293443)) (node (lf 96218610196615) (lf 11953868503918561476612) (lf 123710025113761) (lf 3228003))) (node (node (node (lf 9597689991) (lf 12080185396) (lf 9597689991) (lf 9597689991)) (lf 35737416622121) (lf 14966972615) (lf 139104127393965)) (node (node (lf 14161207443) (lf 138552827412566) (lf 14161207443) (lf 14161207443)) (lf 12953526453) (lf 122610110881991) (lf 8523849851)) (node (lf 103914654638229) (lf 4362592315) (lf 139103322218653) (lf 3260709)) (node (lf 468396903785332744) (lf 127008023109831) (lf 15906709701) (lf 9663963152))) (node (node (node (lf 2751537157) (lf 126456722931776) (lf 2751537157) (lf 2751537157)) (lf 11879686313) (lf 12396644407632502292496) (lf 140203773255855)) (node (node (lf 83418980840616371454885892) (lf 16913358972) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 4228341787) (lf 136354476007638) (lf 68727664902204)) (node (lf 123705863938193) (lf 1581121) (lf 6510338135) (lf 3244337)) (node (lf 483373) (lf 468418346611163144) (lf 495453140528414758) (lf 10469269532)))) (node (node (node (node (lf 1597575) (lf 1597475) (lf 1597575) (lf 1597575)) (lf 12685025453) (lf 1679437) (lf 15638257833)) (node (node (lf 1171471) (lf 16643981379) (lf 1171471) (lf 1171471)) (lf 33538661720085) (lf 14430134419) (lf 2056437)) (node (lf 14429642899) (lf 68723839311917) (lf 68725987057755) (lf 140203773386943)) (node (lf 11342749829) (lf 565315) (lf 1144037465621479630) (lf 3260747))) (node (node (node (lf 13221601413) (lf 116559507521576) (lf 13221601413) (lf 13221601413)) (lf 7449600047) (lf 8707854109071898083468) (lf 2056427)) (node (node (lf 1204243) (lf 123159530176596) (lf 1204243) (lf 1204243)) (lf 12416606375) (lf 9003002018649834406036) (lf 16980549845)) (node (lf 119857237680274) (lf 139101174472885) (lf 105181121517887267174711324) (lf 3244303)) (node (lf 127004935774343) (lf 14295801989) (lf 1013431976714764496) (lf 3342701))) (node (node (node (lf 10134610055) (lf 126455917625396) (lf 10134610055) (lf 10134610055)) (lf 26941055115281) (lf 14966972559) (lf 69826438094895)) (node (node (lf 1946329107) (lf 15772418144) (lf 1946329107) (lf 1946329107)) (lf 16711688377) (lf 122609976533143) (lf 8523833403)) (node (lf 8117288054694580748428) (lf 8523358271) (lf 139103053652125) (lf 3227943)) (node (lf 101716168335525) (lf 1035941177349128326) (lf 1099008067021586628) (lf 9664225296))) (node (node (node (lf 40134926016521) (lf 138551351017536) (lf 40134926016521) (lf 40134926016521)) (lf 106114751733905) (lf 15101206733) (lf 16040927441)) (node (node (lf 99516339626117) (lf 139654620758136) (lf 99516339626117) (lf 99516339626117)) (lf 16845873339) (lf 6241869907) (lf 139105067180253)) (node (lf 123156108116112) (lf 35738289143856) (lf 69825364451415) (lf 3178813)) (node (lf 10994736881380318609442) (lf 876621) (lf 131407277777095) (lf 10469531676)))) (node (node (node (node (lf 1409359877) (lf 15033172003) (lf 1409359877) (lf 1409359877)) (lf 15906218149) (lf 6241755205) (lf 2040041)) (node (node (lf 113811198713999) (lf 17046683715) (lf 113811198713999) (lf 113811198713999)) (lf 32988905898004) (lf 51132995510293) (lf 2056419)) (node (lf 1476558856) (lf 68723570810909) (lf 53332555767885) (lf 140203706269886)) (node (lf 12148056197) (lf 1614019) (lf 53332622934096) (lf 3293521))) (node (node (node (lf 1105927) (lf 11275165736) (lf 1105927) (lf 1105927)) (lf 16040468655) (lf 7449747535) (lf 1941709)) (node (node (lf 3422740499) (lf 136353669906516) (lf 3422740499) (lf 3422740499)) (lf 12819259559) (lf 1761367) (lf 16443416757)) (node (lf 33537050976269) (lf 103915996946589) (lf 139103053766869) (lf 3227925)) (node (lf 1035923583082487942) (lf 56630151028807) (lf 1013431976446263456) (lf 3309935))) (node (node (node (lf 13355901063) (lf 138550545711156) (lf 13355901063) (lf 13355901063)) (lf 11215908654132681342992) (lf 53331750412361) (lf 16040911055)) (node (node (lf 1946329093) (lf 15435915366) (lf 1946329093) (lf 1946329093)) (lf 136901614280873) (lf 999917878962077846) (lf 16980598971)) (node (lf 8117414157133615890572) (lf 12953575611) (lf 9298154428528259072156) (lf 3162411)) (node (lf 101716168319113) (lf 57729796874311) (lf 1099008066618687652) (lf 117657408552976))) (node (node (node (lf 92918464454789) (lf 14227767363) (lf 92918464454789) (lf 92918464454789)) (lf 1466419) (lf 1008921229322190992) (lf 130857723297968)) (node (lf 810733704834072708) (lf 16845856923) (lf 14967087323) (lf 1139548161054703836)) (node (lf 417827) (lf 106115691421857) (lf 6376054863) (lf 3350935)) (node (lf 1532079) (lf 876635) (lf 1071984270166999238) (lf 117658213859356))))) (node (node (node (node (node (lf 548871) (lf 136349911810076) (lf 548871) (lf 548871)) (lf 4094042157) (lf 1925325) (lf 1908841)) (node (node (lf 95118293082253) (lf 15033983072) (lf 95118293082253) (lf 95118293082253)) (lf 12550840499) (lf 6107619411) (lf 1007715)) (node (lf 1237015) (lf 68723839311931) (lf 16846151899) (lf 1139544861982818492)) (node (lf 10773096719422698307588) (lf 7121298999747529801888) (lf 140202833862875) (lf 3227975))) (node (node (node (lf 4630814725) (lf 16912449571) (lf 4630814725) (lf 4630814725)) (lf 1433647) (lf 14832771277) (lf 893035)) (node (node (lf 114909770817677) (lf 15435874376) (lf 114909770817677) (lf 114909770817677)) (lf 103915996881045) (lf 119311307530437) (lf 1728691)) (node (lf 163848) (lf 106115557187741) (lf 68725987057693) (lf 3227907)) (node (lf 10846892702916925472774) (lf 46734412161093) (lf 123710025212121) (lf 3342685))) (node (node (node (lf 2617434119) (lf 105565196386356) (lf 2617434119) (lf 2617434119)) (lf 16040452239) (lf 14027448519) (lf 16980484301)) (node (node (lf 14161191059) (lf 14362173526) (lf 14161191059) (lf 14161191059)) (lf 101167016493206) (lf 51682885550102) (lf 1121530463204868280)) (node (lf 86322065875085) (lf 9298023808194401632412) (lf 123709890928797) (lf 3178789)) (node (lf 57727649128457) (lf 56630687883271) (lf 15638225093) (lf 3309947))) (node (node (node (lf 4899020807) (lf 116561118134336) (lf 4899020807) (lf 4899020807)) (lf 11879702673) (lf 53331750395921) (lf 140203773452495)) (node (node (lf 5704687637) (lf 16643981419) (lf 5704687637) (lf 5704687637)) (lf 4094124083) (lf 136904298930389) (lf 2072701)) (node (lf 51681207468046) (lf 17114325179) (lf 6510338139) (lf 3326251)) (node (lf 8560118009301034123400) (lf 57729796874249) (lf 56631493189671) (lf 136349106503696)))) (node (node (node (node (lf 1204357) (lf 12080021539) (lf 1204357) (lf 1204357)) (lf 7315234853) (lf 1794243) (lf 66527500509225)) (node (node (lf 112711552966797) (lf 1925187) (lf 112711552966797) (lf 112711552966797)) (lf 12550824083) (lf 14698586323) (lf 811059)) (node (lf 712727) (lf 35738221977629) (lf 9224371956933029675162) (lf 69827176415294)) (node (lf 11611218085) (lf 869299194036617376) (lf 140202699612375) (lf 3162443))) (node (node (node (lf 13221568645) (lf 11274838056) (lf 13221568645) (lf 13221568645)) (lf 7449485359) (lf 13758931085) (lf 1941739)) (node (node (lf 7674638256168252850316) (lf 16912449608) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 9002839869819446395028) (lf 121510330671253) (lf 16712114389)) (node (lf 120407060603027) (lf 139100906021021) (lf 68725718491165) (lf 3326211)) (node (lf 127005338443943) (lf 14295867589) (lf 123709890961617) (lf 3178861))) (node (node (node (lf 10134560903) (lf 116560312827956) (lf 10134560903) (lf 10134560903)) (lf 26941189333009) (lf 16040714439) (lf 1957999)) (node (node (lf 14161240211) (lf 139652339056726) (lf 14161240211) (lf 14161240211)) (lf 12416622761) (lf 122610110881943) (lf 8389615707)) (node (lf 121508719763613) (lf 69823350956091) (lf 139103053717709) (lf 3309861)) (node (lf 468400752277372936) (lf 118211393151111) (lf 16443580581) (lf 92368640737296))) (node (node (node (lf 4899020805) (lf 12885778496) (lf 4899020805) (lf 4899020805)) (lf 106114751766673) (lf 15101206735) (lf 9372022478413690945710)) (node (node (lf 99516339626131) (lf 17046683755) (lf 99516339626131) (lf 99516339626131)) (lf 4501284810151336230938) (lf 136354476007636) (lf 68727664771132)) (node (lf 123708011454621) (lf 35738356260913) (lf 69825498701903) (lf 3227955)) (node (lf 876589) (lf 468418346611146760) (lf 468430992672604198) (lf 92369446043676)))) (node (node (node (node (lf 1597587) (lf 589859) (lf 1597587) (lf 1597587)) (lf 15906250925) (lf 5436448837) (lf 16712016103)) (node (node (lf 9961593105863934074886) (lf 16644595832) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 32988906012708) (lf 14698569875) (lf 2007267)) (node (lf 14429642887) (lf 68723839311901) (lf 53332555816989) (lf 140204511707358)) (node (lf 99517413499013) (lf 581699) (lf 1144036915530088654) (lf 3293515))) (node (node (node (lf 11074183301) (lf 117659019165736) (lf 11074183301) (lf 11074183301)) (lf 11879702695) (lf 1695823) (lf 1941613)) (node (node (lf 1543675923) (lf 126458065109076) (lf 1543675923) (lf 1543675923)) (lf 12819308711) (lf 9002984002601856041108) (lf 16980549813)) (node (lf 119859250954395) (lf 106115557073053) (lf 123709890978005) (lf 3293455)) (node (lf 11745419399) (lf 954875284410613892) (lf 8302034753247350751392) (lf 3211631))) (node (node (node (lf 11208351879) (lf 12080472116) (lf 11208351879) (lf 11208351879)) (lf 35737416605713) (lf 16040714383) (lf 13503516619794991923246)) (node (node (lf 3556941843) (lf 136354475212896) (lf 3556941843) (lf 3556941843)) (lf 16711622825) (lf 999917878962176198) (lf 114248139091603012690067514)) (node (lf 8117414157133615939732) (lf 8523341883) (lf 8265136760400524181660) (lf 3260711)) (node (lf 128104447402149) (lf 1035945575395639430) (lf 1099008067021586596) (lf 13087408144))) (node (node (node (lf 4899282953) (lf 139650862661696) (lf 4899282953) (lf 4899282953)) (lf 12953460905) (lf 123709085556881) (lf 16040927409)) (node (node (lf 117108525670533) (lf 139654889193596) (lf 117108525670533) (lf 117108525670533)) (lf 12819325083) (lf 8255152219) (lf 139105067180221)) (node (lf 123158188531868) (lf 4362584112) (lf 6376087639) (lf 3277117)) (node (lf 1433773) (lf 647235) (lf 128108608413863) (lf 13087506460)))) (node (node (node (node (lf 2483101701) (lf 15435874339) (lf 2483101701) (lf 2483101701)) (lf 12684992653) (lf 7315497029) (lf 1908905)) (node (node (lf 113261375774854) (lf 17047249022) (lf 113261375774854) (lf 113261375774854)) (lf 103915996995749) (lf 50583239802948) (lf 2056403)) (node (lf 1476558856) (lf 68723570745373) (lf 68725987057749) (lf 1148555359906676926)) (node (lf 810742502202318980) (lf 1630403) (lf 53332622934096) (lf 3277139))) (node (node (node (lf 1006706695) (lf 15771959336) (lf 1006706695) (lf 1006706695)) (lf 12819226791) (lf 5436465167) (lf 1941677)) (node (node (lf 5570224147) (lf 138552693194836) (lf 5570224147) (lf 5570224147)) (lf 12819259543) (lf 52232641372183) (lf 2039929)) (node (lf 414364153013288980) (lf 139100905971885) (lf 121510733455517) (lf 3277077)) (node (lf 1384489) (lf 56630687899719) (lf 1013430876934635680) (lf 3342703))) (node (node (node (lf 13356032135) (lf 139650057355316) (lf 13356032135) (lf 13356032135)) (lf 106114751783081) (lf 44535523123217) (lf 16040911023)) (node (node (lf 3557007381) (lf 15772467302) (lf 3557007381) (lf 3557007381)) (lf 136902151184553) (lf 999917328870719638) (lf 17114816731)) (node (lf 6375858199) (lf 140200686117051) (lf 9298167940976408625308) (lf 3195179)) (node (lf 6789194545579406164104) (lf 44535120453641) (lf 1099008067021340836) (lf 123154966773776))) (node (node (node (lf 79174032212100) (lf 14228676692) (lf 79174032212100) (lf 79174032212100)) (lf 3959857203) (lf 1728595) (lf 1071986469257216176)) (node (lf 954848892909928580) (lf 9224227824150620029082) (lf 14832853203) (lf 1139548161054703804)) (node (lf 811043) (lf 106115691389105) (lf 8523604055) (lf 3178821)) (node (lf 1925295) (lf 12175328519692063703106) (lf 1071984270166999206) (lf 123155772080156))))) (node (node (node (node (node (lf 548883) (lf 138548935098396) (lf 548883) (lf 548883)) (lf 3288702989) (lf 1695939) (lf 66527500755017)) (node (node (lf 112710479126669) (lf 15435874371) (lf 112710479126669) (lf 112710479126669)) (lf 12148170899) (lf 5839151123) (lf 1007699)) (node (lf 188435) (lf 68723570860085) (lf 14967070875) (lf 2089087)) (node (lf 10773132750418740527108) (lf 869299194305118384) (lf 123710025162959) (lf 3260743))) (node (node (node (lf 9463472261) (lf 17046683683) (lf 9463472261) (lf 9463472261)) (lf 3288719399) (lf 15906513101) (lf 909419)) (node (node (lf 6493974569610265067656) (lf 876616) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 6936804533563976614036) (lf 117112149942421) (lf 1126034062429536434)) (node (lf 1269787) (lf 139101174472891) (lf 68725718556749) (lf 3252619)) (node (lf 10847144907794593103878) (lf 46734143692805) (lf 123710025212065) (lf 3318163))) (node (node (node (lf 4764917767) (lf 12080144436) (lf 4764917767) (lf 4764917767)) (lf 8781505959783715618958) (lf 14966989007) (lf 16980484269)) (node (node (lf 10403111059) (lf 15772336214) (lf 10403111059) (lf 10403111059)) (lf 104465954029718) (lf 119311441748167) (lf 136904768684216)) (node (lf 103914386186381) (lf 9298010295745849426076) (lf 139103322218701) (lf 3195173)) (node (lf 216195324652584968) (lf 98531217785703672605851654) (lf 15906660549) (lf 3342715))) (node (node (node (lf 40134925950983) (lf 117660629778496) (lf 40134925950983) (lf 40134925950983)) (lf 106114751766697) (lf 53331750363153) (lf 140203773452463)) (node (node (lf 46732801187861) (lf 16644923512) (lf 46732801187861) (lf 46732801187861)) (lf 4094124059) (lf 123159866687700) (lf 68726792364093)) (node (lf 51681207435278) (lf 17114325167) (lf 53332690001999) (lf 3178801)) (node (lf 8560118009301034107016) (lf 468418346611163204) (lf 61029808136231) (lf 138548129792016)))) (node (node (node (node (lf 1597573) (lf 12885426211) (lf 1597573) (lf 1597573)) (lf 7315365933) (lf 1925339) (lf 1908967)) (node (node (lf 918828891648401540) (lf 1597547) (lf 918828891648401540) (lf 918828891648401540)) (lf 1482805) (lf 14295916691) (lf 679987)) (node (lf 5838659591) (lf 68723839311925) (lf 1810525) (lf 69826371108926)) (node (lf 99517145063557) (lf 869298094524989600) (lf 140202699579599) (lf 3195211))) (node (node (node (lf 10000375941) (lf 13087604776) (lf 10000375941) (lf 10000375941)) (lf 4228243495) (lf 15906611405) (lf 1958123)) (node (node (lf 7674638256168252850312) (lf 17046683720) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 9002857884217955877012) (lf 9003002018649834406084) (lf 16712114357)) (node (lf 120409073885339) (lf 106115557138605) (lf 105180088500219139439820828) (lf 3350935)) (node (lf 11342766215) (lf 117111747289221) (lf 123709890961569) (lf 3244397))) (node (node (node (lf 11208302727) (lf 117659824472116) (lf 11208302727) (lf 11208302727)) (lf 35737416622097) (lf 13893165199) (lf 69826438291535)) (node (node (lf 7748434236364146507923) (lf 126458870415456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16711622837) (lf 119311441649815) (lf 8389615675)) (node (lf 103914386137229) (lf 4362592303) (lf 121510330736797) (lf 3326245)) (node (lf 468400752277356552) (lf 127008023044231) (lf 15637979301) (lf 98965710602256))) (node (node (node (lf 2751602697) (lf 15772155968) (lf 2751602697) (lf 2751602697)) (lf 12953460909) (lf 123709085573265) (lf 16040960209)) (node (node (lf 117108525670547) (lf 17047576702) (lf 117108525670547) (lf 117108525670547)) (lf 12819341499) (lf 1794139) (lf 563017030879117372)) (node (lf 123708011454609) (lf 35738289143856) (lf 6510338127) (lf 3277107)) (node (lf 876591) (lf 647245) (lf 495453140528185382) (lf 98966515908636)))) (node (node (node (node (lf 106662426886276) (lf 14227767331) (lf 106662426886276) (lf 106662426886276)) (lf 12684992677) (lf 6241787981) (lf 15638257833)) (node (node (lf 96216999387271) (lf 16912449603) (lf 96216999387271) (lf 96216999387271)) (lf 32988906012692) (lf 8043744303020015894674) (lf 2007251)) (node (lf 117657878806662) (lf 33538661785629) (lf 68725718605909) (lf 140204511707326)) (node (lf 12148121765) (lf 680003) (lf 1843297) (lf 3342667))) (node (node (node (lf 13221666949) (lf 123156577386536) (lf 13221666949) (lf 13221666949)) (lf 12819243183) (lf 5436465223) (lf 1639370194860736556)) (node (node (lf 1812111379) (lf 14227955796) (lf 1812111379) (lf 1812111379)) (lf 12819308695) (lf 9003002017000365523092) (lf 2007253)) (node (lf 119859250946194) (lf 139101174472877) (lf 139103322218715) (lf 3326223)) (node (lf 15503581351) (lf 1630279) (lf 1013431976714764448) (lf 3244399))) (node (node (node (lf 13355835527) (lf 15772057652) (lf 13355835527) (lf 13355835527)) (lf 35737416572945) (lf 8781650092566125265038) (lf 13503584176538449985582)) (node (node (lf 5704425491) (lf 138553498501216) (lf 5704425491) (lf 5704425491)) (lf 106115288703145) (lf 999917878962176150) (lf 17114833147)) (node (lf 8117414157133615939724) (lf 8523341871) (lf 9298167940976811344028) (lf 3309863)) (node (lf 128104984289447) (lf 57729259987013) (lf 1062977070576468132) (lf 9664266256))) (node (node (node (lf 79791760605864921497911300) (lf 589891) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11879653521) (lf 14027432081) (lf 15638077617)) (node (lf 117110136348821) (lf 16845889723) (lf 6376087635) (lf 139105067049149)) (node (lf 303139) (lf 4362567728) (lf 8523604059) (lf 3211583)) (node (lf 1532077) (lf 745551) (lf 127008828350631) (lf 10469572636)))) (node (node (node (node (lf 4630585349) (lf 876579) (lf 4630585349) (lf 4630585349)) (lf 15906349229) (lf 7315628109) (lf 16712016041)) (node (node (lf 1187857) (lf 14227767368) (lf 1187857) (lf 1187857)) (lf 103916265447589) (lf 50583239802900) (lf 2056371)) (node (lf 180244) (lf 95507501207548606221221916) (lf 53332555767837) (lf 3162371)) (node (lf 1368103) (lf 1728707) (lf 6510329948) (lf 3178845))) (node (node (node (lf 1543577607) (lf 136350717116456) (lf 1543577607) (lf 1543577607)) (lf 11745419407) (lf 6375989319) (lf 16980484301)) (node (node (lf 10134659219) (lf 139652204838996) (lf 10134659219) (lf 10134659219)) (lf 12819161239) (lf 51682885648454) (lf 136905574121688)) (node (lf 414364153013239820) (lf 139100905971869) (lf 139103053766813) (lf 3293461)) (node (lf 22542605918217) (lf 47833655336967) (lf 1859683) (lf 3252619))) (node (node (node (lf 1122313) (lf 12885450816) (lf 1122313) (lf 1122313)) (lf 11879702697) (lf 53331750412305) (lf 17114718415)) (node (node (lf 5704491029) (lf 136354877866086) (lf 5704491029) (lf 5704491029)) (lf 1116998273120764072) (lf 123709622509781) (lf 17114816699)) (node (lf 34086605471758) (lf 12953575599) (lf 1826911) (lf 3244331)) (node (lf 8560118009301034123428) (lf 57729259986953) (lf 1892455) (lf 126453501706256))) (node (node (node (lf 92368171745412) (lf 14362001475) (lf 92368171745412) (lf 92368171745412)) (lf 3557187603) (lf 5839167571) (lf 130857723101360)) (node (lf 954862087519248530) (lf 1548349) (lf 16846135515) (lf 1139548161054572732)) (node (lf 1351717) (lf 106115691323553) (lf 8523604047) (lf 3227973)) (node (lf 128655344124076) (lf 1695949) (lf 1044962122311188646) (lf 126454307012636))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12fa36ac62b0da9 0x39408f48f7877a 0xa9c34c82b091f3 0x3cc0ca833b054f) (w 0x23ee14182c28563 0x130247ec6cb0e19 0x8640a848ff88fe 0x1a1c24e4901842e)) (q (w 0xd8c0ff49038dd2 0x1a1c386435d86ba 0x241e216808e920b 0x1c0638286930e01) (w 0xa5a382c56b0989 0x163c26a490981ca 0x10b421481589217 0x175c34a85dc921b))) (q (q (w 0x177635185fc8baf 0x129c487c191055d 0x1a7438a44a78d4a 0x1b6431c86fa9223) (w 0xbc409b49138d66 0x48a0a9c15302b6 0x1a3c260491580e2 0x12e434b84b0922f)) (q (w 0x12e634e84b28963 0x1bea48cc6b30df6 0x2476359891b8dae 0x1bb248fc47f093d) (w 0x37414b49218d96 0x1c1608687049247 0x246a3aac7b90ea9 0x216c42e891b8d52)))) (q (q (q (w 0x18e442d492590b2 0x24a631c88bc924f 0x2472495c6d70dfd 0x21cc43a892d8c72) (w 0x24b4420492f90ca 0x1e3a496c8331086 0x1aa435f49318f86 0x24d635686be9267)) (q (w 0x17fa49bc6390ba5 0x1aa436149398362 0x24f634387089277 0x1b5c37e493f897e) (w 0x250e13381fe9283 0x251635786a910b5 0x1bf24a3c6390e01 0x22ea4a4c6990d3e))) (q (q (w 0x21324a5c6a90d66 0x1e524a6c6b50d66 0x7cc1fe87630f4e 0x18bc33081fe929f) (w 0x254e0d782c492a3 0x1bfa4aac6610cf5 0x1cbc3b249578d66 0x122c259476583e6)) (q (w 0xcfc35a86fe92b3 0x257636d81fe92b7 0x257e2a886b30965 0x5a4b0c21103fd) (w 0x18fc3804895912a 0xaaa4b2c55312c7 0x6a41634967867e 0x25ae1b281fe92d3))))) (q (q (q (q (w 0x1c324b6c47f0941 0x18e433c496f8da2 0x25ce35282c492e3 0x16ca4bac6d90a19) (w 0x1a3c25049778a8e 0x1d8e3b181f292f3 0x25ee35985431255 0x1bea4bec44d0cd9)) (q (w 0x4b4286497f8d32 0x9d41c64981892a 0x4fe292813e9307 0x259e14186b512cd) (w 0x1bb24c2c27503c9 0x174a4c3c5250636 0x19f24c4c423084e 0x1b124c5c4590c76))) (q (q (w 0x1b84353498d8d56 0x264618d8294931f 0x1a9a4c9c68f052d 0x15a425f49958566) (w 0x26662b584be932f 0x1ed24cdc30f0dd9 0x1954498c3fd1262 0x267e1a98374933b)) (q (w 0x1c524d0c2b50e35 0x1efc39249a38dae 0x269e004875f134b 0xeaa4d4c3a30ba5) (w 0xff43c687210efa 0x26b619e81fe9357 0x26b24d7c50f096d 0xd4c47e49ad8656)))) (q (q (q (w 0x244d287909363 0x18d437549a587fa 0xb0c17b86e29367 0xab24dac28b0d4e) (w 0x11fc4cb49b78506 0x26ee2b885a09373 0x2a24dec6450ba9 0x65c15449bf810e)) (q (w 0xcb41a081fe9383 0x270e11f809c865b 0x33a396c72f0e59 0xa24353472f850e) (w 0x12444e3c6e1138b 0x26a64d4849c9393 0x272e390877d0751 0x7fa4e6c3fd0f1a))) (q (q (w 0x157c4d849cf8512 0x274e36586e893a3 0x127a4eac6d90d4d 0x276628f89d781ce) (w 0xa624edc3a30bb1 0x9241bb49dd82fe 0x27861ad838893bf 0x1c5c26582b50d8d)) (q (w 0x26824f1c6930e2a 0x278c35f86c10996 0x1114321841093c7 0x27961ce86810cf6) (w 0x1a4c35f84cb09cd 0x165c15a871b0e2e 0x85433c49e78932 0x1aac36049e98d02)))))) (q (q (q (q (q (w 0x17e42fa89e713d7 0xf4422589a093cf 0xe7445886ad0d82 0x132c38a49a180ba) (w 0x132c34986be93db 0x26824f7c71b0e2e 0x138435f49a193c6 0x1b742c849f18d5a)) (q (w 0x27ce38d87170896 0x1b0436386ad09cd 0x165c25d89f3056a 0x7fa4f9c5f90bea) (w 0x27cc4d049f58dbe 0x26862fc85f513ce 0x213c4f3c30f06ed 0x92416982cf10ce))) (q (q (w 0xe741e884450d02 0x27ce2fa85f900ba 0x1d44fbc10d0245 0x27ee431882b13f3) (w 0x17d422289df0d01 0x212c18783d10bf2 0x20a24fec05d073a 0x92434049ff93f2)) (q (w 0xf4422289ff13ce 0xe7416789fb13fa 0x17e44f982d300ba 0x5624f9c1b10bea) (w 0x26cc33d49fb81a2 0x213418789e70492 0x1b2c2fc85f5059e 0x27f4169886493fb)))) (q (q (q (w 0x17d44f989f1117e 0x41409149f39342 0x27cc2fa89ea93fb 0x280606f87ee93e7) (w 0x1ba2501c4590b45 0x281e2ea8a058c6a 0x1c9639387250011 0x1c9e0bf86ab140d)) (q (w 0xc3c14b829b0d12 0xb4c4f54a098a3a 0x283635585d29417 0x17d45048a0b10e9) (w 0x27cc07289a10bee 0x282e347849e9413 0x5fc2eb4a0f8a3a 0x1c9c14c4a118c6a))) (q (q (w 0x1b2c2fb85f5141e 0x27cc0728a090a3a 0x8f411a83868e4f 0x283e23d86789413) (w 0xe2a505ca0b0531 0x1b02509c23d046a 0x1b8a50ac6af059e 0x215c0ce840303ee)) (q (w 0xacc16783b50d4e 0x18d42ea85d30072 0x285e37286cb0dd2 0x126450b82cf10b9) (w 0x15c42cf4a178a3a 0x139c2638a169433 0x1c9c2cb84990d7e 0x17dc4d089f30362))))) (q (q (q (q (w 0x27ac355839d0bea 0x1bc09147278bea 0xe421183b49343 0x285e248898e93e7) (w 0x18f431d81ff0822 0x10743744a1b8c5a 0x1c843d68636943b 0x19f250fc3fd0f1a)) (q (w 0x273c1614a2188b2 0xaec50d4a23836e 0x18b431e81b71446 0x100c20289b48577) (w 0x175401c8017076a 0xaa215dc2bb141a 0xbdc35349b58506 0x6dc0ff8a230512))) (q (q (w 0x28960d681fe9437 0x7ca513c3490e15 0x65c4da49a7934e 0x26de16789b69453) (w 0xa5a4edc17f13b5 0x266c18780e50d12 0x28ae41588291337 0x28b636f828d0d4d)) (q (w 0x1ba23afc75f03e5 0xfa2517c49f0d0e 0x1e441fe4a3180ea 0x28ce19181fe8f23) (w 0x28d619d832903fd 0x1bb251bc86f0fe2 0x28ee24e8a398d0e 0x1aa436b89ed0d7d)))) (q (q (q (w 0x7fc36d89c493db 0x28f634089e9046a 0x17e42fa89e311e9 0x28fe31c85d493c7) (w 0x27cc5064a418d56 0x23bc5208a3d0c72 0x278c35f89ed098e 0x17e42fa839d0d56)) (q (w 0x6724f1c4990bee 0x1c0414f89ed842e 0x283401c83b50852 0x26520e9c1d30932) (w 0x18b432284110db2 0x1aa4360839d03a6 0x17dc2fa86bf098e 0xa620e9c6a90796))) (q (q (w 0x37c3fb499592f2 0x290601a82aa93e7 0xaaa521c02b00fd 0x39414c4a45842e) (w 0x28060728a00948f 0x1042524c0850445 0xb3c4da49bd937a 0x1d403887cc9497)) (q (w 0x26f636c89bc949b 0x1752527c2cf11f5 0xe8c2504a518c8e 0x2794109870094a7) (w 0x192e3258a3d084a 0xacc35386331379 0x17d436086a9073a 0x26f635483cb0bee))))))) (q (q (q (q (q (q (w 0x26f435484c70d7d 0x1a2438649bd8bea 0x74e0e989bc947b 0x1c86390871f0011) (w 0x216c4dec0e50249 0xaea52ac075059e 0x295436284cf098e 0xe740d888410d56)) (q (w 0x12642fb85f500ba 0x22b44f187070796 0x127a0e9c72703a6 0x272c38f42bb8a3e) (w 0xedc382471f8012 0x167a4e5c1d31196 0xd8438b49e38a3e 0x295e08284c494ab))) (q (q (w 0x167a4fac63313e9 0x5ec5234a598a3a 0x157c2cf4a5b82ee 0x272e39389ca94bb) (w 0xbf252fc3a30939 0x1b5c38b4a618512 0x299627386be94c7 0x74c2fa89cb0d52)) (q (w 0x219a0e9c5970932 0x43408f49cb85a6 0x29a61ce83d094cf 0x492535c4450d01) (w 0x11144b84a6d80da 0x7fa537c39d07a2 0x1b6436d84110c96 0x139c1e584c70d4e)))) (q (q (q (w 0x17d42cb839d1172 0xace15985f70bf2 0x6dc15984e114dd 0x1afc0e985f900ba) (w 0xace35485f50d82 0x2332325c35306e1 0xecc2ec4a6f8ad6 0x29ce39388bc94e3)) (q (w 0x29ca53ac0e10249 0x26ca0e9c2b303a6 0x15ac2d04a73861e 0x29e634486ec94ef) (w 0x9ec14b4a7b852e 0x29fe06a811e94fb 0x4924c3c6cb130d 0xecc2584a8181ba))) (q (q (w 0x1d454088069507 0x2a1e082811e950b 0x12da544c57111f9 0x210a545c29701a2) (w 0x1a9a546c8350ad2 0x20aa547c48f0516 0x27e44204a918362 0x1b0446588ad05aa)) (q (w 0xacc2fa83cb0e4e 0xf42159c1d30d5a 0x74c159839d13e2 0x247a0e9c5f500ba) (w 0xa5a159c0e70a3e 0x122c26b472781ce 0xbec17c86a69527 0xbee2b5859e85f3))))) (q (q (q (q (w 0x296254ac25706ed 0xcbc5194a978ad6 0x2a660cd82ac9467 0x27bc38d844b07a1) (w 0x17d402e839d056a 0x27be2fa89eb0bf2 0x176454dc17f0535 0x18e447a830f14a6)) (q (w 0x22fc07288750cf2 0xf4445f847f088a 0x1afc27184e5119a 0x21744f582d30d56) (w 0xe744f788d9142a 0x17e42fb85f500ba 0x122c25a43d183a6 0x27be18a83768bef))) (q (q (w 0x2a762be83530e19 0x2a7e073852b123d 0x2a8634084270cf5 0x2a8e35684e10d89) (w 0x1312552c0750399 0x17a2553c3bd0afa 0x1b0a554c4c30d16 0x14ac24f4aab89c6)) (q (w 0x1ab427286c2955b 0x2ac630a86c0955f 0x1844559c5c30bfd 0x340058116956b) (w 0x2ae634c82c0956f 0x56255dc58709a9 0x7dc0458137066a 0xa0c5208a4a8117)))) (q (q (q (w 0x12442c184d49483 0x44c24984d89497 0x2afe0898894957b 0x2b061b085890e31) (w 0x2b0e26e85a909b1 0x2b1603a806f0fad 0x2b1e19988eb1465 0x2b26192833503fd)) (q (w 0xb12565c3a30bb5 0x2252566c05b00ba 0xaac4da80bf006a 0x19444a74acf8506) (w 0x1a2c2f64ad18c9e 0x2b562e185fc95a7 0x2b2256bc19f0bd5 0x2b661c6838f06be))) (q (q (w 0x98c0ff8ac913c1 0x16ea4f0cad904de 0x12d256dc46d0b0e 0xd2447e4add8b9e) (w 0x2b86308898c95bf 0xaaa571c2350719 0x143c06886ff0d3e 0x2ac2572c49d0942)) (q (w 0x9bc0ff4ae78d5e 0xe241c7835b06be 0x2bae1de84c495d3 0x7fa576c52b1241) (w 0xd841604aef86b6 0x2bce35c8a2895e3 0x2a4a57ac5af09ad 0x19342fd4af789be)))))) (q (q (q (q (q (w 0x183430488a495f3 0x2bf631a85da95f7 0x23f257fc6390df9 0x183c33d4b018afa) (w 0x258611b89609607 0x23fa582c0510bfd 0x1a8c1544b078afa 0x1a8c1564b098d2a)) (q (w 0x10c40484b0b8d2a 0x1cb63968008961b 0x17fa587c58909b5 0x28ca588c5c30c1e) (w 0x2b8c1604b1384c6 0x6e41624ae386be 0xe341af8a32962b 0x1ae454c4b17871e))) (q (q (w 0x2c6617783689533 0xd124b5c36712d5 0x9041604b1b83f6 0x1b5c1b38717163b) (w 0x23ec11e82c4963f 0x1b6c0ff8b218506 0x2c9631a867e9647 0x2c6647d8b211631)) (q (w 0xab2593c63b0cfd 0x162426b4a45948a 0x2cae17986a69653 0xb02576c31515d9) (w 0x25ac47d4b2d8692 0x2cc63658a9c965f 0x2c661418b190555 0x26b2599c36111f5)))) (q (q (q (w 0x1c5a58fc283163e 0x186c3604b3593ea 0x2ce602c82c0966f 0x7fa59dc5430965) (w 0x2be259ec337064e 0x1ac437e4af9876e 0x7d40fd8346967f 0x2cf411d8a62868f)) (q (w 0x2d0e34f87169683 0x1c2a5a2c5c30bf5 0x19844fa4b478d96 0x1ffa5a4c71b0e32) (w 0x1fda5a5c8e1062a 0x24625a6c8ad062a 0x2c4c5744b4f8c72 0x1a6c2ed4b13962e))) (q (q (w 0x241a5a8c6fb162f 0x1544e149078066 0x1b8e31986e280ab 0xf4a336c62f0cd9) (w 0xe7c24b43d3873a 0xed61cd83b4892f 0x25f21eac39d07a9 0x1abc4db497d8c5e)) (q (w 0x270e1658b32936f 0x69231bc6250c6d 0x5e40d341a582f2 0xa060bd8280834f) (w 0xeaa244c3970911 0xe4c1d443ab8726 0xf261ca83c88753 0x195a1e3c395078d))))) (q (q (q (q (w 0x189c32a46578c4e 0x170631485c08cab 0x61a0c2c1770309 0x1ac4528418782ee) (w 0x29061678a4094a3 0x2a9a538c6b714e1 0x1ac45a84aa7821a 0x27960fc89e49667)) (q (w 0x22a5a8c5250b3d 0x189c568408b8806 0x2b9635a8ae495a3 0x22395c72b0011) (w 0x1ca400447238e46 0x1ca63ad81f28013 0x7ca3adc75d03e5 0x1db414041f38ec2))) (q (q (w 0x1d863b782808ebb 0xff2140c7710501 0x1e3c1fe476d8f1a 0x1dc63c983fc8edf) (w 0xff23c6c79507f9 0x1e7424443fd8f2e 0x17063d585c08913 0x1b523c7c7c70da9)) (q (w 0x1f0439446d58f8a 0x1db63e0876c8e53 0x1c8a3a3c7c30e8d 0x1f0c3ad47238f86) (w 0x1dbe3e1876e8eb7 0x1d2239dc7bf0e75 0x1efc3a947498f7e 0x1dfe3df877e8ea7)))) (q (q (q (w 0x1d723c2c7bf0f09 0x1efc2e0475d8f7e 0x1d2e3dc874a8b83 0x223c3c7b90f0d) (w 0x1ee40f940098f72 0x1dc63dc877083e7 0x1cfa39ac7a70e69 0x1e9c3a1473f8f4e)) (q (w 0x1e063d387808e87 0x1e6a3c4c7a70f11 0x1e9c3d147938f4e 0x1cae3d3872a8f2b) (w 0x1cda3c6c7a70f19 0x1dec3a747378ef6 0x1d663bd87588e9f 0x5a3bdc891002d))) (q (q (w 0xe7c00b4407880e 0xe6e1cd8016873f 0x5a3cbc813002d 0xe4400b479b911e) (w 0xe761ce80168723 0x5a1d0c3a1002d 0x103400b44018802 0x1e764178016881b)) (q (w 0x5a3d1c879002d 0x218400b47a790fa 0x1ee644c80168f57 0x5a3dfc89d002d) (w 0x222400b47c19102 0x1f1644280168f87 0x5a3e3c849002d 0x1fd400b47d58faa)))))))) (q (q (q (q (q (q (q (w 0x5600a8410802f 0x1042007c00f0821 0x1abc52040138026 0x17060be85c08823) (w 0x129a3faca23058d 0x3404544a78d2e 0x204e1bc8b408117 0x20be186830f100d)) (q (w 0x212613f827d134d 0x218614d82970306 0x3c00980151129 0x9ac1a1487991ce) (w 0x1c0437d86830db6 0x21f630e86b10c72 0x220631d84730cf1 0xb0a442c21f0dfd))) (q (q (w 0xc34325488992d6 0x212c1de8852911f 0x121c1df87249123 0x1e3244cc4c1098a) (w 0xab244ec57b0aea 0x1ad41418a23831e 0x2d0623685b29483 0x6c42fe4b538b16)) (q (w 0x2d5630e85c30cb2 0xe325abc5510e01 0x204e59e881306c6 0xe24130826d15dd) (w 0xd7c1c64aef871e 0x2bbc59e826116b3 0x204e409838895df 0x26925adc0350551)))) (q (q (q (w 0x4924d2c4830902 0x25e414b4b5d81be 0x1bfc10a895c92f3 0x1384361495d8e02) (w 0x68c4d34b5f8d5a 0x1b5c38c49a78342 0x9b413081fe96c3 0x25be2b1896e84db)) (q (w 0x4925b1c0ed0f4d 0x15942cf4b6581b6 0x2da62b1859e96cf 0x14445b34b6b8a22) (w 0x35c083811e96db 0x2dc616589b496df 0x1bfa5b9c58d10f1 0x7cc3ba4b758db6))) (q (q (w 0x2439e43218642 0x1dd628a8b688e7b 0x12ca5b4c42d0121 0x34c3954b7781f2) (w 0x4c00a87aa96f3 0x2040584b7b801e 0x3c00987be96fb 0x143c24f4b7f91de)) (q (w 0x2e0e16582c29703 0x48a5c2c3550e19 0x2e260318b878216 0x26ba5c5c0750245) (w 0x4543df49af81a2 0x2e3e28e85a2971b 0x189431586eb11d1 0xc7e3b9831e9723))))) (q (q (q (q (w 0x1ba23b9c3610e39 0x1b3c3764b938c56 0x2afa5cbc309172b 0x8b43854abf822a) (w 0xe4c24e4b998452 0x8b43874b9b872e 0xa0c1574b9d8452 0x2e860bf81ca973f)) (q (w 0x96c5d1c7290ecd 0x1e663b68798974b 0xb2c1554ba788d2 0x119c4314ba98506) (w 0xe1c1978b489757 0x1ee25d6c2cb06c2 0x2e4a5d7c1150226 0x5dc0e54b938c4a))) (q (q (w 0x8143784bb182f2 0x2ed61828b949767 0x17b239ec73d01d5 0x38c0924bb7808e) (w 0x110c2f44bb980d6 0x201a5dec43f1777 0x2ea25dfc3330662 0x2eda5e0c6b50666)) (q (w 0x1c943b54bb7808a 0x2f0e32c86808ed7 0x72a5e2c12902c9 0x116c3c84bc780ea) (w 0x1ad419989b49793 0xd841c34bcb8596 0x35c0698532979b 0x1e443b887250f42)))) (q (q (q (w 0x2f4634f86fe979f 0x189c3844bd3855e 0x1b4c3864bd58c56 0x8ac0b34bd7869a) (w 0x1ad45e94bd98452 0x2f6e32c871a97a7 0xfaa5eec48b096d 0x10ec3844bdf80ea)) (q (w 0xdc25f0c56d0b42 0xa0c5c14be3869a 0x2f9605a873c9707 0xe6a5f3c43d0b41) (w 0x1d40924be98072 0xc141a5837097d7 0x8ae1158bc497db 0xb225e2c46707d9))) (q (q (w 0x840e54bef836e 0x2fce31b86e897e3 0x1c725d9c2091765 0xe8c5ee4bf58cb2) (w 0x2fe607c87b897ef 0x2fee24580f7096d 0x136a5fec3490e19 0x21bc5bd4bff8abe)) (q (w 0x2ffe1db8bfe96f7 0xdd2600c7b70ca9 0x1b4c3854c03869e 0x301e32f89a2980b) (w 0xcf4604c6411281 0x67c1644c0b8d6a 0x240a607c105181b 0x1952481c4150832)))))) (q (q (q (q (q (w 0x19041114c118f7a 0xc145f14c13810a 0x92c128876297c7 0x19740db85fc982b) (w 0x2eb41378b48982f 0x4c3e04bad86c2 0x30664638015001e 0xb2c60dc35f070d)) (q (w 0x307e34d871c983b 0x1c62610cabf09ad 0x308e36b8c0b12d6 0x72a612c48b09b9) (w 0x1b6c3814c27833e 0x30ae1ae8b489853 0x9bc131835d1669 0xcc407b8ba8966b))) (q (q (w 0x19343844c2d8d76 0x30c61db84da985f 0x1bf2619c349070d 0x190437e4c358db6) (w 0x2dbc5dc8724986f 0xe8c1f44b899712 0x30ee0098be89873 0x30f629283150dd9)) (q (w 0x30fe2b685630f19 0x31062b685630f21 0x2dfe477801516fd 0x12ca621c50f0b3d) (w 0x48a622c48b09c2 0x113438e4c4782ba 0x312e23285a29893 0x3136137826303fd)))) (q (q (q (w 0x414627c3b709b9 0x3dc07c801698a3 0x315613c838e98a7 0x314a62bc0f10739) (w 0x2d6c1554c5381e2 0x316608a84da96b7 0x1c2262dc493073d 0x198438b4c5d8d96)) (q (w 0x18fc2a6891c98bf 0x3dc51a82aa98c3 0x12b625682ae98c7 0x16825e2c0711789) (w 0x319622d83e7087e 0x2ab2127c24f1805 0xeec5dd4c0381be 0x319e05b81289777))) (q (q (w 0x1ec25decbbd0b41 0x2e8c12c4c698f02 0x10ec21b85e89747 0x2b25decbbd18d7) (w 0xdda636c0af004e 0x15bc2d0425584aa 0x31c60d482c098df 0x17f2639c58d09a9)) (q (w 0xf4638385fb07a2 0xf4a63ac30f0dd5 0x17ce2f98c77889a 0x16c22584d314d1) (w 0x31e6063813689a7 0x155e2ae84030aad 0x1c0a2aec4670b41 0x9c0484c7b8c72))))) (q (q (q (q (w 0xb1a63ec0ad015e 0x14c04e4c7f820a 0x1ab425a445388a6 0x320e2d386fe9903) (w 0x204a642c5430961 0x31345ac481386c2 0x2ba65748327167a 0x2c12643c6591669)) (q (w 0x1adc25a4b05809e 0xe1c33889409913 0x322e5318661167a 0x1c02646c57116a1) (w 0x112c1e94c8f8c8e 0xeec2f44c9189ae 0x20c430388389927 0x325e1db85fa992b))) (q (q (w 0x23da64cc3390fd9 0x65c2ea4ad395a6 0x11640574c9b8c7a 0x327e2e884b6993b) (w 0x74e2fd81d30bf9 0x2832650c5c30ba9 0x2c72651c6110b86 0x3e454c4b1d8486)) (q (w 0x329e24584d8994b 0x2ad2654c0ed0f39 0x2ce45274cab8372 0x116433f4b398506) (w 0x32be02c81ba995b 0x24aa658c19f058d 0x74a659c3390aa2 0x127a65ac6110b86)))) (q (q (q (w 0x43c3964cb781ca 0x1e441fe88990212 0x32ee3558b369973 0xb0a65ec7490f21) (w 0x1abc59b4cbf94ae 0x2cde3548b369983 0x1c6c38c8b1d13e9 0x3cc54c4cc392d6)) (q (w 0x270619789c0998b 0x25824acc4df12b1 0x4345834cc786b6 0x332611a81ba960f) (w 0x1c02663ccc71369 0x5bc5774ccb8a86 0x33360688a4495df 0x329a514c33b1451))) (q (q (w 0x3cc6544ccf822a 0x144c2b0859e9953 0xc4c5d9837699a3 0x13c427b849e9767) (w 0x1fcc0b68b1299a7 0x223428e852b1106 0x3942504cd58596 0x127266bc393072e)) (q (w 0xe4c1cb889719aa 0x2b9266accd7108e 0xe5c1658cd50666 0x2b9666b88470726) (w 0xe3c1c482f512c1 0x33562e186a692c3 0x1b2c3484cd98d56 0x12bc01b84b299b7))))))) (q (q (q (q (q (q (w 0x2e6a66fc6ad19bb 0x37408f4ce18a3a 0x3396330871a99c7 0x16e2673c6b70965) (w 0x6441534ce988f2 0x33b632c871499d7 0x33be1cb8395132d 0x33c61cb83950985)) (q (w 0x18e4679c6b10df5 0x1c6a67bc6d719eb 0x33ee32f8cf98b16 0x33f600a800f0721) (w 0xe5467fc60d07d1 0x86c0ce4d018726 0x341619c87009a07 0x1bfa683c48b19cd))) (q (q (w 0xb5c1534d098672 0x1d46804d0b8322 0x343635c8b5a9a03 0x343e35985510e05) (w 0x1ac436b83370df9 0x1acc59d4d118c8e 0x345623785ba9a27 0x345e26b844b09b1)) (q (w 0x12d268cc4e109ad 0x48a68dc4b30852 0x95c1ba4d1d8142 0x348632685e89a3f) (w 0x16e2691c6150d7d 0x16c26b4d2582da 0x122c2708d2789aa 0x34ae4b283b49a53)))) (q (q (q (w 0x348a696c4e30d7d 0xa7c2ea4d2f8d56 0x32142e586be9a63 0x9dc34049199232) (w 0x1164233864d0fa6 0xe4c1ca83e70bd2 0x11642cd4c858732 0x34d634e8d269a67)) (q (w 0x33ce31c850f19e5 0x16ca69bc2750d05 0x123c2594d398b12 0x33f60098cfc9a77) (w 0x33f261ac6391869 0x8dc33f4cfd911a 0x34fe2e185d89a7b 0xfa24bac58312e9))) (q (q (w 0x2bfa6a0c393072a 0x1acc6594aff8d62 0x350e693839c9967 0x336e1cc839719b5) (w 0x12bc6a2c69d0df5 0x351e3598423084e 0xa526a4c4911a4d 0x1b5c57f4d4b861e)) (q (w 0x11dc04380b09a9b 0x354619f89469a9f 0x354e36b833f15fd 0x20b46aacd0110ed) (w 0x19ea6acc61d1aaf 0x20445d14d5b8892 0x198c33d4ba39116 0x357e1e984d49abb))))) (q (q (q (q (w 0x7326b0c3490591 0x124426b4d63833e 0x359e35b84ae9acb 0x26661cb83951331) (w 0x12fa49bc6b1126d 0x1aa43604d698afa 0x35b61b082c69ad7 0x12ba6b7c6a50585)) (q (w 0x24726b8c5430d66 0x6c41624d738a86 0x35de20185929aeb 0x19f26bcca7d0585) (w 0x1ae41564d7b8846 0x162c6034d7d8506 0x35fe3a981a6980f 0x33a6c0c2190339))) (q (q (w 0x360e24a812d825a 0x130a6c2c6070bd1 0xe5443f8d87821a 0x1b845474d89872e) (w 0xeb45f481ff19fa 0x22342ea85d3031a 0x271c67e4d8b8d6e 0x362c31e863b03fe)) (q (w 0x17f41e583cf0cba 0x22342e186b71622 0x20b40d886170916 0x35646424cfd9a02) (w 0x20b467e88870c0e 0x137c44188771a02 0x6446be4c859b12 0x3446ab8cfd859a)))) (q (q (q (w 0x211c1cb83930942 0x3216642887b19ae 0x1e9a6abc30f06e1 0x22e4009800f002a) (w 0x135c1e78c5a9ab3 0xa141544c5b89b6 0x9744a14d898322 0x197412f867a9287)) (q (w 0x130a6c5c701065a 0x13c41fe4d8d88fe 0x19643004d8f883e 0x24d627289349b23) (w 0x85c6c9c0390339 0x1bec34d85d5141a 0x6926cac639128e 0x365e2f485ed0462))) (q (q (w 0x30a26ccc5c31271 0x28ea614c1ff065a 0x12444ba4d9b8a3a 0x25ac53149758a6e) (w 0x87c17781fe9b3b 0x7726cfc6ff0df6 0x772013c031004e 0xa5a6d0c0350052)) (q (w 0x124463948499092 0x368e18c86ec98e7 0x11fc6d2c10d0981 0x36663098d989b4f) (w 0x352a6d4c437078d 0x23fa6d5c17702f6 0x1abc58c4dad8ad2 0x36ae6d5880c9b5f)))))) (q (q (q (q (q (w 0x15f41a989050981 0x36ce67e880a9b63 0x4540898a990f2d 0x36d616782831032) (w 0x48c06881051b5d 0x2f1c4054daf824a 0x5dc0bc86050c42 0x1d41678dae9b6f)) (q (w 0x20546d9836b0e0e 0x2d443f54daf81ee 0x205c2b488251b5e 0x36dc6b54dad9b5a) (w 0x293a6d7c815059e 0x20946d6810515be 0x7926d6c5691b5e 0x33026d7c04d0c3e))) (q (q (w 0x7646d74cc1859e 0x2a1a0ecc059059e 0xef42f64daf81a2 0x2054308881d1b67) (w 0x285455586051032 0xb3c357817d02f2 0x139c25d8db49b6f 0x1b0c6d78db70932)) (q (w 0x32fa6dac2cf0d5e 0x209c4b58cc30abe 0x2d7c40c8dad077a 0x29144108db5102e) (w 0xb3c1418db71036 0x20725afcdaf0d5e 0x285440a8b5f0c22 0x2ec603a8bb096bf)))) (q (q (q (w 0x1b043028cbf902a 0x7926d6c6af059e 0x13402c81d9198e 0xaa405f87971672) (w 0xa0c41084110556 0x31c20ecc2cf0d5e 0x7645198b3986be 0x2d7c4078dad1016)) (q (w 0x76616782831042 0x175a5afc10d0239 0xdc44074cc78746 0x2c8441082ff1466) (w 0x7645278349059e 0x20540688bea949f 0xb1436081d51016 0xa0c52782ab0552))) (q (q (w 0x7560ec82cf0d5e 0x127a0ecc31506e1 0x5e46d94a4f999a 0x18744054ccd82fa) (w 0x36b630288151762 0x288e35d80f91445 0x192a4a9c11512a5 0x1bc0e54daf85fe)) (q (w 0x1ad457688249b67 0xbbc413880f0552 0xb34141836506b6 0x79c02f81249b6b) (w 0x7fc35c82a90426 0x205c3f581911b6a 0x36b441080f101da 0xa0c47d8b2101a2))))) (q (q (q (q (w 0x84c6864db7859a 0x1fac0f38db503fe 0x63c0798029102e 0x6bc6db87971446) (w 0x20841628b2111f6 0x2a1c1668dad0506 0x4346d84d0d81a2 0x6bc06381169b5b)) (q (w 0x34366868cfc822f 0x2b526d8c55f0981 0x183440a4ad5836e 0x208c686880b1b6b) (w 0x24f426041d583aa 0x343465f880a927b 0x1bc09241d583aa 0x4c00a87969a1b))) (q (q (w 0x187c3604797801e 0x36e60cb8a509b6f 0xf9a6ddc65914c5 0x10ac1da4dbd883a) (w 0x1b2c2b487089b7f 0x370e28e891e9b83 0x36226e2c4670b45 0x362616b86b90646)) (q (w 0x72a4c1c3611305 0x1ab43614dc78c1a 0x1f2c2b5855c9b93 0x206c41089e102d2) (w 0x3743f58dc909ca 0x75440681770532 0x7546d54dc982f6 0x203c6e488149b57)))) (q (q (q (w 0x14f43cb4dc99b56 0x29a23cbc8210a9e 0x17f40f2865b160a 0x170c0d88d9904ea) (w 0x181c306881d1016 0x25840f14b058c0a 0xfa40b6805f02aa 0x12cc1db83a309d6)) (q (w 0x6c435b8d99096e 0x25864118b051042 0x170c6cc844d0bf9 0x6c430989610f2e) (w 0x2ec4666880b103a 0x11f425d8815160a 0x36ac407817d0d22 0x1fac14a82ff01a2))) (q (q (w 0x3724411829901ba 0x20340bb817b102e 0x36d465f479783aa 0x202c16989619046) (w 0x36ac407879705a2 0x2c1606882988f2f 0xd84260855f0e31 0x209c34386c9021a)) (q (w 0x1e5c6d5880f0d96 0xf4632c83d08f2f 0x1b125d8c2890581 0x296c40646c585aa) (w 0x1e5e3cb8cbf83aa 0x31ea52fc50f14bd 0x31ee24e850f0d62 0x20340bb817b0531))))))))) (q (q (q (q (q (q (q (q (w 0xbfc1c34ccd83aa 0x36de16a8db69b93 0x12da6e5c4a91945 0x198459e4dcd8d3a) (w 0x37462a889469b9f 0x111c2de4dd38fd6 0x375e2b4859e9bab 0x5ec24286d10d21)) (q (w 0x105c2994dd982fa 0x3776168880a9bb7 0xa546efc2ff128d 0x754406817702f6) (w 0x209465f88170a86 0x375c40d4de18f2e 0x1a1c4cb4de39bc2 0x1db46f2cbe1086e))) (q (q (w 0x16846ed84170f3e 0x15a466680dd1bb2 0x32fc3cb881f1022 0x20466f181d5101a) (w 0x20464088de11035 0xbfc3f585510dfd 0x1b5c14c829501ba 0x5dc0bd8811104e)) (q (w 0x209465f88170d66 0x1e5e0ea880d0f2e 0x204625083a31945 0x1b021e8c61507a1) (w 0x186c35f461585aa 0x376630d89f0903f 0x1e5c40c8cbf102e 0x1b1631086c4997f)))) (q (q (q (w 0x19ec34184490cd9 0x378e17f82949bc3 0x1a0a6f3c0390769 0x2cea6f4c63f08e6) (w 0x2cee24586b309be 0x37417f8dd3102d 0x5ec14c829514b6 0x374e0ea880d02ee)) (q (w 0x20926f5c33912c9 0x36ae6d588259ba6 0x205c2a284df19cd 0x1fac3cb881914b6) (w 0x5ec0bb82950636 0x1e5e0ea880d104a 0x30ca40bccbf12c1 0x9d42b888fd05a2))) (q (q (w 0x36ac40788171016 0x206c0bb829505fe 0x2034348847d0f2e 0x2094365817d03aa) (w 0x1e5e66680d102f6 0x1b7c6268de30715 0x20340bb882102f6 0x36ac407836103aa)) (q (w 0x377240bc797104e 0x1fac2f589e10c12 0x196440e8ccd01ba 0xd8440b87170c9a) (w 0x203c0be882102f2 0x208c3cb88271b56 0x205e0ea880d197e 0x20742f586071029))))) (q (q (q (q (w 0x5e438b864d0cb2 0x208c3cb882702fa 0x36d46d9417d997e 0xbfc1c382d11016) (w 0x5dc0bd8179052a 0x7544068cbf1046 0x26443f581690f96 0xd840be86df189a)) (q (w 0x5ec3cb8827102e 0x75440681771042 0x5de6d5880f104a 0x28820bcc5451a0d) (w 0xe642e0417b8c9a 0x756354894082fb 0x34622e0c6ad1889 0xb3452047978916))) (q (q (w 0x1fae35d8bfa8f97 0x351a405c6b91451 0x1ac461a480d884a 0x205635d8b76901f) (w 0x244a40bc6251b1d 0xb2c58948198a76 0x207635d8c629037 0x362a410c6ab1b29)) (q (w 0x3408148238c2e 0x186c41040ff81fe 0x208629389028207 0xff2412c1891795) (w 0x2de2413c5110a36 0x3542481c17701b6 0x1a7464f49138a96 0x154437f870117a6)))) (q (q (q (w 0x30ea4b0c0f7067e 0x2bec64a4991802a 0x68c03181ca9453 0x1c7e0bb871e9483) (w 0x1fc252dcb810df5 0x18846b54b138a96 0x10ae215870096ef 0x379a5bcc2cf0d85)) (q (w 0x2fee2ea8bd38852 0xef424381090985 0x9645d1876a9867 0xef42f4476b82ee) (w 0x30ee36b86a6986b 0x3116320833d0e01 0x692631c68b093d 0x4242604c958082))) (q (q (w 0x32fe1de84c2993f 0x137262bc0f918ad 0x145c24e4ccd8922 0x287424e4d0787fa) (w 0x80c0c34d198a4e 0x29be2b88a6e9a8f 0x4c00780150fa9 0x37542db4d518fc6)) (q (w 0x363e2c484dc9b17 0x365623985490b71 0x12226d5c4df1ae1 0xa0c48744f789ee) (w 0x36ce18986ec921f 0x36d602c805d09b5 0x374e026805109b5 0x375636885730e11)))))) (q (q (q (q (q (w 0x3776086857d1279 0x15d608685750981 0x24226f1c78b078d 0x1a8425b4ded84fa) (w 0x105c2cf4def8d2a 0x5dc5684df18b42 0x21860bb886095a3 0x1c824d3c177134d)) (q (w 0x5dc004472182ee 0x1c8e0bb87228013 0x1cb24d2c1771349 0x5dc392472d82ee) (w 0x1cae0bb872a8e4b 0x1d923b1c1770ec5 0x5dc3af476582ee 0x1ca60bb87288ebf))) (q (q (w 0x7ca3adc1770eb5 0x5dc44c41f382ee 0x253e0bb894e9133 0x2e9260ac1771829) (w 0x5dc1904ba582ee 0x2e260bb8b888643 0x1cf25e7c177179d 0x5dc5f2473d82ee)) (q (w 0x32e60bb8cb897cb 0x253a0bbc1771091 0x1dc43d0484988b6 0x164a6edcddb1be7) (w 0x1cac3b14df589f6 0x2d405b81629bef 0x37ee1e085ec9bf3 0xefc32a87250f6d)))) (q (q (q (w 0x37f647b89970882 0x170c0d886130bf9 0x28861248a209bff 0x380645684670fcd) (w 0x19f2701c13702b1 0x1cc2702c21b0422 0x8aa703c0770e42 0x1cac39287630e82)) (q (w 0x1d7c3a981a48457 0x38263548db68e83 0x1f1249dc4e31275 0x234c00a800f0026) (w 0x383639683fc9c17 0x19ea707c1690715 0x44c26b4e118c3a 0x10a42154e138926))) (q (q (w 0x1c0436c85548857 0x373c5314e158dfa 0x1a8c34c8afc9b9f 0x79401581de95fb) (w 0x25fe34f897e9c2f 0x39470cc0dd0ff1 0x88410f815a9c37 0x1db43cf852e9c3b)) (q (w 0x316c1e984da8a5f 0x87c10a838a8f3f 0x7d40fd83429c3f 0x3886085872483f7) (w 0x17fa711c2cd1369 0x19520d9c1b3079e 0x6a44e74e25845a 0x29ea4e7c2c71112))))) (q (q (q (q (w 0x1c72713c52b01ce 0xc343934e2992d6 0x38ae1d28e0c8e4f 0x2b9a511c2cd1445) (w 0x15f46d24ae786fa 0x18b407288109c5b 0x18bc65a481188fe 0x138c40888c69c5f)) (q (w 0x2ac2408ce2f11a6 0xdf440888b90d5a 0xdf45708ae710ae 0x2b8613a883c9023) (w 0x2b9e3168633167d 0x18c43178d630bf9 0x174c6f385d4967f 0x18340398b3e9ac7))) (q (q (w 0x35443078275107a 0x103c20584050492 0x2046454881111ce 0x18c431684051ac5) (w 0x204613c8810967f 0x2b826b1cae711d5 0x147424f4e2f8c1a 0x18cc35986fc9c63)) (q (w 0x1445344e338c5a 0x38de1bc8ae69c6b 0x17ea71cc60f0bf9 0x18c431785fd00ba) (w 0x5f60be87909c77 0x1bf271ec073039d 0x38fe31686330d6a 0x10143178279141d)))) (q (q (q (w 0x2b82507c62d0816 0x137c4694ae18c12 0x23f458085711832 0x102c2028e3311d6) (w 0x2b140924e33881e 0x394721c2791c83 0xd844778e331172 0xde41a48275107a)) (q (w 0xa9c2e682aa9c67 0x20f41418e4301a2 0xde4719885706fa 0x15c470545cd84ea) (w 0x23f42af86770b76 0x102c207837f0692 0xd8447785cd080a 0x22a21bcc3791ac6))) (q (q (w 0x1bc0e685e707d6 0x19e46a8883d08b2 0x1b2c385827904ea 0x18bc124836111de) (w 0x102c20783490c5a 0xde440888dd080a 0x23745708e3711d6 0x15dc56843799022)) (q (w 0x2cfa1bfc70b11fa 0x1b1c23d85cd89ca 0x1aac13c861b0cf2 0x18bc1be837911ce) (w 0xde6316840b080a 0xb6436385cd141d 0x186c50685d51b26 0x18c431681f90d56))))))) (q (q (q (q (q (q (w 0x173671e88a885b3 0x73c1f6817f1595 0x119c33bc6310c5a 0x27f4163481180e6) (w 0x22a403981cd033e 0x354441e83790492 0x1014207840b04f2 0x283e16c88e715c2)) (q (w 0x215a408c8111151 0x26945d484a101ca 0x117423181cd0346 0x1cc00c80370cee) (w 0x188c1d188a9076a 0x102c6a8883d111a 0x118e45c8405081e 0x17362ed817f0b99))) (q (q (w 0x20f4318862d08c6 0x1014207840b1aa2 0x18b412485cc88c7 0x102c13c8d510c62) (w 0x1dea2e6c405081e 0x306426f8ccf157a 0x10141f483b7077a 0x22a4039840f0816)) (q (w 0xe8c40883b311a6 0x283c1c084630b9a 0x9e46a8883d0492 0x2b84202840f0816) (w 0x482231c2d911ce 0x1dee08285cd81ca 0x1cc0e6819f0592 0x1adc42b88b91152)))) (q (q (q (w 0x2b8423186990d72 0x9e46a882d911ce 0x103c20584050492 0x1c2216cc83d06f2) (w 0x1c5a231c6cb0ae2 0x2aaa408c62f0c66 0x32bc1614a0f85a6 0x32bc1604aab8582)) (q (w 0x200a565c2831706 0x1a9a570c29701ba 0x2cfe31886330916 0x47a657c6bb0506) (w 0x9d416c4d5182ba 0x1b1e16986c685b3 0x23726b1c16f0b79 0x1b1a719c2d90c22))) (q (q (w 0x74c53488d309c6 0x18bc71985fb1c76 0xb6446e86310816 0x6c4552883c8d8f) (w 0x22a471785fd033e 0xb6446e86310492 0x1b1e36388e70c5e 0x22a2663c17f198d)) (q (w 0x378a717c1cd00ea 0xedc52b4de38e5a 0x38ce3018a578592 0x67c0eb8e2f1079) (w 0x22e20ebc6050492 0x1adc16488570ef6 0xe8c2ed86990d72 0x1d40e783e902fe))))) (q (q (q (q (w 0xedc31682491152 0x237431881d70c06 0x1814317837905b2 0x75e13a86c7107a) (w 0x38fa16cc0370769 0x7f647581fd158e 0xde62ea8d930ba5 0x1b1e318862d03f2)) (q (w 0xe723bdc34906e9 0x16e2060c0370182 0x138c5344e2f8a8a 0x36ae2458daa9c6f) (w 0x150c359848b19b9 0x38f64b984d69c77 0xb0252fca5f0e05 0x3945334e3f8506))) (q (q (w 0xc0418587649c8b 0x392628e899a9c8f 0x2d1a699c50f1a65 0xc4c4a74e4b86a6) (w 0x393e08282c89c9b 0x9243bd4e518692 0x2b4a3bdc1d710de 0x82c1bb4ad3877a)) (q (w 0x1dee3bd88109ca7 0x204636685170dd1 0x18bc31983490e2d 0x395e2a18cf49cab) (w 0x73a72cc61d1079 0x9241ba4e5b80ea 0x21bc1a981d710de 0x75e3bd88ef03ae)))) (q (q (q (w 0x31fa3bdc0810151 0x1741e94c7f8692 0x397e07289789cbb 0x1b1a730c29306ed) (w 0x1b1e50a82d50d56 0x27aa731c6cb0dd5 0xc3c32546c78d8e 0x3996395875693d7)) (q (w 0x144c5684e679b2e 0x23dc3458c349cd3 0x1b1e30d86c69cd7 0xf4a736c5690b35) (w 0xce45704e6f80ae 0xcc41c74ae185fe 0x168c292880302d2 0x102c20288d308f6))) (q (q (w 0x2952738c45903ae 0x384252ac62f0c66 0x39ce0eb862d0c5e 0x39c60fe82cb1ce1) (w 0x75c316862f1605 0x39d61a48a889607 0x2b842aa827b167d 0x1ac45738cf50672)) (q (w 0x215c20784050c66 0x18b4317867f1ce2 0x82431b440f83ae 0x1db435b87ad0cee) (w 0x144c28e841b1172 0xe2c17f89210dd6 0x261c40181691cea 0x215c20788eb0d96)))))) (q (q (q (q (q (w 0xef41dd88c71ce2 0x20f403a8bdf07da 0x234c454847b1ce6 0x2234311840b080a) (w 0x18144378a5511de 0x18bc33f84590cf6 0x101646e81d70c5a 0x94c24d87af17e5)) (q (w 0x20f433b81251712 0x22e41d2861d0d72 0xfb41de88c7195e 0x22340fe86cb07d6) (w 0x19ec3028a5511de 0x11e43f1807108b2 0x18b4317867f1152 0xd40ce41fd83ae))) (q (q (w 0x122c2ed84b50817 0x18b40fc86b709be 0x26f445c41f98c62 0xe8c4638e7303f2) (w 0x215c1f583ed077a 0x22a43f1807103fa 0x2c0c46e840508f2 0x19ec33f860508b2)) (q (w 0x21bc0eb862d0c5e 0x7f61658aca83f3 0xa52202c0d51c19 0x193c384440f84fa) (w 0x8c5f246318ada 0x1cb43c183aa8cef 0x8405a8df69007 0x494189804906a2)))) (q (q (q (w 0xdd40e78be30246 0x1f8c12b8377154a 0x188c22c847917be 0x1b1c473860d111a) (w 0x1ca43d646c780ea 0x21be3958c1490af 0x11aa45ccc151549 0x39541ba47998f32)) (q (w 0x1b1c3f188ef04ae 0x18b4317867f08f2 0x1e42363c8a903ae 0x16842898521087e) (w 0x1c9436388d30b46 0x49402380b50046 0x2f7c03a83ed0246 0x181444686231152))) (q (q (w 0x18bc33f84590cf6 0x19ec72c81d70c5a 0x7e40eb862d0c5e 0xfb420d85a28d8f) (w 0x4ec190488d88c2 0xb8c10583510526 0xdd409281cf0146 0x28e12b862306ee)) (q (w 0x395457382ff06e5 0x2b1412b80a311de 0x1b1c47584790fc6 0x116433d8605107a) (w 0x18b4317867f03f2 0x33cc2d140a383ae 0x19fc22c80a311a6 0x75c316862f0c66))))) (q (q (q (q (w 0x1da2051c6c711d6 0x96403680650e46 0x18bc70880a28277 0x3012051c1d70c5a) (w 0x2e243af41d7869a 0xdce5c4879083f3 0x1ba2311c07507d9 0x1cb2316c6cd09e2)) (q (w 0x1c92317c109021e 0x60c0e5463380d6 0x1b3c18386ea8d8f 0x20f616688fa8fc7) (w 0x3372454c05b14d1 0x146c2d148c78d6e 0x23760688cfc91a7 0x339a473c34906e1))) (q (q (w 0xd343b148eb81a2 0x11fc68c48ef86a2 0x2b2e1a48b0094ab 0x2a0a570c54b1a09) (w 0xcc0ad4a8381ea 0x2c0e23c867e95cf 0x253a59fc6850bd5 0x14846254bf38876)) (q (w 0x8bc11985ea9897 0x37ee0d18dfa995f 0x253a72ac02d0769 0x1a3c4ec4e59844e) (w 0x143c2d149d98e4e 0x39ce07487249ce3 0x39de031810f0241 0x10c73cc0490399)))) (q (q (q (w 0x72472981869cf7 0x1cb41e284c29ca7 0xb941b74e7d8c5e 0x1a42172c28105d2) (w 0x39fe31581f10ec2 0x341e3c183a91a0d 0x12fc740c44118b9 0x1e842984e838af2)) (q (w 0x39ec26145318ee2 0x39fa3d0c62f0e5a 0x1b343764e7b8c52 0x89c0d34e7f8a2e) (w 0x2dea0d3c1cb039e 0x3f2742c5390a92 0x3a1e5e08bcb006a 0x159c08f862f104d))) (q (q (w 0x72a744c47f093e 0x43c03184c30092 0x1c0c36487089d17 0x3a3e36786ea9d1b) (w 0x39ec5ef843907f9 0xe4c31780090e3e 0x2732748c4bd0212 0x10fc03a806b114e)) (q (w 0x106c08684c30242 0x127c2508cd30726 0x168a749cda708fe 0x3a56413849d082a) (w 0x1e843968d471d15 0x61c74547a18e9e 0x7b473d874b0012 0x1ae419f892a83db)))))))) (q (q (q (q (q (q (q (w 0x1d2e3f8887310ea 0xd2c1b882e702bd 0x3a5e1258c15012a 0xb8c2f286d50d21) (w 0xddc1ba8e5305ca 0x1cac6f1874d1d2e 0x2e24031806f0e66 0x105c311874b13ee)) (q (w 0x37c0f683fd0a4e 0x35c67887a10986 0x143c23f828f01c6 0x10fc278857d0936) (w 0x3a4c0868da70986 0xe9443141ed88fe 0x33c43d0886d07fa 0x11fc2ba849d051e))) (q (q (w 0x1a445d9878e8dab 0xb9417185e5134e 0x3a5c1bb83751ca6 0x2e24399806f0aea) (w 0x1e0c24e83a907e6 0x378c395874d0f42 0x38c23f84c300c6 0x1d41478cf101ae)) (q (w 0x7b42be86d513ee 0x10fc74980d701c6 0x369c23f810d0986 0x72c6a381cc83db) (w 0xfce5d6880885cb 0xfcc2f2c3311751 0x3442af857d0d72 0x369c74981ed01be)))) (q (q (q (w 0x7c1ec871e83db 0x7c1ec89cc87e7 0x1b562618121087e 0x1284744801f0249) (w 0x334c36a474b88fe 0x127c250841b11fe 0x20b4086878f88fe 0x3a4e0f68e899076)) (q (w 0x130c4fb83d91061 0xf660f6847f021a 0xff4396804313ed 0x130c21f883b105a) (w 0x36b44214e9989e2 0x210419f892b1d37 0x12742878e990a4e 0x35c07186b907b2))) (q (q (w 0x23fc74980df0fda 0x7b4415847f021a 0x3a5674a83fc87b3 0x34406f85e50fd9) (w 0x7b41ec86b91d26 0x18ac63a886c83db 0x543e343d98c4a 0x215474886d48bcb)) (q (w 0x1a4236ac3931cee 0xfcc315862904fe 0xfce26181210f1e 0x39dc0848beb0e3d) (w 0x39dc36a83f30726 0x128420d839319a6 0x369c0f6847f093e 0xa06395828087e7))))) (q (q (q (q (w 0x217436b89270df5 0x2804428854b0afa 0x1b56072885b0d62 0x15e43658a5507f9) (w 0x269c72945798ae6 0xf1c74b8bb30e9a 0x1bc29387330e56 0xff45c4807500c6)) (q (w 0x15d44fb8bed0986 0x1e843c5810d0af6 0x1b5423f80d701ca 0x211c6d38855108a) (w 0x1b561f981ed01ca 0x5b42a584e90b6d 0x3c00985e48e67 0x15d468c83fc8bcb))) (q (q (w 0xd8438c86c90af6 0x1ccc42d857910ba 0x126425d855f1402 0x215423f80d70f42) (w 0x1b5435e8da7108e 0x7b41f980e510a2 0x15ac6d343f39772 0xb221f9c3f30af3)) (q (w 0x1ac41c5895d1426 0x39474446d58146 0x7b60f683f31052 0x21723c5c5e30d21) (w 0x284e42d87a199ee 0x251a669c3051d1d 0x35fc3af4d198666 0x2c8e0518b229aff)))) (q (q (q (w 0x7fa729c1b90bfd 0x28c161835b06be 0x2fc600d8bf09cef 0x3a2600d8021039d) (w 0x3a4631586290d21 0x23a2126c24d0ebd 0xa6a749c62513a6 0x2e1274bc1810616)) (q (w 0x1b441fe4b858da6 0x3a66387870d0882 0x19fa74ec209039d 0x1ac45e84e9f8c72) (w 0x191c2ed46d58daa 0x183c32c8b4497a3 0x36760518d9c9d43 0x1e424b5c0a312d5))) (q (q (w 0x932751c5270a2e 0x1ac4495424d84a6 0x2c4e58988689d4b 0x1d7a207c307081d) (w 0xdc2753c34b069e 0xc441bb4ea98606 0x106c38f4eab84a2 0x1ba2756c49f0942)) (q (w 0x143c67b4eaf8d12 0xbfc54d8b329d63 0x200254dc639128e 0x3602759c8d10a96) (w 0xd845b04d818062 0x3ade4d385ea9d6b 0x3ae60c083170535 0x38e62e186591c71)))))) (q (q (q (q (q (w 0x73a75dc3610e31 0x301c2f24ebd841a 0x217450985370a8e 0x21122f2c0a310a2) (w 0x174a75fc85d1d6a 0x183c2e94ec18d36 0x3b1671c88529d87 0x38e446d4ec790ba)) (q (w 0x191c0ce4ec991da 0x3b360cf8e389d97 0x1ac4761c5c31d85 0xd72767c853124e) (w 0x28c0ff435d8146 0x1fd605187f483ff 0xcb250dc0a31435 0x28c51a432d8146))) (q (q (w 0x28ce0518a32946b 0x2b62564c0a31591 0x28c40d4ad98146 0x2cf60518b3c9037) (w 0x2c7a4d6c0a31359 0x28c5974b1f8146 0x22260518888965f 0x2572007c0a3001d)) (q (w 0x28c136495d8146 0x4e051801284db 0x308a00ac0a30029 0x28c59a4c238146) (w 0x30ae0518c2a966b 0x322a40ec0a31039 0x28c6264c8b8146 0x321e0518c86989b)))) (q (q (q (w 0x204a574c0a315d1 0x28c4f048138146 0x330e0518cc293c3 0x367a577c0a315dd) (w 0x28c4a14d9f8146 0x208e05188229287 0x2642614c0a31851 0x28c71449918146)) (q (w 0x28960518a249c53 0x273a6e7c0a31b9d 0x2e4c47440a38146 0x3b461078636939f) (w 0x1f1a658ccb10395 0x6f41f94ed3801e 0x8c41178b4687e7 0xc7e394831e9dab))) (q (q (w 0x216a58ecb1d1c51 0x543dc4ebf9d7e 0x5400987c29daf 0x32dc4224ed9801e) (w 0x3b7665b885c9db7 0xe2476fc25d1591 0x5b41688361071a 0x3b860728a0110a2)) (q (w 0xbfc1568afd0de1 0xb5c68581910d72 0x342c06f8bbe95fb 0x12741d18afc9dc7) (w 0x3b8c06881ed08fe 0x2bf648f81ed01a2 0x3b4a771c3610715 0x3b82769c0150026))))) (q (q (q (q (w 0x2bf476e81ed0ad6 0x18f42ea4afd88fe 0x1874772c18d1dc3 0x3ba6349869b1dcf) (w 0x77a57ecafd123d 0x18f42eb4eeb8c3a 0x3bbe30e818d1ddb 0x3b6c1f988dd1055)) (q (w 0x237648f8afd08fe 0x1e7257ec96b1691 0x247a76dc00f002a 0xd6c4a14ef181a2) (w 0x2d621c7c38f0712 0xe3c1938b3d1286 0x109e21386fa96b3 0xa2417e81170581))) (q (q (w 0x39f2051c0a303fe 0x45e23f885301ae 0x1bc2779cbb71b2d 0x10c2614ef5861e) (w 0x35c31781230e5a 0x1a2414a4ef788fe 0x3bee16681ec9df3 0x3b5a69fc6131a7d)) (q (w 0x1d8a76bc00f0026 0xff277ec3010616 0x33f40f64eff9dee 0x1fb2780c91f01a2) (w 0x3944284f03862a 0x43c1f5871e9e0b 0x10fc21c84c30232 0x8c5cd80d71dfe)))) (q (q (q (w 0x1c7e48f847f093a 0x1d7c398824f00ed 0xf14392872113ee 0x35c1db8d9910a6) (w 0x3bd437883131b0e 0xfcc38f83a5083a 0x12740118bb51736 0x3c0446e891f08fe)) (q (w 0x32fc683407783da 0x12f46cc811710a6 0x18da08bc47f076e 0x45c261862f0f66) (w 0x13e43168db301ca 0x7b403b83f707e2 0x11fc24e80231736 0x1de78088dd123e))) (q (q (w 0x33f208bcef90dd9 0x32dc42d43f79de2 0x1de23f80771e02 0x175a25ec2251359) (w 0x1c7e30e84f98c72 0x11fc4218a4f1985 0x3bec14186b507e6 0xfde03b855f07ee)) (q (w 0xd9c2a5832d1d49 0x247c5008f0516c2 0x1c0429f8e0a8e63 0x197c196864112ca) (w 0x23761b387fd12d6 0x1dc1fb856b0e61 0x11fc1fb8edd0abe 0xfde0718ef680ef))))))) (q (q (q (q (q (q (w 0xdc2398c1911c45 0xc141b84a4f85fe 0x1ae40c88d3e996f 0xff41fb8a669987) (w 0x34fe0688a669a0f 0x6244b58b1d0145 0xa0c48782a70d26 0x31c64b58c70963b)) (q (w 0xa0c58e833b146a 0x157c0f68b1d9a7e 0x341a6c3c4bb1df6 0x149c2bd8d870fe6) (w 0x361e03b84f10a56 0x24aa58ec4bb1639 0x3a9640386b5163e 0x3a9476ec0df14cd))) (q (q (w 0x361c0f68efb163a 0x7b603b850f0abe 0x1d2a58ec56b10a1 0x18409143f787ee) (w 0x1dc2788d068e97 0x211c6c3c57b1a0f 0x3a960f680770a4e 0x1c641b386b11b3d)) (q (w 0x7b4752885b0dae 0x7b603b850f0abe 0x3a9612f826b03fd 0x1e3a778c10d19c5) (w 0x7b4072810d19e2 0x210475a882a83db 0x1cc635c87309def 0x226c6c34eff8662)))) (q (q (q (w 0x361e0f680770a4e 0x209a780cd9911c5 0x12821fbc56707ee 0x15ec06885310836) (w 0x13c423f813912ce 0x361c47a889b00ee 0x1cc2413cefb03da 0x1d442f781a5097a)) (q (w 0x7c6ba872311c6 0x110c082810f0212 0x128408f8125087e 0x202429480df1a0e) (w 0x11fc1418efb104e 0x361c47a83f31086 0x1dc0f6889b07ee 0x1dc722885c80ef))) (q (q (w 0xcfc675407783da 0xfde08288fe83db 0xe1c12e82670145 0x11442c840a386c2) (w 0x2dea133cb6114c6 0x198433f44bd8a7e 0x5400980168a53 0x85c3804827801e)) (q (w 0x33ae14587c692cf 0x19ea03bc0771b4d 0x341e30b865904d6 0x7fa6c3c0131db5) (w 0x147c4044edb86b6 0xedc1de8f009e0f 0x3c261418d749e03 0x24e66ba86a31271))))) (q (q (q (q (w 0xff203bc57d00ed 0x2dac6f8862f086e 0xe542b480e30b42 0x3c360d882c09e17) (w 0x3b6a03bc0771b4d 0x18740f24edb86be 0x38ae1d38e2a9e1f 0x3c4606b80e30e59)) (q (w 0x7724e6c3931399 0x33d2789c9ad046e 0x83414a4f158d92 0x1c2c712836e9e2f) (w 0x3c6e23685b89e33 0x3b0249cc6171271 0x33d430e86390d62 0x3c76568870e9d83))) (q (q (w 0xa5a78fc7530f21 0x82c0c24f2185fe 0x105c1f34f23852e 0x3c9e6cc88da9e4b) (w 0x3ca626183b7078a 0x236a795c57d0e11 0x67c0d88f2d8bd6 0x3c9a797c6290c4e)) (q (w 0x20ec3148627186a 0xf1a793c3f300ee 0x1d543c381a50bd6 0x2e605c8a66878f) (w 0xedc79383c71cf6 0x3cbc16281050986 0xfe4315847f0d22 0x20ec314862703de)))) (q (q (q (w 0x215477d828307e6 0x41479443c780ee 0x11fc1e38f2f058a 0x3bec14183f31076) (w 0x278203bc07710aa 0x39403b43c782da 0x3b7c56c407794ce 0x1aac30a43f3871e)) (q (w 0x37c40243f98c3e 0x1e1e1b38d9e8eab 0x12fa4f0c0df1011 0x39ee23f88ff1e16) (w 0x325276fce0910b5 0x39dc58c4e659cca 0xc7a77dc283148a 0x3c2e119831f841e))) (q (q (w 0x14c2793cb391465 0xa9478945318836 0x3ca628e8dd69e27 0xb02797c47f197d) (w 0x3b6c4b44acb9596 0x3c9e1418f269e63 0x294271ace3503c9 0x19742fe4f33831a)) (q (w 0x3cde331867e9e6b 0x3ce631c861d0ba9 0xed279dc64703fd 0x19342fe4f3d8852) (w 0x325c1f44f3f8e16 0xdc6df4c978c9a 0x527a0c5d90baa 0x367a7a1c5390a92)))))) (q (q (q (q (q (w 0x5b41f94f458486 0x16142c588789e8f 0x3d2e2e18f389e93 0x2c266858b091e81) (w 0xf42685c4e70d85 0x151c7694f4d8b86 0x3a9471a4f4f8a6e 0x24e414485dd089a)) (q (w 0x29a271ac1b11aea 0x1d4c6cb4f518cca 0x3d5601289789ea7 0xe727abcb3111b1) (w 0x1a147a94f59959a 0x149c28b894e9ea7 0x263630f898c9eb7 0x18da6b6c2d11ad9))) (q (q (w 0x11cc1da485790ae 0x3d7e31e867e9ebb 0x1c947534f618cbe 0x3d9623985bc9ec7) (w 0x3d1a7b3caad1009 0xf0c7064f4785a2 0xc2c0c24f69878a 0x127a7b5c2970532)) (q (w 0x21e2298c4a10a62 0x11641f34f6d8892 0x247e287891e9edf 0x1ac467a869b1e71) (w 0x152c4eb88049ee3 0x11cc4c849d78a1e 0x21f476086d908da 0xa6a43eccf51ee2)))) (q (q (q (w 0x1b5c0514f71803a 0x119c1f540a385a2 0x3dd63468f6a9ee7 0x1bfa3c3c78716c1) (w 0x154c25e4f77865a 0x112c22285b8897b 0x1c64688835c9ef3 0x19d633a8b349ef7)) (q (w 0x2d8259ac56b11ed 0x3df636b871708a2 0x2b127bfccc11089 0xe4c7154f8195de) (w 0xb045048aaa9c57 0x3ae675c88609557 0x238c7c1c10d197d 0xb4c3608611115e))) (q (q (w 0x16a440946c18d52 0xb4c3618d0b1d6a 0x11fc25d84990d82 0x47a2d4cb070d52) (w 0x2e047a246c181be 0x23fc2af8b611346 0x1b5c07286a908fe 0x4342d48b0710ea)) (q (w 0x1fc22d4c5a91efe 0x19041ae48139dba 0x9ec5968a3c9a17 0x36ec320896a965b) (w 0x10bc27d88789dbb 0x199c59e89411256 0xd745b08a631efa 0x10aa688c6b11a22))))) (q (q (q (q (w 0xe46c983b5066e 0x18e430785d30baa 0x17627a2c5c30d62 0x3b2e35885d31d96) (w 0x19646dd8d0b0cf5 0x10ac1da4d0b990e 0x31327c2c19b1eff 0x1ac451f4f87901e)) (q (w 0x342e68588ae947f 0x25527c4c6670bf9 0x2bfc1938b3d189a 0x238c36b86050c72) (w 0x1ae40c88f4a92ab 0x342e3028d0a9e97 0x17542e983331f09 0x1ac42e186391e8a))) (q (q (w 0x174a7a2c6051452 0x3ce431c81931efe 0x18147bfc6b10b86 0x3e2e2d488aa9f0b) (w 0x1a0a529c0d114a5 0x18e44a38e15084a 0x1a6c4d44f8d8d62 0x18e44a38aff0a1e)) (q (w 0x19144a049a98d62 0x3e4654389689f1f 0x3ab666b827f1d59 0x18245838d0b12a9) (w 0x13403e495580ee 0x4c3d14d0b9c2e 0x210a7c9c015001e 0x157c4aa86e51dee)))) (q (q (q (w 0x369e7c58b071b4e 0x3bde13a82d1070d 0x2c1c25d80a3115d 0x2e047604da79b4e) (w 0x2e0623f896d0746 0x3e461688edb1f21 0x280419b8b3d1062 0x369c4aa83330672)) (q (w 0x143c54d49559f16 0x3e2e1128eb89b4f 0x3dfc33d865d1679 0x1b94429892704ea) (w 0x6445844f7f8c0a 0x3e0c46f4b0985ae 0x373a688c47f1a22 0x34444794f9586c2))) (q (q (w 0x344658389550b52 0x12ec7c280a311c5 0x25545838f450c0e 0x28e24c8d1100ee) (w 0x28c19b8f911679 0x3d143038f7f01ca 0x1264688807712aa 0x1ad41998b088147)) (q (w 0x1dc3028f450146 0x2dea051c4991a22 0x2bfc33d86d90cb6 0x174c10b82110856) (w 0x18e42e185d506f2 0x6f4304886b0d62 0x3945c049558c0a 0x1dc4aa882b108a)))))))))) (q (q (q (q (q (q (w 0x255605185a910e2 0x3e22584c6411a0d 0x218a512c1ff144a 0x181c4314b818c1a) (w 0x17542e18d0790d6 0x18e45c0882b0322 0x28c43880770c0a 0x28e4aa86b50b52)) (q (w 0x14322d4cc15133d 0x255634b8693025e 0x3672688c2350cf5 0xcb41a08f458cc2) (w 0x9061208d109eff 0x40a688c2110d05 0x2fec6514f85923e 0x3e125fdc61b0b86))) (q (q (w 0x17527c2c84b01ca 0x1752688c3791a22 0x22aa7c4c3790422 0x14fc3814f859f0a) (w 0x152c4954f918db2 0x3e6660b81fe9f2f 0x379a7cdc69b0db6 0x1a6c50685d50856)) (q (w 0x186c31c86a915fe 0x152c5008a5a8857 0x18e423f84bb14ca 0x10ac37b86a90c36) (w 0x3e3237bc1030932 0x3e2410b80391a56 0x170c1bc85d30baa 0x296e31c86b10c1e)))) (q (q (q (w 0x237c46a847f1669 0x3e1437b849914b6 0x29963648a9c94b7 0x275e23f89d7128d) (w 0x2cd625083a31535 0x183c46f83bd1ad1 0x33d4479869b06f2 0x11fc2a5834119ee)) (q (w 0x296c4eb86390d62 0x34ae7c286f710b2 0x25e2650c60f1941 0xd0c10b8b330746) (w 0xdac48f8cf50db6 0x275c17f86390146 0x34ac42c880501ce 0x36721a1c6f714b6))) (q (q (w 0x117c2d046f78cce 0x275e36d8f3a923f 0x296e32285530df5 0x34ae37d869b06f1) (w 0x1c026b4c0630245 0xcb44ebc6ff13ae 0x191c4b38a509e77 0x294610b85da92cf)) (q (w 0x2b527c2c3530e1d 0x60414a46678cce 0x3e3628381369f13 0x3360668509092d) (w 0x142614489c505fa 0x2da27cec0670399 0x16346664b698066 0x288e1418a22999b))))) (q (q (q (q (w 0x3c2271dc4df1c75 0x1ae44b04f09859a 0x3ce63588f3892c3 0x269252dc6b114b5) (w 0x12142ba49a5872e 0x3b3e3728ece8aeb 0x3c9a6f1c3951bc5 0xb441c74f2785ae)) (q (w 0xfce16883f2871f 0x216a5acc2d116b1 0xe547b445e58bca 0xa861508f129ed3) (w 0x3a6271ac6171c69 0xb444c14e99872a 0x389e18d8e269307 0xd0a74ccbd51d31))) (q (q (w 0x3e7e7048f139982 0x49279cc1911e71 0x1a7c1644fa180e2 0x38d422688a89f47) (w 0x2c8a7d2cdff1b32 0x1ad457f82a9032e 0x60c14c4b238506 0x3ea657c870e9f4f)) (q (w 0xd0c27386a916f1 0x299a7d5c4990976 0x23cc2b488e51cf6 0x1d5273dcfab11aa) (w 0x39ec1a18a671aa6 0x99405743439f56 0x39ee06f87ec9aa7 0x3e5c3648a9d11e5)))) (q (q (q (w 0x28c42c833f12b6 0x299c3aa80e50a96 0xd0e3588f130686 0xd0a4adc0e510a9) (w 0x391442c4a9d859a 0x2a7654e8f139f3e 0xd0c53380d103d9 0x299c3aa8a9d1e26)) (q (w 0x182446741ed9f3e 0x3e6c52f4343906e 0x32846dc85d3053e 0x28a431c86b50b86) (w 0xb7c03b860508fe 0x7b435e80a306d6 0x302c4b58dba94bf 0x210c30488e2953b))) (q (q (w 0x3e5e30688ae9e27 0x108c1da4f9f9086 0x26b47cd8c7a8847 0x1ac42e983a31b72) (w 0x3eae2e18c170c72 0x170c650821706f1 0x1ac43028a291f5b 0x3eac5144faf8c72)) (q (w 0x181423f89a91f5e 0x12fa4d4c1ed00ee 0x11fc1a9857d1f52 0x2c244b54fa98c0a) (w 0x27945124b099b76 0xd243874fab9d4a 0x1804351864d0592 0x13041db81050bfe)))))) (q (q (q (q (q (w 0x20227d7c569132e 0x236463d82b3065a 0x11fc5aa8c171f36 0x174c1d189a91e66) (w 0x181435886390b86 0x2c2442e81ed00ee 0x3ea403b42b39352 0x7b42e180a30566)) (q (w 0x18e42a588228567 0x21f42a383b49047 0x174c0c982b31046 0x181424c85c31942) (w 0x7b4051836b00ee 0x28e31c86b11352 0x1a0a159c50f05f5 0x208e1bb82491406))) (q (q (w 0x212a43ec5e1097d 0x3914584c8530c0e 0x28e0f680770146 0xdc07e80bf1641) (w 0x1cc467e833f135a 0x12640c8871f059a 0x7fa051c0a31352 0x3f635a89ad16ea)) (q (w 0x4c00a800f0741 0x1c7e1ee85a083db 0xa624d4c9351145 0x42408f4b7584fe) (w 0x3ea6087811e98f7 0x1e346d484f3097d 0x43c26047898f12 0x13ce3c6878909e6)))) (q (q (q (w 0x139a3c4c6d90df5 0x348c31c81031b96 0x36a449a8bfa9b53 0x2fee30886390206) (w 0x251a6d4cbeb1155 0x372e30786391f5a 0x15346c34fb18a86 0x123c4af4fb38a76)) (q (w 0xd847be4fb581de 0x2abe1698aae9f6f 0x3ee6426884510a2 0x2b627ddc5511a09) (w 0x19743404fbd82d2 0x3f0601a84b09f7f 0x25761c5826112b9 0x1acc36b88851239))) (q (q (w 0x24762428996910b 0x1b422d83dd1972 0x3cec131838a9f87 0xc0460a4fc58672) (w 0x3f266f285a09f8f 0x378a7e5c27b0591 0x60c0d34fcd8882 0x14dc2a38d589f9f)) (q (w 0x3f4e3238eda9fa3 0x3f562a186b31b95 0x21e230ac6190c29 0x7fa30cc53b0a9a) (w 0x15344134fd7846e 0xdc27ecc5510a76 0x29f4728c11f1ca2 0x64c5384fdb861a))))) (q (q (q (w 0x177452b4fdd8b86 0x1c241a4864d0c02 0x15a47d78687120a 0x150c2a587f894af) (w 0x9dc23c8fbe9f5f 0x51c0534fbf9e76 0xc0c1888762828f 0xb0402d8cea8623)) (q (w 0x3ccc7ee8edb058e 0xb440d885c31b32 0x6c43098a5699d7 0x3f8613e82969fbf) (w 0xd2430186a30581 0x24f448283b70c9a 0x1f1a7f1c4c1098a 0x80c1bb4fe581de))) (q (w 0x3dda7f3c30b0536 0x3cfa7bbc6b30aa2 0x38ca79fc69b0d92 0x1a6c34f86c9185e) (w 0x5fec6c917fa 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,1805979735667294212),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(19,6789194545579405975685),(42,13825794191),(59,66527433515093),(69,66498484113164671900614789),(81,16979255381),(92,5838888979),(96,896324638145159302),(102,117661972979867),(126,1139531664151920812),(127,116560313417877),(129,1139547609687818408),(139,563000534983155748),(150,66196437058138960729112723),(157,1480779323962796200058799742124041),(159,4612122900578537996300),(163,467994533489602041545992814728),(169,66498963579883003948712076),(187,2150098844208105591415719610859524),(188,8302007728900605714580),(189,1062977067220328529),(190,32040297801484556246286402),(194,1315075283132653572),(195,1315079681447600132),(210,1324083581899038726),(211,88859885123832280323784710),(217,8560329705974398263431),(233,9187550532977523703905),(234,1148557009912430780),(235,69826370871355),(236,68723839320093),(246,124809201172684),(249,1806001728584532012),(252,32039670463549668084514857),(253,864795044384989340),(254,8486371573100229017768),(255,12483674284),(277,1182067456647239044499895981469226663439024132),(288,129757942767783),(294,14610298719827592028177),(295,4362461201),(298,35738154803217),(307,9408979011457529856190),(310,106115355779217),(320,19949416080169151068422148),(336,626455393059973521956687487112),(339,846777897163456660),(344,828761848849604741),(345,14831853655),(349,436895898602283028),(364,116561924366485),(370,88255421988844984502124548),(380,1099002567986733211),(381,6510313559),(392,14905446628856040898589),(399,269902967459890680502558244892),(400,307041168527758110209454997532),(406,139100905914525),(417,8486511172590022500448),(419,1135011022027219100),(430,140200686117036),(441,32039855016569795229794345),(444,73753182904654541010337960),(447,2576175541549621358745259415650348),(455,106115489931424),(456,80273342496835),(461,108311694327940),(462,109411205955716),(463,116008275722372),(464,124804368744580),(468,1459208065542299652),(469,1459212463857246212),(474,116561924366468),(483,123708011643037),(484,12027736550504854511622),(488,140204444541154),(489,126457663250566),(490,126458200121478),(492,105561505751093),(505,106114214789277),(507,83019436843093),(508,2039977),(510,15053020595190753755202),(512,112709740839044),(514,2150158270771006118239077111218180),(515,113809252466820),(517,810742502202318997),(518,120406322233476),(519,68723436593188),(520,136901815607429),(529,116562259910788),(531,9335178535359059992781),(533,139104932757692),(553,122607224676495),(561,69827377872993),(580,14757800630218742456338),(587,981902380739747986),(595,7859263343236157448361),(598,604181540181999570305777287332),(600,990910679573102740),(604,9261364524272049627284),(606,9335047910077265846336),(617,14966907031),(633,551275048751903001356574278560723528908866),(635,14757823148216879308818),(636,139103791775908),(644,619043772456578838027178574011),(660,1148547661311639727),(663,2150173130585465956269840052797468),(664,20605184107795874617124120365495451668),(683,1135030266232471708),(686,53332622778385),(698,745559),(700,6510272597),(724,14905541226988472582185),(736,1121517267924459668),(742,46732801130504),(747,129757942939812),(750,1071984270166614182),(754,810717210481524788),(761,131407277514886),(763,9002984003701568995476),(778,136905574113449),(780,9335169515514951745656),(785,468418346611146793),(790,68726725271643),(791,1842020080779714564),(792,572024229798355023),(793,14647012054641986838534),(795,200118431744044),(805,8523358268),(810,1648378493358686254),(811,1648386740299874350),(819,140203303690415),(822,1144045712428351662),(826,140203370487985),(827,207994783005536658841307095046),(864,5704491030),(866,136905573990569),(867,3837161480654375944197),(874,76472675527316921807798422),(881,1144052860663316666),(891,1148557008703971500),(896,139104060407996),(898,6510272582),(911,436900845800972297),(912,1751936540138848260),(913,1769950938648330244),(914,1787965337157812228),(915,382841706011574301),(916,1751958533056086060),(917,1823994134176776196),(918,1842008532686258180),(919,7748447747163028619411),(920,12617949353),(921,626472621581253276056335949981),(922,3318031),(923,3350799),(925,3252501),(926,207993875794555023565875363844),(927,3318037),(928,32038674249289998237229062),(929,3318043),(931,3219749),(932,3252517),(933,1476534279),(935,3350821),(937,3252519),(938,1116978477548609557),(940,3350823),(941,1769972931565568044),(942,1787960941393371154),(943,1783483730447679532),(944,1801471740275482642),(945,1819512527466643500),(946,1842030525603495980),(949,1176501089039917271056484411686916),(950,14352044320389790793794),(951,14499618272979467206722),(952,14794766178158820032578),(953,1148555359906676929),(954,69825498669085),(957,62870046285209169761992837),(959,3252549),(960,3318085),(962,3252551),(963,9408979025752925913308),(964,1139544861982818523),(965,4501505510174121058354),(966,14942340130748496445506),(967,3911101603527679721492),(968,14610298737421724516418),(969,3318097),(970,3318109),(971,1121518367436087446),(972,262472305868950137102397882384),(973,80273342496875),(974,756685010740740136),(975,67103352950438941372235908),(976,1139531664084418612),(977,80273342496840),(979,954843394345042004),(981,864771401797632064),(988,1134987379439861884),(991,1143994578694602878),(992,963850593599782998),(993,1035908187637710950),(994,1008886589873487968),(995,810728206269186100),(997,1139510222869659781),(1002,657604719426961424),(1009,68726724976693),(1013,8117535783463230546077),(1018,1040435979876663446),(1025,25390246427791075900964868),(1029,101167217877149),(1030,1139529467276435661),(1031,16980082875),(1032,68726725238869),(1033,864776896201269312),(1034,8117540287063797440645),(1035,15053034108739421585474),(1036,16980336853),(1037,12953493664),(1038,7859141737249454276765),(1039,16712106200),(1040,68725181653069),(1041,8707908091236946812988),(1042,1139516820744937641),(1043,981897982155915292),(1047,1134992872366907445),(1054,104465752727702),(1060,17614238560735380151456110419145769004),(1067,4021867631414518071340),(1072,2150098844208105591415721020260358),(1079,2150098845719447346883892655210500),(1084,1117012568181407864),(1086,4095650118955552137298),(1088,130857454805197),(1090,1148557007966085293),(1092,1148519071996018838),(1094,468427692728459272),(1095,69823350874141),(1096,1035926876180766772),(1098,1116972980930379896),(1100,119989355976491107170304004),(1102,14942340133497879494722),(1108,117661570228375),(1116,1000287592114058615634027421734),(1123,990910679573217413),(1129,53332018856013),(1134,77078356129417375983075356),(1139,12818325564),(1141,990910679573217301),(1143,14905541226988472623148),(1147,463922444504809545),(1148,5704687638),(1149,104465954152598),(1150,69827377741886),(1151,51682885672982),(1152,6383316631413488566420),(1153,1823994134915096582),(1154,69825297276990),(1155,108313439240333),(1156,46733271146546),(1157,9408812373322977894598),(1158,7564052382712138514580),(1159,1098981675319500948),(1160,140203706269907),(1161,139103321890973),(1162,4899127313),(1163,51682885394454),(1164,626472924513697968612278182036),(1165,1148557009912430812),(1166,572010485097619526),(1167,53332622827537),(1168,69827377725500),(1169,32988906012701),(1170,71334740735372763992096820),(1171,130304208502836),(1172,130306355986516),(1173,1148557009576755388),(1174,8117324066447155691560),(1175,8117432152838212583488),(1176,13540387581146570522690),(1177,139104932921560),(1178,136904768757973),(1179,139103792021700),(1180,1040440377923149974),(1181,1139547610023649464),(1182,572017632124526614),(1183,572017632124526662),(1184,1148557009576886460),(1185,106115355779241),(1186,136905640345652),(1187,16980345020),(1188,139104060145843),(1189,139104663568468),(1190,139104663273524),(1191,262470492037476332793191841836),(1192,140203773083820),(1193,968375086901174407),(1194,9039904516195933970589),(1195,1139548159443902652),(1196,9003024538847128756372),(1197,98963227844629),(1198,626471412470835603105121566865),(1199,9335025395928627650708),(1200,139102516584605),(1201,139102986543292),(1202,139101979771037),(1203,1139538264241963181),(1204,855785096015585430),(1205,17114325164),(1206,47834460618772),(1207,69825498669118),(1208,139104194724048),(1209,116010826121366),(1210,1139534415481462938),(1211,9335065933273479381197),(1212,382843355748802580),(1213,1148557008301629628),(1214,1144045712428294318),(1215,139104060407987),(1216,9224371956933029240979),(1217,140200685936800),(1218,8560158546095726968968),(1219,572025878662783005),(1220,1099005867595538637),(1221,1071984268421759057),(1222,136903694680233),(1223,9003029041896664555698),(1224,981897982156251301),(1225,45633759518740),(1226,382843355278901268),(1227,572010484829143110),(1228,6510272579),(1229,563000536660975669),(1230,274854729019115366590001463342),(1231,8523358256),(1232,2751643665),(1233,140204713033950),(1234,32039670540121858879045636),(1235,2150190453584585897409895756611588),(1236,1121523864859050056),(1237,262470492258846274375257702404),(1238,139100905971886),(1239,9002970490152766119957),(1240,69827377741889),(1241,130300517498940),(1242,1098981675520925860),(1243,136901345706132),(1244,572010484829167686),(1245,8523620432),(1246,5704687624),(1247,62871706505693199774892168),(1248,9002880403865561612461),(1249,140200686035094),(1250,1126034062429536443),(1251,1099002568590901435),(1252,1099002568590942395),(1253,1121513967375269952),(1254,32039854985043498058162180),(1255,16912310364),(1256,122604070346817),(1257,69827377856604),(1258,9335151503865624019122),(1259,1139544860908814510),(1260,436895897461628957),(1261,1099005867594391589),(1262,90713266470932),(1263,11878801468),(1264,1144000075715485717),(1265,53332622876701),(1266,8781695134059420057773),(1267,68723839246384),(1268,130857454665901),(1269,69827377504309),(1270,851279296895164548),(1271,68723839205405),(1272,136904768676053),(1273,85767611809813),(1274,140204578291884),(1275,712712),(1276,5839069225),(1277,8117414155484147056661),(1278,1237000),(1279,810740297742491700),(1280,98966516178965),(1281,14026547292),(1282,130300517498972),(1283,73753035303646265017843804),(1284,869298094524981415),(1285,414377898519330836),(1286,1121526065158439108),(1287,1121530462735098049),(1288,127556503052325),(1289,990890882524741684),(1290,16712007861),(1291,9003029041897000100018),(1292,8523620444),(1293,604184562976222497390690885782),(1294,563017029805252677),(1295,32947139699609123953328172),(1296,1071986469256175665),(1297,117110136447109),(1298,77077581330138582339649705),(1299,105011884277870),(1300,126455112474729),(1301,58035080926042198874169384),(1302,9408938480159858057363),(1303,563009333223923732),(1304,468414498119122985),(1305,106115557138606),(1306,103915996954781),(1307,7084401004151520624668),(1308,68725651431484),(1309,563000536661000252),(1310,69825297104947),(1311,139103792021668),(1312,468430988847120391),(1313,92370050818182),(1314,9002839869819446468756),(1315,46732801359908),(1316,71333560125763489279221905),(1317,1013430327178879174),(1318,92368641007625),(1319,12684107838),(1320,9003074081740289450157),(1321,108311895253074),(1322,563017029469773901),(1323,8560329672983143260247),(1324,68725987065941),(1325,139104999809181),(1326,14966071388),(1327,1139512421825306709),(1328,1126004373065261210),(1329,140204713033918),(1330,137997232824385),(1331,712724),(1332,117661570228358),(1333,1071984268556165296),(1334,4899110917),(1335,139652338819167),(1336,1044959372659425413),(1337,1067421839351357493),(1338,3556835333),(1339,6510272592),(1340,68725651243059),(1341,563000534983155732),(1342,98410317651988),(1343,3556950035),(1344,3557007368),(1345,990910679572783237),(1346,9297861642866104115241),(1347,1237012),(1348,69827377766462),(1349,604181237950603217833564741682),(1350,9371909852130196578344),(1351,1126034062429560979),(1352,1040437078246555688),(1353,999917878962200726),(1354,35738154770449),(1355,68725987008597),(1356,828761849185075333),(1357,1139531665157562388),(1358,140204712976565),(1359,562997787881807901),(1360,130857454641328),(1361,1121523864994226360),(1362,468414496642506790),(1363,69825901289545),(1364,4058752127208035762198),(1365,69520355926840925075423400),(1366,562996688168656916),(1367,136904298897601),(1368,136905574113464),(1369,127558852591782),(1370,136904701427878),(1371,14362534021),(1372,134702926594214),(1373,8302007728900404797638),(1374,118761685827731),(1375,1117010915222388856),(1376,1148555359034204353),(1377,8302003222551192674454),(1378,9664012297),(1379,869298644079460476),(1380,106115557081245),(1381,6789203551126775898199),(1382,109413756452999),(1383,614092010897349642291787120760),(1384,314470321470415540720478142508),(1385,3837386689776091471910),(1386,130857454854319),(1387,752161617890566242),(1388,869295894964732061),(1389,1013428677844263072),(1390,73753072152125359902728340),(1391,105011884302430),(1392,1139540463197888669),(1393,869295895099072672),(1394,12952707139),(1395,66498188942734347585355909),(1396,139101174431904),(1397,463922444504735766),(1398,572025877857574941),(1399,1139534413736378513),(1400,1148524020201046182),(1401,103366442524845),(1402,68010268703105347361185942),(1403,1013431976379195542),(1404,1044962122310475847),(1405,126451958226985),(1406,17114579116),(1407,16980590780),(1408,69827377684542),(1409,1071986468787191953),(1410,81917173448740),(1411,8523538517),(1412,1035926878462746676),(1413,1022418282630906004),(1414,1067447680156934276),(1415,9408852906269715513494),(1416,15503769766),(1417,9335047902374241239068),(1418,1040432680938946695),(1419,1130537662727880868),(1420,76775792421429218527854740),(1421,9298023808193663434908),(1422,1008905278953545780),(1423,1148557005885472949),(1424,101167217893526),(1425,1139514072167260310),(1426,130855843790957),(1427,130855844028592),(1428,9408852906269715611798),(1429,9003029036947452944562),(1430,828753599424872499),(1431,1148519072197345430),(1432,69827377684545),(1433,1139540462862368932),(1434,9335043339949802168340),(1435,16980582584),(1436,869295895099072681),(1437,1139534415213011092),(1438,139101174472878),(1439,554003234286264358),(1440,1013431976714764495),(1441,140203706007731),(1442,130857454854342),(1443,69827377872958),(1444,140202632265900),(1445,9298194926832661831741),(1446,1134992872836702269),(1447,1139531666501050516),(1448,68725987065885),(1449,1148541614803321039),(1450,17114652841),(1451,1139540462392541341),(1452,139101174309024),(1453,9002857885867424759941),(1454,5704491016),(1455,5838635016),(1456,140204712902846),(1457,64079746868077093224218708),(1458,1946222597),(1459,6510313563),(1460,108313439338637),(1461,69825498669141),(1462,6510305365),(1463,696339),(1464,1098984424568430756),(1465,77078171589914098054824056),(1466,29139474219027),(1467,139104932528297),(1468,136905573990581),(1469,981897982156210240),(1470,62870636594536924620849285),(1471,1144034165945630846),(1472,864757655955570729),(1473,106115624247446),(1474,8523595835),(1475,65543),(1476,218258762907689),(1477,4899282966),(1478,9371914346387263750270),(1479,68725986992208),(1480,16912310332),(1481,8389484636),(1482,68725651243067),(1483,68725651234845),(1484,69827176046639),(1485,6174711875),(1486,69825296998447),(1487,1098981675319459988),(1488,743151115872550920),(1489,20251647521559262446026768),(1490,32038895664264827462058000),(1491,262470492148165809933201719312),(1492,1098984424568430740),(1493,864744460205424657),(1494,140202632290485),(1495,1135025313731870844),(1496,104466155503782),(1497,68725651284013),(1498,68725651284027),(1499,468430992672219143),(1500,5704589317),(1501,3837386691975651647561),(1502,468430992672825423),(1503,869298644079050780),(1504,139101174407316),(1505,1148545463832150192),(1506,468427692459982865),(1507,468414496172720164),(1508,980480551227314684194674253890),(1509,139101174407332),(1510,1148524020469530800),(1511,20605184100368234123130393486312914948),(1512,9335151503864080212132),(1513,121510263562405),(1514,8523702366),(1515,69825297129531),(1516,51680335224854),(1517,140203236507838),(1518,9003002018100078477460),(1519,468418346611163177),(1520,69827176439887),(1521,69827377504315),(1522,207993875794555024665588318212),(1523,53332622827535),(1524,108312969494662),(1525,4899282964),(1526,8389140539),(1527,1040435979474034838),(1528,468396903785209861),(1529,2251609936497483573855380341899308),(1530,1148555359436914878),(1531,9003002018100078084165),(1532,76170185763930494244798588),(1533,76473745668179319691051176),(1534,9261305947784106197079),(1535,972895727079120967),(1536,1783486482179801134),(1537,68725181661213),(1538,69826370846779),(1539,140204712927439),(1540,1148557009576493229),(1541,140204712566957),(1542,104465551245351),(1543,104465550336023),(1544,1837529677708247086),(1545,76471494859125663271723153),(1546,14905446628855839596585),(1547,127558852821167),(1548,981902380337037398),(1549,869298094524989615),(1550,869298094323663023),(1551,1148548762098712766),(1552,74961592143371466978656376),(1553,140204712902837),(1554,999917329072046230),(1555,752158315127275528),(1556,76473561164703735578198173),(1557,140202632290476),(1558,117110941851805),(1560,999917878961684551),(1561,56630687899667),(1562,4058752127208774099017),(1563,1139548161054310573),(1564,887266306096152584),(1565,9408979022453182972082),(1566,563017030140698653),(1567,122408425186410819356295234),(1568,119688342092277903713206338),(1569,14831853662),(1570,139102986346669),(1571,6375858184),(1572,9408965499558397796542),(1573,68725986926609),(1574,12953534641),(1575,999917328870326343),(1576,999917328869679127),(1577,959366236432547868),(1578,869298094524858513),(1579,959376134184804486),(1580,999917878962077831),(1581,8523395679932774531204),(1582,69827377872990),(1583,140204511314095),(1584,140204712829133),(1585,54432000286740),(1586,468427692862677060),(1587,10404369013426366930965),(1588,2990405),(1589,468430992672694351),(1590,7674638256168252850309),(1591,6510215247),(1592,9408668237791587827881),(1593,1148538315999994054),(1594,563017030878896181),(1595,131407076188294),(1596,119859250946199),(1597,5838635027),(1598,515044718053547161499015979150),(1599,101166210342935),(1600,9187451443338951557268),(1601,76473782561664169179316385),(1602,14563614787),(1603,140203236270257),(1604,972894631594852500),(1605,9408979022450968215736),(1606,69827377766429),(1607,139102986404013),(1608,69521204589670402033369222),(1609,4058752127208774033481),(1610,1324083581899038729),(1611,574474002032927470442892525576),(1612,9334921799940239065116),(1613,1099005867595309229),(1614,6493974569610265034833),(1615,51682885648403),(1616,134156258173092),(1617,136905037242564),(1618,959367887847833733),(1619,972895731307823254),(1620,6678478045741919027240),(1621,136904701427847),(1622,130857722839121),(1623,468430992672546863),(1624,57430765509111132375515144),(1625,1148557007496159389),(1626,136905171460193),(1627,68723839320123),(1628,2150168177918503742550628840783876),(1629,2039992),(1630,10810269458237556883522),(1631,463918595878494230),(1632,2039989),(1633,127006747828393),(1634,828761849185149061),(1635,129757941899301),(1636,1035925232349929606),(1637,1139540463198052540),(1638,1148538315932745878),(1639,972895731307823239),(1640,68725987041367),(1641,68726725025851),(1642,1126034062765080754),(1643,5704802357),(1644,1126036811544150194),(1645,69827377520690),(1646,9003002018649834406021),(1647,9187469459386929922181),(1648,68725986992195),(1649,3557007382),(1650,140202632265903),(1651,990910679573217428),(1652,1013431976714305681),(1653,626467786099295202480485638196),(1654,140204511650014),(1655,69825498636355),(1656,5839020054),(1657,16980590685),(1658,16980590812),(1659,17114833116),(1660,1148548761964372158),(1661,140202833731774),(1662,12148088980),(1663,4464440867097980248072),(1664,66525352976425),(1665,1067452079008948356),(1666,1139540462862344349),(1667,1035933475532513344),(1668,9335178535359059861661),(1669,574459795310133834047617630345),(1670,2751627281),(1671,9335178530960543547549),(1672,73753182904654542889451688),(1673,9335065929974743187604),(1674,8302034751047723122833),(1675,972895731106570390),(1676,139102986444981),(1677,9002984002601856114836),(1678,44531697459215),(1679,35738288988177),(1680,1076417492459208774),(1681,136905574113496),(1682,8302034753246813757597),(1683,999917878962176135),(1684,1121518367436087431),(1685,626471413061307070341432311976),(1686,1121530463204942039),(1687,16711999704),(1688,73753182904654541614424245),(1689,121510061416542),(1690,1130525566757953671),(1691,1062977069368484009),(1692,9408852908468806017232),(1693,9003002018649833898131),(1694,1071986467646464175),(1695,1220695),(1696,57179504140296),(1697,67103352950441143683924100),(1698,1139544861982818515),(1699,1315079681783144452),(1700,999919528296767623),(1701,562985691106394148),(1702,17114833084),(1703,7563957791726800871560),(1704,6375858196),(1705,7674633752568625479816),(1706,8120721449),(1707,68723839320117),(1708,981901280825409620),(1709,1062977069435707568),(1710,1062977069301235887),(1711,69521425955105635693084806),(1712,97867676172351),(1713,8302025743848535761041),(1714,999919528296767638),(1715,990910679573217476),(1716,2751643655),(1717,139104932921528),(1718,1148524019194314902),(1719,116011228922006),(1720,9335065929974743187652),(1721,1148557009039925461),(1722,1040432680939102358),(1723,1144037465621381325),(1724,7010591492808464834580),(1725,8781713156154913759408),(1726,101167217803412),(1727,32040297616812779986280454),(1728,98967322140813),(1729,8080475631340185878675),(1730,4464607518428148342854),(1731,981897982156013608),(1732,106115422920873),(1733,1013430876934627488),(1734,47834460635158),(1735,9408852905719624155286),(1736,1148545463832068262),(1737,887308094182588581),(1738,1013431975707672733),(1739,88859885128367218314510342),(1740,15503769769),(1741,563003285440069692),(1742,140204713033900),(1743,9335178535359059845294),(1744,6789194545579406041221),(1745,563017029805056045),(1746,6308946002),(1747,1139518464105816084),(1748,136347495243796),(1749,1139534415213011140),(1750,8523538497),(1751,12684615745),(1752,122601385639958),(1753,563017029805154349),(1754,999917878961823879),(1755,16712106153),(1756,1139538264241643693),(1757,140204712976574),(1758,4021858626415561875526),(1759,130306356584580),(1760,572025879535558743),(1761,563003285574426644),(1762,53332488560657),(1763,4464440851153048338440),(1764,869299194036617277),(1765,9335151506614469951656),(1766,9261364524271848161428),(1767,1148557006153957565),(1768,139102516641949),(1769,999917878961578119),(1770,69826371084375),(1771,69825498677335),(1772,16711868629),(1773,20605184100368234344513846969725632540),(1774,8523726935),(1775,16980344893),(1776,9372008966515296960686),(1777,30830486416546749686530052),(1778,572010484829134927),(1779,116561924366501),(1780,1139538264174731440),(1781,139101979811997),(1782,46733271195701),(1783,1022438075987951764),(1784,6510329933),(1785,12876304794493026664514),(1786,1144037465621504206),(1787,262463237744553761983627837444),(1788,51681207427091),(1789,3837386691974174941191),(1790,172881887401904745725890694958196736540676),(1791,15973802153),(1792,1134986279256858705),(1793,544759510679549845812714553484),(1794,1071984268623061157),(1795,178283314408939000453610389508),(1796,16980582569),(1797,1008926177124515936),(1798,262470492037476332790507159556),(1799,7121298999746992775313),(1800,130857722839209),(1801,122060287959187),(1802,626471413061271037147977580700),(1803,8560118009301034123397),(1804,954848888547090453),(1805,116558701961237),(1806,8744747577974843482260),(1807,1067459227310989472),(1808,1787965337493454852),(1809,1098981675319500964),(1810,1648378493358686257),(1811,68725181423645),(1812,1148555359906676908),(1813,262470492295739760873408970758),(1814,8523538514),(1815,8302034749398522790045),(1816,563003285440184340),(1818,1040449174016172182),(1819,9187491977934352736390),(1820,17114652838),(1821,1139534415213011077),(1822,8191327264456402321558),(1823,104465954152614),(1824,9664012308),(1825,106114750685204),(1826,5839167541),(1827,15089914069593136472110),(1828,563003285440045109),(1829,69827377872961),(1830,20771337592410081520240230993746149422),(1831,104465551376407),(1832,801731997499621396),(1833,1044962122311188615),(1834,116561924366473),(1835,139104999973077),(1836,2150158270771006118241827769647143),(1837,468414496642506788),(1838,126457663250599),(1839,46733808074805),(1840,292763116058746901),(1841,69827377856572),(1842,163421989308510940700633776132),(1843,2109625644049131934415444317880324),(1844,21104030009139818081447655068085469228),(1845,4058752127208505663561),(1846,572010485164728400),(1847,126457663250575),(1848,14831853648),(1849,119989023840511190087385094),(1850,105011884302433),(1851,869295895099048086),(1852,3837242549296160636935),(1853,756690505009790997),(1854,123616465476733269268643844),(1855,68725584339004),(1856,572025878461669447),(1857,572025877991931983),(1858,8302030241949530955840),(1859,9335007370533055725714),(1860,468400752277233669),(1861,3837314625581896466439),(1862,626471413061253009550160543838),(1863,68726724984891),(1864,7181320242),(1865,138546988802140),(1866,1010191112170163812991679184962),(1867,292763115857453076),(1868,15053115172981817532478),(1869,1144006670167842856),(1870,4021858607171692167176),(1871,139104194527408),(1872,17114652870),(1873,119688268305299409180672066),(1874,12483698857),(1875,1783483730917580844),(1876,35738289135645),(1877,35737148137501),(1878,210474592314386612064247398404),(1879,68726725247027),(1880,17114832989),(1881,1139532208941039644),(1882,140204712902849),(1883,149741855825782718108185127149784916967428),(1884,2150098844208105591414070947512326),(1885,140204511576257),(1886,4021858608821228085256),(1887,8191165085937522180148),(1888,139102986469545),(1889,134156258173124),(1890,1148516872166883380),(1891,810739200848347188),(1892,91267921698918),(1893,76473118397796776538341508),(1894,17114652711),(1895,1139518469944688692),(1896,200118431744061),(1897,981897982156111924),(1898,69827377356839),(1899,1135026966690889852),(1900,1035947774888738918),(1901,12953575596),(1902,140204713025767),(1903,1121495274604167220),(1904,1099005867595243684),(1905,1148524020469465248),(1906,1099005867595243689),(1907,134155586609321),(1908,16845742249),(1909,828759099802173604),(1910,127556503576740),(1911,13154754729),(1912,5838905373),(1913,88859885128367218314510359),(1914,563009333223759925),(1915,106115624304809),(1916,67623992074276),(1917,9372044968920748310676),(1918,14905446628856040955950),(1919,106115020169373),(1920,9371707167056549453895),(1921,6198808639032118452264),(1922,1008905279020638229),(1923,9371648620262064889941),(1924,127005741097110),(1925,2251617368972795316747496375877660),(1926,1040435979876712617),(1927,828759099802173576),(1928,1842018981268070406),(1929,9371981909726180876393),(1930,16980344955),(1931,490925348289396781),(1932,906210496653136089734894305340),(1933,1013431976714690720),(1934,2576121063724932449364843182899244),(1935,10884056434532395089986),(1936,103907406004244),(1937,88253540411941717050294276),(1938,3837341644433029382212),(1939,106115557138601),(1940,572025878663061589),(1941,69827176546391),(1942,8485997728696256708646),(1943,463918596079820822),(1944,7121271971002134634646),(1945,1139538264241578153),(1946,1044962122311000230),(1947,1062963875161702575),(1948,139103388999849),(1949,1139544860908699805),(1950,121510263562372),(1951,9261310487120478986302),(1952,9003056067342853505173),(1953,1013431426018943123),(1954,140204712517804),(1955,123708011520157),(1956,9408956494009484279928),(1957,139103724544169),(1958,17114800359),(1959,9335065932723052249140),(1960,9408915964910768808070),(1961,119990425964225068932595718),(1962,3136216737647807332357),(1963,9371954864486903111745),(1964,896317492863058052),(1965,2535563671855448907461402672087084),(1966,1013426478418272388),(1967,130855843791021),(1968,1148532268081741997),(1969,262463238002884740209226858500),(1970,1013430876934611104),(1971,74959156763273936035790868),(1972,262474421489161483201370275844),(1973,88253983147315782721110020),(1974,9150661540731674001528),(1975,941309501624598596),(1976,270245116042616837),(1977,3837359656632313847816),(1978,88255237579957639766507524),(1979,1139548158973821085),(1980,1013430876330582176),(1981,1148557009979424961),(1982,140204712779966),(1983,140204712632477),(1984,9335065917328411926537),(1985,56630687973449),(1986,69826371108929),(1987,139101174464689),(1988,270245118056177705),(1989,3549684143876860696452596303560710),(1990,122608030015634),(1991,1148557009576632508),(1992,9335151509363181977757),(1993,119860593524808),(1994,140204712665277),(1995,1143983582705688617),(1996,1044962122311090348),(1997,1139548710005170348),(1998,3837251556495415623687),(1999,1144006672785547369),(2000,4899110929),(2001,138001461330070),(2002,127007955812521),(2003,238718270792957957),(2004,5838635015),(2005,5172603778516096750461322916217001),(2006,73753182904657290393452712),(2007,1139534415614607388),(2008,76473561142188488837726376),(2009,9335047913926496157736),(2010,1139529467276009619),(2011,140204712779969),(2012,9187289249422479196212),(2013,1139540462392582301),(2014,869295894964707473),(2015,5132053814589264829674225073889425),(2016,8117540287062857785477),(2017,21103644608692307147635894788242817033),(2018,76473561092631299206938781),(2019,122105418783588687511167017),(2020,572010485298946127),(2021,104464745938995),(2022,33551454954395203388096516),(2023,727940178934488086356751859717),(2024,9335065932723455115348),(2025,139104127295679),(2026,9335092956520309489832),(2027,105015844151468),(2028,1139532216055480348),(2029,747633275828412436),(2030,1044962121438535813),(2031,1040424431178752087),(2032,32989308690452),(2033,69822255232231323395088406),(2034,64381941429492603098791988),(2035,35737685041172)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613013,get4 s2613013 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613013 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37fc1db864d127d 0x33a249fc57d1b32 0x95c0e74c2f82d6 0x4c00a839a9c67) (w 0x3cea7f4c3b3075a 0x36b44344feb836e 0x219249fc93f1faa 0x28c49f8fd59b5a)) (q (w 0x2d3e2758b4e927f 0x12fa7f6c11919e1 0x30027f7c395072e 0x131449e88990882) (w 0x300603281229133 0x37f27f8c0431bc5 0x12146ea896f06a2 0x37c46fec45b1972))) (q (q (w 0x2f543f887f70b42 0x3a627f9c5691fde 0x18bc1618df10692 0x11f44cb84c1020a) (w 0x3fbc7f9895f0d4a 0x37406884bb09d6 0x15a42cb80d501c2 0x3a664fc88aa932f)) (q (w 0x3f526fec5691bf9 0x24fc7ef82df132e 0x3f8a49fca670146 0x6c4168810d0afa) (w 0x1ff47d78dca932f 0x37427eac6b30146 0x265c7ea8dd18672 0x265e53380dd127e)))) (q (q (q (w 0xacc2cb84bb169d 0x265e53380d1132e 0x10c46ac84e91b15 0x1ccc0aa815b0a0e) (w 0xce47d7816d15c2 0x1b9449445078ff2 0xacc68247338146 0x1fe428388b30e66)) (q (w 0x34405184bb132e 0x141e49f8a6701ba 0x38744838edb12b9 0xfa2399c33902b6) (w 0x18c7e64929882a 0x48c262893d00ea 0x25760878d68927f 0x21124cbc10f1801))) (q (q (w 0x30062838b4f9b5a 0x2b8437f87331b99 0x1cce2a8833902da 0x28c426861719d5) (w 0x1304119890499d7 0x213244cc899127a 0x28c675894d1f62 0x36c086893e920b)) (q (w 0x15ac675882901a6 0x3fac5fe493d8bbe 0x1fbc19c85510dfe 0x2414428856b127a) (w 0x141c426894d1802 0x1852283ca670146 0x73a482c5070d52 0x37f42d0493d9cc2))))) (q (q (q (q (w 0x24fe2b48bd5111a 0x141c35484bb17f5 0xd3460a4507920a 0x3dda482c37706e2) (w 0x1b5c2a888850dee 0x2fee4c080148def 0x301c31f8585104d 0x1ff436b8d7319da)) (q (w 0x185c7df4bfd9012 0x1d403888430fd2 0x2ff4359855113ee 0x33dc2838a6701ba) (w 0x299c06e8bfd0aa2 0x1bdc46c4c018a0e 0x300467b88ae8def 0x3745fe85510dee))) (q (q (w 0x259237bc50714ce 0x16146ac89659efe 0x22cc36b8ced180e 0x28c37b88bf0ff2) (w 0x1bde53380dd0a0e 0x130426185671fe1 0x10c21b8bce8983 0xbec09185a11be2)) (q (w 0x29bc08687050aea 0x2ff625d88ed1136 0x36ec1b382b31b3d 0x141c3728bfd0dae) (w 0x1acc37b8a6701c2 0xb9c01e822a8def 0x21941b883750246 0x58c0b385750402)))) (q (q (q (w 0x157c4b58361021a 0x1b5c6dd8ced0692 0x1bdc43d88b7117e 0x38406e85070146) (w 0x3b4a01eca6701aa 0x395c42641638a9a 0x141c42e86d70146 0x22146ce422b807a)) (q (w 0x217432c80a3109a 0x3a8237bc507007a 0x1bdc29d85910896 0x213425d822b19da) (w 0xf442e86d70146 0x14ec0b1422b8a0e 0x16843ba8bc882c7 0x1a3c14a45079be2))) (q (q (w 0x1bde2e584b68b23 0x1fd2442c7651821 0x1ac465047f59db6 0x2ff61b08c8a9793) (w 0x99a600c4470cfd 0x250429d864106ba 0x1acc25d8f951256 0x84c6004c118b2e)) (q (w 0x367c4b589a30df2 0x1b5c5bd82670cbe 0x1b9429d892e9803 0x30044a04c8b8e0e) (w 0x99c4b583670c82 0x1acc05184bb1916 0x99e6088c610b2e 0x91a600c44b14d1)))))) (q (q (q (q (q (w 0x183c7d64c118cc6 0x1a941604c8b8c72 0x35a634584be99d7 0x35ce3f484710cfd) (w 0x37f63ef84671149 0x387613a82d7070d 0xaa616b81890551 0x22aa256c4ad0bb5)) (q (w 0x19fa730c7e500e2 0x3dde22386410426 0x12da7d6cf951a99 0x3c009839f01f6) (w 0x1acc3228fe9002a 0x1acc2a88d089f63 0x3efe2548a0c9a13 0x33d476086d91fd1))) (q (q (w 0x3fa436c8cf49d83 0x32d4651865b0952 0x32d63598d230c72 0x18e47dd8ef10ff9) (w 0x34454d4fcd90a2 0x19fa7eac6b3096e 0x11b478d8fdf88a2 0x176c20584b69fc7)) (q (w 0x19fc3318b3c8817 0x3fae1938c4d08da 0xc9c59e8c4d1e6d 0x36747bb89a2864f) (w 0x16146764f778cbe 0x3fce1d18a309fe3 0x22bc7fac3bd1faa 0x33dc42e884311c6)))) (q (q (q (w 0x1a743598dcb1452 0x7fa6e5c54319ea 0x1a7c2568197183a 0x3e1c40789470d36) (w 0x18e4359833315fe 0x238c1de83e89fef 0x11b433186790c1e 0x22bc25b83a31fd2)) (q (w 0x3440924ff98d3a 0x183403a8ff91ff7 0x1b9449688af01fa 0x33dc62286b30146) (w 0x150c67a86d90c72 0x275e59e89d69ff3 0x3ff629d854d1c15 0x35740ff4fff9d82))) (q (q (w 0x1a6c36d8f331d4a 0x33d4760861d0c72 0x2fc07d50018a86 0x40c34d8d30a007) (w 0x18e467a8cbb128e 0xb4c3614d318c36 0x401e34e8d70a00b 0x2462804c61b1269)) (q (w 0x246627285430d66 0x332c37f85cb200d 0x35c2803c5430d66 0x1acc7f48fb11a8a) (w 0x4c1cf4d458a86 0x3ed4541869d14b6 0x150c7f48d451ae2 0x139480389349507))))) (q (q (q (q (w 0x2f361688bcc926b 0x3f4207ecc4501f9 0x18e4698842b1fd6 0x1e246ac4c458d62) (w 0x37a4341846d1fa2 0x1ac431c861d04ea 0xce470c82968f13 0x99c41b4d4585fe)) (q (w 0x148c2d14d7186d6 0x92c1ba500b88c2 0x1ce0398e32a01b 0x1cb2719c34d1d51) (w 0x3ea41fe8ba700d2 0x1dd406e812518f6 0x3aa62b485a11be2 0x210a7d4c3512019))) (q (q (w 0x3dba6b8c82b1ae2 0x20c4806c327077a 0x20e41d18fe90c0a 0xccc645840b1a56) (w 0x1a6c34e86d9066e 0x18e43598cf5128e 0x35c42b48c431a57 0x40344574d719056)) (q (w 0x238c78983a31fd2 0xcdc1998c8b0816 0x251c34d869d0db2 0x1b944978cf719ea) (w 0xacc31c86b30146 0x3c4e22c85a0925f 0x303c575500d864e 0x4034435886315a6)))) (q (q (q (w 0xa3c7ea8c8b1fd2 0x1a7431c897f0d66 0x1c341a489470db2 0x24bc2b48cf50d92) (w 0x212c4488f6ea01b 0x102c62683a30cfe 0x1acc19983371916 0x1a7434d89470c72)) (q (w 0x1f427b7ccf50db6 0x116433f82651756 0x3dbc42280fd0b42 0x1b24384864d201a) (w 0x24bc2b4863919ea 0x2b410e8c7c9757 0x15a46218baa98fb 0xccc1bc4bab925e))) (q (q (w 0x33d44a3869b066e 0x143c6eb4f6f8c72 0x2eac3028b811ede 0x24be3598d71125e) (w 0xd24082819f1f45 0x20c43868aeb15a6 0x12ec4968a8d1072 0x16425c0ca290d92)) (q (w 0x29bc56988f7037e 0x238c45783bd07d2 0x28a45c0864b0976 0xa3c6458fd50746) (w 0x33dc35980a30dca 0x251c17f8cf50d3a 0x2ccc15284b6837f 0x95c6b942a58d66))))))) (q (q (q (q (q (q (w 0x3fa433183770492 0x24b442e80fd054a 0x1a7467b86390dca 0x251c17f8cf50db2) (w 0x16445328cf48b23 0x24bc15980a3037e 0x6fc7fb8fcc837f 0x25047bb8ffc8567)) (q (w 0x6fc31c86b319ee 0x24b613281fe8b23 0x23641598daf10d1 0x2bfa497c1bf0b22) (w 0x164446c892f14ca 0x6fe0df82b310d2 0x37c43ba8de50f19 0xdc412888ef0b42))) (q (q (w 0x1de2159c56906ee 0x41416141f383e6 0x15d46ed459184f6 0x24be6f985328ef3) (w 0x2d92569c06b0c5d 0x1ac53a4b3380d6 0x2e065ea88ec96cb 0x6fa5d5c5691f91)) (q (w 0x193433e4d718b2e 0x1c2411986549ae7 0x37ce390877c9bcb 0x2f3a712ce250e1d) (w 0x1c3a291c5150a46 0x36ec46d4fcd86ae 0x39c47604fd591da 0x34dc33d84590892)))) (q (q (q (w 0x3fde31c861d04ea 0xfac1f3801f0755 0x38406a872ca01b 0xcf463889aca01f) (w 0x1cc4638c283059a 0x1c141e18ddaa023 0x167c6f88ef10aea 0x1b947f78b810b42)) (q (w 0x99e13383c38146 0x99c4228ff71ae1 0x32cc77887fe84cf 0x3bc43bc4ff790d6) (w 0x37c47fb88e31f92 0x214c44385a10b3e 0x28c372826711b6 0x3ac42cf42678456))) (q (q (w 0xf0c6d6885c8ef3 0x24fa1e1c2670ef2 0x3f0c0928a7501aa 0x24fe6f885a11fde) (w 0x25bc6ea83510ca9 0x13cc75487bb1bb6 0x1de44718bab127e 0x37c41e188db10a6)) (q (w 0x99c7f785a10b3e 0x15ac11580a30dca 0x6a40c88eea84cf 0xb3419589ad1d4a) (w 0x99e6b882670e62 0x2bfc28782ff1045 0xf0e36b863919ee 0xcac14284a70d4d))))) (q (q (q (q (w 0x174a253c6d7144a 0x3fa400780130742 0x20644068449002a 0x1acc13a8d370cf6) (w 0x13ac68384f38c72 0x37523bcc6050d7a 0x1de2411c48510fa 0x99c6b885970976)) (q (w 0x24fe7a5822a8ef3 0xe7a3bccd710ef2 0x3747ed4dd5801e 0x238c30388ae9d53) (w 0xf6c48e8dda9d63 0x2eac2cf85a11be2 0x208c45243db8ad2 0x16846f883db1bb6))) (q (q (w 0x2f546778bab0b3e 0xf0c758888f0ad2 0x181405186e51612 0x77a1edc77904ce) (w 0xcac4d68ea50352 0xf6c16681910e62 0x24fc13386051ae2 0x222c39442679ae2)) (q (w 0x43c0c287450e42 0xa6c114827d04fe 0xdc414b811f1fce 0xf6e18680dd06ee) (w 0xf6c3bccf710249 0x20aa1edc30d01ba 0xef451848239a56 0x24fe2a18822923b)))) (q (q (q (w 0x102c518cfeb1fd1 0x251c31c86b3066e 0x33d436c869d0d36 0x3fd44224bab8a86) (w 0x33d434e8bab10c6 0x28a40df8543127e 0xa941de8ff2927f 0x208c199869d10c6)) (q (w 0x24fc31c894719ea 0x208e51481bf0a86 0x6fc4118bab10d5 0x24fc1998c1c927f) (w 0x208c43589d704c6 0x208e0df85430d66 0x150c67a8a651b95 0x3fe249fc823037e))) (q (q (w 0x208c49f8cf514ca 0x3ae2411c1bf0a86 0x18bc3c1493f81ba 0x2eae22780ae94cb) (w 0x31ea677c30d06e1 0x8c1f44d2b81aa 0x43c1e284c49ae3 0x327e2438c9e9b97)) (q (w 0x399e1de8c331ccd 0x3a9608783c51551 0x9d469b8d5b1ffd 0x99c434861d0c72) (w 0x1ff42a88cf69ab7 0x99c0de8d5b07b6 0x3bae6d688d887b7 0xf6e6ad826707b6)))))) (q (q (q (q (q (w 0x99c1ed901110a1 0xf6e1338d5b1dd6 0x1b41cb868b1ccd 0x4344fb8cbf00ca) (w 0x1c8c4818a6c9ccf 0xf6a7a5c7510eae 0x29821edc8232002 0x29b4395482386b6)) (q (w 0xb3471f4a619206 0x29843b14a6d8362 0x3dc611583da9c7f 0x330c77586b3094d) (w 0x184c7998d5b1ee2 0xf6c2e18267037e 0x18e41208f34837f 0x26b41ed85c30c1e))) (q (q (w 0x6fc2a189471ee2 0x9643948766837f 0x17ec4f281fe8483 0x1a6c36e86df182e) (w 0xd8432c8c870e2e 0x72a1edc60f04cf 0x229c0bf80751d9a 0x1aec07b883b173e)) (q (w 0x215440088b714da 0x31d417f83150a3a 0x3f544748b91139e 0x236c476862b0c4a) (w 0x2bcc42a44a790da 0xf0c15a88e918ea 0x18ac312860f1c72 0xd241b882ff12d6)))) (q (q (q (w 0x21b446d88ed094e 0x20ec30688a6894f 0xad440549e596aa 0xc5442a88011d92) (w 0x23a45c8896b18ea 0x189432c89a30e36 0x23b42c488db0c56 0x231443684a711a2)) (q (w 0x29b671d88b6894f 0x229a579cac9070d 0x48c06a872b00ca 0x129a5aac88b023e) (w 0x129e47688db07b6 0x47a661cf4d11d9 0x1e6c54c8d5b81a2 0xa0c0828113022a))) (q (q (w 0x23944f284a69d93 0x129e47688db1986 0x20ec70b826b12d5 0x67c0e086050582) (w 0x189c09185f10bd2 0x361445341c18c52 0x18a431384d5076e 0x67c2f849e58b12)) (q (w 0x189c1db84d11c7a 0xa02661c5890c52 0x47c09180e50086 0x640e0869116de) (w 0x2c3c08281150f36 0x11f424588b71986 0x18ac70989e50d4a 0x1624445862903e2))))) (q (q (q (q (w 0x132626489728383 0x48c07180751cc9 0x132426e8105023e 0xedc1e0819f16de) (w 0x189c0f785e90bd6 0x229c303888b0c52 0x16240e084df116e 0x132603a88a68383)) (q (w 0x7bc5aa8757192a 0x3b2442a47578246 0x18a431385eb0eae 0x44c08a879b0032) (w 0x1d5e46284a7020a 0x129c3ab8607114d 0x30f419e88e88eaf 0x202c0cb8801136a))) (q (q (w 0x270c59786b910da 0x2b5c163480b8c56 0x21b445383610c0e 0x18ac31288e918ea) (w 0x21b24b9c6290c4e 0xf0a4f2c8ed17fa 0xcb437e4ad78c0a 0x25ac1b388010c8e)) (q (w 0x17ac0cf82c71d52 0x1b5c35889e515ae 0x189c405885512e6 0x23443ab88ed0c52) (w 0x231447684a70382 0x70465d88e48383 0x3c00a879a8383 0x3945f547578026)))) (q (q (q (w 0x22da4b9c8a71017 0x20ec42a89731bb2 0x1a424b9c2d5059e 0x35414880090912) (w 0x20ec03a812514ea 0xfec63a886d05a2 0x189431586eb1116 0x189c30385e90782)) (q (w 0x273c28e88a70c52 0x7044b988e511d2 0x48a148c4a7118a 0xfee03a896b1c9e) (w 0x3dc157883b032e 0xa4442a8283059a 0x229c30385eb033e 0xbfc45b88010d6e))) (q (q (w 0x273c375851d0a4a 0x189c315862511d2 0x7044b988e50c52 0xa4625388c511da) (w 0x23b414882ff1a99 0x21b47ca8afe92e7 0x167a4e7c8ed0dae 0xd245b0855f19e6)) (q (w 0x1b5c4b989cf06e2 0x22da148c8ed0522 0x41426f80750b9a 0xedc6c784d5114e) (w 0x20ec34e86090bd2 0xb4456088e510aa 0x18a431382d30596 0x3c3cd49738b12)))))))) (q (q (q (q (q (q (q (w 0x1a5c6cf85470026 0x1b5c7098b291aca 0x20ea4e7c58916c2 0x215414082cd1772) (w 0x367a140c88b03e2 0x31d475488e91d66 0x1a441b38b6f0502 0x1a5c352847d0592)) (q (w 0xf040cf8d8f0d3a 0x181c2f485eb076e 0x189427188e5114e 0x21b431486270c56) (w 0x162457b88b712e6 0xd9c4e7428191a2 0x16244d18b61089a 0x18242f4488b961e))) (q (q (w 0xb3c16688e51076 0x21524e7c6290c4e 0x23a44e7c9cf18ea 0xa0458783b71116) (w 0x25cc436862b0c4a 0xedc4e7428191a2 0x25cc436862b0c4a 0x122c26f84d49117)) (q (w 0xb3403a883a92e7 0x47c07288550246 0x222c4b988b7114e 0x23a2445c1050b12) (w 0xa0415b888b16c2 0x70414888d10b12 0x70625388ed118a 0x1c2a140cd6f09ad)))) (q (q (q (w 0x17aa148c86d06a6 0x129e31486270c12 0x401a445c61b1265 0x137c6d588191462) (w 0x2d7445b49cf8c72 0x1c41e38801139e 0x273e4538aef0fc2 0x22dc2a190011edd)) (q (w 0x1c44e786b116ba 0x2bbc1e387e11002 0x137c4af47e1914e 0x37445b88010916) (w 0x4944e7c0d101ca 0xb4442a883b00ea 0xa4445387e10596 0x23140e086270c56))) (q (q (w 0xf2c32d86028fc3 0x20ec46d81b10b86 0x180e453860d0c0e 0x21b24f2c65b1689) (w 0x14ac4008d2506a6 0x17a446d4a318a1e 0x22dc4b983b70796 0x18ac749870b1462)) (q (w 0x11b447486290c4e 0x1a5c26a46038c06 0x16cc28786e89463 0x23a4315862508da) (w 0x180e30188e509c6 0x180a56bc6110bf5 0x180e46281c10fc2 0xbfc208830f10a9))))) (q (q (q (q (w 0x21b2208c8e90c96 0xb22208c411200a 0x349c35287e1944e 0x18ac3cd81151b6a) (w 0x1aac2088e130c4e 0x18345d0441189c6 0x229c41d85d900ea 0x17c446d81b10bea)) (q (w 0x1a5c35282c9033e 0x189c26d84d7076e 0x3440ad45f18c52 0x224436811f02da) (w 0x41408a879b06a6 0x36d41d8879a8113 0x1a9435082c90be2 0xd24709808909ae))) (q (q (w 0x47c165895a8be3 0x17d6082835310da 0x17d46b285f10ead 0xbfc287852b1002) (w 0x18945a386eb1d26 0x104447286270c56 0x132409145f191d2 0xd4c43682d11076)) (q (w 0x13243138b468993 0x17c445b8af7020a 0x2b9c25844c991d2 0xc6c40080f502da) (w 0x17c617f881510aa 0x39442a82831989 0x22dc295811f1002 0x1e6c1a9886d0be2)))) (q (q (q (w 0x143c082811509a2 0x3a4c38583490502 0x189c31586250dd6 0xa062648e1311d2) (w 0x143c29580891001 0x2d1c3758e9305fe 0x136c45b84910eae 0x1894140897309aa)) (q (w 0x384c47486270c56 0xa0679387308113 0x1d4306836d0399 0xb2441d886d033e) (w 0xd24141883d1706 0x13460728d508993 0x4542fa8cc50f35 0x215414184c90226))) (q (q (w 0x3174295880109a2 0x18945a386eb1d26 0x70446286270c56 0x137c45b88a711d2) (w 0x70420888e50112 0xe1a044c603118a 0xf4c26e41d183a2 0x44c2498f090823)) (q (w 0x1326166828312a6 0xa40d482a10581 0x1e6c5ad87cb135a 0xa0c16689530992) (w 0x71479642a18d6a 0x4941bb819f036e 0x200443680df1ca2 0xbfc19f89ad0666)))))) (q (q (q (q (q (w 0x71614186290c4e 0x132629b85470ead 0xd2416481b701f9 0xa0c313862b0e16) (w 0x2d6c16582908be3 0x189c31581130f36 0x1f82148c6b50506 0x17c446d84a7033e)) (q (w 0x129e14186270c56 0xa443cd81c514d9 0x20ec25381150226 0x2e020e2c4c90542) (w 0x21544e7870b1aa2 0x1c1c313862b038a 0x180c04488c50382 0x12442138756838b))) (q (q (w 0x2f7c45342918d3a 0x181414884d5076e 0x16cc35f883b08b2 0x24ec27186a905aa) (w 0x22426481c511ca 0x12ba044c8c50c06 0x1abc5bc41c59fd2 0x2242af8bd48523)) (q (w 0x15c45c040898382 0x3612150c8d10e0e 0xa82213c6290c4e 0x127a0e0c1c10112) (w 0x129e17f82a19326 0x13260d4827515e5 0x35a22f8c41d0c6d 0x1b122facc6b0872)))) (q (q (q (w 0x50c09846038d56 0x33d2178c0c705e2 0xf4a314c6d90a6e 0x6fc433462b9a4e) (w 0x31441f546a190ca 0x42c39647578246 0x29d43f0c3fd020e 0x20f616889689003)) (q (w 0x20a43e7816f16b1 0x212c092807500e2 0x256e02e82c89277 0x264e76d8bef03fd) (w 0x273e32083370e01 0x289e42680a3109d 0x289c536cef10ff1 0x3aea573c0a3037e))) (q (q (w 0x6fc42c4af38b0a 0x2ba2587c84d1f72 0x3eba597c8bb05a6 0x165c1b58b0f1de2) (w 0x1bfc19c8a6c968b 0xdac2cb8b0f168a 0x3b6c1c44a6d8d62 0x2f2c1658333032e)) (q (w 0xe2472b8a6c8713 0xe047f18fe894db 0x2cf437a8ae30816 0x1a4c5ac8629066e) (w 0x150c1c4869f0d36 0x102e2a189470d3a 0x2cbc31c8ae115cd 0x29b425d83890816))))) (q (q (q (q (w 0x1f9448a88aa8713 0x2abc0df810d02de 0x1bd64a183868817 0x1e24205c40b0711) (w 0x2b9c62288ba94db 0xe24536816d0976 0x2fc5914a6d8816 0x2f0474382cb0666)) (q (w 0xe240b6840b14da 0x3b6c7c383868713 0xb2c5e58333032e 0x37439987fa8817) (w 0x3c6a399c6b301a2 0x2a047d74a6d8b0e 0x5b470c8124955f 0x2edc4c988b495c7))) (q (q (w 0x1a340908eb9020a 0x2cf46a280dd044a 0x1b6c3fc82ff066e 0x1bec4bf8ae10e02) (w 0x2b8c5368d590c8a 0x227c3068075155e 0x20cc43d86b10c52 0x283c45d497f909a)) (q (w 0x102c04488b112fe 0x350a4bfc6b10712 0x2a0c2c389731c26 0x283e24584df1c76) (w 0x283c42787330249 0x1d445047338c52 0x283c41a873314db 0xe24205897f0c52)))) (q (q (q (w 0x39da399d0010713 0xa0c4128e870226 0xe243998788904b 0x1cce16888248713) (w 0xb0c067835b0269 0x4d614584930226 0x161c26b85af191d 0x1e265ac8ac31cba)) (q (w 0x1e2434e8697186d 0xb0c73b82c506f6 0x1e261688b591aea 0xb441bd89691679) (w 0x320c57a86fe904b 0x1a7c34c86a5104a 0x1bd23c4cb590f12 0xaf61688289057a))) (q (q (w 0x3f4c1c382fd1285 0x3d1c09982d10dfa 0x88a099c2bd0c52 0x13541ce818b004e) (w 0x1a742d385af0de6 0xe1c76d82bf191e 0xb4409986db1286 0x4d4358811516b2)) (q (w 0x1e243148f4705a2 0x385c03e81e48267 0xe0c59e81a90c3a 0x3fc3c481150266) (w 0x3d1c5ac8aef0e66 0x1f616883890932 0x19fa07fcb3f0e15 0x3e843ed4133889a))))))) (q (q (q (q (q (q (w 0x1fec06f82d115de 0x1f41c480a31e8e 0x1f41c480a31142 0x3945e0884e80fb) (w 0x49209ac0a301a2 0x1f441a813514da 0xa5a09ac3890146 0x2cd215ec0e51bbe)) (q (w 0xaf607282bd0d1e 0x7321c1c80b1155 0x31e40aa45a7934e 0x3c76d81010daa) (w 0x102c24c8629002a 0x191c322816d0712 0xce437f86db15c2 0xbc04746d58d62))) (q (q (w 0x137463c815702aa 0x161c2dc846f088a 0x191c34e86db0daa 0x2b840b686ff0c8a) (w 0x1ac409a86290672 0x29345628830805f 0x5bc0abc125011f 0x24ec15e83888c8b)) (q (w 0xe24205802f1402 0x152c500893a805f 0x1b561c4840b005e 0xa5c17f8e430715) (w 0x612379c49f0d1e 0x1e4414b8749062e 0xe9c1d2868f0902 0x10d450584a3093e)))) (q (q (q (w 0x361c3f68831105a 0x11bc5d584dc8deb 0x1d41be8f930b0e 0x4940ab805f1f02) (w 0x2a1c379849f08fa 0x2242a386d50dea 0x280428781350c52 0x1f4205802f0a96)) (q (w 0x280432283890146 0x1f4205802f0a96 0x2f04500402f8712 0x28c6ac407d81a2) (w 0x4c1e940899832 0x161c68a4135888a 0x1364281859286fb 0x133c1ea438989b6))) (q (q (w 0x19941e585fa8817 0x454089839a899f 0x3a84600871a8dab 0x48c00d811e8de7) (w 0x1bd618983768037 0x2ed43af473384a2 0x16245b047899766 0x25a62e18ad69277)) (q (w 0x25fe750805d1c71 0x3fa4507c541095d 0x2a0e35b8f9314db 0x346a557c3191f11) (w 0xff2561c6990d4a 0x7c4d24ad78a26 0x494251849f007e 0x3dc4ac4ae1823e))))) (q (q (q (q (w 0x44c06749598d76 0x1352571c4930516 0x5a573c39d073e 0x147429287a70fd6) (w 0x1dc4334aef8a1e 0x2c3e30885d895eb 0x15ce242857311ed 0x5fc3448a730bad)) (q (w 0x2c8e187829b052e 0x2cbe05181bf1165 0x2cd62c7858d1da5 0x2d1642781bf144d) (w 0x1aac2ec8d031419 0x18e45e44b558c36 0x2e8620d8f2496f3 0x268a5e4c41f0a5d))) (q (q (w 0x3647394bef8b12 0x3006241849e97fb 0xf4c4b94c3781b2 0x1a7432f8410987b) (w 0xf4a622c7190e36 0xbfc51c4c79888a 0x28e424f4c83893e 0x330e0688c82992b)) (q (w 0x2bda679c56f0b35 0x14d42db4d038b12 0x160c61e4d158b06 0x28e45564c3d8812) (w 0x15144ac4a398a56 0x350e7bc8a6892b3 0x11346a2c3610e35 0x4826b4c58907a6)))) (q (q (q (w 0x1ad461d40418082 0x38c3954c3b8506 0x137c6444d6f81ae 0x32062708c809b0b) (w 0x3c9c16081d11c45 0x1e9a0e8c2d70506 0x1d42e642d789a2 0x36d62c38d269b3f)) (q (w 0x1bda6efc5831a4d 0x1bde340867f0d6e 0x1b7436f8fab0bf5 0x33b432c86170d36) (w 0x48c33b81249c33 0xb340d781dc8cef 0x358e23c8d629c47 0xc741298ebd0dd5))) (q (q (w 0x270c02c8af084a7 0x1c8a71ec2830596 0x113433e472381aa 0x118429085a29c87) (w 0x39461e589e49c9f 0x7d4108821b1bc1 0x395e01c8fc09bc3 0x23cc732c6ad103d)) (q (w 0x13844fc88cc9ce7 0x32ea743c843115e 0x18ec2e94e9385a6 0x9861308ac89d67) (w 0x39ce4798e871ce5 0x1b12743c5670989 0x1b1646c84e50d5a 0x122c01c80351901)))))) (q (q (q (q (q (w 0x22bc78087049903 0x188416a8aa3119a 0x22fc73988f30d8a 0x1b160c987be8c43) (w 0x39dc739c28903fd 0x170c0d988429d73 0x22bc3028eb10c1a 0x3fa45078b7e9d7b)) (q (w 0x1adc24585870b06 0x3af43628842941f 0xb22362c8af0c1a 0x2a3c0d881ff05ee) (w 0x2a3e0898c170516 0x210c75ecbeb115d 0x384a764c0d10322 0x2dfc07d8abd0896))) (q (q (w 0x12ac2a6853b0aa2 0x2dfc1e68cce957b 0x3bc2a7853d0f7e 0x2af447a831b1012) (w 0x210a55ec85d0956 0x254a766c0d117d6 0x1efc766cecd05a2 0xc6c43a880901de)) (q (w 0x3bae42e8035061e 0x894780c6391851 0x1b40c687250ebe 0x3f9c5f581251086) (w 0x3ec01d8ecd10ea 0x1adc44d88ed0f7e 0x3bac47a827d04fe 0xa6413d8035157a)))) (q (q (q (w 0x5fc068885d0536 0x6341688e76957b 0xc3443a8beb1086 0x2af405f80ef1012) (w 0x217414c829b04f6 0x22bc0bf88bf1d92 0x112c7f44abd81a2 0x122c62d84d909f6)) (q (w 0x13fc7288fe898b7 0x1b1462d80c90d4e 0xe435b848b1d62 0xe436a4ec98b92) (w 0x1adc55e848b096a 0x114426d4ecd917e 0x2ffc2cd4eeb889a 0x374c0554bff87ce))) (q (q (w 0x994122879f0122 0x19b429e84fb03ea 0x116433c8eeb1322 0x22bc5e287e917fe) (w 0x143c2e883a31a36 0x316c3108add1d92 0x12d425980391d9a 0x22fc35b8abd0916)) (q (w 0x23645078af68123 0x24645f8ecd0122 0x118427780b31c19 0x1efc032806d08b6) (w 0xf3c1f483e71322 0x23b426e83b70796 0x283e01c83a31136 0xe8c5ffcc4f07d1))))) (q (q (q (q (w 0x346e45f848b115e 0x8940d284ef1e3d 0x11344be85ef1322 0x118413b867d0c9a) (w 0xedc1f3845908b6 0xe8c44d88ed09ba 0x1d4032884311c6 0x2f143f485d11a36)) (q (w 0x23641d68a0f0746 0x122c457809109be 0x11643414991917e 0x9dc72d8842941f) (w 0x283c2d04d1b8492 0x1fa446c817f1a36 0xe8c5e285d10abe 0x137c457899111b2))) (q (q (w 0x2a3a2e8c091117e 0x1b143068843031a 0x1adc2e485d11d62 0x172645f8621115e) (w 0x3b0c421821b151d 0x3ac4362860d0b86 0x21d22e8c8af0d6e 0xc6c18a885d1752)) (q (w 0x22344a746c585fe 0x72c72d8227040a 0x1945c3499180ea 0x2e1e3c88a0f8e4a) (w 0x226c47685a308c2 0xa6406a80e1086a 0x2644421819110ba 0x202429e8b7f086a)))) (q (q (q (w 0x1bc436686cf0d8a 0x18e447a86e91d5e 0x5fc44d88ed0c6a 0x2f742e8850f115e) (w 0x23642e48abd0d6e 0x22fc310809109be 0x19402281228d8b 0x1ef43ac8d970d9f)) (q (w 0x17b42f482310cae 0x157c5dd84dd076e 0x143c24581bd0b3e 0x19f4121897c9323) (w 0x168c2af845909ba 0x67c12482c90b3e 0x122c0bf81cb1cb6 0x210c03a86a30a1e))) (q (q (w 0x16fc76188e31322 0x2f742e886c50ba6 0x137c46c86b70b92 0x22fc3108abd0122) (w 0x313c2f446c5915e 0x19e42cf864d0abe 0x174c76185bf11c6 0x122c362842f084a)) (q (w 0x1adc5ee85d10a1e 0x137c46c85c9157a 0x172645f86210122 0x48c01180b51005) (w 0x1d45f58a4107d2 0x187426e8843076e 0x168c2cf84610abe 0x22bc245817f1136))))))))) (q (q (q (q (q (q (q (q (w 0x181404884df11b2 0x17242e78bdd0a1e 0x24655e88bf0d6e 0x238a2e8c0750ead) (w 0x2462e4860f0122 0x2442e4c1051715 0x44c5c646c5915e 0x1b1442181931007)) (q (w 0x14f400740918122 0xf2c55d46c58a9e 0x122c2c184d69323 0x2af616883689577) (w 0xdda5c6c5411ec9 0x22ba5ddc20f0412 0x210c4fb8c4f80ea 0x346e04888cd0322))) (q (q (w 0x1efa6e9c2fb11b1 0x3b6c02d8f0d0192 0x38360c682d11b32 0x3abe05f80c702a1) (w 0x1efc0268053014d 0x8643f481691d5e 0x210c0ce89a10422 0x41477888091c1a)) (q (w 0xc6c14d405390ba 0x9d41c24ec981ba 0x1c121c2c2d11db6 0x1fa46258ecd9ed2) (w 0xe140b6816911b2 0x23b40ce805311c6 0x6fc47a8ec91012 0x14e42e857502fe)))) (q (q (q (w 0x1c942d084370f21 0x1845378c4b0e0a 0x5a409188d90fd2 0x15d444d88ed02da) (w 0x140409b4385919a 0xe144808eaf02b6 0x41402981f70432 0x6fc47a8ec91012)) (q (w 0x354068817f119a 0x2adc42e8a8701c2 0x45c40b86ea80a7 0x210c745872d070b) (w 0x245c261843f0326 0xa54344868f04fe 0x6fc47a817f1136 0xbfc42e8105119a))) (q (q (w 0x22fc3108d1b00a6 0x238a280c0910032 0xe1460b827f1cfa 0x37bc56484c3087e) (w 0x2024344868f122e 0x45c76482950a1e 0xe401a85010c0a 0x23d40bf889b0032)) (q (w 0x217408288cd037e 0x24468d805305fe 0xe12280c8bf0c42 0x3842618e7d087e) (w 0x1a24347827f122e 0x238c1c2c2950536 0x85c280819d1c1a 0x346c42e805305fe))))) (q (q (q (q (w 0x23d40bf889b020a 0x22fc04888cd037e 0x34740b340538c42 0xd243f4810d0b42) (w 0x23341c38fbd14de 0xb441e388d904ea 0x23d442e8ec91012 0x14060bf88cd037e)) (q (w 0x140410b8f311591 0x2174764880905a2 0x5fc46681bf11ea 0x72c08c83848a03) (w 0x264c302819f11c6 0x1bac31a85d30592 0x1a2406886b71bde 0x3b6c6c9850f04f6))) (q (q (w 0xc9408b82950536 0x202444d82ff042e 0x6fc47a885d1d92 0x2682192c84302fe) (w 0x24060b487e9021a 0x56c28785451ba5 0x23d476488091202 0x482480c17f037e)) (q (w 0x2404068810d189e 0x14044218d81064a 0x3bea192c8cd10ba 0x1aec086811f01a2) (w 0x14c19288cd0596 0x14e0488621117e 0x1da4087874b04b1 0x8a43b1875b0e56)))) (q (q (q (w 0x1caa192c37706e2 0xba411787630172 0x73c0e4806b06ea 0x5fc44d88ed1d16) (w 0xba41b845018d1e 0x18dc3d68729060a 0x22fc0df88f511da 0x14c43a8091119a)) (q (w 0x188c45742e98c42 0x92c174841d0832 0x21d404888cd0a02 0xba63108f9700a6) (w 0xba41288e5b115d 0x14c43a817f1f2e 0x227448b42e98c42 0x8a43b1872b021e))) (q (q (w 0x107c5dd837706e2 0x9f414d811701c2 0x64442e830f04fe 0x226c47682e91086) (w 0x22fc0df88f502fe 0x14c43a8091119a 0x2e43ae42e98c42 0x140205cc24b0ebe)) (q (w 0x243c42180b91f2e 0x217440486bb01ee 0xbfc1898305062a 0x1a2417486eb18ea) (w 0x22fc0df88f511da 0x14c43a8091119a 0x183472d40b98c42 0x167c21c846885d3)))))) (q (q (q (q (q (w 0x346c42e441d8b46 0x23d40bf80b91a96 0x14c43a88bf037e 0x14e3108091119a) (w 0x3712048c9031829 0x10541d540b98a4a 0x127c1d18da688d3 0x160c6b245018942)) (q (w 0x1d2e1d18b228c43 0x227635585c3161d 0xa6a480c0971aa5 0x2aea487c2050406) (w 0x137c2598cdd2006 0x264e24886b70a6a 0x18da537c2b70e35 0x1e4436686e91b66))) (q (q (w 0x1ebc28e846108b6 0x2c8e7538374961f 0x2e2428e8b0f0b45 0x147441085a2961f) (w 0x10cc2a08b1c989f 0x174c30e86731b02 0x18ec35b84bf0bb6 0x193461a868b0b7e)) (q (w 0x18ec30e86828ce7 0x22447f48672963b 0x214c20183ff1096 0x181403b884d0cb2) (w 0x11cc30d86828ce7 0x346c33988589a37 0x19ce239867f0d06 0x13ec22384251da5)))) (q (q (q (w 0x916122809c9a37 0x143c2a182fb10a1 0x1c1c6ec884f1426 0x1d45ae4d1d90b6) (w 0x20a4426884b1aa7 0x268a6d3cd1d07f2 0x14fc769858f0cd6 0x369c3f78a5b065a)) (q (w 0x1c1c35e892503aa 0x216c68e8a270dae 0x249612181fe83ab 0x216a0eac92703a9) (w 0x310c6984d1d966e 0x75442e8569128a 0x75668e82d510b6 0x3b7c4148beb1095))) (q (q (w 0x2c07d4d1d9402 0x2134270881e9b4f 0x75442789451a3a 0x347419c842a9a3b) (w 0x172c7dd4dd390b6 0x122c2a884af13e2 0x251442d8dd309c2 0x172e68e81d5109e)) (q (w 0x14fc1328d5d1da5 0xcb454a85530f9e 0x10ac081861b05fe 0x347476f882909c2) (w 0x211442d81d5109e 0x251440f89270b96 0x11b42398ed283ab 0x216c8048a2684cb))))) (q (q (q (q (w 0x207a196c1d510a2 0x214419684e3128a 0x2a9c42541d583aa 0x87c492432d90a6) (w 0x172e17786830d02 0x3432492c64d18b9 0x5bc0b687cf1402 0x34761e78cce928b)) (q (w 0x207a066c0cd05f1 0xb4c42c481f8d56 0xb4c65d885885a7 0x35762b8885c85a7) (w 0x98656c826118a9 0x25a42fe805d1a85 0x1b8a4b4c6110b86 0x142e17c86a70a16))) (q (q (w 0x15f462e8af9097d 0x11fc133885d0dc7 0x170c051885b0c0a 0xb4c03b860910a6) (w 0x2be63078aa095b3 0x1a2c4d28c6b0b39 0x49415d850f00c6 0x37ac03e87010fde)) (q (w 0x296442d8dcf0c7e 0x2cd442884131772 0x213c42a855f0b12 0xd84169860915b2) (w 0x15941b9407d90ba 0x211c52c8b8f0872 0x10a452842bb90aa 0x11cc2dc838b06e7)))) (q (q (q (w 0x190c15d8851128a 0x1b7432f8ed30826 0x3afc38d86930d36 0xd8403e8afd1d76) (w 0xaee429885d06d6 0xaec137807d1855 0x2cd203ec85d10a6 0x1f432c8c8715f2)) (q (w 0x351456c884f10ba 0x1f642e807d0cb2 0xaee5a3815d18b9 0x10a61318b3d1f0d) (w 0x3b4a067c28d019d 0x1a9a146c6b714da 0x2fc06184d70a0a 0x316c06486a68187))) (q (q (w 0x30c25984b509fe 0x30e2e186b70916 0x3fa4064c63b1d85 0xb240fb8abc896b) (w 0x305c1458a8f1aea 0x3f743e387070362 0x44c2e186b70366 0x18140d98fdd0f8e)) (q (w 0x170c425860d1052 0x28b451244ff9612 0x141427f885c8a0b 0x6cc7ee87c71dca) (w 0x18342e186b71052 0x1814245884b1612 0x30e00680c289ff 0x6cc7ee8a8f0f8d))))))) (q (q (q (q (q (q (w 0x170c35b860f1dca 0x15c464b8c5c8a0b 0x30c03a84df10a2 0x1764769884b0746) (w 0xde40ce863b124e 0x39442e186b709fe 0x3428288290c1e 0x25165ce894e8b3b)) (q (w 0x319444681cf170a 0x1d426f88510ae2 0x5fc42584ef0186 0x174c65083a31fd2) (w 0x211c2ce82010c7a 0x170c35b84ff10aa 0x1414414860f1ca2 0x72c4ed83e88187))) (q (q (w 0x67c42583b700ea 0x177c42e8ec71d42 0x12da2cec60f0b86 0x274c0ce850f006a) (w 0x176442d86350c7a 0x177c35b8ecf1d86 0x2c424edc60f0b86 0x1f1c512c3cf0372)) (q (w 0x30c24589db0766 0x1adc28288290b3a 0x35241e940c389fe 0x2e746fb450598e6) (w 0x72c0e68bf10406 0xedc36a84da8b3b 0x1d41d184ff07d2 0x1d4c36781a493b7)))) (q (q (q (w 0x13d41a887910bd6 0x1c3c2cf8df10d0a 0x19f432685710e12 0x2f143e7827708e2) (w 0x400442883c310ba 0x30c4298855108e 0x212c21a81bd0746 0x91227ac4ff0c3a)) (q (w 0x194392424588aa 0x143c501445580da 0x29a2516c8510d9f 0x2c24528cea112fe) (w 0x28040388b5e94db 0x1f3c42582650a72 0x21344278a2d08f2 0x2af60828914951f))) (q (q (w 0x2a3c42582651aca 0x28b42d684790f9e 0x14d41324a8f9a36 0x11246ff4ad9951e) (w 0x183441484251da6 0x217257ccb091096 0x2be42048a6d1cda 0x2b64428850f08b2)) (q (w 0x29b654784ff109e 0xedc547c07107d5 0x213403b884f09aa 0x212c3e7853509fa) (w 0x11642d6847904ca 0x28b65168a6d1a36 0x242a536c3a50945 0x242e22484451222))))) (q (q (q (q (w 0x1b3e3678ad910a1 0x2446270848b09a9 0x19fc56cc249133d 0x1b243268cf5145a) (w 0x21141a9870d0e1e 0x18e40ea8859005e 0x28045704a2d90b6 0x2cd46764af990aa)) (q (w 0x316e2b88f8496bf 0x35da635c57113c5 0x9e47074c7387fe 0x197c2c789a2992f) (w 0xe9c01084a09a37 0x2f5c78e4d43830e 0x35963078e509a93 0x16ca6bacde50e19))) (q (q (w 0x116c2cd4d7784ca 0x3c2c62e4dcf8ada 0x23f449082e30dd2 0x1ec5be4dd38d96) (w 0x170c30981b296fb 0x16ec36785b68367 0xb4c35e84ea9bcb 0x2da45ee4deb8b2e)) (q (w 0x2404055816901f6 0x143c4eb81f5012e 0x442d0859f08b2 0x3022480c6b30016) (w 0x2da66ae8c2b1f2a 0x15c442e81151ad9 0x2b7c42e4d5d9bd6 0xb4408a8d6d058e)))) (q (q (q (w 0x2f1256fcdeb1aba 0x1c401d88470cee 0x126442580b91adb 0x15742af8b688173) (w 0x24025b4c6b31096 0x2da43e780791aba 0x216c2768deb04ea 0xb4c35e859715be)) (q (w 0x18340d988289203 0x13cc4224adf9612 0x13ce493861d09ea 0x15c427ac7250a0d) (w 0x2e144b78944924f 0xd4c1ba8371040a 0x1e2c1e449458ae2 0x376c1f486cb18ba))) (q (q (w 0x1d8439680db0046 0x48c78880b50912 0x1e143b883fd024a 0xb4478743c98f22) (w 0x17c03a8829035e 0xec42a88470792 0x25347e24489970a 0x1fbc42d834902d2)) (q (w 0x1454289851112de 0x9e428785710912 0x215422d8945108a 0x37c42cf8adf108e) (w 0x26ec2b8855d0f9e 0x44c16244898976 0x2f7442647618516 0x3b6c3f78ab90a3e)))))) (q (q (q (q (q (w 0x2c40c58be902d2 0x1ec6d0802703ba 0x9e28787610f8e 0x149442d894d13ad) (w 0x2c0a3b8c50f0a3e 0x15944a7478584f2 0x2c0e07a8fe495bf 0x34a43cb80bf0739)) (q (w 0x30c42c4b699222 0x36862878a5c9abb 0x161c6f5c5411da5 0x339c27d8da110a2) (w 0x13cc0b14da18916 0x193423144f390b6 0x214413b861d0cfa 0x1f3c27989d30c6a))) (q (q (w 0x212c4ed8bc51052 0x376442c84ff0766 0x2144367850f0746 0x32242458ce71b42) (w 0x1b5457b44638916 0x122c6d08d850766 0x31cc26b446388c6 0x122c14687070916)) (q (w 0x344543840307fe 0x1224425428d88c6 0x376442c84631606 0x276e0088da689e7) (w 0x34408f81051525 0x3042864a9388c6 0x1b427a40c1895e 0x2a4c2af81071096)))) (q (q (q (w 0x1fbc08f8125007e 0x34442a884709e6 0x161c76944f388c6 0x41457b4a938b06) (w 0x2a4c23180d1023e 0xa3614684f310a2 0xa3426f89bb10a1 0x39740b48baa88c7)) (q (w 0x137401387ef0362 0x9cc39282d10a0e 0xfc083805f00da 0x4944228829020a) (w 0x251450c8beb023e 0x116c3e785710912 0x118c22c846108ce 0x212c2458855108e))) (q (q (w 0x138442c84df10a2 0x20941c34273851a 0x1fbc0b48b7c88c7 0x9c3e381a90ee2) (w 0x211413b82d10226 0x116c4a287cf1052 0x37c42ae8b8b08b2 0x15c424489bb1432)) (q (w 0x9e0828855108e 0x212a279c20506e9 0x216426f8851004e 0x1dea013c28d09c2) (w 0x5843e384590126 0x17c2b884891376 0x1cf405b80b30fde 0x48c0328499108e))))) (q (q (q (q (w 0x212c48a87cf0036 0x138442c84df10a2 0x37e2049c273051a 0x5a4422857106a6) (w 0x211c3f7873d0126 0x48c032801b0932 0x214413989150f9e 0x24e146884b09be)) (q (w 0x19404980d3124d 0x2154423801b0246 0x137c42882731096 0x11a41f44093851a) (w 0x1c94023877b87d6 0x21544238c410efe 0x46444680b50932 0x137c42882730126))) (q (q (w 0x212c270885909fe 0x30e45ee4825851a 0x216c39286b3008e 0x167c5a885070a1e) (w 0x13fc4258855108e 0x138442c84df10a2 0x34406d8825051a 0x9cc0498119016a)) (q (w 0x42c33b8bfe904b 0x9c0498119104a 0x122c24c884704e6 0x138442c84ff1096) (w 0xeb45ee4027851a 0x9ce35b8bdc8127 0x25bc47e87711bb5 0x2154423834906be)))) (q (q (q (w 0x48c08583c88cef 0x1fbc7d18d088ee3 0xf242ce8775033e 0x2fac5c5810b016a) (w 0x275c41e882900ea 0x19dc2878b850d66 0x211c42a8945108a 0x26ec50c8df108b6)) (q (w 0x2043e343c98932 0x17c22a80b10166 0x1fbc3c8877102d2 0xf2442d8b510a26) (w 0x9e422c8a19170a 0x26ec22d8945108a 0x1f3c42388551be2 0x133425d84890aba))) (q (q (w 0x216427f80270abe 0x138442584df10a2 0x16347d84027851a 0xcdc1ae8b611efa) (w 0x1acc36b892b0df6 0x9c42e852510b6 0x212a040c7ef0a1e 0x1f3c22c83b7151e)) (q (w 0x25cc6f285b302de 0x9c42e84df0b12 0x2f72146c2d309fe 0x1f1c1e4c6b70766) (w 0x9c75d885c8913 0x19de58184888b3b 0x2cc3b8c4550245 0x3b4c21a87910cee)))))))) (q (q (q (q (q (q (w 0x211c082859d0dba 0x212c013885d10aa 0x2f7434987728b3b 0x1e4422a83e90746) (w 0x21544238435089a 0xb4c27f802710ba 0x1b744c04677876e 0x212c05986771da6)) (q (w 0x21742ce84dd1606 0x2c0c244848b004e 0x24045c588288b3b 0x2ba33bc10500b2) (w 0x1f3c22c816904da 0x1d405c812f0eae 0x3b4c41486dd0a1a 0x15c1e680511202))) (q (q (w 0x349c33b84dd00ba 0x216c27f848b0b3a 0xb4c013885d1966 0x9b6425828d10a2) (w 0x1f3c22c8169137d 0x20a403a80b90eae 0x17402b80511202 0x122c693867709ba)) (q (w 0x2174659885b09fe 0xf4a05cc2d3004e 0x30e1ff82d30186 0x30c26e81130911) (w 0x212c13680b91606 0x2e614688510916 0x2c0c03f800d02a5 0x260c05680b10096)))) (q (q (q (w 0x1f3c0b4808704f2 0x21442d0855d08b2 0x163459a855f051a 0x2e4425802710ba) (w 0x32cc42d85210a26 0x217414688510102 0x3932040c50f004e 0x2fb41ba8377069e)) (q (w 0x3fa431d84328173 0x11643e780c3810e 0x14943f785a10aba 0x21442c6858f0abe) (w 0x9c42e8b350b12 0x216a0a9c84b0a1e 0x217459a815318c2 0x1b5c3c34153804e))) (q (q (w 0x9c630885c84db 0x2da42e0448990b6 0x167624584e119be 0x54c28784df1aed) (w 0x21c02b80aa8cef 0x1f3c13b84dd08ee 0x3e84414810500be 0x2c0c5f5811f024a)) (q (w 0x14943f7884b01a2 0x122c201867710a2 0xfa2043c1530912 0x122622a812318a2) (w 0x21e28780870125 0x21a2dac16b0b69 0x116c63740878d6e 0x42c39287910ee7))))) (q (q (q (q (w 0x1acc1364787820e 0x31942448790904b 0x2f743e383a30166 0x21544238b030792) (w 0x216427f884b0916 0x1adc28781530b3a 0x5045fb83e68913 0x29e05580a708b2)) (q (w 0x29a446c9511c51 0x4bc446808504e2 0x15c76986dd0a1a 0x13741db83cd00a2) (w 0x12246b687cf022a 0x214429085130d6e 0x21c27f848b0932 0x167442c884b0272))) (q (q (w 0x143c0a9882510b6 0x30f2053c02710ba 0x19dc69386dd16be 0x217424580a709be) (w 0x29e0a98087004e 0x2144292882510b5 0x143c0a9802710ba 0x264a244c0a70fde)) (q (w 0x1e4233bc489014e 0x1464069890188aa 0x216c08f81230a5a 0x3b4c21a844d17de) (w 0x21c42a88470cee 0x54c4b980a70fde 0x9c42e8b29020a 0x212c24484df0916)))) (q (q (q (w 0xa3429a8dea810f 0x1b0c2f98a6e814f 0x2444694879713e2 0x217442c86ad09c2) (w 0x10b41da4153804e 0x38439140338066 0x122621b85f4851b 0x84e17782131fad)) (q (w 0x23c090451983ba 0x14b606e87fa811f 0x8342f88c6908d1 0x112c6244469804a) (w 0x42c7b1444b94d2 0x48c12885f1820e 0x38822f9c37106ee 0xd2c39445f5820e))) (q (q (w 0x6fc43d4677869e 0x12544c746c3912e 0xaac15c872e892b 0x90c16442b98506) (w 0x29a2121c1b715aa 0x442e185ff089a 0xad415547238926 0x1752155c28305de)) (q (w 0x23ec14f85d91b7e 0x3435c85c30a12 0x32c249848f0d3a 0xaac39185fc8197) (w 0x1ae42e180c50196 0x11340898a68818b 0x442ff85fd0592 0xa0c06286a705ee)))))) (q (q (q (w 0x3d02065c6b90b86 0x3c405f88fb0546 0xbcc17b80cb0572 0x170c06286a705f2) (w 0x1fe2062c6b90506 0x7fa065c865062a 0x1ae42e181b71936 0xa8c770429f818a)) (q (w 0x2fc12182c503fe 0xa7c06286b90506 0x87c15742a38b86 0xaae35c81970baa) (w 0xae645e8d8d1195 0xa8c1558f3503fd 0xa0c2e180c5053e 0x66c7a08a98818b))) (q (q (w 0x26e43e2429f8d72 0xa8e3d387c10f7e 0x22c43fd8ac516b9 0x11f426182ef906a) (w 0x7fc51a86e10d4e 0x19c415780ab001e 0xec4016863d0cde 0x17642ea8f410066)) (w 0x6e402a82a30336 0xa0c2ff85fb13ca 0x170c60b80c50d72 0x2f9859a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,1805979735667294212),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(13,180229),(19,968391029953650740),(23,16980385985),(25,14228693133),(30,1139537711398051893),(32,21441953300487),(41,139649050722388),(42,13825794191),(57,3837251565841264443409),(59,66527433515093),(62,7121253929659750842409),(64,7933059324530689548340),(67,968391029953372212),(68,9335034403677772824780),(69,66498484113164671900614789),(71,92368640589844),(72,2150098845719447346883893393530886),(73,9003002018100078551188),(81,16979255381),(83,68010010412654569465479220),(92,309517049676330112222436532272),(96,340322912878049595222113151707324710297734),(97,544759511601986155631854461073),(98,127558852452499),(100,134155922415812),(101,7822284264151601283133),(102,9003029039148019703963),(103,7748474768760792842387),(126,139102986346670),(127,4685968447862754230310),(129,1139547609687818408),(139,563000534983155748),(150,66196437058138960729112723),(153,1062963875161890992),(154,1035947775090065607),(157,1480779323962796200058799742124041),(159,4612122900578537996300),(163,467994533489602041545992814728),(169,8191322759756994510900),(171,11275468820),(177,9335047913926496256052),(187,2150098844208105591415719610859524),(188,8302007728900605714580),(189,1062977067220328529),(190,32040297801484556246286402),(194,1315075283132653572),(195,1315079681447600132),(210,1324083581899038726),(211,88859885123832280323784710),(217,127008022798471),(223,139102516093015),(224,876630),(226,73752592545788292178264270),(232,1098984424702648489),(233,9187550532977523703905),(234,136901278269492),(235,69826370871355),(236,68723839320093),(246,124809201172684),(249,1436706559140151340),(252,32039670463549668084514857),(253,864795044384989340),(254,8486371573100229017768),(255,12483674284),(265,12819341489),(277,139103724535895),(288,32038674262801896899411984),(289,1044962119089774742),(290,16040190086),(294,14610298719827592028177),(295,4362461201),(297,309521885895968766771362668552),(298,35738154803217),(304,869295893890965649),(306,1013429776953016372),(307,140203303690433),(310,1148557009576771804),(313,990910129817288852),(320,12953493673),(326,1769950940997263366),(328,16711876789),(335,70126036420834097070751877),(336,414377898989232148),(337,628941247699032905824571785286),(338,626468994619286456834972950709),(339,846777897163456660),(340,73751596286481079238762665),(341,8560307163234766790804),(344,828761848849604741),(345,2576128492271751800856476037488669),(348,9298122900026425917462),(349,69827377872919),(350,139102985560117),(361,106114952658996),(363,64078455492399793659437109),(364,116561924366485),(370,88255421988844984502124548),(372,544975690307805220),(375,7896161319038137532502),(376,103914654621847),(380,345765437089342521705592190534751376424982),(381,6510313559),(392,14905446628856040898589),(399,269902967459890680502558244892),(400,307041168527758110209454997532),(402,17614035677213385455411782785823817732),(403,9335115465172194959549),(406,1035926878865252404),(417,8486511172590022500448),(419,1135011022027219100),(430,140200686117036),(441,73753182877630196144906413),(444,73753182904654541010337960),(446,8302007728900203085969),(447,2576175541549621358745259415650348),(449,1116958683990237225),(450,309516142871230884815804071958),(452,76775054659769705311027350),(455,106115489931424),(456,80273342496835),(461,108311694327940),(462,109411205955716),(463,116008275722372),(464,124804368744580),(468,1459208065542299652),(469,1459212463857246212),(474,116561924366468),(481,1148557008770441281),(483,123708011643037),(484,990910129816895621),(488,140204444541154),(489,126457663250566),(490,126458200121478),(492,105561505751093),(493,17114652865),(505,106114214789277),(507,83019436843093),(508,2039977),(509,9408641212894683930665),(510,15053020595190753755202),(512,112709740839044),(514,2150158270771006118239077111218180),(515,113809252466820),(517,1035947224662728838),(518,120406322233476),(519,68723436593188),(520,69521425950599287017750662),(526,12396648917279309365264),(529,116562259910788),(531,544994385696727110),(532,16980123825),(533,139104932757692),(549,9408965495159814340742),(553,122607224676495),(554,1787969188669833225),(561,626455997559790332066068177046),(564,490938544308133925),(580,468430991934496847),(586,9003029041895120978067),(587,981902380739747986),(595,851230912812589076),(598,4949492319302013511410096564224164),(600,990910679573102740),(602,9003051559345247076557),(604,9261364524272049627284),(606,9335047910077265846336),(608,2069045966237253913933491984211972),(612,7121298997547499839645),(615,9408884439714182652111),(616,52232507088949),(617,14966907031),(633,35738289152045),(634,21103644608692306631059480887750082564),(635,14757823148216879308818),(636,139103791775908),(639,7933059317379904643124),(640,1139457440472277012),(642,77077507502626044578029774),(643,980486898419940586668629180445),(645,76776087803544670194516123),(652,57733181584613656612864136),(657,20605184110272661131733090320148119556),(660,1148547661311639727),(662,963856087936049173),(663,2150173130585465956269840052797468),(664,20605184107795874617124120365495451668),(683,1135030266232471708),(686,53332622778385),(697,572013783632502857),(698,745559),(700,6510272597),(712,104465953087511),(718,1121518367771648213),(723,144297005627674727207321776929830883885060),(724,14905541226988472582185),(730,68010268698602297355378833),(736,1121517267924459668),(740,10134036521),(741,1044949475578585264),(742,46732801130504),(744,67103316034376716025143337),(747,129757942939812),(750,1071984270166614182),(754,810717210481524788),(760,32038969482774016138862596),(761,32038969482772366669971460),(762,218257487486980),(763,9002984003701568995476),(769,16711876777),(778,136905574113449),(780,9335169515514951745656),(784,1013430327178879126),(785,468418346611146793),(788,16980386011),(789,69521425955105635693084871),(790,68726725271643),(791,1842020080779714564),(792,572024229798355023),(793,14647012054641986838534),(795,200118431744044),(802,1013416030306050068),(805,8523358268),(810,1648378493358686254),(811,1648386740299874350),(819,140203303690415),(822,1144045712428351662),(825,631420754960859373380628570164),(826,140203370487985),(827,1751958533525987372),(848,9335016377178527531072),(864,5704491030),(865,558512880086581315),(866,995412629462950021),(867,3837161480654375944197),(871,121510062096436),(874,118210721669252),(881,70126220951293889109221458),(889,9408911461311141363846),(890,68723839205421),(891,71939203793845051408646292),(896,139104060407996),(898,6510272582),(911,436900845800972297),(912,1751936540138848260),(914,1787965337157812228),(915,382841706011574301),(916,1751958533056086060),(917,1823994134176776196),(918,1842008532686258180),(919,7748447747163028619411),(920,12617949353),(921,68723839180841),(922,3318031),(923,3350799),(925,3252501),(926,207993875794555023565875363844),(927,3318037),(928,32038674249289998237229062),(929,3318043),(931,3219749),(932,3252517),(933,8559852238092166930452),(935,3350821),(937,3252519),(938,1116978477548609557),(939,67103316034376716025143304),(940,3350823),(941,1769972931565568044),(942,1787960941393371154),(943,1783483730447679532),(944,118209849376915),(945,1819512527466643500),(946,1842030525603495980),(949,1176501089039917271056484411686916),(950,14352044320389790793794),(951,14499618272979467206722),(952,1787969188669866002),(953,6510207049),(954,69825498669085),(956,32988905766917),(957,97926828689894800309157892),(959,3252549),(960,3318085),(962,1071986468787331217),(963,262472608100382520012104196100),(964,14610384314611677012014),(965,4501505510174121058354),(966,14942340130748496445506),(967,3911101603527679721492),(968,14610298737421724516418),(969,3318097),(970,3318109),(971,1121518367436087446),(972,262472305868950137102397882384),(973,80273342496875),(974,756685010740740136),(975,67103352950438941372235908),(976,1139531664084418612),(977,80273342496840),(979,954843394345042004),(981,864771401797632064),(988,1134987379439861884),(991,1143994578694602878),(992,963850593599782998),(993,1035908187637710950),(994,1008886589873487968),(995,810728206269186100),(997,1139510222869659781),(1002,657604719426961424),(1008,32039854985043497655132164),(1009,68726724976693),(1013,8117535783463230546077),(1018,1040437629144105110),(1024,262470492037476332792856109064),(1025,1144032512986611838),(1029,46734143561769),(1030,1139529467276435661),(1031,16980082875),(1032,68726725238869),(1033,864776896201269312),(1034,8117540287063797440645),(1035,15053034108739421585474),(1036,16980336853),(1037,12953493664),(1038,7859141737249454276765),(1039,2040024),(1040,68725181653069),(1041,1126006022332702874),(1042,1148557008100360405),(1043,981897982155915292),(1047,1134992872366907445),(1054,869299193432580246),(1060,17614238560735380151456110419145769004),(1067,4021867631414518071340),(1072,2150098844208105591415721020260358),(1079,2150098845719447346883892655210500),(1084,1117012568181407864),(1086,4095650118955552137298),(1088,130857454805197),(1090,33551602663459632861003820),(1092,1148519071996018838),(1093,16980582616),(1094,1148555358832640172),(1095,69823350874141),(1096,1035926876180766772),(1098,1116972980930379896),(1100,314467601055266502029913276420),(1102,136904701411492),(1108,117661570228375),(1116,1000287592114058615634027421734),(1123,990910679573217413),(1129,53332018856013),(1134,77078356129417375983075356),(1139,12818325564),(1141,990910679573217301),(1143,14905541226988472623148),(1147,463922444504809545),(1148,5704687638),(1150,69827377741886),(1151,51682885672982),(1152,262470492037476336642019180553),(1153,1823994134915096582),(1154,14905541226988472598569),(1155,108313439240333),(1156,46733271146546),(1157,9408839395470833492175),(1158,7564052382712138514580),(1159,29140346839060),(1161,139103321890973),(1162,4899127313),(1163,51682885394454),(1164,1139547610023633044),(1165,1148557009912430812),(1166,3837386685926861209641),(1167,53332622827537),(1168,69827377725500),(1169,32988906012701),(1170,131400163369054),(1172,3837287601237500936200),(1173,1148557009576755388),(1174,102266461061265),(1175,2515281262251981731506388558430236),(1176,13540387581146570522690),(1177,139104932921560),(1178,1139547610023633084),(1179,139103792021700),(1180,1040440377923149974),(1181,1148557008301646014),(1182,31434469625427112065409032),(1183,262463237818372264576912957446),(1184,1148557009576886460),(1185,106115355779241),(1187,16980345020),(1188,139104060145843),(1189,139104663568468),(1190,139104663273524),(1191,262470492037476332793191841836),(1193,968375086901174407),(1194,9039904516195933970589),(1195,1139548159443902652),(1196,1013428127954018461),(1197,896320791397974151),(1198,5838807047),(1199,9335025395928627650708),(1200,139102516584605),(1201,139102986543292),(1202,140204712763549),(1203,1139538264241963181),(1204,75264413961644975618441376),(1205,17114325164),(1206,47834460618772),(1207,69825498669118),(1208,139104194724048),(1209,1013431976379195590),(1210,1139534415481462938),(1211,9335065933273479381197),(1212,382843355748802580),(1213,1148557008301629628),(1214,1144045712428294318),(1215,17114652807),(1217,140200685936800),(1218,8560158546095726968968),(1219,572025878662783005),(1220,1099005867595538637),(1221,1071984268421759057),(1222,136903694680233),(1224,8523409190731657134287),(1226,382843355278901268),(1227,5839069191),(1228,6510272579),(1229,563000536660975669),(1230,274854729019115366590001463342),(1231,8523358256),(1232,2751643665),(1233,140204713033950),(1234,32039670540121858879045636),(1235,2150190453584585897409895756611588),(1236,1121523864859050056),(1237,262470492258846274375257702404),(1238,139100905971886),(1239,9002970490152766119957),(1240,69827377741889),(1241,130300517498940),(1242,1098981675520925860),(1243,136901345706132),(1245,8523620432),(1246,5704687624),(1248,9002880403865561612461),(1249,140200686035094),(1250,1126034062429536443),(1251,1099002568590901435),(1252,1099002568590942395),(1253,1121513967375269952),(1254,32039854985043498058162180),(1255,139102986444973),(1256,122604070346817),(1257,69827377856604),(1258,9335151503865624019122),(1259,1139544860908855470),(1260,436895897461628957),(1261,98966516703367),(1262,90713266470932),(1263,11878801468),(1264,1144000075715485717),(1265,53332622876701),(1267,68723839246384),(1268,130857454665901),(1269,69827377504309),(1270,851279296895164548),(1271,68723839205405),(1272,136904768676053),(1273,85767611809813),(1274,140204578291884),(1275,712712),(1276,5839069225),(1277,8117414155484147056661),(1278,1237000),(1279,810740297742491700),(1280,98966516178965),(1281,14026547292),(1282,130300517498972),(1283,73753035303646265017843804),(1284,869298094524981415),(1285,414377898519330836),(1286,1121526065158439108),(1287,1787969188669833220),(1288,127556503052325),(1289,990890882524741684),(1290,16712007861),(1291,9003029041897000100018),(1292,8523620444),(1293,604184562976222497390690885782),(1294,563017029805252677),(1295,32947139699609123953328172),(1296,1071986469256175665),(1297,117110136447109),(1298,15503908999),(1299,1139528367697461300),(1300,126455112474729),(1301,58035080926042198874169384),(1302,8301845550929535549492),(1303,563009333223923732),(1304,1103503968993730758),(1305,106115557138606),(1306,103915996954781),(1307,7084401004151520624668),(1308,562996686692261908),(1309,563000536661000252),(1310,69825297104947),(1311,139103792021668),(1312,468430988847120391),(1313,92370050818182),(1314,9002839869819446468756),(1315,46732801359908),(1316,71333560125763489279221905),(1317,1013430327178879174),(1318,92368641007625),(1319,12684107838),(1320,140203236442318),(1321,108311895253074),(1322,563017029469773901),(1323,8560329672983143260247),(1324,68725987065941),(1325,139104999809181),(1326,14966071388),(1327,1139512421825306709),(1328,14942191498763364876294),(1329,140204713033918),(1330,1463717712080592900),(1331,712724),(1332,117661570228358),(1333,1071984268556165296),(1334,414377900130246676),(1336,1044959372659425413),(1337,1067421839351357493),(1338,3556835333),(1339,6510272592),(1340,68725651243059),(1341,563000534983155732),(1342,98410317651988),(1343,3556950035),(1344,3557007368),(1345,68010121106633660036661320),(1346,9297861642866104115241),(1347,1237012),(1348,69827377766462),(1349,604181237950603217833564741682),(1350,9371909852130196578344),(1352,1040437078246555688),(1354,35738154770449),(1355,68725987008597),(1356,828761849185075333),(1357,1139531665157562388),(1358,140204712976565),(1359,562997787881807901),(1360,130857454641328),(1361,1121523864994226360),(1362,468414496642506790),(1363,69825901289545),(1364,4058752127208035762198),(1365,69520355926840925075423400),(1366,562996688168656916),(1367,562979093835259945),(1368,136905574113464),(1369,127558852591782),(1370,136904701427878),(1371,14362534021),(1372,134702926594214),(1373,8302021240249378316438),(1374,10134036497),(1375,1117010915222388856),(1376,1148555359034204353),(1377,972894631259168916),(1378,9664012297),(1379,869298644079460476),(1380,106115557081245),(1381,6789203551126775898199),(1382,109413756452999),(1383,614092010897349642291787120760),(1384,314470321470415540720478142508),(1385,15089828501748629823497),(1386,130857454854319),(1387,1010196854899879905402200621122),(1388,11879309377),(1389,1013428677844263072),(1390,73753072152125359902728340),(1391,2150175607069564678944540112306220),(1392,3911124121526622322708),(1393,118207835963539),(1394,12952707139),(1395,8191327264453851922564),(1396,139101174431904),(1397,463922444504735766),(1398,572025877857574941),(1399,4361203391989789400602839052197981),(1400,1148524020201046182),(1401,1148555359034237121),(1402,7896071221203576725568),(1403,1013431976379195542),(1404,54407417681187210439262260),(1405,126451958226985),(1406,17114579116),(1407,16980590780),(1408,69827377684542),(1410,81917173448740),(1411,8523538517),(1412,1035926878462746676),(1413,1022418282630906004),(1414,1067447680156934276),(1415,309517049934616052802494406697),(1416,15503769766),(1417,9335047902374241239068),(1418,1040432680938946695),(1419,1130537662727880868),(1420,76775792421429218527854740),(1421,9298023808193663434908),(1422,114362968047785),(1423,1148557005885472949),(1424,101167217893526),(1425,1783483730917457964),(1426,130855843790957),(1427,130855844028592),(1429,9003029036947452944562),(1430,828753599424872499),(1431,1139533859148005463),(1432,69827377684545),(1433,2751700997),(1435,16980582584),(1436,869295895099072681),(1437,1139534415213011092),(1438,139101174472878),(1439,554003234286264358),(1440,1013431976714764495),(1441,140203706007731),(1442,1139528365549494324),(1443,69827377872958),(1444,140202632265900),(1445,9298194926832661831741),(1446,1134992872836702269),(1447,864790093025173556),(1448,68725987065885),(1449,1148541614803321039),(1450,9187496469987362930820),(1451,1139540462392541341),(1452,139101174309024),(1453,9002857885867424759941),(1454,5704491016),(1456,140204712902846),(1457,64079746868077093224218708),(1458,3557105669),(1459,6510313563),(1461,69825498669141),(1462,6510305365),(1463,696339),(1464,1098984424568430756),(1465,77078171589914098054824056),(1466,29139474219027),(1467,139104932528297),(1468,16980435108),(1469,981897982156210240),(1471,1144034165945630846),(1472,17046528094),(1473,106115624247446),(1474,8523595835),(1475,262470492037476336642019180548),(1476,218258762907689),(1477,4899282966),(1478,1013428677710028960),(1479,68725986992208),(1480,16912310332),(1481,8389484636),(1482,68725651243067),(1483,68725651234845),(1484,69827176046639),(1485,6174711875),(1486,69825296998447),(1487,1098981675319459988),(1488,468425493705203782),(1489,20251647521559262446026768),(1490,32038895664264827462058000),(1491,262470492148165809933201719312),(1492,1098984424568430740),(1494,140202632290485),(1495,1135025313731870844),(1496,104466155503782),(1497,68725651284013),(1498,68725651284027),(1499,468430992672219143),(1500,5704589317),(1501,7315398701),(1502,468430992672825423),(1503,869298644079050780),(1504,139101174407316),(1505,1148545463832150192),(1506,468427692459982865),(1507,468414496172720164),(1508,2211045119104011747347490360803356),(1509,139101174407332),(1510,1148524020469465257),(1511,20605184100368234123130393486312914948),(1512,9335151503864080212132),(1513,121510263562405),(1514,8523702366),(1515,69825297129531),(1516,51680335224854),(1517,140203236507838),(1518,9003002018100078477460),(1519,468418346611163177),(1520,69827176439887),(1521,69827377504315),(1522,207993875794555024665588318212),(1523,53332622827535),(1524,108312969494662),(1525,4899282964),(1526,8389140539),(1527,1148557009174143191),(1528,468396903785209861),(1529,2251609936497483573855380341899308),(1530,1148555359436914878),(1532,76170185763930494244798588),(1533,75566055071188231870718099),(1534,14647097636781151133702),(1536,50583239294995),(1537,68725181661213),(1538,69826370846779),(1539,140204712927439),(1540,1148557009576493229),(1541,140204712566957),(1542,104465551245351),(1543,104465550336023),(1544,7637807827213723418766),(1545,76471494859125663271723153),(1546,14905446628855839596585),(1547,127558852821167),(1548,981902380337037398),(1549,869298094524989615),(1550,869298094323663023),(1551,1148548762098712766),(1552,74961592143371466978656376),(1553,140204712902837),(1554,999917329072046230),(1555,752158315127275528),(1556,76473561164703735578198173),(1557,140202632290476),(1558,117110941851805),(1559,1013431976714281105),(1560,999917878961684551),(1561,56630687899667),(1562,4058752127208774099017),(1563,50583239565331),(1565,1148557008368713909),(1567,122408425186410819356295234),(1568,119688342092277903713206338),(1569,14831853662),(1570,77077507502623843809411206),(1571,6375858184),(1573,68725986926609),(1574,12953534641),(1575,68725986992205),(1577,959366236432547868),(1578,869298094524858513),(1579,959376134184804486),(1580,999917878962077831),(1581,69826371133505),(1582,69827377872990),(1583,140204511314095),(1584,140204712829133),(1585,54432000286740),(1587,10404369013426366930965),(1589,69825498619933),(1590,7674638256168252850309),(1592,1148557005885448361),(1593,139653010940109),(1594,563017030878896181),(1595,131407076188294),(1596,126457864577158),(1597,5838635027),(1598,515044718533180521813973803150),(1599,101166210342935),(1600,1121514519010779269),(1601,851249055224471572),(1602,14563614787),(1603,140203236270257),(1604,972894631594852500),(1605,9335151506612389576872),(1606,69827377766429),(1607,139102986404013),(1608,69521204589670402033369222),(1609,4058752127208774033481),(1610,563000536660934676),(1611,869299194304897169),(1612,9334921799940239065116),(1613,1099005867595309229),(1614,6493974569610265034833),(1615,6308945939),(1616,134156258173092),(1617,136905037242564),(1618,959367887847833733),(1619,972895731307823254),(1620,6678478045741919027240),(1621,136904701427847),(1622,130857722839121),(1623,468430992672546863),(1624,57430765509111132375515144),(1625,1148557007496159389),(1626,1139547610426286177),(1627,68723839320123),(1628,2150168177918503742550628840783876),(1629,2039992),(1630,10810269458237556883522),(1631,463918595878494230),(1632,2039989),(1633,851262251578654805),(1634,828761849185149061),(1635,129757941899301),(1636,1035925232349929606),(1637,1139540463198052540),(1638,1148538315932745878),(1639,972895731307823239),(1640,68725987041367),(1641,68726725025851),(1642,1126034062765080754),(1643,5704802357),(1644,1126036811544150194),(1645,69827377520690),(1646,9003002018649834406021),(1647,9187469459386929922181),(1648,68725986992195),(1649,3557007382),(1650,140202632265903),(1652,1013431976714305681),(1653,116011228922022),(1654,140204511650014),(1655,35738289086493),(1656,5839020054),(1657,53332488618063),(1658,16980590812),(1659,17114833116),(1660,1148548761964372158),(1661,140202833731774),(1662,12148088980),(1663,4464440867097980248072),(1664,66525352976425),(1665,1148541614467752086),(1666,1139540462862344349),(1667,1035933475532513344),(1668,1139548158973976733),(1669,574459795310133834047617630345),(1670,2751627281),(1671,9335178530960543547549),(1672,73753182904654542889451688),(1673,9335065929974743187604),(1674,8302021240249378316448),(1675,972895731106570390),(1676,139102986444981),(1677,140204712845519),(1678,1040450275608535175),(1679,35738288988177),(1680,1076417492459208774),(1681,136905574113496),(1682,8302034753246813757597),(1683,999917878962176135),(1685,5838905363),(1686,1121530463204942039),(1687,16711999704),(1688,1139547611298758824),(1689,121510061416542),(1690,1130525566757953671),(1691,1062977069368484009),(1692,9408852908468806017232),(1693,9003002018649833898131),(1694,1071986467646464175),(1695,1220695),(1696,57179504140296),(1697,88254721147695765486141477),(1698,140203706269889),(1699,1315079681783144452),(1700,2576121063724932449364843384258604),(1701,562985691106394148),(1702,17114833084),(1703,7563957791726800871560),(1704,6375858196),(1705,46734143463453),(1706,8120721449),(1707,68723839320117),(1708,981901280825409620),(1709,1220630),(1710,9150625510285655834676),(1711,69521425955105635693084806),(1712,97867676172351),(1713,1013430876934512785),(1714,15503909071),(1715,990910679573217476),(1716,77077507516134643295854726),(1717,139104932921528),(1719,1824004582758588422),(1720,3837251568588701106181),(1721,1062977069368344687),(1722,13503588686185123004494),(1724,7010591492808464834580),(1725,8781713156154913759408),(1726,101167217803412),(1727,32040297616812779986280454),(1728,98967322140813),(1729,8080475631340185878675),(1730,8302003224201265709204),(1731,981897982156013608),(1732,106115422920873),(1733,1013430876934627488),(1734,47834460635158),(1735,9408852905719624155286),(1736,1148545463832068262),(1737,887308094182588581),(1738,1013431975707672733),(1739,88859885128367218314510342),(1740,15503769769),(1741,563003285440069692),(1742,140204713033900),(1743,382846104058011670),(1745,563017029805056045),(1746,6308946002),(1748,136347495243796),(1749,1139534415213011140),(1750,8523538497),(1751,12684615745),(1752,122601385639958),(1753,563017029805154349),(1754,8302007728900404797575),(1755,16712106153),(1756,1139538264241643693),(1757,140204712976574),(1758,4021858626415561875526),(1760,572025879535558743),(1761,563003285574426644),(1762,53332488560657),(1763,4464440851153048338440),(1764,869299194036617277),(1765,56631157776391),(1766,9261364524271848161428),(1767,572010485164662857),(1768,139102516682909),(1769,314474552821482679559315161116),(1770,8043730788922128744582),(1771,69825498677335),(1772,16711868629),(1773,20605184100368234344513846969725632540),(1774,8523726935),(1775,8302021240249378291847),(1776,1144041864137384101),(1777,30830486416546749686530052),(1779,116561924366501),(1780,1139538264174731440),(1782,46733271195701),(1784,6510329933),(1785,1463706163987136516),(1786,1144037465621504206),(1787,262463237744553761983627837444),(1788,51681207427091),(1789,3837386691974174941191),(1790,1035907085978312785),(1791,15973802153),(1792,1134986279256858705),(1793,544759510679549845812714553484),(1794,1071984268623061157),(1795,178283314408939000453610389508),(1796,16980582569),(1797,1008926177124515936),(1800,130857722839209),(1801,122060287959187),(1802,626471413061271037147977580700),(1803,8560118009301034123397),(1804,140203236507817),(1805,116558701961237),(1806,869299194305093801),(1807,1067459227310989472),(1809,6678514081137014407303),(1810,110621398427152135985020977),(1811,68725181423645),(1812,1148555359906676908),(1813,262470492295739760873408970758),(1814,8523538514),(1815,8302034749398522790045),(1816,563003285440184340),(1817,69823350923293),(1818,1040449174016172182),(1819,9187491977934352736390),(1820,17114652838),(1821,1139534415213011077),(1822,140200686035079),(1823,2150116177182228783602249660252166),(1824,9664012308),(1825,8707908152267560771760),(1826,5839167541),(1827,15089914069593136472110),(1828,563003285440045109),(1829,69827377872961),(1831,68725986926665),(1833,1044962122311188615),(1834,116561924366473),(1835,990910679572848773),(1836,2150158270771006118241827769647143),(1837,468414496642506788),(1838,126457663250599),(1839,46733808074805),(1840,136349106503689),(1841,69827377856572),(1842,16711876821),(1843,468430991934431272),(1844,21104030009139818081447655068085469228),(1845,4058752127208505663561),(1847,126457663250575),(1848,14831853648),(1849,12013912236),(1850,105011884302433),(1851,869295895099048086),(1852,3837242549296160636935),(1853,756690505009790997),(1854,123616465476733269268643844),(1855,68725584339004),(1856,572025878461669447),(1857,572025877991931983),(1858,8302030241949530955840),(1859,436896997912920086),(1860,468400752277233669),(1862,626471413061253009550160543838),(1863,68726724984891),(1864,7181320242),(1865,2040001),(1866,1010191112170163812991679184962),(1867,292763115857453076),(1868,136347495620649),(1869,1144006670167842856),(1870,4021858607171692167176),(1871,139104194527408),(1872,17114652870),(1873,119688268305299409180672066),(1874,495453140528324615),(1875,1783483730917580844),(1876,91263827615773),(1877,35737148137501),(1878,210474592314386612064247398404),(1880,1144040757646008425),(1881,1099005867595505860),(1882,140204712902849),(1883,149741855825782718108185127149784916967428),(1884,869295894830612630),(1885,140204511576257),(1886,139646432780308),(1888,1139531666299666601),(1889,134156258173124),(1890,1148516872166883380),(1892,68723033800733),(1893,76473118397796776538341508),(1894,262474421747429417079835607044),(1896,200118431744061),(1897,981897982156111924),(1898,69827377356839),(1899,1135026966690889852),(1900,1035947774888738918),(1901,12953575596),(1902,140204713025767),(1905,1148524020469465248),(1907,134155586609321),(1908,16845742249),(1910,127556503576740),(1911,13154754729),(1912,5838905373),(1913,88859885128367218314510359),(1914,563009333223759925),(1915,106115624304809),(1916,67623992074276),(1918,14905446628856040955950),(1919,106115020169373),(1920,9335151500564068925597),(1921,6198808639032118452264),(1922,1008905279020638229),(1923,9371648620262064889941),(1928,1842018981268070406),(1929,14026547294),(1930,16980344955),(1931,490925348289396781),(1932,906210496653136089734894305340),(1933,1013431976714690720),(1934,2576121063724932449364843182899244),(1936,103907406004244),(1937,88253540411941717050294276),(1939,106115557138601),(1940,572025878663061589),(1941,69827176546391),(1943,463918596079820822),(1946,1044962122311000230),(1947,1062963875161702575),(1948,139103388999849),(1949,1139544860908699805),(1950,121510263562372),(1951,9261310487120478986302),(1952,9003056067342853505173),(1953,1013431426018943123),(1954,140204712517804),(1955,123708011520157),(1956,9408956494009484279928),(1957,10883907802547263520774),(1959,9335065932723052249140),(1960,9408915964910768808070),(1961,119990425964225068932595718),(1962,3136216737647807332357),(1963,9371954864486903111745),(1964,896317492863058052),(1965,2535563671855448907461402672087084),(1966,1013426478418272388),(1967,130855843791021),(1968,1148532268081741997),(1971,74959156763273936035790868),(1972,262474421489161483201370275844),(1973,88253983147315782721110020),(1974,9150661540731674001528),(1977,3837359656632313847816),(1978,88255237579957639766507524),(1979,140204712779965),(1981,1148557009979424961),(1982,140204712779966),(1983,140204712632477),(1985,56630687973449),(1989,3549684143876860696452596303560710),(1990,122608030015634),(1991,1148557009576632508),(1992,9335151509363181977757),(1993,119860593524808),(1994,140204712665277),(1996,1044962122311090348),(1997,1139548710005170348),(1998,3837251556495415623687),(1999,1144006672785547369),(2000,4899110929),(2001,138001461330070),(2002,127007955812521),(2003,238718270792957957),(2004,69823350825001),(2006,17114833089),(2007,1139534415614607388),(2008,626469296850763880140341936284),(2009,9335047913926496157736),(2010,1139529467276009619),(2011,140204712779969),(2014,869295894964707473),(2015,75264340179172830230552789),(2019,122105418783588687511167017),(2021,104464745938995),(2022,69826371108911),(2023,727940178934488086356751859717),(2024,9335065932723455115348),(2028,1139532216055480348),(2031,1062972121566273712),(2032,32989308690452),(2035,35737685041172),(2036,119861063303365),(2038,47833252274185),(2040,1148555359436939483),(2045,1220616),(2046,9335061429123894853728),(2049,810733704968315012),(2052,16711950549),(2053,53331481927709),(2054,97926828689898649003040838),(2055,1842008535035191302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613013 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xabc0ff84971655 0x29a47a0863d0812 0x1ae4005819b0baa 0x130c5a388cc8a13) (w 0xda417b86a708fa 0x16c0dc82c90692 0xa0c17c85090546 0x170c60b80c50d72)) (q (w 0x16458a42b98572 0xa7c7ac82a30bfe 0xa8e06282830b86 0x3cf42e942b98572) (w 0x26b431c8f9b0dfe 0x6e42ff805b0486 0x170c6dc86b90506 0x1e9c52f87c085f3))) (q (q (w 0xda616680c505f2 0x3d0412189ad055d 0x170c1b4819b156e 0x174a1b4c6b90506) (w 0xa7c17c86390736 0x1ae414185c306d2 0x2c3c46042f9818a 0x232c43388a110fe)) (q (w 0x43441a88c51162 0x2bb43fb4369859a 0x210a261c863115e 0x183441587ed15da) (w 0xae2261c0770986 0xa8e17c82a306d2 0x232c4338e4b1199 0x1eac72587be8573)))) (q (q (q (w 0x130c47943698f72 0x296443444c3917e 0x130c598857d10ca 0x19c66d688728987) (w 0xae451a84c311ea 0xda40cd8f41055e 0x17fc6cc81b70372 0xa0c2e182a3076e)) (q (w 0xa8e17c80c50d72 0x65c50d857d07ed 0x1e9c3e0839f0f7e 0x17fc51981b916e2) (w 0x31435c8f59182e 0x170c14182cb053e 0x14241ce42a38546 0x17f42fd8ad50372))) (q (q (w 0xae606282830b86 0x3d0415543698cb2 0x1ae414185c3032e 0x174c33785b28557) (w 0x140c27e8403076a 0xa8c17b86a7092e 0x16c16782c909d2 0x170c0dc85ff159a)) (q (w 0x193406286b90506 0x1b2c79543f78572 0xfdc3e087bf0f72 0xbe415c864d018a) (w 0xbe6155836903fe 0x3c28184fd0b65 0xbcc32d866f0d4e 0xec415782a309d2))))) (q (q (q (q (w 0x17642ea8f41059e 0xda417c819b053e 0x1ae414185c303fe 0xa7e15582b90c9a) (w 0x19a412188a90bfd 0xa0c2e1829f036e 0x1ae464d42438572 0x3fa47598012853f)) (q (w 0xb2417b86a7091a 0xa0c2fc8a6900b6 0x305c14f81ff0d72 0xa8e32d82430b86) (w 0x1e7444a860d178d 0x5fc0cd82b98f46 0xe6a17cc1b9033e 0xbe21b4c5d914e2))) (q (q (w 0x6e41b48d99142a 0x1ae406282a30bfe 0xda2151c2430b86 0x17ec0dc839d0336) (w 0x31435c85c30bfa 0x2252121c2a30486 0x67c03a8a151b8e 0x1e741ce87a31622)) (q (w 0xda40bf81910336 0xa8e35c85c3018a 0x394a17cc07519fd 0x196c0074369879e) (w 0xae21fbc39b0762 0x17640bf819b142a 0xaac0ff8a1707ee 0x36642fd819f036e)))) (q (q (q (w 0x31435c82830bfe 0x170c12183690546 0x3c50b8f988573 0xe740cd85d90762) (w 0x31435c82830556 0xf2c2e183690546 0x2752062c2430572 0x183c06242438922)) (q (w 0x65c19e82ae818b 0x65c5b842a38d72 0xaae35c8edb1466 0xa0c52288891631) (w 0xfde18a8c948573 0x130e41980a31069 0x140e35c819717a1 0x213a284cfe90ba5))) (q (q (w 0x17e6426885900ee 0x2322284c6b70a11 0x276a334c8bb0146 0x1a9456184af0a9e) (w 0x110c278899c8d4b 0xdbc386870b045a 0x31d420f86e51722 0x1c8e18789210d96)) (q (w 0x1fbe29a85411b0d 0x1bc41148419129d 0x2ecc5da837706e2 0xc7e171831e9153) (w 0x1c921bec16f06f9 0x2de247dcb3312ba 0x244631c8ec317a6 0x1bac78c841f1261)))))) (q (q (q (q (q (w 0x1bb427886cb1242 0x2d1c47e84430d96 0x24c670c882a924f 0x2f0c676823713e9) (w 0x251635b8cd4846f 0x167c2d085131091 0xb4459c48499be2 0x26060d285ee92a3)) (q (w 0x1b243428d210e39 0xdbc10486ea931f 0x10646de436f8626 0x31724c9cba113a6) (w 0x26fe47e89b98466 0x275629a854110f1 0x3f424f2c6a91a45 0x150c7fe4a1b8a86))) (q (q (w 0x102e02d840a94bf 0xaa241ec35f1079 0x1b7457942a9865e 0x29c62488dde94df) (w 0x2aea547c48b1b09 0x163c4854a9389be 0xaae1af82aa9217 0x34c255bc6b11915)) (q (w 0x182c48e4abb8d56 0x172e10985ca923b 0x221218fc625063d 0xee474348858c4e) (w 0x12b635c84ac95db 0x1c02579c0d516e9 0x105c6ed42a5854a 0x1bce4bf86f29607)))) (q (q (q (w 0x1e22264c2d10991 0x35a41ea47899726 0x17ce03a85f287ab 0x272454cb931151) (w 0x8e605880a90472 0x2c56456860711c1 0x126c77a8a11022d 0x3632508c30f0746)) (q (w 0x2c666cc83b7021a 0x2ca613a82d103bd 0x1b84564812f1045 0x3c1ce8ea0825f) (w 0x208e5bf80150026 0x360a595c6dd1fe1 0x18244704b358516 0x2d7e29c8d249673))) (q (q (w 0x64467e8a530bad 0xbfc31a8e6294a7 0x294e3988a5316d3 0x21f62be887d18b9) (w 0x9525bac96b1761 0x321c5e142558626 0x27d411a85fc96fb 0x11cc41142358d36)) (q (w 0x196459589e908da 0x1c62411c7070c0a 0x16140f081e7056a 0xed4007802d0dba) (w 0x634341846d08e6 0x28a4135863d1dde 0x2c22411c6051046 0xddc17f830f0e62))))) (q (q (q (q (w 0x2c74124827510d6 0x28a44708ed908e6 0x1bce32c86f296ff 0xbfc18787311095) (w 0x92413a886306ee 0x22b47c98473163a 0x1bcc5148b7f0c0e 0x2bf44b5858b0b0a)) (q (w 0x1dc41180a30976 0x181c7c946f38932 0x181c3ff4b7f9db2 0x5f43484b918fee) (w 0x1834420417d9d22 0x3144254b93915a 0x2ec606288289757 0x1b8a5d5cbab0c1a))) (q (q (w 0x28c5c985c30c0a 0x3e7c58c807708fe 0x1b8e37980771632 0x36340be80bb1c55) (w 0x25b424f83d70a2e 0xe4c03b8a5508fe 0x11fc74186cb12da 0x2c24072878f021e)) (q (w 0x181c46d888714a6 0x2c54514860508fe 0x1dc3718eb10146 0x21f4452417d8de6) (w 0x1b8c7588b1502fa 0x1dc051847f0de6 0xf5e28e86ec82fb 0x1bb2371c1f51635)))) (q (q (q (w 0x234a379c6cd09e2 0x190c219478f88c2 0x44c208487d811a 0x3b6c16044118022) (w 0x5f443348d38596 0x248a529c87110ca 0x162469349238636 0x14d42a08f9294ab)) (q (w 0x2c6e0778d3a9633 0x22d25e3c61b1a59 0x21aa5e8c0a3037e 0x11543af4bd3805e) (w 0x362c3148ed897ef 0x2f4446f84e50a96 0x2ffe46180a3116a 0x246449ac14b1269))) (q (q (w 0x237c272880d17fe 0x230c05188b517a2 0x2ffc49a85bc97ff 0x2f4446f84e50a96) (w 0x246446180a3116a 0x28c5e888b511be 0x152c4b149199186 0xce4325886a926b)) (q (w 0x1b5c471893505fe 0x161c5a0493594b6 0x18a449a8ed91683 0x214a49ac9190a96) (w 0x22d42a58913057a 0x246648c893509be 0x317249ac43f1d01 0x7fa21dc43b0872))))))) (q (q (q (q (q (q (w 0x4541644bff9dce 0x1a8c1448bfe9873 0x153429d8b7e97ff 0x34dc33d84491d82) (w 0x28a413a86050c72 0x21040df883296ff 0x8bc11985ee987b 0x18ae3158a309893)) (q (w 0x2382518c3f91081 0x22b40ea80c51f06 0x22f427188cb08fe 0x4347974c5189ca) (w 0x31a65f588ac98cb 0x22f462880e51462 0xb3c15c4a3189ca 0x28c6518881e98a3))) (q (q (w 0x31be518817d11e1 0x25b409283e31159 0x2f3a1f1c8f100ee 0x167c02384370a22) (w 0x12fc6f885a111fe 0x235c23f889711d2 0x130225fc0e318de 0x39f40918d8d07be)) (q (w 0x3a5403b847f0c5e 0x35c25f85670ac2 0x225c47483e301c6 0x23c463788d708fe) (w 0xf8e1a38a0887bf 0x39141ef8cc103a9 0x12fe5638b7087bf 0x38aa260c56f0f19)))) (q (q (q (w 0x128c24f84810906 0x23fe14182c48ac3 0x388a4b6c56f0f21 0x282641e87b9009a) (w 0x2612563c5510fd5 0x10545c749858362 0x289c1ef847f093a 0x71a5b8c84d109e)) (q (w 0x8bc1d480751a86 0x1d343b18c1506ea 0x25747888d6f0f06 0x2dc442388551766) (w 0x11fc24f80e3093a 0x289c42683df176a 0x2b4c09241c7909e 0x287c3744a27823e))) (q (q (w 0x15941b087190d92 0x30ac100884710aa 0x9c42e8a5d08c2 0x2042d1859f0872) (w 0x3ec437d40819096 0x3dec7db858d02c6 0x1b5c24c894d1966 0x20442d802710ba)) (q (w 0x2b4e1de87048103 0x1dbc22a892907d5 0x24a632b87b50f6e 0x1c6c13289e9046d) (w 0x71a11bc6591656 0x2c8a0e3c4990a3a 0x2e247534b239712 0x1474043884c96e3))))) (q (q (q (q (w 0x31be1d784b0979f 0x27fa496c2711259 0x1c524ffc84b07f2 0x1aac5e34c8b8d26) (w 0x18ae34b862a978f 0x32564ff8bc7109d 0x75264dc56f129d 0x2f3e64a8851179e)) (q (w 0x2142659cfa903f1 0x2f3c2af8c950b3e 0x54c587884c979f 0x180c4148bcf1096) (w 0x3254428884710aa 0x1af4169884503aa 0x71c732884c82a7 0xb4c42286031052))) (q (q (w 0x21440ea81530d7a 0x116c2d04153992a 0x180e4fa871c838f 0x21541fc8b0f1051) (w 0x3254428884b108e 0x213435e82d3108a 0x54c4ff884f09c2 0x18dc408415383aa)) (q (w 0x35d20eac7b307fa 0x1bb2169c78d0f76 0xc7e36589d3063e 0x2f7a408c6b71941) (w 0x3cd45ff49ff8c1a 0x6c430b86990d46 0x2d3c1688aca961f 0x8ac42d81b1161e)))) (q (q (q (w 0x20a44fc884a9597 0x2b2e42e8acb161f 0x1f1c08a83cf1271 0xb4413a87611c2e) (w 0x216a49cc6170362 0xbdc5a386a70d62 0x44c14582c90692 0x6343e381ff0926)) (q (w 0x392c42d42f78326 0x3cd432682f716f2 0x21142e18dff0366 0x213c0d886171272) (w 0xc7a0d9c85d1596 0xd5c5c480df1d46 0x31741a9857f1aa2 0x9c426884710aa))) (q (q (w 0x24444a342f79052 0x2d1a18fc6b1156e 0x9c18f885b05ee 0x2174565884f0c9a) (w 0x10ec0ea42f78366 0x2de40c3885b0e9e 0x5fc10183a5074e 0x72c0e689ff07d2)) (q (w 0x17f42fd819f076e 0x212c5d580750c1e 0x211c42a85c305ee 0x2b2c4278027109a) (w 0x6cc414885910ba 0x10ec3cc41b382a6 0x6c476281b285ef 0x38142ea431f8bbe)))))) (q (q (q (q (q (w 0x112c22289f50c7a 0x183c7508a51036e 0x6cc2e18e3912fe 0x21645d585f90d6e) (w 0x6cc32c8153063e 0x112e0a98d5c836f 0x21422fccbdb0365 0x17e42af858914b2)) (q (w 0x112c4268dbb10b6 0x8da0dbc1b70366 0x347c3e742378c1e 0x3b4c321867304e2) (w 0x213c59582370b16 0x59408881288bf3 0x1d0c5d3843d02ce 0x37c43b188490a26))) (q (q (w 0x2fb42cf8a7716a2 0x15ac1ba82570496 0x2d1442d85f910a2 0x2154426844b109e) (w 0x21644148201108e 0x326c52c411182a6 0x4a65b68bed189e 0x190438086cf0cfd)) (q (w 0xbfc32c812910b6 0xdd41b882490496 0x20a4100884710aa 0x25ac1b088450222) (w 0x6cc18f81b70692 0x213c2c482368253 0xd84422811102fa 0xd240a9885912d6)))) (q (q (q (w 0x21440d9831f036e 0x165c2f241118252 0x3ba441441298e0e 0x21541a48b710e32) (w 0x6ce57e8201108e 0x3bbc0c680330445 0x92c3af41b78c7a 0x20a418fcb89046f)) (q (w 0xdc412482ff036e 0x21545f681b306ea 0x2bf41008499108e 0x29b457c41298252) (w 0x3d3c2a584351402 0x6ce4a3884b0a1e 0x274c41486351c21 0x193c3af8f5b1712))) (q (q (w 0x2d1c5f68b990c9a 0x8140d9885b0d96 0x267c124864b05fe 0x2154094885d06a6) (w 0x4a60888853108e 0x21742af89d11459 0x3c42094c1290b12 0x115409281230216)) (q (w 0x6ce5b783fd0f22 0x267c32582051a91 0x2db442387a106a6 0x143c52c885b0f1e) (w 0x444429884b0b3e 0x284a0dbc12910a2 0x1ba221ec50f0a3a 0x18dc113822d167e))))) (q (q (q (q (w 0x2ecc4a7834f06ea 0x112e3c687b117da 0x2d841a48a4f15fd 0x10f4225885b0dae) (w 0x6dc2af857110ba 0x2c245b6878f0ee6 0x215409488511096 0x21640888853108e)) (q (w 0x2a5c428412982a6 0x213c5a2817d07be 0x4a60a988590252 0x2db43c787730365) (w 0x216c598884e836f 0x21644268027168a 0x168a21ec12902a6 0x149418a85e59152))) (q (q (w 0x21c569884e8bf3 0x346c0b146738b3e 0x1594225885b104a 0x21c2d1846108b6) (w 0x21744238855109e 0x19cc2af8607087a 0x21440a988591096 0x4444298129109a)) (q (w 0x214c428884b15a6 0x37cc80641638222 0x211c1f5806d00ca 0x19ce0a988590c0e) (w 0x14bc3c888fb1ccd 0x19ca367cc3309e2 0x215461986cf0912 0x2e840b18597108e)))) (q (q (q (w 0x2134043884f077a 0x54c42c86070252 0x9b2339c11110a6 0x213a367c94d0a86) (w 0x1e661db889112e6 0x17be113822d0bdd 0x403431684390895 0x2ecc3b287b30c6e)) (q (w 0x181c3c4877f176a 0x16040868aa88c5b 0x18b41f783f10cae 0x21543b287a90f7a) (w 0x2ecc5da8597108e 0x16060a988590c0e 0x18b662485ef06e9 0x54c42c86070b02))) (q (q (w 0x19cc42986cf10b6 0x21740b1855f0f32 0x444094884d087a 0x2dc0b045819096) (w 0x115421a8161812a 0x212c1e9891500ca 0x2ecc3c487630e6a 0x47c0918bed0c5a)) (q (w 0x41436783b710b6 0x137c2c48a5509aa 0x215427f80871a06 0x21340888853108e) (w 0x58c21e885d0252 0x21e0a988590b02 0x214c0b1c10d15d5 0x434262443d8222)))))))) (q (q (q (q (q (q (q (w 0x160421e884a89ff 0x3da2043c087109e 0x1606262843d8036 0x213c23e8f831095) (w 0x21c245811110a6 0x1ba2043c129109a 0x4a6290859b0832 0x1c140868c9f0879)) (q (w 0x1484289843d8ad6 0x444429885505f6 0x216425d8b4510b6 0x6dc425467382a6) (w 0x204426884710aa 0x21c4228673109e 0x21640888b088103 0x1a1c6d8415382a6))) (q (q (w 0x18d410f86eb1856 0x99417f8683021a 0xcb442e8a6f179a 0x216c08882750c3a) (w 0x21440438845005e 0x6ca132cb0f0102 0x211c42a85270a2e 0xe3c3c281568367)) (q (w 0x374c17f863501be 0x193c0d986ed0dd2 0x1b2c42a8c5d0c9a 0xbc42d811110a6) (w 0x212c043884510a2 0x9944278027109a 0xe9431141118102 0xe3c4148a1f1042)))) (q (q (q (w 0x1bb437482ff041e 0x4442bf85770366 0x54c365884710aa 0x2114428802f10b6) (w 0x9c426884b010e 0x4460408265109e 0x5bc5008fa10f9d 0x21c422811102da)) (q (w 0x2134425808110a2 0x9e132884f004e 0x211403e8ee71051 0x29c426407d810e) (w 0x1c6c57e865f00fa 0x2b042c486930d36 0x213c013885d06c2 0x2114040885104ca))) (q (q (w 0x250c6e44027810e 0x3aec36486df0dda 0x940e7407d86c2 0x8845864081803e) (w 0x29e55b8946810f 0x1282088c5450b69 0x113c7374153934a 0x16841028bf28367)) (q (w 0x2e744b78b851be2 0xd4c1ba864b18b6 0x1c6c109867e8443 0x30642c5865f08da) (w 0x18e457f85370a8e 0x3c6a132c6d719ea 0x28cc013432d8b16 0x1acc6e68d088b6b))))) (q (q (q (q (w 0x14dc2a38c188ce7 0xcce19980268d9f 0x30623c4c41b1439 0x28223ccc5850b16) (w 0x33f451184bf01e2 0x6446c489430d76 0x34fc5d444bf837e 0x28623d0c6bb1466)) (q (w 0xa0c46947a98a1e 0x72c03a88ac8f8f 0x1aec06882ad02fe 0xb2c14187c7033e) (w 0x1e844208b9303ea 0x1f1e0788bf88f43 0x23c23d0c7a114cd 0x2eba3d0c7a11d26))) (q (q (w 0x1f3e4658283194a 0x1e843e782ab1705 0x36d400947a18596 0x2fc439e47cf94e2) (w 0x170c307829e9043 0x211626f8d149053 0x287a423c51f1179 0x212e47e870b0886)) (q (w 0x2dca426cc851125 0x170c773484f8b1e 0x1adc25a8b7a90a3 0x214c24689c690a7) (w 0x1adc42885c303fe 0x113430985c3182e 0x31401348519bfe 0x21662a08c6e90ab)))) (q (q (q (w 0x216e46583df1179 0x21761b082671555 0xbf2448c3071729 0x24e60ff836113ea) (w 0x29e20a0c14105f9 0x250e491831b0a4a 0x10dc021843d1bc5 0x334438285a11be2)) (q (w 0x253600d81230ad6 0x2964627856f15c1 0x9a4e3c0e50a3a 0x162457e49d18596) (w 0xb1c1f18eb89413 0x398a1f1cedb1706 0x3945054a138636 0x28763268ddc9417))) (q (q (w 0x331a516c9bd004d 0x5f43fc4a338c6a 0x5f46ac4a4f8ff6 0x206c0134a6d9832) (w 0x13c02682c694f3 0x2aae1b08cfa809b 0x2b2e461817d1169 0x2c72570cbad004d)) (q (w 0x2b140914af984ea 0x43457c8b099062 0x3c8257cc47302de 0x3da413c8ee301c2) (w 0x245c64f84c50fae 0x43441889a10aea 0x9c2af85951306 0x229457c881b0b72)))))) (q (q (q (q (q (w 0x104c1ff88a1114e 0x2be62a084730806 0xffc2dc8a510b29 0x2c362a084730806) (w 0x38d44c281b11a15 0x2c2416882750c2e 0x2be4586816f021a 0x3b6c0e849859142)) (q (w 0x74614186bb0552 0x2c240e88ce3004d 0x5b40b787f7021a 0x85c76d41d19142) (w 0xe3c0d8838d1652 0xe3e16882750c2e 0xd241b08b01115d 0x2abc49a88848c2f))) (q (q (w 0x37744df8917098a 0x22bc086857d170a 0x9c1c788310bbe 0xbc45688a11036) (w 0x33ec7c9438f83a2 0x18cc0e64af994de 0x26845578ba50ebe 0x17842f38f471062)) (q (w 0x245c6e584c50fee 0x2e146ee89bf193e 0xdac086857d1de2 0xbc45688a710ee) (w 0x2be4457838f114a 0x228401788ad0c2e 0x26140e8881b004e 0x2e344228f9283a3)))) (q (q (q (w 0x1e8a1c7c4df15b6 0x3e4c2c18e13118e 0x122c26f87cf1632 0x92406985a68bc3) (w 0x19fc08d8253172e 0x28a456289d30c6a 0x1f5c45388771062 0x284a2d3c6cb114a)) (q (w 0x288c33f80270c6a 0x6445785a704ea 0x1e8c1ea844d0a1e 0x384c4b985b3020a) (w 0x11b42c38d171322 0xbc45687cf0bc2 0x1fdc0b7848b09be 0x2a0a00cc38f02da))) (q (q (w 0x122c00c83ff0806 0x9a00cc1d109be 0x120450f41d19c4e 0x83c24f84a30f12) (w 0xe3e3658a2f0dda 0x143c1c78aab115d 0x10d423685870b72 0xbc45688a710ee)) (q (w 0x6444f817d1142 0x16246ca8af8871f 0x39022d3c16d06c2 0x36547c98b5f08f2) (w 0x185e418816d0bc3 0x18ce3c28b690715 0x31743268e4104f2 0x20c40b686170abe))))) (q (q (q (q (w 0x23f42af85e08c2f 0x169c45786170692 0x20c401380e5071e 0x22b40b68f471036) (w 0x227c0be88a1005e 0x389c456438f8032 0x39022d3c89f005e 0x169c013881b02de)) (q (w 0xa040e845a79062 0xe3c3fb89f30b4e 0x6444f802f115a 0xa06616802683a3) (w 0xe3e1b08e75115d 0x190419b8c430e01 0x22bc2b8838f115a 0x1a0a19bcedb06c2))) (q (q (w 0xe3e30786390852 0x22ba2d3ca191145 0x1fda2d3c5a71f5a 0xbfc19c8b3d1f16) (w 0x229c43b8831128e 0x9d42318b588bc3 0x41401f85e105a2 0x118e19b811f024a)) (q (w 0x37444f8dd10fed 0x3464013846301ca 0x118e45185a70a1e 0x17d43c8856f123d) (w 0x1f5c56285a78246 0x1484453887702d2 0x20c429287f70a26 0x12c413984ea8bc3)))) (q (q (q (w 0x56c13c826f120e 0x34407085e10716 0x1fdc28e889f0a1e 0x3bdc23188ad0a4a) (w 0x20c22f0c8a3066e 0x34343eb46179c82 0x3bdc41885e1192e 0x22b429287f7066e)) (q (w 0x20f22f0c8a308c6 0x2b247208831150e 0x118c45685250fee 0xe40ee47cf9146) (w 0x12dc27586d5005a 0x20f455c8ceb0966 0x132613182d10992 0x148445388770b4d))) (q (q (w 0x2b1407087d70a26 0x1f3c06884c91062 0x147444f850f066e 0x14943fb85e11592) (w 0x13264518463115a 0x3fa40da80991821 0x12cc58d848d073e 0x1bda04cc3b30d6e)) (q (w 0x91a2d3c4710cc6 0x4b204bc1b5012e 0x18c450f412d8516 0x22bc55786cb1cc6) (w 0x1974330827b114a 0xe6c0da80970592 0x1b542d38fe9025a 0xecc04c84eb094a))))))) (q (q (q (q (q (q (w 0x143c19b88a710ee 0x147444f85130a42 0x1784564826305fe 0x13240b483f31062) (w 0x118c45685250fee 0x2660e888a31d26 0x2642588bdd09d5 0x147444f86b70a1e)) (q (w 0x74423188ad1146 0xec6fb40999d26 0x9fc13e81830302 0x3d414b829b0f46) (w 0x20c404c80d101de 0x894264816907e6 0x21dc2f082ff1592 0x1fdc28e889f114e))) (q (q (w 0x3a4c23188ad0a4a 0xa6a04cc1d11146 0xc64731812d841a 0x22bc2af8c2a841b) (w 0x91e0fa8a190b3e 0x167c252c56507f9 0x168c396845f08ca 0x2b1406a81230216)) (q (w 0x21dc64b87d70c2e 0x11964188337114e 0x91c30b8ac9192d 0x38423244c9866e) (w 0x228c12384c91592 0x1f2123c09903a2 0x22ba03ec2d114ba 0x1fdc123807d1432)))) (q (q (q (w 0x118c45680991286 0x286203ec1d11146 0x19d41c340998a3a 0x3bfc04c88af10ba) (w 0xcdc6168331113e 0x91e14182cb1146 0x22ba19bca5d1759 0x1fdc2928337191a)) (q (w 0x22b403e8027048e 0x1f60e888a308c6 0x232c42d84bf0f41 0x147429287f8848f) (w 0x38746438cc8866f 0x2f444614463870e 0x12fe59788c088cb 0x31d2264c5211cd1))) (q (q (w 0x244455d45a78d96 0x185e01c8f5c8bc3 0x1782202c0e10809 0x37b22f0ccb50d56) (w 0x3bf4482465d8602 0x35437bc72b1f52 0x232c4cb8beb01c2 0x225c40588bd09c2)) (q (w 0x34bc42088ad11d2 0x31401386ab0c2a 0x18562e183d111ea 0x1e862ea89eb00a5) (w 0x170c062802707a2 0x523e7c6ab0c22 0x285c2734495892a 0x12541cd83b3001e))))) (q (q (q (q (w 0x1f3c31e863b03fe 0x196c60b85970d56 0x392430885c303a6 0xb2224ac0c5004e) (w 0x6e4655805b11ce 0x314013830f092a 0x18d42d38052892b 0xf4424a8ca3113a)) (q (w 0x3140138e490b86 0x7fc31e87a0892b 0x305c1e884950512 0x392435586110b86) (w 0x34bc30a80c5004e 0x18565088a3a892b 0x125624a8e090bc1 0x3147048ab70855))) (q (q (w 0xa2450b800e8bc3 0xde40ff819d0c76 0x28342118d108f43 0x281c3d0863d0332) (w 0x3143558d2f09ce 0x21cc3658611182e 0x170c1e888750bc2 0x370443344e79d26)) (q (w 0x196c2cb84e68f43 0x14742e1861103a6 0x3a4c43285e110e6 0x193427087a089cf) (w 0x32d4439861103a6 0x34bc2e183d110ea 0x3a4c24a83f909ce 0x12561d8800e83a7)))) (q (q (q (w 0x235a273c68918e9 0x3efc2f047a19462 0x170c31c89e51576 0x3d5c46045e18c22) (w 0x3a4c27284e110d2 0x17843d085c307a2 0x21a42d388d88f9f 0x139c14a45a7804e)) (q (w 0x20f6013881b861e 0x219443a8b0710cd 0x5fc2d384e3107a 0x314651889d0c6a) (w 0x1e842e183d11d26 0x34422d3c7cf0bc2 0x25a230bc5d50c2e 0x138c2d685b10cde))) (q (q (w 0x22c459888be8b63 0x3914433466f9cbe 0x9c17f866f10ca 0x219440988668cdf) (w 0x196c340824913ce 0x9c30886e1092a 0x38dc55a4495818a 0xbf424b82b50812)) (q (w 0x19bc0ac849519b2 0xcc55883a307a2 0x2c006828905b2 0x3342d8863b076a) (w 0x31430b863d03fe 0x170c2718611182e 0x13f466c41598d56 0xbcc0a842fd8dc2)))))) (q (q (q (q (q (w 0xbf424b855b138a 0x3406681590b5e 0x7fc16c83b50512 0xcc30b863d0c76) (w 0x305c06286ab09c6 0x362f085c30c22 0x25e2066c30f1241 0x21a4459830f1e0a)) (q (w 0x1f3c2d383a3001a 0x1e8474980c5004e 0x74c3558d230bc2 0x11d42de400d87f2) (w 0x5461898764818b 0x1e420acc4e7052d 0x35408c845515da 0xb665c588ac83a7))) (q (q (w 0xbf62a48539001d 0x39240728dc310cd 0x14fc2a98d5887a3 0x22b411588a0892b) (w 0x196c1e586008457 0x1fe40798b62892f 0x28c6e183de89cf 0x122c27084ae89fb)) (q (w 0x1b1463745538d5a 0x185453d455b801e 0x33e22d3c51d061e 0xbfc6cd45b18cca) (w 0x251414e87028bc3 0xa7636c853b091a 0x2102300c5510ff5 0x312308c82b1e06)))) (q (q (q (w 0x4c6ea40c582d6 0x123436c89448c2b 0x194e329870e8c2f 0x199618c8f170dd5) (w 0x20e216dc2db004d 0x2aea337c00d18ca 0x152406246ab8aa2 0x1acc06084b2818b)) (q (w 0x31b2060c6d90a76 0x29347b946e1925a 0x3ecc4ab47038f9a 0xcc619880268f9f) (w 0xc9a409c58d1b0d 0x1fbc0e2432788e2 0x147c64c8700907b 0x15ac41b485d8a1e))) (q (q (w 0x24161d985f6913b 0x1c5433f86c91409 0x245e07a83c8920f 0x1cb448fc5f514fd) (w 0x25162b783fd0f22 0x255e30282671451 0x1d5c03680651289 0x9c2b588350916)) (q (w 0x14843f68833185a 0x3ad442085250a3a 0x20b42af859909e2 0x20fc4ab88311076) (w 0x1b2437544f19d26 0x198433f87170c6a 0x1fb464b82ff1592 0x1f3a4a2c2790a4a))))) (q (q (q (q (w 0x210436b8fb71f2a 0x11640db8833128a 0x20b42ae87cd0b42 0x20c427883611076) (w 0x18fc40984c289e3 0x1b5c7ca87010f9e 0x327c086894c8f9f 0x1f3419a8c96928b)) (q (w 0x167c233855f15fa 0x20c427883610b46 0x255e4f18832929b 0x16346c387cf0a9a) (w 0x1f3e7db8eb50abe 0x44c26688150f39 0x250c0138b831c7a 0x157c4ab83610916))) (q (q (w 0x2b8240ac7cf1082 0x1f3c42088151286 0x32943ce48158fda 0x2e0c71e82830226) (w 0x155c4a180270596 0x21041b08597102a 0xb2e4a687ed0f9e 0x20d22abcb5b004d)) (q (w 0x210c27882cb05f6 0x1b407081208597 0x1f3e2c587ee89e3 0x1d8a2dec5bb0b7a) (w 0x43448a48159206 0x20dc26f8903906a 0x37324a6c2cb0f9a 0x183c5be49578d26)))) (q (q (q (w 0x210c418894d08f2 0x13fa4b4c2cb106e 0x1fbc2dc89858abe 0x20e41de836119f6) (w 0x253423c816f12d2 0xb2c41b84df106a 0x16ea4a6c8311086 0x11e40b78d630f9e)) (q (w 0x1f3e42182cb106e 0x1fbc6c385850b6d 0x16de5c685bd08da 0x25343e789030f99) (w 0x2af468145bd9062 0x25343e787cd0b7a 0x20c442182cb106e 0x1c45d68a2c8b7b))) (q (q (w 0x5f441a85891062 0x210c749883f1066 0x1f3e16588370b7a 0x1a4c34d83731b0d) (w 0x2b0467d838b1c3e 0x30ac1378a6f06c2 0x5f441a858919d2 0x3a4c41f85bd1066)) (q (w 0x210c165883702de 0x2864165c7cf0f9a 0x16f62b882ca86e7 0xc423e7cd651451) (w 0x17be1b883750bde 0x240e0578c6d00fd 0x15c45a88e9f1081 0x253613c844d088a))))))))) (q (q (q (q (q (q (q (q (w 0x2ac34c80870df5 0x116461c8fa31082 0x28644dd8b510a1e 0x16c00587ed0ae2) (w 0x253472e83d300a2 0x20c40d9870304f2 0x30f2043c3b70fda 0x20d4546807716a2)) (q (w 0x3d4c38649698e0e 0xf4c01d85710a0e 0x25a4043894d0692 0x20e441d882d0fda) (w 0xedc16588310e06 0x240a043ce93107e 0x26ea481c1b318f2 0x240c02880af08b2))) (q (q (w 0x1c0c13c808702d2 0xb2c1db88310366 0x20cc03b8834810f 0x26ec22c838e9207) (w 0xe3e04388410596 0x26ec22d859905a5 0x2e841c786cb0a26 0x21c2ef883106e6)) (q (w 0xedc41d882d0596 0x8862b88220810f 0x17d408f8bd902c1 0x586036806508aa) (w 0x144c6c38c611081 0x166480642d389de 0xe3e24c8ba106e7 0x49409180230be9)))) (q (q (q (w 0x1df41c7816107d2 0x1db43c880b90e6e 0x12645d0892f07fa 0x210c16980b98272) (w 0x20ec41687730442 0x21c4158703013e 0x1d920b0c3cb076e 0x3747f3834f0696)) (q (w 0x1dcc1fe885519de 0x20b40b087ed0a2a 0x20ac1db8ba11076 0x6dc4194161810e) (w 0x58641d882d02c2 0xedc0b087051069 0x22a41878bb082c3 0x210c32c89a31082))) (q (q (w 0x116c2af8a190aca 0x20b40b085a30b3e 0x112a0b0c0871056 0x1fb405c85a308c2) (w 0x27c0b088390bf2 0x20cc1db87730e06 0x20ac416883b036e 0x154441240b9810e)) (q (w 0x88442181b71066 0x21c415882d1076 0x17bc1a48b6085a7 0xb4c3f6900b0f1a) (w 0x157c2b280b91082 0xedc3b981611072 0x21c41582211086 0x204a0b0c82d1076))))) (q (q (q (q (w 0xb4e68d882518c2 0xb4c42085130171 0x1c1441a859f0a1e 0x210c0db8833076e) (w 0x20ec043882b0442 0x2512043c161105a 0x256401340b98ad6 0x3de07b802682c3)) (q (w 0x20ac3728611061e 0x14562398976871f 0x1adc31c8fe91d85 0x198469e87168b33) (w 0x3a4c724882a8bdf 0x330401347039066 0x21046ec87030e6f 0x3a4c0828c508e07))) (q (q (w 0x160664f85808edb 0x71a409c2011691 0xc3c53d45678ace 0x2516325882a9153) (w 0x3444a6ca671069 0x137423e8e3092b3 0x6ec5668a590abe 0xb3c14188ff1642)) (q (w 0x28ac4ac80d1001a 0x41474988330a3a 0x21044ac881f09c2 0x2bf223ec0d1023e) (w 0x1abc1678283148a 0x10242c685048d5f 0xa1e14380268a0b 0xef4356876d0989)))) (q (q (q (w 0x9c00688391062 0x74c08f476d8abe 0x48a4acc9f7021a 0x25620e9c11f03a6) (w 0x20c4668859f0a42 0x25662af883b105a 0x20d24b4c5130b3d 0x11f4420876d12b2)) (q (w 0x20ca3b6c703106a 0x20d4420876d152e 0x1abc421476d8e06 0x3a4c41580271662) (w 0x25667b484c48d5f 0x3441c883b0a42 0x47c07080d512d2 0x1abc2b5810d05f6))) (q (q (w 0x11f438188350eda 0x3d0c080447d9082 0x2c5a080c54505fa 0x1adc25a46af8d26) (w 0x16cc2c4894c896b 0x358c5268a808edb 0x11e40b8494d83a2 0x223c421876d0b6e)) (q (w 0x1fb406e87ef06d6 0x5c44a6882a82e3 0x22da0b8c7ef0fda 0x3f9a2dbc8e9037e) (w 0x80c77c476d81ba 0xc2c5dd837718ea 0x3b5c18a8b7a929b 0xcec0134827904e)))))) (q (q (q (q (q (w 0x6560ca80268677 0x9a0c4c189004d 0xac401342ad855a 0xb3e16780268563) (w 0x9a191c323004d 0xabc013432f865e 0xa9e1538026855f 0x9a07dc28f01f5)) (q (w 0x3cc01346b98d72 0x3b6076802681e7 0x9a078c0f1004d 0x1ad401340f981f2) (w 0x1aee35d80268d6b 0x9a0c7c18f004d 0xa0c01342cd859a 0xa1614280268507))) (q (q (w 0x9a194c329004d 0x644013432b8656 0x65e0cb80268323 0xb7a0cdc19b004d) (w 0xa3c0ce42df851e 0xcfe19f8026833b 0x9a19ec33d004d 0xa3c5154977936a)) (q (w 0x26fe51b8026936b 0x9a4f2ca35004d 0x285401349b7936e 0x270e4e1802693e7) (w 0x9a502ca45004d 0x2c7c01349ad935a 0x284e5678026940f 0x9a50acb21004d)))) (q (q (q (w 0x2c2c0134a179532 0xd1e14783469447 0x9a3e5c7cb004d 0x2f040134a2b9706) (w 0x28c65e58026945b 0x9a51acc23004d 0x1fac0134a379816 0x28ee60e80268fd7)) (q (w 0x9a522cb9f004d 0x2efc0134a839752 0x207640e8026951b 0x9a54ccc53004d) (w 0x33140134aab9952 0x40e1478102955f 0x9a397c72f004d 0x244c0134ab19afa))) (q (q (w 0x25864b080269227 0x9a55ac28f1b25 0x7f40134ab798ae 0x7ee14781fa83fb) (w 0x9a55cc28f1e09 0xa3c5004abd9e4e 0x1cc639880269403 0x3b2a1bcc28f06f1)) (q (w 0x3ce40134acf851e 0x2a7654e802695db 0x9a01ec28f0079 0x387401344ad895a) (w 0xaa6154802695f3 0x9a583cc71004d 0x3f401342a5854a 0x2bbe577802681fb))))) (q (q (q (q (w 0x400a584c28f16a9 0xa3c4f64b0b851e 0x2c361478d8093db 0x9a148c291004d) (w 0x30ec0134b0f9c7a 0xaae1558026962f 0x9a352c28f0d49 0xa7c01342b98572)) (q (w 0xa8e1518026853f 0x9a4edc28f13b5 0x140c0134b1d994a 0x234e46980268a07) (w 0x9a053c28f014d 0x2b1c01348ff91fe 0x91e1238026958f 0x9a3e3c7c7004d))) (q (q (w 0x118c01344e789ce 0x2c7e68c802688c7 0x9a115c28f0455 0xa7401348299052) (w 0x9e4e08026853b 0x2652080c28f0201 0x22d200ec01f003a 0x320a00fc8bb001a)) (q (w 0x293c458852b01be 0xa3e017885b02da 0x389c0b7873105dd 0x216c0b68a4f1162) (w 0xfaa147c28f005e 0xa6a177c43b126a 0x20d2074c0e91eaa 0x202c41a49c197d6)))) (q (q (q (w 0x29e47138a4f07e6 0xbc42d828f03a2 0xe04294428f9162 0x19d42eb45299592) (w 0x10c458685290716 0x18ec294442d885a 0x2fac068842d02b6 0x29bc1968c1908e6)) (q (w 0x20d4147854506c2 0x56e1e3816d07e6 0xbfc1c08b251cc5 0x100c2ca8d948703) (w 0x1dea216c16d07fe 0x1ef432a84318bce 0x30643b284350f06 0xb8409781830302))) (q (q (w 0x31341318e5b039a 0x19341c0838b0492 0x23f462e83490466 0x12644628d250abe) (w 0x1d42a2802f1196 0x23340b683f3106a 0x641e3815b085a 0x368c50f412f851e)) (q (w 0x1e24277852f13a6 0x27fc3118c19126a 0x10b4097845908da 0x20d40ad88cd0d96) (w 0x165c09c816d07e6 0x6424c887f118a 0x4be01788cb051e 0x1f6c0adc0711501))))))) (q (q (q (q (q (q (w 0x2494466418388f2 0x18d42af87990f0a 0x143c375816f0b72 0x56c53d86890fb6) (w 0xc6c0c1852d1246 0x60e01788cb0ff6 0x317446689831381 0x16e43c2855f0c9a)) (q (w 0x1f6c375816f0c6a 0x14b4491815b0d12 0xbc46587fb0636 0x4bc0c1854108e6) (w 0x3e92097c28f0032 0x1834461883505a2 0x6409781838c0e 0x414658412f851e))) (q (q (w 0xab448a8edb02fe 0xa0c5f580d1140a 0x2be21c0c07113a2 0x20d41548edb157a) (w 0x29e40b787db0702 0x60c09786bb0506 0x283200cc28f0032 0x186c57f86390d36)) (q (w 0x60e1b589ca825f 0x230a154c0e11f4d 0xaba1c0c01f0146 0x712142c2850652) (w 0x71626f848b0d6e 0x2b9a194ca230bb1 0x38ec68980bf1a4e 0x137c68185890916)))) (q (q (q (w 0x546182815087e7 0x30ba216c58713a9 0x31ea297c5850a72 0x224c47d459581a6) (w 0x1b2c1bf45958b2a 0x1b742c6871486ff 0x19d631c8cca8cab 0x3843928df10f21)) (q (w 0xf7e05183de91f7 0x214a428c85112e5 0x122c26f89910b06 0x21445c5882a924b) (w 0x218c4928af7020a 0x2496527880490a3 0x2f3249ac1811d39 0x1804465498384ea))) (q (q (w 0x18da300c30f061a 0xc3c3768c75083e 0x73e03181ce9383 0x32ea4e5c263070d) (w 0x84c33d41838306 0x36bc21549d594c6 0x288e7498866940b 0x228257cc55f1e25)) (q (w 0x1cb43c183ab178a 0x35344658c4b0216 0x14b407280d51592 0x1bc68689a114ea) (w 0x250c3fd4b0d90fe 0x353464b8b219196 0x2cf45648b20964b 0x2c3459287da9643))))) (q (q (q (q (w 0x230c0fe86091642 0x2c3641a83610cb2 0x144c03788011341 0x16842cf87db08be) (w 0x250c3fd8c970252 0x21fc46281fd1642 0x1f6a22fc83506c2 0x1fec4508c970aba)) (q (w 0x117c42a8b211286 0x1c5c2af88cb0d92 0xd84586871b14c6 0x1574450445f9182) (w 0x26cc29448018fb6 0x325c57c8fbd05fe 0x157c5a887fb06c2 0x157c13188c11002))) (q (q (w 0x198438b86c919ca 0x232c1b0801908be 0x117c0fa86611b3a 0x254222fc8670032) (w 0x2af459086611686 0xd84460845f1306 0x232222fc8670032 0x60e433845f0306)) (q (w 0x142222fc6890dd5 0x7b62ac81ed0c72 0x7b2294c96b0e2d 0x18522acc5510a76) (w 0x256a246c48f091a 0xc3c0ac448f80b6 0x289c4ae900e82b3 0x10f62ba843c8c2b)))) (q (q (q (w 0x1c5e7528f4b1301 0x3692400c3df1879 0x82610486eb0d0e 0x29841048bed0ec5) (w 0xc541b889970452 0x327c416883b13de 0x29344fb42099002 0x9e40b7863292a3)) (q (w 0x23f4326834912a2 0x82441582cb18ba 0x20c44008b51106e 0x12d46c342098fda) (w 0x256e51487cf0c67 0x337425980bf15cd 0x1fbc3108a710b06 0x122c3e7895b0d6e))) (q (q (w 0x1c417b40bf89be 0x12c41d183e907ce 0x21044c9811f01a2 0x292c42180c1076e) (w 0x13bc5958a710b06 0x2fc2cb882d1076 0x137c4c887ef1062 0x216436a40bf8916)) (q (w 0x137c08f80d10962 0x2fc31940c1820a 0x41426f848b1322 0x3e407a8170817f) (w 0x454089879d10b2 0xbde26f85871b0e 0x2ecc091822917ed 0x143c5da81d913de)))))) (q (q (q (q (q (w 0x1aec1be84b31056 0x245406980dd0f9a 0x2104418882d1076 0x137c24580d11a26) (w 0x44448a87cc86fb 0x47c236837d0fda 0xdf626f8831020a 0xdf43f780c11b0d)) (q (w 0x18ac25940c185ee 0x14d42c1811f01a2 0x41405f80c10812 0x2bdc05fc4df0916) (w 0x5c40b68b8c8183 0x1aec47e83531056 0x122c68984b31082 0x2fc681884309be))) (q (q (w 0x160c6c387ef0abe 0x1e7217bc0c10b0e 0xd2407a80ef091e 0x329c42088fd02e2) (w 0x137c34c86bb0d66 0x157c05f8d031086 0x20f417b80c10b0e 0x122c06085870b06)) (q (w 0x30cc38b40bf89be 0x196441c8a29077a 0x36b4421871b0c9a 0xd2411482090abe) (w 0x1fb430889ef06e2 0x200441881bf105a 0x30641580bf106a 0x14bc0b58d4f1b0d)))) (q (q (q (w 0x33ec4fb805f149a 0x20d441882491d36 0xd24060882b017e 0x20ac1b8882b06ee) (w 0x8260b5895082e3 0x20e41de898515f9 0x8240cb832d14a2 0x291406085451062)) (q (w 0xc3c35d838f05fe 0x20d4400882b02e2 0x20d44158e9b017e 0xc7471f40c1817e) (w 0xc642788df682e3 0xefc0b887ed0502 0xd5c1aa848709fe 0x2c040868e2d0afa))) (q (q (w 0x2004418882d1076 0x30416580bf106a 0x13fc1dc899c82e3 0x2a9c6ee857d06ae) (w 0x1bb420f8b010aea 0xb2c36581711cc6 0x20d440088310182 0x2fe416883b017e)) (q (w 0x2fc41b85671061 0x48c021872c8183 0xff408684c50036 0x327c2cf8df10a26) (w 0x20dc400882d1076 0xaba060c0c1017e 0xaba0b8c33b032a 0x205c7474209832e))))) (q (q (q (q (w 0x20dc2b580c085ef 0x88442140c1817e 0x1bb43b9881686fb 0x1d94424830f18ea) (w 0x3840c2438f8452 0x1a246a583bf852e 0x20ec3af8749071e 0xc3c1bb8229105a)) (q (w 0x20ac41b894d1aae 0x2fb4415438f8596 0x121c1c78830890f 0x212a1c7c0bf0596) (w 0x14841fe876506ae 0x144c41686cb17c2 0x35450744879076 0x1e44243820d01c2))) (q (q (w 0x398c37685210a26 0x2f8441d882d1062 0xe3c05f88370d96 0x253c1ab8a88890f) (w 0x1b2c5f0882d1076 0x14d618c80bf106e 0x14d2319c56312d1 0x20c424386331c9e)) (q (w 0x121e05f8837071e 0x1ca461f89b912dd 0x373c3d687b1143e 0x2e1229ac6e70c6e) (w 0x20dc1c786338ae2 0x14d21c7c487017e 0x402c4e986ed041e 0x20b441d8525172e)))) (q (q (q (w 0x1fb2243c2cb0d96 0x20dc41884870502 0x2f12243c38f017e 0x1fac41883a312b6) (w 0x30441a80bf106e 0x215451480868a6b 0x1b9e418811509ba 0x2fec37383c90819)) (q (w 0x102420186dd0b1a 0x3dc24580bf106e 0xf22373c0c1106a 0x1c5e060883501ee) (w 0x1ec6060895b1069 0x122c38b86d509b9 0x21c06088350fd6 0x20c405f88370f62))) (q (q (w 0x1f3e2c78fe88e2f 0x20d43f586e70e2e 0x884421838f0182 0x2fc41b84871056) (w 0x180a38bc83b105a 0x207452282b7032a 0x45404d879d13ca 0x21c26e84570226)) (q (w 0x1ec42c784710cbe 0x1c5c2a7853d1b0e 0x20d407b86bb0916 0x210c1c782830182) (w 0x20dc243882b0442 0x20c441d882d017e 0x2fc7388836810f 0x6543738534832b)))))))) (q (q (q (q (q (q (w 0x20c404387cd08ce 0x20ac1108843071e 0x20b405f8837090e 0x10e45a840879076) (w 0x1bb436685a30bf2 0x1fb430881958a4a 0x20b4243882b010e 0x21e37280bf106e)) (q (w 0x21c420855105a5 0x8821c7c0c1106a 0xe3c421882d1076 0x251a1c7c0bf106e) (w 0xe3c41584878672 0xe3e04388410aa2 0x65c22c8f3703fd 0x143c2568fb30b46))) (q (q (w 0x203c4a3869b0d3e 0x20dc31c842915fe 0x21c4208333017e 0x402c3ba87868a6b) (w 0x49408f85f980da 0x20ec165853501ba 0xe3c3f68831105a 0x3eca1c7c0bf106e)) (q (w 0x30441a82d31a36 0x20ac1be80871082 0x20dc416883b071e 0x13844454087817e) (w 0x21c804883e817f 0x9b432f8fb28183 0x20dc23e86ad1346 0xb4e043883f0182)))) (q (q (q (w 0x20ac30d888f13e5 0x210c043883f1d26 0x1aac3f642d385a6 0x30441b847d05a6) (w 0x19e2060c087107e 0x2aec7d9844708a2 0x20fc060861b0c72 0x402441b40c1810e)) (q (w 0x21c41f80c108fa 0x3061808fe0810f 0xb4e5e38703106d 0xcfa1bec9b11081) (w 0x3a3434482ff1212 0x36bc4a3438f8e12 0x19121bec37d0a6b 0x11b469285b91cf6))) (q (q (w 0x20fc48188330b0e 0x492301c0871d26 0x20cc69286459cf6 0x2ec04746ab810e) (w 0xff471586911e22 0xe941e085e3134a 0x13bc1f683eb074e 0x11cc23c8d87149a)) (q (w 0x20cc416883b08b2 0x2932047c831010e 0x20c42dc86ab02de 0x7f407281568177) (w 0x18ec593878504c6 0x23c05d85831b0e 0xd24326864f0c06 0x210436588fd18ba))))) (q (q (q (q (w 0x177c5148903005e 0x3a4c41f80871066 0x28620fec37d1056 0x264420863910ba) (w 0x20dc04388331056 0x21020fec37d03fa 0x7f44218cf714b2 0x9b2131c0871066)) (q (w 0x21c26186b10b12 0x38c2fa875e86fb 0x2fb412a824f122a 0x20ec61787cd02ae) (w 0x21c4198831105a 0x184473d8a3882af 0x20cc0ab824f8fda 0xdf4420882b010e))) (q (q (w 0x93c41941578b12 0x18b2127c841010e 0xb2c0ab437d87ba 0x20dc0fe884302af) (w 0x3947d041fd84c6 0x3943a58e5e84c7 0x23dc41843a7861e 0x20cc0fe883508fe)) (q (w 0x6dc41b41fd810e 0x29c11d80fc8987 0x183c4c48de912e2 0xed426186b10b86) (w 0x18e45bc8ec30072 0x20c4416883b0d62 0x7f441c80871066 0x21c52c88328477)))) (q (q (q (w 0x317432686788987 0x361c421863b08e6 0x5f441a85830b12 0x2eaa2f1c0871066) (w 0x17ec1db83eb137a 0x11e45268c5d0c9a 0x170c16585b908b2 0x5f441a8d650bc6)) (q (w 0x8ec42084c3106e 0x21c41988310c1e 0x7f441c800d107e 0x20cc1d388548b73) (w 0x293432245e3810e 0x20ac2dc816f02da 0x210426188370bc6 0x20e4418860f0476))) (q (q (w 0x7f6043883303fa 0x75211dc9b510a9 0x169c42a44c38872 0x210404388330b73) (w 0x16f60fe85bd1056 0x210a2f1c57103f9 0x33dc42146118cb2 0x16f60fe85bd0ae2)) (q (w 0x170c56a89c903fd 0xf2c31e863b1b0e 0xde2322c5c30bf6 0xe421188551c0a) (w 0x21c32285d30baa 0x255462643798b86 0x220415a8d870716 0x20ac0b68ac9078e)))))) (q (q (q (q (q (w 0x7f42af8ad5074e 0xf2c2fe85bd106e 0x389c3f685c30bf6 0xde435c86b11082) (w 0x184415ac0871066 0xde42688b4686f3 0x1934043883303fa 0x5fc4ca42b5856a)) (q (w 0x3942e985d50746 0xad4053884086f3 0x2102053c60f10aa 0xad65a3870b1e2a) (w 0x29c41c865106ae 0xb4e55d82d28797 0xa82211c4f306e1 0x1a3c28044d181ce))) (q (q (w 0x2512073c0e70e4e 0x20dc4a3802f05fe 0x264c26144f38bc6 0x1d9439283c107d6) (w 0x35c0718be30ebe 0x1f345268fa104aa 0x20ec415824f185e 0x20cc303855f105a)) (q (w 0x3542127c841010e 0x23c71582b501ae 0xfac1f6843f0782 0x11e46c38a4d09de) (w 0x180c05d845908e6 0x7f42af883b049e 0xb4c41f86070796 0x21c41980a71072)))) (q (q (q (w 0x23e27988410d96 0x274c107878f143d 0x158c2b6851d07ae 0x23c41b40bb8d96) (w 0x20ec27988410176 0x7f40438833105a 0x15dc2bf83fc811f 0x2e641138b3e8177)) (q (w 0x23e0478830849f 0x20b441d85650895 0x2104165882b0a3a 0x2e3a15ac0871066) (w 0x20fc30382b508c2 0x20e40fe884108fa 0x20cc418808f014e 0x23c4218cf7010e))) (q (q (w 0x20da053c1fd0ade 0x23c42180a702ae 0x7f40be889c811f 0x21c419808f106a) (w 0x20d43378830814f 0x23c053883f1066 0x2a7c4f9408f810e 0x2f1c30d883507be)) (q (w 0x29e3f680871066 0x21c41983f70fd9 0x32ba0abc08f0a1e 0x3b0c42b88391452) (w 0xe9442586351076 0x128c34584810746 0x1bb418e8309155a 0x55c41582cb0d96))))) (q (q (w 0x143c416883b145e 0x1fb471386b9011e 0x20cc053883f1062 0x21c4198e7b010e) (w 0x49401f8560814f 0x20cc41d8e7b023e 0x14dc6c38435010e 0x20c405388410a8e)) (q (w 0xaba053c08f0a1e 0x8ec42041578336 0x20cc1b5850f0a96 0x1c520fec08f010e) (w 0x1bb442186c90cd6 0x8ee17f89e51242 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(4,1805979735667294212),(6,2040039),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(12,1013427576855535702),(13,180229),(14,382835106726879237),(15,116556286443604),(19,9002880403865360244788),(23,16980385985),(25,14228693133),(30,139103723774005),(32,21441953300487),(38,104465953792135),(41,139649050722388),(42,13825794191),(57,3837251565841264443409),(59,66527433515093),(62,12953002056),(64,468412297619251205),(67,14295564328),(68,9335034403677772824780),(69,66498484113164671900614789),(71,14765326376),(72,2150098845719447346883893393530886),(73,9003002018100078551188),(75,8781505959783715446919),(76,69827377766485),(81,16979255381),(83,123706333691944),(92,563008234047856712),(93,15053115179580162408514),(95,139104932782293),(96,35738087759892),(97,544759511601986155631854461073),(98,1013428677172764817),(100,134155922415812),(101,7822284264151601283133),(102,572025878327337013),(103,7748474768760792842387),(115,1139457439331426333),(116,46733271146501),(118,86321663205428),(120,117107988783156),(121,86321663090740),(123,117108525670452),(124,117107988668468),(125,702643465285042229),(126,139102986289204),(127,4685968447862754230310),(128,8302030241947182080053),(129,1139547609687719989),(136,68010268680586249578455185),(139,563000534983155748),(148,563017030140936269),(150,490925348289355796),(151,139104932626620),(153,1062963875161890992),(154,1035947775090065607),(157,1480779323962796200058799742124041),(159,4612122900578537996300),(160,619027450555939875047811031189),(163,467994533489602041545992814728),(168,15089999660526313381934),(169,262468980880201815603684622340),(171,9002857882566674915380),(172,563009331411722260),(173,40135731421201),(176,1013428127953821748),(177,56631157776457),(184,73751042816591677388529716),(187,2150098844208105591415719610859524),(188,8302007728900605714580),(189,1062977067220328529),(190,123703179010133),(193,140202094542912),(194,1315075283132653572),(195,1315079681447600132),(196,95119098552372),(199,92919806599220),(200,11342749748),(202,4612122903879489126429),(203,11611185204),(205,11074052148),(206,774711505958502453),(210,1324083581899038726),(211,88859885123832280323784710),(217,15436669071),(219,477434892520071234),(223,139102516093015),(224,876630),(226,8302025744948517314766),(227,53332622827593),(231,468400752277356551),(232,123708011126856),(233,2150175605558739445823429243478038),(234,1010196854899825853960200667180),(235,69826370871355),(236,68723839320093),(246,574471886228757649197180223644),(249,1436706559140151340),(252,32039670463549668084514857),(253,864795044049289269),(254,8523409164339484565544),(255,12483674284),(260,9002857882568352759860),(262,572025875709927444),(265,12819341489),(272,572015433302425665),(277,1040449169988845621),(282,77078282337941882249027756),(283,119687567144357779625836585),(284,62871743399174749788635270),(285,4503207496314878771483960085479464),(288,32038674262801896899411984),(289,9335151503865624060082),(290,16040190086),(291,9298122889581065871412),(294,14610298719827592028177),(295,4685968447862754123823),(297,309521885895968766771362668552),(298,68723839180817),(304,869295893890965649),(305,46734143561745),(306,1148557008301637718),(307,140203303690433),(310,1148557009576771804),(313,990910129817288852),(320,117110941655092),(321,1466420),(322,9002853371271070253108),(323,12013690932),(326,1769950940997263366),(327,8301998720050741059670),(328,16711876660),(334,626471413061302566194263662644),(335,127558516842548),(336,414377898989232148),(337,1139508573870653492),(338,76473265944737116312862772),(339,846777896022474804),(340,29140413915141),(341,12953575476),(342,9002839868169239298100),(343,9002857882567748780084),(344,828757449729155124),(345,2576128492271751800856476037488669),(348,9002875900263853621300),(349,69827377872919),(350,139102985560117),(357,106114147401768),(358,12416524340),(359,16711622708),(363,64078455492399793659437109),(364,138546786934806),(365,136901614182452),(367,1116998273120665653),(370,88255421988844984502124548),(372,544975690307805220),(375,4686036001855554265096),(376,103914654621847),(379,1010196854494033513134938357819),(380,544975691784421417),(381,6510313559),(382,1013431426018943109),(392,14905446628856040898589),(399,262468980437430412743142637609),(400,307041168527758110209454997532),(401,106115557187636),(402,17614035677213385455411782785823817732),(403,9335115464621499588753),(404,73753035168549273930465332),(405,139100906020916),(406,1148541614803247264),(407,106115557072948),(408,106115556941876),(409,139101174472756),(411,954848891298914397),(413,103915459944500),(414,139100905906228),(415,139100905775156),(417,8486511172590022500448),(419,1135011021691519029),(430,140200686117036),(436,1044962122311327879),(439,563017027993190445),(441,6571758232431269002365800670634054),(444,9003074085040836747317),(446,31435871704091249063878665),(447,314474552710721136029979852844),(448,9335088446873300566118),(449,1116958683990237225),(450,309516142871230884815804071958),(452,76775054659769705311027350),(455,5132053815797784514623326726635605),(456,80273342496835),(461,108311694327940),(462,109411205955716),(463,116008275722372),(464,124804368744580),(467,1044903838731477045),(468,1459208065542299652),(469,1459212463857246212),(474,116561924366468),(479,88253798679875045894193189),(481,1148557008770441281),(483,123708011643037),(484,990910129816895621),(488,7896071223402130219061),(489,126457663250566),(490,9408875429214580908166),(492,105561505751093),(493,17114652865),(495,8322211925),(497,9298028309044310278294),(505,1148557008301646037),(508,2039977),(509,9408641212894683930665),(510,15053020595190753755202),(512,112709740839044),(514,262470492037476332792856092678),(515,113809252466820),(517,126458401448087),(518,120406322233476),(519,68723436593188),(520,8486502191235264528531),(526,12396648917279309365264),(529,4362584109),(531,544994385696727110),(532,16980123825),(533,139104932757692),(534,74961702855364405498650744),(536,6571775565707734289381983223087108),(541,69827377635407),(542,477438191860375628),(549,20771337627079958997007374020858363969),(553,122607224676495),(554,1787969188669833225),(559,68726724984883),(561,631407757716949871962086228020),(562,1139537163924217958),(564,490938544308133925),(579,139102986444957),(580,468430991934496847),(582,117112150016204),(583,109414159106183),(586,9335047913376740253780),(587,1044962121573064870),(594,123314344747337198137344066),(595,851230912812589076),(598,584376011005927966967048994868),(600,990910679573102740),(602,1040451374985887949),(604,9261364524272049627284),(606,9335047910077265846336),(607,1139533865389334624),(608,122407650382626227061620802),(612,2576175538225075449395465035399212),(615,9408884439714182652111),(616,414377898989232157),(617,14966907031),(627,7822090597270244720668),(632,40135731363845),(634,21103644608692306631059480887750082564),(635,14757823148216879308818),(636,139103791775908),(638,53332153114644),(639,6308945990),(641,1139534963693428788),(642,1148544363515281623),(643,980486898419940586668629180445),(644,8707908162163903733966),(645,76776087803544670194516123),(650,1139534415682797773),(652,57733181584613656612864136),(657,20605184110272661131733090320148119556),(660,140204511707308),(662,963856087936049173),(663,1148541614735728785),(664,20605184107795874617124120365495451668),(666,139102985904193),(681,1121517267924459716),(683,9002857885867223064628),(684,76473118388803323393851596),(685,65894427121817113412665477),(686,53332622778385),(688,32039928803546089866297350),(691,53332153065545),(697,572013783632502857),(698,745559),(700,6510272597),(704,32040334672454706132516886),(712,104465953087511),(714,14647831753209508339741),(716,1139537713949221070),(718,1121518367771648213),(723,8559852253486671994933),(724,14905541226988472582185),(728,1148544913673674942),(730,106115557081140),(731,558512881428783188),(732,8560329650441141526593),(736,1121517267924459668),(740,10134036521),(741,127557309030589),(742,46732801130504),(744,67103316034376716025143337),(747,129757942939812),(750,1071984270166614182),(752,851249055560015940),(754,309514329667076999896671723580),(759,1148555359772344495),(760,32038969482774016138862596),(761,32039227741695748285472772),(762,218257487486980),(763,9002984003701568995476),(764,314468810091703526855788388361),(768,66801047699485813583093813),(778,1842020080779960361),(779,1139537714016329906),(780,9335169515514951745656),(784,1013430327178879126),(785,468418346611146793),(788,16980386011),(789,9039940546092263465166),(790,468430990793515055),(791,1842020080779714564),(792,572024229798355023),(793,8523620411),(795,200118431744044),(805,8523358268),(809,572008835024666671),(810,140203706245335),(811,1648386740299874350),(814,46733606740021),(818,563017027187785773),(819,140203303690415),(820,1139547059529613432),(822,1144045712428351662),(823,9187235201279215607848),(824,1135012667737473111),(825,76472675617392213225611412),(826,139103322153148),(827,1751958533525987372),(848,9335016377178527531072),(850,604180029024761085214239809589),(855,138004548583588),(858,16980549684),(860,2007092),(861,16443416628),(864,5704491030),(865,558512880086581315),(866,995412629462950021),(867,3837161480654375944197),(871,9335065932723589333078),(874,118210721669252),(880,7674683292164526555269),(881,1135012671898640540),(889,68725852823612),(890,68723839205421),(891,2576128482901764983543864599035908),(896,139104060407996),(898,6510272582),(911,436900845800972297),(912,1751936540138848260),(913,38388006918186353922916405),(914,1787965337157812228),(916,1751958533056086060),(917,1823994134176776196),(918,1842008532686258180),(919,7748326147773932134452),(920,12617850932),(921,68723839180841),(922,3318031),(923,2039860),(925,3252501),(926,207993875794555023565875363844),(927,3318037),(928,32038674249289998237229062),(929,3318043),(931,3219749),(932,3252517),(935,3350821),(937,3252519),(938,1116978477548609557),(939,67103316034376716025143304),(940,3350823),(941,1769972931565568044),(942,1787960941393371154),(943,1783483730447679532),(944,118209849376915),(945,1819512527466643500),(946,1842030525603495980),(949,1176501089039917271056484411686916),(950,35737685041181),(951,14499618272979467206722),(952,1787969188669866002),(953,6510207049),(954,69825498669085),(956,32988905766917),(957,97926828689894800309157892),(959,3252549),(960,3318085),(962,1071986468787331217),(964,68727664648261),(965,4501505510174121058354),(966,14942340130748496445506),(967,53332018831433),(968,14610298737421724516418),(969,3318097),(970,3318109),(971,1121518367436087446),(972,9408852910117939150934),(973,80273342496875),(974,756685010740740136),(975,67103352950438941372235908),(976,138555176222816),(977,80273342496840),(979,954843394345042004),(980,14832099425),(981,864771401797632064),(988,1134987379439861884),(991,1143994578694602878),(992,963850593599782998),(993,1035908187637710950),(994,1008886589873487968),(995,9298118361792853803060),(997,1139503624390484020),(999,9408843900169972523205),(1002,657604719426961424),(1008,32039854985043497655132164),(1009,68726724976693),(1013,8117535783463230349364),(1018,1040437629144105110),(1025,1144032512986611838),(1029,46734143561769),(1030,1139529467276435661),(1031,16980082875),(1032,129757875970212),(1033,140202632265773),(1034,262463237744553761984366157830),(1036,16980336853),(1037,563009331411722276),(1039,2040024),(1040,17281667831034415822194456043303616518),(1041,9408852904067873054825),(1042,1148557008100360405),(1043,76170370343991461681528893),(1044,15503564852),(1047,1134992872366907445),(1058,1013430327111753888),(1059,9298113844446847803421),(1060,2535563673064706745951360481869868),(1062,16644776003),(1063,9408956492909435781240),(1064,8523409190181766955072),(1065,8523377663884393971776),(1066,1892404),(1067,4021867631414518071340),(1069,138552828133500),(1072,2150098844208105591415721020260358),(1079,2150098845719447346883892655210500),(1084,1117012568181407864),(1086,8117504253867792375965),(1088,130857454805197),(1090,4095636594410358423596),(1092,1148519071996018838),(1094,1148555358832640172),(1095,69823350874141),(1096,68725651234869),(1098,1116972980930379896),(1100,314467601055266502029913276420),(1108,563000535318700052),(1116,1000287592114058615634027421734),(1123,990910679573217413),(1129,869292596161462324),(1134,77078356129417375983075356),(1139,12818325564),(1141,990910679573217301),(1143,14905541226988472623148),(1147,463922444504809545),(1148,5704687638),(1149,17614238570641620622588729482119626758),(1150,69827377741886),(1151,101166211055668),(1152,262470492037476336642019180553),(1154,9002984003701568602245),(1155,77077802650525173931810908),(1157,1148536666665394383),(1158,7564052382712138514580),(1159,29140346839060),(1160,1139544861647282388),(1161,139103321694260),(1162,4899127313),(1163,990910129816969349),(1164,1139537164662710374),(1165,1148557009912430812),(1166,463918595274473513),(1167,1787965339506728964),(1168,69827377725500),(1169,68723033915421),(1170,9150598488138068492316),(1171,314474552821518694062750154812),(1172,171520758116787438012234728710075478032402),(1173,1148557009576755388),(1174,12483698833),(1175,2515281262251981731506388558430236),(1176,9408879931164470018088),(1177,139104932921560),(1178,4021858611570007154696),(1179,139103792021700),(1180,77076142290419659933319322),(1181,1148557008301646014),(1182,31434469625427112065409032),(1183,262463237818372264576912957446),(1184,1148557009576886460),(1185,68725986730013),(1187,16980345020),(1188,139104060145843),(1189,139104663568468),(1190,68723839246381),(1191,262470492037476332793191841836),(1193,968375086901174407),(1195,1130524467044843668),(1196,2150190462048247420007041680424964),(1198,5838807047),(1199,9335025395928627650708),(1200,139102516387892),(1201,139102986543292),(1202,140204712763549),(1203,1139538264241963181),(1204,68725987065947),(1205,17114325164),(1206,119687567288493311418531906),(1207,69825498669118),(1209,1013431976379195590),(1210,1139534415481462938),(1211,1098981675520786484),(1212,382843355748802580),(1213,1148557008301629628),(1214,1144045712428294318),(1215,17114652807),(1219,572025878662783005),(1220,1099005867595538637),(1221,1071984268421759057),(1222,136903694680233),(1223,77077212210552893074104390),(1224,8523409190731657134287),(1225,4686036001855420047430),(1227,5839069191),(1228,6510272579),(1229,563000536660975669),(1230,274854729019115366590001463342),(1231,8523358256),(1232,2751643665),(1233,140204713033950),(1235,2150190453584585897409895756611588),(1236,1121523864859050056),(1237,262470492258846274375257702404),(1238,139100905914420),(1239,9002970490152766119957),(1240,69827377741889),(1242,58034638010511503456116776),(1243,136900204724276),(1245,8523620432),(1246,5704687624),(1247,7084401000295847854108),(1248,13429792702688546693164),(1249,140200685781044),(1250,1126034062429536443),(1251,563008234047840309),(1252,1099002568590942395),(1253,869299194305118383),(1254,32039854985043498058162180),(1255,139102986444973),(1256,12953526324),(1257,69827377856604),(1258,9408979019155319357629),(1259,1139544860908855470),(1260,436895897461628957),(1261,85771907293237),(1262,90713266470932),(1263,11878801468),(1264,1144000075715485717),(1265,53332622876701),(1266,103915527053364),(1267,68723839246384),(1268,130857454665901),(1269,69827377504309),(1270,851272699623800885),(1271,68723839205405),(1272,136904768676053),(1273,16712007732),(1274,140204578291884),(1275,712712),(1276,5839069225),(1277,8117414155484147056661),(1278,1237000),(1279,544979540276461609),(1280,85767611654165),(1281,14026547292),(1282,1139547609150513217),(1283,1148557005885472820),(1284,140202833797292),(1285,50583239565348),(1286,1121526065158439108),(1288,70122309606510825361022997),(1289,614092010897349625797971738676),(1290,101166815035444),(1291,828760197904244788),(1292,8523620444),(1293,1139534415615606868),(1294,16040058967),(1295,32947139699609123953328172),(1296,1071986469256175665),(1297,136903559659584),(1298,15503908999),(1300,126455112474729),(1301,106115623993396),(1302,139101174136884),(1303,563009333223923732),(1304,139101174267956),(1305,127550664253477),(1306,140204712902708),(1307,140204712501300),(1308,562996686692261908),(1309,869298093988110388),(1310,69825297104947),(1311,139103792021668),(1312,468430988847120391),(1313,92370050818182),(1314,1098981674178478132),(1315,46732801359908),(1316,71333560125763489279221905),(1319,8301998720048258031644),(1320,140203236442318),(1321,9150598488138068787264),(1322,9408852906269715611783),(1323,8560329672983143260247),(1324,68725987065941),(1325,139104999809181),(1326,14966071388),(1327,1139532216055480416),(1330,1463717712080592900),(1331,712724),(1332,117661570228358),(1333,1071984268556165296),(1334,68010121097625910757654649),(1335,140202833830081),(1337,1067421839351357493),(1338,3556835333),(1339,6510272592),(1340,12953321524),(1341,563000534983155732),(1342,98410317651988),(1343,3556950035),(1344,3557007368),(1345,1098984424568160308),(1346,9297861642866104115241),(1347,1237012),(1348,69827377766462),(1349,604181237950603217833564741682),(1350,869298640253255708),(1351,1013428127954141332),(1352,1040437078246555688),(1353,1013430327111753878),(1354,35738154770449),(1355,68725987008597),(1356,959348643239198748),(1357,1139531665157562388),(1358,140204712976436),(1360,130857454641328),(1361,1121523864994226360),(1362,468414496642506790),(1363,69825901289545),(1364,4058752127208035762198),(1365,6198813155830515793960),(1366,562996688168656916),(1367,828760198508224564),(1368,101166076821556),(1369,127558852591782),(1370,887303695867617333),(1371,959376132037197876),(1372,1008859098793811989),(1373,139104932823208),(1375,1117010915222388856),(1376,1148555359034204353),(1377,972894631259168916),(1378,9664012297),(1379,9335020892328060756020),(1380,106115557081245),(1381,8486515701484524347494),(1382,109413756452999),(1383,76473118397796775732740149),(1384,314470321470415540720478142508),(1385,56631359103049),(1387,1010196854899879905402200621122),(1388,11879309377),(1389,1013428677844263072),(1390,73753072152125359902728340),(1391,2150175607069564678944540112306220),(1392,140202632290356),(1393,118207835963539),(1394,12952707139),(1395,8191327264453851922564),(1396,139101174431904),(1397,463922444504735766),(1398,139103388901428),(1399,4361203381411245748106015319760948),(1400,1148524020201046182),(1401,3557064723),(1402,7896071221203576725568),(1403,1013431976379195542),(1405,126451958226985),(1406,17114579116),(1407,16980590780),(1409,2515281262251981731508037960089628),(1410,81917173448740),(1411,1148557005885349940),(1412,9187496469986557329461),(1413,702644564997996597),(1415,140200685658164),(1416,15503769766),(1417,9335047902374241239068),(1418,1135033558257049705),(1419,1148557008368713780),(1420,1013431426489106504),(1421,9003002018649833971859),(1422,959367887646138420),(1423,139102986444852),(1425,32039670463553516509429801),(1427,130855844028592),(1429,140203236532443),(1430,828753599424872499),(1431,1139533859148005463),(1432,69827377684545),(1433,2751700997),(1434,986374640124461203),(1435,16980582584),(1436,9298194909241751183401),(1437,1139534415213011092),(1438,139101174472878),(1439,554003234286264358),(1440,1013430876934693071),(1441,140203706007731),(1443,69827377872958),(1444,140202632265900),(1445,9298194926832661831741),(1446,1134992872836702269),(1448,68725987065885),(1449,1148541614803321039),(1451,1139540462392541341),(1454,5704491016),(1456,140204712902846),(1458,3557105669),(1459,6510313563),(1461,69825498669141),(1462,6510305365),(1463,696339),(1464,32039670463553517516062761),(1466,1148520721666113702),(1467,139104932528297),(1468,16980435108),(1469,981897982156210240),(1471,9335088446322269692009),(1472,17046528094),(1474,8523595835),(1475,262470492037476336642019180548),(1476,218258762907689),(1477,4899282966),(1478,1013428677710028960),(1480,1035913684323213340),(1483,68725651234845),(1484,69827176046639),(1485,6174711875),(1489,20251647521559262446026768),(1491,262470492148165809933201719312),(1495,1135025313731870844),(1497,68725651284013),(1498,68725651284027),(1499,468430992672219143),(1500,5704589317),(1502,468430992672825423),(1505,1148545463832150192),(1506,468427692459982865),(1507,16711950551),(1508,2211045119104011747347490360803356),(1513,1139537164662259776),(1514,8523702366),(1515,69825297129531),(1517,140203236507838),(1518,9003002018100078477460),(1519,468418346611163177),(1521,69827377504315),(1522,207993875794555024665588318212),(1523,53332622827535),(1524,108312969494662),(1525,4899282964),(1526,8389140539),(1527,1148557009174143191),(1528,468396903785209861),(1530,1148555359436914878),(1534,14647097636781151133702),(1536,50583239294995),(1537,68725181661213),(1538,69826370846779),(1539,140204712927439),(1540,1148557009576493229),(1542,104465551245351),(1543,104465550336023),(1545,76471494859125663271723153),(1546,14905446628855839596585),(1547,127558852821167),(1548,981902380337037398),(1549,869298094524989615),(1551,1148548762098712766),(1552,74961592143371466978656376),(1554,999917329072046230),(1555,752158315127275528),(1556,76473561164703735578198173),(1557,140202632290476),(1559,1013431976714281105),(1560,999917878961684551),(1561,56630687899667),(1562,4058752127208774099017),(1563,50583239565331),(1564,968378385436033159),(1567,122408425186410819356295234),(1568,119688342092277903713206338),(1570,77077507502623843809411206),(1571,6375858184),(1573,68725986926609),(1574,12953534641),(1575,68725986992205),(1578,869298094524858513),(1580,999917878962077831),(1582,69827377872990),(1583,140204511314095),(1584,140204712829133),(1585,54432000286740),(1586,56630687998025),(1587,10404369013426366930965),(1588,138546786934804),(1589,69825498619933),(1593,139653010940109),(1594,563017030878896181),(1595,131407076188294),(1596,126457864577158),(1598,515044718533180521813973803150),(1599,101166210342935),(1600,1121514519010779269),(1602,14563614787),(1603,140203236270257),(1604,972894631594852500),(1605,140204176163038),(1606,69827377766429),(1607,139102986404013),(1608,69521204589670402033369222),(1609,4058752127208774033481),(1611,869299194304897169),(1614,6493974569610265034833),(1615,6308945939),(1619,972895731307823254),(1622,130857722839121),(1623,468430992672546863),(1625,314468809648950143341558071337),(1627,68723839320123),(1628,2150168177918503742550628840783876),(1629,2039992),(1630,10810269458237556883522),(1631,463918595878494230),(1633,851262251578654805),(1638,1148538315932745878),(1639,972895731307823239),(1640,68725987041367),(1641,68726725025851),(1643,5704802357),(1645,69827377520690),(1646,9003002018649834406021),(1647,9187469459386929922181),(1648,68725986992195),(1649,3557007382),(1650,140202632265903),(1654,140204511650014),(1655,35738289086493),(1656,5839020054),(1657,53332488618063),(1658,16980590812),(1659,17114833116),(1661,140202833731774),(1664,66525352976425),(1665,1148541614467752086),(1666,1139540462862344349),(1667,1035933475532513344),(1668,1139548158973976733),(1670,2751627281),(1671,9335178530960543547549),(1675,972895731106570390),(1677,140204712845519),(1678,1040450275608535175),(1679,35738288988177),(1685,5838905363),(1689,121510061416542),(1690,1130525566757953671),(1692,9408852908468806017232),(1695,1220695),(1696,57179504140296),(1698,140203706269889),(1699,1315079681783144452),(1702,17114833084),(1703,7563957791726800871560),(1705,46734143463453),(1706,8120721449),(1707,68723839320117),(1709,1220630),(1711,69521425955105635693084806),(1712,97867676172351),(1714,15503909071),(1715,990910679573217476),(1717,139104932921528),(1719,1824004582758588422),(1720,3837251568588701106181),(1721,1062977069368344687),(1724,7010591492808464834580),(1725,8781713156154913759408),(1727,32040297616812779986280454),(1731,981897982156013608),(1733,1013430876934627488),(1735,9408852905719624155286),(1736,1148545463832068262),(1738,1013431975707672733),(1739,88859885128367218314510342),(1742,140204713033900),(1743,382846104058011670),(1745,563017029805056045),(1748,136347495243796),(1749,1139534415213011140),(1750,8523538497),(1751,12684615745),(1753,563017029805154349),(1755,16712106153),(1757,140204712976574),(1760,572025879535558743),(1762,53332488560657),(1768,139102516682909),(1771,69825498677335),(1772,16711868629),(1776,1144041864137384101),(1779,116561924366501),(1780,1139538264174731440),(1782,46733271195701),(1784,6510329933),(1786,1144037465621504206),(1788,51681207427091),(1789,3837386691974174941191),(1790,1035907085978312785),(1792,1134986279256858705),(1793,544759510679549845812714553484),(1795,178283314408939000453610389508),(1796,16980582569),(1797,1008926177124515936),(1801,122060287959187),(1802,626471413061271037147977580700),(1805,116558701961237),(1810,110621398427152135985020977),(1811,68725181423645),(1812,1148555359906676908),(1813,262470492295739760873408970758),(1814,8523538514),(1815,8302034749398522790045),(1817,69823350923293),(1820,17114652838),(1821,1139534415213011077),(1825,8707908152267560771760),(1826,5839167541),(1827,15089914069593136472110),(1828,563003285440045109),(1831,68725986926665),(1834,116561924366473),(1835,990910679572848773),(1836,2150158270771006118241827769647143),(1837,468414496642506788),(1838,126457663250599),(1840,136349106503689),(1841,69827377856572),(1845,4058752127208505663561),(1849,12013912236),(1851,869295895099048086),(1852,3837242549296160636935),(1855,68725584339004),(1858,8302030241949530955840),(1860,468400752277233669),(1862,626471413061253009550160543838),(1865,2040001),(1867,292763115857453076),(1868,136347495620649),(1872,17114652870),(1875,1783483730917580844),(1876,91263827615773),(1877,35737148137501),(1878,210474592314386612064247398404),(1883,149741855825782718108185127149784916967428),(1884,869295894830612630),(1885,140204511576257),(1886,139646432780308),(1889,134156258173124),(1892,68723033800733),(1894,262474421747429417079835607044),(1896,200118431744061),(1898,69827377356839),(1899,1135026966690889852),(1900,1035947774888738918),(1901,12953575596),(1902,140204713025767),(1910,127556503576740),(1912,5838905373),(1913,88859885128367218314510359),(1918,14905446628856040955950),(1920,9335151500564068925597),(1923,9371648620262064889941),(1934,2576121063724932449364843182899244),(1937,88253540411941717050294276),(1940,572025878663061589),(1946,1044962122311000230),(1949,1139544860908699805),(1951,9261310487120478986302),(1954,140204712517804),(1956,9408956494009484279928),(1960,9408915964910768808070),(1964,896317492863058052),(1965,2535563671855448907461402672087084),(1967,130855843791021),(1968,1148532268081741997),(1971,74959156763273936035790868),(1973,88253983147315782721110020),(1974,9150661540731674001528),(1977,3837359656632313847816),(1978,88255237579957639766507524),(1979,140204712779965),(1982,140204712779966),(1983,140204712632477),(1990,122608030015634),(1991,1148557009576632508),(1992,9335151509363181977757),(1993,119860593524808),(1994,140204712665277),(1997,1139548710005170348),(1998,3837251556495415623687),(2000,4899110929),(2001,138001461330070),(2004,69823350825001),(2006,17114833089),(2007,1139534415614607388),(2010,1139529467276009619),(2019,122105418783588687511167017),(2021,104464745938995),(2022,69826371108911),(2023,727940178934488086356751859717),(2028,1139532216055480348),(2031,1062972121566273712),(2032,32989308690452),(2035,35737685041172),(2036,119861063303365),(2038,47833252274185),(2045,1220616),(2052,16711950549),(2053,53331481927709),(2054,97926828689898649003040838),(2055,1842008535035191302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613013 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x158215ac1971411 0x20ec0688aab0076 0x2d1a169c0871066 0xc7647787630ca2) (w 0xf2e249811309b9 0x1e7401d8d6f0ac1 0x1b2c6d9831d0796 0x29140cd82b51086)) (q (w 0x1ae4416883b0476 0x2ed40be88350b0e 0x20fc0fe883905a6 0x361c21a836b136a) (w 0x152c42085490a72 0x23c28780871066 0x16fc7798914863b 0x1d6c28587cd0ea2))) (q (q (w 0x2ecc31682b50152 0x1e74143872f0292 0x8ec522819b1486 0x102c26383cd089e) (w 0x16bc2d6831d076e 0x20d42c386b91076 0xb4c5da8a2902fa 0x26d441f81fd1072)) (q (w 0x14e46c3843506d6 0x20cc2a588410a92 0x143c41880a7010e 0x8ec52240a9811e) (w 0x1ae4709879d0336 0x20cc047850f136a 0x31620a4c36b010e 0x2a40a481fd879a)))) (q (q (q (w 0x5f441a858705a6 0x14e46c38435107e 0x152c42089b50a92 0x20c4047850f014e) (w 0x2a6043883306d6 0x5262c384e303f9 0x361c0a4866f1069 0x20cc04785490a72)) (q (w 0x19bc4194149810e 0x20c40548835010e 0x384c557879c83fb 0x161c2718283059e) (w 0x26d4054814903fa 0x143c043883306d6 0x361c2a588411062 0x23c05385490a72))) (q (q (w 0x1ae41698a828153 0x32f20a4c08f0a1e 0x940c28481074a 0x394505849f0946) (w 0x20b441d814903fb 0x1b2c376820f05fe 0xb2c047850f13a6 0x2a441580871066)) (q (w 0x14e44208d87086a 0x23c053854b0a92 0x15bc225408f9062 0x20ec0db40a78aca) (w 0x20cc0478837105a 0x2732043c831010e 0x127424f841501c6 0x2a63068f9c811f))))) (q (q (q (q (w 0x3b620a4c54712c5 0x21e211dc879001a 0x1a744af42b58b06 0xb4e5b286f68597) (w 0x17da18ec5190581 0x1cc404343cb8052 0x3f821ebc2ff079b 0xfb61828bb50936)) (q (w 0x2b7a1fbc50f120d 0x28ba205c8490ee6 0x211c403443f8a3a 0x28c466444b866e) (w 0x3d442ff444f917e 0xb3c59b447d8bfa 0x175434d86fc8903 0x2ad224dc6390c36))) (q (q (w 0x353424d812f1bc2 0x186c17f86a9001a 0x2904169412f837a 0x22c42a881028937) (w 0x40e0de80e50a5a 0x1276081812f0535 0x143c25482a11161 0x5fc31c8abb0bae)) (q (w 0x1afc0978103093a 0x27cc30d81bd0d52 0x64404341038c36 0x6467048086825f) (w 0x10242aa41038206 0x192c433440987fe 0xbfc13288cd005e 0x19fc326870a893b)))) (q (q (q (w 0x11b41a98ad90953 0x251c57f86cf0d92 0x99431c88cd093a 0x21a132c02f10ce) (w 0x3b6c51541e783ce 0x227c28f87f6893b 0x131e2b588b28987 0x1da271c98d010d)) (q (w 0x187c04344f38c12 0x78e0f180868a03 0x19645288c8714d5 0x382a28cc60f1d42) (w 0x15566b2860f1542 0x163c267869b19d9 0x196432a85548b5b 0x16be28c8555990e))) (q (q (w 0xe2a2dec26f0445 0x110c442438b86ba 0x1db411481768bc7 0x47c1bb803f06e2) (w 0x17de06e830d024a 0x10be27d842f1831 0xc72301c0df1471 0x155c01489ad0352)) (q (w 0xb3414186b50f96 0x3cc0ab4029831e 0x1f940be87d882af 0x2154467431d8fb6) (w 0xa41d08aec8aaf 0x44c14182cd12a6 0xb3439889ad142a 0x36b40df844e8053)))))) (q (q (q (q (q (w 0x184432588cc8c23 0xa417f8b070c3f 0x18fc04440298e62 0x28d44a08f7d09f6) (w 0x184451b896b1256 0x10ba27dc6b5037e 0x24ac51a89411efa 0x12fa217c6b512d6)) (q (w 0x1c042878a1904ca 0x10ba308c8cd0c72 0x13ee27d8611146e 0xcf44d68f450c3d) (w 0x17ca27dc4fb05fe 0x22bc308cbeb01b6 0x226c17f84bb0382 0x21c325833f1012))) (q (q (w 0x187e17f802909f6 0xcf430f8f451359 0x3440298a44867b 0x187e4578beb036e) (w 0x5fc0918c0f0395 0x1d45f580d1148a 0x21c14183431146 0x88430f434390aa)) (q (w 0x1ad41a180871aaa 0x13ec6a684bb0382 0x1252014c029067a 0x187449b433d8aa2) (w 0x15d400d8cb88687 0x21a24ac10d0ad6 0x36dc04343f987f2 0x187e2a8867289f7)))) (q (q (q (w 0x12da322cfad0f71 0xe7c1cd80fb0f52 0x2c7c2558ae68cd7 0x101c3358593145a) (w 0xbc3e286b3081a 0x6fc3e086450f7e 0x2a1c26e44ab8f72 0x12ac30f859301a2)) (q (w 0xe741cd81bf0f82 0xbc2068407073e 0x21e2255c6450f72 0x101c20684ab1d26) (w 0x186c0f644ab8802 0x25842728e091576 0x101c20681bf10f2 0x21e414887b90802))) (q (q (w 0x103420087b9037e 0xd0c58441ed880e 0xe840df887903da 0x100420684070736) (w 0x2fac7c941ed8f72 0xa4457680868523 0xe7c1ce84dc8523 0x101c1d0829089cb)) (q (w 0xa463dc8401081a 0x11546208a350f7d 0x157c27281050246 0x1e6c2d184610b3e) (w 0x1e8c6d587c50722 0x1f04563801701a6 0x34425b850f03da 0xe7c3dc86b30522))))) (q (q (q (q (w 0x126c3df41ed8736 0x2fac3e18d4d01aa 0x3b0c0bf89ed0c0a 0x18e42ed8acf010e) (w 0xe441d0879b0686 0x12ac3d586b30736 0x101c7c987b903da 0x3d7a0f6c401081a)) (q (w 0x15c43d589d71a66 0x8441c8879b0442 0x1ac41cd83a10bb6 0x19b40fa87b90c72) (w 0x6746a681f50f7e 0x18e42ed8ec313da 0xe6c1d083430d62 0x23e2108c4070f72))) (q (q (w 0xe7c1ce8d8f020a 0x101c200840d0112 0x8443e281ed0f4e 0x152c54d40898f72) (w 0xe6c072888f002e 0xbc3d580890f7e 0x7b43d382110f8a 0xb745bb40898f72)) (q (w 0xf7c36141ed810e 0xa461ef85b68423 0x1e621a1ca9909cd 0x11941c0449b8b12) (w 0x12ae79483de8703 0x12d2272c0f50ab5 0x1ae401344b587fe 0x9b6354826c804f)))) (q (q (q (w 0x317a273c3631395 0x29641ef436386c6 0x9860b482608ab7 0x234a2dbc6b11221) (w 0x124c208461f8506 0x124e1a08c128823 0xca2322c62510ad 0xe6c57743298d72)) (q (w 0x19be34c86a48cd7 0x287a339c6271339 0x150c2ac46258c4a 0x93e116824e8ab3) (w 0x7214ec6b50539 0x9a4043401d81c6 0x9ae135808684d3 0x21a0c5c18b010d))) (q (q (w 0x97404341898312 0x9d613a808684bb 0x21a30ec61d010d 0xb5404346138c26) (w 0xb7616e808685ab 0x21a168c2d1010d 0x97c043427784ee 0x1ee03d808684bf)) (q (w 0x21a03cc079010d 0xb34043418f831e 0x6a60d48086859b 0x21a0d5c1ab010d) (w 0x6c404341ad835a 0x6360c680868363 0x21a0c9c193010d 0x6bc04341db83b6))))))) (q (q (q (q (q (q (w 0xb6e16d8086835f 0x21a0efc1df010d 0x79404341dd83ba 0x21e0f0808683cb) (w 0x6720ddc1bd0375 0x6f403f419d837a 0x6f60de82de80ff 0x7fa0f0c6271251)) (q (w 0x10a440782df9476 0xe841cd85030666 0x12a2281c0890f72 0x8841a987c508f2) (w 0x1efc36486db125a 0x1f5458b82830d4e 0x5fc28187ab00e6 0x176c3d186050c3a))) (q (q (w 0xe443cd86390ba6 0x22435a839b0742 0x1e8a039c7b9073e 0xaac51540898b92) (w 0x363c4d887be8a07 0xe740398a590f8a 0x202c2814679873e 0x13742af86790f56)) (q (w 0x1e8c1cf839d0112 0x382a044c61d0f4e 0x2a3c2af850f0b3e 0x41406884dd17ba) (w 0xe741cd812317d6 0x101c2068401073e 0x22430e80750d6e 0x2d942f940898f46)))) (q (q (q (w 0x3ec08084ae8cf3 0x40635b8a8f09be 0x12be18c89351cc5 0x1762348c51316cd) (w 0x1eaa352c6b9025e 0x29c2cf46ab9c92 0x3a843e185a308c2 0xe443cd8a190f7e)) (q (w 0x29e039866b073a 0x149c1bf88550f85 0xc1418981610f4e 0xd4c4e98e63104e) (w 0x29c3e28a090f7e 0x1cc372839106d6 0xa7c203840d0802 0xe6c35c85d30c6a))) (q (q (w 0x187a053c0890742 0x5fc14f81cb033e 0xe6c1d086b90bb2 0x29c3d580750112) (w 0x86e10d819c814f 0x382c35b8a590f4d 0x30ac50485d90abe 0x10342008073033a)) (q (w 0xe841cd8089080e 0x145c1dd8e58853f 0x396c0e58a0b0a4e 0x5fc3d38bdf081e) (w 0x1a0c2eb850908b2 0x1e6c100826f0c7a 0x1d4203840d0722 0x19ae03983a10736))))) (q (q (q (q (w 0x145c2e68ad10575 0x1e9c3f183190a4e 0x1adc31a89d31cc6 0xa7c2ec85d70f7e) (w 0xe4403a866b033a 0xe6c04480a700e6 0x86c2e9429f8742 0xe9c3d5421b8bb2)) (q (w 0x1adc3d38073053e 0xe6c04480a70436 0x5746cf429f8742 0x1efc3268b4718ba) (w 0xa7c3e18ea10bf6 0x29c10d86b70f4e 0xe74039839b0742 0x6c42ff40a78112))) (q (q (w 0xe84335c7c3053f 0xb5a35fc089073a 0x1c242b887c50202 0x1b2c203839f168e) (w 0xe841cd80890d4a 0x5a16bc0a700e6 0x26471387c5078e 0xc6426446c380e6)) (q (w 0x40473189d31c16 0x1b0c3d385090c6a 0xd4c1aa87ab05a2 0x1034200839f0722) (w 0xe6c04486a5080e 0x29c35f80730742 0xb44361410185ae 0x25cc3d383a70f56)))) (q (q (q (w 0xe6c04486a5073a 0x1f142af80730742 0x1cc0808a8911fa 0x9d40f24101814e) (w 0x47c083845485af 0x1e4425b80d1024a 0x167c6f8850f0a26 0x1af427686b70ee6)) (q (w 0xb7435544c98b2e 0x138465d82dd8f4e 0xe443cd84c9112a 0x1e9a264c0730736) (w 0x47c47c80d11912 0xe7c26484d9020a 0xe6c04486a5073a 0x18f457e44c98742))) (q (q (w 0x13243d3855f0a12 0x1e6c08087bf138e 0x1a94203840d00e6 0x29c1d0839b0112) (w 0x1834303866a8993 0x2241ce83a10992 0x19ae1d0829e89b3 0x1efc504818d1dd9)) (q (w 0x19ac3e186070202 0x406044839d0736 0x1f14080860d014d 0xb72053c7a309b2) (w 0x182c3528cbb13e2 0x382c11d80730992 0x1004203840d178e 0x22444a83a10f46)))))) (q (q (q (q (q (w 0x1c2a044c0a70736 0xb02053c651195e 0x26bc14d41019686 0x1a245454117822e) (w 0x18d437886eb0a1e 0x1adc08b817f0bb6 0x8ee30e86a4822f 0xb7675089d30f7d)) (q (w 0xe8432c839d0bf5 0xb5455144018f7e 0x184c20044078a02 0x16241ea89728803) (w 0x362c2468d6687ab 0xe6c2a2816d171a 0x22477887c0881b 0x22a2206c40d002e))) (q (q (w 0x5c25880dd0a1e 0x1eac1cd807301f6 0x34fc258440d881a 0x1f041cd840d0a8a) (w 0x299c3e0440d8112 0xb441c644c98112 0x1adc1cf84b689b3 0x132626480d10736)) (q (w 0x3aec37786350d5d 0x248c764868902fe 0x22a449087ab0f7e 0x169400b80dd0636) (w 0x1034264850f0a8a 0x1f0200bc0730736 0x5c3e2808905f6 0x2e43b98494881b)))) (q (q (q (w 0xe4420684958a42 0x2243e080730f36 0x1f0200bc0170f8a 0x5c3d380891c8a) (w 0xe4644a8737002f 0xd241a98a2b0f55 0x16243df86cb0e1a 0x103603980170abe)) (q (w 0xe74206839f09b9 0x9021cfc123020a 0x1d411d440d9732 0xe7c00b83a10736) (w 0x1bcc2f2439f8f46 0x2bc221cc5a30872 0xe7416e446388c6 0x174c30486350f86))) (q (q (w 0xe841cd86b90476 0x147403b8605002e 0x1f041c8817d0f8a 0x1e8a039c0730112) (w 0xe8400b823b13f2 0xb7604487c10736 0xe6e0d88613010d 0x2acc58a439d84ee)) (q (w 0x6bc0dc8b388743 0x9ac0c680868373 0x123c76d86708993 0x232c26481ff0512) (w 0xf3c02888f51e6a 0xe843068e390b86 0x6e60dc88ad162a 0x2243448b0515c5))))) (q (q (q (q (w 0x21c0bf81930e16 0xbd443983750492 0xb1416482d10692 0x193471c88f510aa) (w 0x13240ff82890bfa 0x21ca264c5c31e6a 0x21c1248275133e 0x23d42648baf0326)) (q (w 0x17c4fe40879c72 0x1fd40c681de8993 0x2222d2c2d104ea 0xae01581db0ec2) (w 0x22f4387855f15ed 0x88409288d701ca 0x21cc1a988e9112e 0x21c02f84c90b4a))) (q (q (w 0x17f4326844d14d2 0x215471c85c311ea 0x22b458a83a10c1a 0x22616882d6810f) (w 0xea20edc68f1d59 0x14c216bc4a10836 0x1aec15743a18afe 0xc343bc85f68837)) (q (w 0x6e404344c981ba 0x13220dcc1b1010f 0x5c2298c89711d2 0x3ce34f869301e6) (w 0x5c66b78c010e55 0x21aa2d2c61d0cf9 0x7fa2fbc00d1d26 0x23222fdc26b04be)))) (q (q (q (w 0xad20b1c8ab02c6 0x3d425b42b58b0e 0x2bc207ac48b075e 0x175a1d7c1b105a2) (w 0x218a25bc63b075a 0x1874341463583a2 0x11cc335c63b04ea 0x8e603f82388ce3)) (q (w 0x12e058804b0159 0x2c624282a91971 0x10cc10c80310339 0x6fc1c040318bb6) (w 0x227a10cc4bb007a 0xefc20742a9837e 0x1d1c3ad830704fa 0x62e0c581dc8703))) (q (q (w 0xb1a1dfc3530e45 0x21aa2edc1af022a 0x41467146a590a2 0x10c02381208d57) (w 0x11e1b084d88087 0x33a26cc5af10d1 0x11dc05540cf8256 0x1afe30e81e48257)) (q (w 0x2c2a361cc91194d 0x333c1c846cd99ba 0x32044db46cf9eb2 0x122c36146e781f2) (w 0xb601683ca8d87 0x1d84161823d0375 0x7fa11ec28b0226 0x25ac14482c70352)))))))) (q (q (q (q (q (q (q (w 0x2cc41ef43cb9112 0x1bc60978ab08ddf 0x7921dfc3bf10d1 0x3f820f2c1b10c26) (w 0x18242ab4703860e 0x1c3620f86448aaf 0x35aa38bc6850dd5 0x84c0ef47278a02)) (q (w 0x3540bb472f8582 0x155446740038006 0x228a2aac8d910d2 0x3f2a398c8cf0c0e) (w 0x296c3fe4747820a 0x4ce22281328e97 0x11c4222cfdf09b9 0x190452f87518266))) (q (q (w 0x18740f3476d939e 0x8942208f5a8ef3 0x2b240c085ed0bd6 0xb243fe82d1033e) (w 0x9ec346852b0586 0x37b414b82a10536 0xbfc468888301ca 0x8b4552444186c2)) (q (w 0x17ac02188611146 0xb440cf81810bda 0x9ec34682c30592 0x234444182970536) (w 0x1e1e1b085af119e 0x163c705854f0125 0xd8c67286930dba 0x34406e87fd1592)))) (q (q (q (w 0x233c22088b30f0e 0x24e1b082ff0b5e 0x133427288f91165 0xd8c67286dd0b1e) (w 0x1f1467187fd1592 0x24c0828113022a 0x2e2c0d4409386c2 0x270c2da861f020a)) (q (w 0x235c049807d065e 0xa0c58784628127 0x6ea220c36113a2 0x9bc5ba8eb900b2) (w 0xe1c2738275189a 0x325c3ee405986c2 0x9be67189a10ffa 0x22cc2a78fe917b9))) (q (q (w 0x1bc09280d11572 0x118e7058c970fba 0x118c3fe831b127d 0x1b742c7826f0216) (w 0x8941b18ce50d26 0x16bc46888830376 0x338c3a389228f33 0x382c362808a8e8f)) (q (w 0x7fc2c6858f05ba 0xd8c75d828b0512 0x22e1b08fa30592 0x22cc04581051341) (w 0x1bc09280d11572 0x1d1c3fe8c970fba 0x110402c82d10f32 0x932045c3610b5e))))) (q (q (q (q (w 0x6d40e681ff05c2 0xd8c0ff41b5833e 0x6d461c8fa30512 0x2f720dac11506c2) (w 0x3e34705890d0a9e 0x1a6475d858d0b1e 0x441b08c391f46 0x1adc231424d822a)) (q (w 0x1746128ccd0b1e 0x22cc0da81f7049a 0x4943fe80d11572 0x454468806f1502) (w 0xd845b2826f0bea 0x220c220805905a2 0x3743c3405d8b5e 0x1743ee41b58636))) (q (q (w 0x4540da87fd192e 0x24c1b084410116 0x6a430f405d91ae 0xa2045c32f0b6a) (w 0xa646b8a3712d6 0x1bec4d684250bdd 0x1ad436b863f1f1e 0xa601488688127)) (q (w 0x33dc073853b1165 0x163432a8b6111ba 0x39c45941b5897e 0x346c0da8e0b18c2) (w 0x6d4705874b097e 0x346c36b88690052 0x1952014c8d7097e 0x24c4d68b7b0cc2)))) (q (q (q (w 0x2192073cf951a36 0x143c29d81b589a2 0x33dc25e87f105fe 0x35340738f951a36) (w 0x2dec63081b4849b 0x1fc417f850f049a 0x3e5468d8cf7097a 0x162073cd4d01ce)) (q (w 0x13b426d41b585a2 0x176a126c3d3184a 0x79a137c36105a2 0x6ac02781ff0312) (w 0x6ae4fc8182809f 0xcbe7f4854f04e5 0x3334612858f0026 0x201c3c1877b076e))) (q (q (w 0x38406e81050e5a 0x2fac09180d1016a 0x1d445e803b112e 0x6ac4568609161e) (w 0x6ae4bf88e1115a 0x1a641b181bb0591 0x153c1d68bdd12ae 0x163c2c688071dae)) (q (w 0x3444e18c4501ba 0xd8416c8125020a 0x22f445683db00ea 0x11046a98a8c85b3) (w 0x1a02231c8ad1016 0x35e225ec65f1216 0x136e67180dd020a 0x40633081a90201)))))) (q (q (q (q (q (w 0x139a26dc4db100d 0x37444044347868e 0x56c3f444e781ba 0x4cc22245ef9012) (w 0x184c0d68f348267 0x1ad419986fc835b 0x4c00a839e888b 0x151e2a38537001e)) (q (w 0x379a30fcd1b19ee 0x17ec2e98a3f1bd2 0x251c67a82f30d36 0xbce30e86b10c72) (w 0x367c2e9c68b176d 0xc5c0fe849f0ac2 0xbc43243178542 0x1a666478afc8d03))) (q (q (w 0xc5e06f8607062d 0x48424f85d30ac1 0x6722e9c60700ea 0x9ac341419d8072) (w 0x363a35ac61d0c7a 0xb747ac8697022a 0x1fc44df82b112ee 0xa9a362c1f50506)) (q (w 0x1fc44df86c501da 0x201c41784d08d8b 0x187409785d689a3 0x162452a8d5e8dfb) (w 0x10d42e981fc8e8f 0xc6c18c87f11d0a 0x217c28780e50542 0x7d436241fd90da)))) (q (q (q (w 0x3fa431d86fc8d8b 0x1d2e30788808dfb 0x19645e189e90469 0x6641d886ae846b) (w 0x4c00b41998c92 0x36521d8c00f002a 0x1b741d8464982da 0xec62c48cfb0e32)) (q (w 0x77a3c3c46d1ec1 0x3c16e404f809e 0x11b4007c0150026 0x184c13a8bc31542) (w 0x19fa009c6591656 0xa8200ac4730c86 0x123c6c7431b8636 0x66400b81150f33))) (q (q (w 0x104434e869f1412 0x33ec00785891582 0x2c9a00bca6f06c2 0xc8c2da8c4d0cc2) (w 0x3ec56143238882 0x2e3400740fb8516 0x110626f8adb108a 0x2c647b868f0161)) (q (w 0x2eba3cdc08b0799 0x18f4408479d963a 0x278475e47a3831a 0x21413482228f4f) (w 0x191c0c685d484d3 0x63c15646478d62 0x22840db88b08f53 0x45447f47ab90fe))))) (q (q (q (q (w 0x21923d8c2cd035e 0x6dc45647b995ea 0x31dc26a47bf912e 0x1c6438d869d1a6a) (w 0x1f067bf8d4c89ab 0x14743e1c4390b3d 0x281c21747c5861e 0x167c1eb8438885f)) (q (w 0x18741e144398a3a 0x1f2e1ec88e88787 0xca415383a30bc1 0x3a194c61d025e) (w 0x346c28285e18126 0x28dc166842e8f9b 0x22b466b81b6885f 0xf0c3e58cd70f8a))) (q (q (w 0x1efc67084388f8b 0xf0c3e280770382 0x278c2af8b488873 0x10945c886b50b96) (w 0x353468d800f14b6 0x141430286d719ee 0x172e30388a0884b 0x2c541ef84251186)) (q (w 0x1912212c6050b4e 0x81c210822905d6 0x4fc1b88377027a 0x3444f2843f1722) (w 0x1cbc37882ff0352 0x18141668283079a 0x4f658a851d025e 0x1af427684250f9a)))) (q (q (q (w 0x28c2e58464827f 0x10e4212813f027a 0x1f0a051c6bd09da 0x4f643d83370196) (w 0x157c0828c311ee5 0x4fe2ae891500e2 0x8a412c83810ed1 0x81e6ab89e7129a)) (q (w 0x1ec416683430de1 0x4f409c813f040e 0x13b445b83c3117a 0x227c45a86070d7a) (w 0xdcc2f2413f8146 0x7840a8877f1cd6 0x393c66883fd0f22 0xf0c2b388bd0c5a))) (q (q (w 0x4fc45883bd1866 0x22dc43d88b50c0e 0x28e38380a3113e 0x21ac30380e70f71) (w 0x33ca09fc0a310c6 0x28cc251420788b6 0x14740728a0b087e 0xf34661832885d7)) (q (w 0x1874175851d059a 0x28c432813f10e6 0x4fe30e83a68147 0x1ff2175c8690052) (w 0x1cbc51c81a913ca 0x4bc1e680d105fe 0xa0c166861d0de2 0xbac3e688d71166))))))) (q (q (q (q (q (q (w 0x181c03b88c109da 0x28c45988cf1146 0x14c440340a38d7a 0xca648c87fe85d7) (w 0x35ba0f9c1f306b1 0x115409281230216 0xe646cb433796de 0xcdc1ca800506e7)) (q (w 0xd3c75387630ea6 0xf0e473893a866f 0x1c840328bb70b99 0x1a3413f81850e8a) (w 0x3a407282970536 0x1086504820119ae 0x1ffc212c34919dd 0x108447089191276))) (q (q (w 0x10e660385468843 0x28a21fc63f001d 0x10e417944218842 0x169e0518b150acf) (w 0x169c210861f1159 0x99442d44218146 0x28c0be84210b97 0x19042a387008843)) (q (w 0xbd44ba45cd9a36 0x1734330800f03fe 0x24ec5f78d1b0292 0xbd62a4800e8293) (w 0x18f40c682690fcd 0x20bc0728fa11412 0x28c21082ff0292 0xbfc0518149115a)))) (q (q (q (w 0x28c0be85cb0842 0xd2c19b413f827e 0x5241eb83708293 0x28d410088e1115a) (w 0x16240be81c11412 0xcde2a382f284d3 0x4fc05185a704d1 0xd24409814884d3)) (q (w 0x7042c4842186e2 0x23411145a782fa 0x62436e800f0c86 0x162467d8b490e32) (w 0x363a36bc3490676 0x197c08f83d3020a 0xa9c34b8c8b01a2 0x16242d382ff12ee))) (q (q (w 0x28240c482cd0f62 0xdc436b87fe87a7 0xe7a2d3c26b0c06 0xac615382b101da) (w 0xf4c2d382ff1696 0x1ec41668a090312 0x9a4372813f0146 0xdc436b87f6873f)) (q (w 0x2d321e9c26b0c06 0x6241e982ff0562 0xe7c50487b1059a 0x9a4372813f0146) (w 0xac64118a0884d3 0xc72134c0a304d2 0x126c0a480c504aa 0x231435e842106e2))))) (q (q (q (q (w 0x180c527817d0c0e 0x5f4217885b07ae 0x9a456588a109d2 0x28c35e817d027e) (w 0xf0c17f85cc818b 0x1b244e0413f9412 0xd2433b87190f5a 0x9620a4c30f06e2)) (q (w 0x31143b38105122a 0xddc1a48677069e 0xd0c153425586e2 0x62412a82ff062a) (w 0x22f40a487b1059a 0x22dc5048201027e 0x28c2c480c5113e 0x5261188740827f))) (q (q (w 0x9566038a1b19ed 0x2aa4316857b03c1 0x181c08684ff0aea 0x22c4134cc33077a) (w 0x227c43d88b5027e 0x294a062c707018a 0x180a09fc6bd0ace 0x6260c486c507ae)) (q (w 0x1fc46178fa10fa1 0x7f671380e503fa 0x28240fe82cd0311 0x21cc431886b0b12) (w 0x3144328a53027e 0x22b2051c6bd0146 0x2b940db40c581ce 0xdac06284bb0382)))) (q (q (q (w 0x6d40808ac8818b 0xd8426a413f86c2 0x31452c855f0313 0x31605186bd09da) (w 0x228c3038fad00b9 0x31605180c5119e 0x3141b086710761 0x2b8405142a78146)) (q (w 0x3160628589054e 0x2b2445e89430ff1 0xb440da81011f2a 0x31445980a306c2) (w 0xc7604581b4854f 0x1fe2153c0a3054e 0x9bc1e38c450d56 0xa9c2c4836105a2))) (q (q (w 0x162457080c50146 0x1cc2062c0a3054e 0x60c03b80e509fa 0xa9e06280a306d6) (w 0x22d44588ad31165 0x3141538343913e 0x33ec3388a6c854f 0x28c153836114de)) (q (w 0x28e051879b018a 0x3c2c6853f0d31 0x31668d89651efe 0x566381864502b1) (w 0x19143a481851035 0x3844a68bed1d4e 0x1da412c8c4b02b2 0xddc1b882290702)))))) (q (q (q (q (q (w 0x2192153c30f129a 0x105c21e413d827a 0x180a1c0ca7705f6 0x14842f2439f862a) (w 0x4f609e88bc8763 0x47a1e1c58d001d 0x10f21e9c2970b22 0x22cc45b84c71be2)) (q (w 0x17fc1e7824487af 0x33da02ac0550bfa 0x6c471c44178b6e 0x3b744ea89408843) (w 0x11cc007442f8cb2 0x33b434d8235099e 0x5211acb2b0b12 0x1c54294849b04d6))) (q (q (w 0x19640d885fd0d36 0x1a8c14f443d8c26 0x16c23e429f875e 0x6c41b082c7053e) (w 0x16e1d786a305a2 0x196432a85ad001d 0x24c32a800e853f 0x2a8414f43af9a36)) (q (w 0xa7e13a86590c26 0x28a23ecc070bc1 0x327c39e40a38842 0xdd47e383708937) (w 0x2a60d180a8899f 0x133a26acbfd02ed 0x1c943958fe71d4e 0x494083810b00d6)))) (q (q (q (w 0xc4c59144fd823e 0x14a64c8800e89ff 0x82229fc69d0dba 0x201a104c6b90676) (w 0x65c609433b9aa6 0x35bc45c4567867e 0x2fb40858313134e 0x48c5dc86090be6)) (q (w 0x15ee5f580d700ea 0x24f4031c0630e49 0xdd427e8ea701aa 0x16461bb830b16ca) (w 0x1e322d3ce4f0815 0x16b65b6878f0ee6 0x22b21d4c3a90941 0x28c3068afb1b76))) (q (q (w 0x28c66b85908943 0x16461ef81c10942 0xc84441851f1735 0x2eba2e6c3771646) (w 0x201c14182c902ae 0x55e35c8d4d10b6 0x3aac10581c9033e 0x7041bb82ff0b9a)) (q (w 0x12842c880a307be 0x82e1a4834b069e 0x60c073846310e5 0x82c231c0a307be) (w 0x296434884c08417 0xc4c3b18ce1189e 0xd3c17d81c106ee 0x1286105851d0696))))) (q (q (q (q (w 0x220c260c4ff06ed 0x82c05184a111a2 0x13fe13388628943 0x2964627869112d9) (w 0x7040518ce11712 0x173610585918976 0x12842e685790305 0x1dc02e88c08af3)) (q (w 0x21a42d788cf0c12 0x82c37284a10af2 0x24c1e1420b8146 0x128a049cb611a36) (w 0x1912040c0811d12 0xf0e37686eb0a4e 0x22b45d78c0d1549 0x1b74007869f0332))) (q (q (w 0x24ec2c4871915fa 0x82c1a48cfb0146 0x666105817d0b96 0x16cc250c84d1711) (w 0x3a9c32286e90a1e 0x104c35e834b069e 0x5f40e080a308e6 0x1b7400786c90332)) (q (w 0xd2467d85890e32 0x21fc5b841998416 0x664051820b02fa 0x666105817d0382) (w 0x1624439801715c1 0x16cc25087ae8947 0x1bb4375850f0c6e 0x128623984130d7a)))) (q (q (q (w 0x8bc0e680750c69 0x1c1c25082e303e6 0x1b7400786c90382 0x19642518cfb0e32) (w 0xd2449d85890e36 0x82c0cc817d0306 0x8d457d41998146 0x183415888a083e7)) (q (w 0x16245a4422f8146 0x99437a885a8563 0x66410082b10306 0xd24105817d045e) (w 0x21a2105c3750333 0x8be10584630b22 0x1b94117859100b9 0x21a2117c20b08c6))) (q (q (w 0xd8443942e380ba 0x18f404285bc8943 0x16be0338e2a8af3 0x66411783750305) (w 0x83c374419980ee 0x1b74007420f8dda 0x8be2c48cfb0e32 0x2d8438d86590945)) (q (w 0x128e30f84a10b12 0x7f643581fd10c5 0x5c2c4871b0cb2 0x162438d86590946) (w 0x1cc36a87988b9b 0x3a14079841110fa 0x1c6c32c82b119f6 0x1a7c34e822f08e6))))))))) (q (q (q (q (q (q (q (q (w 0x3ada039c5890e32 0x37c0408c010d16 0x1fc42958c03172e 0x70442f886b00e6) (w 0x193415882010946 0x162438d86590b9a 0x82c05180770306 0x16242e68ae10332)) (q (w 0x66403b820b0306 0xd842c481fc80e7 0x183c11a40818946 0x38aa040c08103fb) (w 0x17445b782f908ba 0x124466687d1076e 0x3a140078c2f09de 0x60c43180a30b12))) (q (q (w 0xed4357422f80ee 0x1e1c38a821501e6 0x60c2c4822f0cbe 0x27ec5f540f380ee) (w 0x2342a48411026e 0xadc07983ff0806 0xba4054817f0d8a 0x162409c89e510c6)) (q (w 0x28c040886b0382 0x1dc0c181991412 0x1cc105836506ce 0x37c5f5886281e7) (w 0x82c05180f30fe2 0x60c0fe807306c2 0x1ce0cc80770416 0x1834079c4171159)))) (q (q (q (w 0x1f443541378146 0x182430284ff0333 0x66210ac0a30c1a 0x852117c60d0c12) (w 0x2dc2039c0730416 0x82e66b82510382 0x7e2158c5ad099d 0x70410583710602)) (q (w 0x92c1288cd700ee 0xfa21b3c0a300e6 0x107c31281c30776 0x334c5da83ed081e) (w 0xc3c73f8cd704a2 0x13543428dfa876b 0x92c1da875f0786 0xc3c0748cd704a2))) (q (q (w 0x5662938158876b 0x6da158ccd70561 0x9445b843ed912e 0x2f9c0b24403912e) (w 0x1a2c04741658ade 0x195c28d85eb0b46 0x55c0cf81650f22 0x1edc3af830305ce)) (q (w 0xbfc3838b6d1712 0x225c1f6840306e2 0x1dc0e0809311c2 0xd9c03982510496) (w 0x23e051836b0052 0x23c4b58a370f7d 0xdac03b81c10052 0x116c0ea408f86ce))))) (q (q (q (q (w 0x1e4c62785a3083a 0x14745da87630eca 0x2fb40fc409399c2 0x944049888302af) (w 0x1cc05182570496 0x23e03b81c1011e 0xb8c047859108c5 0x23e04784630dca)) (q (w 0x27644f1855f1469 0x7543e087fa83ab 0x24c03b818310b6 0x230412b824b04a2) (w 0x1dc0e0808f0306 0x28c57d80730146 0xebc33089ac811f 0x82c15841d59a9a))) (q (q (w 0x23c03980f310aa 0xa405180770382 0x24a079c46306d6 0x70412b824b04a2) (w 0x324007409380ee 0x3a064c6930dba 0x157c2c6859b1316 0x3c31e8d7a83f3)) (q (w 0x2fd436e89f50192 0x183c6b281f90cce 0x92404786590a3a 0x15942d740c980e6) (w 0x11642cd83eb07ce 0x13fc31e867d040e 0x92461b80c912d6 0x60c0e0851d0cb2)))) (q (q (q (w 0x28c03980f30126 0x3a841db860f00ee 0x24e0478855011e 0x70c033840f10dd) (w 0x19e06c8a1107d2 0x3a4033815914f5 0x215445183b7061e 0x2344441860f1d42)) (q (w 0x1c1c2aa82510496 0x23c07980730bbe 0x28c03b80931182 0x19c09b808e80cf) (w 0x18142dc808e8127 0x19c10a809300ce 0x28c033860d1146 0x1f9c61782ea80cf))) (q (q (w 0xbd2047c58919ee 0x143c21c84d10a72 0x95c1248787011e 0x19c50480730146) (w 0x24e0688208811f 0x22b419d80c997d6 0x23c0518a350506 0x172c03385891412)) (q (w 0x23e231806702fa 0x21402582fd0471 0x36623c816b185e 0x28c3eb87870fee) (w 0x19c2c480730492 0x1f7c06c87fe81d3 0x9243c380e9076a 0x19c2c4807304ae)))))) (q (q (q (q (q (w 0x28240478e270146 0x366033817d0382 0x35540be81c10af5 0x3ce0518067011e) (w 0x95c047839f01d1 0x1ffa074c0730146 0x3240798b4b0c06 0xa0c50486e501d2)) (q (w 0x364033808f0146 0x3240fe80668193 0x32430281f28193 0x23a064c0670146) (w 0x1cc128824b02ae 0x3240be887f118a 0x1732064c0a300ce 0x24c68640818102))) (q (q (w 0xa0c5708b5d0fe2 0x20403a85891412 0x3240be81830146 0x2b843e840d980ce) (w 0x3ce7428c2e81d3 0x37c2e98c631925 0x193407987f10a56 0x2b843c3886b1ebe)) (q (w 0x36407484791412 0x162404780730492 0x60c05180810382 0x18d403380c902fa) (w 0x3512039c0670192 0x60a040c5890cb2 0x19c0be80c903fa 0x19c57d807280cf)))) (q (q (q (w 0x10943fc40678146 0x1ce0628a3516c2 0x17c475380630245 0xf4c047c0d500c7) (w 0x2d940de8d57129a 0x21ec45b86bd061e 0x28c03988bd06d6 0x3a242f840c980ce)) (q (w 0x47c03585f081b3 0x67c61c40df824a 0x66c05981c905ba 0x3a2415780eb030e) (w 0xa0c35c837705fe 0x1c5c5de40b381a2 0xec2074c94f0c8a 0x2cc1b680e907de))) (q (q (w 0x19dc39c874501be 0x2ce1a786910696 0x4f409c887b116e 0x1cc45e873306d6) (w 0x17d2074c0a300ce 0x1ae092811f00d6 0x2dc0af856f0129 0x25607585f51bf2)) (q (w 0x2545f88c0f0035 0x344157817f1482 0x1cfc14186b900d6 0xbfc04ac75f0e6a) (w 0xdc465b824b182a 0x32407483751a3e 0x4f409c887b116e 0x1cc45e873306d6))))) (q (q (q (q (w 0x1aa05bc0a300ce 0x92c141875f0126 0x25ac1ba8d57196e 0x4f439980b70692) (w 0x21ec45b8073117a 0x19c45a88b306d6 0x33dc45e40738146 0x23a049c50f00ce)) (q (w 0x2cc06f808f96ca 0x1aa059c7330692 0x1d7c3a1816518ce 0xdd41258c15129e) (w 0x1a445f687330166 0x167c6f8809316a2 0x21ec45b80730abe 0x19c45a88b30146))) (q (q (w 0x32b2035c0670686 0x19043ec8a77125a 0xd94389896b1a3e 0x3143fc40738692) (w 0xd2403988b119de 0x196454e8dbb1346 0x24e1a5840a80e7 0xdc41a785a7113d)) (q (w 0x21ec45b8bed129a 0x22f403388b3061e 0x28c459806b00e6 0x1ae035885500ce) (w 0x1ac03382551179 0x92c001806280e7 0x22dc4f3837116ca 0xc3c051806710f6)))) (q (q (q (w 0x1cc0358a090402 0xe140e189e68007 0x21ec187810d13ee 0x19c45880730146) (w 0xe03388b50006 0x1ce23e85851469 0x347c68680d91341 0x1e1c00740b784ae)) (q (w 0x9c40b5852f1b2a 0x18c06980de8193 0x3243fc81d91666 0x21ec45b80b70fb2) (w 0xc03988bd0e66 0x1ac57e80a300ce 0x4342ba85808007 0x16144588a6d0826))) (q (q (w 0xc2af858b0b12 0x1ac03388b7116a 0x5410987008007 0x3b746ce8a1b001e) (w 0x2cac32c8c071b76 0x1b24539867e802b 0x196457e8ced04e2 0x162c3a5800e80e7)) (q (w 0x2a543ec847900e6 0x2cac32c80a3061e 0x1ac0018015117a 0xfdc617407380ce) (w 0x1f64065824908f2 0xd2468f837106ea 0x1964051836b0e36 0x1ac0018015117a))))))) (q (q (q (q (q (q (w 0x76439e40c980ce 0x257464f801b00c6 0x22c4399810d14ce 0x1cc064855f0b12) (w 0x22dc0018015117a 0x28c035806710f6 0xc306889e8007 0x39c001c0670146)) (q (w 0x1dcc72787e0802b 0x227c031c6911716 0x22dc00a88bd16ca 0x28c03388b310f6) (w 0x1f42e489c2802b 0x19c0018865002a 0xf5c45840158146 0x5603388b5002a))) (q (q (w 0x1ae03a8a7500c5 0xc43283db0029 0x5c191401580ce 0xd8467d800f08e6) (w 0x386c5f5401794de 0x1224058855f0c92 0x5c45883bd13fe 0x3c20984730646)) (q (w 0x7441b08a6f19f6 0x21ec45b88b50c12 0xc00a80a310ca 0x20428c401780ce) (w 0xc4328015002e 0x27f4612400380ce 0x4ea00ac3b707ba 0x3bf40bb401780e2)))) (q (q (q (w 0x42c083806d0e56 0x19e7f3811f024a 0x3a039c12506fa 0x346c41280818a76) (w 0xc540ca40a398c2 0x2f9400a8d708163 0x126409181250eae 0x201a064c0030916)) (q (w 0x11541f440cb99c6 0x41453f845481b3 0xedc00a84dd0eae 0x2e445648a4881bf) (w 0x12dc32f847b1286 0x18f40c686b50cf6 0x1cc40518b150c0a 0x30ac0fa82750006))) (q (q (w 0x2ebc287891681cf 0xedc00a84dd0b46 0x17a2074c0030916 0x5ec1f340f38b7e) (w 0x175c2df83a30bd2 0x9ac31e818d0baa 0x1adc30e80e915fa 0x28c17580030146)) (q (w 0x41406540e98006 0x9bc0da8c45066a 0x3a443984a11856 0xc05188e1115a) (w 0x12ec0e082a681d3 0x18943f1413781d2 0x1a34332413b83d6 0x55e4c785e9027b))))) (q (q (q (q (w 0x6942f58b3f0279 0x8044b581570782 0x1d4c38385a70cae 0x1dcc3b787b50f22) (w 0x37a09ec6911c9e 0x3ca06fc0030916 0x38a435380f38c9a 0x55e0ff89f50512)) (q (w 0x63433e80f30ba9 0x11640ab826b0c7a 0x4f411280df201a 0x1a443c8877f0276) (w 0x70424584990ee6 0x187400186b70976 0xcd41c340df9c9e 0x9d4615836105a2))) (q (q (w 0x4f643587ff01e7 0x55e42f8c850311 0x37c43180f30fed 0x4dc4a1813d02ae) (w 0x5c09140df81d2 0x253407080d50be2 0x279c1b8822900ce 0x3a64348017861e)) (q (w 0x228c02e888311ae 0x70400180a301be 0xb2206fc4210976 0x223432f82891cba) (w 0x6a44fa40f39c52 0x341a079c0f31f46 0x2c5439880e7054e 0x12ec0e080030146)))) (q (q (q (w 0x2eba06fc42101be 0x1f1c15c82ad031e 0x1ec416682830d76 0xae455b84dc81cf) (w 0x1ea209bc6bb0916 0x4dc08982dd01f2 0x1aec14182cd0f62 0x37e00180df15c2)) (q (w 0x1b7c2fd861d0979 0x122c3a3865f0e2a 0x184c11a413789be 0x55e03d80aa827b) (w 0x37c09bc13d026d 0x1adc48240df8006 0x1d449e8bea827b 0x17d4180875e82b3))) (q (q (w 0x56412582510be6 0x7044398b8b16ca 0x22b43068d550976 0x6ac16c415981be) (w 0x12640ac836b02bf 0x56600180a301be 0x355425d81c100d5 0xdc20b2c0df02b2)) (q (w 0x126457d88a50166 0x23a0bbc4bb0382 0xddc1b884fd04a2 0x594431830f011f) (w 0x37c6aa84bb0382 0x3554035416582b2 0x380c5628ffa82f7 0xcd42a7808d192e)))))) (q (q (q (q (q (w 0x10440bd89430fee 0x1c6c36e865f001e 0xd8475d81f717b6 0x37c0ac81651856) (w 0x23625d81c10006 0xc3c44188d10cf1 0x37c306805d10d2 0xc051808d11ae)) (q (w 0x2902046c08d1146 0x1c843a780a91a8e 0x8c1d5877d0f06 0x48c00a80b505f2) (w 0x23845f585d108c2 0x28c44b807510aa 0xc24584990c1a 0x28d445640a381be))) (q (q (w 0x322051c08d0146 0x1d403180011666 0x2a60e080df0c1a 0xddc1ba834f02a1) (w 0x1dcc1fe878d182a 0x566727869117da 0x37c6aa84bb0151 0x3052054c08d0146)) (q (w 0xbfc1ba824b012a 0x2fb405b81770166 0x2bec05881c10932 0x2154452873310ee) (w 0x3dc104896b0976 0x21dc14180b10fee 0x218a04ac00301be 0x28c054809515c2)))) (q (q (q (w 0x11a46694095811a 0x2a940e5873f182a 0x402280eb05f2 0x48c06480b5002a) (w 0xa044348beb0ba2 0x234424584990ffa 0x235c03a85571106 0x37c0468003146a)) (q (w 0xc543084015812a 0x235c44188d10147 0x25406f808d146a 0x27f44e14015802a) (w 0x23403a801510d2 0x254451809501be 0x23655b813c802b 0x340c0828b8b01bd))) (q (q (w 0x231a04ac0150006 0x137c24589911632 0xecc60f81168153 0x1d1c22683710692) (w 0xb744b9830f0152 0x122c52a8d030226 0xfcc04a88ad09be 0x3372054c003002a)) (q (w 0xf542d886931632 0x44c16e8ac106c2 0x137c2458a551a06 0x218c054808c8167) (w 0x44c16e80950166 0x340c26f8a5512e6 0x56001848b002a 0x16340078c610005))))) (q (q (q (q (w 0x9ca046c0150b1e 0x2a606880959fd2 0x2c5447085a100e6 0x225c2c6858f0006) (w 0x542c488d70abe 0x139458d840080e7 0x17f426583cf0d2a 0x184c0d886591b22)) (q (w 0xc175854f00e6 0x7042c7858d001e 0x5404687070976 0xbfc56484da80e7) (w 0xb4414f810100b2 0x23403988730942 0x39c14f831c80e7 0x1ce0018073011a))) (q (q (w 0x542c4873100b9 0xd2c4a6840a80bb 0x2361878371069e 0x2fb44a6834f1745) (w 0xc3c046837106ee 0x35408588fa811b 0x1152059c1250246 0x1e44059806d123e)) (q (w 0x1dcc348808d10be 0x157c00784130aba 0x1cc00a858f0b1a 0x3a2046c4bb0382) (w 0x542c4808d1106 0x23625d81c100e6 0x3543c884550165 0x250c3f983d30ee6)))) (q (q (q (w 0x40417f8ac912d2 0x9d414f838700ba 0x70404682d106c2 0x3c209855f0976) (w 0x1b9400a858f0b1a 0x1bf4007405d80e6 0xc00a858f0b1a 0x143c04a405d80ba)) (q (w 0x1ce5f5859f01a2 0x318424c815f10e5 0x542c7858d001e 0x1cc001408d8006) (w 0x542c6858f0abe 0xcbc3fe407380ba 0xc5f580d101ba 0x1742c7858d001e))) (q (q (w 0x2de00a858900e6 0x326068832f001d 0xa406480a30ff9 0x48c08289c310d2) (w 0x16342c7800317d6 0x17403a888311a2 0x2dc00a858900e6 0x2de63088ac80e7)) (q (w 0x318445688a7054d 0x163c2c6800f10c6 0x326001801500e6 0xc047830f016d) (w 0x3c43188a710ee 0x54039858f0b1a 0x1164335408f8192 0x1634007855f0b42)))))))) (q (q (q (q (q (q (w 0x32600a808f0b1e 0x53c0a283631271 0xc4219869b0d46 0x3fa431d809510fa) (w 0x163400780030d6e 0x250c3fb80150b1e 0x16842878459011a 0x54039855f0b3e)) (q (w 0xc6064808f06d6 0x1fac3fb8b51016d 0x3c2af859f0a1e 0x163403980311fd2) (w 0xc600a858f0006 0x162401880731145 0x15c445f4015802a 0x1ce78388be8063))) (q (q (w 0x54a046c18515e5 0x23e2d0845b07c2 0x227c4578c6b0fed 0x5447681b6816f) (w 0x2e0404740c999ae 0x194064808f8ae2 0x3943c7812500da 0x5401880c9802a)) (q (w 0x5411088be8063 0x199206fc87b116e 0x2cc2d3845504fe 0x23f428982330f22) (w 0x2ba445e86cb18ba 0x21ec45b863305a2 0x168422d859f1be2 0x1f6406f886502d2)))) (q (q (q (w 0x32445f80310aba 0x8844314031802a 0x37e43b82208193 0x3a600a88af114e) (w 0x3a4080c07d10c5 0x81c2b040318062 0x1e3c04788ed00e6 0x386c092806d00ca)) (q (w 0x492039c031002a 0x1fe470d8ce30bf2 0x1cc45f88b710f6 0xc405b8031002a) (w 0x6a459e4031802a 0x23e0e0822080e7 0x6342de80330bad 0xac0ef40338c7a))) (q (q (w 0x3a63238c28816f 0x9d40448369016d 0x88205bc5c305a2 0x358451e41179aaa) (w 0x35540db414584f6 0x53e25d81c10062 0x54e5688fcd129d 0x35540afc07d0191)) (q (w 0xc40a78015115e 0x3c720a7c4bb0382 0x59606083710616 0x3a20bbc56d0ca5) (w 0x3a630986390b86 0x13e20bdccf711e5 0xa6c1d1817f0c3a 0x71a0c4c0e512f2))))) (q (q (q (q (w 0xc2c77e894f187e 0x23941a980c106e2 0xdd20c7c0e51126 0x3942b881651c4a) (w 0x314479818f06a2 0x2394449878d0f76 0x5dc288851b0322 0x314479818f06a2)) (q (w 0x144428d81911156 0x5de0f4815282cb 0x63e2b6864f0e1d 0x1a6c3318989001d) (w 0x213a0cac6830cf6 0x194a0d2c82518c2 0x192c1858e4711de 0x14cc2b687a50f2a))) (q (q (w 0x6ae44988e5125e 0x6d6455855d0fc9 0x694479835312dd 0x194412041bd9176) (w 0x1c3c1858301013e 0x15c4325899f036a 0x694479835311ca 0x8b444241c39176)) (q (w 0x1c3c18583010393 0x15c41a9864b133e 0x6f40d583ef0386 0x69447981390dca) (w 0x59628781651176 0x5920d5c4b510f1 0x18e42d241658322 0x69444788f2837b)))) (q (q (q (w 0x201428f88bb100a 0x10fa0b2c1650a1e 0x346c48d826d0b1a 0x5960c881648387) (w 0x76658589db0d85 0x2520f4c3491aad 0xb220f5c58f0b1a 0x7a41c881af14fa)) (q (w 0x3d40f580d101de 0xc3c42784cd0d6e 0x80404940f591e2 0x245c55f8c2501e6) (w 0x3d46ab8349069e 0x22ec290889311ca 0x147429288ab100a 0x3ce287816511e2))) (q (q (w 0x1b0c24783ad0cdd 0x163c2728abf194e 0x1c7207ac505109e 0x337427286930cbe) (w 0x14141a480f51842 0x122c40280f31aae 0x147429288f31176 0x3ce287816511e2)) (q (w 0x177460f84d30591 0xd240d88d910bfa 0x3cc32c86131aae 0x3ce0b288f111e6) (w 0x3ca054c0a90249 0x3ce0b288f113d6 0x3ca07ac5050f9d 0xd3c04940f387f2)))))) (q (q (q (q (w 0x9441bb40939aae 0x23940b2c30f0126 0x35940d541e99126 0x7a60f488aa8357) (w 0x27ac5f580f5115d 0x170406884e1001a 0x227a07ac59d0aa6 0x3d445b887b02ca)) (q (w 0x3cc28e852103d2 0x1e542d440f58a1e 0x7244cf41658a66 0x7261a983ef0e1e) (w 0x59427781ab11bd 0x192c18583010392 0x694479849911ca 0x143c07a88f10abe))) (q (q (w 0x143c41241e981e6 0x7a40f5c0f511e2 0x59427781aa83d3 0x192c18583010392) (w 0x3d40f488f30ae2 0x3cc46f849911ca 0x25bc58185a082cb 0x23cc0e4c353031e)) (q (w 0x2394287855f034a 0x3d447884991126 0x15c40e441e982ca 0x7a40f588f30393) (w 0x126407a889311ca 0x3746d4416582ca 0x596079816503d3 0x170c307863906f1)))) (q (q (w 0x7ce1c188ba83d7 0x28320b2c0f302ca 0x33d434d8a3f033a 0x7d40cec61b0c72) (w 0x147c3ff81f79e76 0x238435480bf003e 0x3407a80f30a1e 0x70c45f401f82ca)) (q (w 0x7220e1cdd9117a 0x28120e4c89711d2 0x70c09c81c9017e 0x143c07a8165003e) (w 0x3f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,17114497145),(4,1805979735667294212),(6,2040039),(7,14631420108),(9,1148544913673560104),(10,17114521721),(11,37782842901499849178783784),(12,1013427576855535702),(13,180229),(14,46732801024005),(15,532361671658788870388806328373),(19,869295895099056180),(20,9408848389469841072224),(21,7932847639952155000872),(22,9002984003701568512133),(23,16980385985),(24,7933054781343073214504),(25,8560244119437724459048),(30,139103723774005),(32,21441953300487),(33,4764893191),(35,1148524019664027688),(37,7674638256168252833927),(38,104465953792135),(39,574460400068223070638363279400),(41,139649050722388),(42,8560329705974398566543),(44,1148544361770221752),(45,9408884439713377165352),(46,1148536110600233000),(49,37782843009590088593383428),(51,32039227741695747815751700),(53,37782843009590088593481769),(57,1139516821281759272),(59,66527433515093),(60,79723788034088),(61,79723788017704),(62,12953002056),(63,75325540171817),(64,1139532216055480524),(67,9298203939530951565417),(68,1044941227563221032),(69,106115556081704),(70,10773137254018569101316),(71,572010484761903169),(72,2150098845719447346883893393530886),(73,2535563673064042663164707407831084),(74,8117549295362765340820),(75,8781505959783715446919),(76,69827377766485),(81,37782842901499849178685469),(83,4686022491058282971183),(84,8117549295362765340680),(88,563003284164976669),(89,262472608248019525745343111176),(91,8560329699925607890984),(92,563008234047856712),(93,15053115179580162408514),(96,35738087759892),(97,544759511601986155631854461073),(98,140204712845469),(100,7084121739737770295362),(101,1134992876326264854),(102,572025878327337013),(103,7748474770410060284051),(108,119989724848320537445285906),(111,572015433302474817),(115,76170259695045615181791272),(116,76473561142185737441222696),(118,86321663205428),(120,117107988783156),(121,64984190459764303940984872),(122,64984375030790033368424501),(123,117108525670452),(124,117107988668468),(125,65289853495501716074823733),(126,139102986289204),(127,4685968447862754230310),(128,8120762432),(129,139104932773974),(136,68010268680586249578455185),(139,4686017988557764304937),(148,563017030140936269),(149,7563957783479456989320),(150,490925348289355796),(151,11073388584),(153,71334556403085101264928918),(154,1035947775090065607),(155,9408852909568250519592),(157,37782252628212986235281461),(158,972895731307413637),(159,9408875411621387935784),(160,619027450555939875047811031189),(162,747680010039181363),(163,467994533489602041545992814728),(164,33551602465282556351012870),(167,7933054781343073476661),(168,15089999660526313381934),(169,21103644623547587729727411729937678380),(171,62870636526974683537514536),(172,37782843009590088593580073),(173,40135731421201),(175,4686017988557764362306),(176,1013428127953821748),(177,1117010363385962590),(178,74961333456543991779041333),(184,14942277077604128309252),(187,21103644623547587729727411729937678383),(188,8302007728900605714580),(189,1139547059931562104),(190,123703179010133),(193,140202094542912),(194,1315075283132653572),(195,1315079681447600132),(196,1139457438995882024),(197,55617081735400891926749224),(198,11611185192),(199,572013784035090494),(200,16980582440),(201,11074052136),(202,75869098254903021013434543),(203,11611185204),(204,1035894441594388544),(205,11074052148),(206,9335174018562070585385),(210,77078356169947575217725560),(211,88859885123832280323784710),(212,11745419304),(213,9150625511935057764472),(214,127008761045032),(215,11208286248),(216,15503515688),(217,15436669071),(218,1116971880478941278),(219,477434892520071234),(220,76170886965371531002978344),(221,1035923583015108649),(222,1139541561568526376),(223,139102516093015),(224,876630),(226,8302025744948517314766),(227,53332622827593),(231,468400752277356551),(232,123708011126856),(233,2150175605558739445823429243478038),(234,140204712845364),(235,69826370871355),(236,569517707998593420616675655733),(237,25692330236676303277309956),(238,6789194543930004275240),(239,8560118009300832780328),(240,20937592538597162213973322438581534738),(241,8560118003803140194344),(242,1040432680804614184),(243,8560118009300698333224),(244,1116958681842655261),(245,1139544861646168117),(246,139104932601896),(249,1117009263873925161),(251,76473745668173268550852649),(253,864795044049289269),(255,12483674284),(259,53332488609865),(260,801735851965055028),(262,572025875709927444),(263,68727664771117),(264,68177841807427),(265,12819341489),(268,1139477233024032821),(269,73753035303663857673084969),(272,572015433302425665),(277,1040449169988845621),(279,1035894441795649577),(283,119687567144357779625836585),(285,124257967702056),(286,8486470648991214256169),(289,9335151503865624060082),(290,16040190086),(291,9298122889581065871412),(294,614087780985317719877992235142),(295,572014334193311791),(297,309521885895968766771362668552),(302,106114751782952),(303,11879702568),(304,106115221397649),(305,46734143561745),(306,139103322161238),(307,140203303690433),(308,38085627893845251989192769),(311,1148536115432579112),(313,990910129817288852),(314,12953460776),(315,11879456808),(320,117110941655092),(321,1466420),(322,9002853371271070253108),(323,12013690932),(326,1769950940997263366),(327,8301998720050741059670),(328,68177841971287),(334,76473265994280010949894196),(335,1148544913002471464),(336,414377898989232148),(337,1139508573870653492),(338,76473265944737116312862772),(340,1139477232017375304),(341,12953575476),(342,9002839868169239298100),(343,9002857882567748780084),(345,2576128492271751800856476037488669),(346,9150598493086072537208),(348,9002875900263853621300),(349,69827377872919),(350,139102985560117),(357,9335183023565054386324),(358,12415565864),(359,16711622708),(360,12953526312),(361,314468808947969358342756909062),(362,16711622696),(363,97926422866033726263033860),(365,136901613223976),(366,9798992004),(367,7121289991448226529332),(370,88255421988844984502124548),(372,544975690307805220),(373,1134992876326363189),(375,4686036001855554265096),(376,103914654621847),(377,1139534415548547112),(379,1010196854494033513134938357819),(380,544975691784421417),(381,6510313559),(392,14905446628856040898589),(395,20106723626708296177672306733777068061),(397,4612100396325907177492),(399,262468980437430412743142637609),(400,307041168527758110209454997532),(402,17614035677213385455411782785823817732),(403,9335115464621499588753),(404,1139537164662259740),(405,139100906020916),(406,1148541614803247264),(408,106115556941876),(409,139101174472756),(411,9335065929424920231976),(414,1139532215585316948),(415,139100905775156),(419,77078319028741654399123509),(430,140200686117036),(433,140204511338671),(436,1044962122311327879),(439,563017027993190445),(441,88859885128351824950394886),(447,314474552710721136029979852844),(448,58281029279831),(449,1116958683990237225),(452,76775054659769705311027350),(453,9408708775685859410080),(455,5132053815797784514623326726635605),(456,80273342496888),(461,1040428281952796712),(462,1040421683607961640),(464,172884047579944536825353180167725216137236),(467,1044903838731477045),(468,97926127704614449493213188),(479,554655170725227866112376979509),(481,37783433251350104408178732),(483,123708011643037),(484,990910129816895621),(485,1148519071593185320),(486,12616892456),(488,7896071223402130219061),(492,105561505751093),(493,17114652865),(495,8322211925),(497,9298028309044310278294),(508,2039848),(509,9408641212894683930665),(510,15053020595190753755202),(514,262470492037476332792856092678),(515,136903627808808),(516,1008927826794635420),(518,314473646126955815360006520848),(525,7859159749997756579892),(528,17114652712),(529,4362584109),(531,544994385696727110),(532,16980123825),(533,139104932757692),(534,74961702855364405498650744),(535,1148557009576853735),(536,6571775565707734289381983223087108),(541,69827377635407),(542,1148544913672683560),(544,123709488275616),(546,1139548160517480500),(549,1135023664799686749),(551,1144053407936053374),(553,122607224676495),(554,1787969188669833225),(559,68726724984883),(562,1139537163924217958),(576,16980582452),(579,139102986444957),(580,468430991934496847),(582,117112150016204),(583,109414159106183),(585,9334845229950213267601),(586,4612163453320444960834),(587,1044962121573064870),(589,1906761929699970092346391593533444),(590,106114416033844),(594,123314344747337198137344066),(595,851230912812589076),(596,8707800048278948495422),(597,69825498636373),(598,584376011005927966967048994868),(599,38388006927186405009727496),(600,990910679573102740),(603,127557644689572),(604,9261364524272049627284),(607,1139533865389334624),(608,37782842955543044707188777),(609,954848889419833416),(611,1008922871139590228),(612,477417848747499549),(620,1148544913605656640),(625,136903694680104),(627,76776124557403081585106965),(632,40135731363845),(633,544992185599828009),(634,21103644608692306631059480887750082564),(635,14757823148216879308818),(637,16712106024),(640,16712015912),(641,12953239604),(643,980486898419940586668629180445),(644,8707908162163903733966),(645,76776087803544670194516123),(650,1139534415682797773),(657,20605184110272661131733090320148119556),(660,69823768099481484590203084),(662,963856087936049173),(663,1148541614735728785),(664,1134975280180797469),(666,139102985904193),(671,77078282306412835560415436),(675,1139534415615680718),(684,9335097457920913817804),(685,53332622893141),(686,53332622778385),(691,9334845229949743407156),(697,572013783632502857),(698,745559),(700,7121289984300595519633),(714,14647831753209508339741),(716,1139537713949221070),(722,1071986467646341160),(730,106115557081140),(731,139103724871892),(736,1121517267924459668),(747,129757942939812),(749,968378385838432296),(753,4095636603756207259692),(759,9371648630159615533109),(760,32038969482774016138862596),(761,32039227741695748285472772),(762,218257487486980),(763,16710942784),(768,66801047699485813583093813),(769,68725181480989),(776,32039227741695748285472797),(777,15638257704),(778,1842020080779960361),(779,1139537714016329906),(780,9335169515514951745656),(782,1908776),(784,1013430327178879126),(785,468418346611146793),(786,4021795574921199894572),(788,16980386011),(789,9039940546092263465166),(791,1842020080779714564),(792,572024229798355023),(793,8523620411),(794,123703178887232),(802,490934144717930540),(805,8523358268),(811,1648386740299874350),(814,46733606740021),(818,563017027187785773),(820,1139547059529613432),(822,1144045712428351662),(824,123708817023016),(825,33551455035463848864268334),(826,139103322153148),(828,32039227741695748285571113),(832,1139534415010627648),(840,8389402715),(848,9335016377178527531072),(850,8302003224200056979520),(855,138004548583588),(858,13960060968),(860,2007092),(863,828759099600601128),(864,5704491030),(865,8486475169637701173382),(867,3837161480654375944197),(870,4949452702198146668771154420998197),(871,534855084593230300672601129080),(874,118210721669252),(880,7674683292164526555269),(881,1135012671898640540),(883,1121514519010517044),(887,69824827531329),(888,101165002293288),(889,68725852823612),(891,2576128482901764983543864599035908),(896,139104060407996),(897,68723436593172),(898,6510272582),(902,490943490566766636),(911,436900845800972297),(912,1751936540138848260),(913,38388006918186353922916405),(914,1787965337157812228),(915,139104932528168),(916,1751958533056086060),(917,1823994134176776196),(918,1842008532686258180),(919,70124671235668553455927336),(920,1035951067718557792),(921,68723839180841),(923,2039860),(925,3252501),(926,207993875794555023565875363844),(928,32038674249289998237229062),(931,77077507516135194125549774),(932,3252517),(935,3350821),(936,71334556403084549428527249),(937,3252519),(938,1116978477548609557),(939,67103316034376716025143304),(940,3350823),(941,1769972931565568044),(942,1787960941393371154),(943,1783483730447679532),(944,118209849376915),(945,1819512527466643500),(946,1842030525603495980),(949,1176501089039917271056484411686916),(950,42041196612188682052061753183218835552),(952,1787969188669866002),(953,6510207049),(954,69825498669085),(956,828759099466383400),(957,97926828689894800309157892),(959,3252549),(960,3318085),(962,1071986468787331217),(964,68727664648261),(965,4501505510174121058354),(966,14942340130748496445506),(968,14610298737421724516418),(969,3318097),(971,1121518367436087446),(974,623986767421777680465673551924),(975,67103352950438941372235908),(976,138555176222816),(977,127007888613416),(979,1144000075715485737),(981,963886875604164694),(984,118206560108584),(995,9298118361792853803060),(1009,68726724976693),(1025,1144032512986611838),(1029,46734143561769),(1030,1139529467276435661),(1031,16980082875),(1034,262463237744553761984366157830),(1036,16980336853),(1039,2040024),(1040,17281667831034415822194456043303616518),(1044,15503564852),(1062,16644776003),(1063,9408956492909435781240),(1065,8523377663884393971776),(1066,1892404),(1069,138552828133500),(1079,2150098845719447346883892655210500),(1084,1117012568181407864),(1095,69823350874141),(1096,68725651234869),(1098,1116972980930379896),(1100,314467601055266502029913276420),(1108,563000535318700052),(1141,990910679573217301),(1143,14905541226988472623148),(1150,69827377741886),(1152,262470492037476336642019180553),(1159,29140346839060),(1161,139103321694260),(1162,4899127313),(1163,990910129816969349),(1164,1139537164662710374),(1166,463918595274473513),(1168,69827377725500),(1170,9150598488138068492316),(1171,314474552821518694062750154812),(1173,1148557009576755388),(1174,12483698833),(1175,2515281262251981731506388558430236),(1176,9408879931164470018088),(1177,139104932921560),(1178,4021858611570007154696),(1187,16980345020),(1188,139104060145843),(1189,139104663568468),(1190,68723839246381),(1196,2150190462048247420007041680424964),(1198,5838807047),(1199,9335025395928627650708),(1203,1139538264241963181),(1204,68725987065947),(1205,17114325164),(1213,1148557008301629628),(1214,1144045712428294318),(1219,572025878662783005),(1225,4686036001855420047430),(1227,5839069191),(1228,6510272579),(1229,563000536660975669),(1231,8523358256),(1232,2751643665),(1235,2150190453584585897409895756611588),(1236,1121523864859050056),(1237,262470492258846274375257702404),(1238,139100905914420),(1245,8523620432),(1246,5704687624),(1250,1126034062429536443),(1252,1099002568590942395),(1255,139102986444973),(1256,12953526324),(1257,69827377856604),(1259,1139544860908855470),(1261,85771907293237),(1262,90713266470932),(1263,11878801468),(1265,53332622876701),(1269,69827377504309),(1271,68723839205405),(1275,712712),(1276,5839069225),(1278,1237000),(1279,544979540276461609),(1280,85767611654165),(1281,14026547292),(1282,1139547609150513217),(1284,140202833797292),(1289,614092010897349625797971738676),(1291,828760197904244788),(1292,8523620444),(1294,16040058967),(1296,1071986469256175665),(1297,136903559659584),(1298,15503908999),(1301,106115623993396),(1304,139101174267956),(1312,468430988847120391),(1315,46732801359908),(1321,9150598488138068787264),(1323,8560329672983143260247),(1326,14966071388),(1330,1463717712080592900),(1331,712724),(1340,12953321524),(1341,563000534983155732),(1346,9297861642866104115241),(1352,1040437078246555688),(1353,1013430327111753878),(1354,35738154770449),(1355,68725987008597),(1360,130857454641328),(1363,69825901289545),(1364,4058752127208035762198),(1366,562996688168656916),(1367,828760198508224564),(1372,1008859098793811989),(1375,1117010915222388856),(1379,9335020892328060756020),(1380,106115557081245),(1381,8486515701484524347494),(1382,109413756452999),(1385,56631359103049),(1387,1010196854899879905402200621122),(1390,73753072152125359902728340),(1392,140202632290356),(1393,118207835963539),(1396,139101174431904),(1397,463922444504735766),(1403,1013431976379195542),(1405,126451958226985),(1406,17114579116),(1407,16980590780),(1409,2515281262251981731508037960089628),(1415,140200685658164),(1416,15503769766),(1417,9335047902374241239068),(1418,1135033558257049705),(1422,959367887646138420),(1429,140203236532443),(1430,828753599424872499),(1431,1139533859148005463),(1432,69827377684545),(1433,2751700997),(1434,986374640124461203),(1437,1139534415213011092),(1438,139101174472878),(1440,1013430876934693071),(1443,69827377872958),(1446,1134992872836702269),(1449,1148541614803321039),(1451,1139540462392541341),(1458,3557105669),(1461,69825498669141),(1464,32039670463553517516062761),(1468,16980435108),(1471,9335088446322269692009),(1474,8523595835),(1475,262470492037476336642019180548),(1476,218258762907689),(1477,4899282966),(1483,68725651234845),(1484,69827176046639),(1491,262470492148165809933201719312),(1498,68725651284027),(1499,468430992672219143),(1500,5704589317),(1506,468427692459982865),(1507,16711950551),(1508,2211045119104011747347490360803356),(1513,1139537164662259776),(1514,8523702366),(1515,69825297129531),(1518,9003002018100078477460),(1521,69827377504315),(1524,108312969494662),(1525,4899282964),(1526,8389140539),(1528,468396903785209861),(1538,69826370846779),(1540,1148557009576493229),(1547,127558852821167),(1549,869298094524989615),(1552,74961592143371466978656376),(1554,999917329072046230),(1555,752158315127275528),(1556,76473561164703735578198173),(1557,140202632290476),(1559,1013431976714281105),(1561,56630687899667),(1562,4058752127208774099017),(1567,122408425186410819356295234),(1570,77077507502623843809411206),(1571,6375858184),(1574,12953534641),(1578,869298094524858513),(1582,69827377872990),(1584,140204712829133),(1586,56630687998025),(1588,138546786934804),(1593,139653010940109),(1594,563017030878896181),(1596,126457864577158),(1598,515044718533180521813973803150),(1599,101166210342935),(1606,69827377766429),(1611,869299194304897169),(1614,6493974569610265034833),(1615,6308945939),(1619,972895731307823254),(1625,314468809648950143341558071337),(1627,68723839320123),(1628,2150168177918503742550628840783876),(1629,2039992),(1631,463918595878494230),(1640,68725987041367),(1643,5704802357),(1645,69827377520690),(1646,9003002018649834406021),(1647,9187469459386929922181),(1649,3557007382),(1650,140202632265903),(1654,140204511650014),(1656,5839020054),(1658,16980590812),(1659,17114833116),(1664,66525352976425),(1666,1139540462862344349),(1668,1139548158973976733),(1671,9335178530960543547549),(1675,972895731106570390),(1678,1040450275608535175),(1679,35738288988177),(1685,5838905363),(1692,9408852908468806017232),(1696,57179504140296),(1702,17114833084),(1703,7563957791726800871560),(1705,46734143463453),(1706,8120721449),(1707,68723839320117),(1709,1220630),(1714,15503909071),(1719,1824004582758588422),(1721,1062977069368344687),(1727,32040297616812779986280454),(1742,140204713033900),(1745,563017029805056045),(1748,136347495243796),(1750,8523538497),(1751,12684615745),(1760,572025879535558743),(1762,53332488560657),(1771,69825498677335),(1772,16711868629),(1784,6510329933),(1786,1144037465621504206),(1790,1035907085978312785),(1792,1134986279256858705),(1795,178283314408939000453610389508),(1797,1008926177124515936),(1802,626471413061271037147977580700),(1805,116558701961237),(1811,68725181423645),(1813,262470492295739760873408970758),(1814,8523538514),(1815,8302034749398522790045),(1817,69823350923293),(1821,1139534415213011077),(1825,8707908152267560771760),(1826,5839167541),(1828,563003285440045109),(1831,68725986926665),(1834,116561924366473),(1835,990910679572848773),(1837,468414496642506788),(1838,126457663250599),(1840,136349106503689),(1841,69827377856572),(1849,12013912236),(1851,869295895099048086),(1852,3837242549296160636935),(1862,626471413061253009550160543838),(1865,2040001),(1867,292763115857453076),(1868,136347495620649),(1876,91263827615773),(1877,35737148137501),(1885,140204511576257),(1889,134156258173124),(1894,262474421747429417079835607044),(1896,200118431744061),(1898,69827377356839),(1901,12953575596),(1912,5838905373),(1913,88859885128367218314510359),(1920,9335151500564068925597),(1937,88253540411941717050294276),(1949,1139544860908699805),(1951,9261310487120478986302),(1956,9408956494009484279928),(1971,74959156763273936035790868),(1973,88253983147315782721110020),(1974,9150661540731674001528),(1978,88255237579957639766507524),(1979,140204712779965),(1983,140204712632477),(1992,9335151509363181977757),(1994,140204712665277),(1997,1139548710005170348),(2000,4899110929),(2004,69823350825001),(2007,1139534415614607388),(2010,1139529467276009619),(2023,727940178934488086356751859717),(2028,1139532216055480348),(2035,35737685041172),(2036,119861063303365),(2038,47833252274185),(2052,16711950549),(2053,53331481927709),(2055,1842008535035191302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2613013 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13842e08cdf03b1 0x70e00680bf8916 0x1a6c36d896703fd 0x10ac30d8cf503f6) (w 0x2fc45e41c38386 0x7c1b5800d0386 0x7e0b280f50a1e 0x2fe28786a903ed)) (q (w 0x2fe05f80e518d1 0x2fc2618a0117d5 0x3d40b2801f0932 0x2464467401f81e6) (w 0x37645e388b2817f 0x6740c840f3803e 0x8f207acf3b03ea 0x228a008c00d0022))) (q (q (w 0x3cc1fc8ab917d6 0x11d400740f3803e 0x2f1c079416588de 0x70e16a84e281e7) (w 0x1bec30d869b12cd 0x726354819d0c82 0x2cec33a814b0881 0x7d64f588f08297)) (q (w 0x7c46a88bb0296 0x14fc67641f981e6 0x2d4c69c874708e6 0x143c0fc88f30b12) (w 0x235445d84df0916 0x4da0fcc01f01e6 0xbca0fdc8f30b12 0x143c0fec4990706)))) (q (q (q (w 0x3cc0fc801f11aa 0x1f920fac0f303ea 0x162461788ab04c6 0x143c0fc81f511e6) (w 0x7d6079801f11aa 0xc342c4864b11e5 0x7a440241f9900a 0x82e07981f503d3)) (q (w 0x14543148b41001d 0x7d44478804842b 0x22ec09b88f301e6 0x201410a88f10a56) (w 0x7c46a81f503f2 0x4de105850f01e6 0x22ec29582f311e1 0x2014105813709be))) (q (q (w 0x3cc00f88d503ea 0x1b34259401f8a1e 0x21a428e887281e7 0x147c07a87f0826f) (w 0x1aa4287886910ca 0x3d40e481ec81eb 0x207c270801f0a1e 0x3a4c09b886481eb)) (q (w 0x7c40f84e101ea 0x33d431c819481eb 0xeec1e08404826f 0x143c2438870832b) (w 0x72607a81e9003e 0x7b612e82d11835 0x187409bc6d9026d 0x143c4eb827519ea))))) (q (q (q (q (w 0x724359801f10e2 0x143c4a341c981ea 0x22ec28f88050672 0x3d443888d50392) (w 0x14404441c9803e 0x4d42d241f5835e 0x2cd40d883ad12fa 0x9cc28581a90b8e)) (q (w 0x3bc145876115c6 0x9d424581f50722 0x245c30e86b705a2 0x77c0c68eda826b) (w 0x7d616881af0bb6 0x171c22884470b49 0x2cd4139850b10f2 0xe44077828b15c6))) (q (q (w 0x4d426e8c7303ea 0x1adc30e8917157e 0x98209ac2750916 0x4d445d41f585a2) (w 0x7c438850f0e0e 0x23c428e8525100a 0x9e464e413591aa 0x1440da85a102d2)) (q (w 0x31e4721405180ae 0x6ac04a85c50b8e 0x2cd4139850b189a 0x3bc1458ae3019e) (w 0x2afc26e80510722 0x143c24586b7122e 0x1494402801f10e2 0x15c4383851d1176)))) (q (q (q (w 0x3d40e488f111aa 0xff4807812480a3 0x15e03a86cb0c62 0xec02b8a2511bd) (w 0x19f202bc89311ca 0x17142e38451088e 0x9cc2858c4d012a 0xa2c57180cf166a)) (q (w 0x2afc02b839101de 0x122c35b89171156 0x143c02888f10e0e 0x144c290801f10e2) (w 0x147445d8525100a 0x23540e488f1026a 0x21423d405181ea 0x19ec11184b70892))) (q (q (w 0xcd431e818d0d6a 0xe2a02bc61d04ea 0x1a8c56481ff0282 0x25428486610e22) (w 0x16342c7863b1542 0x15c615835d109e 0x149440282750c3a 0x724478851d1176)) (q (w 0x144479850f11aa 0x15e07a801f10e2 0x309434f848f1889 0xd8455f8ebb07b6) (w 0x1d40544085922e 0x143c28e88bb1156 0x21c4042858d0b1e 0x14944028057003e)))))) (q (q (q (q (q (w 0x147445d805111e6 0x143c46a81c911e2 0x3374610405181ea 0x22ec26f848b0a1e) (w 0xbc47888050a56 0x1adc028801f10e2 0x23c4402852b1176 0x14400f8871005e)) (q (w 0x160c2c381c480af 0x14ac45d850f010b 0x7c438802f11e2 0x15e028880500ae) (w 0x137c24589171841 0x3cc4ed879e8153 0x33e2458cdd0966 0xbc41ad82d1070d))) (q (q (w 0x2bdc28680c70262 0x11cc43c80cf0d26 0x137c22085b31682 0x201429588bb0916) (w 0x14401788f10a1e 0x31e00f887104ea 0x31c067c2d1078d 0x31e00f887100a2)) (q (w 0x329c00580fb1599 0x19c415a400b8d86 0x14400f8871018e 0x5b422081f2818f) (w 0x7c43880c700ae 0x7e0288bc700a2 0xb441638073070d 0x19043a8861880a3)))) (q (q (q (w 0x9d40288edb139e 0x1be419340578916 0xd401c8bdd0c32 0x9d459e81a903ba) (w 0x2afc03d86b305a2 0xafc0c5403580ae 0x1ec01a83871db6 0xb4413a8057157e)) (q (w 0x19fc23b8e14806b 0x10243368df50c56 0xd7c1bd89cf0c82 0x1ec35f40399db6) (w 0x14459e8abf0352 0xd42768039070e 0xb44574827502e6 0xd47ca8058806b))) (q (q (w 0x2740ab403585a2 0x213c2c7839108ee 0xf2c622828b043a 0x20c05540398586) (w 0x15e427845308ee 0x197c122812b10f1 0x30ac38d86dd043a 0x2afc03d80571d76)) (q (w 0xd841a381730072 0x23cc023805904de 0x23c41688275191a 0xd640288d5006a) (w 0x77c0b980790055 0xb440d881e515d2 0xae01a861304ea 0x23cc015898711e1))))) (q (q (q (q (w 0x23544028035053e 0x153c29e800e8057 0xb4414f813e806b 0x11e00f8a188073) (w 0x2354015803911e6 0x402c10384a48057 0x1b4083872d0b3e 0x7c08f8125007e)) (q (w 0x201406e889311ca 0x69201cc8ab11aa 0x11c46a40578aa2 0x16600f88a8808f) (w 0x355c3c8815d0ee1 0x167c72782070d22 0x16403cc0d500e7 0x11c47980c511e2))) (q (q (w 0x21c444988e5003e 0xac01c88ab11aa 0x3392023cda90057 0x1f9464b8ac914ba) (w 0x286447983611b8a 0x2354438801f1156 0x15c03988f080b3 0x7c4558a1911e6)) (q (w 0x35402c889311ca 0xe646a8039008e 0xe445d83830055 0x151404280a88057) (w 0x398409240398056 0x64c01681e6808f 0xb626f861d0d6e 0x2c32186130d05)))) (q (q (q (w 0x30841f182b50b56 0x137c220802d157e 0xb4401782750916 0x2e0158871019e) (w 0x1e12016c42d0109 0x87c02580ad048a 0x31541c68edb043a 0x79a02bc47902de)) (q (w 0x18f410b85d71caa 0x47408283e30066 0xb4413a86710c3a 0xbc06e800b019e) (w 0x9d416880571cc2 0xac43880cf100a 0xce06e811a8017 0xcc082802d15ed))) (q (q (w 0x5b4402800b00ea 0x22ac01588710882 0x23c400f831a8017 0x3940158871005e) (w 0x11a016c00b1176 0x2c45d80e5013e 0x3b6c0bf85788067 0xbfc3478c97148e)) (q (w 0x1f9407282a1093e 0x22ec438801f0066 0x2e01688050016 0xe4016c99b1175) (w 0x85201cc8f10067 0x11e26f8543010a 0xac02381891175 0xc3400f892080b3))))))) (q (q (q (q (q (q (w 0xac0fd800b100a 0x7c02c88f1005a 0xb60058805061a 0xe42a5814b05e5) (w 0xb4005802b003e 0x7f445d402d83d2 0xb4015854b0296 0x2c00f80328057)) (q (w 0x2e01588f1005a 0xae0d0824f0399 0xb645f899b10e9 0x161c0428541001d) (w 0x23d472488be8067 0x1661fc800a8073 0x219203dce930015 0x1d440f84e1137a))) (q (q (w 0x2c02c807b10c6 0x1ee50c88f480b3 0x64403d89eb0059 0x22b2016c40706d6) (w 0x22bc44f8e49140a 0x2764cd87a08107 0xb445982d50e4e 0x2382016cbc7080e)) (q (w 0x164a04fc8e3019a 0x20243cb8d170a7a 0x34406e81050b82 0xc3c0668a7b1716) (w 0x24cc2458bc700f6 0x22b203dc61b09c2 0x24cc03d88af13d6 0x1ee016861b09c2)))) (q (q (q (w 0x1ec46c80cd0f41 0x186c5e384e11266 0x22fc07282a080f7 0x1ec21582ff140a) (w 0x33440588bc8153 0x1ec01680a90072 0x10aa016c07b0106 0x2745e388b3094e)) (q (w 0xb401cc8b31572 0x22b2016cbc700f6 0xb203dc89f1c92 0xb602c800b003e) (w 0x386c1508beb113d 0x376421580c505fe 0x1e4454408387f2 0x1d44de887b117a))) (q (q (w 0x12ec0e0808300f6 0x16401683f91bb2 0xe2016c01f0016 0x7c0168dd9178e) (w 0x472005c00b00b2 0x1a4c25c401f9cc2 0x6c430985fc805b 0x37400f40398b86)) (q (w 0x15440f68f3a803f 0x58c46f40598672 0x2c464856b00f3 0x16c52b88f280f7) (w 0x1ec43886130362 0x22ac5c5800b1192 0x16e00588c9021a 0x33c02b801f1009))))) (q (q (q (q (w 0x2c464810d05a2 0x21c413a805b11aa 0x2c77888c8803f 0x22ac4fc801e80b7) (w 0x77a00fc00b1192 0x3db2041c2d10362 0x206433d8683101a 0x49422a8506813b)) (q (w 0x1ee03d88d48153 0x25a40e9852105f5 0xf4478810d0ad6 0x2324472889300f6) (w 0x1ee46a800b1156 0x5ea055cf7f1255 0x1ec33485430afa 0x2b600588c911e2))) (q (q (w 0x2324478803d00f1 0x201201ec0ad0016 0x38bc274405b80b6 0x2c4fb88c880f3) (w 0x1e603c85ba815b 0xf2062c34d10dd 0x1e200fc01f13d6 0x16c0b58d4f1e92)) (q (w 0x11e413b801f11e6 0x2b402f8e6100ea 0x7e00588ab00f6 0x3ddc32f8c091b39) (w 0xf64a58cf70c32 0x252c02dc5510155 0x126401e40798932 0x1ee59a82dc807b)))) (q (q (q (w 0x13ea055c1031195 0x7c00588b10d5a 0x7c0058a22815b 0x23142908092818f) (w 0x31c450873310fe 0x2c00f80ab015a 0x22845f580d500e6 0x31c05688c510fe)) (q (w 0x1ce005801f0156 0x22c403990091181 0x7a039c00b003e 0x1cc405809387f2) (w 0x33d2039c00b1142 0x3544ac40ad826e 0x14844b4811f01c2 0x31e45385691bae))) (q (q (w 0x2faa066c5f7003d 0x15440fb40ef81ba 0x24c07787ff0d5a 0x1bda079c01f001a) (w 0x144c5b281d30212 0x3cc470809f0a42 0x221c3838093132e 0x1cc00f800d11b6)) (q (w 0x4024467409f819a 0x229400f800d013e 0x67204fc01f001a 0x15445ab80f38682) (w 0x24a07ac639003e 0xdc207dc07313f2 0xc341bb8b65018a 0x40e1a68644818b)))))) (q (q (q (q (q (w 0x3ec08dce9310c5 0xc34159411d803e 0x24c07a87f68257 0xff43278dc081eb) (w 0x25a45b285210c5e 0x15a445680c71bae 0x4ac07d80f4818f 0x31c0398093023a)) (q (w 0x1cc07d809f0126 0x1cc2b4887717aa 0x186c4d4409f81f6 0x7c07d809f018f) (w 0x21941e883de813f 0x3a4c039809f0016 0x22dc16940f5803e 0x156c4ae8d2b10f6))) (q (q (w 0x24c2b480f5013e 0x3a4c43240f580e6 0x1cc00f80cd18ca 0x33600f811b013e) (w 0x7c3fc8faf01e5 0x42408780c481e7 0x24c21580f319c6 0x21ec45b8073019a)) (q (w 0x27c07a88b3003e 0x3144f5885a818b 0x1bbc066809f0016 0x17b204fc0cd00e6) (w 0x3445240c58462 0x27c07d88ae801b 0x3362908ecc813f 0x22b42cf8b6519a2)))) (q (q (q (w 0x338c69587f700f2 0x24c453810d0ad6 0x27c03980fb001a 0x197c6ce4079803e) (w 0x3dfc4958c09067a 0x1cc3548ef10ff2 0x27e03c801f013e 0x131c69580cd0b3d)) (q (w 0x27c42d8cd116ca 0x2c2cb8079116e 0x7c07d800d0126 0x3ec063400b80e6) (w 0x3ec44f800b003e 0x1562005c0731c8a 0x318467b8d4d1eee 0x232c1658d08801b))) (q (q (w 0x7e06888670a5a 0x1d5a024c0490ef5 0xfaa039c55d0abe 0x240203cc3c100ca) (w 0x1dd40928093820e 0x72a04fc0dd19c6 0xa4c3c0872b0092 0x183444886ed0ec6)) (q (w 0x2382024c00b1aaa 0x6fc3fd40c788ca 0xbc43340cd900e 0x3d61db8ca681e7) (w 0xbe207dccd710f5 0x3d625883a301ea 0x15142a085290ffd 0x137c2458a9301ea))))) (q (q (q (q (w 0x35fc36385f481eb 0x22f2084c10b0ebe 0xf043bd410f8d02 0x232a08ec72b0237) (w 0x2cec45f40f381e6 0x5e2095c0d101ca 0x2cec087413189be 0x151404240f381e6)) (q (w 0x3f3c392408595ee 0x3fb46a041358ea6 0x4fe532877a826f 0x5063ff815b0fbd) (w 0x4fa0abc45f052d 0x93c03341198232 0x1a1c36883a0827f 0x1ce233807282bb))) (q (q (w 0x1c443488670916 0x233c01888c282c7 0xc445841698016 0x1f6a0bcc00b1166) (w 0x5ee00587dd0062 0x230a0c4c2651195 0x233202ec8e300ba 0x2de447a41838306)) (q (w 0x62e005801500a6 0x22fc46c814f1199 0x1ffa0c6c00b0006 0x11846fe8261013e) (w 0x221c16889bb0ee6 0x64e110886a8323 0x64646788870322 0x2de0d88613016d)))) (q (q (q (w 0x4141cd814513b9 0x6c4092811f00be 0x1c2431f8d72828b 0x2c0c27786d1001e) (w 0x116413b814501ba 0x1dcc2b88a190fa2 0x126443481631376 0x2dc30981b1092e)) (q (w 0xbfc79f86fe82c7 0x132432583531fb2 0x184c0d8849702c6 0xb720b1c6b30322) (w 0x1fcc7ec8e571f6a 0x17c75487d3073a 0x220c42f8bc51a3a 0x58c1c9884d1a82))) (q (q (w 0x6c424b800b0d7a 0x58e0c880b70c26 0x235c44b822110e5 0x58e0c880b702c6) (w 0x3f9c0a2815d0819 0x5ec0aec277133e 0x21a47d0888f0cba 0x5e401880b701ca)) (q (w 0x2c0b180fb02d2 0x17c00f812482c7 0x21fc11088670112 0x31c3d581b10c26) (w 0x1af40b184eb1182 0x223c435401f8016 0x2264708329005e 0x1f9c2af84790221)))))))) (q (q (q (q (q (q (q (w 0x23ac26f8fa1028a 0xbac4cf85450492 0x137c24586a5008e 0xcda088c089016e) (w 0x51630981b1092e 0x98c32e815d0fcd 0x22f4439853101ca 0x2dc08880fb028a)) (q (w 0x62400f80890b2e 0x12640c5401f803e 0x2334359842e8223 0x63430981111196) (w 0x230a02ec00b00ba 0xcda088c8e3002a 0x233447a8497008e 0x444309843d0362))) (q (q (w 0x2c00f805d80ba 0x2dfc0c9401f8382 0x221c00588cf02d2 0xca42648bd2828b) (w 0x2c58a8887028a 0xda45f48ec2828b 0x170c31c8b790516 0x1acc30288530c2e)) (q (w 0x4941f289ba82bb 0x170c60b80e882c7 0x39cc12140e98ffa 0x170c3d18095182e) (w 0x34435981b1092e 0x3aa47ec80e902c6 0x21c24b86b302ba 0x2c30281b1016e)))) (q (q (q (w 0x2712043c01f028a 0x3e6c32d81ff091a 0x3b0c1d68039182e 0x1acc2e186390f46) (w 0x51430280871196 0x1ac40f54087803e 0x232a0aec8d701d3 0x5e40ae803101d2)) (q (w 0x7c0a2800b010e 0x6e40238264810f 0xbca0aec00b0c0a 0x21c0ae81b90b6e) (w 0x7c302800b028a 0x23d400a88ca803f 0x17602e800a810f 0x7e02e81c1003d))) (q (q (w 0x12ec0638a1d0071 0x56c3f340398016 0x33c168880700ae 0xe400f405d84ea) (w 0xe421088f48073 0x7c25d8219018e 0x34140c9401f8016 0x236c0058d550aa2)) (q (w 0xe631c80ef0ffe 0xe4005814f1169 0x233a01cc8c3003e 0x2c4201cc0390112) (w 0x72c17c819f076e 0x2de4761817f0746 0x1d430686b10c72 0xe4005801f0113))))) (q (q (q (q (w 0x2c0a788bc8073 0x11844978a18828b 0xbe431184ef086e 0x245c10d83a31fd2) (w 0x170c30786b7006a 0x23844748d551aca 0x51424c80ef100e 0x183401c88cb11ae)) (q (w 0x2a120a2c00b003e 0x53e439844102da 0x53c17589fd0109 0x22f2042c8cb00ea) (w 0x51403a8085137a 0x44201cc01f0072 0x7c01c80870112 0x13c444c40398016))) (q (q (w 0x7c4fc8038810b 0x10ec1198672803f 0x4a462e88fd0a26 0x1b2c2b88a191376) (w 0x2dc4f5885e8073 0x4a601c888710fe 0x233c46080b7077d 0x51600f81291106)) (q (w 0x1b2c5cc8ed50399 0x2c6aa8038829f 0xf2436a807a8073 0x143c1b4809504e6) (w 0x1246b285c30c1e 0x1ff445980d10d96 0x39407080dd01aa 0xe446788c1024a)))) (q (q (q (w 0x1d425781c1029e 0x2c00f81450c1a 0x2c00c88668073 0x2dc02b81408033) (w 0x1ee13a80cf05a2 0x5ac05785c300a9 0x1c43e8847904ee 0x184c548849700be)) (q (w 0x39471387f1024a 0x1ec43586a510ca 0x27ac01c801f0032 0x107c0814055803e) (w 0xc3c63a87231242 0x1d44fe80f480f7 0x1dec12d8e78812b 0x1e0c3b481351342))) (q (q (w 0x1d943ad875f0212 0x1d40058d550c1a 0x9f41aa82ec815f 0x55409380af060e) (w 0x170c3078c171592 0x12bc36580490a1e 0x35407080d1029e 0x49407288b510ca)) (q (w 0x5b400580750c1a 0x37404a8e1b10ca 0x6409280d101ca 0x1d40058039003e) (w 0x53c03d81c100aa 0x18346aa8075095e 0x2c00f86cb00aa 0x4342be80848073)))))) (q (q (q (q (q (w 0x189c6e088d08093 0x38b41cb804880ab 0x1f8c5e488908093 0xe6024803880f7) (w 0x12643a801510cd 0x184c13380b71199 0x1ce0388072810b 0x21600580850091)) (q (w 0x5444d88ed00d5 0x25600580850306 0x5b4220880b117d 0x25446c80ef1012) (w 0x1240c18015010a 0x2c01c8111003e 0x230400a88d8810b 0x2be21088cc812b))) (q (q (w 0x2de0ff89c91fd1 0x14c3d186b70bb2 0x6b46b28613117e 0x2bc00a83a70b86) (w 0x2be00581110c26 0x2bc6aa83d90cf1 0x2c042836b061e 0x20a042c039003e)) (q (w 0x9d44718e4500a6 0x20e47188750c26 0x221c467849505f5 0x1c7c09140af91b6) (w 0x3be08687050ad6 0x1ffa057c4d9015d 0x3bc057886b019e 0x21401c8ef10106)))) (q (q (q (w 0x104c65c40f5803e 0x162c262800f0772 0x21b442f89310abe 0x2bc07a8b2b0026) (w 0x434278808301de 0x21401c801f0aea 0x3541a7876a8027 0x2fb41b88377129a)) (q (w 0x299c278891500ca 0x4c187810d13ee 0x2144fc8085003e 0x3f64056866c8027) (w 0x18e433d86830892 0x14200fc6b30c3a 0x47c08280399db6 0x20c06e801e8107))) (q (q (w 0x273c13a87070bbe 0x7e0098a190a1e 0xc600580310f55 0x201c08380dd0151) (w 0x7d444b85710196 0xc44dd801f1c02 0x70404f401f8382 0x20e2b88df10ee6)) (q (w 0x1b44384864d0379 0x1f4413b80831606 0x126400f887310be 0x1dcc2ae84590062) (w 0x7042b88a191376 0x4143b68038803f 0x9d409c8ce302e6 0xc624582d115d2))))) (q (q (q (q (w 0x1acc01880590ff9 0xb1472e83888063 0x273c13089490812 0xe43ee837b0c82) (w 0x494082807100a2 0x13b40bc80e5023e 0x9d41688ae90062 0x7c46b88c110d2)) (q (w 0x2c00985df0d7a 0xbc02e401f8e0e 0x10d418b4031803e 0xaf428785471626) (w 0x16642f85970016 0x137c0a58e3b03b1 0x21cc02c810f01e6 0x7c0e080190062))) (q (q (w 0x3a00fc0130bbe 0x153429d80a50266 0xdec32089cf0446 0xb44028803915d2) (w 0x3e8408f87e9020a 0x126424584e700a6 0x9d400a802f031a 0x7c04380490306)) (q (w 0x393c0a9401f8016 0x1b2c31885710d22 0x83438181c10063 0x1d0201cc01f0026) (w 0x141cc85ed014e 0x1c0c1068039072a 0x704365800b0c0e 0x4ea01cc013003e)))) (q (q (q (w 0x362028c8910a26 0x144c0ca87911356 0x38407286311b46 0x181c3658e4f01aa) (w 0x70402880310016 0xc63658e4f0c62 0xb440cf85711659 0xe541cc8cdb0bda)) (q (w 0x2c30380390062 0x23201cc013003e 0x1d8c3af872b0e92 0x1b4032820d0e06) (w 0xd5c5a34051824a 0x14602880598ca2 0x24544c9843b08d5 0x1cac2fa83c100f2))) (q (q (w 0x181c3b1875f0f26 0x1ea038c00b00b2 0xc1c5c286f30afe 0x245c36a827280f3) (w 0x3b6c13d850f0586 0x1c410086651b46 0x3540bc87fd00f2 0x34407280e101ba)) (q (w 0x230444182d100a2 0x1b2c00981c10072 0xe541b94039803e 0x1d7c032875300a2) (w 0x1c0c1068059024a 0x1660e0800b0c0e 0xf8a03dc0cf0ff1 0x1c448a8201020a))))))) (q (q (q (q (q (q (w 0x1fcc03c87c905a2 0x1ec220816d02de 0x39407080dd01aa 0x165c00c81c100b2) (w 0x7c37280130072 0x217c43680508033 0x1fc409888688073 0x39406e803110ca)) (q (w 0x219c42f803901a2 0x6600f80130032 0x47c09287730125 0x23b444d86911c9e) (w 0x17ba018c00b002a 0xc446c80cf00ae 0x54024827505a2 0x1102018c00b0306))) (q (q (w 0x1dcc5c3403982da 0xe446c86911c9e 0x37406a88bf1012 0x23b401880e501c2) (w 0x1240c180151136 0x66005801f0032 0x7e127835106e9 0x135c3a0855f17ad)) (q (w 0x21fc43d85ed0916 0xe541cc884d19ae 0x414032801f011e 0x1af408f81251fce) (w 0xc600581c10c0e 0x2c303813f133d 0x14600980190382 0x21fc44b804710f5)))) (q (q (q (w 0xc4028888319ae 0x46a018c0190026 0x1d7c3c0872b08aa 0x1fcc245895e80a3) (w 0x23c426887f112e 0x2c35e859702f2 0x15e06e80e501a2 0x1d8a02cc7810239)) (q (w 0x7c028c60700a2 0x192c180800b0c0e 0x35407080e50382 0x1c4185864a80e3) (w 0x1c600980190062 0x225c43d814b0fe5 0x15c038888310fe 0x6401880e501ba))) (q (q (w 0x24aa018c01913d6 0x17aa02bc8cd0c02 0x89c116874d1eea 0x17c408383750e56) (w 0x494032806d00ce 0x19e0058607023e 0xa6005802911b1 0x640098fe700cd)) (q (w 0x231400a88ec80cf 0x2c018806700e3 0x21fc00a889a80cf 0x8a41a5805080f3) (w 0x1ee005837706e2 0x1fa413b84931e01 0x202402980730aa2 0x2c30380150916))))) (q (q (q (q (w 0x89402b80738d66 0x1ec17f830100a2 0x165c0c686b301ca 0x132404380e101aa) (w 0x15e005807100f2 0x154448b88030591 0x5403988090352 0x187400640738016)) (q (w 0xa5413d8073119a 0x108c1bb83490406 0x165c0c680570616 0x39403880790992) (w 0x4aa006c00b010e 0x25ea02bc00b002a 0x23343fd88b11efe 0x21c006802900ae))) (q (q (w 0x1c403c84c906d6 0x19c00b80e50016 0x64018807100f2 0x235a006c00b0026) (w 0x1744394017965e 0x2c00b810f037e 0x1e04032877a802f 0x663a2874d0e42)) (q (w 0x17b465f80450291 0xa64346868f186a 0xef42138607030a 0x1dc00b40298016) (w 0x17b200bc00b0c0e 0xc643468c350292 0xfa4012829b0532 0x109c303800100da)))) (q (q (q (w 0x960058703077a 0xa418c812d02ad 0xef438180250032 0x2c619860700ee) (w 0x2b4c13480168033 0x5e553800b0032 0x121422180c503c1 0x2bac65f8aa90d16)) (q (w 0x2c61983bd0c0e 0x5c07081190033 0x181c03b83bd154e 0x83432b40178016) (w 0x8c43ac87410f7a 0x30d42f68ef30e06 0xe641088cf1026e 0x109c00b83f5000a))) (q (q (w 0x4c303800d077a 0x365f580058016 0x2e1460284f70f15 0x9f41e0800906aa) (w 0x403c05d40098da6 0xbe420a810b170a 0x48c028800913fe 0xac06a80e101ca)) (q (w 0x181c6aa81c100ea 0x1643b140098016 0x1d40058d550c0e 0x5e06a80e101ca) (w 0x179c3858c470e11 0xa543c186890ef6 0x29040e58205201e 0x39400481811cb6)))))) (q (q (q (q (q (w 0x181c03a8d5501c2 0x139c04340098016 0x60c00a88bf0092 0x1ac012c0e50016) (w 0x202445f803911b2 0x35540c18049002a 0x2403880dd01ca 0x92c0e640298016)) (q (w 0x35543038017134e 0x35407080750016 0x5c18085f2802f 0x1c40708d550052) (w 0xa5200bc00b0012 0x944102802508be 0x5c0c089351cb6 0x4c303800d0012))) (q (q (w 0x2600280750016 0x10542b9861507f9 0x27fc2448d55123a 0x2c1de84270c0e) (w 0x340868018801b 0x14004800b1aaa 0x71c3c640058026 0x268058775187e)) (q (w 0x36089828b1ced 0x202009cd650b31 0x2fc3ff40178a9a 0x140cc401991c2) (w 0x5445740258016 0xc66d786748053 0x9426482210031 0x9613288c08033)))) (q (q (q (w 0x1fc201cc22b018d 0x62022c7fd005e 0x6625d81c1110e 0x15e002807d0015) (w 0x88400280311145 0x1443b84bb0382 0xc4074889e8063 0x64002805710c6)) (q (w 0x2c00a8005115e 0x197474b8cb28033 0x1400c88ac8063 0xc607280308033) (w 0x1400580190071 0x14080800a8033 0x15e14881c08073 0x2c002803901be))) (q (q (w 0x17607d822080b3 0x1400a8059115d 0x21fc11040598016 0x227a032c00b037e) (w 0x172033c8a107be 0x15c02c803900ca 0xa44462405d8016 0x33402d88cc80cb)) (q (w 0x19426481bf0d66 0xc227405b8016 0x6fc43f805a80d7 0x2c02c805d00d6) (w 0xbc45140398072 0x3c8c523405990c6 0xb5a02dc0e503b6 0x1c843c08171017a))))) (q (q (q (q (w 0x39402d87450e9a 0x6841ab80fe80b7 0x267a02ec6090ca2 0x1da4092806904b2) (w 0x1a60e080c10eb6 0x10c5db80410bd9 0x3dac346827f0e56 0x1d8c394874500d2)) (q (w 0x267a020c0c10382 0x14d2020c041121e 0x16444788a31f5e 0x102021c0050072) (w 0x12ec00f804301ca 0x64002803900b2 0x1646d688a0803f 0x7e0028039003e))) (q (q (w 0x1cc4020c047113d 0x7c00280390bbe 0x16a00cc0190016 0x47c092801d007e) (w 0x66002801901ca 0x12fc13281bf00cd 0x1401c800b0032 0xc402088a28033)) (q (w 0x2c02c887700ae 0x7e15488a0803b 0x7425f8dad04c9 0x21dc00c800b00b2) (w 0x7a00cc0050072 0x22ba00ec00b0052 0x6400e84990006 0x14456800b000a)))) (q (q (q (w 0x2e200ec1290033 0x1400e803180aa 0x228200ec0190b2e 0x543fd40298052) (w 0x1401440399012 0x22fa00ec00b003a 0x229c05c403f8006 0x7600e8019000a)) (q (w 0x10e1b583d90171 0x2e9c1068061201d 0x14840a980b307fa 0x15c44dd86330d22) (w 0x18c40e088771432 0x1400c801d0d96 0x15600580050052 0x2b5a018c5970061))) (q (q (w 0xd640b340598a42 0x381c14680a10eee 0x47c1e28c9f0b42 0x7c40f781230036) (w 0x43438289990ad6 0x7402a80310172 0x15402180050032 0x228a00ec019000a)) (q (w 0x18d400540318c6a 0x7400288a30087 0x25346788324803b 0xf641878bed021a) (w 0x299c06a80e106d6 0x6202ac019003a 0x14014801d13d6 0x10a00ec0550016))))))))) (q (q (q (q (q (q (q (w 0x10e002801913d6 0x2ca02ac28f10cd 0x144c21d8ba700de 0x28642b889bb0a42) (w 0x10c45388771146 0x10e00e8019000a 0x16e00580050052 0x151419680c3001d)) (q (w 0x1fdc23c816b0a5e 0xc3c54a84c90fae 0x229c43b88af0c6a 0xfc00e8019000a) (w 0x2c021805b02fa 0x229c05c88a28017 0x16c0058019000a 0x2e3108032800b))) (q (q (w 0x3e002833f1a1d 0x35940d680b70475 0x1435c85c31052 0x7644b82208033) (w 0x31a019c08711d2 0xcc25d88550702 0x62019c00511d2 0x664568b150c1a)) (q (w 0x2ccc5f580d300a1 0x2384073824f0606 0xd4c4cf864b0846 0x201c456801910aa) (w 0x1264465808702c2 0x235c1b588e9112e 0x31fa00cc0050066 0x1f1c1b8811f035e)))) (q (q (q (w 0xf3437882ff01a2 0x462019c005059a 0x2fac1de81230046 0xcc4568075123a) (w 0x12ec42a80c7162a 0x1444b84990032 0x140c4e8879c8033 0x6443988cb0506)) (q (w 0x12ec1234033800a 0x1400c88730066 0x2c7407882dc8033 0xa0c16687b10de2) (w 0x31fc08f4033800a 0x26b406881a906e2 0xf3437886a105fe 0x4bc0198a31059a))) (q (q (w 0x10e00280190932 0x18e4009829d16f1 0x15c0af4013800a 0x228c0df802910ee) (w 0x10600c84990082 0x3aac18888ef06e1 0x267d48d550012 0x16e0218057022d)) (q (w 0x1cf474685e717e1 0x1860028139067e 0x1843f88b3309e9 0x42c13983a305f2) (w 0x2e2c28780d1016a 0x1ae42b88a1917d6 0x143068d550932 0x186044863910d6))))) (q (q (q (q (w 0x1a6c256819705bd 0x203c57f89490e02 0x1431c84290666 0x15c02d806080cf) (w 0x64020804300ce 0xcfc308803880b7 0x2fac068841b05fe 0x16c02980490506)) (q (w 0x6fc24c805700ce 0x1046aa80150032 0xba2029c0050086 0x5fc2e786231442) (w 0x106c1d18fe90cc6 0xcfc5638f911852 0x18e430686b90aa2 0x14202dc0050546))) (q (q (w 0x1ff45998eab1c66 0x48c06880b500b6 0x355403a849917d6 0x224467801511b2) (w 0x16e0028283008e 0xccc4e882ab070d 0x16c43480618852 0x22446c88cf00ba)) (q (w 0x10402981c1008e 0x640df80150086 0xb40074015800a 0x1fec068802d8aa2) (w 0x260df800917d6 0x10c00480610d41 0x126400f863900ca 0x1af400a84eb0032)))) (q (q (q (w 0x5a004c0050b2e 0x233467b8d4d1eee 0x640df80150012 0x640df8015004a) (w 0x1b9c00886ce8013 0x70c008c283059e 0x1400488f109c2 0x5e07c813c802b)) (q (w 0x6d422c892d0cf9 0x30a433185711376 0xeb42e786db10f2 0x3c7c882090836) (w 0x154407b833f158e 0x75447986390d72 0x140048283002a 0x167c0c78522801f))) (q (q (w 0x2e2c2b883530216 0x3c4028b33024a 0x75400988f311be 0x1d444988e5002a) (w 0x2445588710066 0x11c46a400f800a 0x3e00a8009001e 0x2400784e10021)) (q (w 0x5403380050066 0x97c0278894801f 0x2c744d6832b01e2 0xb341e686f10c3a) (w 0x23c4002812f0506 0x3dc01640118012 0x16542834013800a 0x5644988e50ad2)))))) (q (q (q (q (q (w 0x201400a803d11e5 0x13ac45586390026 0x23c400788c90b2e 0x19fa008c0110012) (w 0x3fa4236866313be 0xbfc34e86d9054a 0x18e44a38cf501fa 0x4446a854310e2)) (q (w 0x46002800911e2 0x4e00283330799 0x12b45f580d115b9 0x252404e869b0d3a) (w 0x18e42148947088a 0x1419988ab0d72 0x4401784eb0026 0x26007800911e2))) (q (q (w 0x1bc439781af0f8d 0xb6c0978283079a 0x4600480050a02 0x3c05589f91159) (w 0x1202007c0110012 0x3c0048011800a 0xa1c07882ac8013 0x4e0028016801f)) (q (w 0x2282007c005001d 0x143fb88a302c2 0x137c0058af6802b 0x10643c486228017) (w 0x1b2c4e9820f0c4a 0x1441040178c1a 0x8c2f382f88033 0x183415d806317e2)))) (q (q (q (w 0x5a00fcb8b17d6 0x1d4177859f0ac6 0x84c02640258c1a 0x6bc16681df03c6) (w 0xb74016c61d000a 0xb3458e86b9001e 0x1409783cd0506 0xa40648014805f)) (q (w 0x14140813910ee 0x179c15d40158382 0x845f882f9034e 0x1d4c07580010046) (w 0x48c3af80b50e76 0x2fac3998fa917c6 0x600280750382 0x21ac0b0801f10d1))) (q (q (w 0x2424c800110ce 0xa0409c81c110aa 0x1400a802f1a02 0x7040ac8094803f) (w 0x2414080491a02 0x140178015003e 0x42c0cf80188043 0x584466896b0592)) (q (w 0x48c08280b50042 0x4e424c801f17d6 0x340407b82830412 0x14017801500ea) (w 0xa45a6864a802b 0x2c400486e50062 0x1f443b87f710c6 0x401c40198012))))) (q (q (q (q (w 0x7e6aa81c10146 0x2c74010c11505b9 0x2744013849d001a 0xa0c3fd87f10047) (w 0x140c0244031800a 0x14945c58025020a 0x82012c0051aaa 0x137c00580130226)) (q (w 0x2c01188688017 0xbda010c0050506 0x1cb45c28b970612 0x42c06982530ebe) (w 0x48c59987db0bea 0xbbc53c816f17d6 0x2304433802b0d96 0x9401088c30306))) (q (q (w 0x355403a88550012 0x6400f8031000a 0x2424c81c1002a 0x1c347314015805e) (w 0x6c24d40199242 0x2bf4086855f14ce 0x126443b8dad115e 0x3dc14182090272)) (q (w 0x54017800512ba 0x6e002828110c6 0x92c5338bed1029 0x21dc3fb88a713de) (w 0xbc004873312ba 0x27e400a801b0202 0xbc57d802f002a 0x225200ac00510aa)))) (q (q (q (w 0xf340078b1d005a 0xa0c35c812f059a 0x542007c005002a 0x144c02c830502ee) (w 0x15c450c864b0a42 0x1b2c318889311ca 0x2354004885511be 0x232400280150016)) (q (w 0x26c370401b802a 0xf2401a814d08e2 0x51a00fc00501ee 0xb24571823f0286) (w 0x7c55f889500fe 0x2a543f2892d012e 0x106c0ff82ff0cc2 0x25ac00786b9050a))) (q (q (w 0x5407b82830412 0x309c164401f800a 0x5fc0cd8021957e 0x3c3058075003e) (w 0x25ac42a88df1156 0x5407b82830412 0x2441bb401f800a 0xdac1a282e117d6)) (q (w 0x280c02540238076 0x23940118271043a 0x2a543f288051126 0x1414183fa8047) (w 0x31e41ff8c7c804b 0x157c26e824d0366 0x1abc38c402b8b3e 0xadc00983b3099a))))))) (q (q (q (q (q (q (w 0x18f4138802b157e 0x1b8c01181bb004a 0x1f9424588550dca 0x201418a8525152a) (w 0x235400788ab0012 0x54005801f02ea 0xa0c20d800506d6 0x3c03a812501a2)) (q (w 0x2600280151156 0x65c0cd896b0041 0x1d4141800902fe 0x237c455800f0c16) (w 0x26002801510aa 0x34458e8abf0571 0x6c47981250012 0x3c03a82830d72))) (q (q (w 0x541b588c91156 0x2c7455f4009800a 0x21c44e880271cee 0x5414188c90012) (w 0x27e40074009800a 0x1cdc00a88ab0012 0x3b443764009800a 0xf7c055400b8dd2)) (q (w 0x4e00289d0801f 0x1ae200ac005055d 0x14141401b800a 0x860028186803f) (w 0xcca011c0050335 0x142da4025800a 0xb600289ac8057 0x285a017c0051425)))) (q (q (q (w 0x143ae4031800a 0xd60028a2a8067 0x2b8201dc0050641 0x14557403d800a) (w 0x10e00289128083 0x2c3a023c00505c9 0x14155404b800a 0x13e0028854809b)) (q (w 0x9a029c00501d9 0x141674027800a 0x16e002833080b3 0x140a02ec005025d) (w 0x141664061800a 0x19600283cc80c7 0x1ec2033c0050de1 0x140454069800a))) (q (q (w 0x1b600281d480d7 0x822037c0050acd 0xc4c2f14005800a 0x249c47e8b47060a) (w 0xdbc5f68cb280e3 0x5a039c6cb06a6 0x11a00bc3f10a4e 0x1ee3a7872d0346)) (q (w 0x1ecc1fe85170015 0x38c06b807a8017 0x216c007866880ff 0xfe01f88ba801f) (w 0x2332040c09511a9 0x21c2041c8c90006 0x1d5455640498092 0x232423f800f124a))))) (q (q (q (q (w 0xb40d4872e810b 0x17c3bc402d8c3a 0x1741bb8249024a 0x19c068806505fe) (w 0x2a5c46a405f80c6 0x10402982dc8113 0x14e0318067003e 0x9d401581a903bd)) (q (w 0x24432861d0057 0x17c032806300ba 0x1ac016887280cf 0x194031805d003e) (w 0x180c3f8402d80be 0xbfc034806b00a6 0xb4033805f00ca 0xae031802a805b))) (q (q (w 0x21c400184ab10e9 0xb443380670012 0x19430e802b10d2 0x18c65d805f00ba) (w 0xfe40158a5280a7 0x19402e80090c3a 0xae029802d00be 0x12ec0e082211165)) (q (w 0x2403688bf10f6 0x72c21881d6805b 0x1ec0bf80510f06 0x34c00a8fa91d56) (w 0x1d45f580d101b6 0x70400f801b113e 0x1b445f887b0976 0x13c45a802b0c12)))) (q (q (q (w 0x2401680430ff2 0x22f403688bf1b5e 0x4445d40158012 0x4600488bd002a) (w 0x6418a8001113d 0x2f8c7d484bb0e66 0xfc02788b50c12 0x2445d802b0022)) (q (w 0x4602c8cba8003 0x7446b40018002 0x18cc4f1803a802b 0xe9417c40198ae2) (w 0x26c22b83b71146 0xac2098e0b08e2 0x233c3278790803b 0x3e4403781ff003a))) (q (q (w 0x1ff4326855f0aee 0xb8418181d717ae 0x1f745c48cb30c72 0x94400a80191106) (w 0x267c68f82ff0492 0x70400d83530c96 0x40278fa90976 0x18cc65940158056)) (q (w 0xac449899f04a2 0x446a84bb0382 0x6dc0144015802a 0x20400081c100f2) (w 0x23ca00cc4bb002a 0x6400ec8f100da 0x38ac17c4015802a 0x11c32785770bce)))))) (q (q (q (q (q (w 0x32cc3a681d717ae 0xd4c08584230e56 0x2ee430484bb0382 0x2fac06b80750246) (w 0x238445680010056 0x1f2200cc04f112e 0xc0c29b84a902ca 0xbfc3af89470da6)) (q (w 0x2e242118d1f0492 0x7041a9899f0c96 0x18e402180010976 0x640158fa91aaa) (w 0x1d546d44019802a 0x23c401580010086 0x1e9a00cc0150032 0x2400180870086))) (q (q (w 0xac00a80010976 0x5600c801d0032 0x2fac24185270751 0xac6b7872b02e2) (w 0x73c1b680708033 0x1dfc3b180191482 0x7043af87490042 0x1b2c1e18bb90976)) (q (w 0x47d48be30e66 0xcc66d40198056 0x3ea43af8019000e 0x7040158be30e66) (w 0x221c5c440078976 0x3ea43af80070c12 0x45f1804f0e66 0x1e25d81c10056)))) (q (q (q (w 0x2e245f6823706e9 0x1c03c873316e2 0x5425d81c10056 0x32dc1bf40078002) (w 0x1c02788df1126 0x54293802b04a2 0x2e2401540198002 0x6449083050ebe)) (q (w 0x12ec0e0824b04a2 0xac00a88930002 0x661a98375000e 0x14745da8251063d) (w 0x235444984bb0382 0x4003802b002a 0x12ec0e0802b0982 0x1c4498001002a))) (q (q (w 0x3440028754802b 0x545048da9003e 0x6447980010056 0x23ca000c011000e) (w 0xac02788e309e6 0x2302002c009007e 0x36b443f82650442 0x2442d866900ae)) (q (w 0x70403940078002 0x36b445840158056 0x6443f80148033 0x1c59880090002) (w 0x140018e98800f 0x400480070106 0xc2000c0110056 0x41408a82dd1ab6))))) (q (q (q (q (w 0x4c013800d006a 0x2443288b1009a 0xe3a003c001003e 0x2e243f887910c9e) (w 0x18e44f18df10a1e 0x21cc2b88a1916d6 0x400d885f10d2 0x34401840158056)) (q (w 0x41408a812105ba 0x3403e806100ea 0xac00f8013004e 0x13c00a886a8033) (w 0x1eac46040158002 0x70400480150032 0x7604c88c0802b 0x7400c809910d1))) (q (q (w 0x286200ac001002a 0xbc02080250896 0x4c01a8115157e 0x21c446488d5009a) (w 0x7c004801b002a 0x18d200ac0070002 0xac02180451aa6 0x49200ec5970002)) (q (w 0xbbc00b800b00fe 0x1b2c015860900ea 0x21ac00e88730c6a 0x4027801910be) (w 0x704000800900aa 0x1d546d4802a8017 0x4c01a8abf0082 0x2c43888c9009a)))) (q (q (q (w 0x400f8007002a 0x21944fc807c800f 0x2e01580010012 0x13c005822f00ed) (w 0x3a005c0010056 0x2400588bb0112 0x742005c0070976 0x2b2c2be810d15d6)) (q (w 0x3e00484bb009e 0x3c45d83c70109 0x12ec0058a530026 0x1e0008009000e) (w 0x1aba005c6c10071 0xf41b1884f0c76 0xb04015804f0376 0xc401b8023009a))) (q (q (w 0x34030811505ba 0x23cc009801f004e 0x45416e80410016 0x9c0068061020a) (w 0x7c04180490026 0x24003803f0002 0x16c3aa8f668017 0x184009804b005e)) (q (w 0xf7c23f800310e2 0x1c01f800b000a 0x4400080090036 0x0) (w 0x0 0x0 0x0 0x0)))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  intro h12 h15 h16 h28 h44 h58 h59 h64 h76 h81 h91 h100 h114 h120 h123 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613013 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3955,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1076,(R u101 Z1890 101),(R Z2645 u123 123)⟩,⟨⟨Z284,Z4084,Z284,Z284⟩,(R Z1256 u27 27),(R u57 Z2070 57),(R (R u120 Z2910 120) u128 128)⟩,⟨(R Z509 u76 76),Z1501,(R u101 Z2311 101),(R Z3208 u128 128)⟩,⟨Z894,Z1643,Z2403,Z3639⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4006,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1112 85),(R u37 Z1915 37),(R u120 Z2691 120)⟩,⟨⟨Z360,(R Z4104 u100 100),Z360,Z360⟩,Z1326,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2942 121)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1525,Z2343,Z3318⟩,⟨Z943,(R u101 (R u65 Z1704 65) 101),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3746⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4032,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1168 85),(R u37 Z1970 37),(R u120 Z2794 120)⟩,⟨⟨(R u65 Z437 65),Z4124,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R u91 Z1389 91) u123 123),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3100 u123 123) u128 128)⟩,⟨Z698,Z1546,Z2366,Z3445⟩,⟨Z999,Z1775,(R Z2511 u50 50),Z3866⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4066,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1216,Z2022,(R u120 Z2841 120)⟩,⟨⟨(R u12 Z473 12),Z4152,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1447,Z2252,(R u121 Z3150 121)⟩,⟨(R (R (R u15 Z746 15) u16 16) u143 143),(R u91 Z1586 91),Z2383,Z3522⟩,⟨Z1038,Z1831,Z2600,Z3912⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3960,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1080 21),(R u101 Z1895 101),Z2656⟩,⟨⟨Z291,Z4090,Z291,Z291⟩,(R u121 (R u91 Z1274 91) 121),Z2086,(R u57 Z2925 57)⟩,⟨(R u12 Z516 12),Z1510,(R u101 Z2320 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z920,(R Z1655 u128 128),Z2414,Z3649⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4017,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1131 21),(R u101 Z1936 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z401,(R Z4109 u100 100),Z401,Z401⟩,Z1336,Z2154,(R u121 Z2973 121)⟩,⟨(R Z643 u5 5),Z1532,Z2347,Z3323⟩,⟨(R u91 Z967 91),(R Z1735 u50 50),Z2468,Z3757⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4037,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1182,(R u101 Z1987 101),(R u114 Z2798 114)⟩,⟨⟨(R u65 Z446 65),Z4130,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R u91 Z1393 91) u123 123),Z2200,Z3105⟩,⟨Z706,Z1553,Z2370,Z3491⟩,⟨(R (R Z1011 u28 28) u148 148),Z1791,(R u114 Z2577 114),Z3896⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4070,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1220,(R Z2034 u56 56),Z2851⟩,⟨⟨Z479,Z4158,Z479,Z479⟩,(R u21 Z1458 21),(R (R Z2273 u76 76) u100 100),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z817,(R Z1603 u79 79),Z2388,Z3546⟩,⟨(R u21 Z1044 21),(R (R Z1842 u44 44) u164 164),(R (R Z2615 u59 59) u179 179),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3989,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1103 85),(R u101 (R Z1904 u69 69) 101),(R u114 Z2675 114)⟩,⟨⟨(R Z298 u69 69),Z4094,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1294,(R u121 Z2102 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u15 Z525 15),Z1514,Z2330,Z3251⟩,⟨(R u114 Z924 114),Z1659,(R Z2430 u79 79),Z3665⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4022 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1142 21),(R u101 Z1941 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z405,Z4114,Z405,Z405⟩,Z1340,Z2165,(R u121 (R u114 Z2977 114) 121)⟩,⟨(R (R Z665 u69 69) u79 79),Z1538,Z2353,Z3351⟩,⟨(R u91 Z971 91),(R u114 Z1757 114),Z2479,Z3816⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4041,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1193,(R u101 Z1998 101),Z2824⟩,⟨⟨Z459,Z4135,Z459,Z459⟩,(R u91 Z1425 91),Z2211,(R u57 Z3117 57)⟩,⟨Z718,Z1562,Z2374,Z3500⟩,⟨Z1016,(R Z1813 u100 100),(R u114 Z2586 114),Z3903⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4076,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u120 Z1224 120),(R u120 Z2047 120),(R u120 Z2889 120)⟩,⟨⟨Z495,Z4165,Z495,Z495⟩,(R u85 Z1481 85),(R u37 Z2278 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R Z824 u76 76) u79 79),(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),(R u15 Z2392 15),Z3560⟩,⟨(R u21 Z1057 21),(R u37 Z1875 37),(R (R Z2620 u59 59) u179 179),Z3946⟩⟩⟩,⟨⟨⟨⟨Z35,Z3997,Z35,Z35⟩,(R u85 Z1108 85),(R u37 Z1908 37),Z2682⟩,⟨⟨Z333,Z4100,Z333,Z333⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2117,(R u121 Z2934 121)⟩,⟨(R u12 Z567 12),Z1518,Z2339,(R (R Z3260 u123 123) u128 128)⟩,⟨(R u114 Z928 114),(R u37 (R u1 Z1678 1) 37),Z2437,Z3689⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4027,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1158 85),(R u37 Z1960 37),(R u120 (R u114 Z2790 114) 120)⟩,⟨⟨(R u1 Z414 1),Z4119,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u91 Z1375 91),Z2169,(R u121 (R u114 Z2981 114) 121)⟩,⟨Z671,Z1542,Z2359,Z3412⟩,⟨(R u91 Z982 91),Z1770,(R Z2485 u128 128),Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4047,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1205 u56 56),Z2011,(R u120 Z2837 120)⟩,⟨⟨Z469,Z4140,Z469,Z469⟩,Z1433,(R Z2220 u123 123),(R u121 Z3137 121)⟩,⟨Z722,(R Z1575 u27 27),Z2379,Z3506⟩,⟨Z1028,Z1822,(R u114 Z2591 114),Z3907⟩⟩,⟨⟨⟨Z173,(R Z4080 u100 100),Z173,Z173⟩,(R u120 Z1228 120),(R u120 Z2057 120),(R (R u120 Z2906 120) u128 128)⟩,⟨Z505,(R u85 Z1490 85),(R u37 Z2290 37),Z3204⟩,⟨(R u21 (R u1 Z842 1) 21),Z1634,Z2399,Z3610⟩,⟨(R u85 Z1064 85),(R u37 Z1880 37),Z2639,Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3956,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1077 21),(R u101 Z1891 101),(R Z2646 u123 123)⟩,⟨⟨Z286,Z4085,Z286,Z286⟩,(R u121 (R u91 Z1265 91) 121),(R u57 Z2074 57),(R (R u120 Z2911 120) u128 128)⟩,⟨(R Z511 u76 76),Z1503,(R u101 Z2313 101),Z3209⟩,⟨Z897,Z1646,Z2409,Z3641⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4011,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1128,(R u101 Z1932 101),Z2700⟩,⟨⟨(R (R Z379 u16 16) u136 136),(R Z4105 u100 100),(R (R Z379 u16 16) u136 136),(R (R Z379 u16 16) u136 136)⟩,Z1328,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2943 121)⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),Z1527,Z2344,Z3319⟩,⟨Z946,Z1712,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3747⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4033,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1170 85),(R u37 Z1972 37),(R u120 Z2795 120)⟩,⟨⟨(R u65 Z440 65),Z4126,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R u91 Z1390 91) u123 123),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3101 u123 123) u128 128)⟩,⟨Z700,Z1547,Z2367,Z3447⟩,⟨Z1001,Z1782,(R u121 (R u114 Z2516 114) 121),Z3868⟩⟩,⟨⟨⟨(R u12 Z149 12),(R Z4067 u100 100),(R u12 Z149 12),(R u12 Z149 12)⟩,(R u120 Z1217 120),Z2024,(R u120 Z2842 120)⟩,⟨⟨(R u12 Z474 12),Z4153,(R u12 Z474 12),(R u12 Z474 12)⟩,(R u21 Z1449 21),Z2255,Z3155⟩,⟨(R (R (R u15 Z747 15) u16 16) u143 143),Z1588,Z2385,Z3524⟩,⟨Z1039,Z1834,Z2606,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3981,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1081 21),(R u101 Z1896 101),Z2657⟩,⟨⟨Z292,Z4091,Z292,Z292⟩,(R u121 (R u91 Z1277 91) 121),(R u121 Z2093 121),(R u57 Z2926 57)⟩,⟨(R u15 (R u12 Z517 12) 15),Z1511,(R u101 Z2322 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z921,(R Z1656 u128 128),Z2416,Z3651⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4019,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1132 21),(R u101 Z1937 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z402,(R Z4111 u100 100),Z402,Z402⟩,Z1337,Z2156,(R u121 (R u114 Z2974 114) 121)⟩,⟨Z650,Z1533,Z2348,Z3325⟩,⟨Z968,(R Z1737 u50 50),Z2470,Z3769⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4038 u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1187,(R u101 Z1995 101),Z2799⟩,⟨⟨(R u65 Z447 65),Z4131,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u91 Z1421 91),Z2201,(R u57 Z3106 57)⟩,⟨Z709,(R u15 Z1556 15),Z2371,Z3493⟩,⟨(R (R Z1013 u28 28) u148 148),Z1808,(R u114 Z2579 114),Z3898⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4072,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u120 Z1221 120),(R Z2035 u56 56),Z2852⟩,⟨⟨Z484,Z4159,Z484,Z484⟩,(R u21 Z1461 21),(R (R Z2274 u76 76) u100 100),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z818,Z1606,(R u15 Z2389 15),Z3547⟩,⟨(R u21 Z1046 21),(R (R Z1843 u44 44) u164 164),(R (R Z2616 u59 59) u179 179),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3990,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1104 85),Z1905,(R u114 Z2677 114)⟩,⟨⟨Z300,Z4097,Z300,Z300⟩,Z1305,(R u121 Z2106 121),(R u121 Z2931 121)⟩,⟨(R u91 Z554 91),Z1515,Z2332,Z3257⟩,⟨(R u114 Z925 114),(R u37 (R u1 Z1666 1) 37),(R Z2432 u79 79),Z3666⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4023,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1144 21),Z1957,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z406,Z4115,Z406,Z406⟩,(R u91 Z1369 91),Z2166,(R u121 Z2978 121)⟩,⟨(R (R Z666 u69 69) u79 79),Z1539,Z2354,Z3385⟩,⟨Z972,(R u114 Z1758 114),(R Z2482 u128 128),Z3817⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4043,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1194,(R u101 Z1999 101),Z2826⟩,⟨⟨(R u12 Z460 12),Z4136,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u91 Z1427 91),Z2214,(R u57 Z3118 57)⟩,⟨Z719,(R u15 Z1563 15),Z2375,Z3501⟩,⟨Z1017,(R Z1814 u100 100),(R u114 Z2588 114),Z3904⟩⟩,⟨⟨⟨Z160,Z4077,Z160,Z160⟩,Z1225,(R u120 Z2051 120),(R u120 Z2891 120)⟩,⟨⟨Z502,Z4166,Z502,Z502⟩,(R u85 Z1482 85),(R u37 Z2281 37),Z3192⟩,⟨(R (R Z825 u76 76) u79 79),(R (R (R Z1630 u16 16) u64 64) u160 160),Z2394,Z3598⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1876 37),Z2626,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3999,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1109 85),(R u37 Z1910 37),(R u120 (R u114 Z2684 114) 120)⟩,⟨⟨Z336,Z4101,Z336,Z336⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2135,(R u121 Z2939 121)⟩,⟨(R (R (R (R u12 Z586 12) u16 16) u28 28) u140 140),Z1519,Z2340,(R (R Z3262 u123 123) u128 128)⟩,⟨(R u114 Z929 114),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3694⟩⟩,⟨⟨⟨Z88,Z4028,Z88,Z88⟩,(R u85 Z1159 85),(R u37 Z1961 37),(R u120 (R u114 Z2791 114) 120)⟩,⟨⟨(R u1 Z420 1),Z4121,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u91 Z1378 91),Z2170,(R u121 Z2982 121)⟩,⟨Z688,Z1543,Z2361,Z3415⟩,⟨(R Z985 u81 81),Z1771,(R Z2486 u128 128),Z3824⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4048,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1206 u56 56),Z2016,(R u120 Z2838 120)⟩,⟨⟨(R u12 Z470 12),Z4148,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1435,(R Z2221 u123 123),(R u121 Z3138 121)⟩,⟨Z723,(R u91 Z1580 91),Z2380,Z3517⟩,⟨Z1029,Z1824,(R u114 Z2592 114),Z3908⟩⟩,⟨⟨⟨Z179,Z4081,Z179,Z179⟩,Z1235,(R Z2059 u100 100),(R (R u120 Z2907 120) u128 128)⟩,⟨(R Z506 u76 76),(R u85 Z1493 85),(R u101 Z2304 101),(R Z3205 u128 128)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1635,(R u15 Z2400 15),Z3613⟩,⟨(R u85 Z1066 85),(R u37 Z1885 37),(R Z2641 u123 123),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3958,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1078 21),(R u101 Z1892 101),Z2647⟩,⟨⟨Z287,Z4086,Z287,Z287⟩,(R u121 Z1268 121),(R u57 Z2076 57),(R u57 Z2923 57)⟩,⟨Z512,Z1504,(R u101 Z2316 101),(R Z3210 u128 128)⟩,⟨(R Z906 u50 50),Z1653,Z2411,Z3645⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4013,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1129,(R u101 Z1933 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z394,(R Z4107 u100 100),Z394,Z394⟩,Z1331,Z2145,(R u121 Z2944 121)⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),Z1529,Z2345,Z3321⟩,⟨(R Z957 u27 27),Z1723,Z2462,Z3749⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4035,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1171 85),(R u101 Z1985 101),(R u114 Z2796 114)⟩,⟨⟨(R u65 Z441 65),Z4127,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R u91 Z1391 91) u123 123),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3102 u123 123)⟩,⟨Z702,Z1550,Z2368,Z3488⟩,⟨Z1008,Z1785,(R u114 Z2570 114),Z3871⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4068,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u120 Z1218 120),Z2026,Z2849⟩,⟨⟨(R u12 Z475 12),Z4156,(R u12 Z475 12),(R u12 Z475 12)⟩,(R u21 Z1452 21),Z2261,Z3158⟩,⟨(R (R (R u15 Z748 15) u16 16) u143 143),(R u91 Z1592 91),(R u15 Z2386 15),Z3525⟩,⟨Z1040,Z1837,Z2610,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3983,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1083 21),(R u101 Z1898 101),Z2667⟩,⟨⟨Z293,Z4092,Z293,Z293⟩,(R u121 Z1280 121),(R u121 Z2096 121),(R u57 Z2927 57)⟩,⟨(R u15 (R u12 Z519 12) 15),Z1512,Z2325,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u114 Z922 114),(R Z1657 u128 128),Z2420,Z3661⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4020,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1133 21),(R u101 Z1938 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z403,(R Z4112 u100 100),Z403,Z403⟩,Z1338,Z2161,(R u121 Z2975 121)⟩,⟨Z651,Z1536,Z2349,Z3327⟩,⟨Z969,(R u114 Z1755 114),Z2472,Z3810⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4039,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1188,(R u101 Z1996 101),Z2806⟩,⟨⟨(R u65 Z450 65),Z4132,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u91 Z1422 91),Z2203,(R u57 Z3111 57)⟩,⟨Z713,Z1557,Z2372,Z3495⟩,⟨(R (R Z1014 u28 28) u148 148),Z1809,(R u114 Z2582 114),Z3900⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4073,(R u12 Z156 12),(R u12 Z156 12)⟩,Z1222,(R u120 Z2045 120),Z2858⟩,⟨⟨Z491,Z4160,Z491,Z491⟩,(R Z1470 u157 157),(R (R Z2275 u76 76) u100 100),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z819,Z1608,Z2390,Z3557⟩,⟨(R u21 Z1048 21),(R (R Z1844 u44 44) u164 164),(R (R Z2618 u59 59) u179 179),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3993 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1106 85),(R u37 Z1906 37),(R u120 Z2678 120)⟩,⟨⟨(R Z323 u5 5),Z4098,(R Z323 u5 5),(R Z323 u5 5)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z2109 121),(R u121 Z2932 121)⟩,⟨(R u91 Z558 91),Z1516,Z2333,(R (R Z3258 u123 123) u128 128)⟩,⟨Z926,(R u37 (R u1 Z1672 1) 37),(R Z2434 u79 79),Z3668⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4024,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1156 85),Z1958,Z2753⟩,⟨⟨(R u1 Z408 1),Z4117,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u91 Z1372 91),Z2167,(R u121 Z2979 121)⟩,⟨(R (R Z668 u69 69) u79 79),Z1540,Z2356,Z3388⟩,⟨(R u91 Z979 91),(R Z1760 u100 100),Z2483,Z3820⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4044,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1196,(R u101 Z2000 101),(R Z2829 u56 56)⟩,⟨⟨(R u12 Z462 12),Z4138,(R u12 Z462 12),(R u12 Z462 12)⟩,(R u91 Z1429 91),(R Z2217 u123 123),Z3129⟩,⟨Z720,(R u15 Z1569 15),Z2377,Z3503⟩,⟨Z1019,(R Z1815 u100 100),(R u114 Z2589 114),Z3905⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4078,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u120 Z1226 120),Z2052,(R u120 Z2892 120)⟩,⟨⟨Z503,Z4167,Z503,Z503⟩,(R u85 Z1487 85),(R u37 Z2284 37),Z3193⟩,⟨(R (R Z826 u76 76) u79 79),(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),(R u15 Z2395 15),Z3602⟩,⟨(R u85 Z1060 85),(R u37 Z1878 37),Z2630,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4003,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1110 85),(R u37 Z1911 37),(R u120 (R u114 Z2686 114) 120)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4102,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1319,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2940 121)⟩,⟨(R (R (R (R u12 Z587 12) u16 16) u44 44) u140 140),Z1520,Z2341,(R Z3263 u123 123)⟩,⟨(R Z930 u81 81),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2457 u16 16) u44 44) u176 176),Z3703⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4029,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1166 85),(R u37 Z1962 37),(R u120 (R u114 Z2792 114) 120)⟩,⟨⟨(R u1 Z421 1),Z4122,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u91 Z1379 91),Z2188,Z3052⟩,⟨(R (R Z694 u16 16) u142 142),Z1544,Z2362,Z3417⟩,⟨Z989,Z1773,(R Z2487 u128 128),Z3825⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4049,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1213,Z2018,(R u120 Z2839 120)⟩,⟨⟨(R u12 Z471 12),Z4149,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1438,(R Z2222 u123 123),(R u121 Z3143 121)⟩,⟨(R u15 Z743 15),Z1583,Z2381,Z3519⟩,⟨Z1036,Z1825,(R u114 Z2593 114),Z3909⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4082,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R u57 Z1242 57),Z2064,(R u120 Z2908 120)⟩,⟨(R Z507 u76 76),Z1496,(R u101 Z2307 101),(R Z3206 u128 128)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1637,(R u15 Z2401 15),Z3632⟩,⟨(R u85 Z1068 85),(R u37 (R Z1888 u5 5) 37),(R Z2642 u123 123),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3959,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1079 21),(R u101 Z1894 101),Z2655⟩,⟨⟨Z288,Z4089,Z288,Z288⟩,(R u121 Z1271 121),(R u57 Z2080 57),(R u57 Z2924 57)⟩,⟨(R u15 (R u12 Z513 12) 15),Z1507,(R u101 Z2317 101),Z3211⟩,⟨(R Z908 u50 50),(R Z1654 u128 128),Z2413,Z3647⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4015,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1130 21),(R u101 Z1934 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z400,(R Z4108 u100 100),Z400,Z400⟩,Z1335,Z2152,(R (R u121 Z2945 121) u123 123)⟩,⟨Z618,Z1530,Z2346,Z3322⟩,⟨(R Z962 u27 27),Z1727,Z2465,Z3756⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4036,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1180,(R u101 Z1986 101),(R u114 Z2797 114)⟩,⟨⟨(R u65 Z443 65),Z4128,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R u91 Z1392 91) u123 123),Z2198,(R (R Z3103 u123 123) u128 128)⟩,⟨Z705,Z1551,Z2369,Z3489⟩,⟨(R (R Z1010 u28 28) u148 148),Z1788,(R u114 Z2573 114),Z3872⟩⟩,⟨⟨⟨Z151,Z4069,Z151,Z151⟩,Z1219,Z2029,Z2850⟩,⟨⟨Z478,Z4157,Z478,Z478⟩,(R u21 Z1455 21),(R (R Z2271 u76 76) u100 100),Z3178⟩,⟨(R (R (R u15 Z749 15) u16 16) u143 143),(R u91 Z1597 91),Z2387,Z3545⟩,⟨Z1041,(R (R Z1839 u44 44) u164 164),Z2613,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3987,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1085 21),(R u101 Z1901 101),(R u120 (R u114 Z2674 114) 120)⟩,⟨⟨(R Z296 u69 69),Z4093,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1288,(R u121 Z2100 121),(R u57 Z2928 57)⟩,⟨(R u12 Z521 12),Z1513,Z2329,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z923,(R Z1658 u128 128),Z2425,Z3663⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4021,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1140 21),(R u101 Z1939 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z404,(R Z4113 u100 100),Z404,Z404⟩,Z1339,Z2164,(R u121 Z2976 121)⟩,⟨Z654,Z1537,Z2351,Z3328⟩,⟨(R u91 Z970 91),Z1756,Z2474,Z3813⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4040,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1190,(R u101 Z1997 101),Z2823⟩,⟨⟨Z455,Z4134,Z455,Z455⟩,(R u91 Z1424 91),Z2205,(R u57 Z3112 57)⟩,⟨Z714,(R u15 Z1561 15),Z2373,Z3496⟩,⟨(R (R Z1015 u28 28) u148 148),Z1811,(R u114 Z2583 114),Z3901⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4074,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u120 Z1223 120),Z2046,(R u120 Z2888 120)⟩,⟨⟨Z492,Z4161,Z492,Z492⟩,(R u85 Z1475 85),Z2276,(R (R Z3183 u58 58) u190 190)⟩,⟨Z823,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u15 Z2391 15),Z3559⟩,⟨(R u21 Z1052 21),(R u37 Z1873 37),(R (R Z2619 u59 59) u179 179),Z3944⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3995,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1107 85),(R u37 Z1907 37),(R u120 Z2680 120)⟩,⟨⟨Z332,Z4099,Z332,Z332⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2112,(R u121 Z2933 121)⟩,⟨(R (R Z560 u76 76) u79 79),Z1517,Z2335,(R (R Z3259 u123 123) u128 128)⟩,⟨(R u114 Z927 114),(R u37 (R u1 Z1677 1) 37),Z2435,Z3670⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4025,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1157 85),(R u37 Z1959 37),(R (R Z2776 u50 50) u56 56)⟩,⟨⟨(R u1 Z411 1),Z4118,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u91 Z1373 91),Z2168,(R u121 (R u114 Z2980 114) 121)⟩,⟨(R (R Z670 u69 69) u79 79),Z1541,Z2358,Z3390⟩,⟨(R u91 Z980 91),Z1765,(R Z2484 u128 128),Z3821⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4045,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1199,Z2009,(R Z2830 u56 56)⟩,⟨⟨(R u12 Z463 12),Z4139,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1431,(R Z2219 u123 123),(R u121 Z3132 121)⟩,⟨Z721,(R u15 Z1573 15),Z2378,Z3505⟩,⟨Z1022,Z1821,(R u114 Z2590 114),(R Z3906 u100 100)⟩⟩,⟨⟨⟨Z164,(R Z4079 u100 100),Z164,Z164⟩,(R u120 Z1227 120),(R u120 Z2053 120),(R u120 Z2904 120)⟩,⟨Z504,(R u85 Z1488 85),(R u37 Z2287 37),Z3194⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),(R u15 Z2398 15),Z3608⟩,⟨(R u85 Z1062 85),(R u37 Z1879 37),Z2636,(R Z3949 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4005,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1111 85),(R u37 Z1913 37),(R u114 Z2688 114)⟩,⟨⟨Z353,(R Z4103 u100 100),Z353,Z353⟩,Z1325,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2941 121)⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),Z1521,Z2342,Z3317⟩,⟨Z936,(R u101 (R u65 Z1703 65) 101),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3742⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4031,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1167 85),(R u37 Z1969 37),(R u120 Z2793 120)⟩,⟨⟨(R u65 Z434 65),Z4123,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u91 Z1384 91),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3099 u123 123) u128 128)⟩,⟨(R (R Z697 u16 16) u142 142),Z1545,Z2365,Z3418⟩,⟨Z992,Z1774,Z2488,Z3854⟩⟩,⟨⟨⟨Z141,Z4065,Z141,Z141⟩,(R u120 Z1215 120),Z2020,(R u120 Z2840 120)⟩,⟨⟨(R u12 Z472 12),Z4151,(R u12 Z472 12),(R u12 Z472 12)⟩,(R Z1446 u76 76),Z2250,(R u121 Z3144 121)⟩,⟨(R (R (R u15 Z745 15) u16 16) u143 143),(R u91 Z1584 91),Z2382,Z3521⟩,⟨Z1037,Z1828,Z2594,Z3911⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4083,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u57 Z1245 57),(R u57 Z2067 57),(R (R u120 Z2909 120) u128 128)⟩,⟨(R Z508 u76 76),Z1500,(R u101 Z2310 101),(R Z3207 u128 128)⟩,⟨Z883,Z1640,(R u15 Z2402 15),Z3635⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1889 101),(R Z2644 u123 123),Z3954⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
