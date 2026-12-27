import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2739529 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1335326) (lf 57349) (lf 57349)) (lf 385069) (lf 6510223377) (lf 17249018089)) (node (node (lf 79791760533807327459983364) (lf 2031683) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 170428463464486) (lf 68725987057741) (lf 3449251)) (node (lf 10268876933) (lf 21475344444) (lf 123709890896033) (lf 3178821)) (node (lf 121506840682651) (lf 128107132035271) (lf 1941613) (lf 3449251))) (node (node (node (lf 1409359877) (lf 548899) (lf 1409359877) (lf 1409359877)) (lf 11879686285) (lf 1728659) (lf 68726792364093)) (node (node (lf 112710479126669) (lf 125358687682646) (lf 112710479126669) (lf 112710479126669)) (lf 12685107379) (lf 123709890863261) (lf 3490073)) (node (lf 5838675991) (lf 11953832472922519257092) (lf 1603340847750594596) (lf 3293515)) (node (lf 10551960982613777399822) (lf 1695939) (lf 1957999) (lf 3539327))) (node (node (node (lf 13221798021) (lf 1925283) (lf 13221798021) (lf 13221798021)) (lf 11879702671) (lf 52232641372183) (lf 69827243663423)) (node (node (lf 7674638247921714299016) (lf 15772450916) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094009373) (lf 69825498701855) (lf 3457321)) (node (lf 1261021641035644936) (lf 47833655336967) (lf 1612349146651181126) (lf 3473761)) (node (lf 1859747) (lf 15906611405) (lf 202317522370640) (lf 10200834072))) (node (node (node (lf 13355835527) (lf 16644472884) (lf 13355835527) (lf 13355835527)) (lf 12148170899) (lf 6241869907) (lf 141304359002337)) (node (node (lf 15944596496403) (lf 17047683198) (lf 15944596496403) (lf 15944596496403)) (lf 1135011022429847708) (lf 1144037465621479630) (lf 3359031)) (node (lf 50029725442067) (lf 7896134315035445444742) (lf 9076870067985174806694) (lf 3309933)) (node (lf 1368103) (lf 16040714439) (lf 2023603) (lf 10469269532)))) (node (node (node (node (lf 9518817198302440767492) (lf 13422362654) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1532077) (lf 123709085556937) (lf 8389615707)) (node (node (lf 84122371432581) (lf 17046683715) (lf 84122371432581) (lf 84122371432581)) (lf 1396149972701069334) (lf 12839366271999406604316) (lf 3383707)) (node (lf 12147990677) (lf 1597507) (lf 1013431976714698912) (lf 3227975)) (node (lf 6936696433977169445004) (lf 1044949476249747652) (lf 8389501005) (lf 3391869))) (node (node (node (lf 2483200005) (lf 13422362659) (lf 2483200005) (lf 2483200005)) (lf 15906218149) (lf 14832787653) (lf 1711436585126035516)) (node (node (lf 918828892453707908) (lf 16644751446) (lf 918828892453707908) (lf 918828892453707908)) (lf 16845889723) (lf 16980353181) (lf 3440925)) (node (lf 2080563207) (lf 15369576645) (lf 130307766132963) (lf 3408215)) (node (lf 123705863938193) (lf 1679437) (lf 8523735119) (lf 98965710602256))) (node (node (node (lf 2617319431) (lf 16912769148) (lf 2617319431) (lf 2617319431)) (lf 16040452263) (lf 1540282755446259734) (lf 1720444884026638398)) (node (node (lf 1812111379) (lf 15435915366) (lf 1812111379) (lf 1812111379)) (lf 68723570810925) (lf 69825364418639) (lf 3195179)) (node (lf 153933305790472) (lf 98530627489893313900199942) (lf 13208364209366475784230) (lf 3375461)) (node (lf 3557072901) (lf 6376005711) (lf 24696963152) (lf 13087473688))) (node (node (node (lf 7305658333200028598407) (lf 13423370312) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1387141674136125476) (lf 14832853203) (lf 141304291885280)) (node (lf 29139004497941) (lf 8523341883) (lf 1585320401457348688) (lf 3506487)) (node (lf 102265051635858) (lf 40136939708425) (lf 136904835899593) (lf 3342703)) (node (lf 843815) (lf 16040714383) (lf 1859795) (lf 13087506460)))) (node (node (node (node (lf 1597573) (lf 15435874334) (lf 1597573) (lf 1597573)) (lf 1925295) (lf 1008921229322191048) (lf 17114833147)) (node (node (lf 684626317392527492) (lf 125357748158536) (lf 684626317392527492) (lf 684626317392527492)) (lf 2031768) (lf 123709890977949) (lf 3490065)) (node (lf 17044108140563) (lf 811075) (lf 1859683) (lf 3424585)) (node (lf 8117414155484147122316) (lf 1044949476249747592) (lf 110016824868412175078228012) (lf 3506557))) (node (node (node (lf 10000343173) (lf 15033172003) (lf 10000343173) (lf 10000343173)) (lf 1433647) (lf 14765670596) (lf 141304224522429)) (node (node (lf 9961593105864873598982) (lf 126458870415456) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 4094124085) (lf 53332690034775) (lf 3490079)) (node (lf 118207768879251) (lf 13758931077) (lf 130307497435301) (lf 3539287)) (node (lf 1335331) (lf 5167947789) (lf 110621361574202983892762670) (lf 123154966773776))) (node (node (node (lf 4764917767) (lf 13087703092) (lf 4764917767) (lf 4764917767)) (lf 11879678096) (lf 1108007568553951430) (lf 140204578824415)) (node (node (lf 12013707411) (lf 139653412798566) (lf 12013707411) (lf 12013707411)) (lf 139100906021045) (lf 123710025195735) (lf 3326251)) (node (lf 10268893321) (lf 113812943986823) (lf 128108608413863) (lf 3506533)) (node (lf 55528894275589) (lf 5302181903) (lf 1007667) (lf 125354526933016))) (node (node (node (lf 4899020807) (lf 15033983072) (lf 4899020807) (lf 4899020807)) (lf 1387141674136010772) (lf 14967070875) (lf 3187075)) (node (lf 10182836931262867980292) (lf 8523341871) (lf 193520556802128) (lf 3350935)) (node (lf 119859250946194) (lf 12101424440460528091144) (lf 893035) (lf 3457393)) (node (lf 127005338427527) (lf 5436465225) (lf 17114800375) (lf 125354795368476)))) (node (node (node (node (lf 1335443) (lf 16912449566) (lf 1335443) (lf 1335443)) (lf 4094009381) (lf 6107619411) (lf 17114816699)) (node (node (lf 24740957921293) (lf 16644636744) (lf 24740957921293) (lf 24740957921293)) (lf 4094124083) (lf 15101305037) (lf 3375385)) (node (lf 2080579607) (lf 1859779) (lf 1876069) (lf 3162443)) (node (lf 52231030431771) (lf 12175328519692063703106) (lf 139104127393965) (lf 3408255))) (node (node (node (lf 11074117765) (lf 15435874339) (lf 11074117765) (lf 11074117765)) (lf 4228243471) (lf 14765555860) (lf 1153060609606779068)) (node (node (lf 1225023080250851336) (lf 138553498501216) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 68723570860061) (lf 69825498701911) (lf 3309861)) (node (lf 117657945956486) (lf 1630279) (lf 1062975421309026468) (lf 3318163)) (node (lf 811043) (lf 15906513101) (lf 140203773255855) (lf 138548129792016))) (node (node (node (lf 11208302727) (lf 125356405981236) (lf 11208302727) (lf 11208302727)) (lf 3557187603) (lf 1108007568553853078) (lf 9445881521099197104318)) (node (node (lf 12013756563) (lf 16913358972) (lf 12013756563) (lf 12013756563)) (lf 139100905971869) (lf 140202833862863) (lf 3424565)) (node (lf 1269787) (lf 127008023109831) (lf 9076870068535266394278) (lf 3424615)) (node (lf 125906229436549) (lf 14027448519) (lf 1666398938913718322) (lf 16644243480))) (node (node (node (lf 1677860873) (lf 15436636262) (lf 1677860873) (lf 1677860873)) (lf 12685058197) (lf 1810525) (lf 3293443)) (node (lf 10537312403) (lf 8523341855) (lf 141302345490641) (lf 3473729)) (node (lf 10478164998020038606868) (lf 1477224663142137864) (lf 1941739) (lf 3359091)) (node (lf 19864535076) (lf 6510223437) (lf 17114783959) (lf 16644276252))))) (node (node (node (node (node (lf 548869) (lf 12080021534) (lf 548869) (lf 548869)) (lf 10994736881380318609442) (lf 123709085573321) (lf 140754200477928)) (node (node (lf 84122371432583) (lf 2031811) (lf 84122371432583) (lf 84122371432583)) (lf 170428463464470) (lf 53332555702301) (lf 3482023)) (node (lf 12147957909) (lf 21475344444) (lf 141302345474209) (lf 3227973)) (node (lf 121508719730843) (lf 114912455614601) (lf 8389501029) (lf 3187075))) (node (node (node (lf 2483101701) (lf 1597475) (lf 2483101701) (lf 2483101701)) (lf 15906250925) (lf 14698602707) (lf 1711436586065690716)) (node (node (lf 112710479093893) (lf 126458199326806) (lf 112710479093893) (lf 112710479093893)) (lf 12685107355) (lf 139103322218653) (lf 3522841)) (node (lf 2080563219) (lf 11953940561512599404548) (lf 13134568224772871192612) (lf 3342667)) (node (lf 10551960982613777367054) (lf 1794255) (lf 8523735143) (lf 83572547584016))) (node (node (node (lf 7231862348606289805445) (lf 2031651) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040468655) (lf 1540282755446358086) (lf 1720444884832075870)) (node (node (lf 7674638256168252850312) (lf 16644866148) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8389107757) (lf 69825364451415) (lf 3506473)) (node (lf 1261021641035644936) (lf 56629748359175) (lf 1612349146651181094) (lf 3490145)) (node (lf 1351717) (lf 14832738445) (lf 24696963180) (lf 10939990040))) (node (node (node (lf 11208417415) (lf 138550545711156) (lf 11208417415) (lf 11208417415)) (lf 837768498751226002) (lf 6241869851) (lf 141304358969569)) (node (node (lf 29138736029715) (lf 139654889193596) (lf 29138736029715) (lf 29138736029715)) (lf 1564735) (lf 1144036915530088654) (lf 3408183)) (node (lf 10404369013426501156891) (lf 8486430125394151096454) (lf 136904835916005) (lf 3342701)) (node (lf 385063) (lf 13893165199) (lf 2056419) (lf 10940022812)))) (node (node (node (node (lf 1106053) (lf 14362001438) (lf 1106053) (lf 1106053)) (lf 1925293) (lf 114912724066449) (lf 8389615675)) (node (node (lf 110510650499205) (lf 17047249022) (lf 110510650499205) (lf 110510650499205)) (lf 16711590041) (lf 12839492372788972978204) (lf 3326217)) (node (lf 12147925125) (lf 565315) (lf 1153045214564941984) (lf 3342663)) (node (lf 8117288054694580748428) (lf 936859236700815496) (lf 8389500973) (lf 3416479))) (node (node (node (lf 4630683653) (lf 13423108168) (lf 4630683653) (lf 4630683653)) (lf 15906349229) (lf 14832787605) (lf 141304224768237)) (node (node (lf 1171471) (lf 138552827412566) (lf 1171471) (lf 1171471)) (lf 12550824091) (lf 139103053652125) (lf 3490077)) (node (lf 47830836371463) (lf 13490495621) (lf 125909316706469) (lf 3424599)) (node (lf 123705863905425) (lf 6241787981) (lf 8523735087) (lf 9664225296))) (node (node (node (lf 4764803079) (lf 17046683683) (lf 4764803079) (lf 4764803079)) (lf 16040583343) (lf 12617996332616565440534) (lf 141304358985967)) (node (node (lf 82814444134824463330082835) (lf 15772467302) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 68723570810909) (lf 52232641437727) (lf 3244331)) (node (lf 153933305774088) (lf 98531217785703672605851654) (lf 131407277777123) (lf 3391845)) (node (lf 6778429477) (lf 7449747535) (lf 24696946768) (lf 109961363914776))) (node (node (node (lf 1122313) (lf 14362001475) (lf 1122313) (lf 1122313)) (lf 1387141674136125460) (lf 16846135515) (lf 141304291852512)) (node (lf 29138736029701) (lf 516143) (lf 193520556818524) (lf 3522871)) (node (lf 119857237680274) (lf 44535120453641) (lf 136355080093924) (lf 3375473)) (node (lf 6912532487) (lf 8781650092566125265038) (lf 1859763) (lf 109961632350236)))) (node (node (node (node (lf 1204359) (lf 876574) (lf 1204359) (lf 1204359)) (lf 1532067) (lf 941365585509941392) (lf 16980599003)) (node (node (lf 900799099506311300) (lf 126457259802696) (lf 900799099506311300) (lf 900799099506311300)) (lf 16644472984) (lf 16980353243) (lf 3490067)) (node (lf 1677910035) (lf 1614019) (lf 6913040483) (lf 3457353)) (node (lf 8117414157133615890572) (lf 1044949476249731208) (lf 139104127590605) (lf 3539325))) (node (node (node (lf 11074084997) (lf 15033720928) (lf 11074084997) (lf 11074084997)) (lf 4228243495) (lf 14765670548) (lf 139104127525053)) (node (node (lf 96216999387271) (lf 15033262176) (lf 96216999387271) (lf 96216999387271)) (lf 4094124061) (lf 69825498701915) (lf 3522847)) (node (lf 118207768879239) (lf 125907840311429) (lf 1062977070778040516) (lf 3359067)) (node (lf 303139) (lf 7315628109) (lf 140203773452495) (lf 125353990062096))) (node (node (node (lf 4765048839) (lf 109963242962996) (lf 4765048839) (lf 4765048839)) (lf 1466419) (lf 999917328870719638) (lf 9445881521099734106334)) (node (node (lf 14161191059) (lf 2031723) (lf 14161191059) (lf 14161191059)) (lf 139100906021021) (lf 140202833862875) (lf 3457327)) (node (lf 10805780629) (lf 127008023060679) (lf 127008828350631) (lf 3539301)) (node (lf 88255274414894044026257412) (lf 7449862223) (lf 811091) (lf 126454038577176))) (node (node (node (lf 1677795333) (lf 15301640259) (lf 1677795333) (lf 1677795333)) (lf 12685058227) (lf 14698569883) (lf 3227907)) (node (lf 86321931657363) (lf 8523341855) (lf 123710025212113) (lf 3375425)) (node (lf 1286173) (lf 12101424440460528091144) (lf 909419) (lf 3482023)) (node (lf 95668720124038) (lf 6510223439) (lf 16712130791) (lf 126454307012636)))) (node (node (node (node (lf 1597587) (lf 17046683678) (lf 1597587) (lf 1597587)) (lf 7315234853) (lf 5839151123) (lf 16846119099)) (node (node (lf 42333143965709) (lf 138551887888456) (lf 42333143965709) (lf 42333143965709)) (lf 8254906427) (lf 16980386013) (lf 3408153)) (node (lf 47830836387863) (lf 1613893) (lf 55531981545509) (lf 3195211)) (node (lf 52228882882575) (lf 1695949) (lf 1135037413930598604) (lf 3441023))) (node (node (node (lf 13221601413) (lf 15436374118) (lf 13221601413) (lf 13221601413)) (lf 7449600047) (lf 1761367) (lf 1139548160517701820)) (node (node (lf 1225023080250834952) (lf 139653010145376) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 4094074925) (lf 53332690001951) (lf 3375401)) (node (lf 117657878806662) (lf 47834058006599) (lf 1062977070777794724) (lf 3375457)) (node (lf 1351843) (lf 14832738501) (lf 1144045712696983726) (lf 139647641436176))) (node (node (node (lf 13355786375) (lf 126455917625396) (lf 13355786375) (lf 13355786375)) (lf 483379) (lf 9076798001593970114710) (lf 9445881518900173848766)) (node (node (lf 14161240211) (lf 17046683755) (lf 14161240211) (lf 14161240211)) (lf 139100905906333) (lf 140202699612375) (lf 3473717)) (node (lf 17044376608787) (lf 118211393151111) (lf 8781695141208057757862) (lf 3457383)) (node (lf 810742502000967812) (lf 14966989007) (lf 2056439) (lf 138548666662936))) (node (node (node (lf 40133852274697) (lf 876611) (lf 40133852274697) (lf 40133852274697)) (lf 12148056213) (lf 68725987057755) (lf 3326211)) (node (lf 12147925139) (lf 12819316910) (lf 123710025113761) (lf 3506497)) (node (lf 10478164998020038606860) (lf 114912455614661) (lf 1958123) (lf 3391859)) (node (lf 162730271342600) (lf 6510223433) (lf 16577781975) (lf 138548935098396))))) (node (node (node (node (node (lf 548871) (lf 548894) (lf 548871) (lf 548871)) (lf 1433773) (lf 114912858284177) (lf 2056315)) (node (node (lf 110510650499207) (lf 16912449603) (lf 110510650499207) (lf 110510650499207)) (lf 170427658059798) (lf 68725987057693) (lf 3514795)) (node (lf 99516339626117) (lf 2621502) (lf 141302345375905) (lf 3293509)) (node (lf 103914654638229) (lf 114912455598217) (lf 7315693645) (lf 3219847))) (node (node (node (lf 4630585349) (lf 1335363) (lf 4630585349) (lf 4630585349)) (lf 12684992677) (lf 14430134419) (lf 1711436586065690684)) (node (node (lf 918820095555379332) (lf 14362173526) (lf 918820095555379332) (lf 918820095555379332)) (lf 12819325107) (lf 16980353229) (lf 3277083)) (node (lf 47830836371475) (lf 13758963909) (lf 1603336999258325028) (lf 3359055)) (node (lf 88521223381137) (lf 1794243) (lf 7449927759) (lf 85771570872336))) (node (node (node (lf 1105927) (lf 2031779) (lf 1105927) (lf 1105927)) (lf 12819226791) (lf 1540282755446358038) (lf 1720444884832075838)) (node (node (lf 7674638256168252833928) (lf 138553766936676) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8389107741) (lf 52232909938719) (lf 3522857)) (node (lf 153933305790484) (lf 56630687948871) (lf 1612345298024710182) (lf 3514795)) (node (lf 3557138469) (lf 15906480269) (lf 202317522370640) (lf 98966247473176))) (node (node (node (lf 13355901063) (lf 139650057355316) (lf 13355901063) (lf 13355901063)) (lf 1482805) (lf 104576584825608357357961242) (lf 141304224751841)) (node (lf 29139004465171) (lf 516155) (lf 1843297) (lf 3424567)) (node (lf 10404369013426366930962) (lf 8486466157489704943750) (lf 128108608659657) (lf 3211631)) (node (lf 6912598055) (lf 16040845519) (lf 2056403) (lf 98966515908636)))) (node (node (node (node (lf 1204357) (lf 15033171998) (lf 1204357) (lf 1204357)) (lf 1433763) (lf 123709085556881) (lf 8523833435)) (node (node (lf 110511187370117) (lf 117661166649416) (lf 110511187370117) (lf 110511187370117)) (lf 1474712) (lf 15101305051) (lf 3178765)) (node (lf 6641530511650192507012) (lf 581699) (lf 1153045214564843680) (lf 3375433)) (node (lf 8117414157133615939732) (lf 8560226109437932765320) (lf 68726792429645) (lf 3441021))) (node (node (node (lf 4630814725) (lf 14362001443) (lf 4630814725) (lf 4630814725)) (lf 15906218125) (lf 14161584277) (lf 141304224768221)) (node (node (lf 43433863667727) (lf 139652339056726) (lf 43433863667727) (lf 43433863667727)) (lf 16845856923) (lf 9298167940976811278492) (lf 3522845)) (node (lf 5838725143) (lf 125907571875973) (lf 130307766132933) (lf 3473751)) (node (lf 88521156264080) (lf 6241755205) (lf 69826438291535) (lf 109960827043856))) (node (node (node (lf 1543626759) (lf 17046986878) (lf 1543626759) (lf 1543626759)) (lf 11879694508) (lf 122609976533143) (lf 141304358953199)) (node (node (lf 10134659219) (lf 16644882534) (lf 10134659219) (lf 10134659219)) (lf 68723570745373) (lf 69825364418591) (lf 3260715)) (node (lf 10268893333) (lf 118211393167559) (lf 128108608643271) (lf 3424613)) (node (lf 6778298373) (lf 5436465167) (lf 1007715) (lf 117657945423896))) (node (node (node (lf 1677795335) (lf 14362894422) (lf 1677795335) (lf 1677795335)) (lf 1387137825643986964) (lf 14832853147) (lf 141304157634784)) (node (lf 29139004465157) (lf 516127) (lf 1585320401457348688) (lf 3359035)) (node (lf 119859250954395) (lf 44535120437257) (lf 128108541542600) (lf 3408241)) (node (lf 6912598055) (lf 1712209) (lf 1728691) (lf 117658213859356)))) (node (node (node (node (lf 1335431) (lf 1925150) (lf 1335431) (lf 1335431)) (lf 1925307) (lf 1008921229322190992) (lf 16980598971)) (node (node (lf 900803497552822404) (lf 13422649416) (lf 900803497552822404) (lf 900803497552822404)) (lf 1531963) (lf 14832853149) (lf 3178773)) (node (lf 47830433718291) (lf 1630403) (lf 15504023779) (lf 3490121)) (node (lf 17044242358287) (lf 647235) (lf 139104127590573) (lf 3359103))) (node (node (node (lf 13221568645) (lf 15301640227) (lf 13221568645) (lf 13221568645)) (lf 3154436111) (lf 14094467220) (lf 1153060609606910172)) (node (node (lf 113809185431687) (lf 15772418144) (lf 113809185431687) (lf 113809185431687)) (lf 8389107771) (lf 53332690034719) (lf 3178789)) (node (lf 83573018345606) (lf 15369543813) (lf 1062977070778040484) (lf 3178845)) (node (lf 319523) (lf 14027432133) (lf 140203773452463) (lf 126453501706256))) (node (node (node (lf 9597689991) (lf 117659824472116) (lf 9597689991) (lf 9597689991)) (lf 434227) (lf 1108007568553951382) (lf 9445881521099734106302)) (node (node (lf 10403111059) (lf 2031851) (lf 10403111059) (lf 10403111059)) (lf 103915996946589) (lf 123710025162959) (lf 3375413)) (node (lf 10268876937) (lf 118210990497927) (lf 131407143297191) (lf 3359079)) (node (lf 125906229502117) (lf 7449731087) (lf 811059) (lf 10201423896))) (node (node (node (lf 40133852209157) (lf 15302418532) (lf 40133852209157) (lf 40133852209157)) (lf 12148170917) (lf 16846119067) (lf 3252619)) (node (lf 99516071190675) (lf 8523341883) (lf 141302345490653) (lf 3408193)) (node (lf 51129237069845) (lf 1477220814650114056) (lf 876643) (lf 3506545)) (node (lf 126455515504802) (lf 53331750395977) (lf 16712130775) (lf 10469859356)))) (node (node (node (node (lf 873787397950718084) (lf 12080021539) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315365933) (lf 1761491) (lf 9372081034554964132026)) (node (node (lf 9887797121271134789636) (lf 139651399532616) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 94905178124558541550665754) (lf 15101304989) (lf 3424537)) (node (lf 1677910023) (lf 55530505183301) (lf 59930162274341) (lf 3244363)) (node (lf 10551816850382935736334) (lf 1679555) (lf 1067481769849749676) (lf 3473791))) (node (node (node (lf 11074183301) (lf 1925155) (lf 11074183301) (lf 11074183301)) (lf 11142328850567594819598) (lf 52232641470535) (lf 1153060608667254972)) (node (node (lf 6493974569610265067656) (lf 126459138850916) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094074909) (lf 69825498701903) (lf 3408169)) (node (lf 1253401) (lf 56630151028807) (lf 1892455) (lf 3408225)) (node (lf 1368227) (lf 15906480325) (lf 1076488969238724782) (lf 85772107743256))) (node (node (node (lf 10134610055) (lf 12080472116) (lf 10134610055) (lf 10134610055)) (lf 417811) (lf 1794139) (lf 9408965512754617893054)) (node (node (lf 7748434236364146507923) (lf 17047576702) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 851282596235411612) (lf 140202699579599) (lf 3506485)) (node (lf 32437673631771) (lf 127007486173319) (lf 9076843046387410583718) (lf 3506535)) (node (lf 1026915284114751620) (lf 16040730831) (lf 2023651) (lf 139648178307096))) (node (node (node (lf 4899086345) (lf 1925187) (lf 4899086345) (lf 4899086345)) (lf 846776247694688404) (lf 53332555816989) (lf 3350935)) (node (lf 86321931657349) (lf 21475344444) (lf 141302345490593) (lf 3522881)) (node (lf 10478164998020038557708) (lf 128106595147973) (lf 1925347) (lf 3506547)) (node (lf 19864535048) (lf 53331750363153) (lf 17249018103) (lf 139648446742556))))) (node (node (node (node (node (lf 548883) (lf 1597470) (lf 548883) (lf 548883)) (lf 1417379) (lf 123709085573265) (lf 8523849851)) (node (node (lf 110511187370119) (lf 16913031292) (lf 110511187370119) (lf 110511187370119)) (lf 170428463366166) (lf 68725718491165) (lf 3547567)) (node (lf 10537312389) (lf 2621500) (lf 1153045214564942032) (lf 3342661)) (node (lf 121506572181645) (lf 128106595131529) (lf 7315693613) (lf 3375485))) (node (node (node (lf 4630618117) (lf 1597603) (lf 4630618117) (lf 4630618117)) (lf 11611185293) (lf 14698569875) (lf 1711436586065559612)) (node (node (lf 918828891648401540) (lf 15772336214) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819325083) (lf 14832738461) (lf 3293467)) (node (lf 5838659603) (lf 125907840344261) (lf 1603340847750348836) (lf 3359063)) (node (lf 123705863938201) (lf 1053962173398220994) (lf 7449927727) (lf 9663922192))) (node (node (node (lf 1006706695) (lf 16912449571) (lf 1006706695) (lf 1006706695)) (lf 11745419407) (lf 1540278906820018198) (lf 1720444884831944766)) (node (node (lf 1543675923) (lf 139653278580836) (lf 1543675923) (lf 1543675923)) (lf 33538661785629) (lf 69825364451359) (lf 3162411)) (node (lf 1261021641035644936) (lf 56630687883271) (lf 1612349146650951718) (lf 3539297)) (node (lf 6778363941) (lf 1695823) (lf 202317522370640) (lf 10201096216))) (node (node (node (lf 13356032135) (lf 13422362691) (lf 13356032135) (lf 13356032135)) (lf 33538661720085) (lf 14967087323) (lf 141304291885304)) (node (lf 15944596496389) (lf 4228341791) (lf 53332690051153) (lf 3473719)) (node (lf 120407060603027) (lf 1646665) (lf 136904835915977) (lf 3285391)) (node (lf 319495) (lf 14966972559) (lf 2056371) (lf 10469531676)))) (node (node (node (node (lf 1335429) (lf 15301640222) (lf 1335429) (lf 1335429)) (lf 1532079) (lf 123709085524113) (lf 8523833403)) (node (node (lf 110511187435657) (lf 123158724870216) (lf 110511187435657) (lf 110511187435657)) (lf 2031796) (lf 139103322218715) (lf 3211535)) (node (lf 1237015) (lf 680003) (lf 1153045214430625952) (lf 3408201)) (node (lf 8117414157133615939724) (lf 1044945627757707400) (lf 68726792429613) (lf 3473789))) (node (node (node (lf 9463472261) (lf 14362632278) (lf 9463472261) (lf 9463472261)) (lf 8707709976289488437388) (lf 14832672917) (lf 141304224653533)) (node (node (lf 9961593105863934074886) (lf 125359358771296) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1548349) (lf 1826911) (lf 3359007)) (node (lf 5838659591) (lf 15369609413) (lf 128108474179749) (lf 3490135)) (node (lf 123156108116120) (lf 7315497029) (lf 69826438291503) (lf 117657408552976))) (node (node (node (lf 2617434119) (lf 12080144436) (lf 2617434119) (lf 2617434119)) (lf 11879694480) (lf 135804653068439) (lf 141304358887647)) (node (node (lf 10403094675) (lf 138553901154406) (lf 10403094675) (lf 10403094675)) (lf 103916399665309) (lf 69825364353055) (lf 3309867)) (node (lf 10805780631) (lf 127007486189767) (lf 131407277777095) (lf 3457381)) (node (lf 55528894341157) (lf 6375989319) (lf 1007699) (lf 123155503644696))) (node (node (node (lf 40133852209159) (lf 15033172035) (lf 40133852209159) (lf 40133852209159)) (lf 11363464594523139899412) (lf 16846151899) (lf 3162371)) (node (lf 10182728842672787832836) (lf 1040447) (lf 193520556818512) (lf 3391803)) (node (lf 981886983818403986) (lf 1477224663142154308) (lf 1925227) (lf 3441009)) (node (lf 6912532487) (lf 53331750412361) (lf 1126035161941164210) (lf 123155772080156)))) (node (node (node (node (lf 1597575) (lf 2031646) (lf 1597575) (lf 1597575)) (lf 1053944579064430754) (lf 1728595) (lf 17114816731)) (node (node (lf 1155085) (lf 15772221512) (lf 1155085) (lf 1155085)) (lf 4228358203) (lf 139103053766813) (lf 3277077)) (node (lf 17044108140551) (lf 1728707) (lf 8634112179769926238370) (lf 3539273)) (node (lf 52228882915351) (lf 745539) (lf 130307497500845) (lf 3383707))) (node (node (node (lf 10000375941) (lf 15302156388) (lf 10000375941) (lf 10000375941)) (lf 7449468967) (lf 120960373522580) (lf 1153060609606910140)) (node (node (lf 113811198713999) (lf 16644833376) (lf 113811198713999) (lf 113811198713999)) (lf 68723570860085) (lf 53332690001999) (lf 3227941)) (node (lf 117657945956498) (lf 8412634141899923931268) (lf 1044961022799544484) (lf 3277149)) (node (lf 417827) (lf 14832771277) (lf 131407143362735) (lf 16644177936))) (node (node (node (lf 10134560903) (lf 123157382692916) (lf 10134560903) (lf 10134560903)) (lf 3959857203) (lf 1108003719927611542) (lf 9445881521099733975230)) (node (node (lf 12013723795) (lf 16912449643) (lf 12013723795) (lf 12013723795)) (lf 139100905971885) (lf 140202833862871) (lf 3391797)) (node (lf 720660063086346376) (lf 127007083520135) (lf 9076870068535266394310) (lf 3408231)) (node (lf 125905692565637) (lf 100949364644900102929432590) (lf 679987) (lf 15771828248))) (node (node (node (lf 4899020805) (lf 15435874371) (lf 4899020805) (lf 4899020805)) (lf 12148170901) (lf 9224371956933029675162) (lf 3260675)) (node (lf 10268876947) (lf 8523341871) (lf 123710025212065) (lf 3440961)) (node (lf 51131384569877) (lf 1477224663142154248) (lf 1007723) (lf 3539313)) (node (lf 2617548809) (lf 5436448841) (lf 17114783975) (lf 15771861020)))) (node (node (node (node (lf 1089541) (lf 12080930868) (lf 1089541) (lf 1089541)) (lf 11879686309) (lf 1794259) (lf 2072701)) (node (node (lf 86321394720901) (lf 123159664394326) (lf 86321394720901) (lf 86321394720901)) (lf 12819341499) (lf 139103322218701) (lf 3473689)) (node (lf 47830433718279) (lf 55530236715013) (lf 1603340847750594628) (lf 3260747)) (node (lf 10551960982613777399830) (lf 1794253) (lf 1135037413930401964) (lf 3506559))) (node (node (node (lf 13221666949) (lf 1335403) (lf 13221666949) (lf 13221666949)) (lf 11879702695) (lf 47834326425623) (lf 2089087)) (node (node (lf 7674566190327676371080) (lf 15301697636) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8389107765) (lf 53332689936415) (lf 3424553)) (node (lf 13745439023113) (lf 56630687899719) (lf 61029808136231) (lf 3440993)) (node (lf 1466531) (lf 13758931085) (lf 1144045712696787118) (lf 10200793112))) (node (node (node (lf 11208351879) (lf 15772057652) (lf 11208351879) (lf 11208351879)) (lf 12550840499) (lf 6376104027) (lf 141304359002361)) (node (node (lf 1220629) (lf 16913465468) (lf 1220629) (lf 1220629)) (lf 1135011022429913260) (lf 1008928926708973774) (lf 3522869)) (node (lf 50029859676187) (lf 127008023044231) (lf 9076870068535266164902) (lf 3539303)) (node (lf 1026919682161262724) (lf 14966972615) (lf 2023635) (lf 10469228572))) (node (node (node (lf 4899151881) (lf 1597547) (lf 4899151881) (lf 4899151881)) (lf 4228177943) (lf 68725718605853) (lf 3416479)) (node (lf 10537345173) (lf 21475344444) (lf 141302345474257) (lf 3547567)) (node (lf 88521223397525) (lf 110514274869385) (lf 2056427) (lf 3252619)) (node (lf 19864518664) (lf 5436416017) (lf 16712130793) (lf 286750))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x110a472c2ed0601 0x12dc22148e7867e 0x12a43fc48e9868a 0xabc15e863b11d7) (w 0x1a743c0873e91db 0x23c6303864691df 0x89c0c448f385f2 0x173c32348f5844a)) (q (w 0x21c046801c91ef 0x1d2e3c5874a91f3 0x1c9c22448fb8eda 0x23f60a486990d12) (w 0x12ec22448ff8976 0x17e426e84509203 0x24163cb87269207 0x175414249078e1a))) (q (q (w 0x1a143ad86e90a8a 0x1124396872f0d06 0x1b82484c33f03d2 0x243634c890b8f2e) (w 0x1e22487c4c111e5 0x244e39e89118f16 0x78c14049158c46 0x17842f58558922f)) (q (w 0x246e2d186449233 0xe9c05480b50181 0x177c2f28652923b 0x5fc0678168923f) (w 0x2486151817082ff 0x1a62491c18b0326 0x249e2228925920a 0x24a632385d10505)))) (q (q (q (w 0x1a04342879b0dd2 0x1112495c72b0e5e 0x3e400e492d8bae 0x24be2188433007e) (w 0x18d4498c5e50865 0x4b412a82829267 0x24de3088634926b 0xd8a49cc5f908a9)) (q (w 0x24ee22984550bf6 0x1e1c49ec7970f29 0x25060968446927f 0x114e22985df08b1) (w 0x10d222cc4d5069a 0x1db24a1c10b0656 0x170431189459222 0xaf4074826a928f))) (q (q (w 0x46c48049498bae 0x252e32f89369203 0x2536430886310ca 0x10ca4a7c5130a81) (w 0x1e0435449518206 0x1e2c37a46a98db2 0x2556308863892a7 0x1e544abc7970e75)) (q (w 0x17624adc4ef12b3 0x18e23bcc6890ef2 0x2576330861105ae 0x159c4afc65f0c05) (w 0x223c45c88b70be6 0x1b624b0c8b11176 0x1dcc39649638f02 0x242c36a49658eb6))))) (q (q (q (q (w 0x1f442b487d892cf 0xca41c749698f96 0x25b64ab872692d7 0x1d143a1496f8886) (w 0x13bc4b9c6fb12e3 0x1b5a4bbc30312eb 0x25ee17e897992a6 0x1e7c4bec97109d9)) (q (w 0x19fc36b826c92ff 0x260e1a984569303 0x110c4c2c5cf0c85 0x26263c5873c930f) (w 0x18da4c5c3250861 0xbbc323498d8c22 0x26463cb86f2931f 0x1bca4c9c66112a9))) (q (q (w 0xc1414089959216 0x266608187e4932f 0xa024cdc3250871 0x17d4456499d8dc2) (w 0x1e5c3b5499f8be2 0x21824d1c7551343 0x265418249a58206 0x1aae34286aa934f)) (q (w 0x21624d4c10310c9 0x23ec2e549ab8652 0x1b3c39c8720935b 0x724d7c2030732) (w 0xf544c349b181f6 0xd5400e43d187a2 0x80c33e86d0930f 0x26ce07f81568da3)))) (q (q (q (w 0x110a4dac41d0865 0x175429249b791ee 0x26ee16c86389373 0x10ca4ccc0ff1331) (w 0x129c1d349bd8952 0x25cc18249bf892a 0xe3c1da83909383 0x27163c586d69387)) (q (w 0x220e42288830039 0x1e524e3c7450db9 0x272e18289c99322 0x261a4e6c979060d) (w 0x69c4064987862a 0x27463cb8754939f 0x183432349d38e92 0x275e309847693ab))) (q (q (w 0x143a367c6cf0405 0x126c4c949d988f2 0x26864d0879493b7 0x19124eec6490b92) (w 0x128c4dd49df9342 0x119c1dd83a693c3 0x109c0b3847693c7 0x27964e4891a82cf)) (q (w 0x7247bc8f70889 0x724f3c1330262 0x2232403c801100e 0xc024f4c359069e) (w 0xbbc14289eb932a 0x7cc122865d113a 0x226c2f78253058a 0x1254249846b0fd6)))))) (q (q (q (q (q (w 0x10cc21a83bb074e 0x43c44b81e1037a 0x1a24370828493db 0x95415e826b0daa) (w 0x41c08587eb10a6 0x27b406f80cd003a 0x7840de893b021e 0x258c3c649ed883a)) (q (w 0xb2c313826b12c7 0x24ba4f7c0e9090a 0xbb414049bf937e 0x1b5434486e11012) (w 0x27c6165825504d6 0x27c24f9c7810f19 0x42c4d849f183c2 0x37c4f888531363))) (q (q (w 0x12941dd889b086a 0x26fc3f58467074e 0x27c60de8897083a 0x72c4fac9cd04e1) (w 0xcbc44882bd13ef 0x214c2f7846f074e 0xfc00e80fb01a2 0x27c4219843101be)) (q (w 0x10744f689bf0fd6 0x17cc18a889706c2 0x154c2aa8067037a 0x27c62c1862893db) (w 0x22b432f88ab090a 0x1bd43c6830105de 0x1b5c36c867f0d02 0x189a36cc25504d6)))) (q (q (q (w 0xf041d349f9890a 0xf421a8439083e 0x14cc29b822903b6 0xaf436c88a10652) (w 0x229c0de885501d2 0x9f236cc5f30c06 0xedc17083930066 0x741928439094a)) (q (w 0x17b420f8421074e 0x27f623585ee93f7 0xc9400e83a704c2 0x27ec21a84330656) (w 0x81410789fb9362 0x6f40b986d903e6 0x10e236cc5f3114e 0x742538325020e))) (q (q (w 0x26fc20f8421074e 0x280636c87ed13ff 0xe9c501c4a71335 0xedc21c4a05883e) (w 0xe9c47c83250726 0x19a247cc41f0842 0x119c249846b0cba 0x10d42198325074e)) (q (w 0x7247cc31511f2 0x23e4503c10101ee 0xbbc4cb48f9862a 0x282632f88ad132f) (w 0x12b2505c76d0b95 0x10cc4df833108d6 0x107422a4a0d886a 0x10d44f18432941f))))) (q (q (q (q (w 0x1154503ca0713c7 0x28344f34a11883a 0x17ba4f3c41d029a 0x4c421982630c5a) (w 0x283620e8a11029a 0x284e0f9820f0422 0x174449d84af131d 0x1e541438281021e)) (q (w 0xc1437986890dc2 0xbbc140493b85de 0x285e4f58280942b 0x14d43e84a1985de) (w 0x1efa50dc5810b06 0x254c3c44a1d91ca 0x1af250fc30112a7 0x7e4510c6d70f16))) (q (q (w 0x28960e582691447 0x289e35f87810ded 0x28a62f7862d0865 0x19c0de834f11f1) (w 0x14da47cc5550aa2 0x4245024a2b8652 0x81410789fb137e 0xa344fdc1bd03e6)) (q (w 0x19c2f98315069e 0x28163eb85530aa2 0x1efa516c1c31435 0x33400e4a2f8976) (w 0x10c42198455007e 0x28c620e846b08de 0x172a519c2ed0f7d 0x28b61fd81f9145a)))) (q (q (q (w 0x26fa51ac1c303f1 0x6f418a8361083a 0x1cbc4db4a3780ce 0x1ba434086850f36) (w 0xbbc25c82810dca 0x1afc3b88a2c936f 0x1bdc37c86810d06 0x28e623c84308d07)) (q (w 0x1c441b7831b0c46 0x19fc3408a1b0f12 0x7e43b6876f0386 0x10d2516c3fb145a) (w 0xdbc50d831b04f6 0x1a143b787150b96 0x28b435f86c30d02 0xf7c32e85e50c0a))) (q (q (w 0x1a061fd87db0672 0x1ef4342c2c5060d 0x1f6c3418681146e 0x1f2c3eb81e10cbe) (w 0x6f40f982450c06 0x107449d468180ce 0x19c0f0831506c2 0x1e6c3c0872a8d07)) (q (w 0x263c49dc4430e57 0x12e44db85d10bae 0x1f341ac8682936f 0xa3434087dd136e) (w 0x15440f085f30672 0x1a0650285530aaa 0x1c42341c2f30609 0x286e39f8a058f02))))))) (q (q (q (q (q (q (w 0x28ee2778a2d86ee 0x1b9251ec6110ca5 0xa04372c79b0f02 0x1f43d14a3f8c8e) (w 0x1b2c3bf86728f47 0x8a42cf4a418012 0x85a521c5330a6e 0x1e0435f42d785ae)) (q (w 0xb5e16882d6948b 0x120448ac91509d1 0x1e243134a478b12 0x244c3134a498cfe) (w 0x255e4ab86e09497 0xbb425d828909de 0x293e19a8a42949b 0x1482528c25504d1))) (q (q (w 0x12e42214a538b9a 0x295e2c9853294ab 0xa0252cc2ef0609 0xb6c10b4a5b84aa) (w 0x72c29242d385a6 0x29764ac864685b7 0x297e17984c109de 0x37233dc67d0cf5)) (q (w 0x13044bf467d84c2 0x1cf4275497f921e 0x298e3a2872e94c3 0x72c0fc4a658dd2) (w 0x29a61778a5a94cf 0x189a535c6130bdd 0xbe451f4a6d8c0e 0x1b5a51fc6070982)))) (q (q (q (w 0x244c27849899312 0x25be4b784ea94df 0x189a4c4c98904d5 0x25ec1354a71943e) (w 0x29d61fd84f094e7 0x13aa53bca4b09d5 0x29ee4808a7992da 0x154453ec5f30c05)) (q (w 0x8fe11f81f294ff 0x1892540c619042d 0xafc1838a8392a6 0x95415f8a18950b) (w 0x2a260908448950f 0x1124545ca650509 0x12e4546c12104aa 0x2a462c58624951f))) (q (q (w 0x1c5247fc11b11fd 0x2a563618a938e8a 0xfec54bc1fd06ee 0x2a6e25d881a9533) (w 0x52c351c6870d45 0x19d43398008953b 0x19d6344899c8ce7 0x2a624cec5831141)) (q (w 0x160c4484a9f80fe 0x2a8e03c81489543 0x1da2552c04103b5 0xb0c15a8aa78da2) (w 0x2aae1fe87a89553 0x1baa362c6870d89 0x2ab614086eb8d0e 0x1fc557c3fb06ed))))) (q (q (q (q (w 0x2ace34386de9563 0x13c2520ca410405 0xc6c29b4ab59436 0xfec1b74ab78386) (w 0x1b2e36582029573 0x197255dc5d50501 0x173c3114abd85c6 0x2b062e6851e957f)) (q (w 0x85a38ec71d0731 0x18a2561c2d5059e 0x1dcc3b84ac592a6 0x172c563c7410ee3) (w 0xdba565c4f11593 0x197c4634acd9436 0x1e2c34d4acf918a 0x1d2c35e4ad18dae))) (q (q (w 0x172c343877695a7 0xcc04a46878dfa 0x1c4e3b98712812b 0x3641314ad58d3e) (w 0x2b6656a814a95af 0x1e5450a85d1131d 0x2b763448adb8dc2 0xc1256fc4ef0e76)) (q (w 0x2b645574ae18dee 0x165429a4ad980fe 0x2b9608c828695c7 0x522573c5d10c8d) (w 0x19bc004490d921a 0xbe4572466f8ce2 0x2ba637a83068ce3 0x1a7c575c7730d81)))) (q (q (q (w 0x2bbe545844695db 0x29ea578c12104aa 0x15fc5404a7b8976 0x19fc2578a609503) (w 0x2bce51f880a94c3 0x1a7257ac11d0291 0x2bde37b869d8f02 0x37c0a24af9828a)) (q (w 0xbb41434afb821e 0x12e453c8a5495fb 0x2bfe308865494f3 0xa1a11fc1bd047d) (w 0x2b441364b0185c6 0x3ac03a814a9607 0x26464c8872680eb 0x2c1626084b91015))) (q (q (w 0x37c583c4790865 0x1cec0a284f11613 0x8541d34b0b8d32 0x35c2498b0d84c6) (w 0x10d451484330776 0x124c58685ee81af 0xfc218862d094a 0x115406b80cd003a)) (q (w 0x17cc18a8359083a 0x35e2a98067037a 0x2c1236cc6d90fd9 0x2232582c4af01ae) (w 0x229c54f89e91402 0x7840de8339062a 0x28062a9855100ce 0x229a586ca9f1119)))))) (q (q (q (q (q (w 0xce44db4b0f936e 0xd3c58789ff0db2 0x6f419c831506a6 0x154c2a8806703c2) (w 0x2c3e1fd8ade8db3 0xfec4294b118fd6 0x1bcc18082bd1627 0xbbc56d8adf0d12)) (q (w 0x2b6e0f08b051622 0x24bc20e8b0f1119 0x6f418a8adb0952 0x1b64582806703c2) (w 0x29fc0f08339136e 0x262427746d98d02 0x3a415e825507f6 0x227451b87fd1313))) (q (q (w 0x2a34456835306b2 0x2b6e46e81e10672 0x12bc06b8a9b1159 0x1b6432f886515b6) (w 0x27ea06bc68114fe 0x2a7c44e86d9869e 0x7842f9833911ba 0x19c32f85530aa2)) (q (w 0xc5436c49fb862a 0x154c2a880670be6 0xeec24983a68db3 0xd8420e84350866) (w 0x1b8450a4a9b862a 0x13ac2eb873b0d12 0x2c3425c847914f2 0x1bcc52c4adb8672)))) (q (q (q (w 0x2954393868915bf 0x26c456d8433082e 0x2c3418a81bd00ce 0x2a6c1ac833903c2) (w 0x6f403389b10db2 0x29fc06b89fb062a 0x8440f940d78d02 0x19c0de80d713f7)) (q (w 0x2a6e39d84ea81af 0x2b6e22385d70509 0x11e453d8a9f1011 0xce42f28a010866) (w 0x14da500c68103c2 0x19a43014a7b866a 0x15442f98a010cba 0x35c0de89b10aaa))) (q (q (w 0xd841ef824509ca 0x2a7e2eb84469403 0x1c9e370872715b5 0x11ac2f782610269) (w 0x10d422a83bb074e 0xd6420e89e30866 0x19c4d885530be6 0x278e1088315037a)) (q (w 0x108413e80410039 0x26c421984390bda 0xc544f18a0095b7 0x278e03382110db2) (w 0xc1c500caf70291 0x522586c07f160b 0x278c0f94b0f80fe 0x1c9a4f1c067037a))))) (q (q (q (q (w 0xbbc5384b118242 0x3ac0a54b158c0e 0x2c664f58a5a962f 0x13ac08784af08a9) (w 0xaf44df87fa9637 0x9545438a1911b2 0x19c0f081bd062a 0x26fe06b8359083a)) (q (w 0xd8258eca8f1155 0x19c0de831513fe 0x9545478af293ff 0x1a0406b89bf163a) (w 0x189a4dfc33903c2 0x2bce1358a8f8ba2 0x2c7633f86d70f12 0xc0258fc4f10e7a))) (q (q (w 0x19fc1718b218dea 0x9ac30286d70cba 0x2c8e07482bf13de 0x9ac5918a610dad) (w 0x298624280e9057e 0x27fe4ff8353146d 0x27ee03381bd13f6 0x1bcc34486e114b5)) (q (w 0x2c6615f8b18946f 0x13c458883fb13d1 0x1e24344867f0e7a 0x1e2619c86270f0e) (w 0x18143c48479125d 0x2c64171865d0bca 0x7840de85f3062a 0xafc340855500ce)))) (q (q (q (w 0x13944fd866907be 0x139c313478981ae 0x1c9c34487871616 0x2a3409084170b9e) (w 0x24e2497c33915e2 0x2c2c277810f095e 0x1f7a4f4c41d0e76 0xbb43ef49fb8232)) (q (w 0x1a2437089fb050e 0xd4c3f583fb13d2 0x7843fe892f0fda 0x1e2415f8681137e) (w 0x107458d82848f13 0x19fc45686e10e7a 0x1b5436b8af10d12 0x29844f7826b0b9e))) (q (q (w 0xafc3c480e9090a 0x15540f085f30672 0x19fe3408255137e 0x1e2635089c704d5) (w 0x1b8422a810f0509 0x27a44c48689095e 0x226c4ff83fb0ff6 0x17cc1a98359083a)) (q (w 0x2364340825503c2 0x12ec40c468981ae 0x238c34488ab151a 0x1a040f083390cfe) (w 0x13ba33fc9bf01ae 0x522344c44912da 0x46c404492f95aa 0x26fe19a84389313)))))))) (q (q (q (q (q (q (q (w 0x200a4e3c07f1011 0xfec34489e98976 0x19fc42a88530242 0xd644f186810672) (w 0x1d1a4f7ca7f069e 0x27ee27580df153a 0x1d1437d88e51005 0xb141fd84f10e86)) (q (w 0x27fc3f28863090a 0x35c4f6867f10be 0x15444f7860313c6 0xb1431447438be6) (w 0xca442c89ed8b06 0x13c403583ed0726 0x1e1c34c873b0292 0x1c9c3f28797090a))) (q (q (w 0x218c42f812113fe 0xce40f0867f10aa 0x180c4f180d70d02 0x17cc3a1835313de) (w 0x1b7457940d78aa2 0xd64506467f8f22 0x83c43289b710aa 0x218c42f81f30cbe)) (q (w 0x6f40f086030516 0x19c18a83390be6 0x1a0606b85530aa2 0x1c9e182897309e1) (w 0x2a623a1c089017d 0x1e5c35d49e380fa 0x180a370c6e113df 0x17cc0de83591426)))) (q (q (q (w 0x154c2a88067062a 0x2836340826501ae 0x26dc12a8a090c05 0x15440f083390be6) (w 0x26f2504ca0d0d02 0xbb440d4a138842 0x206c0968a4c94c3 0x22b444e825507f6)) (q (w 0x180c34081e10cbe 0x15442f98a0d1412 0x84412288f89413 0x6f4504860303e6) (w 0x13942a880670be6 0x18fc3344a0981ae 0xbb451b8304941b 0x1a0450481e11032))) (q (q (w 0x282609688188d03 0x9a251bc2ed14b5 0x160c3114a4d92f6 0xc541ac8a10951b) (w 0x1a040f08a869423 0xab415585ee950f 0x9541768a16953b 0x206c578c2bf142f)) (q (w 0x2a1e543868103c2 0xb7a04fc09f0e85 0x299422342df8546 0x293c0544a658512) (w 0x1ac06180c1034a 0xf644f18a990f4e 0xce41b383610736 0x23e44044af3862a))))) (q (q (q (q (w 0x914512880f15e6 0x8fc0f982050422 0x19c2f981bd03c2 0x35c27285530aa2) (w 0x95434082bf0c3e 0x2bcc12381f295e7 0x7845788067037a 0x1dcc3c74af38d02)) (q (w 0x299c2e886c10c4a 0x2c2e2c182bf144a 0x284450389e70cb9 0x10740f98211048a) (w 0x19c18a85f3037a 0x1a0430f84e50aaa 0x2bcc503c35901ae 0x94c51f4a87950e))) (q (q (w 0x21944f388030bde 0x217c20e8a071422 0x6f40f083590516 0x154c03383150be6) (w 0x1a0430f80d709ca 0xec21a4681950e 0x3040a981a50152 0x1ea403585e50186)) (q (w 0xf644f18a990cba 0xd84429839b07be 0xc5419c81e111f2 0x217c272855500ce) (w 0x91c12289b710ca 0x8fc42a81f3040a 0x17cc0de81e10516 0x2a1c06b80670672)))) (q (q (q (w 0x26842e140d78d02 0x35c30145558c86 0x9aa06bc5510be6 0x2654143468192ce) (w 0x28dc40d48f9860a 0x279e53082fe93c7 0x281e29b83bd0a69 0x1e2c36b82690386)) (q (w 0x238c15f89e70dea 0x14d24f3c2550cca 0x279c2cf8a43154a 0x7cc1028b0b118e) (w 0x237403381bd03c2 0x1544132866511c6 0x29fc06b88bb0aa6 0x154e18d84388aa3))) (q (q (w 0xb143fe849d15b5 0x12743fe49e7855e 0xf7c1ec85089423 0x279c1834a3f893a) (w 0x7f435f87810dee 0x78436c889d00fe 0x23740338315037a 0xa2c3ee866511c6)) (q (w 0x35c45d855110ca 0x16042e1455194fe 0xafc50b880c8d7f 0x22e40f0885713cf) (w 0x2a9636281f8950f 0x35c32f828b150d 0x2a1e53f85510cc6 0x1dcc56dc69f0291)))))) (q (q (q (q (q (w 0x2bce0fe86c18d82 0x1f3c1a7888f00fe 0x198c06b81e1150e 0x2032588ca7f0aa2) (w 0x227c5888b1b8236 0x198c54387cf06b2 0x2c4606b8a7f0aa2 0x22d407489ff0fdd)) (q (w 0x2be418349ff81ae 0x1b6636c836095f3 0xbfc591c2ed1019 0x9ac36b878b0dea) (w 0x1f3c15f825513fe 0x197c45c8b11150e 0x35c53f85510cc6 0x19c18a86d88daf))) (q (q (w 0x1b5c42b8b11116a 0x35c53f85510cc6 0x27fe20e84348db3 0x1c541ba831b1362) (w 0x1fc0fe86c30e8a 0xce436c8353111e 0x78454387cf062a 0x1b5c42b8067037a)) (q (w 0x35c53f85510cc6 0x1b5e3cb87488aa3 0x9b436cc5d50a41 0x1e0436f874d0e2b) (w 0x1b7e3c9878d0dfe 0xbbc08c890d15c9 0x7f4576814a94ff 0x1fc0fe4a8780fe)))) (q (q (q (w 0x277e4ef85c295cb 0x2c4622385d30a81 0x26ba592c5a30c85 0x1e52593c15d02be) (w 0x1e043cd46d78dae 0x158c28a855c8f2b 0x16d410b4b298be6 0x27ce4f9874c9657)) (q (w 0x1142596c4d508a1 0x115a597c42309a2 0x1e43d64b31883a 0xf842df47ad80fe) (w 0x2cd611381929667 0x16be2d685af135d 0x26c259bc5d30a89 0x1e043b749b1862a))) (q (q (w 0x2cee3ac85c31673 0x150a59ec76b0b91 0x13344794b3f9676 0xa242eb844a9683) (w 0x170a144c6e70e5a 0x1d742a24b4391f6 0x1cbe39785d50e8a 0x29925a2c5cd0a81)) (q (w 0xa22397c4470e5e 0xa2617c812d099a 0x1d32532c4090a1d 0xdac2e4474d8f02) (w 0x2d1e2c0863686d7 0x110a3cac7950eb1 0x1dcc3ad4b498e5a 0x6660cc81788eb7))))) (q (q (q (q (w 0x27625a5c4910a15 0x27bc3aa49d987da 0x27be2c186248eab 0x7842d083390ac1) (w 0x2d3e2d08652969b 0x22ac47184cd1031 0x1d3e3b9874e96a3 0x1c462e58b390e21)) (q (w 0x2ce603e83ff06f2 0x18f25a9cb37088d 0x18c0f94b558936 0x16c2ae4b57848a) (w 0x2d6e081843496b3 0x2d7631189450b95 0x2d6a5afc31b06f1 0xee42874b61883a))) (q (q (w 0x19ee33d800896c7 0x5e40be8099164d 0x2d9626884528133 0x114a5b3c60716b9) (w 0xcfc3974b6989ae 0x2dae10782e08e5f 0xc0c5b6c9c90c91 0x144c2a14b6f8b46)) (q (w 0x2dce1ab839096e3 0x4ea5bac4d71271 0x112a5bbc00d0016 0x2dba5bcc79f14c6) (w 0x2dee2668b6f85e6 0x1bf25bec5a30b85 0x2dfe18186fd8dfe 0xffc2e54b818f42)))) (q (q (q (w 0x2e1601c81929707 0x2e1e19f85130a89 0x2f25c4c6050c75 0x4da5c5c05900be) (w 0x192209bc1390026 0x1e043ac41398f2a 0x1e0624d84328eb3 0xc0e2c18ac50605)) (q (w 0x1fca359c6ff0d65 0x1faa5c6c8cf058a 0x195a5c7c89b058a 0x18141418b9185c6) (w 0x1bf41824b938ba2 0x2d0417989ca972b 0x19642ed865a972f 0xe411381dc8cb3))) (q (q (w 0x2d5e0de8b568cb7 0x7d232dc1bb0cb5 0x6fc13141f5837a 0x18762bf861c84c7) (w 0x16f21b2c31506c9 0x15ec2dd45bd8af6 0xd8e18a83628b77 0xd8228bc3190a2d)) (q (w 0xc4c19b4361862a 0x7ce0de81f2866f 0x166a2dfc57b0b7d 0x15e42ce459b8af2) (w 0x167e2bc859e8b3b 0x76a0eec1bb03b9 0x6ec0ef41db8376 0x2e662fa860283bf))))))) (q (q (q (q (q (q (w 0x2cca155c2ab15ad 0x15c42c84ad78af6 0xc8e18583228b23 0xd2a1a4c30d0691) (w 0xc2c190434b861a 0x16c62b985b08643 0x27a0e9c1b303a5 0x4b457e409f834a)) (q (w 0xf4626483d09667 0x16ba518c3a51461 0x5c48e45af8ae6 0x19e633c8008923b) (w 0x32a004c6770011 0x1b1c10140cb8d26 0x1a4e36482028cef 0x8f2101c6cd0405))) (q (q (w 0x1bb414e423d8da6 0xa76377829c8d8f 0xe62364c7190731 0x1c7c1cc46cd8e36) (w 0x1bb639083988da7 0xf5a1ccc7230731 0x1ccc23243d78e4a 0x1bbe3bd85d888cb)) (q (w 0x1aba2ecc77d0bb1 0x1e5c36346af8f2e 0xf5e3cb83d68d8f 0xa72232c79708c9) (w 0x1e2c377429d8f16 0x8f63b9823c8ddf 0x1a82348c7450d21 0x1d1435846a18e8a)))) (q (q (q (w 0x32e3a280ca8d63 0x19da356c6ff0d59 0x1e0c36446778f06 0x1a4e3c286928d93) (w 0x1ada366c7850d99 0x1dfc38146b78efe 0x1c0e3bf87088dff 0x80a004c7670011)) (q (w 0x1d9c36942038ece 0x1a9e39c86a68da7 0x19e2382c7390e09 0x1ce437646798e72) (w 0x1a2e378868a8ddb 0x721d0c3a10039 0xc4c00e4317862e 0x1bc6411801c8627))) (q (q (w 0x72384c87f0039 0xc5400e43098612 0xc6618c801c862b 0x721cec39d0039) (w 0x21d400e43a5874a 0x1c6e434801c8e33 0x7238fc8870039 0x21b400e47219116)) (q (w 0x1c9643c801c8e47 0x72399c7c90039 0x214400e473990e2 0x763f4801c8e8b) (w 0xe9a00dc01b074d 0x441d34767904e 0x5e00b83a68023 0x145a1d3c8410ecd))))) (q (q (q (q (w 0x6fc15545178382 0x6c60d886f08557 0xc22378c83f0e11 0x70418c4309904a) (w 0x1c2641b87188633 0x1c7a38cc82b0e35 0x2134390471b9092 0x1c8641787228e3f)) (q (w 0x1cca391c83b0e49 0x20cc39c47258f86 0x1ce640f87448e67 0x28c200ec7e30039) (w 0x2c48e47458bb6 0x1c560e587148ecf 0x1dce17689eb1269 0x9a23bdc1cb0a4d))) (q (q (w 0xc5a3bec1cb1372 0x10cc21c84210656 0xafc3fd477f8936 0x95c5204783857a) (w 0x1d2c3be478584b2 0x6c441477d938a 0x1e2e46a8011002e 0x2acc3a686d904d1)) (q (w 0x160c31287930f1a 0x4b414147978396 0x1bac14147c985da 0x136400b47e98f42) (w 0x8ac31c482389a6 0x1794420c59d104f 0x10cc21c8851877a 0x2e0a434c49b1266)))) (q (q (q (w 0xcfc42d486d8b06 0x92c17d487190a6 0x21d63088a3d0cae 0x112420d83410ce5) (w 0x13143764879888a 0x168c42d44cb8996 0x221e12a87c890ff 0x222e15f82c50fc9)) (q (w 0x2022420c8410c69 0xef4420491d85da 0x24dc30889b98862 0xaf43b94a318936) (w 0x95434089348ee7 0x1d3c2904b8385da 0x2e762e68b9b8db6 0x160c0e5879704d2))) (q (q (w 0x2e86254863c973f 0x1e5e3cb85d1173d 0xc1a5cfc10f08ad 0x1c041904ba3855e) (w 0x148428f86c9039a 0x182424083fb07e6 0x27bc31485cb0b9a 0x1be43a589110ee2)) (q (w 0x2e962c183070dea 0x244429085cd0c45 0xfec1bc4ba78e96 0x2ad655a83789753) (w 0x1d1c28e86c503fd 0x1fc53a8ab51596 0xfe45654ab587f6 0x8a42ce4bab8b0a)))))) (q (q (q (q (q (w 0x2ebe257845a975b 0x29060f281eb1481 0x19ca5d8c6110cad 0x7a42a14bb38226) (w 0x27525dac5130b46 0xfe41cc49d58966 0x7a45b84bb787e6 0x52413f81fc9773)) (q (w 0x1684257865284ff 0xbe408c89289777 0x15c42b985c2977b 0x6d40d981f8977f) (w 0x2f0e35187769783 0x9fe36286a304fd 0x1d8637687610b21 0x2f16039806d0cf5))) (q (q (w 0xe624acc95909d5 0x172c2e485850b52 0x96c0898282978f 0x79c0f186d10cf6) (w 0x7fc0fe81cd038e 0x2f2e12e82829793 0x2f145e44bcd8226 0x136c3c54bc5979a)) (q (w 0x2f3e2eb82829793 0x2f460e1806b03fd 0x2f1a30ac6150c71 0x2f1e5e289d5176e) (w 0x474004c0090d2d 0x7fc5e6802901e2 0x1bac13f814b0292 0x10ca34bc6c50d46)))) (q (q (q (w 0x2f562548bd38212 0xc225ebc1e90a89 0xe2a5ecc0fb0216 0x43c4944bdb86a2) (w 0x2f762288457095e 0x18e25efc2f9102d 0xd344814be18782 0x2f96252898a97c7)) (q (w 0x19e25f3c10b0865 0x168c2a04be981c2 0x172a5f6c51317d7 0xde40ff8bef8a3a) (w 0x2fce03f8bf187f6 0x1c7a5fac1e70509 0x2fde46e8011002e 0x6cc0dc85211069))) (q (q (w 0x47608e8bb297f3 0x2ece3f583530fe5 0x184428b82610bdd 0xd5446888cb026a) (w 0x1074228845506a6 0x2ff608c828297f7 0x67a5ffc93d0d31 0x300e3d08c018d66)) (q (w 0x1bac494c93d1251 0x147a602c7470e76 0x21cc4428c078b06 0x235a604c30b0622) (w 0x302e2b885770c4a 0xcda606c60713dd 0x64c21b83bf0076 0x10745e94c0f8212))))) (q (q (q (q (w 0x149c03983209823 0x182c3134c1383fe 0x114215cc2b9182b 0xd4c2284c178bf6) (w 0x19ec3834c198bf6 0x306e185802b0642 0x148260ecbd50ff9 0x17542a24c1f8aea)) (q (w 0x308e08c88189843 0x188a60ac2b51829 0x240784c259582 0x13c02885448013) (w 0x309e289851e81e3 0x122a614c07f03f5 0x1b4c339873701c2 0x15cc32140e18e3a))) (q (q (w 0x183c3234c2b8aee 0x107421b4c2d85d2 0x307e2b88c1e985f 0x22560cac10c49) (w 0x1041894c31818e 0x30d660887de9867 0xb9e15a82e70601 0x2bd261bc0df04f9)) (q (w 0x5c3844af580da 0x7fa61cc0110036 0x260a61dc1cd00e6 0x7dc1424c3d883a) (w 0x19e4609825d0226 0x2f0433b86cf0e02 0x30c2089c07f1876 0x7f40a4814b009e)))) (q (q (q (w 0x42c38d4c139782 0x52c57681fe987f 0x30ce0dd8c3295db 0x1a8c3628c3b1825) (w 0xce425784529827 0x183e30786449883 0x310e21a83bb0959 0x311600b801b100d)) (q (w 0x1c72623c01b0629 0x23bc0a44c498e06 0x313617186549897 0x1c82627c1cd0a49) (w 0x229c00d8011002e 0x13bc50d837898a3 0xc1451381fc9437 0x2f142c68398944f))) (q (q (w 0x242c4888a450c46 0xc1437986f50dee 0xbbc30384bd0966 0x314c4ac898e98a7) (w 0x28b651684f092b3 0x314e34e86f70601 0xc1262acaf70295 0x4f41484c5796da)) (q (w 0x24a6485892898b3 0x7f262dc97109e1 0x1c4c1bc4c5d8eaa 0x17942184c5f8d3e) (w 0x318e252878a98c3 0x3062486c90d050d 0x1c2c1a44c19883a 0x19c4372890e98cb))))))))) (q (q (q (q (q (q (q (q (w 0x10d41dd83368ce3 0x3407d8c678866 0x31ae50f8a6c98d3 0x11440328c690269) (w 0x31b62fa841d08aa 0x31c662c8c6f827a 0x31ce40c84c111c5 0x115422880650269)) (q (w 0x31de18d837498eb 0x10c421a847913f5 0x31e6008833693f7 0x31ee21984350776) (w 0x29c263ec6eb0ebd 0xc02538c485058a 0x12cc3764a839506 0x19d435d44b3897a))) (q (q (w 0x31fe56985248ceb 0x2fde46e801b17ed 0x26d24fdc41d13f5 0x320e06f8c8188f2) (w 0x203a5cfc339173d 0x25cc2754c8585da 0x7a462e8544990f 0x197c4c64c898a26)) (q (w 0x27ec18d8a1a9917 0x5d4064800893f7 0x25c40cf814509d6 0x1bdc37d86af0d3a) (w 0xbb408c83050de6 0x99463784af138e 0x219c414806d00e6 0x46450049c780fe)))) (q (q (q (w 0x247440483051403 0x160c2e54c6f938e 0x28143b88bf2991b 0x2fce37b86f9148a) (w 0x13aa647c27f0609 0x1bf46474c9188f2 0x27ea647c4ef0e8e 0x31bc63883fb095e)) (q (w 0x10424e3cc59138e 0x23bc27749fb87b2 0x1572638c14b18df 0x7222dc45b0bd2) (w 0x147a649c1090216 0x181c4ac4c958e96 0xd341aa8c4692b3 0xeec24a8c44988f))) (q (q (w 0x42461a8be3086a 0x1f7c40a841d1286 0xd4c20e8bdc986b 0x274449e8bb51022) (w 0xbbc18286f31216 0x17d461a8c459036 0xb145d24c97901e 0x206432f8c449933)) (q (w 0x20144098c971932 0xc4a409c5f5101e 0x325e00d8c45802e 0x30963a589111849) (w 0x11e42c183050dea 0x42421a89b50636 0x2a9c2d84c9b883a 0x170c0f481e307e6))))) (q (q (q (q (w 0x242c3b882870b96 0xb0c18286f30df2 0x1f845d28583056a 0xbb464d87f50fce) (w 0x125464b4aa78232 0x42421a89b5064a 0x250c42487fb11b2 0x125461c4c97883a)) (q (w 0x42421a89b5064a 0x325c55388c10fe2 0x325e20e865f17c6 0x139464b8c1d0cd1) (w 0x2ecc5ee4c1d883a 0x1bcc2d1890b127a 0x2f54176830518ae 0x307431f84c10cd2))) (q (q (w 0xd9c2fa84e5083a 0xfcc55485b09767 0x170c0f481e3174a 0x30245fc8bbf0b96) (w 0x242c3a58771050e 0xc1437986f50df2 0x2ecc4094aa98b06 0xa0a5d9cc59138e)) (q (w 0x17445eec6f31216 0x193c2af4c1d8602 0x22f264bc3531832 0x233c43b88c91932) (w 0xa1c0f081e9192e 0xbb418286f31216 0x325e08c865f0bea 0x172c64dcac709d9)))) (q (q (q (w 0x325e3008c96993b 0x168433d8bb70b91 0x67c2af815f02b6 0x2fec46884af06a6) (w 0x24a25fdcbbf1112 0x2fea64fc2ed0982 0x79c64f88c71876 0xa1c0da81e103d2)) (q (w 0x1abc4858a450ee2 0xc1437986f70df2 0x19a408c813d05da 0x204c30085f5192e) (w 0x31644e38bb309ca 0x2ece20e89429027 0xc1a5fdc6090c45 0xb0c2c58c97958a))) (q (q (w 0x32864a98306993f 0x1214651c2c5192d 0xe42653c583194b 0x3ec6494ca9810a) (w 0x6fc53583a69927 0x24a2535c319062a 0x9240f9492985de 0x2b82655c55d0aae)) (q (w 0x270c20a4ae18d3a 0xf6c1c84cad8722 0x15f428b4caf995a 0x32ce37983049963) (w 0x32de1778cb59252 0xbb465cc1e911f1 0x32f640c88cf1977 0x32dc40d8cbb11a1)))))) (q (q (q (q (q (w 0x330607d8434997f 0x30d2661c1e9144d 0x2a9e31f8ca7154e 0x30d640c81191979) (w 0x322c21a85791889 0x6fc130827304ee 0x2f9442085ef0926 0x180c2b38cb10c22)) (q (w 0x22f408c8cba84e7 0x159c61a8aa7101e 0xdf46608314954f 0x30d65d9841d06aa) (w 0x2ecc5f18273154d 0x9ce2fa8603083a 0x322a553c24b0b79 0xbb447c4be197c2))) (q (q (w 0x31644098272988b 0x6409a4273938e 0x283c2288065186a 0xbb45544ca7883a) (w 0x27941824aa98232 0xabc5a349e58c0e 0x206c08c8cbe968f 0x4642d188109977)) (q (w 0x32ec1778cb718ae 0x329e09e8ca7095e 0x329a65dcc7d050d 0x204c301856704e6) (w 0x9ce62c89c70bea 0x170a4e3c46b0c39 0x109418b4ca78ee2 0x32fe3038642997b)))) (q (q (q (w 0xc142e5827f0eed 0x22ac1fd8bf30b06 0x223403f86030cbe 0x31642f882731142) (w 0x172c609877684ff 0xfec03f85831932 0x304c4aa88aa9827 0x2fcc23c8307055e)) (q (w 0x99413f8601156a 0x2234452886b18b2 0x296213fc2731142 0x223413f88ad17e6) (w 0x315a13fc2731142 0x1bda55ac4c105e6 0xf1c6284bf38eb2 0x10e41cc841f064a))) (q (q (w 0x11e4240847b0866 0x202a609c8a510d6 0x2284455863f1552 0x177c5834aa984e6) (w 0x424334860312b2 0x181c1778a710fda 0x31642728aa9115a 0x22ac452886b105a)) (q (w 0x44a4acc2731142 0x1b1434b874d15ea 0x1e4c3c686eb0d46 0x2eac1cc86090c46) (w 0x21ac13281091826 0x20b436887ed0b06 0x2cfc2d285a7114a 0x144c0f482b50586))))) (q (q (q (q (w 0x228c2c18c99174a 0x21ac62c89590ace 0x2284455827f114a 0x17c44af411384e6) (w 0x25660898c590d2f 0x24f45228771178d 0x1bcc37b86f91216 0x256445682ef060a)) (q (w 0x2284452886b105a 0x2e8c645495984e6 0x2cfc3af85810dfa 0x257e0f485131772) (w 0x29142a28bc518c9 0x1bdc036890b13a2 0xb8c1828a270de6 0x257c2d085a515fe))) (q (q (w 0x7a428985f10cbe 0x2ed45f9830492bf 0x257c4568aa985de 0x44c4ac85671146) (w 0x20b462c827f06ce 0x9cc45088a510d6 0x9fe08c880a8227 0x11424acc3dd0b7d)) (q (w 0x30da4afc41d186a 0x163428f4bab855e 0xbb4141458d863a 0xce42284bc58232) (w 0x2fce1de8336978f 0x68a609c0530691 0xa020d1c11905da 0xa1261ac2eb03da)))) (q (q (q (w 0x1b2c33c811d03de 0xdbc433411d8d9e 0x114261bc30d0616 0x46457e4c6589b6) (w 0x15462a8855895fb 0x33162f8863f0aae 0xd8a663c2bf0c49 0xc52664c54f07c2)) (q (w 0x126424680cd0022 0x332e0328431086a 0x1941ef844d06c1 0x333619481dc889b) (w 0x251a667c4030a19 0x1e624a3c5a30c0e 0x181c2aa4cd18dde 0x16f432a45558b46))) (q (q (w 0x24444f74cd38be2 0x2a266bc79919ab 0x88401b83c3030e 0x277a01bc0bf0186) (w 0x10e20c3c5830c0e 0x14b442042218936 0x277e66486528787 0x13b25acc05916b1)) (q (w 0x25b42224cd99226 0x29243cc496d89d6 0x10042e54a498c0e 0x3376043831699b7) (w 0xd8a66fc4011595 0x338622b845507be 0x1502671c5f5084a 0x192219ec5a5067a))))))) (q (q (q (q (q (q (w 0x2b1c2784ce58b46 0x14bc0ee4ce78b92 0xcac6664ce98082 0x29be5378628999b) (w 0x239a675c9a30a8d 0x160c5b34ced966e 0x155c06b855899df 0x33c625d84ee81af)) (q (w 0x1112679c5150a69 0x14542994cf5920a 0x333421c4cf78ac6 0x1cec2e78cf499f3) (w 0x13aa67ac4ef14be 0x145406b4a5d94ba 0xf5a67dc5f30ac6 0x24142d4833b07a2))) (q (q (w 0x25942a043d1927a 0x301e2898c0687af 0xe2267ec9650a89 0x10742184cff86a6) (w 0x340e2f88bb09a03 0x2c42682c3290861 0x1912588c90513a2 0x144c2904d078f2a)) (q (w 0x342e20c896c9a13 0xa02686c47b0962 0x111a687c1b5036e 0x1a9c0b24d118242) (w 0x14542f74d138d9e 0x345e17788889a2b 0x10ca68cc2bf0f2d 0x67a68dc431007e)))) (q (q (q (w 0x13043d086b305f2 0x3a40a24d1d921e 0x34865ec84329a3f 0x345e28586631a2d) (w 0x348e266892b0895 0x10cc692c0cf0611 0x349e23684731a36 0x34a625c82ef1255)) (q (w 0x2ae6185830d1571 0x54c2854d2b8e26 0xafc3778b209a5b 0x181c188830f04aa) (w 0x13345bc4b2185de 0xc3c186812d1682 0x34960808d2496f3 0x34be083832b0871))) (q (q (w 0x1f9a698c32910cd 0xc344a04d33857a 0xd3c2ab4941861e 0x21ca69ac5f70b66) (w 0x34de0e181d90a4a 0x4b4600cc010e61 0x248a69cc9410976 0x69c0b549238146)) (q (w 0x135420185089a77 0xc3c1868d229a7b 0x30042254d23825a 0x1962600c30f061a) (w 0x126c4424d3f89b2 0x6c00883089a83 0x35162fd84569a87 0x351e188830b05b5))))) (q (q (q (q (w 0x260a6a4c22903b5 0xc345eb49838bf6 0xca421a4d4b8622 0x9f412f81709a9b) (w 0x3546254863a9a9f 0x21da6a9c9051a21 0x41c1844beb97d6 0x1d2c2924d55819e)) (q (w 0x3566559826a9aaf 0x12a4490c9210c71 0x356e0b586110cbe 0x48452a84b91255) (w 0x5aa6aec30f061a 0x21ac20e8d1b0952 0x222417783091aba 0x17944904d5b9ab6))) (q (q (w 0xc24332849b1a36 0x20141768d389243 0x12a44da886b1abb 0x356c3e3816b0202) (w 0xc240ac892110de 0x356e2b388769243 0x1de26afcaa50ea5 0x3586188830f0c0a)) (q (w 0x3f40c9802f02ad 0x22046938920805f 0x358e203850c9243 0x115a6b2cab30ea5) (w 0x11526b3c45507be 0x126c4374d698bea 0x21f46b3801a9ad7 0x35b62fa80d501b6)))) (q (q (q (w 0x35b425280cf1369 0x322c53c88889adb 0x11e424f83c110de 0x10da6b7c30f061a) (w 0x35be6b7863b077a 0x194c29485b31961 0x197c64585ef0c06 0x29e425788890be2)) (q (w 0x36c187830d12de 0x5e206cc47901b2 0x35aa294c26b0d52 0x33c06d843301b2) (w 0x35b44358d6f0036 0x36606d80cf10fa 0x1aa606780db0f01 0x115422b83df09c1))) (q (q (w 0x22244028d2310d6 0x35406d82ef0d52 0x12944da46a99112 0x2ff26b5c01b14f3) (w 0x1bac49a4bfd84aa 0x1aa26b6c44b0e62 0x36606c85db0c22 0x29f2354c65f1a05)) (q (w 0x298c4a04d038ace 0x213c12a87c90dd2 0xa8c402816d05b2 0x115c1ef8d6a9283) (w 0x250443585f508aa 0x35406d80cf10fa 0x2204693892101b2 0xb2c074852881b3)))))) (q (q (q (q (q (w 0xeec21a452984aa 0x107462189b49243 0x248649084329283 0x10a621cc430865) (w 0x36c18b832b1a6e 0x209458788671886 0x1ca43a583110616 0x484351814900d6)) (q (w 0x1cc4356817b012e 0x21ac186830f1a22 0x14a44278bd91282 0x21bc442848502b2) (w 0x1f9c44282c50fce 0x310c06d816a812f 0x25e04b87c71a4a 0x107443581591ab9))) (q (q (w 0xb6c6b2826882f7 0x213c12a82bf0396 0x10d419a88730516 0x2214188830b02f6) (w 0xc246aa888101b2 0x1b6c3a7852482f7 0x250648889f08a53 0xafc4f8ca750e7a)) (q (w 0x34946a7884e9a4b 0xcd44398c330306 0x219c442843308f2 0x25c6aa84350656) (w 0x21bc1848d2701b2 0x3444695872c9a4b 0x21da69bc30d061e 0xe2c1a78d4f9a96)))) (q (q (q (w 0x129c278801107da 0x219c195843908f2 0x1cec0a4806b1a6e 0x1cb448286a30eb6) (w 0x21ac0908d110e62 0x21f41868d25083a 0x1f1c1848d55061e 0x349c06c809702f6)) (q (w 0xd64481417b90de 0x357626e8d689a4b 0x35ae69c888910d6 0x56417682bf18d6) (w 0x36c219847901aa 0xbb468e8d6a9adf 0x213c14587c70232 0x2014490801b1ade))) (q (q (w 0x35540bd80db01aa 0x349c0ac887d012e 0x21bc06c88851102 0x36e5ee8300812f) (w 0x5ee1a985671385 0x2f7615682a70cad 0x213a68ec607131d 0xdd26aac28b1642)) (q (w 0x4b46b64d6b8e26 0x135c402886b05da 0x35b6257830f061a 0x22243038cd11a39) (w 0xc4418784af1ada 0x18145c84cd184aa 0x1d5c37e86ef05fe 0x158c43b8d4b0ebe))))) (q (q (q (q (w 0x198c3cb88730c06 0x33446aa88890be2 0xa2c4278255057e 0x15025c8c311061e) (w 0xc342d1891b0f2a 0x2e444424d6f8622 0x2e46440809701b2 0x30026b8c2c51629)) (q (w 0x1f9a600c2f9099a 0x158c53e4d73893a 0x30245ca87529aeb 0x180c6bcc5631aef) (w 0xbbc5ca4d7b8be6 0x219c1a9886a9afb 0x29141438ae50242 0xc1437986f71216))) (q (q (w 0x19142d0855903c2 0x14546558d7d0f42 0x17cc6bd86011aee 0x1f1c1778d6f10ee) (w 0x36444286071722 0x4842254d7b9102 0xbbc4e58d1c9afb 0x35fe25788851397)) (q (w 0x35f6187830d1af9 0x17625fec2f917f9 0x181c188830f04aa 0x360624c84388bb3) (w 0x198c6c1c5f10c05 0x361e2b18c089b0b 0x274c6a54d8990ee 0x18145a74d8b9812)))) (q (q (q (w 0xc344e887790a82 0x346a5a7c311061e 0x354184816f093a 0x135c5ee841d16ea) (w 0x1d225bac6630be2 0xc346a9cc091aa6 0x2dd44358519061e 0x7a403f8c5c96eb)) (q (w 0x15a443b88671a96 0x2dd443986030ac6 0x35ec44485f10cc6 0x36404b8b910f8e) (w 0x317204bcd271102 0x158c43b8d4b03d2 0x1bac57e880481b3 0x2dd66a581e90ebe))) (q (q (w 0x11525c8c41d08a1 0x5c2693c45100ca 0x15a42b38517153a 0x17d469384710026) (w 0x27446a58d889af7 0xdd4387870d0e96 0x10746bd886700fe 0x25c185887d061a)) (q (w 0x2a7423881709b13 0x17d4009841d1a4e 0x3fc0b54d8d8a2e 0x11c41ad80171242) (w 0x4cc20e8d2708ae 0x4c43e8d890f8e 0x2a726c4c5f5012e 0x10c40b7832f0a2e)))))))) (q (q (q (q (q (q (q (w 0x5c53c84a501fe 0x4cc22b835f06b6 0x107469384710026 0x363404b45178bea) (w 0x1fc06c4a9d90fa 0x10746bd8867153a 0x25c6c485170f8e 0xef42ce40d990fa)) (q (w 0x12a46a884310a2f 0x5ac10482a3055a 0x11c406c856302e2 0x25c009841d1a4e) (w 0x114a06ccd890bea 0xbb41824a9d86b6 0x17d420e8d269af7 0x363635886e89b13))) (q (q (w 0x2bf46c7c2ed033e 0x37c6ac4d918232 0x5c6a589210ebe 0x213c1ad8255057e) (w 0x21f4099828b08ae 0x20126acc41d0bea 0x7a46ac87c71b22 0x363c5e24d59895e)) (q (w 0x5646ac4d8f8232 0x15026accd8908e2 0x22242d182ef0272 0xc343018d918cbe) (w 0x364e25785f50622 0x36426cac2ef1add 0x22126c8c311061a 0x25c6c48d591b26)))) (q (q (q (w 0xf942df4d5981b2 0x364e2ae855703e2 0x114c1ed8423002d 0x17d41c889c308ae) (w 0x13826cbc05900c6 0x11c42af864f07ca 0x180c22b8d2700c6 0x36662f4835f0bea)) (q (w 0x19943318d7f1111 0x17a46cc86031a4e 0x364c2294d7f8bea 0xd7c2ae806316d2) (w 0x17d45984b698bea 0xd7c6bf855d00c6 0x25c06c8d5910ee 0x18c22b40d98bea))) (q (q (w 0x195c2da82fa9ab3 0x2f740b884750ca6 0x198c2f980970026 0x1acc176819e97bb) (w 0x2014096844b0e62 0x564187830d095e 0x3644358bdd1aff 0x147c47d85c097bb)) (q (w 0x21cc433858307f6 0x168430185630ace 0xc2c3548659110a 0x282a6c9c5f30622) (w 0x147c433874b07f6 0x160c188830b0ace 0xa2c68c884e9417 0x36646a987c69b33))))) (q (q (q (q (w 0x2214187830d10e6 0x219c1ab896a9aa7 0x17cc28a8b591a6e 0x34de2cb81da92d7) (w 0xcbc2998d9b8a6e 0xaac2f78473002e 0x192c4b587c70516 0x354c28a8cfb0b66)) (q (w 0x21ac04b800b10fa 0x2f7443785f301b2 0x282c43942ab8cbe 0x197c44282ab0ac6) (w 0x2012155cbdd10de 0xaac6c982e31a72 0x21bc06c886b02b2 0x34ac5a4496b97ba))) (q (q (w 0xc3c186856710ce 0x282c15586029417 0x2f74437896b095e 0xaae2f980d910d6) (w 0x213a2ecc5d9109d 0x33ec14588731a8e 0x192409085a10f8e 0x1d2c3cf82ef1256)) (q (w 0x295425c872914c6 0x2d26187830d12d7 0xe425eec2ef1aed 0x155c0f88d2b92b2) (w 0x2f7428a8b2916b2 0x22242f9856706ae 0xdd44838d109a73 0xa2c3e38d9380fe)))) (q (q (q (w 0x3676185830f061a 0x2c844278d3910ce 0x2d244378665110a 0x1d246c34b499112) (w 0x221430387790c06 0x9542f98311061e 0x824254816e9b0f 0x18dc23683c10b3a)) (q (w 0x358413482af0c72 0xb6c3a987491566 0x180c2b188730396 0x9542f983110616) (w 0x219c6ce884f1b0e 0xaac4448b491a06 0x36443580970026 0x22143038d9482df))) (q (q (w 0xaae33186651112 0x8842ef852d0c05 0xfb41b74b499266 0x11b424e816a9ac3) (w 0x334a6c3c86f0026 0x138c10782ad054e 0x143c23883db02e2 0x141a153c0130a16)) (q (w 0xe8c1cf84710826 0x141a156cd3b0356 0x1cb43898d7f1ac2 0xa9c15687c71a22) (w 0xc341b382ab1b0e 0x21bc009830b061e 0x195a153c86b10ee 0x17c4156c653154e)))))) (q (q (q (q (q (w 0x104c60088888827 0x1024201801708ea 0x56443e8d7f0a0e 0x4b4153886710de) (w 0x2222238c86b100a 0x100c286882316f2 0x12840c08885002e 0x11c4236816b0946)) (q (w 0x219c437801310fa 0x5ae4358805054e 0x19944448b791109 0x21ac402816b0cc6) (w 0x1bac50a416b90de 0x15242e881818ebe 0xc4418685a31ade 0x362a153c2ef03d2))) (q (q (w 0x5ac04b44718ad2 0x352a04bc16f01b2 0xc34688416b8eb6 0x5ac3964475861e) (w 0xc3c25d844b02d7 0x21ac402812d061a 0x25c0b7887701b2 0x36612a826a812f)) (q (w 0x5be43383fb186d 0x2f922a4c1f500d1 0x3fc4de4aa7883a 0x10ca669c41d1803) (w 0xe3a239c47308da 0x17946934d3b86ae 0x2de44024d618bb6 0x23944ca87c89aff)))) (q (q (q (w 0xb141804d87900a 0x25e04b88809b17 0x40c6cac3290871 0x98421280dc9b3f) (w 0x10ca06ec13101ea 0x5c6a140f58842 0x4cc54e4d4390fa 0x3686116859e953b)) (q (w 0x350a6d1c4211a99 0x11da6d2c4d109aa 0x19626d3c4d30c2e 0x305a6d4c3db07ba) (w 0x305e1ac841d09aa 0xee421885e50c69 0x107c4eb4dab876a 0x22124ebcdab1a86))) (q (q (w 0x198c33288891aaa 0x22126aac4990a0e 0x198c33288891642 0x138c0a98a789643) (w 0x143c6688d6d110a 0x1264145884f1642 0x33461cf839b1aaa 0x33446aac2650519)) (q (w 0x2c3c4334d6d9102 0x51406f8439064a 0x48439886a30932 0x35f666887c71afa) (w 0x22140a08bff1a39 0xef4433863d00fe 0x37c13c8431064a 0x46424c89b5083a))))) (q (q (q (q (w 0x21ac26b88051112 0x12bc66887c71afa 0xb0c11a8d1297ff 0x2bf40d1819f058a) (w 0x201408c88e505ce 0x1e8437e86eb0d66 0x222444282ef1a3a 0x12bc5ff86630cca)) (q (w 0xe5c003887b1042 0x2222173ccd10f8e 0x2ffe440866314b2 0xb1463581750289) (w 0x1a94057819d02ca 0xe5434982030d1e 0x1c002887b1042 0xb0c5484005872e))) (q (q (w 0x160c0e981fe800f 0x1e40a08c830c46 0x1c36580050d6e 0x2bf4322825b046e) (w 0x2444522869d178a 0x1bdc357890b127a 0x21ac5ff86f30dea 0x21ec410811916f2)) (q (w 0x221430382ef0006 0x220433188890cca 0x35b466887c7100a 0x126428340039102) (w 0x35b442782e70006 0x2d3c43b40039102 0x189c2b188890ba2 0x244430f8c0914da)))) (q (q (q (w 0xb1418386f50e96 0x35cc28384791a82 0x36744358da50a0e 0x352c43b856710ce) (w 0x69c146400593a2 0x2bc24e850e815f 0x1d4c55982691a66 0x213c12a82db0396)) (q (w 0x21dc2b18873000a 0x2204188830b1a96 0x2222002c9d10006 0x2be2f885f317d6) (w 0x2204188830d000a 0xbbc141400593a2 0xc34057416584aa 0x274400286030622))) (q (q (w 0x29f444040059102 0x2bc1538876815f 0x2bc2f88888815f 0x80e44080af8c06) (w 0xb9e1458b750f8d 0x1bac4278a371009 0xb9c0f48d4b0ebe 0x369463642e79102)) (q (w 0x213c6ce828b10d6 0x158c433887305b6 0x80c17388770ace 0xc4418580050e92) (w 0x21aa002c0031102 0x167a101cda51afe 0x181c6b742e78456 0x36746984395910a))))))) (q (q (q (q (q (q (w 0x2f7443e85151486 0xbbc1ca88771af2 0x198c4448b21109e 0x220400286650006) (w 0x350c4128744872f 0x14545b48cab06b2 0x21dc2f98d7917ba 0xe5c43582ef072a)) (q (w 0x1433188890cca 0x11da352c0031102 0x108c3528745891a 0x2da465583591a86) (w 0x2f7428a839710d6 0xe5443b85f31af2 0x222444282ef0406 0xc00286630cca))) (q (q (w 0x2222001c881012e 0x107c6d38d210bb2 0xc2c18683711526 0xfb403f848d012e) (w 0x108c69340058006 0x344448383708407 0x1fc002820310d6 0xfb4185830f061a)) (q (w 0xafc6c340058006 0x107c4a8884f04aa 0xdc6101886b091a 0x346c21980f70611) (w 0x1f1c1b8848d083e 0x356a002c867000a 0xdec655437188e2 0x2f7443b8a431a72)))) (q (q (q (w 0x180c3318889054e 0x220443e800506e2 0x21da002c61f0006 0x7f46a581e10ac2) (w 0x1c5c38686c513a2 0x219c3d5807d06e6 0x100c20383dd07b2 0xc2c18680051a86)) (q (w 0x3022002c00307da 0x352c0f088771652 0x1b143a589d103fa 0xdcc38b870f0e1a) (w 0xf6443387ab00fa 0xc346a18403080e 0xe5630f83ed0616 0x142f185e90e89))) (q (q (w 0x22040018395012e 0x176c2ef8744800b 0x22041ca8005012e 0x178c42040058006) (w 0x78443b8b290ac2 0x1b144e881fd1a96 0x1f41b987170e1a 0xf741ec88670f56)) (q (w 0xc346a18403080e 0xe5633283ed0616 0x126c1ca83a313ad 0x22143328003012e) (w 0x17121cac881000a 0x16042d18d4b1346 0x220433283ed0c6a 0x352c03e8c5c872f))))) (q (q (q (q (w 0x100c20388670f56 0x7a41cb848f1a86 0x17c42f9888910ee 0x1444283950bb6) (w 0x348a002c0031102 0x134c444880505f2 0x36941ed886b1a86 0x30da002c003000a)) (q (w 0xe5e3ae83959526 0x3024238c3b71b55 0x27446a5887719ee 0xdcc387870d0e96) (w 0x2204185830d00fa 0x219c1dc83b507da 0x1420687ab0812 0x33dc6bb43738006))) (q (q (w 0x13e468b82ab10ee 0xee41b986650a0a 0xc00283b7076a 0x2ae443740039102) (w 0x353a002c7130006 0x1d6c00288670ace 0x1f1c23a8112800b 0xaae001886f0516)) (q (w 0x1d5c3a58d47109e 0x15a443b88731a96 0xdce002872d0ace 0x16002872d0555) (w 0x21dc155c3971a95 0x219c1fd80050ac6 0x16001886f06e6 0xdcc43383fb0555)))) (q (q (q (w 0x1d42155c00310de 0x158c43982db072a 0x1442782ab10ee 0x219c1fd83110616) (w 0x2bc001886f06e6 0xa9c4b58876800b 0xc437830f061a 0x34c5ac8308815f)) (q (w 0x33e42188393007a 0x290c11483c10772 0x21f41948a2b19ee 0x197c2f88d530a2a) (w 0x2be00280af1112 0x5ba153c2bf04d1 0x21bc3968713015e 0xc3450584430006))) (q (q (w 0x2be001886f061e 0xc3c186816b0885 0x2012057c0af10ee 0xc43780af0976) (w 0x346c0668308815f 0x11e422a8d27136a 0x17d42778a75095e 0xc2c1868acd083a)) (q (w 0x21bc057886b10ce 0x1bcc183416b8006 0x11e458f416f857e 0xca46a6843101be) (w 0xc43782bf083a 0xaae0b580af10d6 0x349c1e084db1a85 0x10c413d8bd90a76)))))) (q (q (q (q (w 0x10741948be31a9a 0x213a1cac5f506e7 0x21ac33483950556 0xc30f816b015e) (w 0x136c10142ab800a 0xc9407c8d430612 0x26d42188d1b0fce 0x2f8c5378479090a)) (q (w 0x187c33482bf083a 0x1415588730b06 0x21ac001886f0bea 0x213a1cac16b015e) (w 0x36643e383951026 0xc43782ab10e6 0xdc4057886b000a 0x9ca0b5c61f02d6))) (q (q (w 0x17d414587c706e6 0x2bc43583710cd2 0x21bc0b583fb10ce 0xaae00280030c3e) (w 0x15121b9c13d0519 0x213c0f4816f13a2 0xc4418688770556 0x32ac28a827282df)) (q (w 0x23c04287c7051a 0xdc40b783530722 0x10041fd87ab10ce 0x21bc30f816b07da) (w 0x2bc43585f50006 0x12bc0878cb682d7 0x107460c898302df 0x21ac002865f1112)))) (q (q (w 0x9ce0b58885015e 0x1572155c4251305 0xd4c2fa8cab1b2e 0x12bc6c843118ace) (w 0x17d420e845106e3 0x2214002827310ee 0xe56057886b02d6 0x184c249837108ed)) (q (w 0x10741ca834d1a86 0x25c1398877154e 0x5ac44280af10d6 0x2e5438b4097800a) (w 0xfec1778c37015f 0x25c001886f10ce 0x5ac442865f1112 0x3800a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2039875),(3,208915598884909),(4,163423802475829895813851561988),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(23,66497856775238581711192197),(27,66800826099900788803485832),(58,1261048031395127301),(74,900810645385060486),(76,25942836127355921462632720756362311845709443399697),(79,7674552683927042113669),(87,2695230),(101,129660319644891343849947155),(107,75264709141079201391853665),(108,169328817643540),(109,34088887402518),(110,968373436022988947),(112,1382790497486574173689316830798016512346079236),(120,1612345298024325127),(122,14765162643),(137,1026920227353051161),(142,3456759802610970293227335504126470134083764228),(155,14362542231),(156,1616862092597116990),(178,170432825565206),(179,9224371956933029240979),(183,14966513791),(189,9187518998432538239112),(191,102265387180181),(192,197370860421158),(195,572025879535591486),(204,703178657696796512912113115156),(209,1288081172555046926),(216,80273342496803),(233,10773348927599370608644),(237,98967590576260),(238,125355869642884),(239,125356406513796),(249,11678310534),(250,15436464295),(257,1108007568822427783),(272,139103322013844),(286,15680227892700144517134),(287,11879637126),(305,102266662445202),(319,117653515739159),(324,15643410979491829563423),(334,126035017979635242799349786),(339,1387177408264028196),(341,1040449724912681107),(342,77380661420849021262217422),(348,1711436584052023325),(361,9335106447525364908189),(363,9335106447525834768546),(365,1603336999258325045),(367,1135011022027194523),(371,138554371571901),(385,563005484933038140),(388,80273342496835),(392,9187532518028922773705),(393,887298196832829572),(394,896305396087570564),(395,950348591616016516),(396,124804368744580),(400,1459208065542299652),(401,1459221259950268420),(411,1026932878649892996),(414,1612345298024783945),(420,12027664488512367419398),(421,12027736546106405347334),(432,963883583378350214),(433,1035941177416278150),(434,1035945575865442438),(437,1657385140911398921),(441,1474585),(460,15053020595190753755202),(462,923326993851793540),(464,932334193106534532),(466,986377388634980484),(467,119860593524899),(481,633901773896644844117984641221),(488,124826276771591383612514377),(491,1544795152240623686),(521,77380661420850670529659086),(550,122608969900183),(553,122060220711062),(556,1013428127551529110),(557,609136625549340423124380074134),(562,124826092304153396034289690),(568,140754468610253),(569,14698111124),(601,122408425186410819356295234),(613,122407650373614628820762655),(651,130307430326444),(660,1391667816771911716),(676,69520540322203174593167495),(680,616568497283720817802066059390),(681,14765162565),(682,572025879401390174),(710,13134644785966536564809),(712,13429788191944442740780),(717,138554371768524),(718,130307430383788),(719,138554371571884),(727,2576140873485644109582156943425570),(728,13503584176538181550126),(733,139654017630382),(734,131407076245678),(735,139654017433774),(775,1720444884026376251),(778,1153060607593251003),(782,1144052860663316666),(812,1153061708313116862),(813,15302172813),(823,14351864145614343290884),(824,4686035998004511760409),(825,14647012050793696116740),(826,163281637883942),(827,14352044302795457003554),(828,14942159955973048942596),(829,15089733908562725355524),(830,7748447747163028619411),(831,15790975927630359339028),(832,1400652473018236948),(833,21475876895),(834,21475860509),(835,21542830160),(836,3579091736498750930966),(837,3350793),(840,3514641),(841,14499618255385133416482),(843,140204713124072),(846,3449113),(848,3514649),(849,3547417),(851,3318043),(852,1148557009912316094),(853,3514653),(854,3547421),(855,3383583),(856,3514655),(857,3547423),(859,3252517),(863,24698003566),(864,163279154626568),(866,3547433),(867,124826092160020613624643610),(868,14352044320389790793794),(869,14610298719827390726178),(870,14499618272979467206722),(871,14905446625006743552034),(872,15089914065743839068194),(873,14794766178158820032578),(875,3137893),(876,1603340847750209572),(879,14056905428455328612372),(880,2548009),(882,3137847),(885,3547447),(886,14942340130748496445506),(887,1878068121400131634),(888,80273342496875),(894,3547457),(895,3252549),(897,3252551),(898,3318085),(900,1026900988382969956),(904,22079701072),(905,3481929),(906,13135468948546837192724),(908,900800198816596040),(909,1134987379439861884),(910,14610298737421724516418),(911,1143994578694602878),(912,963850593599782998),(913,1035908187637710950),(914,684627416702812184),(915,53332488618046),(917,3137879),(919,31133049957880832490520598),(921,1008886589873487968),(924,810728206269186100),(929,62870046267194771252543621),(933,3416421),(934,3449189),(935,3481957),(938,2941225),(940,3449191),(941,3481959),(944,2515288693821595319438654726225964),(947,38884340957047103400135936313234882695),(952,3481969),(953,47832312832029),(956,1860053722890649650),(957,1603340847750348853),(958,1878056574514593845),(959,9335065921724982919302),(960,139103322128532),(961,138548934582325),(962,2150098842092411620113824656441348),(964,1265544484197122068),(965,136354073264332),(970,3137895),(971,68726255222837),(977,684626313096658953),(982,109960826658825),(996,170430141186079),(1012,210560637878294),(1027,80273342496798),(1041,9408893443614701092999),(1043,9445872513899875238061),(1056,9445872513899271258316),(1064,77380587575316034992365765),(1076,1153060608130424980),(1078,1657393389127671825),(1080,8486403092793753395252),(1082,9445881522749001416890),(1084,8052963392049551181626759792738308),(1087,1035926878865449012),(1089,136349240836228),(1091,170430141210655),(1093,98966516506685),(1138,21475328031),(1139,12618036868861838114889),(1140,12618036870511105556559),(1141,139104865722396),(1142,9335178537559155777589),(1143,2892057),(1144,1720444885033271358),(1145,1720444885033271327),(1146,6383316631413488566420),(1147,115465033918152339079282710),(1148,4161060886),(1149,3023205),(1150,3468379737509561810952),(1151,3579060201952221798408),(1152,12618009843414641926169),(1153,1148536116574019782),(1154,3383639),(1156,463922444504735766),(1157,3383607),(1158,279244069295800328),(1159,1720444885033295903),(1160,3416445),(1161,3121505),(1162,37783433354953239219109968),(1163,170428463464495),(1164,1071984270166614182),(1165,1720444884832018494),(1166,13422362687),(1167,1153061708313116883),(1168,14094540948),(1169,544759511306622050728527675525),(1170,2810137),(1171,1265563178176757782),(1172,227057674731542),(1173,1544804497485185046),(1174,1540282755446104086),(1175,180871340670984),(1176,16846127252),(1177,1153060608667254932),(1178,1396163717401845791),(1179,1153061709319864540),(1180,1148539965200285846),(1181,1724930340168548422),(1182,3383679),(1183,3137917),(1184,1878069770868981820),(1185,115462211281029),(1186,3121521),(1187,4686036004056188289104),(1188,1387154318519672857),(1189,1148557009912430812),(1190,8707854093673433104436),(1191,1612349146651205702),(1192,120960373399705),(1193,3121473),(1194,1153061709319733436),(1195,2892087),(1196,139654017458350),(1197,210562987049040),(1198,9408979012007419617453),(1199,74357535088955371162083490),(1200,8264708866751494619208),(1201,3121461),(1202,2941271),(1203,2548021),(1204,1049422282772512792),(1206,3579091739247999860758),(1207,3579091739247999860806),(1208,3514721),(1209,2892097),(1210,176478126587984),(1211,436900846270660668),(1212,2629941),(1213,20737146940),(1214,1932097572764876880),(1215,4686035998008136040479),(1216,1878030185027371028),(1217,1040449725517078678),(1218,1720444884026638419),(1219,7933005284632488460420),(1220,900767759061950487),(1221,120960373596361),(1222,1153061709319864508),(1223,210015244730462),(1224,2810177),(1225,1148557008301686972),(1226,2629943),(1227,8523235366),(1228,84122639171612),(1229,120960038019220),(1230,1026938371174146134),(1231,136905774579798),(1232,3137905),(1233,3023207),(1234,136349710721076),(1235,2547774),(1236,1143998427991883828),(1237,905331839077220404),(1238,23958749264),(1239,2150158270771006118241827568320546),(1240,896315842521899142),(1241,720662262310944904),(1242,14765711508),(1243,572010484829044774),(1244,77380587633867778487451858),(1245,9445872513898734067869),(1246,139102315061396),(1247,125908846542981),(1248,2891838),(1249,1044947826982305928),(1250,3416373),(1251,1144052860663341242),(1252,3137857),(1253,8523849822),(1254,2531388),(1255,725165861937872926),(1256,3383655),(1257,2941285),(1258,1720444883154198590),(1260,1153045210403151953),(1261,140204712927420),(1262,572017632124469310),(1263,5192928283521803745930055792517254),(1264,9445872513899069612189),(1265,1396255530917732390),(1266,69827377815614),(1267,1008875042450612262),(1268,810701265616691252),(1269,20871364668),(1270,1711436584656273437),(1271,1711436586065633340),(1272,4612140935322240884796),(1273,3121509),(1274,32988905898004),(1275,55529364168724),(1276,14020088513049399885853),(1277,1008921229187940551),(1278,9076816019291618558130),(1279,14430011540),(1280,176473696837640),(1281,112713432014996),(1282,3449161),(1283,1044961022799618212),(1284,138546787311639),(1286,141304157438079),(1287,135254830145686),(1288,1144038015242321948),(1289,139098758217875),(1290,170432825540646),(1291,32988905914399),(1292,69823015305254),(1293,3579091732649990455304),(1294,175932061483032),(1295,25568985148),(1296,2531625),(1297,20736950308),(1298,454896551270432806),(1299,4161060872),(1300,77682819070750988749389972),(1301,1044961022799585444),(1302,3579082725450735730696),(1303,684600476050317336),(1304,9445881522747793481938),(1305,10201063448),(1306,19865575462),(1308,14094467165),(1309,3579091732649990471688),(1310,9445881522749001547998),(1311,1013423728967811229),(1312,2150190453584585897408795909439492),(1313,76170960756909156876255428),(1314,3449129),(1315,4612235510914549940301),(1316,1724948484660625468),(1317,1589839396126556220),(1318,279256165802983460),(1319,76170960756909156876255365),(1320,169328817643556),(1321,1603349094557589540),(1322,12618144956902162448454),(1323,9335097462319832735940),(1324,2621567),(1325,170428463489062),(1326,4686022487209388245054),(1327,572024229395562527),(1328,17046683711),(1329,3514711),(1330,9445746396615486808224),(1331,162734499340326),(1332,170432825565222),(1333,5132058759699407531524040141357188),(1334,1711437685778513980),(1335,4612172460519632535612),(1336,563017030140674077),(1337,279256165802983444),(1338,193520556802121),(1339,4612235510914550038588),(1340,139102650998932),(1341,1044961022799282309),(1342,140754200363239),(1343,571978045477560328),(1344,1148555905367113890),(1345,563017030878871612),(1346,68727664902197),(1347,40134724755476),(1348,1540282755446259737),(1349,188569599918102),(1350,1711436586065633372),(1351,1711436584052031539),(1353,3514697),(1354,2695465),(1355,360328107061985288),(1356,436889300727283720),(1357,226505905651804),(1358,999917328669024391),(1359,1540278906014556182),(1360,1026930674592751688),(1361,153933305790481),(1362,29058449444),(1363,139102650998985),(1364,8523669605),(1365,6641476438213530296372),(1366,238048428572710),(1367,1477234008990990344),(1368,1477234008990990361),(1369,3547445),(1370,69826371133471),(1371,1044961022798503973),(1373,170430946590758),(1374,9408965512754617892927),(1375,1711436585126035539),(1376,114861087508179586625601596),(1377,8633927506343123763357),(1378,1445724207111176252),(1379,3023201),(1380,23690313808),(1381,59380138213456),(1383,9482747975546707083364),(1384,2531609),(1385,2924841),(1386,2695449),(1387,139654017376430),(1388,436889300727177236),(1389,233098142990344),(1390,227057674731558),(1391,3375231),(1392,2302014),(1393,9335097462319832473764),(1394,162732620169241),(1395,1720444882952634419),(1396,3407932),(1397,3481897),(1398,19792887185416),(1399,3210102802481169088534),(1400,68723033817119),(1401,20892398829576),(1402,18790686727),(1403,2629913),(1404,32987026735124),(1405,153941762547737),(1406,170426852696089),(1407,9445881522749001547966),(1408,170437120409622),(1409,1265540635704983572),(1410,32987026735112),(1411,14094073949),(1412,14093623317),(1413,68726255165478),(1414,40136201150486),(1415,153936527040534),(1416,15237506057473788264470),(1417,900818888030822452),(1418,69827377725500),(1419,1261037034399662085),(1420,68723637919782),(1421,1008859098927800343),(1422,15385147558008749203476),(1425,15033172031),(1426,1720444884832018526),(1427,17613853160286055090968586459025743899),(1428,1121523316177813670),(1429,77077839598069161934553250),(1430,9076811512392852299974),(1431,1108009218089869510),(1432,135254360244374),(1433,170430141087775),(1434,66497856833789775383339156),(1435,1612345297018077222),(1436,59378527404049),(1437,24092983404),(1438,27649753168),(1439,495455339551670310),(1440,1720444885033213983),(1441,23958765676),(1442,1612356293946564678),(1443,1153060609605869629),(1444,633901773859715322775500120212),(1445,9445746397715937624221),(1446,9076838540031285583911),(1448,1144052858179518559),(1449,108211478892374323542409238),(1450,1153060608667295932),(1451,12819161239),(1452,9076843046387410083975),(1453,115461875736729),(1454,563017030879117392),(1455,1477288985042165768),(1456,118210654806169),(1457,9445800442560800989344),(1458,1013430327111630998),(1459,572025879401300048),(1460,75264192600716641195188359),(1461,1135011021691650204),(1462,1445725306757038142),(1463,572013783833608223),(1464,1612349146651205670),(1465,8560329696077853819015),(1467,14362534021),(1469,572013783363846175),(1470,202318663221351),(1471,29058646076),(1472,25703202876),(1473,391846156487090196),(1474,66497856797758229383905413),(1475,13208332683068834390054),(1476,1139540462862303355),(1477,6494006103054195196039),(1478,1135033560404377661),(1479,1135017067729715261),(1480,135254830145734),(1481,93701196901652660139024406),(1482,3547198),(1483,69827377684511),(1484,140754200363223),(1485,1391671665264181284),(1486,1391679912071176228),(1487,1108003719926571031),(1488,1153060608666992797),(1489,2621629),(1490,4612163455519736479804),(1491,15385147566807594008612),(1492,1477234008990973960),(1493,815249400095285269),(1494,130307430383781),(1495,9076766473646993752159),(1496,9445881522749001416894),(1497,118210990350469),(1498,196821105041509),(1499,15053020599039849799746),(1500,196819964190821),(1501,9445881521099733065823),(1502,14094708658023879139353),(1503,3014763),(1504,2424867),(1505,3023129),(1507,1108007568553951303),(1508,9408956492909435797708),(1509,170428463235091),(1510,170428463259667),(1511,170429872848918),(1512,19865575561),(1513,120960373399709),(1514,139102315258013),(1515,196819494387782),(1517,7674777890300112208007),(1519,16644038719),(1520,77380661434362020442513596),(1521,1148536116574019785),(1522,139102315454665),(1523,120960373399685),(1524,1002751380351690879196421210116),(1526,1612358492500041798),(1527,1657380193578819621),(1528,111233277801779259087855624),(1529,1067478469435760772),(1530,170427657928711),(1531,1144034165945630846),(1532,195728371449891),(1533,1711436585126035547),(1534,1396185707030241305),(1536,139102315061401),(1537,14130629332913430413334),(1538,1589840493758890006),(1539,1603350193733673028),(1541,208924121587772),(1542,1711437685778587708),(1543,564567156582745544208336289949),(1544,120960708944029),(1545,12027664488512367419431),(1546,208915598639163),(1547,127008694264015),(1548,127008492937417),(1549,22972247214591635890520070),(1550,67624126349334),(1551,195720251220004),(1552,1612345296145506342),(1553,138546786803735),(1554,15385147566807594008644),(1555,1603340847884836932),(1556,1333105624426512409),(1557,210015244607582),(1558,210015244501051),(1559,120960709066900),(1560,163423802475829896913564516356),(1561,108312969494662),(1562,170431214927919),(1564,8634103167071704154212),(1565,162734499110917),(1566,1108012516356202646),(1567,9297974246605583335548),(1568,118207567093831),(1569,9298167939327006572692),(1570,2550390806),(1571,579421832775745762476176982148),(1572,12064648055249806393410),(1573,194065480204296),(1574,9445881521099734106175),(1575,1603336999258324997),(1576,981902380337037398),(1577,18858098748),(1578,176473294143496),(1579,69826371108926),(1580,2031641),(1581,235851754471504),(1583,1265555480655724552),(1584,16846127300),(1585,1139547059999424718),(1586,9408947483511157833926),(1587,1026936177184374916),(1588,1026936177184645267),(1591,154487894032464),(1592,3579091732646768836616),(1593,1144052852139499615),(1594,9076798001593969737874),(1595,1477288984572379144),(1596,70730573144651400432124101),(1597,70730573144653599589597332),(1598,2941239),(1599,1337624621243465764),(1600,14429618269),(1601,14429167637),(1602,15301640255),(1603,176478126587996),(1604,56631627399176),(1605,1148557009912430780),(1606,202318528946256),(1607,436900846270357512),(1608,193528878342238),(1609,99515802632220),(1610,1878060425020194884),(1611,68726725247036),(1612,4612163455519736479773),(1613,1661881595122647120),(1614,486442092378947664),(1615,8389361709),(1616,3121212),(1617,68726725247005),(1618,68726725287965),(1619,28522168428),(1620,8560226109437932347527),(1621,9076843046387410583686),(1622,70125962606845551457730696),(1623,70125962683406745123029128),(1624,15436906723),(1625,3375166),(1626,69825297104918),(1627,8523595798),(1628,6912720918),(1629,197366498246678),(1630,968389929234120836),(1631,1720444885033402462),(1632,115461875736723),(1633,6912720904),(1634,9408961004756541432034),(1635,1711436586065690677),(1636,1076488417469587590),(1637,579423948211471653439678988439),(1638,110514140446885),(1639,9445746397715132653728),(1641,139102650605721),(1642,1878069772278341692),(1643,1724947384947744828),(1644,1715924790651093072),(1645,202317388062737),(1646,63778253305456582278062212),(1647,59380138213393),(1648,74357424376962982666748038),(1649,75264118741668453634171014),(1650,1720444883556876350),(1651,60479649841232),(1652,128106326491301),(1653,1661888742552027174),(1654,886468435086361993005006110758),(1655,572025878931538000),(1656,1585320400987488287),(1657,1062977070912282788),(1658,38386973864500975047532566),(1659,1121526065091354820),(1660,990902430484177044),(1661,1121527164602982497),(1662,1544791303614152742),(1663,8560329699926614810820),(1664,14765711556),(1665,140754200355017),(1666,125908847050953),(1667,1616862093402554430),(1668,1603340847884836900),(1669,3579091739248268337174),(1670,563003285842878486),(1671,20804255779),(1672,1540278906820018201),(1674,9224480049372071608498),(1676,8389435445),(1677,14765670533),(1678,210015244755038),(1679,1261037034668236822),(1682,1148544913002610895),(1683,1108007568553951367),(1684,1544804497686716438),(1685,76775608134141813517041800),(1686,9445746397716004675733),(1687,120959769223301),(1690,9408884439714182586569),(1691,8744788127965018103940),(1693,8560329692229227577479),(1694,8302025743298712903840),(1695,9445881514501254799550),(1698,1040449725517054102),(1700,130304208838788),(1702,125908175888532),(1704,1139548160517439645),(1706,1245237),(1707,1878056576527925284),(1708,9076766473646993891463),(1710,9408960992110681120918),(1711,23958175780),(1712,138003609215111),(1713,9445746397715132317841),(1714,2924853),(1715,1108003719927685270),(1716,1121518367436062870),(1717,1914069978505052168),(1720,69827377725469),(1722,140754200355045),(1725,2621471),(1728,123708817047700),(1729,140754603155688),(1730,140204444549345),(1732,136904097587335),(1733,175930249560093),(1734,2547999),(1735,423365854844108825),(1737,3210102804131778953241),(1738,125908846977172),(1741,586853704768434610782174871684),(1743,1031445274437263513),(1744,138554371571853),(1745,125907571474579),(1747,9408852908469007302810),(1748,1153061706366836926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739529,get4 s2739529 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739529 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc42002c95b0c91 0x7a44db40978a2a 0xe001888082d7 0xe2a139c3290711) (w 0x4cc229808707b6 0xe56043815686e3 0x11421cbc4bb09d5 0x40c4da447586c6)) (q (w 0x17161948d008a0b 0x14ca2ecc42308a9 0x1a962f485371a92 0x10c2386c0f71b45) (w 0x198449b47458936 0xe7c27047ab8936 0x204e1718b948f8f 0xc3c18684bb0885))) (q (q (w 0x21ce11381da9043 0xe2a43dc2bf0601 0x24b414249078116 0x11541af8cbc92d7) (w 0xe624dbc5fb08a6 0x30f24ebc3b308be 0x1040ed4a0b8bf6 0x5c00d8724946f)) (q (w 0x19f2548c7d70022 0x5a55cc42101f6 0xa0a566c4030812 0x24144858121125a) (w 0x8ac14f8216963f 0x98a590c6390c6a 0x275a5a7c0d104ee 0x9ac31280290cf6)))) (q (q (q (w 0x9aa4ebc2690c4e 0x108c63247858f0a 0xb2c4fc4b758bf2 0x12644c549f98c0e) (w 0x2fd25bcc5e91317 0x1b3c33c8b95825e 0x28543708bc0978b 0x12e447b4bd99096)) (q (w 0x2bf43ff4bdd85de 0x6d45e086bb1216 0x2f025f5c28b0f82 0x20e419f85450eaa) (w 0x2fd60dc81b50ac6 0xa9e0d981b7054d 0x265a5ffca9506f1 0xa9a4cbc1b7036a))) (q (q (w 0xa2c40e82bf139a 0x265c425865f108e 0x12141628a76932f 0x30266298144939b) (w 0x30de03f833f11fd 0x160c5fc89f30c45 0x6d46144bf9906a 0xbcc3ff4c298366)) (q (w 0x314e2578444987b 0x111262ec6071095 0x126c31a4985930a 0x1ffe09687fe98cb) (w 0x4400b801b0361 0x31ae09082848363 0xa12636c1d515c5 0x2bfc42547ff8ffe))))) (q (q (q (q (w 0x343c2d085a305c6 0x10746a64cbd8a86 0x2fae5f5884299a3 0x343e2c082af0c75) (w 0x6dc0da865f17b1 0x4e609c854297b3 0x2eba679c58119e5 0x1ffa5d7c10f0672)) (q (w 0x6d46354d138dd6 0xf841b04c6b836e 0x20744e282a69a2f 0x16842e04d2197d6) (w 0x2fac153881c9a47 0x129c24a81b0854f 0x1af45e041b1907a 0xee4299483d9a42))) (q (q (w 0xf14116859c9a43 0x2fd65fa88289a63 0x9c436a890b14d1 0x10cc42582af01be) (w 0x176c2ef85f10c72 0x6d4332849b0c06 0x211c5f5881d0366 0x12a43f04d33907a)) (q (w 0x9a415782bd0c72 0x212c50a86e3138a 0x6dc0da85db0be2 0x211c5f5881d0366) (w 0x2f7269cc603107a 0x4843758d290f42 0x37c2a94bdd98d6 0x197c5ee884a8aa7)))) (q (q (q (w 0x20c441e88471a72 0x265c3e04bdd9a66 0x1af25eecd3917ba 0x15a45fa49819302) (w 0x6d46894bdd97ba 0xabc5124bf5836e 0x6dc0da85e50c6e 0x160441e884717b2)) (q (w 0x6e45fa87530a42 0x2f665f5881d0366 0x9b436a890b0ffd 0xc6c5ec843501be) (w 0x6d45fa87530a4a 0x20740dc81b3036e 0x2f7441a47ff97d6 0xf6c28747ff8ffe))) (q (q (w 0x2f761d5848a97b3 0x30a23ffc7ff1085 0x2fd61fd807f17fe 0x15a45f18c5d17f1) (w 0x211c4188bf51052 0x11e425481b1093a 0x10d421987e10636 0x2fac40e80df01d2)) (q (w 0x9b43ff882d083a 0x20b40d981b71732 0x6c65f5881d0ffe 0x197c4258c3d0609) (w 0x2f0457586f90362 0x2f020d8c2a7108e 0x6c60d886db15d6 0x158c41c89971979)))))) (q (q (q (q (q (w 0x1aec41a890b13a2 0x1f8415e8bc1144a 0x6e40db81b51802 0x10742fa8beb103a) (w 0x6c43e087ff105a 0x6cc41e88468367 0x6cc4cb8b988367 0x1ffc41681b10f82)) (q (w 0x6ce09882aa8363 0x1e020dac4a50c69 0x6e606f81b7883a 0x2c92153c3bf066d) (w 0x6c442142ab8f2a 0xf161e28da08363 0x35a3cac41d1ad1 0x10746ae40d78be6))) (q (q (w 0x1f862f98d148f83 0x2f823ffc01319c5 0x1984518481d8c22 0x1d862b887609053) (w 0x33d21e8c4c907a1 0x814128482d8972 0x17742af424f849e 0x108463442518ab6)) (q (w 0x157e32f881c8ab7 0xb6a1e8c3f107a1 0x39c5f442db8a26 0x24c44dd481d8362) (w 0x1f2a418c4a90212 0x64a3d1c7ad0f46 0x7a455248359a62 0x8ec33a81f89073)))) (q (q (q (w 0x19e233acbb903d2 0xa1401580f1018e 0x1d2c485826d0a4a 0x95435e86bb138a) (w 0x7a40e585130006 0xebc19040f18362 0x1494290802506d2 0x3c40fd88390ea6)) (q (w 0x7a42a286cf0e0a 0x72c12a86750a26 0x3c60d88bb90ae6 0x19d638e86ff0641) (w 0x1b2a37fc1e903f1 0x1c160d885730b0e 0x7ea41ec1d104d9 0x28f20f5c1eb00da))) (q (q (w 0xef431e48438cc2 0x242c482896a908f 0x24964928d109097 0xa02294c52904d9) (w 0x150a498c2970532 0x14bc19b496b9576 0xcfc2a0452f8082 0x26ee0908146932f)) (q (w 0x1112518c8c11871 0x4c438f4aa5822a 0xcfc2234abb8266 0xc742c2851e9783) (w 0x26c42194be18ba6 0x49c12e828497d3 0x2fd611b85b097d7 0x2fe626084bb1159))))) (q (q (q (q (w 0x2fe440584b91035 0x193432585ee97f3 0x294e52989ee8c9b 0x2caa5ffc4010f4d) (w 0x2cae2fb85610af6 0x28f25eccbd90a15 0x8dc2e44c298cbe 0x1c563a587149873)) (q (w 0x36a4adc95b1649 0x114a61ec2ef04aa 0x26ba62ec05700b6 0x149429083af0b0e) (w 0xd4c5974c698362 0xcac4834b2f8bf6 0x18342618642920f 0x46c262844498d7))) (q (q (w 0x1c2e385834a898b 0x6c426184c9135d 0x10342038010997b 0x33d608d814899c7) (w 0x344e27783ab09d5 0x262593c1b1164d 0x6c42d740998362 0x29060d88a408b5f)) (q (w 0x19ea337c1b10cdd 0x6c4339467b8362 0x19e60d886788ce7 0x1b42367c1b10d9d) (w 0x6c436546d18362 0x19de0d886768d97 0x21e2349c1b10d25 0x6c44d748798362)))) (q (q (q (w 0x306e0d88c1a935f 0x22070c1b101c1 0x6c461840098362 0x4760d8811c9863) (w 0x275a3c2c1b10f09 0x6c45e249d78362 0x2f1666987f28363 0xbcc2608ae714e5)) (q (w 0x1b4e36987369a67 0x13433d473797ba 0x5d4072819f0342 0x1b2439a8bdd01da) (w 0x13bc68983cb0732 0x1bcc357857309d6 0x1382026c6fb12e2 0x19e43674bdd88ce))) (q (q (w 0x13ac640886a9a73 0x13448289711042 0x37c18086f30df6 0x192447889d51a66) (w 0xbcc5c084c105e6 0x144c2d18138809b 0x23c62f88c289043 0x1722640c3fb13b9)) (q (w 0x12e43244d3387f6 0x17c42f988d09a83 0x4400b87329a87 0xe626a3c8b50036) (w 0xcec1b74d498cf6 0x17542a14d4b87de 0x211e1dd88469a9f 0x64a6a9c1cb04d9))))))) (q (q (q (q (q (q (w 0x12226adc22d0456 0xb72244c6c90e6a 0x239239ac205041e 0xbb41418d5d932a) (w 0xcac08084389ad3 0x35be522879a9adb 0x168c0f4864503f2 0x4841414d738c0e)) (q (w 0x15fc31b4d7784aa 0x7842b04d798af2 0x156403385569afb 0x361e2be857b1aff) (w 0xd2e38e87030695 0x7f26c8cd7911b1 0x7a452d4d978dc2 0x3676303891a9b33))) (q (q (w 0x14d26d0c5a3030d 0x70c44b8da58ad2 0x15f42bc81f915ca 0x362420e84749b57) (w 0x162c4d74dad8bea 0x36c62ea89969b5f 0x31962bf857918c9 0x36ce46e85f10ca9)) (q (w 0x9a417a821d01e1 0x242c4e282551b32 0x1d2c29086bb13a2 0x87628981cb0d7a) (w 0x7e217acd5f0a41 0x126c45a421d843a 0x36d651081fe9abf 0x36de0ff8a2104d1)))) (q (q (q (w 0x19526dcc1cb04aa 0x4844254dbb8bee 0x2d7e03f8b5e9b7b 0x1fda385c67b0e15) (w 0x170a3fbc8d91aa2 0x175c6884dbf8b06 0x28dc2994dc1850a 0x15e41058a378a6a)) (q (w 0xcd429c420b8afa 0x371609384449b87 0x12e46e3c12d196d 0xfc06783149b93) (w 0x12e40908cb6819f 0x12e46948448996f 0xabc15f8d909b97 0x2f3e5e78d109b23))) (q (q (w 0x15fc15f82bd0fed 0x1d123fbc2af0af2 0x107468d4dcd883a 0xbb440a4dcf8936) (w 0x374e33186029ba3 0x7a410ec1cb0439 0x375e04783909bab 0x376613481cb1181)) (q (w 0x85610a821105f5 0x2d4a676c33f19d9 0x19525a9c347025e 0x15fc2f88215842a) (w 0x42421c4ddb8af6 0x1ade35b86ca9bbb 0x3192610cc210501 0x1fc0ff4c658cca))))) (q (q (q (q (w 0x35660338d589bbf 0x378648289d119d9 0x26ba3b4c6d10ed1 0x99c1834de38b4e) (w 0x15f42bc853484cf 0x299c3aa8b709bcb 0x15646c381f28eab 0x2e644534d878be6)) (q (w 0x232c2d186490972 0x357c2bd857d01ae 0xabc18086f3127a 0x15fc2bc86351af2) (w 0x23646ed88dd05de 0x34244e980f09abf 0x15ec6c349d38396 0x274a108c57d0422))) (q (q (w 0x160c3cb82c9056e 0x35da4e9c20b1182 0xbbc6d94d8793d6 0x36ce2bd857f05c6) (w 0x44a4e9c9d310bd 0xa1c6d58ddb8242 0x1bcc37b890b148a 0x267c3014dab860a)) (q (w 0x24f41438d9d0242 0x1f5c18286f31216 0x232c0f489d30516 0x357e6af8db30422) (w 0x82c42f8dd51181 0x232c32f88dd0516 0x357c33288b501ae 0x19226d9c57d0af6)))) (q (q (q (w 0xbbc694892d0fd2 0x168c6f3c4b90242 0x15ec06b88cb1bd3 0x1f5c32f88dd0afa) (w 0x357c33288b51b66 0x9d46f281129bd7 0x36cc3eb8665116a 0x37ac453841d0bde)) (q (w 0x357c2fe857d0afe 0x1fdc0268814914f 0x229c42f865f11ba 0x1fde6af8665116a) (w 0x274a40ac5851595 0x15ec06b88cb0516 0x229e3fb88d90afa 0x36743d086eb1b31))) (q (q (w 0xa2c42f49d385de 0x23742f988cb13a6 0x236445388b50cc6 0x29a26d9cd5f0fee) (w 0x15f42bd855903c2 0x232c1778d9c9bd7 0x24f43c986eb1bd6 0x237430389ef0f0e)) (q (w 0xa2c42f82bf0cc6 0x236445388b51b66 0x2302453cd5f0fee 0x82e14588a70416) (w 0x12bc5db84811939 0x169432e86d1135e 0x2cfc68682e305d6 0x48416182b51b56)))))) (q (q (q (q (q (w 0x15fc0898ba503d2 0x22d42fe887d0ade 0x146410587d70cc6 0x15ec66288cb0a26) (w 0x23646af85830afa 0x30d408e48a78fee 0x7440e780e31216 0x2934539860b0de6)) (q (w 0x9546e88a830602 0x160c453885f057e 0x1fdc46c887d0ade 0x15f42bd8cc51196) (w 0x36aa453c20b0fae 0x82c3eb81e91ba2 0x15f42bd8cc51196 0x82e6af8663116a))) (q (q (w 0xafc12a8dd11499 0x37940e1820b10be 0x1fdc46c88a71182 0xbbc6d088ca8417) (w 0x23743fb88d90422 0x35cc465457d8416 0x1fdc46c821105de 0x37940e1820b11ba)) (q (w 0x10c2105c57d1182 0x1e3a108cd1b066e 0x12e4274457d994e 0x160c59d47f787f6) (w 0x268c4cb48a78b46 0x10d407f84ac9347 0x321c1834b3b8862 0x327626f8412990f)))) (q (q (q (w 0x329e2c38585135d 0x2bde1828af719e9 0x1fa262acc55060d 0x48468e892b125a) (w 0x24ec59247e985de 0x24ee15782fe9257 0x1e6c2e98759132d 0xcfc2d18b251256)) (q (w 0x17fc10a88dc9257 0x15ec2bf820b0c02 0x15ee0e58268842b 0x366446585631bb1) (w 0x1bcc37a890b138a 0xbbc66145ff85fe 0x159c5da88ca91bb 0x27444b88a75112e))) (q (q (w 0x85418386f30df6 0x18d423c8d79055e 0x82c300857f0af2 0x15e463288b48af3) (w 0x15fe03f88dc8af3 0x158c2b488cb112e 0x85410585791182 0x287c4f745798fae)) (q (w 0x2f3461d8672916b 0x1bdc0f3890b148a 0x1b2c1828a270de6 0x16ac45a82b50586) (w 0x225c03f82ef030e 0x15bc2b185671182 0x181c3eb820b10fa 0x15be10a857911b2))))) (q (q (q (q (w 0x85443ec8a71769 0x15bc465857911b2 0x36746b78ae4932f 0x367250fc2ef03d2) (w 0x287c44b4c659702 0x232c4cb88c10ad2 0x1f5c2bc88d90ade 0x17fa2b7c2150416)) (q (w 0x217c1778d9104aa 0x180410a856f0516 0x12e4544420b8416 0x15be12b8268842b) (w 0x7fa2bcc02b1861 0xeb427845ff838e 0x183a3ebc3f506f2 0x9743bc460f85d2))) (q (q (w 0xde603f837890bf 0x225e36581e70ce5 0x13ac277847b176d 0x45408f867a9183) (w 0x236603283609197 0xbfa4cbc6071649 0x1246e04a1f8586 0x1b3a544c1210096)) (q (w 0x23526afc2f105d2 0x2d1448d420b8416 0x35be08389be91ab 0x2c946b9c5cd0a85) (w 0x7a46f04d798b46 0x4b449687c89b23 0x4bc339492d8976 0x19bc34a80ee9b3b)))) (q (q (q (w 0x2d4e0f78b529b43 0x1b3a6d5c1e70cf1 0x17226d9c6ed038e 0x18921e4c3d30792) (w 0x1e40ff4dc18b1e 0x376630586249ba3 0x9c26f2ca4114cd 0x37026f5c1cb057a)) (q (w 0xad46ec4dc18586 0xd140f289ae9bdb 0x8401481fe9bdf 0x71415d82709be3) (w 0x37d62d586489be7 0x2c22b7c2b70add 0x174431140b18472 0xebe1d785ca8473))) (q (q (w 0xe6201cc03910e5 0x9c21d7cbb7075e 0x32a163c1c5058e 0x7a42a340cb824e) (w 0x21ce0938bca8c47 0xc025e5c59503b5 0x82c10b417782ee 0x1d9e1058766842f)) (q (w 0xb4a527c20b149d 0x82c56142d38416 0x290e1058a429587 0x4216bc20b05ad) (w 0x82c00b40118416 0x6e105801a802f 0x31ea411c20b1045 0x82c63c4c7b8416)))))))) (q (q (q (q (q (q (q (w 0x332e1058cca98f3 0x2c82623c20b188d 0x82c1884b218416 0x25e10580968623) (w 0x338a566c20b1599 0x96c3bc420b8416 0x86e10d81d28ef3 0x1ce23bcc60b0ef1)) (q (w 0xbac3674ce38022 0x37e600d871a9bef 0x10242018acd0022 0x10242018bf69bf7) (w 0x6c00b8ce29bfb 0x37fe15f862899c7 0x37e2700c5d104d1 0x1b3a6fcc011002e))) (q (q (w 0x189a701c2b10576 0x168432c4e019c02 0x273e4e787de9c0b 0x194a703c5830a4d) (w 0xf9426f4e0987c2 0x72705cbb115fe 0x3836008801b002e 0x9a2707c2d70c71)) (q (w 0x170a708c2bb039e 0x6ac3d24e138b4e 0xbac52d4e15834e 0x17225fac5b117ea) (w 0x33439c4e178b4e 0x386e2d586449c33 0x2f0270ecad70ab1 0x2b1c2e4496592ca)))) (q (q (q (w 0x255632f8954958f 0x387e203840d0f15 0x51267eccfd1a21 0xf545934e218242) (w 0x2c9e2d18b4487ab 0x19ea5a2c3390895 0x23a6474839916a6 0x2d4e29a83bd0b3d)) (q (w 0x138c2834e238a6e 0xe6c1cf83b91c4b 0x1dda713c8410c6a 0x16746454e298dfa) (w 0x16842ac459d8abe 0x24144e888e89c57 0xfcc1a2868891d3 0x7b42a14e2d896e))) (q (q (w 0x16246d74e2f8b4e 0x38c671483049b5f 0x170a719c4bb12d9 0x52271ac5cb0796) (w 0x317c0a44ae195c2 0x38de389837698bf 0x38e62d985f71085 0x38ee26984d90f15)) (q (w 0x67a71ec25f042d 0x36c41414e3f82b2 0x1cc439686eb0eb6 0x30a417185a11782) (w 0x338a614c5f10d52 0xd926d8c48f093e 0x39061c7839307b2 0x2fb2721c5a104a1))))) (q (q (q (q (w 0x177429b4e45867e 0x13c44b983069c8f 0x392e56881449c93 0xf5a5b8cd0716e1) (w 0x24ac19f88e70b9a 0xd1c1a28d4887af 0x390e19c8e429c9b 0x34e2727c68705fd)) (q (w 0x37da728c2e505d6 0xbcc6724df785ca 0x395656b8cfa9ca7 0x5121ebc5a307ad) (w 0xb4c31c4e578236 0x2a2e545844485a7 0x150272cca630885 0x20e43a94e5b8baa))) (q (q (w 0x20e628981cb0a42 0x184432a83e51761 0x345e68b8caa9cbb 0x2c0272fc7711a65) (w 0x15a43014b018dd6 0x398e1f980e09cc3 0x2a2a732c22503b5 0x14da733c12f03ce)) (q (w 0x15725e5c5331796 0x24f46bc4e6980c6 0x26c04c4d7993a2 0x38742ae409982fa) (w 0x4400b87188137 0x2b441384e6b8036 0x295e1938a569cdb 0x2b9a737cae704d9)))) (q (q (q (w 0x2c0ed49c99392 0x28dc10f853495cf 0x390e0f08e429ce3 0x191c32182e90b5d) (w 0x5ae19f816a8b5f 0x21022dec5bd15fd 0x3422321c63516c6 0x9041264b439686)) (q (w 0x307a062c0c5017e 0x296a120cc2b0dae 0xbac0f18a670dc2 0x164c255863496c7) (w 0x36643728ce48957 0xd401985369ce7 0x78c4d38a689ceb 0x39de17786791c06))) (q (q (w 0x52273cc2ed1005 0x1fc6384e7b80da 0x39fe1dc88409cfb 0x16f2740c1a70a1d) (w 0xa7c16e45bd9cba 0x39fe73f86349d07 0x3152742cb811235 0x268c4644c5580fe)) (q (w 0x15d62b98575177e 0x268661589a1177d 0xfc41e885a91679 0x2cf658f86989347) (w 0x846f88a951751 0x30ae2d28de2952b 0x9a26f1c975060d 0x27245394e87838a)))))) (q (q (q (q (q (w 0x3a262d9891e9393 0x3a2e12a82ef14e5 0x116a262c4190989 0xc34385445b8bf6) (w 0x32e12e80ca8e17 0x36ba1a5c30d0695 0x15c46534daf8ae2 0x39361868e4c994f)) (q (w 0x1bfa615c5731855 0xc346f74e8d8396 0xebe18583ae9bdf 0x32a60fcc1f18d1) (w 0x46c71940cb8836 0xebe5df83ae98d3 0x26ea719c6651a05 0x175455649bb80fe))) (q (q (w 0x168c67281390f42 0x204e40987468273 0x52a556c16b115d 0x15a44634e8f80f6) (w 0x123c7134e91913a 0x259c6cc4e938c26 0x3a365758e8c92cf 0x151246cc3e111b1)) (q (w 0x1da42d84e9598fa 0x24f44e28e6e8ed3 0x3a5e31785349cdf 0x39be35e8e6f0d75) (w 0x27241804e998396 0x33f42ea8aee9393 0x32ec5da4cfd8242 0x1e45704cbb83d2)))) (q (q (q (w 0x299c6d58e029d37 0x7a454c4dab96c6 0x26464c883049d3b 0x331274fc08902ad) (w 0x3a8628a85630b66 0x23c2397c1e90e5d 0xa7c17d4ea3895e 0x315a14fc7350b7a)) (q (w 0x329c28f4ea58b56 0x1bac3ad8c209d4f 0x1b9a610c7310e5a 0x35cc48d4ea98ee2) (w 0xc1458f86f29d57 0x2a2654481489d5b 0x1bdc48589050d3a 0x255c2784eaf8de6))) (q (q (w 0xb5c30a821692af 0x249e49381448c2b 0x96408a8e4b04d9 0x357c75286ce84b3) (w 0x106c08a89269c97 0xac415d8e4a822b 0x1c564e287149c97 0x2102752c6650c05)) (q (w 0xf467c4eb18c26 0x14cc5e582290c5e 0x33e61948a2b0c06 0x1f7263bc33918ed) (w 0xb8c25784b90d52 0x13ba759c30509de 0x3e45094ac7958e 0x23be47781449427))))) (q (q (q (q (w 0x31c603f83fb18e1 0x29ec75ac03d0871 0x209c49b4eb7866a 0x25c41cb48278c22) (w 0xc341878a549d73 0x3aee6af830494ab 0x3af628a85651455 0x1582631c49318c5)) (q (w 0x1a7a75fc95907b2 0x3a3c03d83ff1c6e 0x2c605880b880f7 0x2e624984a51c19) (w 0x38de15982c10d9d 0x21e420c8be10e39 0xed419b4be1888a 0xc1c1008e029d1f))) (q (q (w 0x390c4c24ebb9d76 0x1ce210ac2151096 0x17cc7524e4381f2 0x241449e82149d83) (w 0x361a10ac4b90242 0x1f244064d8785da 0x3b16681888e9d87 0xb4a763c7c90f7d)) (q (w 0x214449942d38952 0x214625489bd0872 0xe9c00b801b0625 0x10da4dec335065e) (w 0x4463c801b062e 0x110a21bc3a7002e 0x23f2187c30d061e 0x39ea037c06f0682)))) (q (q (q (w 0x47c0374443823e 0x6c60e281b080df 0x21a254dc4b91535 0x7fa73dc6651aea) (w 0x2bac37d826784ce 0x3b260a4869f0d42 0x108420f83a70629 0xd3c1ab832b064a)) (q (w 0x159c1c883930866 0x2d640de83169d97 0xdfc2f484210aba 0x3b2c2198439006a) (w 0x23da765c5f30ace 0xbbc0b28d290dca 0x107c4de46e58972 0xc12a81b091ef))) (q (q (w 0x126c6ca88688363 0x59c00d4ecd8cc2 0x3b2603f8ec882cf 0x205c25d82ed1d59) (w 0x344c0258e629d9f 0x13141cb814909de 0x398e08d84bb1202 0x99e37e86c504cd)) (q (w 0x1d1c558844109dd 0xfec76482670e2e 0x31bc0a44ec980fe 0xe6c1cf84de9da3) (w 0x124c2528ce29da7 0xb7615182dc9dab 0xcdc01d8035017d 0x3b6620c84449daf))))))) (q (q (q (q (q (q (w 0xc6d04edb8986 0x371620d8dc49b43 0x1c4224804f1531 0xac54a4edd8682) (w 0x31c73b8976952b 0xbbc3728a95025e 0x25de1fd84b90006 0x378a76fc483135d)) (q (w 0x3b4c43a4de387f6 0x3b8e37e83069dc3 0x10dc3a183e70a11 0xcc401d83350416) (w 0x82e219841f0872 0x10de1da83dd002d 0x154e3be855304e1 0x1794772c3370e89))) (q (q (w 0x158c2878e2708e2 0x1994719810102a6 0x17cc73d8ea50936 0x7fc51082709dcf) (w 0x20c03181569dd3 0x20d41ae80a71652 0x35443998d471ab6 0x11cc2f2803b077e)) (q (w 0x64c6008a130872 0x1fbc07f84a9031a 0x2032053c2af057a 0xc14379890b126a) (w 0x3b9c42b88bb05de 0x636146843b051e 0x15ea41ac97b0af5 0x23ac31c497b84aa)))) (q (q (q (w 0x3c2475c2af057a 0x107c21840f193a2 0x362775c4931427 0x512776c14515a2) (w 0x95409080e90f12 0x242c482892c8f13 0x3bbe20f85ee925b 0x32612e80c91b1d)) (q (w 0x1efa6c7c6d51aa5 0xbea778c12d0242 0x1672779c2050412 0x2fcc2184ef59d06) (w 0x15ea77bc6351a36 0x2d1c2bd4ef99566 0x52a5a3c2551072 0x177c77b4e6d9cda))) (q (q (w 0x24bc1bb4efb8bb6 0xa142e98e9486ef 0x175c614492f95de 0x7a4484892f095e) (w 0x175c4974909867e 0xef421c4aef99fa 0x24de30889371082 0x16841438c7d1771)) (q (w 0x7a435488f105c6 0x33f676988409853 0x9c274ac31b0ef5 0x7a45c34d659aca) (w 0x3bf608d881a970f 0x3bfe0e6831f0a49 0x3bb2761c2551d85 0x12946a34eed8242))))) (q (q (q (q (w 0x346c7724f018926 0x56c6a44ee58936 0x4845774d4982be 0x126c081893695df) (w 0x3c1618b87449e07 0xb72783c1e915dd 0x107c6d389511802 0x2bba16ec49b1326)) (q (w 0x3a0a6d3c1e9067e 0xf746d4891f12a2 0x13645ec8507034e 0x7c41ae85609e13) (w 0x100c2834f0b8b6e 0x3c3e066810c9e1b 0x33d2340c6811aed 0x2032788cb1f0d32))) (q (q (w 0x24dc42b80df1706 0x3b4c4784b838516 0x36e442b86150b6a 0x1fc09089091162) (w 0x20cc21d8b830f9e 0x157c1578827115e 0x2c0e58189ba8c2b 0xa2c5c1cef31de9)) (q (w 0x2c7a789c5f11cba 0x22c434c85b31d46 0x1fc09089090292 0x3c042f88e5d05c6) (w 0x3a8e72e8d469213 0x3b9c0a986110c85 0x3b92321c8690936 0x17943a24ee78bca)))) (q (q (q (w 0x2d5431c8bf31e2b 0x214a5f9c2790216 0x1e8c0ff4f179072 0x3c6e24d8bf29e33) (w 0x126c73f84711dcd 0x3c7e2ed8ea49e3b 0x2d2624d8b490f01 0x2d5431c852d1e29)) (q (w 0xe9c18b4f158936 0x18e478a8f1e9e43 0x2cf472b4f158936 0x2f944204b3d85da) (w 0x3a0c39a85bc97cb 0x126c4c98827030a 0x1d7c5598b469e3f 0x3be677c875e9e47))) (q (q (w 0x26ea71cc4d91c71 0x13347884ad195a2 0xce45e74f2585de 0x1a64128890b120a) (w 0x484486814903c2 0x3c9e26c850c979f 0xc1a4b3c967168d 0x120c2784f299c6e)) (q (w 0xc121fac3f51e57 0x3cbe7948f2d85d6 0x1ef2798c4cd1019 0x1cec1cb4f338212) (w 0x28b279bc92d1e6b 0x24b439d4a2d80fa 0x38607380e09e73 0xf5e49585cf07ad)))))) (q (q (q (q (q (w 0x371a495cc610c71 0xfe47954c61899a 0x122e369848a9b8f 0x2ea2369c2570af5) (w 0x232a795c077063e 0x1cc58b48cb80e6 0x16941a2894e9e77 0x329c70186d29e7b)) (q (w 0x1b4e2e58a671872 0xc8a79fc2c1060d 0xfec557836f00ee 0x16c410087608647) (w 0x1d94191833f0b96 0x15cc36486cd0e02 0xe4a100c3fb0b92 0x1cc0fe43238aca))) (q (q (w 0x1b2607f84388b63 0x1c06205840517ed 0x1f7a7a0c4bb1011 0x11f45db4f4381fe) (w 0x31aa7a2c4ef09d6 0x1bb47974f478b46 0x2f8619d8be09e93 0x17026cec1271b39)) (q (w 0x3d227a5c5710ae6 0x48468f4dc79b8e 0x3ac071867a9e9b 0x39e07381429e9f) (w 0x149a0a1c02d0a3d 0xc5a293c023004a 0x2e1c3e84f518022 0x38da7a9c7cb0fa6)))) (q (q (q (w 0x33d44014e378cf2 0xf5e79883d69eab 0x1a92798c10310d1 0x3c7c2874f578202) (w 0x24dc7818e7f0bbe 0x126c30886611052 0xe4c02d83889053 0x26a64d487dc9e07)) (q (w 0x24a278fc2bd0601 0x4527acc4cd025a 0x106c5524f5b81c6 0x51440e8f28954b) (w 0x132e1fb84ca903b 0x3c2416e89bd0441 0x165424d89930cc2 0xe9c7824f298f56))) (q (q (w 0x3dc0808017137a 0x19847948f0905ba 0x16542c9849b1326 0x2a2440e42dd8f56) (w 0x17842f58caa8b2b 0x264e5f084488bc3 0x1dee3be8d0f0ef5 0x2a2631d8bad04f9)) (q (w 0x9f25d6c0c71b41 0x7646e145318a62 0x233441c886097c3 0x3c8c5c34d0f9186) (w 0x234441c88c69b87 0x2ab641c8aac9e0b 0x72c784c2bd1499 0x2ab445e87f31e47))))) (q (q (q (q (w 0x2ab612a8f0505de 0x215c794c16b10c9 0x2ab65568f5d90b6 0x2ab44498f171121) (w 0x1a5c30185df1802 0x18445a34aad9a1e 0x1d7c4708ab3168f 0x23344308b8702d6)) (q (w 0x343e45b88991186 0x370c457816b118d 0x22f417788349b87 0x176c12a8dc31a86) (w 0xbbc4b34dc39eba 0x224c4488853113a 0x176c31b82af1b86 0x160468786970c06))) (q (q (w 0x1b145334637955a 0x2e1c0f48aad8ebe 0x226446188cd10c2 0x231c5568b869a1f) (w 0x8744574aad83d2 0x8760f48aad02d6 0x2ab60ff80771ced 0x39bc09781271d16)) (q (w 0x72c17786e512ee 0x232445e88d10972 0x3d74001821d1162 0x12e41778e72843b) (w 0x224c4478853113a 0x18dc687865f043a 0x18de4d68d08843b 0x271452287710da5)))) (q (q (q (w 0x1bd437b86f90dda 0x378c18384b70962 0x13440b46d387f6 0x19e47974d0f857a) (w 0x8762b6821c9b87 0xa32737cda7111d 0x3b2456c421d843a 0x185630a88409ce7)) (q (w 0x1f6432f816b0fb9 0x3b2602688089cef 0x1794772839b09c5 0x3c747498e270a0e) (w 0xdb42e44e278936 0x1d2c3b581ff05b6 0x1d7c3ab89d10d8a 0x23840e585a31c8a))) (q (q (w 0x20a471386651186 0x3bec301436d8876 0x15b41b687d90cca 0xdb61b9821d0936) (w 0x199477d856d1d49 0x126c1b688cd0eaf 0x1d5c44c436d843a 0xdb610e849b06da)) (q (w 0x126c1b6875710c1 0x4846e5421d843a 0x3cbc5f5867886db 0x1dc03886fd0dd6) (w 0x7a45c38c890ebe 0x230c4698881067e 0x3aca414c8310ff2 0x1d7c3ae86fd12e2))))))))) (q (q (q (q (q (q (q (q (w 0xa2c3e78f5307f6 0x8744148f07043a 0x2fbc1b74829867e 0x1b14549876b03f2) (w 0x2e1c3af875d13a2 0x230c1fd833f03d2 0x39dc3e74bef916e 0x20a45f7828b1e0e)) (q (w 0x3d22414c21d067e 0x1a8418e8bef8df6 0x52462f84b70962 0x1fc1fd8121191e) (w 0x20c414587f30fa6 0x232443b88cd043a 0x372e41488bd1162 0x23441458cb70fa5))) (q (q (w 0x23344588dcb0cbe 0x2072414c21d1052 0x212c17586f30d32 0x227461484af1d5a) (w 0x4847838de9068e 0xa2c3f587cb03d2 0x223c44c821d1062 0x224c4488867112a)) (q (w 0x32dc3e5481d9052 0x207432f889d0516 0x8744148899111e 0x20a678d8868903b) (w 0x2e2210ec81d043a 0x357c17f8645055e 0xfc42c085870dda 0x17242e18c6b07ee)))) (q (q (q (w 0x1d6c37e876b0f3a 0x168c722875f13a2 0x226446188cd11c2 0x1994330888111a6) (w 0x87640e849b043a 0x106c0b0847d08c9 0x172c3398641194e 0x1b2c1828edd1e56)) (q (w 0x1bf44828a050ee2 0x1d042d582c10566 0x378c3a3873b0e7e 0x12e41fd84ef158e) (w 0x12bc56341619346 0x18446dd8bb10b42 0x3ce467843f18bee 0x11961fd88170837))) (q (q (w 0x3682320c899116e 0x2acc3a58d531dfe 0x4ac09285d10b9a 0x20b452f87470e7a) (w 0x2f7c470412599e2 0x20766028c908257 0x1c4c5758bf1118d 0x2bac5f8482d8ee2)) (q (w 0x802425c7710e26 0x212c27783cf0962 0x1d1c3eb83fb1562 0x1a7c35187130ee2) (w 0x1fc30f81210292 0x204c1f842018006 0x1f741fd8a2f09de 0xb4477042018402))))) (q (q (q (q (w 0xf3e30888410c72 0x28f417184af1d59 0x129473585b31cba 0x1f2c44e83cf0926) (w 0x19042f9843b0402 0xf3a100c21d051a 0x3b143e788bb1212 0x17cc21d828d0402)) (q (w 0x3c02100c21d0c82 0x3b1430a84a91e26 0xf3e3088641043a 0xe7c07f8ef51c15) (w 0x10ec4138841126e 0x87432085f30516 0x205436943f18c22 0x39ac37882bd07f6))) (q (q (w 0x4400b8ce30172 0x12947898a310036 0xa2c23c84a90926 0x19041e783f10006) (w 0xc1c4bc857a8173 0x3fc42843cf857a 0x9541e787fd07e3 0xa2c05c8865118e)) (q (w 0xa3205cc6410402 0x2ab2100c83107e2 0x20d474c812f024e 0xbbc372825512ee) (w 0x72c12080030fd6 0x9541e743f18972 0x1f921f8c3f10c2b 0x2174429881382c2)))) (q (q (q (w 0x378a1f8c00307e2 0x216440ac7f1057a 0x80425c83f11122 0x5843de43f18172) (w 0x24263e587d10faa 0xa2c4bbc003196e 0x190410080b907e2 0xbbc0908ae087e3)) (q (w 0x268e3e7807f12f3 0x95441a4a2f9d8a 0xaf4556c2ef14bf 0x1fbc517828b10ae) (w 0x2e41f888af0402 0x1bca05cc21d0c82 0x29c4e783051eb2 0x9541778835057a))) (q (q (w 0x22bc10e828b10ae 0x190405c865f1176 0x197c44788bb1346 0x2b6a053c6410172) (w 0x8064bb882d0242 0x17b46a883bd1511 0xb645ea84390bca 0x1f7216cc4a90212)) (q (w 0x8021f8c0031212 0x2272100c3f100fe 0xa3416c820112ee 0xbbc4ee42018cbe) (w 0xfec30080d70b42 0xfc660084b90bd2 0x299c1b78b4d1a65 0xfec35e870f0eda)))))) (q (q (q (q (q (w 0x20b43a5877a905b 0xc6c1f88acf10ca 0x300421c85e50bd2 0x187c25480ff05b2) (w 0x2ba21f8c65f0be6 0x1df615e877b8efa 0xaf43be831d0da5 0x2b3c46d87fd10ca)) (q (w 0x58409287de863b 0x4f400181cb0482 0x12e440a83fb0972 0x216442e8812824b) (w 0x187c1f8831d024a 0xa2c10e80030cbe 0x190405c80a70402 0x16841778c56824b))) (q (q (w 0x227425c860101ae 0x58660085e90cbe 0x1fac120c2bd1d91 0x494429889d02c2) (w 0x197c05382010516 0x29e320821d0172 0x39ec78d86430519 0x29c10e843b0cca)) (q (w 0x27da092c2910173 0x184443080df11d6 0x4947138f3110d2 0x2e446180a70876) (w 0x1bcc7ac8816824b 0x1984470812b060a 0x49605380b9024a 0x3d2a095c4d7141d)))) (q (q (q (w 0xafc541416187f6 0x197c54288d68403 0x217210ec5770ae2 0xfec4ad431d998e) (w 0x22ac3b9881887e3 0x36bc31246418ff6 0x15640f0828104b6 0x216c2d088590a2a)) (q (w 0x386c4f784cf098e 0x181c68e891b0c8a 0x131e176866310ca 0x36bc5db84bf09d9) (w 0x182414081e30da2 0x18a460a8c9f0ba2 0x1bcc48582ed14e2 0x1bec4b886f51222))) (q (q (w 0x190e24282c511ca 0x24f448884c710ae 0x239437986f51216 0x13b2263c2c510ba) (w 0x1b446d78bb70792 0x245a369c85d0006 0x174430486d305d6 0x25c43138629182a)) (q (w 0x1bec48589110ee2 0xc1c37986f50df2 0xa2c1628485193e 0x218c26388028da7) (w 0x18042fe80030fca 0x78c44b44c78516 0x5d436382810efb 0x1bcc48580030c4e))))) (q (q (q (q (w 0x9a40e481c51222 0x271412a826b01ca 0x296a409c2ff0dea 0x204c40ac60b0efa) (w 0x1bcc485800301ca 0x9a40e481c504d6 0xbfc37a89c504aa 0x181c2c08cc69027)) (q (w 0x198c28a87fd0a6a 0x204c3f787f10fe6 0x18041348c0b0386 0x24444e28255106a) (w 0x1bcc4858d990dea 0x131c40c878305fe 0x12bc2d08c569027 0x43c0f087950ab2))) (q (q (w 0x198c471816514d2 0x22e446788ab0a2a 0x24d430085fd118a 0x1e0c17f86f31216) (w 0x48c26789d68bfb 0x181c0b28d1d0252 0x8f436544cf84aa 0x275c36383d30efa)) (q (w 0x9a40e48673038a 0x4a40cd819704aa 0x7140e48123102a 0x65e485825504d2) (w 0x19cc38e847f1b41 0x1b1c367419b8006 0x1ff2056c0ad032a 0x6820cac7ef0cc6)))) (q (q (q (w 0x65c0cd80ad02ea 0x205466386270b12 0xc09481230cf2 0x1bcc48586af0df2) (w 0x7240e2826b1222 0x1bd44e2825504d2 0x57414e40ad85fe 0x39414388150efa)) (q (w 0x7242678195015a 0x9a41358c0b038a 0x24446cc88130bfa 0x1bd4485893d138a) (w 0xc17f88350de6 0x131c12a8783027a 0x37dc37a8f3e815b 0x2e541348679138a))) (q (q (w 0x39407682550362 0x20320cac2eb05ca 0x180405682ed1b0a 0x10e47ab8430832f) (w 0xbb40cb881a8343 0x202a056c0ad05de 0x3943218815032a 0x310c23383a31b5a)) (q (w 0x17a428a83290866 0x37c2c085350a76 0x18a431381c30052 0x2444134826b1816) (w 0x1bcc37a890b138a 0x13943c18307193e 0x33cc3f9419584aa 0x242c4888d990c52))))))) (q (q (q (q (q (q (w 0x293437986f50386 0x6543ef82ed11ca 0x65612a87830006 0x242c4da87c90fd9) (w 0x239453986f301be 0x11e424287df05da 0x6563c1819504aa 0x25c2d08d331135)) (q (w 0x1dc46cc88cf19f6 0x239437986f91216 0x65440c864105da 0x2b430084c70f06) (w 0x23141e787fa832b 0x3464321880e832f 0x250437a421d843a 0x346410e87f0847b))) (q (q (w 0xc12a8195032e 0x2b42728669098e 0x70c2888534832b 0x2bac3ad81f90a86) (w 0x87624289f0832f 0x2dc2267c2ed15ed 0x7ca17bc2f703da 0x17f62ac855700ce)) (q (w 0x171a2eec5dd1485 0x84c0b445c79c52 0x11dc151817e8c83 0x123c309841f0f02) (w 0x123c28586130c72 0x6fc0e085ee82ff 0x190600c8640891f 0x11420bfc4d102fd)))) (q (q (q (w 0x89c51b4643869a 0x2e6c6a946c78a6a 0x190e26a86429027 0x210a40ac4d5199d) (w 0x5c1b1482d8bf2 0x13546b1484387b2 0x23ae0058134912f 0x1922484c07f1895)) (q (w 0x104248bc4bd0b52 0x1e224a0c65d07ba 0x840a2495b8596 0xad465e40218292) (w 0x363459949778586 0x11e02380490346 0x19aa024cdf701b5 0x268e31e863b0c22))) (q (q (w 0x17cc28a85630aad 0x15562c18554939f 0x23e3d4808f10a5 0x27764de84990861) (w 0x24824f8c2c91d0d 0x8644d74a2f8bda 0x2a162e581f90756 0x1142544c47b0731)) (q (w 0x22d256dc315062e 0x1642570c2ef0c0e 0x1322c8c6d10ec6 0x158c29b4763857a) (w 0x21e420c871c95ef 0x162448283d1088a 0x181c3fb89150e76 0xafc02643d187f6))))) (q (q (q (q (w 0x189c3048dae809b 0x34ca15cc4850572 0x378439d47f799d6 0x112243cccf10976) (w 0x2c464828b111776 0x2f02340c2550d01 0x1a644e289051292 0x252607481450d36)) (q (w 0x2d360de81c10ab9 0x2dc641785fb06a6 0x2e2626e84db19c5 0xefc5ac8563066d) (w 0x10e40ab81930e72 0x222c24e80ff005e 0x10842f485df055e 0x215409688029737))) (q (q (w 0x27641814bb1883a 0x27662c1888b1c9e 0x167a381c7030d95 0x20dc29b8535064e) (w 0x81c34b88491a32 0x2d1a5ddc1c10376 0x2c2c35e8849138a 0x15a4300870914ce)) (q (w 0x1ce439181e91776 0x640e0828b0622 0x1c8a585c015001e 0x3c00c83110b46) (w 0x2c2c42681c1002a 0x1d6c3d08eaa9617 0x36645a3c6e70dd6 0xbbc3918bc183d2)))) (q (q (q (w 0x70414587390622 0x213400c8015001e 0xb8c4b34bd59616 0x1ce42de87090e46) (w 0x197c14585690ace 0x3c00c86110d2e 0x2f7e2fa820d002a 0x2ee25ddc5691775)) (q (w 0x1c8c5dd87091df2 0x1ce41888255057e 0x5400780190516 0x2f545ef88490382) (w 0xbb44004b0b9616 0x20dc2b18e2297ab 0x6ec103861f1a32 0x10742474bdf8382))) (q (q (w 0x2f7c4248bf18c22 0xa2c39c85f51076 0x312e00c800f002a 0x83432f82fb0b79) (w 0x312c29e85f50426 0x1ce4578880098d7 0x6400a800f0516 0x312c0f48c6b1092)) (q (w 0x274c5ef883a9897 0x31ac145881e98d7 0x1f8a635cc4b109a 0xbbc41a82bd19a6) (w 0x3c145873904aa 0x2ca23f1c019002a 0x324610681bd1caa 0x168c6cc8ea90b91)))))) (q (q (q (q (q (w 0x641fd8c910e46 0x21341778015001e 0x7f41b585469923 0x1b9c575875b0ee2) (w 0x1c8c2d181e91b32 0x324441986651aea 0x213417787e3106e 0x54007828b0e72)) (q (w 0x312c63588490032 0x3c00c8b0b0e32 0x31f45c3436b802a 0xbbc5e047e39b32) (w 0xa2c39c8b0b8b46 0x211400c800f002a 0x312e2578cec9783 0x168443d884911e2))) (q (q (w 0x2eec38c833f0a8e 0x298c3798a67106e 0x1ba44858aeb0eb6 0xdac4178d990dce) (w 0xa2c39c8bc10e3e 0x3c00c81e9108a 0x197c2de4c6b802a 0x36744974c7d8be2)) (q (w 0x7e44f881c90d96 0x20fc41286bb0daa 0xb9417581e904aa 0x312c32c46cb867e) (w 0x24144e885470b42 0x12045ae4c4b867e 0x12c403b8daf11d2 0x20cc1fd88e71532)))) (q (q (q (w 0x198c2d285cd0ba6 0x312c5f585470a8a 0x1b2c485890513a2 0x20dc5dd8719067e) (w 0xb9463e88491a32 0x7a463582e305d6 0x14f441f8825041a 0x2f0438f836b105e)) (q (w 0x1f0c422828b0e72 0x151e00a800f0032 0x340c2b3865f0135 0x17cc10681c1037a) (w 0x2ca434b8e1c8ba7 0x21242e980b90ac6 0x151c41d85f317be 0xdac417828b0e72))) (q (q (w 0x8340e081bd108a 0x5400780190f86 0x151e26b882c86d7 0x18a22e9c2f31001) (w 0xc6c28e843908f2 0x1b2e2fc8bf08a3b 0x2a32416c423074d 0x12bc5e348e988f2)) (q (w 0x2eee1ec836296bb 0x28aa532c49914c9 0x20de41b8bc18ad2 0x207c5e3cc9304f9) (w 0x7040dd8a0697bf 0x2fc67188d32940f 0x281e29a8a070b3d 0x2132057c0af1561))))) (q (q (q (q (w 0x220a625c7210d96 0x31ae00a8019001e 0x15841ac882d14d5 0x6f400a800f0032) (w 0x12ec400482d8382 0x5400780191896 0x29ac260880094d7 0x158419c80ae94d7)) (q (w 0x2be1b581c1037a 0x2bc625c5a117e1 0x1b2c39040af8be6 0x123c20b88e70d97) (w 0x339442685f10c22 0x241449e80af0e46 0x6453584ef0e76 0x21141fd8015001e))) (q (q (w 0x1bcc4858d76891f 0x123c424836b10f6 0x1e5457d89b491cf 0x1bdc34e88e70e42) (w 0x12bc23c884510f6 0x270453a83fb09de 0x3c247884906d6 0x20ba390c0150032)) (q (w 0x207c64989b51b4e 0x29d424284790e42 0x123c424836b1382 0x2bc41d448f802a) (w 0x2132057c845091e 0x2f54057448f85de 0x1c866918560815f 0x7040dd8207140d)))) (q (q (q (w 0x21162d18ab4840f 0x20fc4128c490691 0x150c60985408693 0x281e23c86c891cf) (w 0x2fea535c7070641 0x15a41034afb88f6 0x2e945d58aec840f 0x6ec0df8073039a)) (q (w 0x81c384883f104a 0x64057882b0c3e 0x2eae6358015001e 0x1b7c1388b9d0c49) (w 0x1ce407582bf03a2 0x187c10387091756 0x20ac00a800f0032 0x20f2138cc6b015e))) (q (q (w 0x149c3a98ab304aa 0x1b6441e452781d6 0x1b660e889c50e96 0x1b6434d8527162d) (w 0x7040dd883701d6 0x149e63580af1056 0x20ac0e081bb1781 0x213236ccc6b015e)) (q (w 0x20de6358697196e 0x1af4015874b0a45 0x1cc0e68c3b15da 0x20ac2b387230a26) (w 0x1b643848c6b015e 0x20dc00a800f0032 0x149c40f86d90226 0x2e8a015c2711092)))))))) (q (q (q (q (q (q (q (w 0x21343508c8b0df6 0x9c609089790042 0x148e0e081bb1b49 0x148c089807304e1) (w 0x2bc415802b0b02 0x160c424427198d6 0x64291870904e2 0x2bc4158015001e)) (q (w 0x9c6015858118d6 0x7a40908b711075 0x2bac35081fb028e 0x95441e86db0dba) (w 0x51e03981d101d6 0x7a441e8a2103f5 0x51c2b3872304aa 0x148c38481d100e6))) (q (q (w 0x1604138873901d6 0x5400780190056 0xae63580af1056 0x2e920a3ce8d0db5) (w 0x1c24424883f104a 0x2bc4158c6b040e 0x81e00c8015001e 0xabc15f82c517bd)) (q (w 0x6ec0df8849040e 0x20dc5b84207802a 0x31ac057882b0ace 0x20947318e5684e3) (w 0x1a743798905107e 0x1b2c37d89710dee 0x540078019100e 0x14c1a445238c3e)))) (q (q (q (w 0x17242a0854307f2 0x246c2d185cd1a82 0x148c42689d5122e 0x9c4391802b015e) (w 0x1bcc49e89d1040e 0x6418286f90ee2 0x123a015c015001e 0x9c401582e318fa)) (q (w 0xdac635820d040e 0x14e24e84388057 0x2ca42ac8d8515ad 0x2b5a057c5f30ac6) (w 0x6f42ac855d1ba6 0x20cc2f9820d0382 0xbec32c42078056 0x84c106866309ae))) (q (q (w 0xabc1628bc684e3 0x6ee00a81bb037e 0x21342e98607116a 0x20cc68c881f04e2) (w 0x61428741bf8056 0x20a478e810d108e 0x20b424f8a791b9a 0x33240df88490cca)) (q (w 0x159c2f9836b027a 0x20cc0578709040e 0x6f40e0820d0056 0x6fe00a800f0032) (w 0x16fc103c4d51721 0x135c43a4271841a 0x1584109866504e2 0x84e0de81c10be6))))) (q (q (q (q (w 0x1bf4138cbd50609 0x21242d08dbf0eee 0x1c240df85610426 0x8340e081bd015e) (w 0x3c00c802b1066 0x36fa0dfc5f3002a 0x2d32109c9ef128a 0x8343318ad70c02)) (q (w 0xd262f9802b1066 0x1a8c03f8cf51001 0x36fc68187770e32 0x16840df882f06d6) (w 0x20cc05787090692 0x6f40e0820d0056 0xd2600a800f0032 0x2124247ce330171))) (q (q (w 0x7040de80af0692 0x20bc0158833041a 0x2b14138420d837e 0x6ec300850708f2) (w 0x21242c18d19103e 0xf6438480b907be 0x15842b1856706c2 0x6fc417820d0ab2)) (q (w 0x20cc0e081bd0be6 0x5400780190056 0x201c4858afc8057 0x3c00c82710de6) (w 0x1c8c0f4836b002a 0x5400780190056 0x6ee24e8c108057 0x64007802b1105)))) (q (q (q (w 0x17d4228400f802a 0x7842b087228057 0x6fe32f8b98837b 0x115c21a814d0269) (w 0x3c18b83150626 0xafc06d41c18bf2 0x16840de420d84aa 0xc6462b8add19ca)) (q (w 0x1bcc49e800f062a 0x2b6a0dec2ef060a 0x17d400781bd095e 0x6f644181c10e3e) (w 0x15742ab82490b7d 0x9c62b38caa8383 0x10c21a4c5691485 0x1734409449f893a))) (q (q (w 0x72c36f8a8d0472 0x187c1a487090b06 0x10d406f839d0632 0xc4c18b843108f2) (w 0x15a45e54523801e 0x7412a83cf1462 0x10c4291871b0952 0x99418b83130632)) (q (w 0x3c1d2839d0742 0xe841d28e6b1106 0x1572291c00f073a 0x7840f487230ace) (w 0x2d3c21a45278632 0x97c00783170626 0x1ce418b86050bde 0xe943c585f10a46)))))) (q (q (q (q (q (w 0xc64007839d0742 0x1de421f82848a83 0x2fac33c86cf04b6 0x14841a381c7039a) (w 0x27443a685a70a8a 0x1e1c3c6857d0dd6 0x15042898a8d0f26 0x17c429382710e46)) (q (w 0x160c18a83090de2 0x187c3c583490e12 0x314418c83131cd6 0xe941ce83a1037a) (w 0x17cc1384309801e 0x27445da872304e3 0x1c7c3038a8d0f0e 0xd2438483150612))) (q (q (w 0xe94735861f0f16 0x3c189839d0742 0xc5c1898a390632 0x159c2094309801e) (w 0x1c7c1c486110cbe 0x13c425784b907da 0x3884351874709d6 0x37c23c87251a8e)) (q (w 0x10d42188b5b0e8a 0xc4c184871b0f16 0x6f46288317062a 0xe741d083a51cd6) (w 0xc262918739001e 0x1a6c384891113d9 0x17cc65589bb0ac6 0x37c6498da70e46)))) (q (q (q (w 0x1d1421a84790e36 0x1c9418a83190862 0xc24189831716b6 0xe741d081bd18a2) (w 0x1a7a21fc00f074a 0x158c38481491096 0xc5418c8cab0242 0xc5c5ad872500fe)) (q (w 0x6f462883090626 0xe741d0843f1a8e 0x10fe2f9800f074a 0x1c9421f8da70e45) (w 0x314418b831316b6 0xe941ce83a1037a 0x28c221fc309001e 0x148e2c0858319ee))) (q (q (w 0x14e4293c2251669 0x1dcc40345419ab6 0x1ce400e81bd18a2 0xe941ce843f0742) (w 0x3c1898317093e 0x148c51c8914803b 0x158c092871b0c0e 0x12e439185f30382)) (q (w 0xc4c18c871f02d6 0x31441b38317062a 0x746a383fb037a 0x3c1d2839d0742) (w 0x1a6c4dd449f8612 0x37c07f87150e4a 0xe741d081bd18a2 0x1ce4184800f074a))))) (q (q (q (q (w 0xb2c7068435087e 0xe8418b83130f2e 0x1ce400783a5073a 0x1c92291c583087e) (w 0x1c8c19f8b3b1e0e 0x148c5188a430ac6 0xc5c18983190c3e 0xc240de8c51003a)) (q (w 0x3c1d283a1073a 0x2f2c2b18c9c8a47 0x1c6c09286110cbe 0x10fc00e849f0a46) (w 0x6f462883130632 0x3c1d2839d0742 0x220c00ec30906ce 0xe9626a8d268613))) (q (q (w 0x52a21fc4d11a4d 0x3bba24fc1490af2 0x35ac34f45238c2e 0x3484521454380fe) (w 0xe322bec3890af3 0x8a41dc81db0066 0x1b3a2e9ca430a66 0x189235ecd5f1bea)) (q (w 0x1b2e3688daf059a 0x219236cc1010869 0x4400e46df9bba 0x134c2048acd0036) (w 0x198c2858bd90a1e 0xe4c5e8853a803b 0x16042c188c70652 0x1bdc4888a450c52)))) (q (q (q (w 0xc1a378c3070dea 0xb143788e91047a 0x127424687fd1bfa 0x10d211ec47906ce) (w 0x15ea297c9210a5e 0x1bc64e28911151e 0x1c264e289111c01 0x21a238cc5cd0c4d)) (q (w 0xf0c30147239692 0x24cc2ef85e5077a 0x21921e1c4330872 0x1b040ff47258516) (w 0x12dc19d88fc8d83 0x1d3624084f08e8b 0x223bcc07f1da1 0x32457a80211b86))) (q (q (w 0x2c7c59e86f30d32 0x46444488db0976 0x180c51486688f1b 0x75421a8ce90a56) (w 0x22b44cf8113083a 0x1c943ee82ed0f1a 0x219413d827509ca 0x23446d3889c8a57)) (q (w 0x2384295881a8f1b 0x7a428982f48a57 0x201e03f86c09003 0xb14409c6f9060d) (w 0x484403482595d6 0xd9c297841d115a 0x160c40048078386 0x340c468872311c6))))))) (q (q (q (q (q (q (w 0x1804403889d1d22 0x238a403c1c304f6 0x1e042198829847a 0x328c3fe482b8bbe) (w 0x20de23c849d105b 0x10cc765841f1bf9 0x160c40088d1106e 0x231c11e8d94907b)) (q (w 0x20ac75288e3107a 0x1f7440381c304f6 0x267c6d38d42847b 0x1be45308304900f) (w 0x227403f81ff15d6 0x1f7429588bb047a 0x23840e188650e4a 0xb2c568826e847b))) (q (q (w 0x10e424e87fd01d2 0x238c2b181df0082 0x22b46d3872311a2 0x70c301852f083a) (w 0x201c12a836704ca 0x238c15f8db684df 0x26040fd452b8cca 0x77c2b188d103d2)) (q (w 0x180c13780df007a 0x70c12a88070a56 0x77a0fdc07f04ca 0x9be21c8d950082) (w 0x15a419486a51a09 0x9be137803d03be 0x2274137849b1051 0x7ee13287dd03f6)))) (q (q (q (w 0x3a415e81c313e9 0x2ba2295c7dd0ffa 0x20a615f87258e12 0x70c29584a911c6) (w 0x2acc136452b88f2 0x37c18d8ba90e2e 0x70c20e89b50862 0x954581426d80fe)) (q (w 0x10e418d8c5e9057 0x22b4090882b01be 0x14ac0e1825504da 0x7ec45d83fb00fe) (w 0x3ad20fdc7dd11c2 0xca4352426d8082 0x9bc0fd889c9057 0x7ee47082650a56))) (q (q (w 0x3532137c12d1035 0x2e843fe452b9056 0x20ae15f82bd11c6 0x89441581c314a1) (w 0x288c13281db0452 0x70c6ba88d103d2 0x278a415c26503be 0x7a40fc86bb1216)) (q (w 0x20fe15f8a4c907b 0x227440d82ed17e1 0x33ec67b85a10652 0x76c114883d11a2) (w 0x77e13281c303be 0x20f60f4833f125d 0x1ff243acd1911c5 0x238c37984a91e3e))))) (q (q (q (q (w 0xbb43e4883f1216 0x10d420e88ad1036 0x77c080804104da 0x20aa0efc1c304aa) (w 0x22ec332849b04da 0x1bd443d41df83be 0x294440d89c505da 0x7ec0ef88e3057e)) (q (w 0x14a20efc8e10386 0xfbc34441fb8a26 0x17444f74689896e 0x1d3c559878f04d2) (w 0x20ae2c18d090ea6 0x210a0efc1df0479 0x142c286848d0932 0x155c1f28450847b))) (q (q (w 0xf9422948b58bf6 0x39a465543e587c2 0x129c24a801091fb 0x17ec1ac8b2c922b) (w 0x33406a8188922f 0x24ce2108cc08313 0xe361ab80850719 0xb36166858b0c51)) (q (w 0x62e0c582df0325 0x17620fdc1cb03f5 0x145457b42df89a2 0x1b6619586d892f3) (w 0x10ca4c0c0ff0ff9 0x300447149e3892a 0x27b615f82bd0ffa 0x51e12a81470af5)))) (q (q (q (w 0x14da4fac0ff0865 0xca42b48d4d0bd2 0x14e07f80529443 0x10ca511c49d0a11) (w 0x273a514c42101f6 0x154628a8d430aa2 0x2c046832306c9 0x9540748a728647)) (q (w 0x34741e9864486cb 0x394027893d0336 0x36c24386f30052 0x2c54180883f14e6) (w 0xd9430382551432 0x76a0cdc2c505de 0x2cdc22543d391ea 0x7a41448c210eb6))) (q (q (w 0xa2619f812d099a 0x115a47ac88b192d 0xe8c2564a398262 0x15a41394a4d8736) (w 0x311c1a6801084e7 0xf6c1db8ce294c3 0x26642194a8f88ce 0x2762562c479090a)) (q (w 0x2a0a568c0ff02a6 0x3a044458d690ba2 0x12645688439076a 0x2ec44018ce305da) (w 0x160c20f866309b2 0x82c1534ad190b2 0x266470a80530326 0xabc162888b0f52)))))) (q (w 0x24443b8862510da 0x160c42987990f3a 0x2d04401420b90b2 0x82c48888e8854f) (w 0x219430382a70f32 0x107442a885915a2 0xf3b 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(2,4685968444013859700798),(3,208915598884909),(4,19949194611137382822494212),(7,163),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,9408960997608910299296),(16,153933305790469),(21,1121518367436062918),(23,66497856775238581711192197),(27,66800826099900788803485832),(28,12080947341),(35,3468379716069084962823),(36,14905446626106523615254),(38,572025878662783007),(41,123708212748441),(55,423386198627786759),(58,1261048031395127301),(61,328801257382903825),(71,6641516992599805034512),(74,900810645385060486),(75,1121523316177952969),(76,386578382959305066761281567924922548912145),(77,76775866388575340004229286),(79,7674552683927042113669),(83,1139536065084325975),(86,9482761497892474789984),(87,75264155698221294521008294),(88,5517483923995862828773450400727046),(92,1139547610224853079),(98,7674620241769743351944),(100,423355409080950803),(101,1932092070642745363),(103,7342691439533838475398),(107,9187550532977523703905),(108,169328817643540),(109,34088887402518),(110,968373436022988947),(112,168797668150216573936684183444274720972806),(115,10330307299411914457093),(120,15237474531174938746924),(122,14765162643),(137,1026920227353051161),(138,423386195406520339),(142,421967749342159459622477478531062644752388),(146,139103523373143),(149,1148553160010948758),(155,14362542231),(156,572013783833624614),(161,13134568224772870938629),(163,56631627317301),(176,202317320953929),(178,170432825565206),(179,75566055071188231870718099),(181,572013784035156041),(183,14966513791),(187,1441203012210237461),(189,9187518998432538239112),(191,1153060607929049303),(192,197370860421158),(195,572025879535591486),(196,6936696433976968110220),(197,623988277361513036796581281932),(198,9372085527155850346583),(202,1157563659410702489),(203,128457076242218155735048230),(204,703178657696796512912113115156),(205,572025879266762781),(208,8560320695475333660825),(209,1288081172555046926),(216,6287809446716622969688732872097796),(217,1040449724912705683),(218,1153060609606910157),(219,139103322169492),(220,139103322169365),(221,123709488013469),(222,118207298977924),(223,1148557009912398039),(224,76775866388575340004491462),(233,10773348927599370608644),(237,98967590576260),(238,125355869642884),(239,17047003262),(245,1333122116966621191),(249,11678310534),(250,15436464295),(253,3800484180133484576788),(256,563017030878871605),(257,1108007568822427783),(259,1108009217821368518),(261,63641415244731995974134712831205916724),(262,68723637919766),(264,1026941675414061256),(265,563017031013408828),(266,124830151204862002941583385),(267,102266259734690),(269,10773389486384832880644),(270,4612140935320965709853),(272,139103322013844),(284,1711436585126035507),(286,77379738971042148947386528),(287,11879637126),(288,7379269639967642918941),(295,1450128),(296,1071984270166769830),(300,3209972179398599802899),(305,102266662445202),(307,238047824355336),(310,14765301893),(311,139646433157143),(312,9187519004479583731846),(313,1121522215256924358),(319,117653515739159),(324,4685936913317500534815),(334,126035017979635242799349786),(335,633902378470275646620127625372),(339,14094123190074401808436),(341,1616862093402497118),(342,77380661420849021262217422),(348,7707625167344263710334683779022877),(355,1387137825308385300),(358,1711436584051908637),(361,9445872513895646904477),(363,1139514621721690274),(364,139103523217565),(365,1603338098971279413),(366,1148557008570163353),(367,1108009218089869462),(371,138554371571901),(378,486444291670196260),(379,4686022494356817879087),(385,563005484933038140),(388,9798992004),(391,188022797295683),(392,1121523315976626377),(393,887298196832829572),(394,896305396087570564),(395,950348591616016516),(396,124804368744580),(398,14020336212679850819691),(400,1459208065542299652),(401,4645201700444790253693602452676741),(411,1026932878649892996),(414,1612345298024783945),(420,76171514145718918536831172),(421,262474119257666047147497807878),(432,963883583378350214),(433,1035941177416278150),(434,279256165802811417),(437,1335320),(438,572010484829044761),(440,64987400661665223802036359),(441,1474585),(443,2951807853050911178760),(444,1477224663142137881),(454,70126220870269782511984775),(458,7416311777694326096007),(459,1585320401323089951),(460,15053020595190753755202),(462,923326993851793540),(464,932334193106534532),(466,9076811512392852299911),(467,119860593524899),(471,15054200542142220845125),(481,1153060609539670164),(482,16913375373),(484,24696840271),(487,55528894382109),(488,172884213733446485517758204979046546325508),(489,54407750028864899391848580),(490,18445188565120529758305334745335291919),(491,8264713358805847171145),(498,131406069620886),(504,4686022490508124471369),(506,1585320400316342301),(521,77380661420850670529659086),(525,53332153073695),(539,1076480171736342663),(543,9076811514592211124359),(545,153937466564615),(550,122608969900183),(553,122060220711062),(556,1013428127551529110),(557,70126220933327874010955926),(562,136345952116809),(568,140754468610253),(569,14698111124),(570,609136020754357694537387278470),(580,262472305979671133941301526556),(581,307041169708493860410606764060),(583,9335174024613144043607),(591,693267278405405726601897902086),(597,9445872513899338244253),(601,122408425186410819356295234),(610,1540281106178498585),(611,9482761497892474789940),(613,1002763471860651042048936787999),(615,47830836387848),(642,120960708944025),(651,130307430326444),(654,114853413662641073013882917),(657,1148553160078090418),(659,8117346605888185802900),(660,30528992813381748808515604),(661,8560320685028899192964),(663,1049454175321366676),(664,71637304308265030409142420),(672,567044850418962585529831628948),(673,1265551632163700761),(675,1148557009174143191),(676,69520540322203174593167495),(680,75264413966151874383954022),(681,126041880880021943932592164),(682,572025879065829470),(685,125357748822163),(687,1148557009912176828),(695,1387177408666705956),(698,126451018555465),(700,9298203974172413665476),(701,1387164214594281522),(702,76170886956420412210725060),(703,69825901174809),(710,13134644785966536564809),(712,307042076882518952194490089516),(714,465559453355915470246574510146026247233558),(717,138554371768524),(718,9408979025202096079020),(719,138554371571884),(727,7748194942240954539450896461873196),(728,162730271252485),(733,139654017630382),(734,77380661434359820144066734),(735,139654017433774),(738,125908847091913),(739,176478999117904),(745,5111741693517791369873487394406565),(748,1108007568822427798),(750,9298271529816292950212),(752,1044962120431984774),(766,9076870068535266394286),(767,162734499274760),(775,210015244632123),(778,6778429469),(782,1144052860663316666),(785,196819964190790),(795,486445391383494692),(800,10940022939),(801,9076811512392852299977),(806,9482775003198496850098),(812,1153061708313116862),(813,15302172813),(823,1751936540138848260),(824,4686035998004511760409),(825,1787965337157812228),(826,262470492037476336092465086468),(827,1751958533056086060),(828,1823994134176776196),(829,1842008532686258180),(830,7748447747163028619411),(831,15790975927630359339028),(832,3210012724991264759828),(833,21475876895),(834,21475860509),(835,21542830160),(836,3579060206902843064342),(837,3350793),(840,3514641),(841,1769972931565568044),(843,140204713124072),(846,3449113),(848,3514649),(849,3547417),(850,8560320690527531335812),(851,3318043),(852,1148557009912316094),(853,3514653),(854,3547421),(855,3383583),(856,3514655),(857,3547423),(859,1319612968828518444),(862,122115601665565293843791916),(863,24698003566),(864,19792887201800),(866,3547433),(867,8707908163813707776141),(868,120959433679001),(869,556765093148058399595943209412217467682845),(870,14499618272979467206722),(871,1819512527466643500),(872,1842030525603495980),(873,9187167668176331112477),(875,3137893),(876,115462211051653),(879,9371936889125150375988),(880,2548009),(882,572010484828905494),(885,3547447),(886,14942340130748496445506),(887,1878068121400131634),(888,15385147562958699069493),(894,3547457),(895,19865067556),(896,9371927889075674161278),(897,1472735356159115308),(898,14610321265866765189166),(900,15385147558008749203492),(901,30830486416546749686530052),(902,125907571515539),(904,22079701072),(905,3481929),(906,1878060425019826196),(908,1711436584522055740),(909,1134987379439861884),(910,14610298737421724516418),(911,1143994578694602878),(912,911198226375359866452390543440),(913,1153060609539711124),(914,563000534983155748),(915,53332488618046),(917,3137879),(919,3800421137436625059862),(921,1008886589873487968),(922,103915929854108),(923,2515281262251981717995589676318748),(924,810728206269186100),(929,62870046267194771252543621),(930,29319661214948087363190792),(933,3416421),(934,1585335794821365837),(935,3481957),(938,495452590638014502),(939,76473745605127276378947784),(940,3449191),(941,3481959),(944,307042076661112988414421516332),(945,572010482547023901),(947,4422080338314117699579800034803847),(948,311994441502579288907440308268),(952,3481969),(953,47832312832029),(956,3579091732649990103062),(957,55529901097013),(958,32038969451238373051219972),(959,9335065921724982919302),(960,139103322128532),(961,138548934582325),(962,51177427936563469212387987540404125700),(964,391846156487073817),(965,136354073264332),(966,9371981927318366642201),(970,136904097587350),(971,68726255222837),(974,41376846315335562203279112002834767924),(977,109961364504585),(981,140204713017569),(982,109960826658825),(992,1148554808607236246),(995,1144037465621381325),(996,170430141186079),(1003,12987985061900783788040),(1008,9224493560170953719986),(1009,3800484190580187316277),(1012,572025878461734937),(1019,4058747620308933984294),(1023,9187514494832574906515),(1024,59380540940324),(1027,1121532105357598745),(1033,3473468),(1034,9445746393866841956512),(1038,8154032891064920555542),(1040,4685936921015491215398),(1041,1148541615004549255),(1042,19932356637),(1043,1153061709319733421),(1044,68725651185700),(1045,4612149944718371233828),(1046,9371648620263944061020),(1048,140754468380829),(1050,454897651251847218),(1051,9371959420865102192748),(1052,59380540940341),(1054,463918595274326038),(1055,562984041838952484),(1056,9445872513899271258316),(1057,8486484173537817460935),(1058,69825901371423),(1059,1153060606586691772),(1061,1914085373479821320),(1064,1153060608129867924),(1071,1860053722890649619),(1076,1153060608130424980),(1078,1657393389127671825),(1080,8486403092793753395252),(1081,170430141284371),(1082,1144052852273750069),(1084,31133418915284153847300127),(1085,175930249560117),(1086,69827377815653),(1087,1035926878865449012),(1089,136349240836228),(1091,170430141210655),(1093,98966516506685),(1099,9445746393866841620625),(1107,1616862093603823717),(1114,70126220951342273326080198),(1120,123323420671528301392281666),(1125,15089828501747556081673),(1130,115465624213971494951764030),(1132,1076477972109123735),(1134,8523669512),(1138,21475328031),(1139,886463599641378489965073776712),(1141,83573018345605),(1142,9335178537559155777589),(1143,194065480204308),(1144,1148557009912447198),(1145,1720444885033271327),(1146,810733703223148636),(1147,125908243038405),(1148,4161060886),(1149,3023205),(1150,9076843046387410583703),(1151,3579060201952221798408),(1152,12618009843414641926169),(1153,1148536116574019782),(1154,3383639),(1155,936859236700397701),(1156,194068701454358),(1157,3383607),(1158,279244069295800328),(1159,1720444885033295903),(1160,3416445),(1161,3121505),(1162,121509860581509),(1163,1040455223410835663),(1164,1071984270166614182),(1165,1720444884832018494),(1166,13422362687),(1167,1153061708313116883),(1168,14094540948),(1169,544759511306622050728527675525),(1170,1265559329550417945),(1171,3468379744106631577620),(1172,227057674731542),(1173,1153060607593316540),(1174,227055661408287),(1175,3800421130838011592726),(1176,170428396429350),(1177,13154820243),(1178,1396163717401845791),(1179,9445881522747793440916),(1180,1148539965200285846),(1181,21476384830),(1182,3383679),(1183,3137917),(1184,5172633493308021695802744696799422),(1185,115462211281029),(1186,3121521),(1187,4686036004056188289104),(1188,31133049917337438513209366),(1189,1148557009912430812),(1190,8707854093673433104436),(1191,1612349146651205702),(1192,120960373399705),(1193,3121473),(1194,1148557009912299708),(1195,170980568432720),(1196,139654017458350),(1197,562997785734127641),(1198,9408979012007419617453),(1199,74357535088955371162083490),(1200,8264708866751494619208),(1201,3121461),(1202,13245226163519336554518),(1203,77380587633794102684270645),(1204,1049422282772512792),(1205,13209264933140576059430),(1206,3579091739247999860758),(1207,3579091739247999860806),(1208,3514721),(1209,2892097),(1210,176478126587984),(1211,2576175536713622981926657091674158),(1212,1121523316177797284),(1213,169331569164341),(1214,1932097572764876880),(1215,4686035998008136040479),(1216,1143998427991883804),(1217,1040449725517078678),(1218,115465033918161135642271766),(1219,7933005284632488460420),(1220,900767759061950487),(1221,123709152665801),(1222,1153061709319864508),(1223,210015244730462),(1224,2809918),(1225,59157582658987022389330030969271533572),(1226,2629943),(1227,1720444885033345118),(1228,84122639171612),(1229,120960038019220),(1230,1026938371174146134),(1231,136905774579798),(1232,8523702366),(1233,9335169523762027266236),(1234,136349710721076),(1235,2547774),(1236,1143996227424518168),(1237,905331839077220404),(1238,23958749264),(1239,262470492037476332793191841836),(1240,896315842521899142),(1241,720662262310944904),(1242,14765711508),(1243,8523395679379461947524),(1244,77380587633867778487451858),(1245,1261055729318699028),(1246,125908712800453),(1247,125908846542981),(1248,2891838),(1249,1044947826982305928),(1250,3416373),(1251,1144052860663341242),(1252,4685896367176086364180),(1253,8523849822),(1254,563017030140936221),(1255,1121527164602982598),(1256,3383655),(1257,69827377815605),(1258,1720444883154198590),(1259,34714098371530974360876913147404806476809793323014),(1260,633893308833016551885543088190),(1261,140204712927420),(1262,8449622215535994978509),(1263,5192928283521803745930055792517254),(1264,9445872513899069612189),(1265,120410617389204),(1266,69827377815614),(1267,1008875042450612262),(1268,810701265616691252),(1269,20871364668),(1270,9371891829487295766581),(1271,1711436586065633340),(1272,1387177408264028205),(1273,3121509),(1274,120960373203097),(1275,55529364168724),(1276,14020097521897922011165),(1277,1008921229187940551),(1278,9076816019291618558130),(1279,14430011540),(1280,176473696837640),(1281,112713432014996),(1282,3449161),(1283,107762676867165),(1284,138546787311639),(1285,127008023060630),(1286,141304157438079),(1287,135254830145686),(1288,1144038015242321948),(1289,14765744324),(1290,170432825540646),(1291,32988905914399),(1292,69823015305254),(1293,3579091732649990455304),(1294,175932061483032),(1295,175930249560109),(1296,1121522214786859156),(1297,1013431975908999325),(1298,454896551270432806),(1299,4161060872),(1300,14765432979),(1301,1044961022799585444),(1302,3579082725450735730705),(1303,13758783636),(1304,1026940575633997924),(1305,10201063448),(1306,19865575462),(1307,8707908163813707776172),(1308,9076766473646993776787),(1309,3579091732649990471688),(1310,9445881522749001547998),(1311,1013423728967811229),(1312,262474420603587145679784525828),(1313,9298203974172413624516),(1314,3449129),(1315,4612235510914549940301),(1316,1724948484660625468),(1317,1589839396126556220),(1318,1135030266232430748),(1319,9298203974172413624453),(1320,169328817643556),(1321,114861087508179586625536036),(1322,1540300898059345987),(1323,9335097462319832735945),(1324,2621567),(1325,170428463489062),(1326,4686022487209388245054),(1327,55529498443829),(1328,8043748802220925706402),(1329,3514711),(1330,1153045213423935648),(1331,162734499340326),(1332,170432825565222),(1333,1837510434241421316),(1334,1711437685778513980),(1335,4612172460519632535612),(1336,563017030140674077),(1337,279256165802983444),(1338,193520556802121),(1339,4612235510914550038588),(1340,139102650998932),(1341,1044961022799282309),(1342,140754200363239),(1343,571978045477560328),(1344,1148555905367113890),(1345,563017030878871612),(1346,4103740028798797157981715174980238353845567526),(1347,40134724755476),(1348,1010196854899879905402200621122),(1349,3468379744108309430294),(1350,1711436586065633372),(1351,1004424226965717044),(1352,981897982155882520),(1353,3514697),(1354,53331213066245),(1355,360328107061985288),(1356,436889300727283720),(1357,1855552871975321687),(1358,999917328669024391),(1359,1540278906014556182),(1360,1026930674592751688),(1361,153933305790481),(1362,1540282755445891091),(1363,139102650998985),(1364,8523669605),(1365,6641476438213530296372),(1366,69825766850613),(1367,1477234008990990344),(1368,1477234008990990361),(1369,3547445),(1370,69826371133471),(1371,1044961022798503973),(1372,99516138307731),(1373,9371914347487110922366),(1374,9408965512754617892927),(1375,1711436585126035539),(1376,114861087508179586625601596),(1377,851279847053607069),(1378,7748321630426986422324),(1379,60479649857616),(1380,23690313808),(1381,59380138213456),(1382,1013429776953188487),(1383,9482747975546707083364),(1385,2924841),(1386,2695449),(1388,436889300727177236),(1389,74357129229031411410845828),(1391,3375231),(1392,69827377799228),(1393,9335097462319832473764),(1394,162732620169241),(1395,98967590576263),(1397,3481897),(1398,19792887185416),(1399,463918595072901145),(1400,68723033817119),(1401,20892398829576),(1404,32987026735124),(1405,1711436585126076507),(1406,170426852696089),(1407,9445881522749001547966),(1408,238057085517846),(1410,32987026735112),(1411,14094073949),(1412,14093623317),(1413,8523669557),(1414,40136201150486),(1415,153936527040534),(1416,8377269068686499480202566817071126),(1417,900818888030822452),(1418,69827377725500),(1420,68723637919782),(1421,1008859098927800343),(1422,15385147558008749203476),(1423,1860038328989499417),(1424,77380587633858430155210914),(1425,15033172031),(1426,1720444884832018526),(1427,1612358493842235462),(1428,1121523316177813670),(1429,631419243840446821342454792354),(1431,1040455223679312073),(1432,135254360244374),(1433,170430141087775),(1436,59378527404049),(1437,76170591758966841065111705),(1438,423386195809214484),(1439,495455339551670310),(1440,1720444885033213983),(1441,495455339551694884),(1442,12618469214426065682454),(1443,11474446831480069406758),(1444,9445872513349582594196),(1445,9445746397715937624221),(1448,1144052858179518559),(1449,76170886956420411942076580),(1450,1153060608667295932),(1451,12819161239),(1452,9076843046387410083975),(1453,115461875736729),(1454,1108003719926767687),(1455,1477288985042165785),(1456,118210654806169),(1457,6778429487),(1458,1013430327111630998),(1459,572025879401300048),(1460,75264192600716641195188359),(1461,1135011021691650204),(1462,1445725306757038142),(1463,572013783833608223),(1465,8560329696077853819015),(1466,140202431144134),(1467,14362534021),(1468,124809670926537),(1469,572013783363846175),(1470,202318663221351),(1471,29058646076),(1472,25703202876),(1473,77078356174455571280724124),(1474,66497856797758229383905413),(1475,1612345298226176073),(1476,9408843898519966613556),(1477,6494006103054195196039),(1478,1135033560404377661),(1479,1135017067729715261),(1480,135254830145734),(1481,93701196901652660139024406),(1482,170430141186055),(1483,69827377684511),(1484,140754200363223),(1485,2776757235512914993368989790643019476044849204),(1487,1108003719926571031),(1490,4612163455519736479804),(1491,15385147566807594008612),(1492,1477234008990973960),(1494,1033125767164584837124),(1495,9076766473640080891927),(1497,118210990350469),(1498,196821105041509),(1499,15053020599039849799746),(1500,196819964190821),(1501,1035942826683719814),(1502,14094708658023879139353),(1503,3014763),(1505,3023129),(1506,9335088447419096809500),(1508,9408956492909435797708),(1510,170428463259667),(1511,71939646596699983966314504),(1513,120960373399709),(1515,196819494387782),(1516,1153045214430617760),(1517,7674777890300112208007),(1518,1144037465621504206),(1520,1062975421308903557),(1521,1148536116574019785),(1522,77380587633862830148174025),(1523,120960373399685),(1524,8117513257767505510534),(1525,170430141087763),(1526,1612358492500041798),(1527,129358973813875800636145693),(1528,60479649685566),(1529,633901773084934054531067977877),(1530,110628150043578852197384245),(1531,1144034165945630846),(1532,139652338819167),(1533,1711436585126035547),(1534,1396185707030241305),(1535,79171347423262),(1536,139102315061401),(1537,14130629332913430413334),(1538,1589840493758890006),(1539,1603350193733673028),(1540,279256163923705876),(1541,208924121587772),(1542,1711437685778587708),(1543,564567156582745544208336289949),(1544,120960708944029),(1546,208915598639163),(1547,127008694264015),(1548,127008492937417),(1549,2804229396311583113222),(1550,67624126349334),(1551,7220787912409933663549492291813412),(1553,138546786803735),(1554,15385147566807594008644),(1555,1603340847884836932),(1556,77078356174452266839613462),(1557,33551491928950896100589612),(1558,210015244501051),(1559,120960709066900),(1560,19949194611138482535448580),(1561,108312969494662),(1562,170431214927919),(1563,3800466176181677580313),(1564,202315508604967),(1565,162734499110917),(1566,69823015329814),(1567,9297974246605583335548),(1568,118207567093831),(1569,9298167939327006572692),(1570,2550390806),(1573,131398149677118),(1574,9445881521099734106175),(1575,1603336999258324997),(1576,981902380337037398),(1577,1540353673946349590),(1578,40136201150484),(1579,69826371108926),(1580,2031641),(1581,235851754471504),(1582,122060220211335),(1583,2951807851951399550984),(1584,8523538463),(1585,139104865722574),(1586,572025879065509948),(1587,1026936177184374916),(1588,3579082729299630088217),(1590,9335097462319832539309),(1591,154487894032464),(1592,436900845800595476),(1593,1144052852139499615),(1594,9076798001593969737874),(1595,1477290092405530632),(1596,8412697195593711812805),(1597,8412697197792869286036),(1599,1337624621243465764),(1600,4685968444013859643454),(1601,14429167637),(1602,15301640255),(1603,53332622934076),(1604,56631627399176),(1605,1148557009912430780),(1606,202318528946256),(1607,436900846270357512),(1610,1878060425020194884),(1611,68726725247036),(1612,4612163455519736479773),(1613,1661881595122647120),(1615,8389361709),(1616,3121212),(1617,68726725247005),(1618,68726725287965),(1619,32946955232168386186657838),(1620,8560226109437932347527),(1621,9076843046387410583686),(1622,70125962606845551457730696),(1623,70125962683406745123029128),(1624,15436906723),(1625,3375166),(1626,69825297104918),(1628,6912720918),(1629,572013784303386646),(1631,1720444885033402462),(1633,6912720904),(1634,9408961004756541432034),(1635,1711436586065690677),(1636,1076488417469587590),(1637,68009825913684786888851607),(1638,110514140446885),(1640,125908511432852),(1641,139102650605721),(1642,1878069772278341692),(1643,1724947384947744828),(1644,1715924790651093072),(1645,202317388062737),(1646,63778253305456582278062212),(1647,59380138213393),(1648,74357424376962982666748038),(1649,981897982156111924),(1650,1720444883556876350),(1651,60479649841232),(1652,128106326491301),(1655,572025878931538000),(1656,1585320400987488287),(1659,1121526065091354820),(1660,626472924587516475052981297332),(1661,1121527164602982497),(1662,633901773896604306773737439446),(1663,8560329699926614810820),(1664,14765711556),(1665,140754200355017),(1666,125908847050953),(1667,1616862093402554430),(1668,1603340847884836900),(1669,3579091739248268337174),(1670,563003285842878486),(1671,1116962533086240797),(1672,1540278906820018201),(1673,193520556818509),(1674,9224480049372071608498),(1675,609138741206458775317889220742),(1676,8389435445),(1677,14765670533),(1678,210015244755038),(1679,1261037034668236822),(1682,1148544913002610895),(1683,1108007568553951367),(1684,1544804497686716438),(1685,76775608134141813517041800),(1686,9445746397716004675733),(1687,120959769223301),(1688,15906668685),(1689,202317522280521),(1690,9408884439714182586569),(1691,8744788127965018103940),(1692,262463237744553761983627837444),(1693,8560329692229227577479),(1694,8302025743298712903840),(1695,9445881514501254799550),(1697,136905774579814),(1698,1040449725517054102),(1699,1008926177124515936),(1700,2150128559605231266784510059003908),(1701,12101501009351378804804),(1702,125908175888532),(1703,1612349146650796070),(1706,1245237),(1707,1878056576527925284),(1708,1108003719927357575),(1709,8744747577974843482260),(1710,20871348255),(1711,1819524075560099884),(1712,138003609215111),(1714,1607818055877165076),(1715,1108003719927685270),(1716,32988704530454),(1718,120959769190533),(1719,125908846616709),(1720,69827377725469),(1721,1612356293946564646),(1722,140754200355045),(1724,1860056472005361702),(1725,2621471),(1726,9076870067985174806567),(1727,9076870068535266394247),(1728,123708817047700),(1729,140754603155688),(1730,140204444549345),(1731,391846156487090201),(1732,136904097587335),(1733,175930249560093),(1735,1855538575371026452),(1736,1860043277261791305),(1737,3210102804131778953241),(1738,125908846977172),(1739,20871168008),(1740,170431215026229),(1741,586853704768434610782174871684),(1742,1787976885251268612),(1743,1031445274437263513),(1744,1033125766064871882756),(1745,125907571474579),(1747,56630687899673),(1748,1153061706366836926),(1749,732892543517704484416808697860),(1750,9187514498681872695496),(1751,37782953658532082238308398),(1752,9335065932723052249140),(1753,2150185509078721687468452836917285),(1754,20736933896),(1756,55529364168712),(1757,9445881521099197178046),(1758,1860038328989302809),(1759,202318529020005),(1760,1711436586065633325),(1762,188022797295635),(1763,871606505633623526136498110493),(1764,69825498636319),(1767,139103322169477),(1768,162730137034769),(1770,69825901404213),(1771,8560226109437932413073),(1772,1711436585125773371),(1773,1026920227352551447),(1775,162732620152857),(1777,53332622778428),(1778,49183586034506050279470861302949363716),(1779,572017632325853209),(1780,572013784035155993),(1781,1387164214124322836),(1782,208915598770235),(1783,2150190460839210870385627984396327),(1784,19864395781),(1785,169328347815956),(1787,222108462866476),(1788,1135026966690889852),(1789,9298172442926567202940),(1790,9371959419221405409406),(1791,1711436585126035509),(1793,1819512527668027438),(1794,1153061707239112815),(1795,1603350193599184932),(1796,77380661420849020725223623),(1799,77380587633858429484122274),(1800,1387164214124494893),(1801,202317388111919),(1803,202317052379183),(1804,6641507992001781465140),(1805,1720444884831682607),(1807,1117016417277452433),(1808,153937466564628),(1810,633902075205685974649395609806),(1812,3023169),(1813,9076843046387410321519),(1814,463924093772226582),(1815,196819494387759),(1816,3022910),(1817,1139547610426384585),(1818,24696946767),(1819,262463237855234218179547938820),(1820,1148557008704381135),(1821,1148554259522642124),(1822,815249950523097250),(1823,10552235719785313460246),(1824,70126184003803232857030790),(1825,6641535013599545688116),(1827,1112516666678870180),(1828,53332488618044),(1829,14905541226990418763829),(1830,262474421489161483201370275844),(1831,59378997116988),(1832,32038969473756369778688004),(1833,1720444883556876319),(1836,1932095923027591238),(1837,1612349146650951731),(1838,9445881522749001294014),(1839,233653603672137),(1840,1153058410315161801),(1842,103915929772164),(1843,423386199231971335),(1846,2213847999418284015624),(1847,8265042121578645217305),(1848,8707908163813707776177),(1849,3579060203604106715161),(1850,1044961022799061125),(1852,12080111668),(1854,3579091732649990103060),(1855,9445872513899271258321),(1856,9445746396615687774361),(1857,860291444757594268),(1858,572024229798068284),(1860,9445881510652762808527),(1861,69823015329812),(1862,233653133942837),(1863,1026935627428962436),(1866,1603389776487817269),(1867,77682819007702244307738788),(1869,34086538362897),(1870,463924092832628744),(1871,5903647236803349586053),(1872,1148554809681158351),(1873,5192928284428498070106432272318560),(1874,1139547611433074913),(1875,7220787912409933663550592340410414),(1877,115465624213971494951698470),(1879,1445703310819639303),(1880,9445872501804106473676),(1883,1044961022799741061),(1884,1932097572630618143),(1885,1819630179841818677),(1886,127008962584740),(1887,628947897418293169825456177318),(1888,1139547610493542625),(1889,1396239036230328373),(1891,1396199453207445528),(1893,9187519001181518635156),(1894,1148557008301531284),(1895,136345952116761),(1897,123160269340877),(1898,1139532215585505332),(1899,564563529583925776382690467982),(1900,1540282755714834454),(1901,1540300897656692758),(1903,17614238568165740544017971682778382365),(1905,3547196),(1907,9335183030162929844424),(1908,270245117116448776),(1909,16980336836),(1910,391846156487041044),(1912,10201260055),(1913,1564845),(1914,631425893781140039931692155036),(1915,77380587633862830148174024),(1918,1143983580423331863),(1919,1603336999258365957),(1920,1139533865859792992),(1921,1044949476249731207),(1922,9371981942711529603125),(1923,56630687875097),(1924,279252317310844957),(1925,9076838540037728886919),(1926,9445746397716005118153),(1927,6641530511650326749316),(1928,3468379733111917977608),(1930,9445872513349582594236),(1932,1333175451066171428),(1934,9445872501804441936072),(1936,65894242622850078675615876),(1937,454897650782060573),(1938,572004983512440840),(1939,9445881507353288368288),(1940,76773430837319581804601396),(1941,1477236209624883205),(1942,2621487),(1943,222122824515613),(1945,815235105437220888),(1946,1855536378965319711),(1947,53332488675359),(1949,153935184863237),(1950,1612345298226176079),(1952,900773258164101192),(1953,84122638991388),(1954,123323420585954960468361245),(1955,1720444883556851799),(1956,96717976684280812919078941),(1958,1261055727976554521),(1959,15089733919008555704326),(1960,65894242622850079749456006),(1962,10330987377042521268232),(1965,423386197285609491)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739529 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3192474c32f1b01 0x12346714ad185de 0x222c5248d1c95af 0xad435b81d29493) (w 0x18a40118219186a 0x24440fe81f90472 0x1ddc3b686eb0d8a 0x30d210cc1e90b96)) (q (w 0x1ad433b8e2f0baa 0x7f40fc802303a6 0x1dac37586c513a2 0x338a35bc1e90eee) (w 0x2ea56ec40d080e 0x2740fc86c30d22 0xbb4058409d83a6 0x2bac34886f9060a))) (q (q (w 0x2740fe80010d86 0x214c56e87a900fa 0x1a3c34686b51cc2 0x117434986770be2) (w 0x30ac2d285a710ca 0xad435b85c90b46 0x7a428c885d109e 0x2bac409400187da)) (q (w 0x2d2a04ec07d03fa 0x2743d48add09a6 0x21942f88e6110a6 0x16242c5800115a2) (w 0x146442e83ed0432 0x35d442d81e902e6 0x136409c88648003 0x12bc4018ce305da)))) (q (q (q (w 0x3a0428684a10922 0x35d442d81e90002 0x384c33b4001834e 0x74c00086b50c42) (w 0x287c01182b51116 0x1bcc0fe81f905fe 0x1b9c4858aeb0ee2 0x216c0f4851910ba)) (q (w 0xd6c15640019aea 0x114c2f2891f1992 0x215408784d708aa 0xbb40008b33050e) (w 0x15a46ba885b03d2 0x2792000c8030be2 0x4432802385de 0x2192000cd7510b6))) (q (q (w 0xb7440182af16f6 0x35d442d88551e2a 0x114a04ec00110c6 0x135454e850d1776) (w 0x18141778e848163 0x18f431a894d055e 0x218c6d88ce30b26 0x53c1ec84528177)) (q (w 0x74e26a8bd90a0e 0x21943d4807d11b9 0xf9405885470356 0x365a058c85310b6) (w 0xbb43d4828700fa 0x43c0a78803112e 0x2740bf80bb0162 0x15a4429800110c6))))) (q (q (q (q (w 0x66ba885b03d2 0xbbc40184cd0271 0x36142fa886510aa 0x216c0f480010c06) (w 0x353c50a40019aea 0x218a04ec5a303d2 0x198c43286650046 0x24ec0c940238002)) (q (w 0x24c3d080a10dfa 0x3cc25781571a3a 0x24e17781bd136e 0x28c19985410315) (w 0x128404980fd0143 0x218c40f82df19c6 0x248a049c1a70a2a 0x64a051c39f0942))) (q (q (w 0x30cc01d853505ce 0x28c6718a430922 0x24c098814d037a 0x2da41888cab06b2) (w 0x14542f9866310ca 0x216c26381a70ac6 0x24e00086650046 0xf842cf82050bf9)) (q (w 0xcb461983610a6a 0x145447e80651486 0x128405040a3801a 0x622050c5150146) (w 0x14d41de83c505ce 0x1ce406a83d312f2 0x23f40a680650142 0x69c2b185150be6)))) (q (q (q (w 0x1994011885b098e 0xd82050c0930002 0x2d64655837f147e 0x14542f98a431366) (w 0x216c26381a70ac6 0x24c00086650046 0x81405740a38142 0xef41b08a3700ce)) (q (w 0xe6c28a8563064e 0x2c46cd8cf68163 0x198c051839b0382 0x14542b185f30002) (w 0x24e049802310b6 0x24c07e8e7502ad 0x145426381a70142 0x1994011885b0ac6))) (q (q (w 0xffc5b340018002 0x23423c87a910a6 0x3f40ab802f0112 0x347422f8a848047) (w 0x2bac3b887a1151a 0x1b8c37386eb1222 0xad42c18607050e 0x61c2d485ab15c2)) (q (w 0xeb4244402f85de 0x1bbc28f8a8d08c2 0xa0c371874b1222 0x1df42ac825d0a22) (w 0x8c087802f03c2 0xad416185a10b52 0x61c3038583055e 0x218c0b981a715c2)))))) (q (q (q (q (q (w 0x219433284c705de 0x21744278d8514fa 0x7c000885909ca 0x341c5dc40238be6) (w 0x442c82ef10fe 0x2194303802310b6 0x126c68d40239b0a 0x218c33286030bbe)) (q (w 0x35b409240238046 0x46e7808990aa 0x53c22c409390c6 0x126c04940a1902a) (w 0x12744ec409390c6 0x180440182ed10b2 0x28e04980010046 0x28c0d3888b0605))) (q (q (w 0x11e440182ed10b2 0x21b2051c0930002 0x24fc54640b19c62 0x35b205dc60711e6) (w 0x198c74440d58146 0x181c10582a68313 0x2154671818910ca 0x107420f879d0662)) (q (w 0x24c68d81010872 0x8c000856d0146 0x17d45c8402381aa 0x2532051c8550127) (w 0x10241dc88530162 0x7e660e8a8281ab 0x218a105c5831116 0x143c0a9820b126e)))) (q (q (q (w 0xbb409680d51d02 0x2154331800110b2 0x2b7428740d590ca 0x3543d4420b8356) (w 0x126443286630416 0x135c26c880319c6 0x218a06ac86509a6 0x12bc24d849d1492)) (q (w 0x335a105c47901aa 0x8663038d1d1116 0x354257800110b2 0x1554765885a854f) (w 0x107c3ce8739159a 0x216407f84330842 0x82c25780230002 0x338a06ac2a701aa))) (q (q (w 0x2f6473f84710c26 0x439181530a1e 0x35443186650416 0x126c696872281ab) (w 0x222c1768e4e8417 0x141c0d383ed1006 0x127447a42a78a16 0x218c2c182a708f2)) (q (w 0x35400088590416 0x4cc09887388417 0x216c4538bec854f 0xa9c22989b70672) (w 0x21f442d42dd903e 0x442c866510c6 0xb9e105866310ca 0x133405d847901e9))))) (q (q (q (q (w 0x215439c80f31006 0x2b401180d505ba 0x2194332886309ca 0x82c00088590cc6) (w 0x26645cd843281e7 0x2b40d3817305ce 0x19944318ae109ca 0x198c432800110b2)) (q (w 0x1394056849d0416 0xe52181c20b0cca 0x69c079830301fe 0x82c33284e5015a) (w 0x2ec2f48b0681e7 0x200c0f084cd0ab2 0x3cc087814d005e 0x180417781870b42))) (q (q (w 0xb7442a82e70be6 0x198c332886510c6 0x216401180d50416 0x642e884f0002) (w 0x108447e80650e71 0x125426340238bd2 0x2704276402f8926 0x338c1a7839107da)) (q (w 0x319c2198479005e 0x54417680231242 0x215425d85f30c06 0x442b8803054e) (w 0x18c3b8872081ab 0x160c39c872d00ca 0x105c2f48421088a 0x2e463383fb10c6)))) (q (q (q (w 0x216406a856710a6 0x215425d85f3021e 0x442b8803054e 0x23f46a688d880c7) (w 0x33ec2b185150046 0x442b82a700c6 0xff451640238be6 0xf8c1ec87430f52)) (q (w 0xbb465a40638672 0x200c43284af00cb 0x18c09d890308a2 0xec1958ce310a6) (w 0x10d44908479005e 0x43c00088571a36 0x180c011800b001a 0xe4a017c5f3029e))) (q (q (w 0xd841988d6d076e 0x23f406b83e119c6 0xbc2f4841d083e 0x17cc000885702a2) (w 0x1ea2017c0230016 0x2934031c09f19be 0x2c1b083e307b2 0x442b856708f2)) (q (w 0x158c42c88630b06 0x3ce25c83d081ab 0x2d5c32e83e700c5 0x17cc00088570ac2) (w 0x2d5c547894080c7 0x29342d9856100c6 0x11e42f980010736 0x2d5c769865c80c7))))))) (q (q (q (q (q (q (w 0x4ee2f980010ac2 0x1dac48289e90889 0x338c09d85a10b82 0x354079886500c6) (w 0x107c05c88630b06 0x21542f284170bd2 0x217442789ff086a 0x2164011801f021e)) (q (w 0x159c42983fb0ac6 0x11e40008857005e 0x18e5bb8022803f 0x197443284c10175) (w 0x218c2f78263054a 0x113463d849308d6 0x21642a683590a9e 0x301427640b988f2))) (q (q (w 0x31ec481886505f2 0x2e422884af08ce 0x7c21480631006 0x342f9810f08f2) (w 0x214c1fd85630046 0x442b802f0ace 0x200c5648cf0801b 0x21544318583003f)) (q (w 0xfec00689b50112 0x158c2b3885910a6 0x442b8023005e 0x8e1778820801b) (w 0x124c6718b831cb9 0x197c1e18851094a 0x8a017c5190be2 0x7a401788650972)))) (q (q (q (w 0x8e431800110ae 0x2194017cdc91005 0x216c05385670d2e 0x218c00088570046) (w 0x24ec64540238a32 0x2cfc3af85810dfa 0x18e0f485131772 0x17ba044c28b1cf1)) (q (w 0xa0441382530856 0x1bcc57f890b1dea 0x197c03183050b42 0x3fc43285f10c22) (w 0x14f465880231552 0x2240f488630a32 0x340c0924023851a 0x1464011885b00c7))) (q (q (w 0x200a011c8630cbe 0x214c0f483fb10f2 0x434b88570ad2 0x8c42c8d7510b6) (w 0x214a044c8630cbe 0x1f14730885b1b4e 0x8c42c8d750112 0x8e431865f0be2)) (q (w 0x26f467184a50861 0x17c43548e5d09b6 0x22620e88630cbe 0x263418285810d0d) (w 0x334c42b829f07f6 0x224171828d0002 0x17c42b1856910a6 0x226431865f1732))))) (q (q (q (q (w 0x2244318cd31705 0x129477b40a7851a 0x397426d8ce3154e 0x107404480a70d52) (w 0x218c32f86110be2 0x29e58f8f348113 0x8e044802310a9 0x215c43f8ab51005)) (q (w 0xa3401188650002 0x401788568113 0x32017c02310ca 0xbc42a8a0b029a) (w 0xbe429828d0112 0xbbc044c1e90271 0xbc0118f288173 0x16841778c808177))) (q (q (w 0x49405d885b19f6 0x219425c802f06ce 0x200a05dc8630046 0xce41bb40d58982) (w 0x17d43ca8451021e 0x2e7c51d40f3883a 0xfec07984af0ef2 0x17d420e802f00fe)) (q (w 0x43209cc0bb10aa 0xbb440e413b8016 0x43c15388031a36 0x4e43e280d5083a) (w 0x8c43280bb10aa 0xbcc43f8c808417 0xbc01188651006 0x346c07b873906be)))) (q (q (q (w 0x115c6b38ed5136a 0x219420e80d50416 0x218c09c87c50046 0x8e05d88550bea) (w 0xbe28f8ad303f9 0x2ee375875912d5 0x215c06ac0010519 0x2eec28640238046)) (q (w 0x17d426a83a50056 0x262c3218ce28273 0x214c59785f5083a 0xa7e52584e88417) (w 0xa96551840118dd 0x3ca16ec25b0ef9 0x3ce03f8779095e 0x19143d080bb0f35))) (q (q (w 0x3ce1fd80f28177 0x155c2ac8067047d 0xb9e0b98998847f 0x17ba181c9dd19c5) (w 0x334068845508de 0xd6e47784f081a3 0x10fc2198d1b1c31 0x245c181848d05be)) (q (w 0x115a1cac5fb083a 0x1ce4086835f054e 0x2e2449c43d18bf6 0x2dd4101836287a7) (w 0xff648f890287cb 0x215c1ffc0d510c1 0xf741ec83fc889b 0x10442b382ac88bb)))))) (q (q (q (q (q (w 0xe8c2358d830be2 0xedc430844d09ca 0xbbc3224411951e 0x8c4bf880288c3) (w 0x11e41f6841110ca 0x200a208c861089a 0x122622684791e6e 0xf644308a8f0146)) (q (w 0x28e1db841119c6 0x1fc221849f06f1 0xca42f483488823 0x27ec04943499a9a) (w 0xf640494491876e 0x12242488854893f 0x11342728861151e 0x37c0cc83008923))) (q (q (w 0x12544ff87e51116 0x25c4276802308f2 0x1e4c3c886fd0d5a 0x21620ccc86108f2) (w 0x18a42c085830a76 0x222c2638f0f007a 0x200c0cc849513fe 0x11442ec838106f6)) (q (w 0x127c67184690922 0x28c24488550bea 0x2184011861f089a 0xfb423c8a8f076e) (w 0xe8c2688dac807b 0x274449e88d48147 0x8c43041998b46 0x11360468cdc86f7)))) (q (q (q (w 0x3512244c39b0f8d 0x17d4430449186be 0x10741aa8457093f 0x200c08780648943) (w 0x127c69384af0942 0x10c2032c41d10a6 0x2e24192838b007a 0x127c693806510ca)) (q (w 0x214c1aa84a100ae 0x12bc51d4065883a 0x115622b84550672 0x27c3d4807d1911) (w 0xce41b18a4d07c6 0x3442d861f0266 0x8c20e8d1b007a 0x214c19a88590002))) (q (q (w 0x40443089ff0656 0x27c555449f854e 0x12b443283e712fe 0x11442338b8909c2) (w 0x11e401e8853093e 0x187c49088570656 0x17d400089ff1a36 0x40420e88610046)) (q (w 0x172204fc803054e 0xb340af815d1856 0x1ab4488877102f2 0x13b43a3873d0e82) (w 0xb1442d806507f6 0x3fc07b83d1062a 0x248406f81011332 0x219440183d30752))))) (q (q (q (q (w 0x17d422b881f109e 0x2b1404f8795095e 0x8c0008857083a 0x2f74219406590c2) (w 0x5cc524415d9332 0x2b14032863f02ba 0x46b384af10ae 0x218401185f50f2a)) (q (w 0x253a032c41d013e 0x216c43f8859114e 0x27e0118d030ad2 0x2e6404f80f310a5) (w 0x24c19c80650f8a 0x35442b8795021e 0x15a42aa8858813f 0x8c30383f110a6))) (q (q (w 0x13bc425874081e7 0x214c42c83fb00fe 0x3cc42d85671aea 0x35442b809f095e) (w 0x27e03287c51732 0x1e840c786b31c7d 0x347410c8119055e 0x10c417983bf1506)) (q (w 0x13d427e8ce31006 0x1943e284af09a2 0x160c20e89170c0e 0x27c334839510b2) (w 0x3ce011863f0c3e 0x26d419b80cd0739 0x2b5a0aec41d1a36 0x1e54665815d0776)))) (q (q (q (w 0xd9c079802b1b12 0x207c1058395122e 0x187c04f8669083a 0xa0a079c63f0046) (w 0x1e6c37587591cb6 0x43c17784610f42 0x107401587950672 0x216c43f80230c0e)) (q (w 0x1d2c603402b81e6 0x10c43cc88590636 0x135427a89970606 0x216c01584af09a2) (w 0x18fc20e866901e6 0xae04f80230c3e 0x346c2188489066d 0x3ce0838e42813f))) (q (q (w 0x36243ca80cd0629 0x4c09d415d8126 0x10c406784768277 0xae0158860819f) (w 0x26ba0afc6170559 0x2bf42778235079a 0x1abc48587470346 0xb0c15a86990d46)) (q (w 0x11ec06f8c09028a 0x213c4308023136a 0xea4257847910ba 0x46426b88571712) (w 0x200c17680650f8a 0x28f2015c02b10ca 0x184432b8b210496 0x346c0ae89b4831f)))))))) (q (q (q (q (q (q (q (w 0xac430820b883a 0x1422015c81f08f2 0x173459f42198352 0x8d617785a30176) (w 0x30406181a50151 0x1d2c4888ac08187 0x1f3407487ec8497 0xb360128320854f)) (q (w 0x67438d81591571 0xfac09b80ab016a 0x168419c89070126 0x1d6c3588bb90a8a) (w 0x2bf408c86e70dd2 0x140427b881905da 0x144c24c848d1bf2 0x1f6c68188cf03d2))) (q (q (w 0xa2c0d685030516 0x36d46f540ab893a 0x5660e580e900f2 0x2840cec7731155) (w 0x2860ac87db1032 0x5e401383b11a91 0x1aac0f582db02fa 0x1b6c36e8aeb0e9e)) (q (w 0x1f6c40c80e91bd6 0x72c05087b90356 0x2ac4678863057a 0x11e444288d71a06) (w 0xf1c24e87fb0a06 0x9e24c848d1bf2 0x9f2050c42713f9 0x8ac13e40ab81f6)))) (q (q (q (w 0xc4a0acc1d50a6a 0xc220bcc53714f6 0x3120bcc17903b2 0x14bc13e40a98152) (w 0x5f6252863a818b 0x5a0d5c4cd18ad 0x7f20f5c5b30a46 0x26f4299422b8f46)) (q (w 0xc0c69b89788607 0xc862b18515137a 0xe5607b81010741 0x1542191c32303b5) (w 0x17e4095439d8ac6 0xe86330818e8257 0x7ca1b7c31f06dd 0x9441f5805f048e))) (q (q (w 0xec624d8f00848f 0x3ca1cec53d0739 0x19945a440f38212 0xf363328f148777) (w 0x1c8a1e8c423087d 0x109451c43d38cca 0x62626c818887e3 0x1642211c4dd08b9)) (q (w 0xd6445a44258ae2 0xff626e83fc884f 0x1a22057c515015d 0x38c12c433b8676) (w 0x10fe1d5873684b3 0x264a053c4bb014d 0x8940c9430f861e 0x62a01cc0390316))))) (q (q (q (q (w 0xc720c5c3c51ab6 0x4418442258ae2 0x11761028b6a863b 0x117e304845f0c4d) (w 0xe221d0c4d70741 0x35c1a785b712b2 0x181c546449f8ace 0xa6414b82828943)) (q (w 0xa6673788b0852f 0x27fc4bc8a21113e 0x131e0ec83350216 0x145421c83c11485) (w 0x13861778cba899b 0x13a62fc84d71a4d 0x13de1778b8108c1 0xd8a07ac0f901e9))) (q (q (w 0x141c6b084510812 0xd8e2f285db0736 0x6aa27ec90914e9 0xa2c01141ab85e6) (w 0xf64049819c8a03 0x123424e8df90ff6 0x672279c4f3076e 0x14c21887fb083a)) (q (w 0x1e0c6b44523876a 0x10cc45580ff1412 0x2f646fc841f09a2 0xa2c43182550a16) (w 0x1e540ce45379032 0x69c0a784fb0ff6 0x206427985230a6e 0xdca0cec28b10c6)))) (q (q (q (w 0x375446744f384ca 0x13ee2b48567118a 0x1e540a7819d0a19 0x148e3ed84d70cc6) (w 0xb8613e8ef305c1 0x196429785e70c32 0x6ec66489b10ca6 0x10740498d8912be)) (q (w 0x135c33185f51092 0x148c2798d850046 0x14de2e884608a47 0x3c422a0c25514e5) (w 0x1fea2a3c2ed00fe 0x1264740854d8ee6 0x151c3ed8501033a 0x136426988191bf2))) (q (q (w 0x20622a8c4af0cc6 0x1544471855598c2 0x1fc79288188aa3 0x1fc0908b048b17) (w 0x2ca446245918fb6 0x344433d83391dfe 0x13242ea85d70732 0x2c7c43982830986)) (q (w 0x79c3a5890b120a 0x243434d869903c2 0x48444288d70292 0xbbc6d388cf00fe) (w 0x217a2e0c7db0752 0x1df4187843d0a36 0xddc62f8f190456 0xfb420685ff1876)))))) (q (q (q (q (q (w 0x2e4c6ba8507118a 0x242c4828aeb052e 0x1a6c34c869f0e96 0x170447186630292) (w 0x233c2f984990b22 0x1f6c0908da700fe 0x15441b3888511ae 0x162c3ed42978516)) (q (w 0x233c1448818861f 0x2b455688c51aea 0x218c17784e50f06 0x1f8c46742898516) (w 0xf7429a8557118a 0x18046fc818b07b2 0xed42ef85e9083e 0x10cc01c85090a16))) (q (q (w 0x69c07f849d00a6 0x154414588630512 0x37e2144c30f05de 0x1364269830f8932) (w 0x10f60ce850d0a1e 0x206421e81a70a99 0x10f629188ab0a02 0x1e846818e53119d)) (q (w 0xa2449a889b0dd6 0x238c17c88ab16a2 0xa2c4318819087a 0x146e0a9850e8a13) (w 0x53c6b3454d936a 0x12646fc89170272 0x67427d854d091a 0x10f4471841d1732)))) (q (q (q (w 0x14242fa828b10c6 0x8d42c081968273 0x3b2a0cbc5a303d2 0x375444d88cf1bf6) (w 0x14d445588c50512 0xe44da85e9083e 0x3fc24e84330316 0x2b43008863034e)) (q (w 0x4e433188e30516 0x107c6fd413989ca 0x1df20cececb0866 0x14da11acc3b0bfe) (w 0x24f412882830b42 0x23e437981e11216 0x12646fc834f060a 0x1f6c09082ef091a))) (q (q (w 0xa2444d85670272 0x96c0fb8c1e887b 0xf2426181410a22 0x1a743b8855d0506) (w 0x78c48589290e96 0x1bd437b86f903c2 0x231418288f90de6 0x9ec38d8ebd06ae)) (q (w 0x28a40ce80df0216 0x22142f98567087a 0x1f6c09082ef051a 0x676144889b0272) (w 0x23143738569032d 0x233c0f484e1050e 0xa24090889b033a 0x65e17781390fb6))))) (q (q (q (q (w 0x67609c8c230fb5 0x12bc105848d061d 0x233c48b819d1252 0x1bcc48589d1013a) (w 0x65c455841d060a 0x35f204ec2ef1092 0xb8c329890d0bc6 0x37e46d483d907ba)) (q (w 0x143428588cf091a 0x154403f8da7052e 0x48433185f1051a 0x27447185231156) (w 0x37e20cbc1390fb6 0x123424c8dfb1e4e 0x198c0cb889b003a 0x8d20cbc09d11c6))) (q (q (w 0x6765e6828304b6 0x196430b85b31bf1 0x2b940ce82e30cae 0x35d44858aeb118a) (w 0x52446786990d3e 0x4842a88da7052e 0x198c29188ab051a 0x1fc04e88e3100e)) (q (w 0x4e43ed888511ae 0x7de1768818833b 0x136426983251bf1 0x1ee420785070716) (w 0x151403580790672 0x1b9c575875b03fa 0x9c0f481f7050e 0x340c46288cf0a26)))) (q (q (q (w 0x238c2f886631cc2 0x67444d8197013a 0x9e09c87db0242 0x22ac291809d11c5) (w 0x1e45794027804e 0x2b943708286813b 0x65e74686e68273 0x34120cec11b1031)) (q (w 0x32aa0fbc41f091a 0x8d62f485df0ac6 0x19ea144c3611955 0xca42e942978392) (w 0x237a187c5151d7a 0x12344a8443d8516 0x9c46f44c3883e 0xd441c844e19172))) (q (q (w 0x514465814a89f7 0xb0c2c78c968a13 0xe645db874c8a47 0x14de46084b70962) (w 0x1c3658d5f1c35 0x1bcc37a893d1222 0x181c3768399060e 0x151623f8487058a)) (q (w 0xac42a8b971005 0x35a2a6c86506f6 0x280c2f685e903d6 0x12142f98999158a) (w 0x23ec28f45518ace 0x1ce42a8828c8a3f 0x1f9423c8d2f01ea 0x7a2a8c37b090a))))))) (q (q (q (q (q (q (w 0x160c2a8885307f6 0x7e015885506f6 0x43e286a31ea9 0x222c08d8b048aa3) (w 0x1ea428781a91006 0x1ddc2e5886d07da 0x340c429807f0aa2 0x215c00086630f8a)) (q (w 0xac42a854d003e 0xdec42d858308f2 0x340c589401f90c2 0x187c432866916ce) (w 0xe34079402b90ae 0x32a21c6ca03064a 0xc6c017454d86ae 0xe2428881e100d6))) (q (q (w 0xd3c69a82510722 0x3b2c24a8ce30b66 0x159c1c6854d01e6 0xfec20088530f52) (w 0x21841bd858307da 0x12ec60c8854805f 0x25c440184ed095e 0x214a079c5cb0eea)) (q (w 0x1dd44b880f314ea 0xac47a802f0b96 0x160c00f83ff10ae 0x7e42d886106f6) (w 0x1b42015c56719fd 0x18241d78dbf0b4e 0x1d6c5eb402f8c16 0xe2c19c801f0a26)))) (q (q (q (w 0xfb466d808f0636 0x160c2e583fb10a6 0x2184000885706f6 0x1f9424288f481e7) (w 0x18a4161802e871b 0x3cc3c78a07151a 0xe3400f885d0636 0xdec2c185cb07e6)) (q (w 0xbe430800110ae 0x7f40e6804b0101 0x144c0f4880117ae 0x1e3c57d83990d16) (w 0x1d243a786c513a2 0xfec0178c270ea6 0x172c66d83f307f2 0x4f400f884f10ba))) (q (q (w 0x160c430800110ae 0x3134140402f86f6 0x2a3411c86010c0a 0xda44298a07071e) (w 0x7f42d0833900d6 0x7a45dc8bd70be2 0x309c18d8bb510ca 0x1b143a5891113a2)) (q (w 0x1ddc3b6876b0dd6 0x442b838d005e 0x144c1bd858310c2 0x2bec5db4001803e) (w 0x4146401f8b06 0xfdc4d6858c805f 0xbc42c404b8b06 0x36a040c569005f))))) (q (q (q (q (w 0x3aba079c2b504b6 0x127400e42398242 0x241454f8282803b 0x12bc3f443699216) (w 0xe36198843886f7 0x103427186630a1d 0x25e21ffc39b073e 0x7840e18b2918ee)) (q (w 0x281452281fd1bbe 0x130452e44e380fe 0x162e30089de8aa3 0x319a2a8c2f30aa1) (w 0xa322c6c41d02ba 0x32846e0406580ca 0xf40d045918586 0x1f142b483290726))) (q (q (w 0xbe035802f06e6 0x392201ec2c50439 0x2f5a10ec2c5090a 0x20f42ea85d712ca) (w 0x3442d88710b83 0x26640d28157021e 0x1f43d4821d0fca 0x1ac017885307f6)) (q (w 0x215406a88570046 0x361b987c500ca 0x215c42d88711d39 0x34032885501aa) (w 0x2adc5d4402f86ce 0x1dbc3628a0503fe 0x33ec2d08d330eee 0x215c01785630a2a)))) (q (q (q (w 0x442c800d01aa 0x26aa017c3730f8a 0x1f61b987c50002 0x15f411483b90645) (w 0x8a64bc8cf71486 0x33ec33485b300fa 0x8c30f8d750a2a 0x216403280d510ae)) (q (w 0xdcc3e280810002 0x25c450384f080cb 0x340f481fd0d86 0xbc429806510b6) (w 0xdcc3e280d510ae 0x10040478392801b 0x204194800d07da 0x442c802f10a6))) (q (q (w 0xdcc3e280d510ae 0xbbc18040018fca 0x215c3698000801b 0x8c1b987c501aa) (w 0x1724271876e8003 0x8e1fd8cfb0b42 0x13ba017c48509e1 0x3f474f406587de)) (q (w 0x2a940108e4c80fb 0x20625d89010236 0x36ba047c565061d 0x127410c40d585d6) (w 0x57e1d1815e81fb 0x2982000c00110c1 0x136462841fd874e 0x31c6d5421989a6)))))) (q (q (q (q (q (w 0x1c5452282831be2 0x1bcc37a86f71216 0x21ac182825505de 0x22941778255106a) (w 0x24f44ea8ca6861f 0xc1462b86f30b52 0x380c18785850966 0x9545b188350562)) (q (w 0xc3e177886b114a 0x5a191c0fb187d 0x22aa1d2c3d1074a 0x12ec3bc44018aaa) (w 0x44c1cb880e8967 0x48c0948da0872f 0x20fc53980db0052 0x28c2271c2ed04aa))) (q (q (w 0x13745e4455587b6 0x174e5938b248afb 0x1e046e780f70611 0x12641c64617883a) (w 0x19de0998490871b 0x212ec25d05b9 0x3e418442dd8516 0x19c44044689820e)) (q (w 0x173c52e467183d2 0x10e2345c4b912da 0x1a3623c86211d2a 0x1a3e2fc84db0bb1) (w 0x40c348c4991335 0xd3426a83ea8d27 0x1ac620e898a8d57 0x1f6a103c34d040d)))) (q (q (q (w 0x2d4c4bc46b3887a 0x76c35ac5630a2a 0x62c01c85348d6f 0x2b40d3849d01fe) (w 0x9ec2668cf68073 0x2b62b18ebd0652 0x13361af88fd0921 0x1b0e2df8205146d)) (q (w 0x171e1fd85c7060d 0x293c19a83c119ed 0x1b2e2b185151d6e 0x226a369c59f146d) (w 0x19940bf46e98046 0xcce199801082ff 0x1efa377c5d1198d 0x9c45c471b972e))) (q (q (w 0x186c23487e08e43 0x27e04f820a88d3 0x1a7c3b78a050821 0xfec01e884b0b96) (w 0x99403f85830226 0x1c5406f868c8823 0x186e0e5874b174e 0x3d669780f50611)) (q (w 0x10cc765841f1599 0x1a36084849d01ea 0x5441c7832b0611 0x282c1a981b30266) (w 0xd641fe47158ace 0x128c31e43fd8b66 0x115c0a88cae8947 0xc441a985e908a2))))) (q (q (q (q (w 0x17a447e463d8be6 0xd6426a891708a6 0x1cb616186d08e47 0x1fc2377c6ef04d5) (w 0x27142a947379a32 0x11e437845538396 0x160464545538aa6 0x2d741bb46f1855e)) (q (w 0x1fc22a810f0ef2 0x1a0a22ac3fb06ef 0x239cc4c112ea 0x46c25947438226) (w 0xac417488348967 0x3464455425784ae 0x1d3e25d8de28e9b 0x22443f883fb0439))) (q (q (w 0x1fac3f384108eb3 0x1ef23adc583194a 0x1d643ad87cb007a 0x1d2c4888a52807b) (w 0x17a44c147598b06 0x26c40aa828c8edf 0x23fc40c415580b6 0x1e4648a8d1a8ef3)) (q (w 0x34aa3cacb590e3d 0x2ca4138824900b2 0x3dc14642498a2a 0x1e6e2108a290866) (w 0x1b5448588871035 0x27b40d98269115a 0x414682550396 0x1e458241b38842)))) (q (q (q (w 0x2fdc24686688f3b 0x19a23d1c391069e 0x18c43d187a989fe 0x98407d827d1242) (w 0x231c3cd84210366 0x340c2b381df1d7a 0x160c346882c8367 0x3af44638d030cd2)) (q (w 0x18c423c88e303be 0x23d1cd030f36 0x18c447187a31a32 0x77c75e88c70f36) (w 0x984055479b9a06 0xa344f68db88157 0x1ac2108ebd118e 0x1e6c05580010366))) (q (q (w 0x21438f41b383be 0x72c294479b8116 0x2f0c2e5452984aa 0x44c31d85811c42) (w 0x14a400089a904f2 0x1444249843301be 0x107c45d86690bc6 0x1c04207831b0382)) (q (w 0x15341c783ed080a 0x17cc2b38d0306ae 0x1e8e0ef8ebd118e 0x1c042078eeb0cd1) (w 0x1e8c184832b0726 0x1e8e0d98d030ace 0x35b421c810b0519 0xfb410e88ba8f73))))))))) (q (q (q (q (q (q (q (q (w 0x2fdc77588e309fe 0x1ee448a83b70ffa 0xe3c1ab834f0612 0x185400047c58726) (w 0x35c2f5827d0f8f 0x12a431884370ffa 0x10bc45d87a90926 0x77c75e88c709fe)) (q (w 0xcac18483570722 0x159c0d98d030f8a 0x26a4090809c8f53 0x78421980df0a52) (w 0x94445685e90a22 0xf6c1ee8c1901ae 0x77c75e88c7082a 0xd5c1c883250636))) (q (q (w 0x340c3e2832b0612 0x22ec3d485670366 0x172a3d1c7a30f76 0x7042c185110a3e) (w 0x1e8c7198403004e 0xc241ab839107da 0x159c3e2831b0656 0x3af44638d030be6)) (q (w 0x37f228fc1b303be 0xc5a3d1c4ff1426 0x10c43dc85e916b2 0x1c7a3d4c5f30ace) (w 0x94421a80590062 0x105424f83dd0bd2 0x1e8c45d87a9076e 0x340c4268383070a)))) (q (q (q (w 0x6cc28f879b0ace 0x9f4157879c8707 0x1f741468121070b 0x1c7c21a808d0bda) (w 0xe24456835702aa 0x159c0ef884d0056 0x6cc28f879b0f76 0x10bc1c2402b8706)) (q (w 0x2d642f5828d03be 0x1e6c3dd85f30ace 0x15c50588ad0242 0xcac38f80870fba) (w 0x23628f81b30056 0x18ec45d858119b5 0x1bec34288e31c66 0x1ff434f86a10ee2))) (q (q (w 0x37c13c81090282 0x22b4090808d1d96 0x1f7414685e31416 0x1c7c0438b5900ae) (w 0x1eec1c1802b0656 0x6cc28f806b0f36 0x2ea2015c5f30ace 0x22ec015889d00fe)) (q (w 0x55634f8713011b 0x9944d4807f0296 0x6ce06f802b113a 0x14d42d085810b8d) (w 0x231c28a8563073a 0x27b407f87fd0c2a 0x6cc00083730fba 0x22ec015889d03be))))) (q (q (q (q (w 0x1e520d9c31b085a 0x2ca44634383806a 0x111c2bd81e10672 0x242c48289c5050a) (w 0x95418386f30dea 0x4471826f057e 0x26d44568433082e 0x30c3dd426f8366)) (q (w 0x16dc1f48b39049a 0xe0c68b84370b02 0x14d41978ae3137a 0x4942b1839d14f6) (w 0x17a4210841f04de 0x77c2f9828d0866 0x6cc4da88ad0636 0x3b62061c02b113a))) (q (q (w 0x5540a4424d8962 0xa2c3ee807f0242 0x6cc4da88ad0186 0x30e18d802b113a) (w 0x1fc09082af1609 0x22b42f687dd04fa 0x77c4da84330516 0x238a0aac02b113a)) (q (w 0xce459481250d0a 0x78438986fb06ea 0x26ec543869f0d42 0x6ce015889d00fe) (w 0x30ec17e815b1c6d 0x1abc57586fb033e 0x1a6434f86a103c6 0xbb446381410272)))) (q (q (q (w 0x12bc40d89bd021e 0x82c48b83d10922 0x1fc02281b3115a 0x4244d4871f0ffa) (w 0x55406f842d007e 0xc2f982651452 0xac44e88db109a 0xa3201fc0c30636)) (q (w 0x346447186650a36 0x26f463c88c7076a 0x2134105891709a2 0xfc00080c30056) (w 0x49443a4155885a 0xe4146415b918e 0x158c6ba8ea50073 0x554456815b0a2a))) (q (q (w 0x30c272802b0be6 0x35d20aac03f0002 0x17a40ad85630072 0x26d421983d3115a) (w 0x139401f800102aa 0x270201cc02b0186 0x12bc40d84ed05da 0x124c63d83590126)) (q (w 0x227427283fb0cd2 0x10bc21484790056 0x245c63d403f8072 0x22ea0aac48d0187) (w 0x10a42178155007e 0x309201fc0390056 0xb1450841b38b06 0x11e464b88e30cd2)))))) (q (q (q (q (q (w 0x14d42c0862f11c6 0x232137c5150ac6 0x1c3c3ee86851422 0x40d9828b0dea) (w 0xe423c831b1a32 0x1f7430a8500811b 0x1ff445683fb06ee 0xf4c25481251176)) (q (w 0x238a17ec08d11c6 0xfc04688ad024a 0x77c137802b118e 0xbf444e403f8072) (w 0x17cc21784290056 0xe401f8d75118e 0x1ff41628c548073 0x20dc21c86df01be))) (q (q (w 0x160c3ee84111176 0x49400088e30516 0x231c44e800302b6 0x77c01c89790056) (w 0x1c7c24c83a48057 0x44c499810b1176 0x22b420e813d051a 0x2aec248871e807f)) (q (w 0xfc3ee80f70202 0x22b420e89ff1a02 0xe44bc85f30056 0xb14586402b83be) (w 0xfe3c88c668073 0x3ca046c2bf01b1 0xd0422440f385ca 0x106c3df415b825e)))) (q (q (q (w 0xbf63e5826f87f6 0xa7e23d8609053d 0xd0612884370721 0x116a1bac2bf09c5) (w 0x594534810f03c2 0xe0e4f984a086ef 0xa321c2c1330611 0x126c1e98d7517e6)) (q (w 0x1bd21e8c6651c66 0xc6c1f4c3070496 0x174476344478b06 0x1bd448589110c4a) (w 0x11262c183070de6 0xb142238d010f9a 0x346400081090f7a 0xed454844478fa2))) (q (q (w 0x381a22dcbd90a1e 0x70c0d48f1915a6 0xabc162827d0f7a 0x107c18d845b0892) (w 0x10cc21c87cd0bda 0x34640008447136a 0x328c3de44478fa2 0x111c224c479093a)) (q (w 0x1f32223c7d10b06 0xb143de81bb0e36 0x111c331802b15c2 0x111e3e88d190002) (w 0x1ef401582c515c1 0x111c2b3868d1b0a 0x111e3e88d190002 0x8140f08a350d69))))) (q (q (q (q (w 0x19142d085fd0ab2 0x1bcc37b893d148a 0xc142b185150be6 0x361401582ef0c0e) (w 0xf443ed84470ac6 0x16843028212888f 0x3a9a109c6590cae 0x173430685ab0b52)) (q (w 0xc4c78649185a 0x1bd43a586f3127a 0x111e22387ce88b7 0x34fa24fc2ef0055) (w 0x38a443644e38b66 0x123c390451b8d0a 0x135c407880b1a32 0xafc109880e891f))) (q (q (w 0x424786a90e42 0x198c6ba82ed0516 0x127c59182e30be6 0x3bcc7514213888e) (w 0x18e42af859d092e 0x3c8c3f78a5f055e 0x197c30882550be6 0x44578d190e42)) (q (w 0x1afc29a448f8516 0x27143b882690386 0x21ec15f86f50df2 0xe7434b85a10e42) (w 0x95424785150ac6 0x111c31f828b0002 0xafc16e439d8426 0x158c301448f888e)))) (q (q (q (w 0x19a42478ae1115e 0xe74015861f0be6 0xa2c7618000891f 0x127e66987ee892f) (w 0x227c1458001057a 0x147c4d384968a3f 0x43c0b282dc892f 0x351c2c98cf682cb)) (q (w 0xd642ec89b70666 0xa2c000837702ca 0x19220b2c5630be6 0x632199c1e11c56) (w 0xccc534418d8516 0xa2c0b28001095e 0x14542b1818d113e 0x24f4485802b0be6))) (q (q (w 0x59624b82ff0de6 0x594457897b05b9 0x125c17f86f5138a 0xdac1ce848f0e42) (w 0xf4a0b2c213088e 0x3c74287418d82a6 0x38cc0c6c18d0936 0x26da199c6651aea)) (q (w 0x79c4eb4377870a 0x34742308a690b52 0x31c2b8890b138a 0x1bcc37a87930f42) (w 0x21ec5bf8c3d0402 0x3a2c12a86070006 0x1c841458001057e 0x111c10981650666))))))) (q (q (q (q (q (q (w 0xa0c063877c870b 0x954001860b14b6 0x1a540ba80ee873b 0x31c3be866f053a) (w 0xc52d828303ce 0x9ac13481c9073a 0x9544e289f1057e 0x7241ce86271216)) (q (w 0x24444f8826904d6 0x1bd445f890b138a 0xafc43d87970de6 0x35d4145800104aa) (w 0x1c841c2802b0cc6 0x111c0b282130666 0x3dc248831281df 0x26d46808d1b029a))) (q (q (w 0xa2c114414d883a 0xca40b2c5150ace 0x82413141759d42 0xa2c2cb8ae68427) (w 0x33dc4bc8a430512 0x17cc28a85631d42 0xddc09889b68453 0xa7632786cb04d3)) (q (w 0x5ec2f4815108ad 0x5462f9831106a6 0xc820bdc4670299 0x3ccc2194333873e) (w 0x1f3420e8479090a 0xe160878d6686ef 0x12942768a91180a 0x27c20e84790926)))) (q (q (q (w 0x17cc31f84c105f2 0x10743e180ef09ca 0x344189409f8f7e 0x3adc2668427137a) (w 0x17cc20e8d01136a 0x1efa223c5630a2a 0x1f32247c7cb0e9e 0x405680ef05fa)) (q (w 0x340a248c61f1aaa 0x187c07784e50cd2 0x9f40e182f4892f 0x9442f5851103c2) (w 0xbd61a78d350b66 0x2e9228fc41f13c5 0x147c54882f5055e 0x160c3ea81091406))) (q (q (w 0xc24b8d190002 0x125e2b387d101de 0x165e3ea8c990f79 0xc07787d1092e) (w 0x92c28e8758892f 0xbf228ec9110b06 0x1f340778491092e 0x88e1118e7085fb)) (q (w 0x145414583c50d8d 0x2ae400043c58ac6 0x84e10981ea8923 0xa2c30186690d6e) (w 0x158c28a84e50be6 0x187c00980ef19f6 0x16d471e864c892f 0x171e5ac8b728b3b))))) (q (q (q (q (w 0x18162f98d171989 0x1bac5bf8b951ca1 0x2e2a324c2550006 0xd5c5948cad034a) (w 0x158c28a85f316b2 0x14d40e187248caf 0x3b8c3c98dff0b02 0x195c184816708f2)) (q (w 0xc9c19686d30446 0x193c32582bf02ca 0x19a40ca80011d42 0x139468183c50516) (w 0x158c28a82fd0c3e 0xcca0b2c0ef19f6 0x2c24b828b0736 0xbf42f981651a2e))) (q (q (w 0x3bc67d85630a2a 0x59e14582fc82cb 0xbb4096820d05b9 0x59617e8165101e) (w 0x160410042239016 0x7144858535073a 0x29cc37981c30392 0x88c176887b107e)) (q (w 0x59c0008255057e 0x229445085150ac6 0x40c000416582ca 0x806176820c82cf) (w 0xb72111c3fb0835 0x5960b282fd1a32 0x10d43b6831b0365 0x172c1bb8109083a)))) (q (q (q (w 0x168469988088367 0x1be467d80970ee2 0xafc68c8307101e 0x25e16e816501de) (w 0x10ec2c181b30b2d 0x25c3df41b387f6 0x327c1ce8626812f 0x954539883f0052)) (q (w 0x244460586f31216 0x187c15f83010dea 0xbf42428da085fb 0x20fc01480c70252) (w 0x95415f82ed14e6 0x25c1768001041a 0x5341bb40c781de 0x59421d836b08f2))) (q (q (w 0xa2c063412981de 0x160c00f85ca841b 0x193413081bc803f 0x33ec6ba86cb099a) (w 0x7c3e885150ac6 0x305464f802b0da2 0x24f44888771121e 0x1bcc37a86f903c6)) (q (w 0x1f5420e830511f2 0x187c00185f3041a 0x4a407782ed02ca 0xc4200fc097018e) (w 0x6cc3e541298ede 0x31c07780030516 0x59400f810f0252 0x1f2c6258cfa818f)))))) (q (q (q (q (q (w 0x4a4063820d0fa2 0xbb40b2801f021e 0x6d200fc0ef012e 0x157c1578e4f0b02) (w 0x80c2c540978c22 0x25a063cb7509b6 0x31c1fe8a31190a 0x1844681889107f6)) (q (w 0x17cc4628acf0d2e 0x25e31f801f01de 0x33ec6ba86970539 0xdac07780970ac6) (w 0xcbc0098212812f 0x1b2c11486050d6e 0x17cc145869702ea 0x3bc67d85630a2a))) (q (q (w 0x2284567806282cb 0x7c04b8165118a 0x11a454840638c7e 0x383c10b855f04be) (w 0x16d41468c6d05ae 0x33ec75086110cbe 0x1f443ed85150ac6 0x7c1b580ef00c6)) (q (w 0x168455a87be80c7 0xac07787d119f6 0x2ca4407409780c6 0x19142e8828103c2) (w 0x1ddc3b586eb127a 0x2ad41f082ef1a66 0x1684031802b01de 0x18c0158ab51012)))) (q (q (q (w 0x359a0b2c5a101de 0x1bcc494810f083a 0x228440784c10d06 0x59467d88c5024a) (w 0x18c015801f0be6 0x12940a6416581de 0x231451881251142 0x59404b801f06d6)) (q (w 0x18bc1e08b3a82eb 0x111c4de8303083a 0x14541b580ef09ca 0x59404b8d750ac6) (w 0xa2c19041b382ea 0x6cc144800b002e 0x14540b280970be6 0x1b0a0b2c1750ac6))) (q (q (w 0x5d62b185150516 0x19a20d9ccf91bf1 0x9241f081b314ae 0x17cc28a8cfb1aea) (w 0x159c00f80ef09ca 0x6d66e4880e8367 0xa2c0d980ef0056 0x6f60318165012e)) (q (w 0x17a46eb855508a1 0xc441a981510c7a 0xa2c0d981bd1142 0x13942f981650ace) (w 0x54604b806301de 0x24a4087817b0bb1 0x203c26086830de6 0x18c015836b0be6))))) (q (q (q (q (w 0x59604b815101de 0xac0b281b51141 0x290a0b2c0ef00c6 0xa2c1cf832919f2) (w 0x14540a880970be6 0x1f820bdc1650ac6 0x16fc20f820f04c6 0xa2c20083a30c26)) (q (w 0x25c031802b003e 0xa2400980ef19f6 0x59428a856302f6 0x5ee2f981510746) (w 0xdac0ba862f0299 0x33ec0a883a300c6 0x25c0bd8d7501de 0x5946ba866902ca))) (q (q (w 0x18e07784e500c6 0x226c45582231031 0x1a0a04bc0ef003e 0xbbc40c8c7308b6) (w 0xfc18d8d250056 0x3fc28c841d13fe 0x412a83cf0ff6 0x3bc00f8063087a)) (q (w 0x7c4595403f812e 0x54632f818e812f 0x359c049816f0055 0x124c63c83591a4a) (w 0x10744ff814d14f2 0x18c28c836b0be6 0xfe46d9414d807e 0x329c2e685cb0a42)))) (q (q (q (w 0x1dc44ea898f185a 0x16ac2d4893d0e96 0x1bcc37a86f90ae6 0xbbc001830518ae) (w 0x3dc33b830882cb 0x53420e810102df 0x40c3e387ec829b 0x18c28c812501fe)) (q (w 0x1fb2081c14d007e 0x14041e186150952 0xb720bac063003e 0x5d432f802b061e) (w 0xfc0a68103024a 0xfe031851901de 0x2c00881351acd 0x29e44da8c670926))) (q (q (w 0x17cc14682790ab6 0x1f6c09287cd083a 0xfc0318519003e 0x1f3404f802a8207) (w 0x18c28c812507f6 0x1f2c077801f0fb6 0x31c548409f807e 0x184432f855f07fa)) (q (w 0x1f34081809f037e 0x17cc01f87db024a 0xfe0318519003e 0x12bc25c8c190f99) (w 0xac03180ef02ca 0x27e01f8d030cbe 0xac031816501dd 0x31e01f8d030cbe)))))))) (q (q (q (q (q (w 0x24f433c8c2d0d79 0x73c07286f3009e 0xc0450c80db03a2 0x13e15e8f091392) (w 0xac07784b9018d 0x31e01f8d030cbe 0x40638715061d 0x197c015809f0516)) (q (w 0xfc681806301de 0xc6c63f8a66813f 0x1444128843503c2 0x34d41a785b30bd2) (w 0x3fc28f8a031bf2 0x72c33486150ff6 0x27c3ed843d0002 0x7c07784e51a06))) (q (q (w 0x7e01f856700c6 0xfe2b38249139d 0x25da031cc3b0ef9 0x6c09a409f83c6) (w 0x2cbc3918b79074a 0x17cc188841d0252 0x31e2b3801f027a 0x504077c12104fd)) (q (w 0x168465f87a10d46 0xe44035805904a2 0x10cc18480df06ae 0x12bc27a84f91452) (w 0xbbc47c41039286 0x7840bac0ef029b 0x83c2df825102f7 0x6ce1ab801302d2)))) (q (q (q (w 0x181c34c893d08c1 0x11dc08481b2836b 0x70424685e30866 0x40c4c58357002e) (w 0x9c6c2802b018e 0x159c68185f31c66 0x6a081c01f0002 0x40c1848a29091a)) (q (w 0x40e00089431316 0x24442508d8b0fe1 0x6ce3d087990dfa 0x9441f580b703e5) (w 0x6f616284f6816f 0x181c17781b308c1 0x127405b85a10367 0x244514847909ea))) (q (q (w 0x340c00f813d0612 0xac71980ad004e 0x159c20183911b0a 0x12740d940b7869e) (w 0x6ca101c5a108f2 0x22943f682950a8a 0x5041178121042e 0x9ec13c8109014a)) (q (w 0x6d4101843301be 0x93c12885a10b6e 0x1ac05b854d00b2 0xf1c201834f0722) (w 0x262c4a1859b0206 0x2b4013801f0006 0x3614015800f1c66 0x29600080c70ace))))) (q (q (q (w 0x171c765810b062d 0x10842f485670be6 0x100c5668f50816f 0xd3c00840c78812) (w 0x2dc18b82710932 0x107c21080c70b8e 0x17cc00780a50bd2 0x22aa052c5670002)) (q (w 0x22ba05bc7210ef2 0x1dc44b88dbf072e 0x2dc18386f90df6 0xcc2d0827d055e) (w 0x19a41c98cc500d6 0xd3c00884a5076e 0xc5c13881790672 0x11e42b38d03003e))) (w 0x107420f85e90bda 0x3c214842b0842 0x67 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1474612),(1,67),(2,4685968444013859700798),(3,208915598884909),(4,19949194611137382822494212),(6,21475876924),(7,163),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,9408960997607634895005),(15,16711999512),(16,153933305790469),(17,9187519006121870827545),(19,138555177050236),(21,139654688727166),(23,1585335794821365789),(25,616563963295338878286098243718),(27,66800826099900788803485832),(28,562990087542087702),(30,68916151230900651441496161),(31,9372067512760630059206),(35,3468379716069084962823),(36,14905446626106523615254),(37,563005485335814217),(38,572025878662783007),(39,2576128493480935874886487408787485),(41,123708212748441),(49,6003855716497035122826751577890834),(50,1585320401457242185),(55,423386198627786759),(58,1261048031395127301),(61,328801257382903825),(62,5903665252851260727429),(64,56830176156968597781785874137180528665),(68,69825901346878),(70,169333179719700),(71,9298199470571108483252),(73,136904097587398),(74,900810645385060486),(75,5172586445540940360439039329058951),(76,386578382959305066761281567924922548912145),(77,76775866388575340004229286),(78,20892398829585),(79,2576175536713622981926657091674151),(80,9076816019291618295955),(81,9187514500331408646344),(82,1121523315909402676),(83,3579082729298287910937),(84,515044717905919163514049593476),(85,103366241058963),(86,9298280536465791852725),(87,9187519006130461589670),(88,563005483657969681),(92,8523669598),(93,4686022494356817559590),(97,571997215223580456966013124756),(98,70427677525886399153586324),(99,68010121084113462272213138),(100,423355409080950803),(101,1932092070642745363),(103,5071152112789361013403091452731526),(104,74357276821027540949966995),(106,37782953658532082238349370),(107,9187550532977523703905),(108,169328817643540),(109,34088887402518),(110,968373436022988947),(112,168797668150216573936684183444274720972806),(115,10330307299411914457093),(119,14361501719),(120,15237474531174938746924),(121,8389091350),(122,120959769223302),(126,1013431975908974737),(137,1026920227353051161),(138,423386195406520339),(142,421967749342159459622477478531062644752388),(146,139103523373143),(148,1121523315238314134),(149,140202833797270),(155,14362542231),(156,328796860208848918),(157,810733705035423879),(161,13134568224772870938629),(163,56631627317301),(166,8523137046),(168,77078356174465468966076578),(170,571997215223593967764895236244),(172,70126147164347284642439316),(173,1540282755446284295),(174,9187478466033005797508),(175,9445881518899636977883),(176,202317320953929),(178,69825767153758),(179,10268876852),(181,572013784035156041),(183,8523364151432687296644),(186,117656267309081),(187,1441203012210237461),(188,70126147164347283568476294),(189,117658952392729),(190,1139548160517578940),(191,1139547610023682263),(192,197370860421158),(195,572025879535591486),(196,9408961000907780808911),(197,76171071383303461140668564),(198,77380587629359230856265881),(199,77380661434359819607441570),(202,1157563659410702489),(203,170980971159605),(204,1860056472005165118),(205,572025879266762781),(206,1134975281656963095),(208,8560320695475333660825),(209,1288081172555046926),(213,69826371051551),(216,6287809446716622969688732872097796),(217,8412417928980803207260),(219,139103322169492),(220,139103322169365),(221,123709488013469),(222,572025880340971549),(223,1148557009912398039),(224,76775866388575340004491462),(233,9445746396616157946009),(237,98967590576260),(238,125355869642884),(239,17047003262),(245,631423777792034362898391646343),(249,11678310534),(250,15436464295),(251,125909182669001),(252,563009331210453014),(253,3800484180133484576788),(254,8043748803320638677191),(256,68723033759766),(257,8818570611658096369789),(259,1108009217821368521),(261,1121518367771648162),(264,1026941675414061256),(266,124830151204862002941583385),(267,102266259734690),(268,9408852910117939150934),(269,10773389486384832880644),(270,68725986951197),(272,139103322013844),(273,53332153016351),(274,1711466822836895851),(277,1333175451066171430),(282,9187519006129522262150),(284,176477454934023),(286,77379738971042148947386528),(287,9076870068535266394289),(288,7379269639967642918941),(291,71939646596774210800574662),(293,15385147566807593812028),(294,1540284404982276118),(296,1071984270166769830),(299,69825766842421),(300,391842307055493139),(302,3911007009242331013124),(305,102266662445202),(307,238047824355336),(308,8523395679379461972100),(310,14765301893),(311,684600475513331736),(312,9187519004479583731846),(313,1121522215256924358),(331,15089733919009360986118),(332,8486511190180530675737),(335,4612122919274396909628),(338,436900842579345425),(339,7895909108658213396501),(341,1616862093402497118),(342,77380661420849021262217422),(348,7707625167344263710334683779022877),(355,1387137825308385300),(358,1459208065542299657),(361,9445872513895646904477),(364,139103523217565),(365,1603338098971279413),(366,16711360564),(367,1108009218089869462),(368,623979512870722301912300093588),(371,86321931657268),(378,42373848456663108113795843748841488485),(379,4686022494356817879087),(385,8707908163813708087502),(388,9798992004),(393,887298196832829572),(394,896305396087570564),(396,124804368744580),(398,981897982155833478),(401,1135006621899997308),(411,1026932878649892996),(413,436896997912944662),(414,1612345298024783945),(416,4706091022239211035978726210863239),(420,9298280535364602503316),(421,262474119257666047147497807878),(429,3579082725447514112020),(432,963883583378350214),(433,633901168695811224612172914893),(434,279256165802811417),(436,1860034479557951510),(437,1335320),(438,572010484829044761),(439,12101519019901194911749),(440,64987400661665223802036359),(441,1474585),(442,562979092560052248),(444,1477224663142137881),(445,1004372544281305113),(449,1607854894349066332),(450,1108003719927685143),(454,123708816654469),(458,932334193576419462),(460,15053020595190753755202),(464,77078356160943125077614754),(466,9076811512392852275335),(467,119860593524899),(471,15054200542142220845125),(472,139103053660256),(477,1139547610292166804),(481,1153060609539670164),(484,24696840271),(486,1139547610292166844),(487,55528894382109),(488,1139547610426384536),(489,139104932864148),(490,18445188565120529758305334745335291919),(491,8264713358805847171145),(498,631423777459952433327421112520),(500,563009333827764284),(504,1108003719121936531),(506,1585320400316342301),(510,1153061707843297487),(511,616562149869711466244825415825),(520,564555366419611902645121859609),(521,77380661420850670529659086),(529,1153061706769506511),(530,37480722248663321169739820),(531,8560329705974398599375),(539,1076480171736342663),(542,138550613057660),(543,307041169708493862060008423452),(545,153937466564615),(548,8302030212258220310552),(550,7785431311701242953865),(553,122060220711062),(554,9076766473640215126041),(556,1013428127551529110),(558,138551150108828),(559,1711436584253612092),(560,210015244730478),(562,136345952116809),(568,140754468610253),(569,14698111124),(570,609136020754357694537387278470),(580,139653010940109),(581,307041169708493860410606764060),(583,7379382229959333871640),(584,84672462872628),(591,9335061425821332537372),(592,1711437685778587740),(593,9445872506202488275101),(597,9445872513899338244253),(601,3579060207452598558745),(609,123709756448921),(610,1540281106178498585),(611,75264081888702256359669785),(613,1002763471860651042048936787999),(614,74357498236005668643029127),(615,47830836387848),(624,16912449632),(625,9445881510652964102334),(628,1148541614467727495),(633,434201),(635,69827176546364),(637,8560226112736668483719),(638,436899746288967702),(640,136899466330164),(642,120960708944025),(644,15090697708023262158868),(651,130307430326444),(653,563005483657699345),(654,1878082416863387708),(655,14698127508),(657,68726255484973),(659,8117346605888185802900),(660,454917442998018068),(661,8560320685028899192964),(663,1049454175321366676),(664,71637304308265030409142420),(667,123323420671528301392224322),(672,34088887427092),(673,1265551632163700761),(675,423386198627835929),(676,69520540322203174593167495),(678,8560329696077853892743),(680,572024229395660831),(681,1878069770868719669),(685,125357748822163),(687,1148557009912176828),(695,1387177408666705956),(698,126451018555465),(700,9298203974172413665476),(701,1387164214594281522),(702,1148554259388358860),(703,69825901174809),(709,5172633494215527766799702256312454),(710,75264044986225605880332420),(712,68727664844845),(714,465559453355915470246574510146026247233558),(718,5213210689800355978559765790163106),(719,138554371571884),(727,7748194942240954539450896461873196),(728,162730271252485),(733,139654017630382),(734,77380661434359820144066734),(735,139654017433774),(736,463918595274489878),(738,125908847091913),(745,14094924830806597419078),(748,1108007568822427798),(750,9298271529816292950212),(752,1044962120431984774),(766,9076870068535266394286),(767,162734499274760),(775,210015244632123),(778,6778429469),(779,1139534415212519558),(781,15385147566807593754677),(782,1144052860663316666),(785,196819964190790),(795,486445391383494692),(800,10940022939),(801,9076811512392852299977),(804,1072088113765362819678886576132),(806,9482775003198496850098),(812,1153061708313116862),(813,15302172813),(824,60450977016732765741711385),(825,1787965337157812228),(826,262470492037476336092465086468),(827,1040449725516685447),(828,1823994134176776196),(829,1842008532686258180),(830,7748447747163028619411),(831,15790975927630359339028),(832,3210012724991264759828),(834,21475860509),(835,21542830160),(836,10537312390),(837,4685909894469454905366),(839,140202431144086),(840,123708817088660),(841,1013422629590573209),(843,140204713124072),(846,3449113),(848,3514649),(849,3547417),(850,8560320690527531335812),(851,3318043),(852,1148557009912316094),(853,71939388270291888180371598),(854,3547421),(855,3383583),(856,123709488210121),(857,138550612819992),(858,9298280536465791615140),(864,19792887201800),(866,3547433),(868,120959433679001),(869,1135044010799046789),(870,14499618272979467206722),(871,1819512527466643500),(872,1842030525603495980),(875,3137893),(876,115462211051653),(880,2548009),(882,572010484828905494),(884,623997043955529865543249829913),(885,3547447),(886,14942340130748496445506),(887,114859316620748507757060116),(888,1148557009911390269),(894,3547457),(895,19865067556),(896,9371927889075674161278),(897,1472735356159115308),(898,14610321265866765189166),(900,15385147558008749203492),(901,30830486416546749686530052),(902,125907571515539),(904,22079701072),(905,3481929),(908,1711436584522055740),(910,14610298737421724516418),(912,138555176222816),(915,53332488618046),(917,3137879),(918,15089999660526044921902),(919,3800421137436625059862),(921,1008886589873487968),(922,103915929854108),(923,1026906485336481820),(924,69825498578975),(929,1026874047126208537),(930,29319661214948087363190792),(933,3416421),(934,1135024760620236853),(938,495452590638014502),(939,76473745605127276378947784),(940,1878069770868719652),(941,564561110883538121763718963225),(944,307042076661112988414421516332),(945,572010482547023901),(947,4422080338314117699579800034803847),(948,311994441502579288907440308268),(952,3481969),(953,47832312832029),(957,55529901097013),(959,9335065921724982919302),(960,139103322128532),(961,138548934582325),(962,51177427936563469212387987540404125700),(964,391846156487073817),(965,136354073264332),(966,9371981927318366642201),(971,68726255222837),(981,140204713017569),(982,109960826658825),(988,120959769542789),(992,1148554808607236246),(996,170430141186079),(1003,12987985061900783788040),(1008,9224493560170953719986),(1012,572025878461734937),(1019,4058747620308933984294),(1023,9187514494832574906515),(1024,59380540940324),(1041,1148541615004549255),(1042,19932356637),(1044,68725651185700),(1045,4612149944718371233828),(1048,140754468380829),(1052,59380540940341),(1056,9445872513899271258316),(1057,8486484173537817460935),(1058,69825901371423),(1059,1153060606586691772),(1061,1914085373479821320),(1076,1153060608130424980),(1081,170430141284371),(1085,175930249560117),(1089,136349240836228),(1138,21475328031),(1139,886463599641378489965073776712),(1140,125909182554260),(1141,83573018345605),(1142,9335178537559155777589),(1144,1148557009912447198),(1146,810733703223148636),(1147,125908243038405),(1148,4161060886),(1153,1148536116574019782),(1154,3383639),(1155,936859236700397701),(1157,3383607),(1160,3416445),(1161,3121505),(1163,1040455223410835663),(1164,1071984270166614182),(1165,1720444884832018494),(1166,13422362687),(1167,1153061708313116883),(1168,14094540948),(1170,1265559329550417945),(1171,3468379744106631577620),(1172,227057674731542),(1173,1153060607593316540),(1174,227055661408287),(1175,3800421130838011592726),(1176,170428396429350),(1177,13154820243),(1180,1148539965200285846),(1182,3383679),(1185,115462211281029),(1186,3121521),(1187,4686036004056188289104),(1188,31133049917337438513209366),(1189,1148557009912430812),(1192,120960373399705),(1193,3121473),(1194,1148557009912299708),(1195,170980568432720),(1197,562997785734127641),(1198,9408979012007419617453),(1200,8264708866751494619208),(1201,3121461),(1203,77380587633794102684270645),(1204,1049422282772512792),(1207,3579091739247999860806),(1208,3514721),(1209,2892097),(1210,176478126587984),(1211,2576175536713622981926657091674158),(1212,1121523316177797284),(1214,1932097572764876880),(1216,1143998427991883804),(1218,115465033918161135642271766),(1219,7933005284632488460420),(1220,900767759061950487),(1221,123709152665801),(1224,2809918),(1226,2629943),(1230,1026938371174146134),(1231,136905774579798),(1232,8523702366),(1233,9335169523762027266236),(1234,136349710721076),(1236,1143996227424518168),(1239,262470492037476332793191841836),(1240,896315842521899142),(1242,14765711508),(1244,77380587633867778487451858),(1245,1261055729318699028),(1246,125908712800453),(1247,125908846542981),(1249,1044947826982305928),(1250,3416373),(1251,1144052860663341242),(1253,8523849822),(1254,563017030140936221),(1255,1121527164602982598),(1256,3383655),(1257,69827377815605),(1258,1720444883154198590),(1261,140204712927420),(1264,9445872513899069612189),(1267,1008875042450612262),(1269,20871364668),(1271,1711436586065633340),(1272,1387177408264028205),(1274,120960373203097),(1275,55529364168724),(1276,14020097521897922011165),(1279,14430011540),(1280,176473696837640),(1281,112713432014996),(1282,3449161),(1285,127008023060630),(1286,141304157438079),(1287,135254830145686),(1289,14765744324),(1291,32988905914399),(1293,3579091732649990455304),(1294,175932061483032),(1295,175930249560109),(1297,1013431975908999325),(1298,454896551270432806),(1299,4161060872),(1300,14765432979),(1301,1044961022799585444),(1303,13758783636),(1305,10201063448),(1310,9445881522749001547998),(1312,262474420603587145679784525828),(1313,9298203974172413624516),(1314,3449129),(1315,4612235510914549940301),(1318,1135030266232430748),(1320,169328817643556),(1322,1540300898059345987),(1323,9335097462319832735945),(1324,2621567),(1328,8043748802220925706402),(1329,3514711),(1330,1153045213423935648),(1331,162734499340326),(1332,170432825565222),(1333,1837510434241421316),(1334,1711437685778513980),(1335,4612172460519632535612),(1336,563017030140674077),(1338,193520556802121),(1339,4612235510914550038588),(1342,140754200363239),(1343,571978045477560328),(1344,1148555905367113890),(1345,563017030878871612),(1347,40134724755476),(1348,1010196854899879905402200621122),(1349,3468379744108309430294),(1352,981897982155882520),(1353,3514697),(1354,53331213066245),(1355,360328107061985288),(1356,436889300727283720),(1357,1855552871975321687),(1360,1026930674592751688),(1362,1540282755445891091),(1363,139102650998985),(1364,8523669605),(1367,1477234008990990344),(1368,1477234008990990361),(1369,3547445),(1372,99516138307731),(1374,9408965512754617892927),(1375,1711436585126035539),(1377,851279847053607069),(1378,7748321630426986422324),(1379,60479649857616),(1381,59380138213456),(1382,1013429776953188487),(1386,2695449),(1388,436889300727177236),(1389,74357129229031411410845828),(1391,3375231),(1392,69827377799228),(1394,162732620169241),(1397,3481897),(1398,19792887185416),(1399,463918595072901145),(1400,68723033817119),(1401,20892398829576),(1404,32987026735124),(1406,170426852696089),(1408,238057085517846),(1410,32987026735112),(1412,14093623317),(1413,8523669557),(1414,40136201150486),(1415,153936527040534),(1416,8377269068686499480202566817071126),(1418,69827377725500),(1420,68723637919782),(1421,1008859098927800343),(1422,15385147558008749203476),(1423,1860038328989499417),(1428,1121523316177813670),(1431,1040455223679312073),(1432,135254360244374),(1433,170430141087775),(1436,59378527404049),(1438,423386195809214484),(1439,495455339551670310),(1440,1720444885033213983),(1441,495455339551694884),(1442,12618469214426065682454),(1443,11474446831480069406758),(1450,1153060608667295932),(1452,9076843046387410083975),(1453,115461875736729),(1455,1477288985042165785),(1456,118210654806169),(1458,1013430327111630998),(1459,572025879401300048),(1460,75264192600716641195188359),(1462,1445725306757038142),(1463,572013783833608223),(1466,140202431144134),(1470,202318663221351),(1471,29058646076),(1474,66497856797758229383905413),(1475,1612345298226176073),(1478,1135033560404377661),(1479,1135017067729715261),(1480,135254830145734),(1482,170430141186055),(1483,69827377684511),(1494,1033125767164584837124),(1495,9076766473640080891927),(1497,118210990350469),(1499,15053020599039849799746),(1502,14094708658023879139353),(1503,3014763),(1506,9335088447419096809500),(1510,170428463259667),(1511,71939646596699983966314504),(1513,120960373399709),(1515,196819494387782),(1516,1153045214430617760),(1517,7674777890300112208007),(1518,1144037465621504206),(1520,1062975421308903557),(1521,1148536116574019785),(1522,77380587633862830148174025),(1523,120960373399685),(1524,8117513257767505510534),(1525,170430141087763),(1526,1612358492500041798),(1527,129358973813875800636145693),(1528,60479649685566),(1530,110628150043578852197384245),(1532,139652338819167),(1533,1711436585126035547),(1534,1396185707030241305),(1535,79171347423262),(1536,139102315061401),(1537,14130629332913430413334),(1539,1603350193733673028),(1542,1711437685778587708),(1543,564567156582745544208336289949),(1544,120960708944029),(1547,127008694264015),(1548,127008492937417),(1549,2804229396311583113222),(1551,7220787912409933663549492291813412),(1556,77078356174452266839613462),(1557,33551491928950896100589612),(1559,120960709066900),(1560,19949194611138482535448580),(1561,108312969494662),(1562,170431214927919),(1563,3800466176181677580313),(1564,202315508604967),(1568,118207567093831),(1569,9298167939327006572692),(1570,2550390806),(1575,1603336999258324997),(1577,1540353673946349590),(1578,40136201150484),(1579,69826371108926),(1580,2031641),(1581,235851754471504),(1582,122060220211335),(1583,2951807851951399550984),(1584,8523538463),(1585,139104865722574),(1587,1026936177184374916),(1588,3579082729299630088217),(1592,436900845800595476),(1594,9076798001593969737874),(1596,8412697195593711812805),(1597,8412697197792869286036),(1601,14429167637),(1603,53332622934076),(1606,202318528946256),(1607,436900846270357512),(1610,1878060425020194884),(1611,68726725247036),(1613,1661881595122647120),(1615,8389361709),(1617,68726725247005),(1618,68726725287965),(1619,32946955232168386186657838),(1621,9076843046387410583686),(1624,15436906723),(1625,3375166),(1628,6912720918),(1633,6912720904),(1634,9408961004756541432034),(1635,1711436586065690677),(1638,110514140446885),(1640,125908511432852),(1641,139102650605721),(1642,1878069772278341692),(1644,1715924790651093072),(1648,74357424376962982666748038),(1650,1720444883556876350),(1651,60479649841232),(1652,128106326491301),(1655,572025878931538000),(1659,1121526065091354820),(1661,1121527164602982497),(1662,633901773896604306773737439446),(1664,14765711556),(1665,140754200355017),(1666,125908847050953),(1668,1603340847884836900),(1669,3579091739248268337174),(1670,563003285842878486),(1671,1116962533086240797),(1672,1540278906820018201),(1673,193520556818509),(1674,9224480049372071608498),(1675,609138741206458775317889220742),(1676,8389435445),(1677,14765670533),(1678,210015244755038),(1679,1261037034668236822),(1682,1148544913002610895),(1683,1108007568553951367),(1684,1544804497686716438),(1687,120959769223301),(1688,15906668685),(1689,202317522280521),(1690,9408884439714182586569),(1692,262463237744553761983627837444),(1693,8560329692229227577479),(1694,8302025743298712903840),(1697,136905774579814),(1699,1008926177124515936),(1701,12101501009351378804804),(1702,125908175888532),(1706,1245237),(1707,1878056576527925284),(1708,1108003719927357575),(1710,20871348255),(1711,1819524075560099884),(1714,1607818055877165076),(1715,1108003719927685270),(1716,32988704530454),(1718,120959769190533),(1719,125908846616709),(1720,69827377725469),(1721,1612356293946564646),(1722,140754200355045),(1724,1860056472005361702),(1725,2621471),(1727,9076870068535266394247),(1730,140204444549345),(1731,391846156487090201),(1732,136904097587335),(1733,175930249560093),(1735,1855538575371026452),(1736,1860043277261791305),(1737,3210102804131778953241),(1738,125908846977172),(1740,170431215026229),(1742,1787976885251268612),(1743,1031445274437263513),(1744,1033125766064871882756),(1745,125907571474579),(1747,56630687899673),(1750,9187514498681872695496),(1751,37782953658532082238308398),(1757,9445881521099197178046),(1758,1860038328989302809),(1759,202318529020005),(1762,188022797295635),(1763,871606505633623526136498110493),(1764,69825498636319),(1767,139103322169477),(1768,162730137034769),(1770,69825901404213),(1772,1711436585125773371),(1773,1026920227352551447),(1777,53332622778428),(1778,49183586034506050279470861302949363716),(1779,572017632325853209),(1780,572013784035155993),(1782,208915598770235),(1783,2150190460839210870385627984396327),(1785,169328347815956),(1787,222108462866476),(1793,1819512527668027438),(1794,1153061707239112815),(1796,77380661420849020725223623),(1799,77380587633858429484122274),(1800,1387164214124494893),(1803,202317052379183),(1807,1117016417277452433),(1808,153937466564628),(1810,633902075205685974649395609806),(1814,463924093772226582),(1815,196819494387759),(1818,24696946767),(1820,1148557008704381135),(1821,1148554259522642124),(1824,70126184003803232857030790),(1827,1112516666678870180),(1829,14905541226990418763829),(1830,262474421489161483201370275844),(1836,1932095923027591238),(1838,9445881522749001294014),(1839,233653603672137),(1840,1153058410315161801),(1842,103915929772164),(1843,423386199231971335),(1846,2213847999418284015624),(1849,3579060203604106715161),(1854,3579091732649990103060),(1855,9445872513899271258321),(1857,860291444757594268),(1861,69823015329812),(1863,1026935627428962436),(1867,77682819007702244307738788),(1869,34086538362897),(1872,1148554809681158351),(1874,1139547611433074913),(1877,115465624213971494951698470),(1880,9445872501804106473676),(1884,1932097572630618143),(1885,1819630179841818677),(1886,127008962584740),(1887,628947897418293169825456177318),(1888,1139547610493542625),(1893,9187519001181518635156),(1894,1148557008301531284),(1895,136345952116761),(1899,564563529583925776382690467982),(1901,1540300897656692758),(1903,17614238568165740544017971682778382365),(1907,9335183030162929844424),(1908,270245117116448776),(1909,16980336836),(1910,391846156487041044),(1912,10201260055),(1913,1564845),(1918,1143983580423331863),(1921,1044949476249731207),(1922,9371981942711529603125),(1923,56630687875097),(1924,279252317310844957),(1925,9076838540037728886919),(1926,9445746397716005118153),(1927,6641530511650326749316),(1936,65894242622850078675615876),(1941,1477236209624883205),(1942,2621487),(1943,222122824515613),(1947,53332488675359),(1949,153935184863237),(1950,1612345298226176079),(1952,900773258164101192),(1953,84122638991388),(1954,123323420585954960468361245),(1955,1720444883556851799),(1956,96717976684280812919078941),(1958,1261055727976554521),(1959,15089733919008555704326),(1965,423386197285609491)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2739529 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2de1ab8b59071d 0xca081c0111e41 0x159c2f48429016e 0x3c4d840338be6) (w 0x3c18a40b7886a 0x7c09e8136836b 0x84e2c18ca2841b 0x83455c42298fde)) (q (w 0xc940da801b08da 0xd3c1a98357016e 0x1c8205bc0331286 0x124c24a82298452) (w 0x355c37a422f88f2 0x258405581c314b2 0x14f4526861f0c62 0x144418d8d0306ce))) (q (q (w 0x6c05b801304e2 0xc9419488af045e 0xabc64b42499266 0x2834015858305ea) (w 0x1c842b380fb1a06 0x12a44998329115e 0x8bc00d84790492 0x24cc1928329115e)) (q (w 0x484094889e8493 0x44c00f424f821e 0x1a2a13fc9330652 0x32943fa428985de) (w 0x832146c57111ae 0x85454d420d8876 0x2ac1028ccc852b 0x310c128818303e6)))) (q (q (q (w 0xa54015865f0b66 0x83433e84730036 0x3ec192824904fe 0x340c00f80131266) (w 0x2dc01984790ace 0x197458087468307 0xe441f683db09e2 0x178c12881e100b2)) (q (w 0x255a106cd350b66 0xb8c1c8828707da 0x94432e81e100b2 0x203c6df88188493) (w 0x2ffa13fc7410ee2 0x9fc27883ed0a9a 0x11ac12485a11e6e 0x197c490801708ce))) (q (q (w 0x48414a802b041a 0x159c6818479003e 0x21420a42498be6 0x9fe1c4838f076e) (w 0x83413f842f0491 0xac32f8309015a 0x340c00f8121052a 0x2dc019894308f2)) (q (w 0x2940c185670be6 0x2b4089420d8002 0x926681801f0cbe 0x7c124803f0225) (w 0x405280b7041a 0x23e455e802a807f 0x784090814d041b 0x155c128889f0bc6))))) (q (q (q (q (w 0x5c1ed83dd1832 0x159c00f85f3076e 0xac0d5880c8493 0x227c2d081ab8b66) (w 0x16400b812904a2 0xe241c8832500ae 0x22ba124c5670492 0x924249822f015a)) (q (w 0x2dc0c1803f0e66 0x29400080331286 0xb142c183e88067 0x296464a86f4807f) (w 0x70431d85110b02 0x1c844b086970c26 0x22bc1ab87ef007e 0xca418982790212))) (q (q (w 0x284c4a184330636 0xd9c29e83a3083e 0x17cc2b388331452 0x2b6127801e807f) (w 0x356468080570681 0x159c2f9841d0252 0xc940d58016816f 0x9442f485a10862)) (q (w 0x2dc44f85f30aba 0x83205bc567007e 0xf6c2ab814d0bc6 0x270c1c78017086e) (w 0x2dc0f080590722 0xfc05685f30ace 0x1ccc2f48942807f 0xfe514803f04e2)))) (q (q (q (w 0xfa056c32b0f71 0x2b4514873306ae 0x2de0018dc6807f 0x2dc3fd8c8d0fe1) (w 0x197c25b84b1051a 0x1bec3a3802b09de 0x1a8435182150ee2 0x4240a286990d3e)) (q (w 0x2de00f812101be 0x17a420f84370aad 0x44a094c4330872 0x9ec75e801f016e) (w 0x17cc68183ed0252 0xb1440c40b78ace 0x197c4968b050fbe 0x379c0a0802b0d32))) (q (q (w 0x168400f81130242 0x16406f810904a2 0x9cc1c88ecb00d6 0xfc2b38d03016e) (w 0xfc18c8270807f 0x6d201fc0ad1452 0x28a4056803f06ae 0xce00080a50066)) (q (w 0xfe4478d93113d 0x162c015836d0225 0xf7c1f0803f01ae 0x10e41b0831b066a) (w 0x179420b85e9083a 0xce41848be70216 0x166514801f0be6 0x19542b0824503e5)))))) (q (q (q (q (q (w 0x34a422240a58b66 0x2b608981210972 0x2b44578ae10e41 0x441e180a50056) (w 0x32ac19882af0c02 0x107c11a843904fa 0x17942f684170bd2 0x17cc5f3810b04da)) (q (w 0x28a41848059003e 0x48425c892680b3 0x48401c40a58226 0x223c44f87210fde) (w 0x37c08480a5016f 0x7c19b88410872 0x17942b180590016 0x2b82052c41d082e))) (q (q (w 0x1c8409c87e9013e 0x22bc17781250242 0xc459888f113e 0x2b404fc563003e) (w 0x105c20e80a50752 0x2960158563003e 0x15840f08d5902e9 0x211c30e820f0b7e)) (q (w 0xcdc2f7839b073e 0x319c218827704f2 0x2c00f802b014a 0x2b62f9856300b2) (w 0x317a06bc13d0079 0x4e644d83fb00fe 0x15820bacddb01ae 0x17cc0498d590ca2)))) (q (q (q (w 0x2de0ba80b68307 0xcdc2f7855f0306 0x9dc13c81090636 0x2c00f8c670862) (w 0x2b42f9856300b2 0x1fc267880c82eb 0x7c447889f0307 0x25a0d5c175083a)) (q (w 0x5456182d5059e 0x33a41048170812f 0xefc04b819104fa 0x28a40848439066e) (w 0x1fc42540978016 0x514462889b0d3e 0x35e089812101ae 0x10e418d803d0271))) (q (q (w 0x44c06b812101be 0x494089403d827a 0x6ac04b803d807a 0x2b40ba85ed083e) (w 0x2b62b18059003e 0x35e19b864f0911 0x1ec2056c6010159 0x223c45787210162)) (q (w 0x195405f82e30226 0x15c02e8489035e 0x4f421d809308ae 0x2c6338109003e) (w 0x180431a80b70be6 0xcdc1da83bd077e 0x319c21881090636 0x2b42f185e90a96))))) (q (q (q (q (w 0x164005801f0ac6 0x15740f08af2815b 0x1fbc0848c670bd2 0x223c03f800b0072) (w 0x227c09281210e42 0x2b42f98059003e 0xf601e801e816f 0x1a7c0b8caeb0455)) (q (w 0x87c06087ad0292 0x17c561827d03ba 0x15745ac81e103e2 0x17b42f48337077e) (w 0x42463384390252 0x2dc0898121007a 0x2c00a801f027a 0x2de05685f300b2))) (q (q (w 0x356468080d704a1 0x17cc05b841d0126 0x2b453e80590016 0x14d43158668816f) (w 0x9dc13d864d0fc2 0x35e28a8a7d0866 0x4a62f6842d0a61 0x5d621c827b12f1)) (q (w 0x19a416881290c75 0xcbc0ac81eb042e 0x17942f68175085a 0x273c59481f101ae) (w 0x2b453e80b70a2a 0x2b602c80150be6 0x52205bc9bd02e9 0x77410f80c10f5a)))) (q (q (q (w 0x19a2060c12104fa 0xf40608ac30b6a 0x542f98a7d0ab2 0x17a4033805b00c2) (w 0x10b400b83bf076a 0x1a8c092800b0bda 0xfc0898d110e62 0xd7420f80b70636)) (q (w 0x2b419c805906be 0x247a00ac01f082e 0x153c30080a509be 0xd7420f835f002a) (w 0x26ea00ac059015a 0xf4447889f124a 0x5421c80df0212 0x7c20b841f016e))) (q (q (w 0x2b41af835d0672 0x150c4dd401580b2 0x7c01e888f113e 0x164056835f0672) (w 0x42406f84310636 0x156201ec0150866 0xf428a856301ae 0x1640568067002a)) (q (w 0x9ec35a40158be6 0x2bc20f82050866 0x5e41ae8067137a 0x5d40078a290a2a) (w 0x1fb201ec5631d82 0x53201fc607037a 0x2ca201fc03f0242 0x3614015803d02f6))))))) (q (q (q (q (q (q (w 0x14542b1817916d2 0x540078a29003e 0x9f415784f6807b 0x26c2d0820503ba) (w 0x18040e080670ab2 0x3894005802b0be6 0x17a419b839b076a 0x319c21c851f0bda)) (q (w 0x181c01e81090376 0x4f41e887210056 0x2c00a84e5003e 0x18628d87ae80b3) (w 0x1c8428384af1395 0x139400f813d07a2 0xac0008033002a 0x2b9415a806280cf))) (q (q (w 0x1fd43f88a1f181a 0x362c17780030fd6 0x1bac3628911179a 0xbbc3d087990dfa) (w 0x12bc04dcd1d00c7 0x4f41e88721014b 0x2b601584e5003e 0x2244450807f179d)) (q (w 0xc042d086f519aa 0xbbc30382c509ee 0x61c2d08bce816f 0x1fac3f887ed00fe) (w 0x1634060c2ef016e 0x3c0338601015a 0x4f41e88721007a 0xac00a84e5003e)))) (q (q (q (w 0x401980590016 0x141c30080c080cf 0x1bf434240ad803e 0x48474d40c18fda) (w 0x4a620681ac81af 0x1843f64159827a 0x534090888d1142 0x3c2c75f840703c2)) (q (w 0x18042858159002e 0x10c450985e91afe 0x11842d085f30636 0x3474257858d0c0e) (w 0xf44390802b00c6 0x2c272801f027a 0x7841154061801e 0x5c7858ebf080e))) (q (q (w 0xcdc2188a130bd2 0x7c09e800b0be6 0x1bdc2858a450252 0xb1405b83010c02) (w 0x3474257858d05de 0xf44390802b00c6 0x2c272801f027a 0x2b541bc40b7801e)) (q (w 0x2dc3f587ed1376 0x3474257858d07da 0xf44390802b00c6 0x2c272801f027a) (w 0x10e406f8061001e 0x2c02c80671d1e 0x40198015007a 0xf740bd856080b3))))) (q (q (q (q (w 0xac00f85f307b2 0x2a0c22f8dae80c3 0x1bcc37a89291222 0x181c001830101e6) (w 0xabc561823105de 0xdec0564067878e 0x3c00f812100ce 0x2282033c4e50e42)) (q (w 0x1394390806715c2 0x40c03082af0056 0x107c20e838d04fa 0x42c13685ed0bd2) (w 0x28a402c830917ce 0x7c09e83d1007a 0x1660008033002a 0x541cd81890421))) (q (q (w 0xf543f64061807a 0x68c0cf85ff1b7e 0x1abc52287710352 0x1bcc37b86f907fe) (w 0x289c18287af03c6 0x202c03f82ed0162 0xea444688a501de 0xc257882309ae)) (q (w 0x4240604067803e 0x3a3c2e584390eee 0x2b62c6850707da 0x19e26b80671141) (w 0x19c2c6899d0159 0xc24331803d001e 0x1f7a033c0151452 0x25a056c7eb0a8e)))) (q (q (q (w 0x28bc20b85e9168a 0x1a14056810918ce 0x1ddc3b586fd120a 0x264422540b18242) (w 0x25c6dd833905c6 0x28bc2f284170bd2 0x19d204bc10918ce 0x1a7406f81cd1376)) (q (w 0x11fc28e824b0eb2 0x1a1465186f50dee 0xf2c04b80ad058a 0x160c6df85cb0b42) (w 0x2efc1d481210006 0x12bc26988230162 0x22442a3880e812f 0x4a204bc4af012e))) (q (q (w 0x284c21c80170212 0x4f4283850b1d1e 0x184331803d003e 0x2b600a8a290612) (w 0xf46c28663012d 0x7c272872100ce 0x2b400a8a290612 0x5400f813d07a2)) (q (w 0x10e41c68c7880cf 0x19c5f3810b083e 0xf400a805900c2 0x5c200ac0010066) (w 0xa1c1f586e7080e 0x16842b081e100be 0x18c3f48645095e 0xd74303813d05de)))))) (q (q (q (q (q (w 0xea44bb403d8242 0x191400b87f50b56 0x18c3f4803d058a 0xf6303800305de) (w 0xf402cc2c50fd9 0xb145a087de807b 0x57402c806300c3 0x19e007801f0216)) (q (w 0xf8c05f807b0f49 0x2541628b8f0672 0x196c01e81031956 0x17a420e842b04fa) (w 0x123424d813d0bda 0xf6157849d0932 0x1ee14286e10455 0x8fc1f181e1017a))) (q (q (w 0x94c2f585e11232 0xec090827d0406 0x1640058041006a 0x554633843518f6) (w 0x17cc300803d00ce 0x140c27f848d027a 0x198c015855b09ea 0x126c24e84e50e42)) (q (w 0x1ea01ac2af003e 0x9f4129891903c2 0x4f46198ed70c02 0x7840a6403b803e) (w 0x10d42f486010ab2 0xac2f983e30076 0x156c18480110cc6 0x91a01dc01f0242)))) (q (q (q (w 0x164101803b0c02 0xac27a850309fe 0x127427287210cc6 0xd406f82af0936) (w 0x12642ad83090022 0x10740aa403b891a 0x17a41018d7e807b 0xec0058c670c02)) (q (w 0x17cc01a80df007a 0xac272849b0e42 0x11e458a40358cc6 0x139439086630056) (w 0x271a01ac0350936 0x9842fe87e1041e 0x14542f983091a2e 0xfc00f403b8ac6))) (q (q (w 0x158c28a8d7f0b42 0x3c2c05781e10be6 0x10a44de89170076 0x14542b186cb1486) (w 0x17cc331802b006a 0x1c8424e8499091a 0xaa01ac4e50936 0x1c842d085b30366)) (q (w 0x6b201dcd7509ca 0xf628683eb016a 0x33bc45080d70f65 0xfe1f6840705de) (w 0xac01f80a50079 0x1394390801f027a 0xfe1ae803b1aea 0xaa42f18f0b05f5))))) (q (q (q (q (w 0xfc41184e30ca6 0xfe23c803b0be6 0x14bc15485e705c1 0x17cc0c484e30ca6) (w 0xc24085803b14fa 0x16201dcd750ab6 0xac0318b1500c2 0x1394390801f0076)) (q (w 0x26c015403b9aea 0xfc01d84af09b2 0x127424c8479003e 0x35d4272849b0e42) (w 0x5c18e403b806a 0xfc60b803a807f 0x123401a8d750ab6 0x44c44f40358932))) (q (q (w 0x22443ad889a8077 0x48427e4041911e 0x8a445740618226 0x10600f804100c2) (w 0x1eb40a089290d31 0x15c633803701be 0xf9c0d781350016 0x43c01584af07b6)) (q (w 0xd646b38d250126 0x129401d803f083a 0x156c02081250926 0xd423c813d0be6) (w 0x19346624037803e 0xec4399866904c2 0x17cc20e8427099a 0x1c840e18e968083)))) (q (q (q (w 0x227c09080390d82 0x1fbc263807f0082 0x145400f8035111e 0xe601b8d750ac6) (w 0x14d421482751a29 0x17cc316862f19ee 0xc0a020c5630a2a 0x16740f5841f0782)) (q (w 0x18628a81d504ea 0x8c3748ca50fd5 0x18429a8581003e 0x145400785f31a2e) (w 0x8e67d80410ac6 0x107418482611a29 0x193c32580231b12 0x29342f9803919f6))) (q (q (w 0x10436580350cd2 0xcc00a80371aea 0x3a844de40238002 0x158c6ba8a430cd2) (w 0x104440740378a2a 0x10640c80399012 0x223a030c0031e6e 0xec03080638306)) (q (w 0x33142f480619a4a 0x7c53e86690b66 0x7c214806080cf 0xdc23c855b007e) (w 0x12a424a84a70cd2 0x31a40204061806a 0x10d401d841700c6 0x7c001806113fe)))))))) (q (q (q (q (q (q (q (w 0x42424a84a7006e 0x10623c80350952 0x29c39d8a751011 0x36ec25782e3163e) (w 0x4e2030c5b30ca6 0x4840018f370072 0x1842f284350636 0xff401d84790be6)) (q (w 0xdc2ad803f0082 0x12a424a84a70212 0x31201cc01f006a 0x186329891f0bce) (w 0xff401d803900c5 0xdc2ad803f003e 0xd42548495094e 0xfdc5b340398082))) (q (q (w 0x22bc390809f0b06 0x4841444041911e 0xee00f803b0082 0x10746b388eb18cd) (w 0x19c01c802b0076 0x129c01b855b007e 0x8c2548109092a 0x17cc00a8479006a)) (q (w 0xcc000801f027a 0x8e00d803e802b 0x2015c1190291 0x5c08140338212) (w 0x12c423e8d0a806b 0x1a640bb8144806f 0xb8c35440398de6 0xaf41b2403b895e)))) (q (q (q (w 0x10611b8bf0807f 0x252c0c785930431 0x7a031c665105e 0x5600a826506e6) (w 0x7e24984a50045 0x362033c4090045 0x8a03dc62512c6 0x3824156409589a6)) (q (w 0x172c1d58c2a812f 0x34145f2409b8b86 0x2964858ade813f 0x13ea056c2bf1629) (w 0x14aa057c023159a 0x11341458e410016 0xca42b48015086a 0x12a4697400b8e1a))) (q (q (w 0x124c06784328163 0x8f404940b78c26 0x17d410340bd802a 0x3161cf8eb08183) (w 0x542f884d302bd 0x31624980c481af 0x7c081c9bd1a01 0x240c1f08a3c8213)) (q (w 0xdc2089c5f909ba 0x161c2e14129869a 0x50619481a08273 0x1920a4c1bb0001) (w 0x16245374065896e 0x136c1f2414d87f2 0x98400041558746 0x182423d8a7682b3))))) (q (q (q (q (w 0x5d6132826282e3 0x4320bdc27d0001 0x414000410d84ca 0x3ee07d8000820b) (w 0x20c1c2790001 0x9ec000410b8216 0x62612f8000830f 0x20c7c1d50001)) (q (w 0x994149419183b2 0x686132828e833f 0x20d1c26503b5 0x257400041a992a2) (w 0x6be5ad80008357 0x20d9cb610001 0x156c00041b5981e 0x6f64a180008377))) (q (q (w 0x20e0c9e10001 0x367c00041cd9822 0x37606e800083ab 0x20ecc2650d49) (w 0x141400041db9766 0x7ce5f4800083d7 0x2101c8310001 0x99439a42079362)) (q (w 0x83e1328e82841b 0x2108cbe10001 0x99478742159c1e 0x86616c8000842f) (w 0x399210fca290001 0x24cc000422984ca 0x8be13288f48457 0x2112c2650449)))) (q (q (q (w 0x99409d417982f2 0x62e132818a8277 0x2118c4c30001 0x9940474235887a) (w 0x8de3598000811f 0x2055c0ab0001 0x1a4c000423d8646 0x1860308000847f)) (q (w 0x502000cbd30001 0x4b4100414184ca 0x144c2d188e68403 0x12542538022848b) (w 0x92607886ba848f 0x136478685830891 0x1a441e98a910fb6 0x198c73087d101ae))) (q (q (w 0x9a127c7d90be2 0x3b3446f425187a6 0x241c441425184a2 0xe2c0d68253810a) (w 0x8c286865307c2 0x368c06385e50bbe 0x127471d81f7001e 0xd241948d4d1b2a)) (q (w 0x97e34882510c3e 0x84403580a90f6d 0x1c240ff8dd1031e 0x1bdc29c8a450386) (w 0xb1418385810dea 0x1fe412f85031946 0x11e424e85e9018e 0x36546a68da30692)))))) (q (q (q (q (q (w 0x93c00781f70652 0x2a634882510c3e 0x230c28e86f511c9 0x1fe40548817058a) (w 0x147437a418f84a2 0x2332127c30703ff 0x97e2d085b31686 0x17c05785610ad5)) (q (w 0x70c12f83eb00aa 0x31c00b817b06a2 0x147c2ef85ed0bd2 0xafc10f843301ea) (w 0x63c24e824f055e 0x160c3488e3b001e 0x15612880a91186 0x17e30c81890bdd))) (q (q (w 0xf405a85b90a91 0x17c0b684910612 0xcac214837d070e 0x1434786849d035a) (w 0xc2201ec4d90806 0xf84483838b010a 0xf421a822b123e 0x5409b8d55035a)) (q (w 0x143406085f10c06 0x1364786849d0806 0x198c34880d70046 0x1bd201ec0151962) (w 0x15202fc307163a 0x19a01ec0a9007a 0x265457e40558806 0x2a6236816c80cf)))) (q (q (q (w 0x81c0bc85e91a99 0x8ac1c4839300b6 0x2be25c8d7880b7 0x1e040668d2715b5) (w 0x135c2fc841d1b9e 0xad439640b58256 0xb240e7882a82db 0x536240814c82f3)) (q (w 0x6262428cd913f1 0x14e20c7c41d17c5 0x10e42f481010452 0x4044df41cf8862) (w 0x9462e789cc8453 0x1bba01fc2ed007d 0x205a12fc9c51222 0x82c466403f807e))) (q (q (w 0x98659784d11076 0x107406089171199 0x98c130802284c7 0x6a130c41d1316) (w 0x11642298019019e 0x176c68d8217021a 0x115a00cc6b1083a 0xe9409a82df03fa)) (q (w 0x134423b40cf8c86 0xc4c22c8641074e 0x4d606785db026a 0xd5422c8b65002d) (w 0x142c20781ac802f 0x145c31d86670a0e 0x5a60b482090546 0x81412187670359))))) (q (q (q (q (w 0x15469e86ab0b76 0x1740b484770046 0x4d400b844f00ae 0x17d42fc8d1b0862) (w 0x171420e80cf0bb6 0x17635882610a7a 0x6c26880190bb1 0x4c10f80cd08b2)) (q (w 0x5a009c05d0d62 0xdac21883130266 0x107409e8d6d01ee 0x2945fe40178d62) (w 0x17e43ec88e1102e 0x5c00981490bea 0x5c00980f9019e 0x107421986b1083a))) (q (q (w 0x237c1c18c068027 0xc6c46688c311c2 0x245c0668cd1086a 0x6c060818f08b2) (w 0x123424d8479083a 0x1c0a00bc0130932 0x1dc4122860f0272 0x1e1c3c789d1127a)) (q (w 0x181c2d184a105ee 0x94c1ca80908033 0x35341c58c5d0062 0x237c00c88c30652) (w 0xd9c21d88d311c2 0x63c1e3800f083a 0x30426a8917119a 0x3c011805514c2)))) (q (q (q (w 0x123424d8479083a 0x4e00b80130932 0x5e12a82bd01b5 0x14cc31783c10691) (w 0x10e42ef85e90c06 0x6619485691a9a 0x18bc4558059192d 0x180c2c0843108f2)) (q (w 0x28ac723853b0bd2 0x15a400c8033030e 0x19943a640198652 0x1fb425188aa8037) (w 0x51c15782bd057e 0x228c00d88390b02 0xb7445488a1002a 0x6046b9401b9152))) (q (q (w 0xbbc018c0bb0ba2 0x29a42d18b4680b3 0x126c031405d85de 0x7a402e88ad133e) (w 0x202a02ec0151146 0x5445181e9142e 0xb7402e88ab057e 0x7a417780ba80bb)) (q (w 0x17400d40638b46 0x224451401b9152 0x130417c88a9002a 0x1c1202ec01b113e) (w 0x1bfc2e5821b04b6 0x1dc435c8d990502 0x19cc33c890b148a 0x169c37986f70df2))))))) (q (q (q (q (q (q (w 0xc1403b80710246 0xbb451388f917e2 0x228c43583fb03d2 0x6c44f88a9002a) (w 0x228417689668037 0x6c4468e610a02 0x18444cf80151146 0x22ac02e88ad0cbe)) (q (w 0x2c6416e401b9152 0x5445181e905da 0x6e405801b1152 0x353202ec6330b3d) (w 0x8b4021407181fe 0x199a021c1d70a72 0x682044c66b0442 0x113419483930ad2))) (q (q (w 0x5ea048c00f0e1a 0x2440c8821100ba 0xe5418a8d950086 0x17a42f6839b06a2) (w 0x1c34007844d0716 0x209437f40438652 0x14e40e188cd0ff2 0x129c25283c1046a)) (q (w 0xd42b485e903aa 0xe4c2b28043083e 0x1c34007844d0652 0xca41c985690342) (w 0x10e386800f089a 0x19fa02ec3b70959 0xb2c40b84bb12fa 0x17a052c4850123)))) (q (q (q (w 0x1fe205dc4850596 0x15a446f88b7014a 0x107400d83ed0282 0x31c02e8d9501be) (w 0x3c386841f0086 0x23843368652814b 0x70c29c8581128e 0xf6c04788cd1052)) (q (w 0xd446f83dd07b2 0x1b24501800b08f2 0x177c19480a501fe 0x31c1f685e90bca) (w 0x1c3420f800f0086 0xf64008408f883a 0xb2c2428b1c8023 0x30623e8ede814b))) (q (q (w 0xe3c0ec8a570021 0x73c0be40118bd2 0x179401a801f0772 0x73c31d40cd883e) (w 0xb8c4858d98819f 0x23b4183865d0de6 0x2262f285df0112 0x168c25c8c9b0b91)) (q (w 0x10ac04488cc81b7 0x2332044c5e5019e 0x36e00d88b701b6 0x11e40448a3d03be) (w 0x17942ef8539019e 0x2ba044c41d0bd2 0xb8c18240af83d2 0x1bf405788e10cba))))) (q (q (q (q (w 0x23342e587770ed6 0x2242c0801b116e 0x159406683dd07b6 0xca404780110ad2) (w 0x113420e85e50bbe 0x3c02180c707da 0x23e2008c70d083e 0x205c044c1e9025a)) (q (w 0x36c470865d05c6 0xfb4466801b08f2 0xf641ed838f0aca 0xedc005803507ba) (w 0x31c00881d502ce 0x107c20e844d0086 0xca400785df0bca 0x2f6c011400b8e1a))) (q (q (w 0xca40fb8499159a 0x1c3418480871a0a 0x2f6a008c00b0db2 0x159469d4043880a) (w 0x7c233805c811f 0xd5409484530716 0x622057c0870266 0x1fe446f88e117f2)) (q (w 0x31e730815f116e 0x22dc3fc809111bd 0x37c06381950123 0x8c2ee84670036) (w 0x6bc1c083d9003e 0x21c04784791a9a 0x1c341848011015e 0xfb419480710db2)))) (q (q (q (w 0x31e0058d05076e 0xfb423c801f0121 0x385c15e80988123 0x1d1c3a086ad0ee2) (w 0x205c46984bb09da 0x2441e384050f6e 0x15a445b88cd0ff2 0xc1f680c7071e)) (q (w 0x11e46a680df035e 0x2bc00d8087011e 0x1b6438683090022 0xca400580711a0a) (w 0x7c05d88de811f 0x15a41a888b70ff2 0x4404783930716 0x6bc3868309010e))) (q (q (w 0x37c36c80710652 0x2e0058d051a9a 0xfe3ec803f0ff1 0xd6210841f0069) (w 0x10a038cc61102d 0x24f44c24043810a 0xafc02f4087920a 0x76c07d8308811f)) (q (w 0x2c148409199a2 0x1bec3a38dc68133 0x3d3a057c6a10d46 0x20205dc5090886) (w 0x2ec29b4081898a 0x162455f8c68818f 0x12ec68989130902 0x1cc0e48aec819b)))))) (q (q (q (q (q (w 0x12e42d18086819f 0x36e0898108810f 0x210a084c5f102a1 0x1794228850706c6) (w 0x28e00a80a28227 0x24ac31c88471dcd 0x543ab41298936 0xd9c24d81251152)) (q (w 0x16f41068638824b 0x19ec53541358c22 0x149429080250b0a 0x5061558bec804b) (w 0x54679d86791d75 0x168c4e8893d1d55 0x5a6584862682bf 0x54451815f15bd))) (q (q (w 0x1cc736417d85de 0x397c34f40eb81d6 0x2b64543814b0a7e 0x3bc622418180fe) (w 0x5445181e91016 0x191a077c01b0f9a 0x4cc44141899806 0x25d46bd41918262)) (q (w 0x7a454b419587f6 0x5409887fe8387 0x73e4dc86348263 0x2714488816901b1) (w 0x75619a89fe82d3 0x18a20a3c147115d 0x1cf20ebc2cb090a 0x2dc53040a5814a)))) (q (q (q (w 0x2de1aa841d154e 0x228a014c0291759 0x137401141df802a 0x117c0b841fd89b6) (w 0x35e33180d6841b 0x892108c0151b59 0x69403e421b8aee 0x5562fc815480fb)) (q (w 0x2f20d2c0150825 0x3c13440bd8026 0x8962b98768843f 0xe82068c0d301a1) (w 0xc2c33a40d38bf2 0x90e15f825e845b 0x6c2020c2330081 0x176c08941b18392))) (q (q (w 0x12612a80488227 0x2322119c61b0aa5 0x174a122c8d3002a 0x35ea129c79f0eba) (w 0x97e1768d99132a 0x8ca130c9890f95 0x2dd46a342338b06 0x76c115873284c7)) (q (w 0x9a6176854084cb 0x54136c56d0c05 0x9ce15f826884e3 0xbb413ac07f1985) (w 0x1f3c458880d04ef 0x9e645b8015111e 0x1c8432f8d550405 0x1a9c0b180ca8407))))) (q (q (q (q (w 0x37dc36e81d1023a 0x1b8c14d860905d6 0x1ec340808d1056 0xafc1218d8704aa) (w 0x22cc437858302f2 0x17a03dc0151162 0x15e42f4843108f2 0x15a41948f03057e)) (q (w 0x3e4184807b115e 0x5cc06f8033020e 0x51a03dc61f116e 0xb7421c82af0a5a) (w 0x1a5c25489551296 0x3fc00a88b10e42 0x1bb46ce80488197 0xb940d840498e3a))) (q (q (w 0xbb44f58b3281f3 0xcbc21c410783d2 0x20c1844147894e 0x30d407c86fe8107) (w 0x2bac07cc28117d6 0x95436a86db1216 0x7a44f3416383d2 0x5e645b80151162)) (q (w 0x6c644f87731019 0x2f5a06dc41d01b5 0x2acc4e887930e32 0x1741c541d18daa) (w 0x351c55383250862 0x1760c7841d16ea 0x310c1a98cb10141 0x81c04883b102b2)))) (q (q (q (w 0x1741aa81f3130e 0x10742fc8833037a 0xdfc131405d831e 0x2cc2050c18f064a) (w 0x99402bc35500ae 0x7ce68d821682b3 0x17e402e80a102b1 0x18240e3809a80bb)) (q (w 0x27bc3ac8ca31bb2 0x1dc437a89110b06 0x28616283070df2 0x24f46728c410331) (w 0x66619a81b282b3 0x1bca0d9c49f1171 0x1074670415982b2 0x6c60d887ee840f))) (q (q (w 0x10ec16e81790196 0x5458588b08197 0x32e06588bb05ba 0x22da0bcc3d71161) (w 0xa5c1cc40cb8196 0x90e6d785890ade 0x98e03981c91dd1 0x24f40af860f1481)) (q (w 0x168c6af82ff0de6 0x1a8437a815082bf 0x57c6f986dd138a 0x10c20afc2630cf2) (w 0x7662b4832903b2 0x17e426b84e908e9 0x9966d388ce84c7 0x2e4432c83e104c5))))))))) (q (q (q (q (q (q (q (q (w 0x152131c4d7083a 0x8a13dc50b091a 0x9ec286427d89b2 0x9ec26c809484f7) (w 0x58444a409594ca 0xa06065889e84f7 0x1f3a0e0c6110381 0x2e140bd42858502)) (q (w 0x19840e04105820a 0xa1e12a89f08383 0x2e42144c2bf16fd 0x17e455381fd016e) (w 0x380c3c240b7801e 0x2d600780b48517 0x2482147c1010611 0x6ca149c41d02ce))) (q (q (w 0x120d9c2bf057a 0x1625e83ef0b5a 0x268c2f782a102e9 0x26f433b83bd1962) (w 0x1a3c6b383090f16 0x18442fc819101ee 0x107421884331a36 0x5be20e816e82eb)) (q (w 0x7f409a8599041d 0x252c08489550cbe 0x4d600785f5002a 0x342107c2bd1d15) (w 0x1f62068c0231962 0x4646b4429593ea 0x30e40718242852f 0x52c2e583c900a2)))) (q (q (q (w 0x1a743b88aaf15ca 0x1be44e28a05148a 0xc1c6f186f50dee 0x1fc15f83fb160a) (w 0xa5409e819e80a3 0xb6a0a5c7f9083a 0x2022121c1cb1aca 0x12bc06f827318e2)) (q (w 0x52c007820b136a 0x9ca14ac479090a 0x1b5c2d7427381be 0x203c30382db0b22) (w 0x9cc40d8811100a 0x12bc18d832503fa 0x82c68089b50b8a 0x52c14a800f002a))) (q (q (w 0x11e4242848108f6 0x1fcc07f87d284e7 0x1f4407f87f0852b 0xa764c087dc8537) (w 0xa740268f430f7d 0x90c14d832f03fa 0x26d418d80df052a 0x5415f820b1a02)) (q (w 0x12140a58273001e 0x99c3a3404d88f2 0xfec03f8c7109de 0x1ce20a5c0b71132) (w 0x2262139c48b07de 0x65640b84af032a 0x43c12a89291b1d 0x26d450588c301be))))) (q (q (q (q (w 0x52c47081950132 0x13446f8479095e 0x1c441bc4195919a 0x12fc24583ad0766) (w 0x234c0a584e7096a 0x226402688df1102 0xa6e46681951832 0xa6c47083fb0e71)) (q (w 0x23340ca8c191132 0xeb450d4195902e 0x542139c273087e 0x45c08886fd0d46) (w 0x118c4ea81890f42 0xbcc00282730c1a 0x1c5c5af400580fe 0x60406f8267185e))) (q (q (w 0x237c23c814b09ce 0x12088c07f009a 0x44447088170982 0x13444088d31132) (w 0xc6c2944005832a 0x230c06f84310a26 0x6540028099136a 0x2262002c41d08f2)) (q (w 0x44607482bd18aa 0x4444da81f31415 0x4460b9841d027a 0x90a08bc1811131) (w 0x26446184310636 0x3a408888cd022e 0x11e420e8005057a 0x17242d28760800b)))) (q (q (q (w 0x27143b882c70b96 0xfec18386f50df2 0x22644408111857a 0xc6c12188c30132) (w 0x237c66987f9057a 0x5bc241847d119a 0x346c3fc843101be 0x11e420e8cd30866)) (q (w 0x143ec804d11be 0xac43628de4800b 0xb6c3bd87530576 0x45e3b188108133) (w 0xa54669813511a2 0x12bc06f8e7d0fa6 0xfec00a820b136a 0x12ac0fe414b801e))) (q (q (w 0x3c30881090cbe 0x11e40a5889282a3 0x1400a804d119e 0x22f40b288d082df) (w 0x82c2e280b7095e 0x11e40b7800f002a 0x1400a804d119e 0x7f46ea88e282df)) (q (w 0x226c2e28325118a 0x26d407f87db0302 0x626007820b1a02 0x184432f8151039d) (w 0x9540fd4151883a 0x60444e85c5118e 0x26d418d8151053a 0x62458581731a02)))))) (q (q (q (q (q (w 0xca444d415188f2 0x11f44fb88c50222 0x1fec3c18d010906 0x6260a88479110a) (w 0x44446383291139 0x11f415e8d0113ee 0x11e43fe88890906 0x62423c81351616)) (q (w 0x140268c8302a2 0x3fc6aa400582de 0x44623c89b5009b 0x69209ac243118d) (w 0x141c02a84230226 0x35e33180d709ae 0x35a089c1e915e1 0xc9406840d7802a))) (q (q (w 0x4341038d670b8a 0x26d468d813b042e 0x17d400a841d1a02 0x22ea068c11108f2) (w 0xcbc0fe880d16de 0x544588243115e 0x37c18d84af0366 0x3c1058d01136a)) (q (w 0x4c4de818c821b 0x19940e9817f1a02 0x13444de88bc8277 0x82c6808d1909aa) (w 0x5409d87211616 0x4d20a8c00f021a 0x134418d80df137a 0x82c68089b509aa)))) (q (q (q (w 0x5443fe88d1057a 0x3c08680d7002a 0x1423c811101a2 0x344088803e81a3) (w 0x1fe40dc820e807f 0x34445b811101af 0x234c0cd410d800a 0x4443fc810d11be)) (q (w 0x3c069410d81a2 0x21ec0ff88c281a7 0x205c080822905da 0x34c46f812b0322) (w 0xaf401f810d11c2 0x34445b81110ff2 0x40a002c479000a 0x82a01fc4d109aa))) (q (q (w 0xfe44d740d1801e 0x40e0078a8081a7 0xb4a086c00f0efd 0x3c10a4111801e) (w 0x546007815c826b 0x42202dc00f00b5 0x3c4c34109801e 0x40608081d4801f)) (q (w 0x35a20aec00b1185 0x5d440b801f070a 0x17e415e819f083a 0x22dc68788e104aa) (w 0x3b43058d3882df 0x29c40f780410246 0xbb450b8d6904d2 0x205c020c255057a))))) (q (q (q (q (w 0x22044698005193e 0x5bc46f88cd0ff2 0x48e45b88990ff2 0x87c08086151185) (w 0x1bec4b884ed095e 0x22641fd8123060e 0x1fe415e819f000a 0x18540ae4123916e)) (q (w 0x48e3fc819f0246 0x48c4e980d711bd 0x43c6b4881681af 0x95415e815d8256) (w 0x1fe409180d711c2 0x2b446f40d7919a 0x1420e86770c2e 0x57447040ad833e))) (q (q (w 0x35c12a82bd015a 0x237a056c7f90246 0x67c09e8cd306ea 0x2b640b80ad02e6) (w 0x21ea06bc2db0849 0xafc1798a6d12a6 0x36e32f80da8247 0x2114404415d82aa)) (q (w 0x126c01f815082df 0x126401141759b9e 0x204201fc4d5007e 0x1fca091c8d10246) (w 0x327c0204117822e 0x231445f880f06ea 0xe1400b40418006 0x30040a587f3003e)))) (q (q (q (w 0x5e20e85f5002a 0xafc30381690de9 0xbbc00b88cf10f6 0x5e20e801511a2) (w 0x206a06cc1d101b1 0x5e00b8b0b04be 0x5c4588b0b1175 0x126c09d4017802a)) (q (w 0x4ec09180268277 0x44c40d4123802a 0x48c585813b004e 0x48e00280ad1aaa) (w 0x5a09dc1590609 0x5e0568d550246 0x9c2006c2bd0019 0x5542fa865f01b6))) (q (q (w 0xafc06c40db802a 0x2cc4490833901be 0xc246c4813303fa 0x3662fa841d0202) (w 0x2484091c1fd1b11 0x9a408080df0612 0x204468c82bf117a 0x40620e8015119e)) (q (w 0x52e40681131171 0x206468c80d90081 0x4040a5813d04be 0x2f2020c13101b6) (w 0x198c26b812b029e 0x355400280170082 0x97c4044005815a 0x2b400280151126))))))) (q (q (q (q (q (q (w 0x28944988248800b 0x65c0f4858714ce 0x355200bc8c71e0a 0x592020c0050016) (w 0x3c245e240bd8982 0x72c468825505de 0x22f400a8d19119e 0xac407840d9802a)) (q (w 0x2c2c00b40db8d76 0x5406c801784aa 0x3660568d550082 0x22f468c80b7119d) (w 0x1bc440c40f1802a 0x203c68c8839144a 0x3c412a81e904be 0x2b4002804101b2))) (q (q (w 0x94c2e78e58800b 0x1061a284c90282 0xc1a056c02d0459 0x1cac76d40d98d0e) (w 0x39fc216838a81e3 0x7a44974101839e 0x13a095c33f04aa 0xa3a027c2ef04aa)) (q (w 0x1bfc5fa40f781ee 0x1b343b08765038a 0x1dc44b88d3307ea 0x87406c890b148a) (w 0x1bcc37b86f90df6 0xaf41fd8307079e 0x9444b7414184aa 0x119444c414b890a)))) (q (q (q (w 0x371454a8678829f 0x2e54143808d1bee 0x1bac5598289120a 0x56612a87770ed6) (w 0xa0c046802914a1 0x1bd40ad890b138a 0xa2443d87310de6 0x70a0adc255057e)) (q (w 0x5ac3f54165867e 0x45a0b4c7f30ffa 0x6c0d0801502d6 0x12dc0a04117800a) (w 0x236c00181418962 0x5a408b82bd1bc6 0x1400d81a1002a 0x45c120889c822f))) (q (q (w 0x54002801b02d2 0x355400d80cb0342 0x1dcc40840cb800a 0x11e46734117802a) (w 0xfec47881090b42 0x13bc6c8873a82d3 0xfec08b8169095e 0x5fe090894882d3)) (q (w 0x140d0816901dd 0x12bc6f141698196 0x63611187de8313 0x68400280ef02d2) (w 0x6563b9880882d3 0x1407781690fd6 0x1a6468f41698342 0x197c2f881211622))))) (q (q (q (q (w 0x54458833f0c22 0x5a4142888f0fde 0x32c0d0800501de 0xfec052802e82d3) (w 0x1400d82a71156 0x378c2ba8140805f 0x18fc0d08015057a 0x5a401780030196)) (q (w 0xbc0c687ec805f 0x38bc15c402f800a 0xd1448889d103ae 0x52c39e873b0b9a) (w 0x224c43384eb14ee 0xb2c002888d002a 0x22347a081a1090a 0xbc44d87eb000a))) (q (q (w 0x5fc458402f82d2 0x223c44f87ef002a 0xbc0d08005050a 0x1400d8d54805f) (w 0xc0578f4c814b 0x2c00b40af91b6 0x12e446880af0fba 0x2be00a84b1096e)) (q (w 0x1a62065c1c901d5 0x27a075c145010e 0x27e30185db0bbe 0x2344005804f1179) (w 0x5400188c91aaa 0x2db4006404f8342 0x1dcc40d85a305de 0x2940d080af009e)))) (q (q (q (w 0xaf43c4400d805e 0x22f40f480f8809f 0x5432f8e61177e 0x2312057c2550be2) (w 0x2bc07cc7db0016 0x1be44858a450ee2 0x185418386f30dee 0x3402782bd0342)) (q (w 0x22f2006c0a5005e 0x2f5a027c7d30016 0x15c400a804f1c9a 0x189c2e686090b12) (w 0x1bcc37a89d11222 0x346418380e501da 0x256c165805f045e 0x2940068485005e))) (q (q (w 0x33c33c400d8342 0x45408f815f1c96 0x289202fc4b901d6 0x7a400b88390de2) (w 0x1fcc3fd800b0fe2 0x9540d087bd002a 0x2940058736814b 0x3401784f30f7a)) (q (w 0x1f32006c0050362 0x9a4405402f8036 0x3bb407482bd000a 0x362052c0e9057a) (w 0x8c23786350b02 0x142c5ec83ed08e2 0xf4c6aa81530a1e 0x1c8433282bd0936)))))) (q (q (q (q (q (w 0x2c62057c4e50342 0x331c23f8daf05ca 0x17342d285a70c4e 0x1d7c3c98bd70c46) (w 0x9ac07280ed0c92 0x9540f4816313e2 0xc08b833f057a 0x68405780150aea)) (q (w 0x14052802f001a 0x14052802f032a 0x143c0a98d54814b 0x27c2b480c500aa) (w 0x1c84332849b07a6 0x29400681a109ca 0x33e4e988c6815f 0x203a008c0111aa9))) (q (q (w 0x3464279804f0226 0x3400881a1002a 0x3982008c0af014a 0x11c441140a58cc6) (w 0x2c2c287850b0ffa 0x543f9815301ee 0x126c6aa83d30cca 0x340d084e50e42)) (q (w 0x44c3ef400d8022 0x4400680150fe6 0x10c011400d8342 0x12cc40840119dd6) (w 0x30dc40c404387f6 0x39667e8108815f 0x3aec55280750cf1 0x1cec37e86a3120a)))) (q (q (q (w 0x12e403784ef0e8e 0x1014011406f87f6 0xd6c1f68f0280eb 0xca41a480df0d12) (w 0x424157818881d3 0x21dc03788d112aa 0x2fa037c0151192 0x39fc69880b3030a)) (q (w 0x25544a581110786 0x1b9446886110cbe 0x1b0403580790f6a 0x76445e81cb01ea) (w 0x12a403788930162 0x39ca037c121002a 0xaec06b40bf867e 0xc1c2218b7d1836))) (q (q (w 0x38c1fc82f105d2 0x1bcc34c87490ed6 0x21c0758ac718ae 0x21e05f85a30972) (w 0x1bcc21f89050499 0x16041838c8701b2 0x4244a582af095e 0x2254433889d12aa)) (q (w 0xb341d4801081af 0x19ec04c87070636 0x1b0403c80730f76 0x236c46381cb04b2) (w 0x4602280bf1112 0xf0c15780df15f1 0x764008865f12aa 0x21c06b80b101ea))))) (q (q (q (q (w 0x2fc25481731c5a 0x1e847a3401180de 0x4fc7a78267176e 0x168c563811f00be) (w 0x298c129405f8972 0x268402f830d14aa 0x39202fcefd0972 0x76402f86110cbe)) (q (w 0x2fc00882610162 0x3bc00684a900de 0x4609e81a1000a 0x24143b6824d075d) (w 0x19ec04c87490e96 0x9643608073004a 0x76446285130396 0x221407a8d2f008a))) (q (q (w 0x38b405f889b11ae 0x3a2022c015119e 0x3ae440c405f8ad2 0x1b0403680250ea2) (w 0x231428981cb04b2 0x11423c84a700be 0x2fc44d8885001a 0x140778015119e)) (q (w 0x34bc0ec40258342 0x440ce8024808b 0x4600281a101de 0x9600a8da71161) (w 0x79465380f11e8d 0x95c02087551686 0x22ec45785a30396 0x944478203008a)))) (q (q (q (w 0x22c4077886f027a 0x1c842548005002a 0x340088b1b0342 0x460d0800501de) (w 0x234400a8dc91021 0x5414a83c30cbe 0x1414281730342 0x2c2c012c00d0952)) (q (w 0x4400281a101de 0x3fc32f83c28083 0x12a43e5889d00bf 0x5c02f8d5480db) (w 0x1b42548045002a 0x44012800d0082 0x10600281a101de 0x368433c8df30515))) (q (q (w 0x58c3fb80770b4e 0x7a40978165024e 0x17e1fd833f0006 0x1042ba806d8256) (w 0x340b98015004a 0x4414281a101de 0x4ac4674025800a 0x233c0b9805f002a)) (q (w 0x36a020c8d7002a 0x58c37f857b1c22 0x226c07c81cb04aa 0x9446788d70082) (w 0x3400a8011050a 0x4600281a101de 0x44013804d07a5 0x9ea008c00d0342)))))))) (q (q (q (q (q (w 0x832012c21b128a 0x60402882670f26 0x44446807f057e 0x5445188a510d6) (w 0x23a020c0050342 0x11e4253834901be 0x1043a688a1008a 0x187c00681a1000a)) (q (w 0x10c44940418022 0x31a026c1a1002a 0x1dd43a08161100a 0x1c5c54987130d46) (w 0xcfc1fd84b31562 0x393202fcf4100a3 0x32c0a681711eb6 0x17c0288f07112a))) (q (q (w 0x2bac2d88e4c80df 0x2ec7a7869f022a 0xd141a383991bde 0x1e6066880880ef) (w 0x1e403b82611a19 0xadc4338895027a 0x1bc02f80510592 0x104008804d1e0e)) (q (w 0x1a6c39e80c6809b 0x129c09080e880a3 0x187c022856908f2 0x21dc0288233117a) (w 0x2012028c0151192 0x25c410d80c70102 0x1bec48289110d3a 0x53437986f50dee)))) (q (q (q (w 0x13402882bf060e 0x4400681a10082 0x13600a82988083 0x114253807b0691) (w 0x13430f8d19115e 0x440208005113e 0x2042020c1a1001a 0x352026c0150976)) (q (w 0x5640ad85cb05ca 0x8c1e3804d053e 0x22f428f83fb028e 0x5cc00a82951126) (w 0x13668c82bf0006 0xafc002848f005d 0x5cc03640518022 0x440178025009a))) (q (q (w 0x10400282850342 0xa4545405f801a 0xfe452340299cce 0xa42e784190092) (w 0xa1c0468a510392 0x3d0412a81e902c6 0x22440a38023078e 0xafc001817300be)) (q (w 0x14407f851f1a32 0x440178025009a 0x6840208005050a 0x2c4074025801a) (w 0x346402781131aaa 0x68400a80250022 0x25cc27640258082 0x10610087be8053))))) (q (q (q (q (w 0x180429a85270345 0x147c6b789bd17b2 0x12624e84330bd2 0x22f400b866304e1) (w 0x10cc0c585df0092 0x10407f81a700a6 0x5468c849d0c3e 0x4400284f3005e)) (q (w 0x1600680250342 0x1f440d3801d019d 0xafc3cb804f008a 0x4400a800509e6) (w 0x34012849d0342 0x22b44cf80a4800b 0x102c03a400d9142 0x5e2408a888023))) (q (q (w 0x7636889af17f6 0x9611088f70f01 0x19dc1ac83f10611 0x1416e40418bf6) (w 0x2334177813a808b 0x359c2fc88e10082 0x7ac00f81990322 0x8d40028045083a)) (q (w 0xb7444c4049800a 0xacc060404d800a 0x13e06c8acb0582 0xb7400d800b029d) (w 0x38e44664051800a 0x4b417688e10e5e 0x226420b881718c2 0xa041dd80250f02)))) (q (q (q (w 0x6c005816700a2 0x1411a8049000a 0x15a402b838e804b 0x17d4194809106aa) (w 0x107422a4049800a 0x226c39080250fb6 0x14646f85f50092 0x57202bc10b03a9)) (q (w 0x1efa02fc049002a 0x1b600a87d3108a 0x1f3c037c175036d 0x1f6402f87dd00da) (w 0x2bca036c051004a 0x7a46478a99175e 0xa4203ac3fb00fe 0x5bc4494077804a))) (q (q (w 0x17c0248015113a 0x1e620e85f508aa 0x223c45d857f1161 0x12402f807900de) (w 0x1440368077002a 0x1a842418bee80a3 0x17e0908e2106b6 0xcc11e8a4d04fd)) (q (w 0x3c1c21a84310672 0x15a402d85790bd2 0x1f6c013889b0652 0x233c02880ef004a) (w 0x2bc0028077002a 0x943ed805101de 0x1dc00a88cf0e42 0xdb))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,120960373202996),(1,67),(2,53),(3,208915598884909),(4,19949194611137382822494212),(5,15369576601),(6,75263934269724665056100438),(7,968384434159108228),(8,119860794826897),(9,15101255881),(10,2040039),(11,123315045764145496264917058),(12,9187509990683258306612),(13,14362550358),(14,517249969098023313576881591726301948264492),(15,16980353230),(16,153933305790469),(17,14631420108),(18,15369183356),(19,138555177050236),(20,1445708813008863312),(21,153933708468232),(23,14362001432),(24,572017632728301606),(25,10537312308),(26,14161658060),(27,436899197472710678),(28,15200535985588822810646),(29,1148557009911275583),(30,1148541613527728276),(31,1031448024693031127),(32,8523364151436311208068),(33,8485961694400538550297),(34,2039961),(35,3468379716069084962823),(36,136904567349449),(37,563005485335814217),(38,13423026248),(39,267427088598890608206566244381),(40,15369691260),(41,123708212748441),(42,123709689569481),(43,125908510875700),(44,69826371182630),(45,8560320688878599569460),(46,77077286110162063039660084),(47,17614238560737193687782002948774764564),(48,42540468488704678120736745594020855860),(49,8523825255),(50,1585320400987480137),(51,176474166648857),(54,16913309820),(56,16644038743),(58,74356870952063942458417177),(59,16644874364),(62,707149264204210309),(65,689131017068421252),(68,56630687809567),(73,136904097587398),(74,1153061707440529568),(75,77380661420849021262217415),(77,911156513711617640745438494764),(78,20892398829585),(79,9445872513349783879881),(80,563006585048678429),(81,1121520016971981000),(83,3579082729298287910937),(84,121508518396059),(85,103365100068916),(86,32039854985043498058162213),(90,140204712927447),(91,140204712845513),(92,8523669598),(94,69825767153695),(97,571997215223580456966013124756),(98,140754468765915),(100,423355409080950803),(104,136904097628375),(105,2150175605558518093897895155974188),(108,7248412732),(110,968358592548855860),(112,168797668150216573936684183444274720972806),(115,10330307299411914457093),(119,16711860310),(121,8389091350),(125,10000425012),(126,1013431975908974737),(128,5192923331760982463063962489626760),(129,140204578291884),(130,66497856856305024539598900),(131,56630687793183),(133,10000310324),(134,1139534414272954502),(142,421967749342159459622477478531062644752388),(145,1148554808607211655),(146,1139536065151549513),(148,9445872501804441862332),(152,1121514518138265747),(154,9445872513898734010420),(155,14362542231),(156,202317522313261),(161,13134568224772870938629),(164,123709487816756),(168,1121518367435563140),(170,1148544363515273416),(179,10268876852),(181,572013784035156041),(182,1842040974185308206),(187,1441203012210237461),(188,8486511150048356261961),(189,846774597487591476),(190,1121513963482955814),(192,463924092832260116),(193,12684795956),(195,11074183220),(199,140202162643145),(200,1117010915356762244),(204,1031442522436575284),(212,120960373170228),(213,9408979012007419551796),(215,115461875507252),(218,564567156582745544206926979124),(219,139103322169492),(221,125357748543540),(222,115462210887732),(223,1148557009912398039),(224,1148557008301170740),(230,120960708747316),(237,118210989957172),(238,125355869642884),(239,136903559790678),(245,120960708714548),(250,15436464295),(251,125909182669001),(252,563009331210453014),(264,1121518367436030152),(265,68726255484957),(268,139103523020852),(270,68725986951197),(271,1040453574142926980),(274,38085258954455229361668140),(277,13154541620),(278,32039854985043498058162180),(280,123709756219444),(283,138546787024920),(284,176477454934023),(287,1013422629590343732),(290,876646),(291,14832746653),(293,15385147566807593812028),(295,81372249890876),(302,3911007009242331013124),(305,633902378211949169247121899710),(306,9298194909239469219865),(310,9445854497301872804040),(311,684600475513331736),(314,56629748285465),(315,56629748031513),(316,123158725328992),(318,1148541615004664012),(319,574471886228703599404045074567),(320,123159664861280),(322,123159664394264),(326,138548934959201),(329,118211258556468),(331,32988704530457),(338,436900842579345425),(366,16711360564),(367,1108009218089869462),(371,86321931657268),(388,9798992004),(413,436896997912944662),(414,1612345298024783945),(421,262474119257666047147497807878),(429,3579082725447514112020),(436,1860034479557951510),(439,12101519019901194911749),(460,15053020595190753755202),(477,1139547610292166804),(481,1153060609539670164),(486,1139547610292166844),(489,139104932864148),(554,9076766473640215126041),(558,138551150108828),(562,136345952116809),(613,1002763471860651042048936787999),(615,47830836387848),(624,16912449632),(638,436899746288967702),(651,130307430326444),(655,14698127508),(657,68726255484973),(680,572024229395660831),(698,126451018555465),(700,9298203974172413665476),(702,1148554259388358860),(703,69825901174809),(714,465559453355915470246574510146026247233558),(736,463918595274489878),(767,162734499274760),(775,210015244632123),(795,486445391383494692),(824,60450977016732765741711385),(828,1823994134176776196),(829,1842008532686258180),(834,21475860509),(843,140204713124072),(846,3449113),(848,3514649),(849,3547417),(871,1819512527466643500),(872,1842030525603495980),(885,3547447),(894,3547457),(896,9371927889075674161278),(901,30830486416546749686530052),(905,3481929),(912,138555176222816),(915,53332488618046),(929,1026874047126208537),(930,29319661214948087363190792),(933,3416421),(940,1878069770868719652),(952,3481969),(965,136354073264332),(966,9371981927318366642201),(981,140204713017569),(992,1148554808607236246),(996,170430141186079),(1003,12987985061900783788040),(1024,59380540940324),(1041,1148541615004549255),(1076,1153060608130424980),(1081,170430141284371),(1138,21475328031),(1140,125909182554260),(1148,4161060886),(1154,3383639),(1157,3383607),(1160,3416445),(1165,1720444884832018494),(1166,13422362687),(1173,1153060607593316540),(1174,227055661408287),(1180,1148539965200285846),(1182,3383679),(1204,1049422282772512792),(1208,3514721),(1231,136905774579798),(1234,136349710721076),(1236,1143996227424518168),(1239,262470492037476332793191841836),(1256,3383655),(1261,140204712927420),(1280,176473696837640),(1282,3449161),(1287,135254830145686),(1294,175932061483032),(1297,1013431975908999325),(1305,10201063448),(1318,1135030266232430748),(1336,563017030140674077),(1343,571978045477560328),(1354,53331213066245),(1356,436889300727283720),(1360,1026930674592751688),(1364,8523669605),(1378,7748321630426986422324),(1381,59380138213456),(1392,69827377799228),(1394,162732620169241),(1397,3481897),(1399,463918595072901145),(1401,20892398829576),(1404,32987026735124),(1406,170426852696089),(1414,40136201150486),(1415,153936527040534),(1418,69827377725500),(1423,1860038328989499417),(1433,170430141087775),(1436,59378527404049),(1438,423386195809214484),(1439,495455339551670310),(1450,1153060608667295932),(1475,1612345298226176073),(1478,1135033560404377661),(1479,1135017067729715261),(1483,69827377684511),(1502,14094708658023879139353),(1503,3014763),(1510,170428463259667),(1518,1144037465621504206),(1528,60479649685566),(1539,1603350193733673028),(1551,7220787912409933663549492291813412),(1556,77078356174452266839613462),(1560,19949194611138482535448580),(1569,9298167939327006572692),(1575,1603336999258324997),(1577,1540353673946349590),(1580,2031641),(1581,235851754471504),(1584,8523538463),(1585,139104865722574),(1594,9076798001593969737874),(1606,202318528946256),(1607,436900846270357512),(1617,68726725247005),(1618,68726725287965),(1619,32946955232168386186657838),(1625,3375166),(1628,6912720918),(1668,1603340847884836900),(1670,563003285842878486),(1682,1148544913002610895),(1697,136905774579814),(1701,12101501009351378804804),(1702,125908175888532),(1710,20871348255),(1715,1108003719927685270),(1720,69827377725469),(1725,2621471),(1732,136904097587335),(1747,56630687899673),(1751,37782953658532082238308398),(1758,1860038328989302809),(1759,202318529020005),(1780,572013784035155993),(1782,208915598770235),(1787,222108462866476),(1794,1153061707239112815),(1807,1117016417277452433),(1814,463924093772226582),(1818,24696946767),(1838,9445881522749001294014),(1840,1153058410315161801),(1855,9445872513899271258321),(1874,1139547611433074913),(1895,136345952116761),(1909,16980336836),(1912,10201260055),(1913,1564845),(1921,1044949476249731207),(1923,56630687875097),(1926,9445746397716005118153),(1941,1477236209624883205),(1942,2621487),(1943,222122824515613),(1950,1612345298226176079),(1954,123323420585954960468361245),(1956,96717976684280812919078941)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2739529 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x543e984b90171 0xeec0c183cc80df 0x1bc0774079800a 0x1dc03c8285004a) (w 0x1a5a037c05100da 0x1bc3ee826f12d2 0x3bc0128519050a 0x1b403b807900a2)) (q (w 0x48415287b4804b 0x15a402d8eeb0022 0x12e46f488930652 0x1ec2037c005002a) (w 0x4409081e9013a 0xca42b4805b1dd6 0x54037888f1162 0x10a037c00500f2))) (q (q (w 0x1bc0bc801502d6 0x1440778025002a 0x1be036807700f2 0x1a5c380809d0f75) (w 0xca42b4805b1dd6 0x247465c407b800a 0x1ee09081e900f6 0x23446a1865f1cc1)) (q (w 0x1ee00a807b1126 0x1b4012806f1b4e 0x20603b805101de 0x1ec04080431161) (w 0x1b403c802500de 0x14403b801501de 0x87c0208bdc804b 0x7ac0cc8063119a)))) (q (q (q (w 0x1394303863f083a 0x10600d8005004a 0x22dc0a48d710ff1 0x1401281eb08f2) (w 0x1f6403880410036 0x15f40c889388037 0xbc20e82930332 0x24b46594041800a)) (q (w 0x10e176843b0502 0x1b3c22584cb0b91 0x15840038339044a 0x233428a85f70b66) (w 0x96c0f081e903c6 0x1f2459985d10bae 0x242c48289110ee2 0xc1437986f50df2))) (q (q (w 0x2384176812d0006 0x23a4118878b078e 0x2c46988990086 0x205c0028167004a) (w 0x1f6400d88e10082 0x6e0028056800f 0xfa020cd5d15f9 0x1a021ca0f05be)) (q (w 0x105c629400798b2 0x15e16e87ca80a3 0x1c0248005000e 0x1416e87dc80db) (w 0xa4c091830880df 0x32e2038c0050262 0x1f0408780779466 0x1c420e8001048e))))) (q (q (q (q (w 0x14003801b0092 0x12bc014830680f3 0x1ef40a882c5090a 0xa620e861f1886) (w 0x181c16e80630fa5 0x140038015004a 0xfec03c802880f7 0x55403887d30f9e)) (q (w 0x6c00a802500de 0x1c03d806d0092 0x4c403b87d28053 0xfc0878d890612) (w 0x12401480a30086 0x54017801b0bea 0x19c44474029800e 0x1544408406d9126))) (q (q (w 0x1420e800108f2 0x1c453887f280e3 0x1c617786070afe 0x22c40f48a7f1019) (w 0x54036807f00e2 0x1b601280070092 0x2c545c782751719 0x34423c861f05de)) (q (w 0x1b40518149007e 0x1c0248015004a 0x46465c406d800a 0x1d2038c91d1012) (w 0x1c413c85f5083a 0x11544584075827a 0x17d420e80751126 0x198c1314075802a)))) (q (q (q (w 0x32e413b82e31036 0x40a03bc5f5002a 0x25c779806108ba 0x17d433182630c06) (w 0x24c1f080150292 0x2342030c0050422 0x544030889d00ee 0x28c021803f021e)) (q (w 0x12400d806d00ea 0x54012861f0bea 0x1604651401b800e 0x64003403f8a76) (w 0xd0c6184019800a 0x2a6410e8af3152a 0x223403f83fb0302 0x5445180250032))) (q (q (w 0x202a00cc005000e 0x2b9435d890b15fa 0x6444f800d111a 0xc28c81e902fa) (w 0x54014801b1146 0x52413c400d800e 0xb743e94019800a 0x1424e80008037)) (q (w 0x16c0fb80548003 0x1400383290ad2 0x11e401f87bc8053 0x35342188033030e) (w 0x15a402d85790bd2 0x9430f800b0652 0x15a005c005000e 0xcfc2e0403f800a)))))) (q (q (q (q (q (w 0x10c0228ef08087 0x34003800b007e 0x1400380150036 0x37c23c835a8017) (w 0x15e42f48d4d0862 0xca42b4805b07da 0x1400380250c3e 0x13ac161809a8037)) (q (w 0x1bcc39d876b060e 0xbac6d781e91b7a 0xfe0908e2d1972 0x139c00b816d01b1) (w 0x293419c827e802f 0x10c478380330612 0x15e42f48d4d037a 0x15a402d80290456))) (q (q (w 0x1c012861f0652 0x2c6d38071000a 0x78c00b4049801a 0xcec5798c8f0c42) (w 0x1fc27e83fb161a 0x484001801b1126 0x124122800d0016 0x6e0128007002a)) (q (w 0x224c03f84cf1021 0x2c00d88b10052 0x1c00a8049001a 0x3c0998456800f) (w 0x22c184400b8612 0x140bd400d810a 0x6e0028032801f 0x60a012c00501f5)))) (q (q (q (w 0x140854029800a 0x12600281a88067 0x269202bc0050355 0x140d7405b800a) (w 0x1b600281b480c3 0x22038c0050375 0x143a14009800a 0x1de00281cc80eb)) (q (w 0x76a03cc00501b9 0x140f5407b800a 0x21600289a88103 0x522043c0050269) (w 0x1410c408b800a 0x23e0028ac4811b 0x2aa048c005046d 0x1411f4093800a))) (q (q (w 0x2660028230812f 0xb9a04dc00502cd 0x1402e40a3800a 0x296002810480bb) (w 0x20a002c0050381 0x1f6051815700fa 0x22a2026c04d0f95 0x19c6bd408383be)) (q (w 0x28e5008d7a80cf 0x82415181dd0125 0x1c04080790152 0x94019830880f3) (w 0x230c05e88168067 0x1f4a049c8b7000e 0x2a600387d11552 0x1662d181e900b1))))) (q (q (q (q (w 0x16445e80bd1021 0x2ae0498007002a 0x2ac4588aa9115d 0x24e0038093002a) (w 0x1ef2055c0071185 0x2a2047c485011e 0x26406140af808a 0x1c20e80130136)) (q (w 0x2e62578bbc8163 0x15b205dc0130125 0x1c463a40bd8026 0x43205fc007083a) (w 0x89c0ee40c18066 0x6c0c980a5001e 0x3e03685ed000e 0x24c02c80b11199))) (q (q (w 0x22f2036c7d9005e 0x2b82052c00700b2 0x1b202cc059171a 0x1b400a80a9008a) (w 0x2a66bd881680db 0x307c65381430239 0x183c2e8860d0272 0x1dc45e6833d1236)) (q (w 0x242c4e8893d0e96 0x2a437986f50df2 0x168c289803103da 0xbbc46988c30006) (w 0x205a018c0071132 0x17ec09e80bf0172 0x2a4379890b127a 0x1b405d8031119a)))) (q (q (q (w 0x9c05e8ea48063 0x1c04985f5002a 0x2c6003880e80db 0x18e00380631179) (w 0x187c049808b00b1 0x1b4303801500c6 0x3bc45440318062 0x5405240318062)) (q (w 0xc202cc0071186 0x2ba031c81718c2 0x1a2031c063002a 0x8141f381f5026e) (w 0x141c011837d070e 0x154192809f0a2e 0x3140948b551256 0xf4c33280290066))) (q (q (w 0xc421d8291002a 0x4f400380930936 0x2aa4408402380c6 0x13845cb8059002a) (w 0x24c01884e50046 0x8c2708b97102e 0x8e018809309ca 0x6da018c34b06d1)) (q (w 0xd202cc8ad010a 0x318c0248439064a 0x1bcc0bb404980b6 0x12ec053892d167a) (w 0x84004405b85da 0x24b459e86990192 0x2609084bb00b6 0x7e2010c24700ed))))))) (q (q (q (q (q (q (w 0x8202dc58f0586 0x28146a54021831e 0x19e4032831f0e7e 0x49c0978f2f1e92) (w 0x19ea031c47d0906 0x13bc1cc844106de 0x1bec502897100ca 0x120c23e80630dee)) (q (w 0x18e093812f07f6 0x24b434c80470055 0xe2004c4bb0012 0x1652015c121163e) (w 0x1bf437586a3120a 0xe609087470e76 0x2be4023c23901c1 0xfcc3688f490582))) (q (q (w 0xb9401c84ef1e8a 0x48401b802b05d6 0x11c02f402b8906 0xac27384b71e92) (w 0xae09080370906 0x1cec01c82eb163d 0x8e4018403989d6 0x1c9c1fc8f490de6)) (q (w 0xe425b8121006e 0x11e01188e08063 0x301c79e80ad1a11 0x3c3401a405f8b06) (w 0xc6c1d484311046 0x3f201acc0700be 0x2382000c00100a2 0x14601187dd008a)))) (q (q (q (w 0x8403d80790015 0xbb4044400b883a 0x15413e8a2280bf 0x1560d38099012e) (w 0x39a032c2c51439 0x1bdc12e869d00e6 0x2394020829700b6 0x3a020c2c505da)) (q (w 0x3b3c03a400f800e 0x3cb44d7406d800e 0x1bec3a385ff0fae 0x1a843518aeb0e26) (w 0x343412288bd0d3e 0x369c587874501e6 0x1c03a807f0242 0x1c6d3807480e7))) (q (q (w 0x17c4331826c80ef 0x1ba03cc007002a 0x19c40d406f8046 0x23440f4806f00f7) (w 0x21601188e1002a 0x1f443de808f0425 0x2dc005805d0122 0x1c2fc841d0042)) (q (w 0x17c40b400b809a 0xc6c6274021919a 0x17a422580610e16 0x21cc2b085d50bae) (w 0x1d2c0f081e70f92 0x1bd447c890b120a 0x12ec6bd82ed0de6 0x16cc40b853d025a))))) (q (q (q (q (w 0xf1c01085f7069e 0x12600388c30092 0x78c6df8e350449 0x1be402d88f90ee2) (w 0x4b46bd82ed01e6 0x14f440b80230b06 0x230c02480910042 0x114003802f050a)) (q (w 0x1f4c02f87be8043 0xbc01087d9002a 0x2e042804d0016 0x397400f81010785) (w 0x1ac40c86110cbe 0x32e4579833905c6 0x1d409081e915de 0xc2010c0070be2))) (q (q (w 0x1fcc01580390076 0x8412288cf011a 0x1d40018c59002a 0x381459f4021800e) (w 0xfc28982e3095e 0x48407981e91972 0xc6003858300ea 0xc400886010721)) (q (w 0x6c28f880f0f4e 0x34c5654011800e 0xee00b85230063 0x1fc2008c0030021) (w 0x3294008828d0076 0xce4175806b1b5e 0x32e401f809d15e6 0xc0f48aef1c5a)))) (q (q (q (w 0x48468680f30c3e 0x54408800700ea 0x24042802100da 0x1c001800b00ea) (w 0x12bc01580388013 0x226c0468c290fd6 0x225444880750242 0x4600380151126)) (q (w 0x200400b81c70061 0x445508d0d007e 0x38b465c82eb05ca 0x225444c80151126) (w 0x21400180091122 0x1c00580750242 0x4611d82248013 0x15c73f85171e05))) (q (q (w 0x126c3d580c10c22 0x21a200bc0070cc2 0x24433089db0052 0x41c40b4021800e) (w 0x11402a87f9058a 0x11e423f80348057 0x1bd465189d10e96 0x198c3de80650de6)) (q (w 0x1f642c1801b0066 0xac3e887d5007a 0x4c01780510042 0xae003800b009a) (w 0xbe3fc82c5049d 0x26c02280551186 0x543e94031800e 0x8401580310fb2)))))) (q (q (q (q (q (w 0x2e005804d00a2 0x2032010cca7009d 0x5445881e900ce 0x260058009116e) (w 0x2cc1ab800d00d1 0x15ac0d6813703e2 0x5c0128095010e 0x126c00280c10c22)) (q (w 0x2384270803d0cc2 0x8c003801309ca 0x17c40d4005827a 0xf4c01489db11a2) (w 0x1400a802701de 0x2262002c0230026 0x14006c89d00f2 0x16004800b0046))) (q (q (w 0x1dc40168e350459 0x1bd437c824b0eb2 0x328c342847f090e 0x160c00d87f9058a) (w 0x238446988c3007a 0x24002800b027a 0x1fb200bc023000e 0x228401e80a10036)) (q (w 0x4c09e88ad0106 0x1ea009c023000e 0x9601188d103d2 0x543f9805f0fbd) (w 0x17c02088bc804f 0x42014c0070236 0x36fc71a81f9038e 0x2c42c180a10eb2)))) (q (q (q (w 0x2efc09080f30052 0x1a1437a86f90ee2 0xf400d8027058a 0x5c00a8013004a) (w 0x24005813d0006 0x240068023000a 0x43c65c40058046 0x34946b382ed119a)) (q (w 0x17e4040801f102e 0x2443ec88a9083a 0x1d740318c5a8013 0x2e1fd8b870086) (w 0x37dc5028f2b0cf1 0x4bc27887270e7e 0x361fd8063024e 0x2fc447c81e30449))) (q (q (w 0xbac01040118046 0x3419d80370022 0x2c1fd82b30582 0x11c23280088017) (w 0x1ba004c005116e 0x2400a856d0d2e 0x1c00283670122 0x22dc23280748013)) (q (w 0x1dc468400d800e 0x22e2008c0231176 0x1c03a889f037e 0x2c3400587f28027) (w 0x369c09088b1117a 0x99404680070aea 0x542b680110026 0xd9c0018009001a))))) (q (q (q (q (w 0x2a2004c007000a 0x2ac64687770dfa 0x1400488b707f6 0x169c6f6801c8017) (w 0x2cfc0e389110b4a 0x7a431b876d0096 0x1f4c2c18c8d0a26 0xfec00187d10faa)) (q (w 0x5402287cf000e 0x3600480050016 0x1fba008c00300e5 0x369c050889f0032) (w 0xc00888af1162 0x1c00a813d06ce 0x14004800d0016 0x2601180588007))) (q (q (w 0x22005c0070249 0x244005843b016a 0x1fe423c8ca28013 0x1f64454808b0102) (w 0xc00480ab0b06 0x43c000400b800a 0x1edc3948e1f00fa 0xc6c1578b390496)) (q (w 0x127402981a7001e 0xd9c03880990b06 0x1f6404d802f000e 0x14004800b0156) (w 0x28c40b40018006 0x6002800100fe 0x141b3807900dd 0x1c82004c0010006)))) (q (q (w 0x8c4cf84e51d4a 0x6405087fc8017 0x1e446388ad11a2 0x15b4005813d09ca) (w 0x22240038023002a 0xc002836700f2 0x1e01180090002 0x8c00a80790f19)) (q (w 0xc0008009000e 0x506ce 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h16 h20 h27 h28 h32 h44 h52 h56 h58 h59 h64 h79 h92 h106 h108 h120 h122 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u24 := (R u56 (R u32 (R u20 Z1200 20) 32) 56)
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2739529 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3962 u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1044 21),(R u56 Z2031 56),(R u92 Z3096 92)⟩,⟨⟨Z163,(R Z4097 u60 60),Z163,Z163⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2343,Z3333⟩,⟨(R u106 Z500 106),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2476,Z3632⟩,⟨Z701,Z1850,Z2753,Z3861⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3989,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1105 85),(R u121 (R u106 Z2100 106) 121),Z3178⟩,⟨⟨Z288,Z4125,Z288,Z288⟩,(R u85 Z1478 85),Z2370,Z3437⟩,⟨(R u27 Z522 27),(R Z1734 u42 42),(R (R Z2563 u52 52) u58 58),Z3668⟩,⟨(R Z748 u16 16),(R u101 Z1894 101),Z2806,Z3886⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4008,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1158 85),Z2188,Z3226⟩,⟨⟨Z402,Z4143,Z402,Z402⟩,(R u32 Z1514 32),Z2392,Z3512⟩,⟨(R (R Z586 u16 16) u28 28),Z1774,(R (R Z2615 u52 52) u59 59),Z3761⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1939 101),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3920⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4047 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u121 Z1271 121),(R u37 Z2281 37),Z3293⟩,⟨⟨Z460,(R Z4166 u60 60),Z460,Z460⟩,(R Z1550 u96 96),(R Z2432 u79 79),Z3572⟩,⟨Z625,Z1813,Z2646,Z3816⟩,⟨Z936,(R u101 Z1996 101),(R u121 Z2938 121),Z3941⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3969 u79 79),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1062 85),Z2048,(R u57 Z3111 57)⟩,⟨⟨Z178,Z4101,Z178,Z178⟩,(R (R u27 Z1367 27) u59 59),(R Z2351 u42 42),Z3341⟩,⟨(R u106 Z504 106),Z1659,(R Z2483 u108 108),Z3645⟩,⟨Z718,(R Z1865 u108 108),(R u56 Z2767 56),Z3874⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3993,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1109 85),(R u106 Z2148 106),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z298 u69 69),(R Z4130 u60 60),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1488 85),(R u106 Z2374 106),Z3454⟩,⟨(R u27 Z529 27),(R u106 Z1752 106),Z2568,Z3718⟩,⟨Z818,Z1905,(R u56 Z2814 56),Z3901⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4014,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1168 85),(R (R Z2195 u44 44) u59 59),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u1 Z411 1),Z4148,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1518,Z2399,Z3519⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1787,(R Z2620 u59 59),Z3775⟩,⟨(R u20 Z897 20),(R u37 Z1960 37),(R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64),Z3927⟩⟩,⟨⟨⟨Z139,Z4080,Z139,Z139⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2307 101),(R (R Z3314 u96 96) u120 120)⟩,⟨Z471,(R u32 Z1557 32),(R (R Z2456 u44 44) u64 64),Z3578⟩,⟨(R (R Z665 u69 69) u79 79),Z1822,Z2687,Z3825⟩,⟨(R u27 (R u20 Z945 20) 27),(R u101 Z2000 101),(R u121 Z2942 121),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3974 u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1068 85),(R Z2058 u120 120),(R u121 Z3132 121)⟩,⟨⟨(R Z188 u84 84),Z4106,(R Z188 u84 84),(R Z188 u84 84)⟩,(R (R u92 (R (R Z1445 u84 84) u91 91) 92) u96 96),Z2359,Z3397⟩,⟨Z513,(R u37 (R u1 Z1678 1) 37),Z2488,Z3654⟩,⟨Z722,(R Z1869 u108 108),Z2778,Z3878⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3999,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1129,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3200⟩,⟨⟨(R Z326 u5 5),Z4134,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u32 Z1501 32),Z2383,Z3465⟩,⟨Z542,(R u106 Z1756 106),Z2586,Z3724⟩,⟨Z830,(R u37 Z1912 37),Z2832,Z3909⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4037,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R (R Z1234 u84 84) u96 96) u120 120),(R Z2217 u108 108),Z3251⟩,⟨⟨(R u65 Z440 65),Z4153,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1533,Z2409,Z3525⟩,⟨(R u92 Z599 92),Z1798,Z2630,Z3782⟩,⟨Z903,(R u37 Z1971 37),(R u57 Z2925 57),Z3932⟩⟩,⟨⟨⟨(R u20 Z151 20),Z4086,(R u20 Z151 20),(R u20 Z151 20)⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2317 101),Z3318⟩,⟨(R Z484 u42 42),(R u32 Z1562 32),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3613⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1840 u44 44),(R u37 (R u21 Z2710 21) 37),Z3829⟩,⟨Z981,(R u56 Z2017 56),(R u121 Z3026 121),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3979 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1081 21),(R u57 Z2076 57),(R u121 Z3144 121)⟩,⟨⟨Z261,(R Z4111 u60 60),Z261,Z261⟩,(R u21 Z1452 21),(R u106 Z2366 106),Z3432⟩,⟨(R u27 Z518 27),(R u101 (R u65 Z1704 65) 101),Z2541,Z3661⟩,⟨Z740,(R u37 (R Z1888 u5 5) 37),Z2799,Z3882⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4003,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1143 21),(R (R (R u106 Z2169 106) u108 108) u122 122),(R Z3207 u122 122)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4139,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,Z1510,Z2388,Z3495⟩,⟨(R (R Z563 u79 79) u91 91),Z1765,(R Z2592 u122 122),Z3756⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1934 101),Z2852,Z3916⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4042,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u57 Z1245 57),(R Z2221 u108 108),Z3261⟩,⟨⟨(R u65 Z449 65),Z4159,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1545,Z2416,Z3566⟩,⟨Z618,Z1808,Z2642,Z3787⟩,⟨Z929,(R u101 Z1985 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3937 u60 60)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4090,(R u20 Z158 20),(R u20 Z158 20)⟩,(R u92 Z1326 92),Z2329,Z3325⟩,⟨(R u106 Z492 106),(R u27 Z1572 27),Z2469,Z3617⟩,⟨(R Z694 u16 16),(R (R Z1844 u44 44) u52 52),(R u101 (R u85 Z2736 85) 101),Z3833⟩,⟨(R (R (R (R u20 Z1011 20) u24 24) u28 28) u52 52),(R u56 Z2025 56),(R u121 Z3037 121),(R Z3958 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3964 u79 79),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 (R Z1059 u5 5) 21),Z2042,(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z172,(R Z4098 u60 60),Z172,Z172⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2344,Z3335⟩,⟨(R u106 Z501 106),(R (R u32 (R (R Z1630 u16 16) u24 24) 32) u64 64),Z2477,Z3635⟩,⟨Z707,Z1851,(R u56 Z2764 56),Z3866⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3990,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1106 85),(R u121 Z2102 121),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z291,Z4126,Z291,Z291⟩,(R u85 Z1481 85),Z2371,Z3439⟩,⟨(R u27 Z524 27),(R Z1737 u42 42),(R Z2564 u52 52),Z3670⟩,⟨(R Z749 u16 16),(R u101 Z1895 101),(R u56 Z2811 56),Z3895⟩⟩,⟨⟨⟨Z87,(R Z4011 u60 60),Z87,Z87⟩,(R u85 Z1159 85),(R (R Z2191 u44 44) u59 59),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z404,(R Z4145 u60 60),Z404,Z404⟩,(R u32 Z1515 32),Z2394,Z3514⟩,⟨(R (R Z587 u16 16) u44 44),Z1775,(R (R Z2616 u52 52) u59 59),Z3762⟩,⟨Z883,(R u101 Z1940 101),(R (R u56 (R (R Z2881 u24 24) u52 52) 56) u64 64),Z3921⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4048,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1282 u91 91),(R u37 Z2285 37),Z3296⟩,⟨⟨Z462,Z4167,Z462,Z462⟩,Z1553,(R Z2434 u79 79),Z3574⟩,⟨(R Z642 u5 5),Z1814,Z2675,Z3817⟩,⟨(R u27 (R u20 Z941 20) 27),(R u101 Z1997 101),(R u121 Z2939 121),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3971 u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1064 85),Z2050,(R u57 Z3112 57)⟩,⟨⟨Z180,Z4102,Z180,Z180⟩,(R u92 Z1436 92),(R Z2354 u42 42),Z3359⟩,⟨(R u106 Z505 106),(R u37 (R u1 Z1666 1) 37),(R Z2484 u108 108),Z3651⟩,⟨Z719,(R Z1866 u108 108),(R u56 Z2768 56),Z3875⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3994,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1111 85),(R u106 Z2150 106),Z3186⟩,⟨⟨Z300,Z4131,Z300,Z300⟩,(R u85 Z1490 85),Z2375,Z3456⟩,⟨Z530,(R u106 Z1753 106),Z2577,Z3719⟩,⟨Z821,(R u37 Z1907 37),(R u56 Z2815 56),Z3904⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4015,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1170 85),(R Z2196 u59 59),Z3239⟩,⟨⟨Z429,Z4149,Z429,Z429⟩,Z1519,Z2400,Z3521⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1788,Z2621,Z3776⟩,⟨(R u20 Z898 20),(R u37 Z1961 37),(R (R u56 (R (R Z2885 u24 24) u52 52) 56) u64 64),Z3928⟩⟩,⟨⟨⟨Z141,Z4083,Z141,Z141⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2310 101),(R (R Z3315 u96 96) u120 120)⟩,⟨Z473,(R u32 (R u27 Z1558 27) 32),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3579⟩,⟨(R (R Z666 u69 69) u79 79),Z1825,(R (R Z2695 u84 84) u120 120),Z3826⟩,⟨(R u20 Z946 20),Z2009,(R u121 Z2943 121),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3975 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1069 85),(R Z2060 u120 120),(R u121 Z3137 121)⟩,⟨⟨(R Z190 u84 84),Z4107,(R Z190 u84 84),(R Z190 u84 84)⟩,(R (R u92 (R Z1446 u84 84) 92) u96 96),(R u106 Z2361 106),Z3408⟩,⟨(R u27 Z515 27),(R u101 (R u65 Z1692 65) 101),(R u57 Z2490 57),Z3656⟩,⟨Z723,(R Z1870 u108 108),Z2796,Z3879⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4000,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1140 21),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3204⟩,⟨⟨Z332,Z4135,Z332,Z332⟩,(R u32 Z1503 32),Z2385,Z3467⟩,⟨Z547,Z1757,(R Z2588 u122 122),Z3733⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1913 37),Z2849,Z3910⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4038,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1235,(R Z2218 u108 108),Z3258⟩,⟨⟨(R u65 Z441 65),(R Z4156 u60 60),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1536,Z2411,Z3540⟩,⟨(R u92 Z603 92),Z1799,Z2636,Z3783⟩,⟨Z908,(R u37 Z1972 37),(R u57 Z2926 57),Z3933⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4087,(R u20 Z155 20),(R u20 Z155 20)⟩,(R u92 Z1315 92),(R u101 Z2320 101),Z3321⟩,⟨Z486,(R u32 Z1563 32),Z2463,Z3614⟩,⟨Z671,(R Z1841 u52 52),(R u37 (R u21 Z2716 21) 37),Z3830⟩,⟨(R (R Z983 u84 84) u91 91),(R u56 Z2019 56),(R u121 Z3027 121),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3980 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1083 21),(R u57 Z2080 57),(R u121 Z3150 121)⟩,⟨⟨Z262,Z4112,Z262,Z262⟩,(R u21 Z1462 21),(R u106 Z2367 106),Z3433⟩,⟨Z519,Z1712,Z2551,Z3663⟩,⟨Z742,(R u101 Z1889 101),(R Z2800 u120 120),Z3883⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4004,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1144 21),Z2170,(R Z3209 u122 122)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4140,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,(R u32 Z1511 32),Z2389,Z3508⟩,⟨(R (R Z564 u79 79) u91 91),Z1770,(R Z2593 u122 122),Z3758⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1936 101),(R Z2854 u120 120),Z3917⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4043,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u57 (R u27 Z1248 27) 57),Z2222,Z3262⟩,⟨⟨(R u65 Z450 65),Z4160,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1546,Z2420,Z3568⟩,⟨Z619,Z1809,Z2643,Z3789⟩,⟨(R Z930 u84 84),(R u101 Z1986 101),(R u121 Z2935 121),Z3938⟩⟩,⟨⟨⟨Z159,Z4091,Z159,Z159⟩,(R u92 Z1328 92),Z2332,Z3327⟩,⟨(R u106 Z495 106),(R (R (R Z1600 u79 79) u91 91) u96 96),Z2470,Z3618⟩,⟨(R Z695 u16 16),Z1845,(R u101 (R u85 Z2742 85) 101),Z3835⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),(R u56 Z2028 56),(R u121 Z3039 121),Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3967 u79 79),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1060 85),Z2044,Z3105⟩,⟨⟨Z174,Z4099,Z174,Z174⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2345,Z3337⟩,⟨Z502,(R (R u32 (R (R (R Z1631 u16 16) u24 24) u28 28) 32) u64 64),Z2481,Z3639⟩,⟨Z709,Z1857,(R u56 Z2765 56),Z3868⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3991,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1107 85),(R u121 Z2106 121),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z295 u69 69),Z4127,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1484 85),(R u106 Z2372 106),Z3446⟩,⟨Z525,(R u106 Z1749 106),(R (R Z2565 u52 52) u58 58),Z3680⟩,⟨Z814,(R u101 Z1898 101),(R u56 Z2812 56),Z3896⟩⟩,⟨⟨⟨Z88,(R Z4012 u60 60),Z88,Z88⟩,(R u85 Z1166 85),(R (R Z2193 u44 44) u59 59),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z405,Z4146,Z405,Z405⟩,(R u32 Z1516 32),Z2395,Z3515⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1782,(R (R Z2618 u52 52) u59 59),Z3763⟩,⟨(R u20 Z894 20),(R u101 Z1941 101),(R u56 (R (R Z2882 u24 24) u52 52) 56),Z3923⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4049,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1288,Z2299,Z3302⟩,⟨Z465,(R u32 (R u27 Z1554 27) 32),Z2435,Z3575⟩,⟨(R Z643 u5 5),Z1817,Z2676,Z3820⟩,⟨(R u20 Z943 20),(R u101 Z1998 101),(R u121 Z2940 121),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3972 u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1065 85),Z2052,(R u57 Z3117 57)⟩,⟨⟨Z182,Z4104,Z182,Z182⟩,(R (R u92 (R (R Z1441 u84 84) u91 91) 92) u96 96),(R u106 Z2356 106),Z3372⟩,⟨Z506,(R u37 (R u1 Z1672 1) 37),(R Z2486 u108 108),Z3652⟩,⟨Z720,Z1867,Z2770,Z3876⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3997,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1112 85),(R u106 Z2152 106),Z3187⟩,⟨⟨Z320,Z4132,Z320,Z320⟩,(R u85 Z1493 85),Z2379,Z3458⟩,⟨(R u27 Z531 27),Z1754,Z2579,Z3721⟩,⟨(R (R Z824 u79 79) u96 96),(R u37 Z1910 37),Z2823,Z3906⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4016,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R (R Z1230 u84 84) u96 96) u120 120),Z2214,Z3242⟩,⟨⟨(R u65 Z434 65),(R Z4151 u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1520,Z2401,Z3522⟩,⟨(R u92 Z594 92),Z1796,Z2623,Z3778⟩,⟨(R u20 Z899 20),(R u37 Z1962 37),(R u57 Z2923 57),Z3930⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4084,(R u20 Z149 20),(R u20 Z149 20)⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2311 101),(R (R Z3316 u96 96) u120 120)⟩,⟨Z476,(R u32 (R u27 Z1559 27) 32),(R (R Z2459 u16 16) u64 64),Z3589⟩,⟨(R (R Z668 u69 69) u79 79),Z1831,(R (R Z2696 u84 84) u120 120),Z3827⟩,⟨(R u27 Z954 27),Z2011,(R u121 Z2944 121),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3976 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1073 85),(R Z2061 u120 120),(R u121 Z3138 121)⟩,⟨⟨(R Z191 u84 84),Z4108,(R Z191 u84 84),(R Z191 u84 84)⟩,Z1447,(R u106 Z2362 106),Z3412⟩,⟨Z516,(R u101 (R u65 Z1698 65) 101),(R u121 Z2516 121),Z3658⟩,⟨Z735,(R u37 Z1878 37),Z2797,Z3880⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4001,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1141 21),(R (R (R u106 Z2167 106) u108 108) u122 122),(R Z3205 u122 122)⟩,⟨⟨Z333,Z4136,Z333,Z333⟩,(R u32 Z1504 32),Z2386,Z3488⟩,⟨(R (R Z559 u79 79) u91 91),(R u106 Z1758 106),(R Z2589 u122 122),Z3742⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1932 101),Z2850,Z3911⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4040,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u57 (R u27 Z1239 27) 57),(R Z2219 u108 108),Z3259⟩,⟨⟨(R u65 Z443 65),(R Z4157 u60 60),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1543,Z2413,Z3563⟩,⟨(R u92 Z605 92),Z1800,Z2639,Z3784⟩,⟨Z927,(R u37 Z1974 37),(R u57 Z2927 57),Z3934⟩⟩,⟨⟨⟨Z156,Z4088,Z156,Z156⟩,(R u92 Z1316 92),(R u101 Z2322 101),Z3322⟩,⟨Z488,(R u27 Z1566 27),Z2464,Z3615⟩,⟨Z678,(R (R Z1842 u44 44) u52 52),(R u37 (R u21 Z2719 21) 37),Z3831⟩,⟨(R (R Z984 u84 84) u91 91),Z2022,(R u121 Z3028 121),Z3955⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3983,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1085 21),(R u121 (R u106 Z2093 106) 121),Z3155⟩,⟨⟨(R Z272 u5 5),Z4113,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1470,(R u106 Z2368 106),Z3434⟩,⟨(R u27 Z520 27),Z1724,Z2560,Z3665⟩,⟨(R Z745 u16 16),(R u101 Z1890 101),(R Z2802 u120 120),Z3884⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4006,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1154 u24 24),Z2181,(R Z3210 u122 122)⟩,⟨⟨Z400,Z4141,Z400,Z400⟩,(R u32 Z1512 32),Z2390,Z3509⟩,⟨Z565,Z1771,Z2594,Z3759⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1937 101),(R Z2855 u120 120),Z3918⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4044,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u57 (R u27 Z1251 27) 57),Z2276,Z3263⟩,⟨⟨Z455,Z4161,Z455,Z455⟩,(R Z1547 u96 96),Z2425,Z3569⟩,⟨Z621,Z1810,Z2644,Z3791⟩,⟨(R Z932 u84 84),(R u101 Z1987 101),(R u121 Z2936 121),Z3939⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4092,(R u20 Z160 20),(R u20 Z160 20)⟩,(R Z1339 u122 122),Z2333,Z3328⟩,⟨Z496,(R u32 (R (R (R Z1627 u16 16) u24 24) u28 28) 32),Z2471,Z3619⟩,⟨(R Z697 u16 16),Z1847,(R u101 (R u85 Z2745 85) 101),Z3840⟩,⟨(R (R (R (R u20 Z1014 20) u24 24) u28 28) u52 52),Z2029,(R u92 Z3085 92),Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3968 u79 79),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1061 85),Z2046,(R u57 Z3106 57)⟩,⟨⟨Z176,Z4100,Z176,Z176⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2349,Z3339⟩,⟨(R u106 Z503 106),(R (R u32 (R (R (R Z1632 u16 16) u24 24) u28 28) 32) u64 64),(R Z2482 u108 108),Z3641⟩,⟨Z715,Z1860,(R u56 Z2766 56),Z3873⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3992,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1108 85),(R u121 Z2109 121),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R Z296 u69 69),Z4128,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1487 85),(R u106 Z2373 106),Z3447⟩,⟨(R u27 Z528 27),Z1750,(R (R Z2567 u52 52) u58 58),Z3716⟩,⟨Z816,(R u101 (R Z1904 u69 69) 101),(R u56 Z2813 56),(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4013,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1167 85),(R (R Z2194 u44 44) u59 59),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4147,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1517,Z2398,Z3517⟩,⟨(R (R Z589 u28 28) u44 44),Z1785,(R (R Z2619 u52 52) u59 59),Z3764⟩,⟨(R u20 Z896 20),Z1958,(R (R u56 (R Z2883 u24 24) 56) u64 64),Z3926⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4079,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1305,(R u101 Z2304 101),(R (R Z3312 u96 96) u120 120)⟩,⟨Z470,(R u32 Z1556 32),Z2437,Z3577⟩,⟨Z651,Z1818,Z2681,Z3823⟩,⟨(R u27 (R u20 Z944 20) 27),(R u101 Z1999 101),(R u121 Z2941 121),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3973 u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1066 85),Z2055,(R u57 Z3118 57)⟩,⟨⟨Z185,Z4105,Z185,Z185⟩,(R (R u92 (R (R Z1442 u84 84) u91 91) 92) u96 96),Z2358,Z3384⟩,⟨Z512,(R u37 (R u1 Z1677 1) 37),(R Z2487 u108 108),Z3653⟩,⟨Z721,(R Z1868 u108 108),Z2771,Z3877⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3998,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1128,(R u106 Z2161 106),Z3198⟩,⟨⟨(R Z323 u5 5),Z4133,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1500,Z2382,Z3460⟩,⟨(R u27 Z532 27),(R u106 Z1755 106),Z2583,Z3722⟩,⟨(R (R Z826 u79 79) u96 96),(R u37 Z1911 37),Z2824,Z3908⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4036,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R (R Z1233 u84 84) u96 96) u120 120),Z2215,Z3245⟩,⟨⟨(R u65 Z437 65),Z4152,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1532,Z2402,Z3524⟩,⟨(R u92 Z597 92),Z1797,Z2626,Z3780⟩,⟨Z901,(R u37 Z1969 37),(R u57 Z2924 57),Z3931⟩⟩,⟨⟨⟨Z150,Z4085,Z150,Z150⟩,(R Z1313 u58 58),(R u101 Z2316 101),Z3317⟩,⟨(R Z481 u42 42),(R u32 (R u27 Z1560 27) 32),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3591⟩,⟨(R Z669 u69 69),(R (R Z1839 u44 44) u52 52),Z2700,Z3828⟩,⟨(R u27 Z956 27),Z2016,(R (R u121 Z2945 121) u122 122),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3978 u60 60) u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2064,(R u121 Z3143 121)⟩,⟨⟨Z247,Z4109,Z247,Z247⟩,(R u21 Z1449 21),Z2365,Z3417⟩,⟨Z517,(R u101 (R u65 Z1703 65) 101),Z2537,Z3660⟩,⟨Z737,(R u37 Z1882 37),Z2798,Z3881⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4002,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1142 21),(R (R u106 Z2168 106) u122 122),(R Z3206 u122 122)⟩,⟨⟨Z336,(R Z4138 u60 60),Z336,Z336⟩,Z1507,Z2387,Z3491⟩,⟨(R (R Z561 u79 79) u91 91),Z1761,(R Z2591 u122 122),Z3746⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1933 101),Z2851,(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4041,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u57 Z1242 57),(R Z2220 u108 108),Z3260⟩,⟨⟨(R u65 Z446 65),Z4158,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1544,Z2414,Z3564⟩,⟨(R Z613 u108 108),Z1801,Z2641,Z3786⟩,⟨Z928,Z1983,(R u57 Z2928 57),Z3935⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4089,(R u20 Z157 20),(R u20 Z157 20)⟩,(R u92 Z1317 92),Z2325,Z3323⟩,⟨(R u106 Z489 106),(R u27 Z1571 27),Z2465,Z3616⟩,⟨Z690,(R (R Z1843 u44 44) u52 52),(R u37 (R u21 Z2720 21) 37),Z3832⟩,⟨(R u20 Z992 20),(R u56 Z2023 56),(R u121 Z3036 121),Z3956⟩⟩⟩,⟨⟨⟨⟨Z35,Z3984,Z35,Z35⟩,(R u85 Z1103 85),(R u121 (R u106 Z2096 106) 121),Z3158⟩,⟨⟨Z284,Z4124,Z284,Z284⟩,(R u85 Z1475 85),Z2369,Z3436⟩,⟨Z521,Z1728,(R (R Z2562 u52 52) u58 58),Z3666⟩,⟨(R Z747 u16 16),(R u101 Z1891 101),(R Z2803 u120 120),Z3885⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4007,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1156 85),Z2185,Z3211⟩,⟨⟨Z401,Z4142,Z401,Z401⟩,(R u32 Z1513 32),Z2391,Z3510⟩,⟨Z567,Z1773,Z2613,Z3760⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1938 101),(R Z2856 u120 120),(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4045,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u121 Z1268 121),(R u37 Z2278 37),Z3291⟩,⟨⟨Z459,(R Z4165 u60 60),Z459,Z459⟩,(R Z1548 u96 96),(R Z2430 u79 79),Z3570⟩,⟨Z622,Z1811,Z2645,Z3792⟩,⟨(R Z933 u84 84),(R u101 Z1995 101),(R u121 Z2937 121),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4093,(R u20 Z161 20),(R u20 Z161 20)⟩,(R u27 Z1358 27),Z2339,Z3331⟩,⟨(R u106 Z498 106),(R (R u32 (R (R Z1628 u24 24) u28 28) 32) u64 64),Z2475,Z3620⟩,⟨Z698,Z1848,(R u101 (R u85 Z2746 85) 101),Z3854⟩,⟨(R (R (R (R u20 Z1015 20) u24 24) u28 28) u52 52),(R u56 Z2030 56),(R u92 Z3087 92),(R Z3961 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
