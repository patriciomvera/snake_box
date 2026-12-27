import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2739455 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117657408552976) (lf 57349) (lf 57349)) (lf 1333091880732508196) (lf 7315529805) (lf 62129856946257)) (node (node (lf 84122371432581) (lf 1925155) (lf 84122371432581) (lf 84122371432581)) (lf 7583703087) (lf 5839151123) (lf 14093884496544365527102)) (node (node (lf 10256777027746147745798) (lf 16912449603) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 12416622745) (lf 53332690001999) (lf 3457321)) (node (lf 999903581216882830) (lf 1614019) (lf 15503777959) (lf 3375457))) (node (node (node (lf 2483101701) (lf 109961363914776) (lf 2483101701) (lf 2483101701)) (lf 10994736881380318609442) (lf 6376005711) (lf 1007699)) (node (node (lf 95118293049477) (lf 125355600674856) (lf 95118293049477) (lf 95118293049477)) (lf 3691421747) (lf 1540282755446358086) (lf 1157564759124345056)) (node (node (lf 118209782145159) (lf 14362173526) (lf 118209782145159) (lf 118209782145159)) (lf 4094124085) (lf 140202699612375) (lf 3522869)) (node (lf 1466531) (lf 1630279) (lf 909419) (lf 3457383))) (node (node (node (lf 1543626759) (lf 13087506460) (lf 1543626759) (lf 1543626759)) (lf 90673421238059478307602444) (lf 16040714383) (lf 8523849851)) (node (node (lf 114908697059465) (lf 15772057652) (lf 114908697059465) (lf 114908697059465)) (lf 1387137825643986964) (lf 16846135515) (lf 3383707)) (node (node (lf 12550643867) (lf 138553766936676) (lf 12550643867) (lf 12550643867)) (lf 139100905971885) (lf 1153045214564942032) (lf 3547567)) (node (lf 99517413499013) (lf 127008023044231) (lf 110016824881924623630434348) (lf 3391859))) (node (node (node (lf 40133852209159) (lf 12215148598) (lf 40133852209159) (lf 40133852209159)) (lf 7449600047) (lf 114912858284177) (lf 1711436586065559612)) (node (node (lf 29138736029715) (lf 13422362691) (lf 29138736029715) (lf 29138736029715)) (lf 101717107859607) (lf 14832853149) (lf 3408153)) (node (lf 120958896808076) (lf 17114325179) (lf 15906676933) (lf 3260747)) (node (lf 88859811084653856798556166) (lf 14027399365) (lf 69826438291535) (lf 3383707)))) (node (node (node (node (lf 1106053) (lf 15771762704) (lf 1106053) (lf 1106053)) (lf 1333091880732491784) (lf 14027432133) (lf 1657386792662171696)) (node (node (lf 110511187370117) (lf 16107462768) (lf 110511187370117) (lf 110511187370117)) (lf 3288670225) (lf 1728659) (lf 1153061708313116862)) (node (node (lf 10268893319) (lf 117661166649416) (lf 10268893319) (lf 10268893319)) (lf 4094124083) (lf 69825364418639) (lf 3195179)) (node (lf 794653) (lf 1613893) (lf 1892553) (lf 3514795))) (node (node (node (lf 4630814725) (lf 126454038577176) (lf 4630814725) (lf 4630814725)) (lf 1433763) (lf 7449862223) (lf 679987)) (node (node (lf 1216014783430647814) (lf 131952670539816) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 3691405331) (lf 12617996332616565440534) (lf 3227907)) (node (node (lf 1677910025) (lf 139652339056726) (lf 1677910025) (lf 1677910025)) (lf 4094074909) (lf 14967038159) (lf 3473719)) (node (lf 55528357437477) (lf 47833655336967) (lf 1958123) (lf 3309933))) (node (node (node (lf 9597689991) (lf 125354795368476) (lf 9597689991) (lf 9597689991)) (lf 12684992677) (lf 62127843434569) (lf 8523833403)) (node (node (lf 936828446616682632) (lf 12214362166) (lf 936828446616682632) (lf 936828446616682632)) (lf 103366442524850) (lf 9224371956933029675162) (lf 3178765)) (node (node (lf 981886983818403986) (lf 131956831289446) (lf 981886983818403986) (lf 981886983818403986)) (lf 1135011022429913260) (lf 140752589668560) (lf 3342661)) (node (lf 8412490009117514285188) (lf 8486466157489704943750) (lf 139104396091565) (lf 3539315))) (node (node (node (lf 40134925950981) (lf 1597603) (lf 40134925950981) (lf 40134925950981)) (lf 11879702671) (lf 123709085556937) (lf 141304224522429)) (node (node (lf 29139004465157) (lf 15033172035) (lf 29139004465157) (lf 29139004465157)) (lf 855785096552530070) (lf 15101304989) (lf 3293467)) (node (lf 12819062927) (lf 17114325167) (lf 1062975421309026468) (lf 3178833)) (node (lf 127005875314855) (lf 876635) (lf 110621361574202983892762670) (lf 3506559)))) (node (node (node (node (lf 1204359) (lf 85772107743256) (lf 1204359) (lf 1204359)) (lf 11342749833) (lf 15906480325) (lf 132507192107217)) (node (node (lf 7379454313395251101828) (lf 17046986878) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 91882494582086001678942224) (lf 14765670596) (lf 141304359002337)) (node (node (lf 118207768879239) (lf 13422649416) (lf 118207768879239) (lf 118207768879239)) (lf 12685107355) (lf 140202833862875) (lf 3326251)) (node (lf 1297089471120080912) (lf 11953832472922519257092) (lf 1876169) (lf 3391845))) (node (node (node (lf 11074117765) (lf 138548666662936) (lf 11074117765) (lf 11074117765)) (lf 1053944579064430754) (lf 14966989007) (lf 2056371)) (node (node (lf 13892722831) (lf 12080144436) (lf 13892722831) (lf 13892722831)) (lf 12550856883) (lf 118211594469526) (lf 3318163)) (node (node (lf 10268885128) (lf 15772418144) (lf 10268885128) (lf 10268885128)) (lf 33538661785629) (lf 1843297) (lf 3277117)) (node (lf 55528894341157) (lf 98530627489893313900199942) (lf 68727060930661) (lf 3375473))) (node (node (node (lf 11208351879) (lf 131951865233436) (lf 11208351879) (lf 11208351879)) (lf 15906349229) (lf 62128917192781) (lf 16980598971)) (node (node (lf 936845489248239752) (lf 123157516910646) (lf 936845489248239752) (lf 936845489248239752)) (lf 1499191) (lf 68725987057741) (lf 3358995)) (node (node (lf 103914386186381) (lf 16108052592) (lf 103914386186381) (lf 103914386186381)) (lf 8523341883) (lf 106993846205060452603936802) (lf 3408201)) (node (lf 30239724216359) (lf 44535120453641) (lf 130307497500845) (lf 3219847))) (node (node (node (lf 40134926082057) (lf 14362632278) (lf 40134926082057) (lf 40134926082057)) (lf 16040452263) (lf 132505178579089) (lf 1139548160517701820)) (node (node (lf 30238247673875) (lf 15435874371) (lf 30238247673875) (lf 30238247673875)) (lf 101717107974313) (lf 16980353229) (lf 3227941)) (node (lf 14966513807) (lf 516145) (lf 1612349146651181094) (lf 3424599)) (node (lf 6715398561535624495238) (lf 1925325) (lf 132507191861423) (lf 9663963152)))) (node (node (node (node (lf 1597587) (lf 98966247473176) (lf 1597587) (lf 1597587)) (lf 385069) (lf 15906480269) (lf 17248952497)) (node (node (lf 86321394720901) (lf 13087604776) (lf 86321394720901) (lf 86321394720901)) (lf 132503030833297) (lf 1802436) (lf 17249050865)) (node (node (lf 118209782145171) (lf 139651399532616) (lf 118209782145171) (lf 118209782145171)) (lf 12550824091) (lf 15101321431) (lf 3375413)) (node (lf 417827) (lf 15369609413) (lf 1646761) (lf 3539301))) (node (node (node (lf 1105927) (lf 92369446043676) (lf 1105927) (lf 1105927)) (lf 7315267629) (lf 16040714439) (lf 137454121795762)) (node (node (lf 13892968591) (lf 123157382692916) (lf 13892968591) (lf 13892968591)) (lf 1482805) (lf 6376104027) (lf 3449251)) (node (node (lf 12349284488) (lf 126459138850916) (lf 12349284488) (lf 12349284488)) (lf 103916399665309) (lf 123710025212113) (lf 3408193)) (node (lf 99517413531813) (lf 118210990497927) (lf 68727060930605) (lf 3482023))) (node (node (node (lf 13356032135) (lf 11275624488) (lf 13356032135) (lf 13356032135)) (lf 4228259887) (lf 62128917192721) (lf 2072701)) (node (node (lf 10403111059) (lf 15772074038) (lf 10403111059) (lf 10403111059)) (lf 1396146124410372118) (lf 15101305051) (lf 3211543)) (node (node (lf 103364630364300) (lf 17047576702) (lf 103364630364300) (lf 103364630364300)) (lf 69823216705591) (lf 1603340847750594628) (lf 3539273)) (node (lf 56627600613383) (lf 1477220814650114056) (lf 62129856897103) (lf 3441021))) (node (node (node (lf 92918464454791) (lf 15302156388) (lf 92918464454791) (lf 92918464454791)) (lf 8781505959783715618958) (lf 8855446076609906966728) (lf 1720444884832075870)) (node (node (lf 47832447000599) (lf 1597547) (lf 47832447000599) (lf 47832447000599)) (lf 12416639145) (lf 9298167940976811278492) (lf 3309863)) (node (lf 122056126677134) (lf 565315) (lf 13208364209366475784230) (lf 3178845)) (node (lf 26940786663461) (lf 1053962173398220994) (lf 140203773255855) (lf 100065222246416))))) (node (node (node (node (node (lf 155653) (lf 123154966773776) (lf 155653) (lf 155653)) (lf 10920688686960707141640) (lf 6241755205) (lf 62129856946225)) (node (node (lf 92918464454789) (lf 1335403) (lf 92918464454789) (lf 92918464454789)) (lf 3288703017) (lf 6107586579) (lf 1153061709118554334)) (node (node (lf 10268893331) (lf 16913031292) (lf 10268893331) (lf 10268893331)) (lf 12416524441) (lf 69825498701911) (lf 3506473)) (node (lf 237593) (lf 1630403) (lf 1071983720075411622) (lf 3408225))) (node (node (node (lf 4630585349) (lf 117657945423896) (lf 4630585349) (lf 4630585349)) (lf 1433773) (lf 6375989319) (lf 1007667)) (node (node (lf 112710479093893) (lf 126455112319016) (lf 112710479093893) (lf 112710479093893)) (lf 3959857203) (lf 1540282755446358038) (lf 3162371)) (node (node (lf 7896026202252887867526) (lf 15772336214) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 8389107771) (lf 14967070935) (lf 3359031)) (node (lf 1859747) (lf 47834058006599) (lf 876643) (lf 3506535))) (node (node (node (lf 2617434119) (lf 109961632350236) (lf 2617434119) (lf 2617434119)) (lf 11879686309) (lf 8781650092566125265038) (lf 8389615707)) (node (node (lf 97316510998665) (lf 131953475846196) (lf 97316510998665) (lf 97316510998665)) (lf 1387141674136010772) (lf 14832853147) (lf 3211529)) (node (node (lf 14698127515) (lf 139653278580836) (lf 14698127515) (lf 14698127515)) (lf 139100905971869) (lf 123709958095056) (lf 3178821)) (node (lf 125906229502117) (lf 8486466157489772093634) (lf 110016824868412175078228012) (lf 3424627))) (node (node (node (lf 40134925950983) (lf 548899) (lf 40134925950983) (lf 40134925950983)) (lf 91277957943850287122137102) (lf 132506252353743) (lf 1711436585126035516)) (node (node (lf 29139004465171) (lf 13423370312) (lf 29139004465171) (lf 29139004465171)) (lf 105015642841255) (lf 139103053766813) (lf 3473689)) (node (lf 10403111055) (lf 12819292335) (lf 15906676901) (lf 3293515)) (node (lf 88859811120685952352403462) (lf 13490495625) (lf 69826438291503) (lf 3408255)))) (node (node (node (node (lf 1204357) (lf 131951059927056) (lf 1204357) (lf 1204357)) (lf 97318121824393) (lf 14832771277) (lf 1657386792661942320)) (node (node (lf 92919001391241) (lf 16912449571) (lf 92919001391241) (lf 92919001391241)) (lf 7583703081) (lf 14698602707) (lf 1148555359906676926)) (node (node (lf 12282175639) (lf 123158724870216) (lf 12282175639) (lf 12282175639)) (lf 94905178124558541550665754) (lf 12913153249393756520526) (lf 3244331)) (node (lf 204817) (lf 55530505183301) (lf 1892521) (lf 3539297))) (node (node (node (lf 9463472261) (lf 10201423896) (lf 9463472261) (lf 9463472261)) (lf 1532079) (lf 7449731087) (lf 1666398938913718322)) (node (node (lf 9731956871) (lf 138549740404776) (lf 9731956871) (lf 9731956871)) (lf 12282405043) (lf 118211661586583) (lf 3252619)) (node (node (lf 1677893641) (lf 125359358771296) (lf 1677893641) (lf 1677893641)) (lf 8389107765) (lf 17114587351) (lf 3506487)) (node (lf 29139809902597) (lf 56629748359175) (lf 1925347) (lf 3211631))) (node (node (node (lf 10134560903) (lf 126454307012636) (lf 10134560903) (lf 10134560903)) (lf 11611185293) (lf 62128917192783) (lf 8255135803)) (node (node (lf 7674638247921714299016) (lf 13087719478) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 101167217918116) (lf 1810525) (lf 3211535)) (node (node (lf 1286173) (lf 138553901154406) (lf 1286173) (lf 1286173)) (lf 1135011022429847708) (lf 140752589652176) (lf 3211591)) (node (lf 8412526037914533249156) (lf 1646665) (lf 132507057627309) (lf 3252619))) (node (node (node (lf 22541666230281) (lf 13422362659) (lf 22541666230281) (lf 22541666230281)) (lf 16040468655) (lf 114912724066449) (lf 1153060609606910172)) (node (node (lf 10182728842672787832836) (lf 15033983072) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 828762948696850582) (lf 139103322218701) (lf 3211553)) (node (lf 14966546575) (lf 1144019321196298414) (lf 1892455) (lf 3211601)) (node (lf 127005875364007) (lf 12175328519692063703106) (lf 140203907735783) (lf 3539327)))) (node (node (node (node (lf 1335431) (lf 10200834072) (lf 1335431) (lf 1335431)) (lf 12416589993) (lf 13758931085) (lf 141303419363537)) (node (node (lf 7379454317793297612932) (lf 98967321215016) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 97318524493969) (lf 1802450) (lf 17249067249)) (node (node (lf 118209782161559) (lf 15772221512) (lf 118209782161559) (lf 118209782161559)) (lf 16845873339) (lf 15101321435) (lf 3522861)) (node (lf 1335331) (lf 11953940561512599404548) (lf 1876137) (lf 3424613))) (node (node (node (lf 13221601413) (lf 139648178307096) (lf 13221601413) (lf 13221601413)) (lf 1417261) (lf 16040730831) (lf 1859795)) (node (node (lf 113811198713999) (lf 13087703092) (lf 113811198713999) (lf 113811198713999)) (lf 12282388627) (lf 122060220711062) (lf 3326211)) (node (node (lf 12349284502) (lf 131956428636256) (lf 12349284502) (lf 12349284502)) (lf 68723570810925) (lf 53332690051153) (lf 3309885)) (node (lf 55528894275589) (lf 118211393167559) (lf 62129722662989) (lf 3408241))) (node (node (node (lf 13355835527) (lf 138548935098396) (lf 13355835527) (lf 13355835527)) (lf 15906218125) (lf 62128917192777) (lf 17114816731)) (node (node (lf 1543675923) (lf 125356540198966) (lf 1543675923) (lf 1543675923)) (lf 34638307581975) (lf 68725987057693) (lf 3178773)) (node (node (lf 121506572230797) (lf 16912449643) (lf 121506572230797) (lf 121506572230797)) (lf 4228309039) (lf 8634112179769926238370) (lf 3424585)) (node (lf 56628003282983) (lf 44535120437257) (lf 8855504637150434525356) (lf 3375485))) (node (node (node (lf 79790579942186610048679940) (lf 15033172003) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12819226767) (lf 132506252353737) (lf 1153060608667254972)) (node (node (lf 47830433718291) (lf 15436636262) (lf 47830433718291) (lf 47830433718291)) (lf 101717107974297) (lf 14832738461) (lf 3309861)) (node (lf 14966841495) (lf 499761) (lf 13208364209366475784230) (lf 3473751)) (node (lf 8486322024707362447522) (lf 1695939) (lf 140203773452495) (lf 10939924496)))) (node (node (node (node (lf 873787397950718084) (lf 100065759117336) (lf 873787397950718084) (lf 873787397950718084)) (lf 368675) (lf 8707854109071898083468) (lf 16174948529)) (node (node (lf 95117487743109) (lf 109962437656616) (lf 95117487743109) (lf 95117487743109)) (lf 797232803100295312) (lf 1761367) (lf 17249050849)) (node (node (lf 12282159239) (lf 123159664394326) (lf 12282159239) (lf 12282159239)) (lf 16845856923) (lf 140202833862863) (lf 3391797)) (node (lf 811043) (lf 13758931077) (lf 1080990369708572840) (lf 3359079))) (node (node (node (lf 1543577607) (lf 98966515908636) (lf 1543577607) (lf 1543577607)) (lf 4094009381) (lf 13893165199) (lf 2105529)) (node (node (lf 927837190414786694) (lf 125356405981236) (lf 927837190414786694) (lf 927837190414786694)) (lf 29140480991253) (lf 6241869907) (lf 3482023)) (node (node (lf 1270064574820999186) (lf 15301697636) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 139100906021045) (lf 141302345490653) (lf 3440961)) (node (lf 95119098552453) (lf 127008023109831) (lf 68726792429645) (lf 3506545))) (node (node (node (lf 7305658333200028598407) (lf 12080021539) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7449485359) (lf 101553310987325458780586000) (lf 68726792364093)) (node (node (lf 12013723795) (lf 131953610063926) (lf 12013723795) (lf 12013723795)) (lf 1396149973036613654) (lf 139103322218715) (lf 3277079)) (node (node (lf 120956816408716) (lf 138554572243056) (lf 120956816408716) (lf 120956816408716)) (lf 69823216672815) (lf 1603340847750594596) (lf 3162443)) (node (lf 56628540203047) (lf 1477224663142154248) (lf 62129856897071) (lf 3473789))) (node (node (node (lf 110510650499207) (lf 15435874339) (lf 110510650499207) (lf 110510650499207)) (lf 1450033) (lf 8855378520966094717072) (lf 1720444884832075838)) (node (node (lf 47832446984211) (lf 1925315) (lf 47832446984211) (lf 47832446984211)) (lf 12416639129) (lf 1826911) (lf 3375401)) (node (lf 122058542629014) (lf 581699) (lf 15504007367) (lf 3244381)) (node (lf 22542605918217) (lf 1679437) (lf 8855513644349823500462) (lf 9664225296))))) (node (node (node (node (node (lf 548871) (lf 125353990062096) (lf 548871) (lf 548871)) (lf 1333088032240467976) (lf 7315497029) (lf 62129722499121)) (node (node (lf 110510650499205) (lf 1925283) (lf 110510650499205) (lf 110510650499205)) (lf 62125695672361) (lf 1761491) (lf 1153061709118554302)) (node (node (lf 100615582834835) (lf 17046683715) (lf 100615582834835) (lf 100615582834835)) (lf 833265998702641304) (lf 69825498701903) (lf 3522857)) (node (lf 6509797401) (lf 1728707) (lf 1892581) (lf 3473761))) (node (node (node (lf 2483200005) (lf 123155503644696) (lf 2483200005) (lf 2483200005)) (lf 1532077) (lf 7449731143) (lf 811091)) (node (node (lf 112711552966797) (lf 11275165736) (lf 112711552966797) (lf 112711552966797)) (lf 3557187603) (lf 1540278906820018198) (lf 3187075)) (node (node (lf 1253401) (lf 131955757547606) (lf 1253401) (lf 1253401)) (lf 68723570860085) (lf 17114587355) (lf 3408183)) (node (lf 1351717) (lf 56630151028807) (lf 1007723) (lf 3539303))) (node (node (node (lf 4764917767) (lf 117658213859356) (lf 4764917767) (lf 4764917767)) (lf 12685025453) (lf 1712209) (lf 8389615675)) (node (node (lf 114908697043081) (lf 138550545711156) (lf 114908697043081) (lf 114908697043081)) (lf 103915996995749) (lf 14967070875) (lf 3293449)) (node (node (lf 12550627475) (lf 15435915366) (lf 12550627475) (lf 12550627475)) (lf 139100905906333) (lf 140752589668572) (lf 3227973)) (node (lf 125906229436549) (lf 7896134315035445444742) (lf 139104396091621) (lf 3473779))) (node (node (node (lf 22541666164741) (lf 1597475) (lf 22541666164741) (lf 22541666164741)) (lf 11879702695) (lf 123709085573265) (lf 139105067180253)) (node (node (lf 29139004497941) (lf 14362001475) (lf 29139004497941) (lf 29139004497941)) (lf 105015642742935) (lf 15101305037) (lf 3522841)) (node (lf 12819062935) (lf 140200551833775) (lf 15369543845) (lf 3342667)) (node (lf 100617059377319) (lf 936859236700815496) (lf 110620845065368920025317422) (lf 3441023)))) (node (node (node (node (lf 1335429) (lf 138548129792016) (lf 1335429) (lf 1335429)) (lf 11879653543) (lf 15906513101) (lf 1657386792527724592)) (node (node (lf 110511187435657) (lf 16912769148) (lf 110511187435657) (lf 110511187435657)) (lf 62125695639569) (lf 14430134419) (lf 17249067261)) (node (node (lf 14429659287) (lf 125357748158536) (lf 14429659287) (lf 14429659287)) (lf 12819341499) (lf 12913288357932669026382) (lf 3260715)) (node (lf 794649) (lf 42336097181701) (lf 1974501) (lf 3309923))) (node (node (node (lf 11074084997) (lf 15771828248) (lf 11074084997) (lf 11074084997)) (lf 1925295) (lf 100949364644900102929432590) (lf 2056419)) (node (node (lf 96216999387271) (lf 139649252048936) (lf 96216999387271) (lf 96216999387271)) (lf 12550840499) (lf 122060220809414) (lf 3260675)) (node (node (lf 1261021641035644936) (lf 126458870415456) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 8389107757) (lf 17114587343) (lf 3522871)) (node (lf 55528894308389) (lf 56630687948871) (lf 2056427) (lf 3285391))) (node (node (node (lf 11208302727) (lf 10469859356) (lf 11208302727) (lf 11208302727)) (lf 15906218149) (lf 53331750395977) (lf 17114833147)) (node (node (lf 936845489248256140) (lf 109963377180726) (lf 936845489248256140) (lf 936845489248256140)) (lf 103366241173668) (lf 68725987057755) (lf 3244303)) (node (node (lf 51129237069845) (lf 139653412798566) (lf 51129237069845) (lf 51129237069845)) (lf 1564735) (lf 1859683) (lf 3227975)) (node (lf 8412526040113556504708) (lf 44535120453701) (lf 139104127590605) (lf 3449251))) (node (node (node (lf 40133852274697) (lf 13423108168) (lf 40133852274697) (lf 40133852274697)) (lf 12819226791) (lf 132506252353741) (lf 1153060609606910140)) (node (node (lf 10182836931262867980292) (lf 15301640259) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 855785096552431766) (lf 123709890863261) (lf 3178789)) (node (lf 14966841499) (lf 4228358193) (lf 61029808136231) (lf 3359063)) (node (lf 127005338427527) (lf 1695949) (lf 140203907735759) (lf 83572547584016)))) (node (node (node (node (lf 1597575) (lf 10939990040) (lf 1597575) (lf 1597575)) (lf 11879653513) (lf 15906611405) (lf 17248952557)) (node (node (lf 1155085) (lf 100066832859176) (lf 1155085) (lf 1155085)) (lf 132503030849681) (lf 1720516) (lf 17249067233)) (node (node (lf 12282159251) (lf 131954818023496) (lf 12282159251) (lf 12282159251)) (lf 12819325107) (lf 123710025162959) (lf 3457327)) (node (lf 303139) (lf 13758963909) (lf 1974473) (lf 3457381))) (node (node (node (lf 13221798021) (lf 10469269532) (lf 13221798021) (lf 13221798021)) (lf 3288703013) (lf 14027448463) (lf 1859763)) (node (node (lf 11745222791) (lf 109963242962996) (lf 11745222791) (lf 11745222791)) (lf 12550824083) (lf 999917328870719638) (lf 3350935)) (node (node (lf 101165338640520) (lf 138553498501216) (lf 101165338640520) (lf 101165338640520)) (lf 68723570810909) (lf 6510338141) (lf 3350935)) (node (lf 88255274378863047984037892) (lf 127007486189767) (lf 62129722662957) (lf 3441009))) (node (node (node (lf 11208417415) (lf 139648446742556) (lf 11208417415) (lf 11208417415)) (lf 1433647) (lf 53331750363153) (lf 17114816699)) (node (node (lf 3422724115) (lf 126456051843126) (lf 3422724115) (lf 3422724115)) (lf 1396149973036711974) (lf 68725718491165) (lf 3277077)) (node (node (lf 121508719730843) (lf 16913358972) (lf 121508719730843) (lf 121508719730843)) (lf 8523341879) (lf 1876069) (lf 3457353)) (node (lf 30239321546759) (lf 1477224663142154308) (lf 1957999) (lf 3391869))) (node (node (node (lf 79791760533807327459983364) (lf 15033720928) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16040583343) (lf 123709085524113) (lf 2089087)) (node (node (lf 30238247673863) (lf 876611) (lf 30238247673863) (lf 30238247673863)) (lf 12416639157) (lf 16980353181) (lf 3211559)) (node (lf 14966841487) (lf 175926021685296) (lf 1612345298024710182) (lf 3490135)) (node (lf 8486285992611741450374) (lf 1794255) (lf 140203773452463) (lf 92368640737296)))) (node (node (node (node (lf 1089541) (lf 10201096216) (lf 1089541) (lf 1089541)) (lf 483373) (lf 1695823) (lf 9445818464107209818288)) (node (node (lf 95118293082253) (lf 117659019165736) (lf 95118293082253) (lf 95118293082253)) (lf 1080961229026328744) (lf 52232641470535) (lf 141304224686305)) (node (node (lf 14429642887) (lf 125358687682646) (lf 14429642887) (lf 14429642887)) (lf 9224227824150620029082) (lf 15101321423) (lf 3424565)) (node (lf 1351843) (lf 15369543813) (lf 1925227) (lf 3408231))) (node (node (node (lf 2617319431) (lf 100066027552796) (lf 2617319431) (lf 2617319431)) (lf 7315234853) (lf 16040845519) (lf 2097336)) (node (node (lf 1140973577) (lf 126455917625396) (lf 1140973577) (lf 1140973577)) (lf 1387141674136125476) (lf 6376087579) (lf 3514795)) (node (node (lf 1270064576834273307) (lf 15772450916) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 139100906021021) (lf 141302345490641) (lf 3473729)) (node (lf 99517145063557) (lf 118211393151111) (lf 68726792429613) (lf 3539313))) (node (node (node (lf 1122313) (lf 12080930868) (lf 1122313) (lf 1122313)) (lf 4228243495) (lf 101553901350691461298487312) (lf 1711436586065690716)) (node (node (lf 14161240211) (lf 138550679928886) (lf 14161240211) (lf 14161240211)) (lf 105015777091763) (lf 123709890977949) (lf 3293463)) (node (node (lf 120958896808090) (lf 139654083887216) (lf 120958896808090) (lf 120958896808090)) (lf 12819325111) (lf 1603336999258325028) (lf 3195211)) (node (lf 56628540137479) (lf 1477224663142137864) (lf 69826572574799) (lf 3539325))) (node (node (node (lf 92919001325703) (lf 15436374118) (lf 92919001325703) (lf 92919001325703)) (lf 3288719401) (lf 1728595) (lf 1720444884831944766)) (node (node (lf 47832446984199) (lf 16107044931) (lf 47832446984199) (lf 47832446984199)) (lf 101716973658265) (lf 53332690034775) (lf 3408169)) (node (lf 122058542629006) (lf 680003) (lf 16040911047) (lf 3211615)) (node (lf 26940786663433) (lf 5436448837) (lf 9372026984762365821102) (lf 13087408144))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126453501706256) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1333091880732508168) (lf 7315628109) (lf 1657386792662171728)) (node (node (lf 92919001325701) (lf 16107044899) (lf 92919001325701) (lf 92919001325701)) (lf 7583703085) (lf 1794259) (lf 1153061709118423230)) (node (node (lf 118207768879251) (lf 17047249022) (lf 118207768879251) (lf 118207768879251)) (lf 4228358203) (lf 69825364451415) (lf 3162411)) (node (lf 237585) (lf 1859779) (lf 1974503) (lf 3490145))) (node (node (node (lf 4630683653) (lf 125354526933016) (lf 4630683653) (lf 4630683653)) (lf 1925293) (lf 5302181903) (lf 811059)) (node (node (lf 1216014781417381894) (lf 15771959336) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 3959873587) (lf 1540282755446259734) (lf 3195139)) (node (node (lf 1677910037) (lf 138552827412566) (lf 1677910037) (lf 1677910037)) (lf 4094074925) (lf 140202699579599) (lf 3424567)) (node (lf 29140078370853) (lf 56630687899719) (lf 1941739) (lf 3178861))) (node (node (node (lf 4765048839) (lf 123155772080156) (lf 4765048839) (lf 4765048839)) (lf 11879686285) (lf 53331750412361) (lf 8523833435)) (node (node (lf 792713258540826760) (lf 139650057355316) (lf 792713258540826760) (lf 792713258540826760)) (lf 846777897163571364) (lf 14698569883) (lf 3326217)) (node (node (lf 14698111123) (lf 15772467302) (lf 14698111123) (lf 14698111123)) (lf 851282596235411612) (lf 1153045214564942032) (lf 3293509)) (node (lf 6641602578041397330052) (lf 8486430125394151096454) (lf 139104396091597) (lf 3506547))) (node (node (node (lf 40133852209157) (lf 1335363) (lf 40133852209157) (lf 40133852209157)) (lf 12819243183) (lf 132505178595473) (lf 139105067180221)) (node (node (lf 29138736029701) (lf 14362894422) (lf 29138736029701) (lf 29138736029701)) (lf 855785096552530086) (lf 16980386013) (lf 3195163)) (node (lf 14966546583) (lf 17114325175) (lf 130307497435301) (lf 3359055)) (node (lf 100616656707719) (lf 876621) (lf 110621361578709332567638062) (lf 3473791)))) (node (node (node (node (lf 1597573) (lf 139647641436176) (lf 1597573) (lf 1597573)) (lf 11342766217) (lf 14832738501) (lf 16175194349)) (node (node (lf 110512261243017) (lf 17046683683) (lf 110512261243017) (lf 110512261243017)) (lf 7583703057) (lf 14832787653) (lf 141304359002353)) (node (node (lf 100615582834823) (lf 126457259802696) (lf 100615582834823) (lf 100615582834823)) (lf 12685107379) (lf 123710025195735) (lf 3309867)) (node (lf 794641) (lf 55530236715013) (lf 16175112393) (lf 3375461))) (node (node (node (lf 13221568645) (lf 131951596797976) (lf 13221568645) (lf 13221568645)) (lf 1532067) (lf 14027448519) (lf 2056403)) (node (node (lf 11745239183) (lf 100067638165556) (lf 11745239183) (lf 11745239183)) (lf 12148170899) (lf 122060220809366) (lf 3293443)) (node (node (lf 101715094462601) (lf 15033262176) (lf 101715094462601) (lf 101715094462601)) (lf 8389107741) (lf 9371954918371161194702) (lf 3391803)) (node (lf 55528088969221) (lf 56630687883271) (lf 1941613) (lf 3342703))) (node (node (node (lf 13355786375) (lf 15771861020) (lf 13355786375) (lf 13355786375)) (lf 12684992653) (lf 62127843418185) (lf 16980599003)) (node (node (lf 936845489248256136) (lf 117659958689846) (lf 936845489248256136) (lf 936845489248256136)) (lf 103366442524836) (lf 68725718605853) (lf 3490065)) (node (node (lf 6241361941) (lf 16107044971) (lf 6241361941) (lf 6241361941)) (lf 4228341815) (lf 6913040483) (lf 3375433)) (node (lf 1368103) (lf 40136939708425) (lf 139104127590573) (lf 3187075))) (node (node (node (lf 40134926016521) (lf 14362001443) (lf 40134926016521) (lf 40134926016521)) (lf 11745419407) (lf 123709085556881) (lf 1153060609606779068)) (node (node (lf 1237015) (lf 15302418532) (lf 1237015) (lf 1237015)) (lf 855784546461073558) (lf 139103322218653) (lf 3195173)) (node (lf 12819030159) (lf 516157) (lf 1612349146651181126) (lf 3408215)) (node (lf 127005875298439) (lf 1794253) (lf 140203907735727) (lf 85771570872336)))) (node (node (node (node (lf 1335443) (lf 92369177608216) (lf 1335443) (lf 1335443)) (lf 6789194545579406164104) (lf 14832738445) (lf 17248952529)) (node (node (lf 9887797121271134789636) (lf 11274838056) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 97318390276241) (lf 14765670596) (lf 141304358904033)) (node (node (lf 14429642899) (lf 138551887888456) (lf 14429642899) (lf 14429642899)) (lf 12819325083) (lf 140202833862871) (lf 3211569)) (node (lf 319523) (lf 13490495621) (lf 1974441) (lf 3506533))) (node (node (node (lf 882795696314450053) (lf 10940022812) (lf 882795696314450053) (lf 882795696314450053)) (lf 4094042157) (lf 14966972615) (lf 1728691)) (node (node (lf 13892706439) (lf 117659824472116) (lf 13892706439) (lf 13892706439)) (lf 6863008549520194945170) (lf 1794139) (lf 3416479)) (node (node (lf 101165338640520) (lf 139653010145376) (lf 101165338640520) (lf 101165338640520)) (lf 95509714816837451367415836) (lf 1585320401457348688) (lf 3375425)) (node (lf 88255274414894044026257412) (lf 113812943986823) (lf 68727060930637) (lf 3457393))) (node (node (node (lf 13355901063) (lf 11274616867) (lf 13355901063) (lf 13355901063)) (lf 3288719399) (lf 62127843385361) (lf 9372081034554964132026)) (node (node (lf 82814444134824463330082835) (lf 12214689846) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1396149973036711958) (lf 12839366271999406604316) (lf 3293461)) (node (node (lf 121508719730829) (lf 17046683755) (lf 121508719730829) (lf 121508719730829)) (lf 8523341871) (lf 59930162274341) (lf 3490121)) (node (lf 56628540153895) (lf 12101424440460528091144) (lf 69826572574823) (lf 3416479))) (node (node (node (lf 84122371432583) (lf 15301640227) (lf 84122371432583) (lf 84122371432583)) (lf 16040452239) (lf 132506252353681) (lf 69826438225983)) (node (node (lf 47830433718279) (lf 1925187) (lf 47830433718279) (lf 47830433718279)) (lf 101717107875993) (lf 139103053652125) (lf 3227943)) (node (lf 104463940632718) (lf 1597507) (lf 1612349146650951718) (lf 3539287)) (node (lf 1384489) (lf 1925327) (lf 131407143362735) (lf 98965710602256)))) (node (node (node (node (lf 1409359877) (lf 13087473688) (lf 1409359877) (lf 1409359877)) (lf 483363) (lf 5436465223) (lf 1007715)) (node (node (lf 112710479126669) (lf 123156577386536) (lf 112710479126669) (lf 112710479126669)) (lf 1466419) (lf 52232641372183) (lf 17248952545)) (node (node (lf 14429905047) (lf 126458199326806) (lf 14429905047) (lf 14429905047)) (lf 1548349) (lf 17114603743) (lf 3473717)) (node (lf 1368227) (lf 8412634141899923931268) (lf 893035) (lf 3424615))) (node (node (node (lf 4764803079) (lf 10469531676) (lf 4764803079) (lf 4764803079)) (lf 7315365933) (lf 14966972559) (lf 2056315)) (node (node (lf 82209907429028706310520840) (lf 12080472116) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 1387141674136125460) (lf 14967087323) (lf 3547567)) (node (node (lf 10537361555) (lf 131956697071716) (lf 10537361555) (lf 10537361555)) (lf 103915996946589) (lf 141302345474257) (lf 3522881)) (node (lf 125906229469349) (lf 127007486173319) (lf 110016382146554406048989228) (lf 3359091))) (node (node (node (lf 22541666164743) (lf 12214255651) (lf 22541666164743) (lf 22541666164743)) (lf 7449468967) (lf 123709085573321) (lf 1711436586065690684)) (node (node (lf 945853788618670227) (lf 139650191573046) (lf 945853788618670227) (lf 945853788618670227)) (lf 105015777091735) (lf 16980353243) (lf 3375385)) (node (node (lf 990895282651873420) (lf 139654889193596) (lf 990895282651873420) (lf 990895282651873420)) (lf 140200551866551) (lf 1603340847750348836) (lf 3244363)) (node (lf 88858040197222780681601030) (lf 110514274869385) (lf 69826572574767) (lf 3359103))) (node (node (node (lf 110511187370119) (lf 876579) (lf 110511187370119) (lf 110511187370119)) (lf 62125695688745) (lf 6107619411) (lf 1720444884026638398)) (node (node (lf 10256632912558071889926) (lf 16107724912) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 12416622761) (lf 69825498701915) (lf 3424553)) (node (lf 122058542596238) (lf 811075) (lf 16040911015) (lf 3318163)) (node (lf 10920688686960707141640) (lf 6241787981) (lf 1974385) (lf 109960827043856))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12824b0c3a70941 0xb3a4b1c3ad0a02 0xba24b2c1c1067e 0x6f416749678556) (w 0x25ae320867c92d3 0x25b6124824b02b1 0x110a4b7c6210cf9 0x9ac28e817f00ae)) (q (w 0x1f5c3c8426b84ce 0x12b24b8c7b30f23 0x1f843b649738a4e 0x129c4bbc74f12eb) (w 0x25ee1d383d912f3 0x1cac2ba862705b1 0x1dd435d86bd0f42 0xe9c0eb84a70ee6))) (q (q (w 0x25f63f087228d77 0x1e0c4bfc7d70fa9 0x19ea4c1c65d1303 0x18bc34149858bae) (w 0x26262438492930f 0x19f44c5c62305ad 0x1ae435e87e50e56 0xfe24c6c7710eea)) (q (w 0x128a4c7c51d0a26 0x18bc24949918c52 0xb5a4cac66b1327 0x193433549978542) (w 0xad4159836a9333 0x267608684ae9337 0x1f4c4cfc7e10fbd 0x40c084801a9343)))) (q (q (q (w 0x14541d984b29347 0x269e1cb8494934b 0x19744d4c97f0f65 0x39415f49ab8c0e) (w 0x26be3468998935b 0x15ba4d8c8c5118e 0x1f5c39c49b38a9e 0x26de3e8875c936b)) (q (w 0x1e024dcc64d0cdd 0x1efc31549bb8fc2 0xda411847bf8d82 0x1c763e6871c937b) (w 0x26fe242852b095d 0x27063d087b90ee5 0xbb24e1c97d0e31 0xd9c17449c586ce))) (q (q (w 0x27262c88826938f 0x26ec3b649cb9042 0x26ee36087188edb 0x1c6a3c3c7890f0d) (w 0x146425749cd936a 0x12843108678939f 0x274e35e87e893a3 0x224a4eac3950921)) (q (w 0x19b24ebc3010606 0xee425949d98c9a 0x27761aa867c93b7 0x1b9a4efc7e10e6d) (w 0x1f843e946e78fa2 0x278e36c80fe93c3 0x12624f2c3031071 0x1c8c16a49e7872a))))) (q (q (q (q (w 0x27ae3f087b093d3 0x1ac436e49ed8f36 0x1b764b8860c8d63 0xfac387877f0ec5) (w 0xabc16449ef8442 0x109c21589d093e3 0x88435a8710884f 0x1c4624284928857)) (q (w 0x15724e8c96f0941 0xd0c33749f38c4e 0x2676295899c93eb 0xb224fbc4f50925) (w 0x1f5c38d49f98556 0x27f61dc84b093f7 0x27fe15583430591 0x1f7a1afc35f0461))) (q (q (w 0x16bc33949df93be 0x280e27385449403 0x1e6a502c5190965 0x28263c78a078fc2) (w 0xbaa505c6470cf9 0x28242ba4a0d8c6e 0x284632784c8941f 0x1522387c70f0441)) (q (w 0x27ac3ef4a138a3e 0x19fc50ac60b13d7 0x28662618544942f 0xfe250dc9eb0cf5) (w 0x152c21b84bf081e 0x25bc2514a1d8a92 0x21c447389a2943f 0xbac43049a3821a)))) (q (q (q (w 0x6a510c19f0342 0x241c46f810f020a 0x28960c288429447 0xafc38ec71d0fb1) (w 0x28a63e687d8944f 0xb0c515c71d0cc1 0x28be2698660945b 0x4c2518c4f313cd)) (q (w 0x17409c4a33811a 0x28de3d9860c946b 0x197a51cc485095d 0x25f43e94a3b9342) (w 0xd5433082d5147b 0xbd440d4a3f8c82 0xc044574a419032 0x2772520ca4105f6))) (q (q (w 0xd5416a4a4389f6 0x291e0c48810948b 0x1bf24dac9b50fa9 0x804524c71b0fae) (w 0x292e0d6828b057a 0x10dc526c4c50a5d 0x1f72527c17f02ee 0x28ac15e4a518d7e)) (q (w 0xfac4db87aa94a7 0x1dd44e84a558bca 0x1cac35c86bd0fca 0xd5428182d50e4e) (w 0x1af626584908d73 0x1f943b8c7cd0ee1 0x277452bc4a113a3 0x140c35c86230c52)))))) (q (q (q (q (q (w 0x29663e687528d73 0x29463968a510cbd 0x1c9a52dc64d0d05 0xb54393c7e50f9a) (w 0x1bc3f64a5d8cfa 0x1c2c3e586a894bf 0xd041184a61800e 0x1bfe3e686fe94c7)) (q (w 0x14da19dc33b14c5 0x16dc26889839306 0x1adc3ea866094c7 0x26064c0866094cb) (w 0x1d7a533c2a10579 0x187c2ad4a698f96 0x29b615582ca94d7 0xb52537c5030941))) (q (q (w 0x27c0644a718542 0xcf41a2823094e7 0x29d60d6855c867b 0x5fc0bc831706d5) (w 0x1ace35a86b294ef 0xb241ae82490461 0x1ad615589670596 0xcac40c8a4113f1)) (q (w 0x1f4a53cc2d1063e 0x1e243ba4a7b92ea 0x80253fc72b14fb 0xac41184a81835a) (w 0x2a0e1aa8a708563 0x18e2542c35514b9 0x19043304a878c9e 0x2a2e3e986609513)))) (q (q (q (w 0x2a3646985b111b5 0xb6232ac6550461 0xa842538a7f94fe 0x16e432f4a8f81f2) (w 0x1d5e3c487569523 0x81c1ed8a938e06 0x2a5e1458453152b 0x1b9254cc6030cbd)) (q (w 0x1aa400346e58d7e 0x1b044f446a98d56 0x1b060a0817a8d57 0x27a648685b11229) (w 0x1eba54dc07107b1 0x101432e4a9d8856 0x2a8615582c6953f 0x1c12551c2ab1181))) (q (q (w 0x1afc39647058d7e 0xf6a552c2d50e5b 0x1c82553c07108a6 0x298411047218d7e) (w 0x2aa617a8a6c94c3 0x882555c45307a9 0x189c16a470b8e16 0x2abe1a6868a955b)) (q (w 0xfaa558c61f0ab1 0xce4118475f8ebe 0x1ee43db4ab3867e 0x250434689428f6f) (w 0x1a34349895a956b 0x257c34c895c956f 0x50c2644ab7956e 0x2aee32985251573))))) (q (q (q (q (w 0x2af638d87d70dc1 0x2a0255fc7910ea1 0x1e4437e4ac18516 0x183435f87bc9587) (w 0x92416446bf8e7e 0x1d563dc8754958b 0x2b1e22984590ffd 0x2a82564c09902c1)) (q (w 0xbd44b34acb85ea 0x2b3e311867c959b 0x1a8e35286a3000d 0x1292352c7b90e01) (w 0x16b432a4ad194fe 0x2b4e0a183f88cab 0x2a7256ac64d0d09 0x19f413085e506a2))) (q (q (w 0x2af416045e58cf2 0x2b5e15082d8953b 0x211256cc4cb0925 0x114c45a4adb830a) (w 0x2b7e31484a495bb 0x572570c1ad0409 0x188c3304ae3827e 0x1c6c3ea82bf15cb)) (q (w 0x3bc16c46b78d6e 0x1f561ce84988e37 0x22b2573c07115c1 0x37a574c89d0a06) (w 0x61441d4aeb827e 0x2bbe04080c895db 0x1c8c578c7e10df5 0x2bce24489f68e47)))) (q (q (q (w 0x197257ac14302b9 0x132c32e4af78b62 0xc6c18c863895f3 0x16e4199865e8633) (w 0x1db63b6853695f7 0x26de1f589b70ef9 0xd2257ec09915dd 0x56c12283498622)) (q (w 0x2ee13780ba95ff 0x1c0432f87b90fb5 0xcac5258ac10c46 0x9241a5426f8b62) (w 0x19e44f586088e03 0x2c0e2ef827f1603 0x2b4a582c9c3057d 0x263c0bf817b0876))) (q (q (w 0x146451c4ad38706 0x2c261c48498960f 0x2c2e30f84cb0ab2 0x802586c4e910a9) (w 0x121424a4b0f8e0a 0x2c4e0c188469623 0xba258ac7e10f1d 0x156a58bc2fb0216)) (q (w 0x2c6e1608b198c4e 0x182258ec071040d 0x187c3404a1b9436 0x18942b746818ade) (w 0x5f2590c4a5163f 0x2bc06740b98172 0x2c962eb86789647 0x19e258acb150fbd))))))) (q (q (q (q (q (q (w 0x1f343f24a15942a 0x274e4e9896a964f 0x1e4a594c5f50461 0x2cae32f8a299452) (w 0x12c2596c5150959 0x1ac3ff4b2f890a 0x147c343406b80e2 0x2cce1c485689663)) (q (w 0x15c432f89e10f35 0xbaa4f0c54f0b62 0xf6259ac05700b2 0x178c4f74b37957e) (w 0x18942ba4b398bc2 0x18244f6856e9677 0x2cfe3e687b4967b 0x7d25a0c79f0c12))) (q (q (w 0x18dc50682e904da 0xd6c28389ee9687 0x108420085b906b2 0x182c304867b0cf2) (w 0x1f843e687b10fca 0x75c2bb879b0f3e 0x182a5a2c5d70c82 0x2d042b84b478f62)) (q (w 0x4da5a4c5b11683 0x175c4f04b4b809a 0x175c5a449e18c82 0xb41654b498a9e) (w 0x28242ad4b4d8272 0x2d464b88608969f 0x152a5a9c61f0add 0x2d5e2758b5588d2)))) (q (q (q (w 0x25423c9c7cd0f25 0x182a5acc9130b2a 0x26ec3ef4b5b87a2 0x26ee2d7866c8fbf) (w 0x1522593cb270f3d 0x190450a4b5d89f6 0x2d7e3b984a0942b 0x263e45988c1131d)) (q (w 0x15223d0c7b90f41 0x14642a44b6188c6 0x2d960898a2096c7 0x2d9e23185150a91) (w 0x15125b4c4ed0a95 0x2bc43cd4b6b89ba 0x2bc604481388f37 0x160a5b6c5b10cbd))) (q (q (w 0x73c2ea8b6f8742 0x2dce2ea868296e3 0x2dd6258858105d5 0x12523cac7b90f29) (w 0xbc24c4b77805e 0xb24186870096f3 0x2cfc3a947018596 0x115c1ee860d0ea7)) (q (w 0x2bc13c4b3f80de 0x7ae0f582e696f7 0xc725becb3b0949 0xb4167431d8282) (w 0xb9402a81f096ff 0x171433642e584da 0x24941d389149703 0x2e162eb8a149707))))) (q (q (q (q (w 0x2e1e32e89a90c19 0x2e1a359c6b3000d 0x145c2594b898c82 0x2e360f782ea9717) (w 0x5fa5c7c3a70aed 0xd941af4b91815e 0x2e4e115834a86bf 0x15225cac1c50595)) (q (w 0x9c41734b97888a 0x2e6632683650d0a 0xaac4b3826d05d5 0x182c3a983da9737) (w 0x15c25cec4570bae 0x2b141654b9f8a9e 0x2e8628b84ae958b 0xbb25d1c7530c15))) (q (q (w 0x2e9e0e78ba5869a 0x202a5d4c5d70c11 0x1cfa5d5c28b0512 0xd34173473f8e82) (w 0x2ebe22b860c975b 0x5825d8c35f12cd 0x153c2ba4bb38062 0x90c14e4bb5874e)) (q (w 0x1ad65cd86b48487 0x2ede3f6828d105d 0xcea5dcc0b10885 0x256a5ccc2ab1732) (w 0x1dd25ddc80d051a 0x18fc31c477593a6 0x2ef602a82e693a7 0x1e7a5dfcb270cfd)))) (q (q (q (w 0x115c3f6479f8f9a 0x2d961688b649783 0x15125e1c4e70925 0x28ec4b54bc589f6) (w 0x2f1e08581329477 0x19aa5e2c4cb1789 0x190433d4bc98ac2 0x2374197883c9797)) (q (w 0x1a1c2f78654979b 0xcbc4254bcf8d12 0xd343434bd19296 0xfac534874497a7) (w 0xaac08589c694d3 0x26f64de8bce97ab 0x195411883610d0d 0xc412581c897af))) (q (q (w 0x14602880ba97b3 0x2f6205dc19f05c9 0x67c0f942e5833a 0xade0d082b683e7) (w 0xf2232bc5ad0cad 0x16a42fd43c98706 0xf0e1c183c28bf7 0x154a1e3c383078d)) (q (w 0xe0c1e24553870e 0xe7e1c0839e878b 0x7d20f8c19f03e1 0x16a42fe41f5833e) (w 0x174e2d385d28bfb 0x71a0e4c19d0391 0x6740e541c7833a 0x7360ce81cc8397)))))) (q (q (q (q (q (w 0x170a5eac2f317a9 0x167c2e045c38b3e 0x16fe2cf85be8b83 0x78a0efc19703bd) (w 0x65c0f041e3832e 0xe4e1bc839283c3 0x179a1d8c37b0761 0xde41c845e78b42)) (q (w 0x17a62d085e88723 0x6d22a8c5a30aa1 0x6540db41b5832a 0x288e4488a22836f) (w 0x18f24fcc2f513f1 0xe0450e4bd98d36 0x109e2848426943b 0x2ce259fc28d167d))) (q (q (w 0x9a41354b398b42 0x1abe357800684d7 0x1a353c6a7000d 0x1b4406b40078d5a) (w 0x1ab6383822081af 0x882368c7090441 0x1c4c12042218e1a 0x98e38a82628483)) (q (w 0xfaa185c72f0615 0x1d741f547078eb6 0x1c363b083ea8e13 0xfaa389c76307d5) (w 0x1d9c21643eb8eca 0x15463c68550885b 0x18aa38ac7c10c55 0x1f24315472f8f86)))) (q (q (q (w 0x1d763e3862a8eb7 0x35a315c7c50c55 0x1f8421640d78fc2 0xc2e3eb830a885b) (w 0x98a38ac7d70e29 0x1f3439742638f72 0x1b3e3c486ce8e5f 0x1ab2120c7410481)) (q (w 0x1f3c38346ad8f9e 0x1bbe3e886ee8e0f 0x1b42353c7d10d4d 0x1f4438446d18fa2) (w 0x1bc63e586f08e13 0x1d1237bc7cb0ded 0x1f2c3a647418f96 0x1e3d680068e8b))) (q (q (w 0x1c32110c7ad0441 0x1dfc362470d8f5a 0x1b5e3bf86d68d8b 0x1d1a374c77f0dd1) (w 0x1dfc35747478efe 0x1c4e3bf87128d5f 0x6a363c7350d8d 0xfcc00d473591f6)) (q (w 0xe161c2801a87e7 0x6a1c0c3810035 0x23e400d474d90ca 0xdde1bb801a8ec3) (w 0x6a1c1c3830035 0x226400d4387870e 0x1d96477801a8ec7 0x6a3b3c8e30035))))) (q (q (q (q (w 0x241c00d477f9206 0x1e3647f801a8f13 0x6a3d6c8e70035 0x23cc00d47b99196) (w 0x1f0e40f801a8f83 0x6a3e2c8eb0035 0x1ff400d47c79166 0x6e420801a8f93)) (q (w 0xfe200cc01907f1 0x3c1fc47cb90d2 0x5600a83f8801f 0x1cd21fcc8850f95) (w 0x68c2a94735910a 0x1d360c9874c8aa7 0xdda3b0c8830ec1 0x68c1c3437790ce))) (q (q (w 0x15460cd8550870f 0x1d923b1c8590ec5 0x21b43b3476590f2 0x1dfe446877e8ecf) (w 0x1e323c4c8910f11 0x21c43d6478d9112 0x1ee643087b88f5b 0x1f0a3e0c87d0f81)) (q (w 0x21d43e247c3902a 0x1f1e42e87c68f8b 0x6a3e4c7f30f91 0x6b458d401b906e) (w 0x198c2d785688f97 0x126424a84cb0c66 0x1f3e0d6855e8f9b 0x1f460d689f30579)))) (q (q (q (w 0x126424483970709 0x214a3ebc4e70926 0x29823f0c3290656 0x6ac3f9c2a50546) (w 0x7223fec2c3057e 0x207e1658ac5005a 0x1f464fd87910fa1 0xaf2420c7910ab5)) (q (w 0x1f6439087931632 0x6b42d8865f0fba 0x21a639682d690cb 0x146c00a48998fd6) (w 0x94433748b38a22 0x18bc471c5d31197 0x124c24c88e78822 0xb2a475c4e7132a))) (q (q (w 0x2eba477c1bf055e 0x22f2479c28f0b62 0x1aa247cc8b5074e 0x128c25384810752) (w 0x230c2eb88bc91f7 0xaac0de82ca91ff 0xcac197883a9207 0x238e471866a920f)) (q (w 0x124c4f9c4890701 0x10444714b198932 0x2c2c5b64b1b8922 0x1ecc3c8897f0cc6) (w 0x1d8a585c8f30b62 0x1f1a5d7c10f020a 0x156a5edc10f020a 0x187c5eec71f0f2a)))))))) (q (q (q (q (q (q (q (w 0x16c40d68865057a 0x2f8627a867297bf 0x2f7a5f1c389092d 0x582432c8650c46) (w 0x19725efc2cf05ca 0x1e444bf855b0c3e 0x2f9e22983dc97cb 0x29825f4c24d0ba5)) (q (w 0x1a1a5f5c1d303b2 0x17543044bed8c9a 0x2fc607886a897df 0x153c2eb81d70ae1) (w 0x282e27f8a0a97e7 0x2fd6225845107d5 0xb342e986310ce1 0x584172809d013e))) (q (q (w 0x2fe60eb8b9e97ef 0x1a0a18ec2ad0639 0x18225fdc5d509f6 0x8025fec59f0b42) (w 0x37a5ffc197032a 0xabc600c48d022e 0x1ea42e14c03827e 0xaa416b45c38e26)) (q (w 0x2fb2078c0f1180b 0x19443374c078a56 0xcdc11087309813 0x1cc6055817e8443) (w 0xe7a003c0070da9 0x14ac25646d5806a 0x303608f84ae9817 0x19ba607c1d70ae9)))) (q (q (q (w 0xecc4b94c11882a 0x275627889d49827 0x15ba3a9c75307b9 0x305e2a78c158bae) (w 0x306610485570c19 0xb6260dc62305a9 0x543c44c1d83aa 0x31a60fc959001e)) (q (w 0x21da610c0ab013a 0x308e0ca819b0ab6 0x276a07ac0f517e1 0x16c42ac49db823a) (w 0xdfc476890117e3 0x197c4a94c2586f2 0x2db2613c59f0b4a 0xcc1cf4c298c82))) (q (q (w 0x30ae0b084970826 0x27f2616c5a50cb9 0x14a425949fd823a 0x30c63228660985f) (w 0x30ce12c825b0cf5 0x167c38387a70b81 0x1da638387688b83 0x30d61c886b30e91)) (q (w 0x2fb25bdc36316f5 0x47c51c4c3786ce 0x30ee2d1855a9873 0x30b261ec6270ae9) (w 0x6541024c2d8b3e 0xc8c6184c3f832e 0x1e00380ec9883 0x2e7a621c0450ae9))))) (q (q (q (q (w 0x310a622c25b04ae 0xff41c84c438086 0x31261a682d4988f 0x812625c54f0ab1) (w 0x101c2af4c4d80e2 0x47c1774c4f8806 0x16942d0867898a3 0xd44324867c98a7)) (q (w 0x315e2a78c4298ab 0xf6a62cc485092d 0x167c61d4c5b80e2 0x3176558865e9877) (w 0xe0262fc44707b5 0x941024c61806a 0x6400a876498c7 0x1941044c65801e))) (q (q (w 0x6746304c67835e 0x31a6324867a98c3 0x31ae24a840f09f1 0xe0a636c11d0ec9) (w 0x1ea42df4c6f8032 0xd343424c718e26 0x9f4141870e98e7 0x3c00a87ac98eb)) (q (w 0x12c263bc9230032 0x27ba63cc3b90242 0x1e6c1034c5598aa 0x31f6317849098f7) (w 0x81263fc38f07b1 0x28a42ac4c8183ae 0x16ec1fe865d1907 0x2fe42128574990b)))) (q (q (q (w 0xe7a643c1d70a9e 0x32262498495081e 0x119c0644c8b8016 0x3c1cf4c8d8162) (w 0x124c24a840f191f 0x324e39687a49923 0x1c4a5e7c369179d 0x1d7a64ac50509fe)) (q (w 0x1bea27fc50509fe 0x6460f46ab8d56 0x132c3884c1f92b2 0x32662958904992f) (w 0x153c0eb8c7b0ae9 0x327634689d89937 0x11e264fc4390d15 0x5bc0644ca1885e))) (q (q (w 0x6840ce82c69947 0x329e31882ca994b 0x12c2654c6370591 0x1e442ac4cab8782) (w 0xecc1dc8c6e995b 0x31be14a80cc8773 0x254400c80150f19 0x1cdc4be82d6995f)) (q (w 0x32ce24289a69963 0x12b265ac6430cb9 0xfe265bc3b30a52 0xe1c1c181a1150e) (w 0x32e62d58552950f 0x327265dc2750bf5 0xc7c4dd4c119822 0x32f664982da9377)))))) (q (q (q (q (q (w 0x156c5cf81f90c11 0x12341c24cbf8f6e 0x330e32086789983 0x2662662c09f02c1) (w 0x332663c5c709e2 0x332e14a8cc9815e 0x33362f783690d09 0x18f2667cab30591)) (q (w 0x1a8431e4cd18d32 0x335605580c699a7 0x335e17286370599 0x156266cc4330bf9) (w 0x78266dc38b0b76 0xe7a66ec70b0dee 0x11c1d84cdf8822 0xd4c0ed82d48763))) (q (q (w 0x179e3d585e699c3 0x23823d5c31f18b9 0x338e1bd837907aa 0x3396067802b0199) (w 0x1d92673c5210959 0xcac32f4ce9822e 0x33b621c83c699d7 0x1b6c07f4cef8afa)) (q (w 0x33c607782ec8db7 0x1474679c45f0a91 0x175c32089aa99eb 0x33e638a87e299ef) (w 0x2c062eb86411601 0x1f8c67dc97f16d9 0x33fe34a863c99fb 0x286e2d886411435)))) (q (q (q (w 0x340608181090ec5 0x238a681c4e70931 0x18dc24a4d058ac2 0x34265a6802f1a0f) (w 0x1d4e22b875311e5 0x2e72685ccef0d05 0x13c1e34d0d874e 0x273e08689ce9a1f)) (q (w 0x1d8a57ccaf90a85 0x2d2c1754d11805e 0x345631084a29a27 0xcac2d88c830cc5) (w 0x346627a88389a2f 0x4e268dc113095d 0x2045d74d1d8102 0x44c50684b0975f))) (q (q (w 0x348622c860c9a3f 0xf1a691c07f0709 0x349625884af086e 0x2043b14d27891a) (w 0x4da694c1030212 0x15ba695c0770212 0x19fa1d2c5d9074a 0x15940e44d2d8bae)) (q (w 0x28a43314d2f806a 0x4cc02581389a63 0x25845fd856e9a67 0x2b140e44d35874e) (w 0x2740684d378596 0x34ee24384969a73 0x258269ec9ed0aed 0x16c45c44d3f9676))))) (q (q (q (q (w 0x350e1b18b169a83 0x35160578265018d 0x46c3b14d4783e2 0x2ef45664d49822a) (w 0x2e643374bbd8556 0x18726a5c64d0d1a 0x353e2d78d4d888a 0xbb26a8c05503e9)) (q (w 0x3dc3594d53839e 0x1d7c1f588fb01e6 0xe8c213842c9aab 0x109e4cf89750bba) (w 0x129c216c9c10add 0x2fc62a78bf09aaf 0x35326acc9c10ae9 0x27ac3034d4d8baa))) (q (q (w 0x35760368d0c9ab7 0x2c864ba8a071641 0xf6a6afc26503e9 0x2c9c33d4d618e9e) (w 0x35964ba84a49ac7 0x31a6b3c121165d 0x153c2ad4d69848a 0x35b60b3815a9ad7)) (q (w 0x35be0cb819905a9 0x24126b8c0f90949 0xcac4324d7386aa 0x35de14f8b4c9aeb) (w 0x31826bcc0870271 0x318616782c9055e 0x35ce2a286951ae5 0x131e26184c70925)))) (q (q (q (w 0x35ee28183551319 0x35c407c868d120a 0x225a6bec37b06fa 0x161c2cb88f1181e) (w 0xdec1ea845311fa 0x1e843aa837f06f2 0xdd454c867a9aff 0x1efc39c87e30fa6)) (q (w 0xdf4150832b0e2a 0x2a661aa864106fe 0x12626c0c5ef0d11 0xdec5554d83872e) (w 0xca441f4d8586f2 0x1a7423b85469b0f 0x362e1ce8c8e9b13 0x2a2a6c6c4851339))) (q (q (w 0xdf4150832b0f7e 0x146c3444a8b86fe 0x6400783769b1f 0x5fa6c9c4631b23) (w 0x365e2a48d95886a 0x36661bf837914e9 0x20fa6cdc5f30b05 0xdec6074d9d827e)) (q (w 0x11b46c94d9f86fe 0x368628f86889b27 0x368e2f6852d0d11 0x35c26d2c4f50ce1) (w 0x13c43374da792ea 0x21a643487769b53 0x340c28e840d1b15 0x19ac2a2854b0fae))))))) (q (q (q (q (q (q (w 0x1a6c27384930c5e 0x1f5e1bb88f710ce 0x225c25287d10edd 0xc0c18f80ef1162) (w 0x4e40b081310602 0x23b41bc837d06f6 0x362e1ce802f0066 0x13d4388849911ca)) (q (w 0x36b60c4883e9b57 0x23a40c6881d1b56 0x23c23ebc3770fae 0x2c3c3cc4dab8b12) (w 0x36be18082c8961f 0xdfc1be863f0f7d 0x33363268ccc9b63 0x23a23ebc4c70fad))) (q (q (w 0x11942a44db3831a 0x36de39087989b6b 0x10dc2584db98582 0x139c4744dbb895e) (w 0x36b66d688e89b7b 0x124c6de81891b39 0x13c438840dd81ba 0x36f627a87109b3b)) (q (w 0x20fa6dfc68d17d9 0x3743eb4dc18306 0x124c207849481bb 0x31ae63584928faf) (w 0x370e040818f0ff5 0x18ec0b381650d0d 0x22c45458641120a 0x370c09c81310602)))) (q (q (q (w 0x18bc1bb80dd1202 0x362c24c4dc39192 0x12144728dc30996 0x36dc15e4d8b86ee) (w 0xa8419581ad14ea 0xc0c18088971162 0xe7401788ed0272 0xdfc1bc8d8b092a)) (q (w 0xddc06e89011192 0x362e6cf889686ef 0x63440e4dc391e2 0x23a46d683771b8b) (w 0x26f21bbcdad027e 0x362a4dec8f710ce 0x309447e4d8b8b2e 0x371e2ea856e9b5b))) (q (q (w 0x284c6c9c8f71b25 0xc6c18b86869b93 0x372e27485448637 0x273a6e6c64113b9) (w 0x364c2a149cf890a 0x2a6454588fd0996 0x190418088b11517 0x2a2e3208a8a9b9f)) (q (w 0x24143208cf91b99 0xdfc1be84fb0a3e 0x18fc5e94cf98542 0x1e7439f871506ea) (w 0x16144788d9f0f4a 0x23f4145886511da 0x373c48286951b92 0x22c4150832b19f2))))) (q (q (q (q (w 0xdf41818301112e 0x240467f8bd386fe 0x232426380dd06ee 0x3726593856e99f3) (w 0xdfc1bd85d7130a 0xa7c18f8dae9b9f 0x1e3c39f87bf06ea 0x225c612828b0f32)) (q (w 0x373c47885850b16 0x22c431e869f11fa 0x241432083551516 0x2f4c1bf837d19f2) (w 0x131c06e890106ee 0x16146124a8b9192 0x373c6e8c8f119f3 0xd546e9c9010c82))) (q (q (w 0x13ec4ee87e30f22 0x37448086411516 0x362c4784dd59192 0x1e7c6ea88fd0b0e) (w 0x240432089dd0fca 0x2a2c27d88c901ba 0x2a2c67f89049517 0x240426388c917a6)) (q (w 0x2c92545c37701ba 0xdfc1bd85d71b92 0x1d5c54d4bd38c82 0x238444b8d9f0f46) (w 0xde41bd85950b2e 0x1d7653e875c9b17 0x23c26e4c69f0c79 0x225a6c5cd8b0b0e)))) (q (q (q (w 0x1e5c2c587571536 0xd546e78dd311e2 0x2404320837906f6 0x375e274883e9bab) (w 0x1f9c6ecc3550cf5 0x23c42eb856f0f42 0xdec6ea88e10b12 0x3756480864106fe)) (q (w 0x197422284cb0a85 0x1e543d987db0c1a 0x23b42d88c250f22 0x375447e4ddb9202) (w 0x374545881d1b16 0x3e42544d8b9192 0x1dc428c88e50953 0xdf41bd8dcd0fca))) (q (q (w 0x1e446e94dd59202 0x12a26eecdcd0fc6 0x2392254c37d06f6 0x139424c4ddf8a32) (w 0x36b62c28dac9bc3 0x17542b788f10bd6 0xb5c31f834d0d0a 0x1cb43c887150f42)) (q (w 0xdec3bb876f0ee6 0x367a6f1c37f06fa 0x35c26f2cc251412 0xdf41bd80f91bc6) (w 0x15bc31f8b729bc7 0xdf41bd8a070f7e 0xc1467f4b7386fe 0x2dcc3c78c250b26)))))) (q (q (q (q (q (w 0xa846f188e50a2e 0x232440e86951162 0x37a627487109bcf 0x124a6f5c0e5107e) (w 0x3640a48ded89d2 0x23c206cc4851742 0x16146f3c8fd1bce 0x6b46dc4def8b1a)) (q (w 0x165c6f34db99b32 0x23b46dc88970b16 0x378c4728deb1bde 0x37446488b10542) (w 0x241434a8a8b103a 0x3626dcc3771b16 0x36634a85170636 0xdec3d18a7d1ae1))) (q (q (w 0x369c3c74de386fa 0xdec2c388fd184a 0x379e2aa8da786fa 0x367c44b82ff19fd) (w 0x23946f18de711e2 0x1c463d40d981b2 0x23841458d9f03ae 0x164444b88fd11e2)) (q (w 0x18f417f858d0b0a 0x1a546dc80d911da 0x2a2c40e8d8b120a 0x232426380dd06ee) (w 0x37623b854881b3 0x326c2cd82890ff6 0x23b40fb837b0ad6 0x2a2e24284ac86ef)))) (q (q (q (w 0x31ee2568057095d 0x367c47885871b59 0x1d443a78791140e 0x27f4470807107b2) (w 0x23241bc837b090a 0x14ac63d4d8b81b2 0x281c60b8905090a 0x23c447e8c250f1e)) (q (w 0x164c2c5859711da 0x3641bd8d8b112e 0xef43eb80149b17 0x121463d84b1098a) (w 0x23dc6c5881d0222 0x367400a4d8b81b2 0x131408884b1077a 0x5226d6c48518f6))) (q (q (w 0x442a9831913ee 0x362c2428c7b098a 0x23a218cc8f701b2 0x1e8c3ab8aa70a32) (w 0x164c47e88971b3e 0xdec47883190b1a 0x27f44708c7b1192 0x362c6d6881d090a)) (q (w 0x174a18cc8f701b2 0x59c25845538822 0x121463d83190782 0xef4259431981b2) (w 0x121463d49fd823a 0x2dce5b98904954f 0x2f4e47e8bd31209 0x175c1aa8bbf0add))))) (q (q (q (q (w 0x1a6434688fd120a 0x36b61aa8dce9b17 0x362e1bf837b1b15 0x376a6dcc0550961) (w 0x18fc1478de38b0a 0x119447e86830ff6 0x13b400a84630be6 0x5242a2854909de)) (q (w 0x1a5418d801111ee 0x147c06c86951432 0x20746df8da69bcf 0x369e08481650b0a) (w 0x114c2ac89710c0d 0x162447688e10b62 0x1a2448085d50b0a 0x23f41bf83791b7e))) (q (q (w 0x114c51b4def8b0e 0x225c47087910516 0xde42c585890ab2 0xf6251bc5b106fe) (w 0x17414584531746 0x162402d889711c2 0x17542bf857d0b16 0x23f41bc837b14b6)) (q (w 0x1614476457d8b0e 0x15f42bfc901146e 0x23f46d38def02d2 0x1a342bf41698b0e) (w 0x23f40b48de711d2 0x239406c88c90b0e 0x5a66f388e90632 0x16244708d7f16bd)))) (q (q (q (w 0x13ec2bec37d06f6 0x23246f388e902d2 0x15f20b4c31911ca 0x25dc6b8457f8a06) (w 0x20744bbc07107b2 0xdec17f8301112e 0x376a51bc37906fa 0x1e3c145899f1486)) (q (w 0x16142c58dd3112e 0x240447e864106aa 0x15fc474869b0d3e 0x1e3c67c457f920a) (w 0xdf448086410f7e 0x522521c2a106fe 0x10542e9822509ea 0xc7c337866d0986))) (q (q (w 0x1e3c3908db1057a 0x23b40d68a750f32 0xde42c58585112e 0x22c452182a106fe) (w 0x89631e85ff146e 0x2384112858711f9 0x5a4482857f0b12 0x239406c80111192)) (q (w 0x1e5461241698632 0x105655588fc844b 0x240447e86411b59 0x1a5434d869f120a) (w 0x290e28e85408aff 0x2d7e4ca85611a05 0x139c478857f11d6 0x171c1cf4ba391d2))))))))) (q (q (q (q (q (q (q (q (w 0x139c4ca8d030b8a 0x15fc1e580091746 0x525d1c8f111d2 0x152c262843108da) (w 0x4240bf4cf98a8a 0x152422283d49b4f 0xdec6b887730eaa 0x207428e837906fa)) (q (w 0x147405b83171b4e 0x139427480150292 0x15fc00888f70986 0x147c5e944c391d2) (w 0x23dc2a28cf909f6 0x15fc5d189010986 0x130e47288f111d2 0x2e8e3418cbb0d0d))) (q (q (w 0x2f4e3d2872d1489 0x175c6e785790c46 0xd540eb837f06f6 0x166447e8579912e) (w 0x23c426188e10b2a 0x232406c831902d2 0x165467a8ba299f3 0x225a6d3c51f0c9a)) (q (w 0x16542cc88fd1bca 0x24146d38dad8b22 0x130c470857f19f2 0x232418c80d911d2) (w 0x35c2261c16911e2 0x22c267cc37d06f6 0x4d40eb83011582 0x33e440e807f0212)))) (q (q (q (w 0x1e943d1870514fa 0x23b447e88971b3e 0x3642c885950b32 0x23c4464831911ca) (w 0x91c4de4da782d2 0x2ac06480cf0636 0x13ec48287fb11fa 0x111422a845300ba)) (q (w 0xf541ec896114de 0x367c3d1875714fa 0x91e1bc837d06f6 0x207418dc3030c79) (w 0x35fc3b949bd99f2 0x23841238897137a 0xc6447280d91b4e 0x130c0b488f11192))) (q (q (w 0x26f62818dcc848f 0x105467cc693120a 0x29f448087550fd2 0xdec6b88d7d0ee6) (w 0x33e220ac37906fa 0x24144808a6f13a2 0xdf41bd86930d32 0x1fec47988ec9afb)) (q (w 0x1a344808d2b0b26 0x29bc4824d7f8606 0x1d5c4ba87bb1afe 0x207422983d50e9e) (w 0xde41be837b082a 0x238220acd7d11fa 0xafa20ac4150b32 0x114c6714d7f8542))))) (q (q (q (q (w 0x24143468dad11c2 0x1e8c3ab8a7d14de 0x225c6be88fd1b3e 0x23c42618247082a) (w 0xdec18c88e502d2 0x36606c88c906fa 0x31ea0b4c48513a9 0x14644ed42478c5e)) (q (w 0x10562628a188633 0x364a261c4690a85 0x122424944c5802a 0x276e00a8d9093ab) (w 0x131623188f70989 0x150a4edc8f713b5 0x14544ed4a198a3a 0x10cc3444d7d8a1e))) (q (q (w 0x144c4ed4d918862 0x2cb26d3c51d1b27 0x18bc3354db1890a 0x10242068dd38922) (w 0x276c2438a109bcb 0x13942a14a119bca 0x13ec6ee89009bcf 0x152c1aa869f11fa)) (q (w 0x33fc4828de709ca 0x13942a5869b0602 0x240454c88fc9bbb 0x1a5434d869f120a) (w 0x13946ee88b10a96 0x12a407c88689bbb 0x24141aa8ddf0542 0x13ec464881d0a3e)))) (q (q (q (w 0x377e272854a8953 0x24126e7cdcf11f9 0x377c34a869b1baa 0x37566ee881d09f6) (w 0x218c143828b19b9 0x2a42002c00511ea 0x13b42a14a91865a 0x377440e8dc119bb)) (q (w 0x23c26e0c8c91baa 0x20726eac5871b3e 0x15046eb83010306 0x28de51b88e51afa) (w 0x367c478858911c2 0x13a42a54d7d940e 0x1c8415e8d871baf 0xa8453a81ad0f32))) (q (q (w 0x16144768d7d1162 0xdfc1bc8d9f11e2 0x35f65038dc11192 0x12a45b9cc1716e5) (w 0x22c447888ed0542 0xc0c17f858b0b26 0xdec31e8d7d112e 0xb5a6beca071192)) (q (w 0x377e1508ddd86aa 0x3e46ee4de781f2 0x15e26f7c303103a 0x24126f8c8b105fe) (w 0x13bc6c34df39426 0x37ac2a08c25057e 0x37bc40e88e50952 0x1e3c38c83030b26)))))) (q (q (q (q (q (w 0x15bc3d2872d1afa 0xdfc1bd8df30bae 0x37cc2bc88c90542 0x37cc4648df11192) (w 0xa3c22b860a8af3 0x15e62bc863c9b0f 0x29d44588a370c79 0x162c47088ed112e)) (q (w 0x15e447885890b0a 0xdfc1bc8d7d0f1e 0x23822bccdc11192 0x16542c6837700e2) (w 0xbfc1808897103a 0x367c5048a7486ef 0x16342cb88ed112e 0xde46d383771162))) (q (q (w 0x23f42c388f106fe 0x18f44648dc10af2 0x24043208dce86ef 0x225c1458dda8af3) (w 0x132251bc5850b16 0x28dc4784d7d89b2 0x19041aa8da70af2 0x1a7c482890111fa)) (q (w 0x37041bb86950d36 0x13644c443779192 0x369e2458c7a946f 0x23c26d5cdad1b55) (w 0x81c6cf81cf0b06 0x1d643a78705140e 0x1fec146806f07ae 0x10cc21788fd11c2)))) (q (q (q (w 0x276c262845f08ca 0x23241bc837b146e 0x374251bc377088a 0x1d3c3c88a071b3e) (w 0x1fec03783d70ea2 0x117c23288fd11c2 0xde41bd89db098a 0x35f26d6c659088a)) (q (w 0x36451b862d0c66 0x28de46483771b5a 0x16142c1862d11c5 0x81c6cf81cf11e2) (w 0x1d643a78705140e 0x1fec146806f07ae 0x10cc21788fd11c2 0x276c262845f08ca))) (q (q (w 0x1a6c222837906f6 0x35f41fa8a109afb 0xddc06c88c909ce 0x284651b89010d36) (w 0xddc50884311b25 0x240426d88e29423 0xfd45d189051532 0x8943154a3791fa)) (q (w 0x164c51b863f0c9e 0xbfc45882a10b16 0x165c47e837f06fa 0x284444b88c90a26) (w 0x162c47842258c7a 0x24146b985790c57 0x15e634a869b0a7e 0x23242898597044a))))) (q (q (q (q (w 0x896508889706ee 0xf5c3a78a0716e5 0x22c440e82a100da 0xde41bd82ff0606) (w 0x162c478859311da 0x23843fd85790c7a 0x117c218846511fa 0x232411289db098a)) (q (w 0x284444b8377088a 0x8963ab8ce280db 0x15e62b784c58f46 0xbfc18184a91161) (w 0x102c6f244a98c7a 0x23c42c28c251423 0x1d3c3c88a071b3e 0x225c03783d70ea2))) (q (q (w 0x23241bc837b0952 0x23f423488e1088a 0x1b423787fb08da 0x1b4205854506ee) (w 0x378c47843d786ee 0x2404320828f0afe 0x1a5434d853d120a 0x11bc47e87fb07ae)) (q (w 0x23241bb806d08da 0x1b46c288e880db 0x16246e143778eaa 0x1e841bb88e10b32) (w 0xc046e243779192 0x18f41ebc06d11d2 0x1e446cc88b10953 0x23c44768d9f0f3a)))) (q (q (q (w 0x16642c48591112e 0xc0431e453d9192 0x114c2628d9e8aff 0x1b4474853d11c2) (w 0x8943cb44c59192 0x23c42c288ed14ea 0xde425488b1098a 0x14f4470845306fe)) (q (w 0x296a112c06d11d2 0x15bc48285d51932 0x1e445038c25182e 0xdec67187510e9e) (w 0x14f4470845306fe 0x164c476806d11d2 0x89444b858b11e2 0x30943268d348953))) (q (q (w 0x1d443a78791140e 0x23945378ce3120a 0x162c2c988f10952 0x23842298225112e) (w 0xdec1bb87730a7a 0x1b4474837f06fa 0xdde145860a844b 0x1a842be8d8b11e1)) (q (w 0x1b447486750a06 0x12a646482250bfe 0x2322262c32b0579 0x2414112868d1b56) (w 0x16146e1453d8952 0x1e445038c250b26 0x15f667187510e9e 0x1b447488e108a6))))))) (q (q (q (q (q (q (w 0x12a4482868d0a7a 0x36ca254c8c9044a 0x19642be453d80da 0x19644648dab1192) (w 0x114c6d588e08afb 0x23a446486590afa 0x13ec6c5457d80da 0x23c424284ad0ff7)) (q (w 0x15f448082250b12 0x28de25488e51192 0x193c26f87fb0991 0x121451b83b313b6) (w 0x3642c488f102d2 0x15f448084a911ca 0x15e206cc8c9044a 0x12a61bf837b0bae))) (q (q (w 0x188c14080051489 0xd5433d8c690c16 0x180c2ac40059192 0x18aa2bcc37f06f2) (w 0x36447084530952 0x15f4480868d120a 0x18ae03688e9044a 0x6341eb81331039)) (q (w 0x18ac44b8a751162 0x1614476837f06f2 0x23c467187510f22 0x23a447084530952) (w 0x1a3448280d900da 0xf5e112857d1202 0xdd415381890441 0x23d44318a7505ae)))) (q (q (q (w 0x23a4464837f06f2 0x162c44b422180da 0x16d41eb80ef0442 0x161447685790c1a) (w 0x267c3dd80050bbe 0x1d5c39f872d0f22 0x338c3ac87510e9e 0x114c25488f106aa)) (q (w 0x36403688e911c2 0x240434689051192 0x207a002c2250afa 0x15fc45840d9811e) (w 0x37543ce879114ea 0x165c44b837f1192 0x1447e858d11da 0x43451c422186f2))) (q (q (w 0x33e427d88e5044b 0x1a4c48089051b9a 0x1e843f382210d32 0x23242cb88971baa) (w 0x1447e806d11d2 0x1b60eb86b8800b 0x886238809f01a1 0x16002853d1039)) (q (w 0x12b21ebc68f1999 0x122c257453d878e 0x15f60898a388af3 0x4da315c2b305d5) (w 0x43c68947fb80fe 0x23c61b382ee9193 0x19342e2868f0cd5 0x23d6346863c8b8b))))) (q (q (q (q (w 0x7d24edc6930c79 0x28de13681131696 0x145b9c2fb178d 0x32662738490984b) (w 0xdd2666c02f0269 0x36409a4ce384f6 0xdfc1bd8c1481b3 0x33e637b81e2982b)) (q (w 0x29b617881bf14d9 0x2acc18ec3610639 0xa6414a82310caa 0x12bc1e08cc08533) (w 0x27c0ad4cc18966 0x34c5304d1389da 0xb5467082d9069e 0x28fc29a8a5c9a6b))) (q (q (w 0xfaa6b9c3550c82 0x77a6bec4070972 0x36162b7857504be 0x113c32e840307a9) (w 0x11845dc4d8b8b6e 0x5400c87c29b27 0x5226cfc82d001e 0x1a445984149862e)) (q (w 0x11a400a43178c5e 0xd7c56a4dab88be 0x3e44c882d69b5b 0x8c26d9c97512fa) (w 0x19ac1288dc1861a 0x3c6574dc38cde 0x1acc6be4caf92a2 0x198415f865f004a)))) (q (q (q (w 0x42c1764d7d857a 0x13cc2708cae9b8b 0x1fce3f982be9b9f 0x4c2673c48b19cd) (w 0x5240bc4dd18212 0x190419a8a2e9bab 0x3f460e81b4945f 0x1c3c38586af0de2)) (q (w 0x378e11e86629bb7 0x9de13b84410bf5 0x27ec1998de30579 0x1c8c5ff4de392fe) (w 0x221c447828b148a 0xd542818a1e9bcb 0x37be0c688729bd7 0x1754437852b0d11))) (q (q (w 0x2e7c447834d01f2 0x281c5228d6f05b2 0xa2c5ff86fb12fa 0x16542c4888710f6) (w 0x2ffa6f8c199032e 0xe9c14585750f36 0x16142c6887b110e 0x13126f9c19b032e)) (q (w 0x4ca262c1950332 0xbec0994df5821a 0x140c51c886e9bef 0x217c1aa8a5d09f6) (w 0x19040cc81971bee 0x37ee54983dc9bf3 0x7fc6fec05d0261 0xa2c52287290d4a)))))) (q (q (q (q (q (w 0xc0c17d885710be 0x4cc0ca8199032e 0x1fc404588569bff 0x221a700c28f0516) (w 0x37e444586991bfe 0x7fc52484c49bf3 0xc04181885b10ae 0x38040998195032e)) (q (w 0x222c349888700ba 0x4c46fc888f0d1a 0x221c6ff888e9bf3 0x37e4439869f0d2a) (w 0x37fe39b83749bf3 0x65c522835512fa 0x2a1442f4e038332 0x1a940ff4a858216))) (q (q (w 0xb64043872910ae 0x42c081885f0e9a 0x3bc0ca8199032e 0x2a12702c04b00ba) (w 0x1904086886f0a06 0x1a4c4458873111e 0x380444386990d3e 0x2a160cc81971c0a)) (q (w 0x131442d83010271 0x223c3468e019116 0x29f439289fb1bd6 0xb6439687eb0e56) (w 0x3802702c199032e 0x27ec70288730d36 0x217c43782d90e4a 0x6640cb810b021a)))) (q (q (q (w 0x2a166fc8a8501de 0x37e644789e1110d 0xe9c5da89c1094d 0x38161458bfe9c03) (w 0xcec1644e078e0a 0xaac0c9888106c6 0x175c43d419385ea 0x63408588129c13)) (q (w 0x64c566869b10e6 0x37e20c9c2f50c7a 0x37e60cb86950d3e 0xa2c58e879b0ae1) (w 0x29b42c8885710d6 0x65c6fc85d710ee 0xc7c0c9888b0336 0x223c17a82ab0592))) (q (q (w 0x29b634f88870d2a 0x29b6536858510f5 0x16c45b68a291845 0x221c3208a6d10ee) (w 0x222c34a869f111e 0xaac164831f0326 0x29b617a863d05ea 0x37ba6fcc2f50c79)) (q (w 0xe9c2ba4a6d94da 0x38360cd81971c17 0x383e5368bd51025 0x19ec708c34d162d) (w 0x175c2b887a10fce 0x1904709c19b032e 0x2ffc5618c229c2b 0x215c43b828b0b62))))) (q (q (q (q (w 0x21ea561c58b0b0a 0x1a7c4438ac31c2a 0x204c17a82ab0c7a 0x222c707888f14da) (w 0xe2424a4e158326 0x1c542ae847d1c2f 0x66c0ca81990f22 0x347c51b8acc9c33)) (q (w 0x15d443783a10226 0x21ac70c879d1c1a 0x165c2c6859510ee 0x66c0cb8e13110e) (w 0x29b440982f50556 0x21ec0c9888b0c82 0x334a51bce0f111e 0x385451b8a6d8b0e))) (q (q (w 0x64e17a81931c1e 0x16c46118a290cb9 0x65c6264a3790ee 0xbc44814c4d832a) (w 0x347e320888e9207 0x221a707c477019d 0x175c709c86b0b2a 0x66c0cb85711c1a)) (q (w 0x386e273866a9c2b 0x379270ec6370595 0x6640cb869d0d22 0x223c28f8a029c3f) (w 0x65c37d897d148a 0x643a64e218332 0x12fc3a6c00f002a 0x15242a5843f082e)))) (q (q (q (w 0x1fc423b8e0f01a2 0x221c02e827b0512 0x38847028c3f17fe 0xbf442b8e1f1102) (w 0xbf60c9885f17b2 0x1a6c2c88df110ed 0x64c42f82fd1026 0x36fc1a68d6e8fe3)) (q (w 0x664522888f0a3e 0x1c410286fb12fa 0x6540cb87f110d6 0x64c42f82fd1026) (w 0x215c17f8bd885fb 0x383443542fd85fa 0x1fc62c3859510f6 0x223a6f8c57f1025))) (q (q (w 0x17542eb834d15aa 0x204a707c5711ade 0x18f41808e1f831a 0x301a710c2fd10e6) (w 0x2b52711cd6f069a 0x388c43745eb8bd6 0x291416c888f01f2 0x19c2711c199032e)) (q (w 0x3882712c5af063e 0x381442b4e278d1a 0x175c34c88869c53 0x291439487a10ae2) (w 0x38ae0cd8199032e 0x38b61aa87291add 0x182c145858b10ad 0x1edc2c4886b08a6)))))))) (q (q (q (q (q (q (q (w 0x221c17e88731c5a 0x64c42f8e210d32 0x1c4c39983369c5b 0x1cb43f58a0b0312) (w 0x6640cb8a451c06 0x21fc431821f0436 0xbf443986590572 0x16cc0c9885f06aa)) (q (w 0x221c2ee8c230c06 0x161443b8e210d32 0x1cb46b7421b9c5a 0x217c1aa821b0f32) (w 0x223c715887b0326 0x38840c9885f1c4e 0x1a3434c8de48437 0x15c210fc199032e))) (q (q (w 0x241cf42fd977e 0x161c5618886866f 0x218e10d888b0e67 0x3bc44783a11715) (w 0x281c16c8a450aea 0x66c0cc819712fa 0x1c41458e1290ff 0x1bec1028ac397fe)) (q (w 0x65c431887b10fe 0x215c0c9885f032a 0x218e180881305fe 0xd5443fc7270cf5) (w 0x65c3208a451717 0x222c0c9885f0332 0x218c6f74bbf8436 0x204a431c3011026)))) (q (q (q (w 0x33fc439818d1b1a 0x386443b4de590c6 0x218c31e86a10b1a 0x86c445888f0c82) (w 0x223c52287250a62 0x6640c9885f1bca 0x38244434def832e 0x21cc31e869f0e66)) (q (w 0x37944478bbf1bde 0x218e431821b1116 0x223a5dfc4fb1649 0x6640cb8cff148a) (w 0x223a6f2c19310be 0x1ccc43d8e1519fe 0x222c6f287290f42 0x1cce431886f0436))) (q (q (w 0x1ca43528ac3187d 0x215c40980f905b2 0x65c39982ff0602 0x21bc0c9885f0332) (w 0x381c3cc473390c6 0x21dc561c5b10ab6 0x16542c88857110e 0x222c0cd81950b32)) (q (w 0x210437e4c3f8436 0x66c0ca8ac29083 0x37c2561c21b1116 0x223c16c869301f2) (w 0xe9c3d286b90e5a 0x221c2c3887b1c1a 0x65c6f988771586 0x21ac0c9885f0332))))) (q (q (q (q (w 0x21bc3998873187e 0x2d3c706419390c6 0x221c43b887b0b62 0x215c2cb85930b16) (w 0x65461f886b0326 0x21bc10d888b0336 0x140c33c419390c6 0x61441a421b8c82)) (q (w 0x216c4fd84c48d73 0x16c444347338326 0x164c2cb88771846 0x64c262885a90c7) (w 0x13cc270874c9587 0x3814443474d9102 0x215c56088769103 0x65c2cc8591169f))) (q (q (w 0x124a61fc19310b6 0x162c5a74de588fa 0x21ac706887b0b0a 0x64c42d8197187e) (w 0x2d3e399879d0dfa 0x2d3c3f8c7f1110d 0xaf25a7c7330f3a 0xc7c5004c3f8e42)) (q (w 0x106412985d29403 0x37c66f9886a9bdf 0x20d26f9c2fb17b1 0x2a3a701c66f09ea) (w 0x380a547c503074e 0x27ec15e831f0652 0x31f46d24e038e4a 0x18f2702c83509ea)))) (q (q (q (w 0x382617d8e07950a 0x387a6f8c5911be1 0x1e6c5da4e0d9c12 0x161c435887b189a) (w 0x21cc34d88eb0b2a 0x65c6f888771c1a 0x38244098b4f1116 0x16bc1c48e049c1b)) (q (w 0x308c2ae80e5063e 0x1c843c882c1057a 0x21ec5da87a50f3a 0x164c2c5886b10ee) (w 0x6540cc81970b32 0x222c0c9885b0336 0x383442b4c23969e 0x381670488131846))) (q (q (w 0x308c40983031c0d 0x2ffc1b682bc9847 0x1cb438287211ade 0x64c42d81950332) (w 0x308c42b8e0510be 0xc7c52587f09adf 0x6640cb862f0cda 0x217c6118857043e)) (q (w 0x1e945a7888b1c0a 0x35bc3cc855b0b5e 0x64c42d81950336 0x1e642ae8389092a) (w 0x87e0cd81951ade 0x215c10f8df110ed 0x10c42a5421f9846 0x1c5632387148fe3)))))) (q (q (q (q (q (w 0x8142ae83cf0ae9 0x1c7c50386a50f2a 0x66c0ca81970e32 0xca44fb8834969f) (w 0x2d3c26282bd1116 0x161c43b886b10f6 0x6540cc858d0b2a 0x21bc242819310b6)) (q (w 0x165c42b44c5843e 0x37ec62644c5898a 0x28da5a7c45300e2 0x21ac2c88c131a3e) (w 0x13a44458873169e 0xe2426584f50e9a 0x39424a8493106a 0x1314443819310b6))) (q (q (w 0xb0410f886f090a 0x64c42d81950332 0x1a9426288808e9b 0x218a3a6c74d0e3e) (w 0x222c435cac31b6e 0x193470148818d1a 0x217c435888b1c46 0x664440863d05f2)) (q (w 0x216c3a68857032a 0x1ae4439486b8326 0xe242488c9909ea 0x1e44431855d1116) (w 0x223c2eb85710f3a 0x162c43b887b10d6 0x65c3a688570b26 0x1314443819b032a)))) (q (q (q (w 0x1ae610f886f090a 0x1e743c88e170ab9 0x21ec44785d70ae2 0x164c2c5868d10ee) (w 0x66c0ca81970636 0x21bc24284c5110e 0x65635c8813043e 0x1d3635c8e091025)) (q (w 0x21ec5428e0f10bd 0x25f450385850e9a 0x2ffc52586fb10ee 0x65442b828b0652) (w 0x6640cb89f7106a 0x221c0c9885b0336 0x87c4378485098a 0x222a0c9c6b91026))) (q (q (w 0x38a20cac1931586 0x65438f879510c6 0x131444387330dfa 0x8120c9c1931116) (w 0x12145e1419580ba 0x666209839e832f 0x20720cdcb271649 0xdfc2a8421f984a)) (q (w 0x154617a8bbc898b 0x26222f5c68f0bd5 0x4469346b989be 0x1d363268c108e67) (w 0x32122e1c59f0b85 0xbd46a5481387fe 0x109e2848426903b 0x1d3241ac4891915))))) (q (q (q (q (w 0x1124213474d8d1a 0x215e2a78a74884f 0x216e27a899313e9 0x1ae0358a5f1041) (w 0x298242fcdef02c1 0x96418380d31886 0xb6410082c1057a 0x1cb4382872114e2)) (q (w 0x9660c981d70542 0x96410082370579 0x75c15087050e42 0x9843558200846f) (w 0x9665fc81d7188a 0x9c62180d30d5d 0x25f4160855d05b2 0x1bf437d89fb0f22))) (q (q (w 0x153c16880050542 0x1aae0c981d7035a 0x1c8411b801f0581 0x8de16880050542) (w 0x8c1e784050721 0x8dc3cc855d0ab6 0x1c3c3a386ab040a 0x9642a781d70aea)) (q (w 0x2fe42d081ad0542 0x120c3ad42598326 0x1d041c844838c96 0x1aae202864b8ebe) (w 0x96435584831869 0x156c1e784050472 0x1411b87990aba 0x2fe42d08c8705a2)))) (q (q (q (w 0x15d4102803f0402 0x8de0c9854f03ae 0x8121e7c1b30581 0xb62241c1d900be) (w 0x3cc25246ab83ae 0x353a3adc3a70902 0x8241ed855b04f6 0x218e35287550f2a)) (q (w 0xc1e183830905a9 0xe7a435caad0ae1 0xe12437c0350aca 0x4e40998b4d0096) (w 0xe9c2b748738c6e 0x4b243dc54f10ef 0x24f4632488181f2 0x222e01e81de910f))) (q (q (w 0x1e22447c0f30945 0x14324fac111020e 0x129251bc7090efa 0x16cc2ac4a5f874e) (w 0xb62530c6250716 0xb62542cbb51926 0x4ca154c0fb0552 0x29ac5b64aad820e)) (q (w 0x42408187c49587 0x2ef66988d6a969f 0x2ca25ffc5d504f1 0x2452594c5830b52) (w 0x35ca608c45908aa 0x1512609c2a10656 0x1a3452d47f18fe2 0x95c12f860a9847))))))) (q (q (q (q (q (q (w 0x30d63c887ca984b 0xdd205cc3690171 0xd541508c459962 0x9cc1278dc0989b) (w 0x5ec0bc815b02ba 0xb540218100849f 0x23bc41a427385ae 0x191c283867891df)) (q (w 0x141c28489ee98cb 0x1cfc1ba4c858326 0x11940074c878fba 0x1a4461b4c8b88de) (w 0x17960c985e49963 0x2ce25a2c1931689 0x64c3fe4b398326 0x2fae0c98bea8ffb))) (q (q (w 0x1a9a351c1930d45 0x64c35946a78326 0x1aa60c986a88d67 0x1c3a357c1930d5d) (w 0x64c215470f8326 0x1c2e0c9870a8857 0x1b42356c1930d59 0x64c47d46d18326)) (q (w 0x31560c98c5491f7 0x31d24f7c19313dd 0x64c0034c758326 0x3d60c980f4800f) (w 0x34d268fc1931aa9 0x64c3f94d278326 0x34c60c98d7c8fe7 0x21420c9c1931bb5)))) (q (q (q (w 0x36f44254d359b7a 0x27bc1c585589a97 0x1abc37c81e09a9f 0x35be357870e9aab) (w 0x22726b9c3ab0ae9 0x85a6bec91d035a 0x175c17e4dc18116 0x1abc3794ddb8a9e)) (q (w 0x1bdc0ef46f3836a 0x114c50b41df8e16 0x37c6229860a9bdf 0x6400780150f89) (w 0x1acc1f54dfb9262 0x111c1d183d49c07 0x38163138570888f 0x178c1ad887f14e1))) (q (q (w 0x6b4160487f83b6 0x382620583e49c0f 0x2082706c6310cd5 0x5825e0c82f1782) (w 0x1562128c25304a2 0x1de426b4253966e 0x943794b378e0e 0x278a379c2bd057e)) (q (w 0x8ac1a349e38d4e 0xbc45504e0f8446 0x140427e875e9c27 0xba40f282b09c2b) (w 0x2e52158c2f905da 0x1bfc3f24e1985e6 0x2dbe0e78b6e9c3f 0x388615080f905ad))))) (q (q (q (q (w 0x388e2d385ad0cd9 0x16a462d8b6f1639 0x140c4b54b6f8b56 0x38a60d682089c4f) (w 0x34cc1648c611a0d 0x38ae09b882c9a0f 0x29c2711ce2312a9 0x3f47014e2d83ae)) (q (w 0x19044c24e2f81f6 0x38ce2eb8a1a9c63 0x38d658e85911225 0x20b2599c1a51665) (w 0x17471a8e378272 0x14f271cc8a7040e 0x27ba71dcaa7090a 0x1e6c71a4e3d8b72))) (q (q (w 0x21da71ac5d70aee 0x169c70d4e3f8c4e 0x8fc12c4e1b8b5a 0xa8471682bd06b2) (w 0x1bec503897d13f6 0x6b437e87910ab6 0x35441744e418a9e 0x47c1764d5185ce)) (q (w 0x2c3c2ad4e4391b2 0x39067208200961f 0x2dba722c3a707a9 0x1ef43da870514b2) (w 0x2a8c1734b6f8c1a 0x81c10481cf035a 0x82452482bc9547 0x39260d682a11c8f)))) (q (q (q (w 0x392e4aa8da5109d 0xda726c5b10c11 0x128a727c099073a 0x1540f84e5181f6) (w 0x2d2e02a8b4a9ca7 0x129a72ac4e90a85 0x37272bc5031af6 0xbcc16540dd8a32)) (q (w 0xcac7114e598556 0x8944914e23863e 0x13ec0c68503105a 0x89c2c3829c844b) (w 0xb3c4604e5b845a 0xcac1948e4a9cbb 0x392e18f85a70b5a 0x12ba72dc58b1cb5))) (q (q (w 0xd5c4c24e5f941a 0x398e72583749cc3 0x8fe11d823f0ab5 0x2582732c18d1059) (w 0x399e4ba899f12de 0x24c24e6c9cd06e9 0x3902734c69f031a 0x2faa720c1d7035a)) (q (w 0x24f2735c2a3054a 0x34fa736c2bd035a 0x14ac4914d3f874e 0x3f45be4e6f9a7e) (w 0x75c7374b7d875e 0x396c4a384fb11b2 0x1a12737ca0712ea 0x39c62d485ad06ce)))))) (q (q (q (q (q (w 0x6b431e83011181 0x39bc0eb86fb0402 0x251c13d8e7111b2 0xa742c6893d1cb6) (w 0x1a0c116822703ee 0x63441685a90b5a 0x7dc14e85ff16b2 0x38aa737c22d044e)) (q (w 0x8540b98e2b831a 0x16b434186850426 0x39be73788a70b52 0x84c71bc18d1c6d) (w 0x89c116829d042a 0x1c2a10ace6f0c32 0x328c3454e6f8de2 0x85434a89309947))) (q (q (w 0x39ce1b38b309ce3 0xb5273ac34d1b41 0x147c3414c3d987a 0x8544988e711cef) (w 0x347a10ac5a90b5a 0x11fc1c7838b0bc2 0x281c250855d10f6 0x1bf437d87730f22)) (q (w 0x1c40d6820910c6 0xbec17a882d1182 0x9ec47b859d0b52 0x1864453821512b2) (w 0xe9c2c6893d0a9e 0x89c14e85ff16b2 0x218e72d8947045a 0x230403883011059)))) (q (q (q (w 0x251c13d8e411936 0x2d744314c9b9cb6 0x8544ac8c9b11b2 0x24f430d8619114e) (w 0x17fc5ac83a70b1a 0x251c1168227053a 0xa7430c863d1cb6 0x1faa30dc22d044e)) (q (w 0x29bc4b78e4b187e 0x1cfc7314b5d8a06 0x23040d68b5d0eee 0xbac1a6829f0556) (w 0x1b446c827b05da 0x251c10a8959074e 0x42c7324b5d9cb6 0xe9c03688d916ba))) (q (q (w 0x396c4a3821512b2 0x186c498858d127a 0x89c14e85ff16b2 0x236443188a7045a) (w 0x186c498850300da 0x256472d8947074e 0x17fc5ac88a7042a 0x186e1168227053a)) (q (w 0x186431e82fb1cc9 0x218e1168227053a 0x634460857f1059 0x9ec43188d91c82) (w 0x18644538e5b128e 0x89c14e858d127a 0x218e10a8959045a 0x218c49880dd0535))))) (q (q (q (q (w 0x8b4113829d0c32 0x37ba06ec61b1246 0x25545ec8931044a 0x24f4109827b1c66) (w 0x175c2cc89130b26 0x256406e859712a2 0x89672d8947042a 0xa6e1a683551c85)) (q (w 0x84c10a8959044a 0x1a6c70d421381ba 0x24c42d88955044b 0x281c3d88df10c12) (w 0x1664489827b10ee 0x175c2c9893d0a9e 0x256406e859712a2 0x37672d8947042a))) (q (q (w 0x37606e82131245 0x4c2109c0710411 0x33c210ac4b11a1e 0x82c0fa461b869a) (w 0x1646b3420b809a 0x36e2431c1f503e6 0x281c69f4b5d80b2 0x10ac3d74c9b92ea)) (q (w 0x33c602c83c68f5f 0x372687c5db13dd 0x186414e420d841a 0x36e6116820d044e) (w 0x20b470dc2fb0c79 0x2ed43d28705163a 0x2d6449e88631246 0x251c13d8db90b1a)))) (q (q (q (w 0xa742ff88a7039e 0x8b410681f3044e 0x2e7a06ece5b01ba 0x37fa106ca810f36) (w 0x39da113c97d0516 0x19fa431c5a90b5a 0xd546bd89911132 0x1bca6dcc50301f2)) (q (w 0x38b415f82d701a6 0x2a445b681dd0542 0x1cb4320832b1506 0x1f8c4bf87eb0e42) (w 0x1be2379c3551c62 0x297237ccd850d5e 0x35ec72b89910ada 0x3e41aa8db90a06))) (q (q (w 0x36e62668b389b0b 0x15c26ffc6370925 0x1e443cf8d6b03f2 0x392e27d8e3a9c87) (w 0x1f6c5038793197d 0x32fe2a787d30fb2 0x395e4b0862510ed 0x86c3f287710f3e)) (q (w 0x140c29b421b8a06 0xdb44c24e5b88a6 0x1ec43f38b6d0c12 0x1e7450387a112fe) (w 0x398e32085d70b62 0x38da738c9ed10ed 0x38de0c788090116 0x39de2ac8abf07a9)))))))))) (q (q (w 0x38de0c68e371059 0x24c273cc64313dd 0x18f434a8e379c6e 0x1a6c71b4e7b914e) (w 0x181a71bc8a70c7a 0x1e443db8559079a 0xa6c71887e30fce 0x21ec5cf8923039e)) (q (w 0x25542d88e63182e 0x39ec4ac85d71c6e 0x24f448989510a9e 0x164c2cc8597128e) (w 0x230214dc8a70b16 0x38de18f832b13f2 0x73dc10b1999 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(3,19949194611137382822494212),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(40,113260906021007),(53,900803498021822473),(54,38387195238940657773371433),(92,1148539964663128218),(93,105014636109975),(107,124824616366432827151122451),(108,68916188137913343383117974),(110,1925297),(120,1396149973036507155),(122,14647012062339038109700),(164,981889732597473426),(180,139102650998985),(201,28317776298909169624835092882556359134184931999748),(202,1333140808999944228),(203,16980386007),(204,1026930679424852100),(205,13245334269153927553118),(218,10773348923201055662084),(219,10773348927599370608644),(227,810742502202318980),(228,1026915284316102788),(229,1026919682362613892),(230,1026919682631049348),(239,262460819745340580137078677510),(240,10847144907794660253702),(241,10847144912193109417990),(245,8523251547150365376687),(248,819750800968704134),(249,1035927981531660455),(250,1035923583082487942),(261,1035925232752582793),(262,33249260523574189116170278),(265,10920801280799883427865),(266,69521167673662057521291414),(269,38388006954235494054682697),(271,548888),(272,8892253978219175354504),(274,16980467937),(275,1400681610680434729),(283,59488956659663841706005026728650768388),(287,1603336999258267693),(288,130870204740245898366582796),(289,1080961229026295973),(291,138003609215111),(295,70730351792705522761941142),(296,130306893258909),(297,32644723813290777401393160),(300,886396201694690895436865437737),(305,128452426897000134244352014),(309,8301971695703124467847),(311,4612194980714175078438),(313,767606847874518221259964350482),(315,131957436235919),(332,631422266450067196952605597841),(333,15772090408),(340,1396163716931960851),(344,70729171034457117501440150),(347,837769598330101906),(370,125355601207437),(382,38387453520385336395939878),(387,1396149423549374502),(389,126035017979635242799349786),(395,1148557008301613246),(396,123709488177287),(397,17181253785),(398,9408965480865357799581),(411,1026932878649892999),(413,9335106447525834768546),(414,9335106447525364908189),(420,1135011022027194523),(431,9408893424920318804130),(443,1657386792661942313),(448,887298196832829572),(449,896305396087570564),(450,950348591616016516),(451,124804368744580),(456,1459208065542299652),(457,1459221259950268420),(463,1026932878649892996),(466,13208377720165357969481),(472,12027664488512367419431),(476,579421832775745762476176982148),(481,1035945575865450695),(482,963883583378350214),(483,1035941177416278150),(484,1035945575865442438),(487,11363649242107861958661),(491,140204713058479),(501,15053020595190753755202),(505,932334193106534532),(508,119860593524899),(522,140752589643931),(531,15237582624165011775561),(533,1842030525603495980),(534,1544795152240623686),(547,12101501009351378804804),(577,10920936384940078211079),(596,7379269648765816537155),(609,1013431976714674377),(610,222108194734179),(611,1794203),(639,119688342092277903713206338),(670,69521425950599287018160262),(680,104465887043719),(681,1080994217999245484),(700,122060489285782),(702,122060220588185),(703,17181352089),(735,13429734148748914294828),(736,307042983687519092713074475052),(737,307042076661112988414421516332),(738,1148557009375502556),(745,1080994217999302828),(754,7748194942241286634894017040072748),(755,14462814868921438027822),(756,13503584176538181550126),(757,1148557009375518910),(765,1080995317645164718),(766,1144046262788145326),(781,828762947890700311),(789,828762947891413139),(805,262470492037476336092465086468),(810,1148555905367113890),(811,1144052860663316666),(832,945894393560854486646461612094),(849,1751936540138848260),(850,3481897),(851,1769950938648330244),(852,1787965337157812228),(853,11437445226701466705942),(854,1751958533056086060),(855,1823994134176776196),(856,3318039),(857,1842008532686258180),(858,8633904989444968300694),(859,15385147558008749203476),(860,2072795),(861,31133308234815862091358230),(862,14094467165),(863,1445717610041311280),(864,999903583431532694),(866,3318025),(867,3350793),(871,3514641),(872,1769972931565568044),(874,1026932878649893029),(875,3318037),(877,14757638466543202484230),(878,1607847196626649136),(882,3547417),(883,3219739),(884,3318043),(887,3219749),(888,3252517),(889,38388006967746290856157237),(891,3252519),(892,59485042142221567771490256506192969732),(895,3449129),(896,9298019301845659697308),(898,3547433),(899,14352044320389790793794),(900,14499618272979467206722),(901,1783483730447679532),(902,14794766178158820032578),(903,1819512527466643500),(904,1802455),(905,14942340130748496445506),(906,15385156568508619440178),(909,1396198901304148006),(910,3121461),(912,3547445),(913,2548009),(915,3137847),(918,3547447),(919,1896082519909613618),(920,999903580948406407),(921,1035946125218201747),(922,129202415255684),(927,3547457),(928,3252549),(930,3252551),(931,3318085),(934,140204712763580),(937,37783101282021519170609160),(938,3481929),(939,3514697),(941,12618036865012607426579),(942,1544801748974714930),(943,14610298737421724516418),(944,80273342496875),(945,756685010740740136),(946,1026900988382969956),(947,900800198816596040),(948,12433582936723997425730),(950,1544788004811014224),(952,3449175),(954,1544804499565822014),(959,1134987379439861884),(963,3514721),(964,1143994578694602878),(966,1080944183911415920),(968,3416421),(969,3449189),(970,3481957),(973,2941225),(975,3449191),(976,3481959),(981,114861087796419309096181828),(982,963850593599782998),(983,1652879341253935148),(987,3481969),(988,819735405523927094),(991,1860053722890649650),(992,1035908187637710950),(993,684627416702812184),(994,1008886589873487968),(995,810728206269186100),(996,657604719426961424),(997,107605761626495690282967060),(998,14020556928097073471548),(999,13134568224770857803817),(1000,15385039458423552778281),(1002,15369732229),(1003,1720525),(1007,3137845),(1008,138548934582325),(1016,140752589652175),(1017,51177427936563469212387987540404125700),(1021,905324690440110215),(1022,51177427936563469212387987541813526534),(1033,4612235513113841639501),(1038,77078356106897178286792866),(1039,8412544059460740776073),(1050,15302459539),(1056,1337628469735735332),(1067,13134545706772720951337),(1069,140754468380829),(1071,8855504633851362640029),(1073,140754603040993),(1074,4612194980714644938793),(1076,1544768760739938326),(1077,108210298332287599078989862),(1079,112163609419941),(1081,7785354760953542156434),(1083,13208364209366475923529),(1085,13208364209366677250121),(1087,4686022490505305563183),(1088,10330568524683177787400),(1091,1026940575633997924),(1093,10846928735012546469897),(1095,12617996332616565071891),(1100,1724912745834758166),(1113,9408893443614701092999),(1124,828762948696744071),(1125,9445872513899875238061),(1137,77380587633869427754893516),(1139,633901773527709959895014596805),(1141,1153060608935756001),(1143,900821092691943571),(1144,1148518522240155798),(1145,13577366650332836864017),(1146,17114833080),(1148,8486403092793753395252),(1149,983027757818548728225922727940),(1151,8855473082259450224692),(1153,100617462030469),(1155,98966516506685),(1200,12618036868861838114889),(1201,12618036870511105556559),(1202,828761848849604741),(1203,855785096552554646),(1204,846777897163497605),(1205,1720444885033271358),(1206,95118830051482),(1207,1720444882952806462),(1208,3023205),(1209,1148536116574019782),(1210,3383639),(1211,215426352508498191853126230041),(1212,1481735960290443286),(1213,31133308234815862963617800),(1214,3383607),(1215,3416445),(1216,1589839396126556220),(1217,37783433354953239219109968),(1218,14093884496544566927422),(1219,1153061708313116883),(1220,1802459),(1221,1396183508611162134),(1222,12655038443398636167190),(1223,1013432525396541492),(1224,1540282755446104086),(1225,2056412),(1226,140754468831452),(1227,1396149973036736534),(1228,1153061709319864540),(1229,1144019320726470803),(1230,140202162667673),(1231,3383679),(1232,3137917),(1233,84122774044758),(1234,1013428127551529110),(1235,14094508165),(1236,3121521),(1237,37783433377478385121067088),(1238,11363464594523139842073),(1239,140204713017564),(1240,8707854093673433104436),(1241,1612349146651205702),(1242,3121473),(1243,12950091770787864870978),(1244,1153061709319733436),(1245,1153060609605869629),(1246,14093884498192760496183),(1247,17114521750),(1248,2941271),(1249,2548021),(1250,1148519072331514006),(1251,1148519072331612310),(1252,110511119958040),(1253,83569595187224),(1254,169878707732528),(1255,15101255833),(1256,3137879),(1257,124258908258427),(1258,1802387),(1259,101715093651496),(1260,1153061709319864508),(1261,17114734776),(1262,1720444884831944759),(1263,3137857),(1264,38388006967746293205008422),(1265,19949268380100378662846468),(1266,833251703238492188),(1267,14765629641),(1268,8855464086055177527368),(1269,3137905),(1270,3023207),(1271,262470492037476332793191841836),(1272,103366442524819),(1273,950367834143244420),(1274,9371914347487110922366),(1275,16980263069),(1276,12617965749),(1277,3416373),(1278,122060220784775),(1279,1139511873076895901),(1280,1153060607592603709),(1281,140754468741342),(1282,123709488152726),(1283,3383655),(1284,2941285),(1285,1720444883154198590),(1286,950360688727212182),(1287,1607841698397339686),(1288,140754468610253),(1289,140754602959056),(1290,38388006967750141026107440),(1291,38387564232372776082063408),(1292,123709823779023),(1293,38388006967750141495722032),(1294,9445786931761113522373),(1295,115465033918152339079282710),(1296,101166009729078),(1297,9371635123209427206198),(1298,900805693891215385),(1299,1715904446934171668),(1300,3121509),(1301,1391681012522254396),(1302,37783433282875301464145940),(1303,14020097521897922011165),(1304,13758963869),(1305,110511187476625),(1306,12349284361),(1307,311992929976338370547801489474),(1308,14899929238),(1309,38388007008281438160666684),(1310,3121463),(1311,38388006873147058443141158),(1312,101708449873944),(1313,1153045214430625999),(1314,1396185707164614694),(1315,85772108308504),(1316,2531625),(1317,34155880916661281571020838),(1318,9371954918370892693659),(1319,76775054650753708889129102),(1320,1400688211777126460),(1321,37783433282875301464260644),(1322,2271904730338006202848682145497134),(1323,1724930340168548422),(1324,3449161),(1325,1153061709319880926),(1326,38387896201690914952200230),(1327,12618036865013211799574),(1328,13134590742770001485897),(1329,37783433377471237355864141),(1330,1878069772278267964),(1331,1387141674270367780),(1332,11990861078954968186946),(1333,1603349094557589540),(1334,1144052859321188536),(1335,12618144956902162448454),(1336,1396149973036736550),(1337,7674768858908179153032),(1338,13134536697924198768681),(1339,9371945888628964769934),(1340,824242303081619480),(1341,3121495),(1342,3514711),(1343,1544764912113598486),(1344,10920927384338698674214),(1345,1396185707164639270),(1346,255046176679795867854066466838),(1347,626461136084909589234153734276),(1348,1711437685778513980),(1349,14899929286),(1350,8855464076159572877366),(1351,2576121064631516120094526006411289),(1352,1711436586065731629),(1353,2695465),(1354,24181209932205710035435528),(1355,34155733401264832295256072),(1356,4686036006802551136309),(1357,12101392913613734617113),(1358,1265540635704983572),(1359,14020088513049064480837),(1360,846777897297813668),(1361,6004175131930124231945860250148872),(1362,1950092727203282982),(1363,14899929223),(1364,12282405028),(1365,12101573072442572193860),(1366,118209849270419),(1367,1148555359906676799),(1368,1603349094557589572),(1369,8633927506343123763357),(1370,1157550457016516708),(1371,141295700902000),(1372,9224371956933029675165),(1373,1148538865957093533),(1374,2531609),(1375,2924873),(1376,10920981453922841731110),(1377,940942028867029695485570416676),(1378,101167217918125),(1379,900799097895395409),(1380,990895282651799685),(1381,103366375415972),(1382,104465887043734),(1383,1720444882952634419),(1384,26297162157928486757777430),(1385,70730462401132714161053846),(1386,1153061709319880894),(1387,1396146124611698710),(1388,1720413),(1389,963856088674517017),(1390,7379508339545664528436),(1391,1540278906014556182),(1392,10920927384338228887560),(1393,120958896808083),(1394,1711436584052031539),(1395,89464237222577360865640473),(1396,9371909852130196578344),(1397,945853788819996819),(1398,810733701343641625),(1399,7674534665130284777605),(1400,110513267875973),(1401,16979828883),(1402,120960977436829),(1403,14020088513050473963612),(1404,114856254898136415770460268),(1405,14020088513050473570349),(1406,7674552683927042113669),(1407,76170444054393367708278924),(1408,38388006967749042118574128),(1409,38387896287284599256899625),(1410,1400652473018236948),(1411,15101255830),(1412,1802309),(1413,4612194980715517411345),(1414,1144038015242321948),(1415,32644723813277031559643172),(1416,1761476),(1417,123155772080153),(1418,3137893),(1419,104465887019161),(1420,120957151789188),(1421,633901773896658357116427010258),(1422,10920801280799883444249),(1423,1612349146651058246),(1424,15237506057473788264470),(1425,936845491261546632),(1426,14093884496544566927454),(1427,3137895),(1428,631419243840446821342454792354),(1429,1607853794636169276),(1430,1013428127752904902),(1431,14430027926),(1432,1153061709118447806),(1433,1062975421307985957),(1434,896317493198864519),(1435,262472305979671133941301526556),(1436,314470321470415540720478142508),(1437,1612345297018077222),(1438,34156213174254881468891184),(1439,4169450589554852831249),(1440,34156213174254881468710950),(1441,569516195697485668369336287366),(1442,172884213875445638383925584918761343156265),(1443,1855545176266244144),(1444,38388006967746293204910118),(1445,101166278189191),(1446,828761849185116293),(1447,1008890439305035872),(1448,1607847196761096240),(1449,1612356293946564678),(1450,1153045214430601417),(1451,1153060607928934601),(1452,15771500616),(1453,111225344864142638381924361),(1454,118211594215559),(1455,1153060608197533916),(1456,1153054010859307215),(1457,140752589611216),(1458,968375087236669593),(1459,1153054010859249871),(1460,1153045213625295005),(1461,1153045214564933789),(1462,14020088513050473963580),(1463,4766938219312431656475908481818649),(1464,1040455766186188839),(1465,1499289),(1466,69823399128553619046416534),(1467,14093983877),(1468,14765072517),(1469,8781474434586324025489),(1470,108211478892374322535776263),(1471,846777897163235461),(1472,9445872513900143747260),(1473,8855401035659521876039),(1474,38388006967746292735410224),(1475,37783433377477284535599152),(1476,38388006967749041380261936),(1477,1400689311288770615),(1478,8523224525002509566087),(1479,13208364209365737611302),(1480,999903582626168977),(1481,1135011021691650204),(1482,1031425481885761669),(1483,140752589668433),(1484,5192928284428055190603983178080418),(1485,828762948898250902),(1486,314470925933248783541657018376),(1487,1612349146651205670),(1488,1148541614467727510),(1489,77380661420845722727334094),(1490,828762947891413055),(1491,828762946816958503),(1492,13577375657532561612848),(1493,131951059410985),(1494,828762948696850495),(1495,55314555042511816999641128),(1496,631420148985217473379543826582),(1497,990895283188768901),(1498,13208332683068834390054),(1499,8855121781692070961176),(1500,8781650092566125265041),(1501,9298239956233342033961),(1502,37782916823603376103587876),(1503,14094316844858177626215),(1504,8855337958878606925848),(1505,16980386002),(1506,140752588628061),(1507,12349530265),(1508,9445872513899338367173),(1509,1720444885033402430),(1510,1135007172124975158),(1511,77380661380303426784952482),(1512,1135033560404377661),(1513,1616862088905768998),(1514,140200014946457),(1515,77380661348778229326250146),(1516,16980385976),(1517,6752319063033396625460),(1518,1391671665264181284),(1519,68916889132204192324452509),(1520,1153060608666992797),(1521,14765670469),(1522,15385147566807594008612),(1523,12101573072442572177416),(1524,1080994217999302821),(1525,2150190453584585897409895756611588),(1526,1153061709319749822),(1527,1657456062096048176),(1528,13134644792563942072388),(1529,108203546837467422882455593),(1530,123314603042287727034376258),(1531,5132043909859618731993148339495057),(1532,13208364209366676987945),(1533,1153061709117513823),(1534,202317723689008),(1535,7010555477762455486575),(1536,118209446625427),(1537,118209647976595),(1538,1396149973036482579),(1539,1153061709319692478),(1540,1153060607593251003),(1541,140202162667718),(1542,122060220809399),(1543,13208332681418425950249),(1544,1080973868241920017),(1545,4686035998005652791334),(1546,1612358493171146819),(1547,13208440776058035019846),(1548,7464659628802952667877398832029704),(1549,1396183508611162150),(1550,11437229051169969717255),(1551,1144034165945630846),(1552,6494033123002691944583),(1553,140204713033950),(1554,1657386790648406055),(1555,208924121587772),(1556,14020097521898996146236),(1557,8412706204991721275549),(1558,208915598762076),(1559,118211393142934),(1560,1711436584052031547),(1561,1720444884831576111),(1562,126041880375618785197236244),(1563,1153061709319749815),(1564,14899929271),(1565,195720251220004),(1566,108210298300744259745538086),(1567,1950091627557437476),(1568,208915598639163),(1569,1612345298024325127),(1570,2287666511357552230422),(1571,1459210814321369092),(1572,1396220891536703526),(1573,1603340847884836932),(1574,4685743240939995267094),(1575,1603336998922854436),(1576,968378385771675814),(1577,210015244607582),(1578,63473212927221098099327446318045315116),(1579,1612345298225651719),(1580,14765711556),(1581,12101424440460527869977),(1582,114861087508179586625601596),(1583,12101501004952929615880),(1584,887312493034512518),(1585,10920657160112907026437),(1586,1720444884026613847),(1587,10920927381589449711621),(1588,1720444884026376251),(1589,1135030266031128732),(1590,8412683654554367066212),(1591,8892267488467496321164),(1592,2271899778577775274351287710793772),(1593,1153061709118554175),(1594,1819512527466668073),(1595,981902380337037398),(1596,968389382095954055),(1597,122060220809351),(1598,16846127300),(1599,12101519016052702380037),(1600,10920936392636995239944),(1601,1715930838434857028),(1602,2576128491667288936085707345477676),(1603,209461126332464),(1604,125358420066436),(1605,8634089656273022886021),(1606,1085481319381696648),(1607,70730573144651400432124101),(1608,8634103167071972606152),(1609,2941239),(1610,122408425186410819356295234),(1611,1761373),(1612,139103322128580),(1613,15237474527328594370598),(1614,140204713017532),(1615,9408965499558397796542),(1616,8855446076609772716231),(1617,5172633490890096206514906928873608),(1618,103366442524835),(1619,138001058799780),(1620,116011094704309),(1621,1040449725516660871),(1622,1878060425020194884),(1623,1080983771162443888),(1624,1148557008301703351),(1625,14430052485),(1626,1711436585126035547),(1627,118211594543305),(1628,15436906723),(1629,1080995317645164735),(1630,1616826354777767958),(1631,115154353777909426801123369),(1632,8523395679379461947524),(1633,1720444885033402462),(1634,990904630581108881),(1635,1153061709319905485),(1636,936845491261546636),(1637,1085481871150817420),(1638,887310291930628229),(1639,70728949664524332602507421),(1640,16980517048),(1641,1144052859925168312),(1642,792713258406576263),(1643,8412665660499171803277),(1644,1144046262788169902),(1645,13134644785966536564809),(1646,1013431975909367965),(1647,1067478469435760772),(1648,1396172513025081391),(1649,175933739221052),(1650,936845489248256133),(1651,140202431144134),(1652,8412683654553561759844),(1653,1711436586065690677),(1654,1076486768202145926),(1655,131405062922374),(1656,1035941177416278183),(1657,1153045214564835529),(1658,140752589545673),(1659,38388006967749042118557776),(1660,14647174191377277050886),(1661,15385147574504980783164),(1662,14130768977492731273276),(1663,17114603704),(1664,756688860172288040),(1665,16980385988),(1666,633901773896658357115890008261),(1667,103366442524825),(1668,828761847507263621),(1669,77380661420835825109229702),(1670,314470925933311835585707646984),(1671,18777597050402363529304283675741339692),(1672,7268773850052505419816),(1673,1013422626637562001),(1674,1540298698834763798),(1675,37783101282035264676986933),(1676,1139532213034221596),(1677,999917328870596761),(1678,101165338599557),(1679,465523892125557326400555437718122614956036),(1680,13577312604388260708369),(1681,63778253305456582278062212),(1682,8486470663288422318214),(1683,421967749342159458715783104809592705564676),(1684,6198795142532256833576),(1685,101165338599559),(1686,14093884491596093440062),(1687,108313439436965),(1688,34714098371530974360876913147404806476809793323014),(1689,12349284487),(1690,1139542661549391900),(1691,8412544059460740776068),(1692,7674638263315883761800),(1693,14765744324),(1694,1661888742552027174),(1695,108211478892378172974243878),(1696,38388006967745193089564720),(1697,100617260753049),(1698,788221753742688392),(1699,55012323650655255618715782),(1700,824251100920053800),(1701,1139537163991171100),(1702,9445818463003670863953),(1703,3969679664935280474793129573946818688950059052),(1704,69520245219352135872135336),(1705,855785096552300583),(1706,252559716987521837668862312452),(1707,33249260510085932839911446),(1708,1544791303614152742),(1709,1724940787072729168),(1710,314470925933311835585707712529),(1711,1035925232349929606),(1712,1855527031841275912),(1713,1616862093402554430),(1714,1860034480363323414),(1715,118210789040263),(1716,6973648462321869226120),(1717,1603340847884836900),(1718,1004423673720004748),(1719,262463237744553761983627837444),(1720,12617964804669589348377),(1721,13208332681418627137543),(1722,563012082606710825),(1723,828761847507230771),(1724,101166412406917),(1725,12655038445049581330454),(1726,8412679160296561352741),(1727,1387141674270367764),(1728,9445881516150320775343),(1729,14765596805),(1730,38387896242242555199545369),(1731,1657386792661884945),(1732,9335137992517187502225),(1733,940933566386332928225162371142),(1734,17114521753),(1735,9445881514501254799550),(1736,1153061706366836926),(1737,8781650092015966797969),(1738,999914030134444182),(1739,9445746397715132563606),(1740,1603336997177827369),(1741,9408879933364501004454),(1742,16980304077),(1743,981897982155882520),(1744,1153061708313141438),(1745,1153061708514320574),(1746,1139548160517439645),(1747,122060489285767),(1748,1153060609606656188),(1749,8634089656273023344775),(1750,633902378470239620021729198242),(1751,103366241173657),(1752,123709488226502),(1753,15237433991081979469849),(1754,1153045214564835473),(1755,2924853),(1756,21104030009139818081447655068085469228),(1757,118211594543254),(1758,16980304029),(1759,140204712902846),(1760,55617081717386495296479377),(1761,633901773896631326170330546338),(1762,855785096552431769),(1763,1612420065151172678),(1764,16175079608),(1765,140752589668509),(1766,1720444885033271351),(1767,1080985420429500528),(1768,10268770439),(1769,1153060608667254980),(1770,67103426629301357362954382),(1771,140752589553821),(1772,1720444884832075831),(1773,38387564200851427920691238),(1774,1396185707164614678),(1775,1396185707164639254),(1776,15101173956),(1777,15385147558008279416877),(1778,1802323),(1779,11437553330685045284889),(1780,15101255837),(1781,115465033918153988346667030),(1782,15101214877),(1783,314470926191611300160465256496),(1784,13577312605487772540976),(1785,139103321907353),(1786,14429913241),(1787,12282175638),(1788,17181368501),(1789,1008926177124515936),(1790,10268885001),(1791,1802419),(1792,31133566520765789206003734),(1793,262470492037476332790507159556),(1794,1612349146650796070),(1795,11363649242107862130708),(1796,8154384229017440518280),(1797,13208332681419566948390),(1798,1153060608667254963),(1799,103915929854108),(1800,100617260572735),(1801,846777347407683748),(1802,119687567288493311217205314),(1803,1720389),(1804,8449433044008532385925),(1805,17181368473),(1806,116010826244260),(1807,3137833),(1808,11437373172956055117849),(1809,140753259438133),(1810,1139548159443050557),(1811,14093884498192760496190),(1812,10920927384338698674184),(1813,1058447077569265761),(1814,11437445230550093045801),(1815,2150158273491163044391432973639684),(1816,14093884498193834369086),(1817,38388006967746293205024816),(1818,39050717362452065932311676963957030937),(1819,129204898209853),(1820,89469181652622683429797926),(1821,1035949974515990728),(1822,20771479616327491572077834781940203566),(1823,13208364209365737611315),(1824,38387195256937462955900969),(1825,8539926918379562255679575762018345),(1826,12101528030949210136644),(1827,18135842874297623232413704),(1828,30527590802285351592599560),(1829,1035946125621264479),(1830,13577366650333441073200),(1831,8449347462419258081413),(1832,12617996332616565317651),(1833,819750800968704151),(1834,123709957996701),(1835,108211478923908318638039113),(1836,100617461989529),(1837,106390158108042179981795401),(1838,1058449278874452020),(1839,8191322743814277611670),(1840,14093884496544566927407),(1841,13245334270803194994789),(1842,15771828321),(1843,124826276812127629019258942),(1844,141303419330585),(1845,2150190453584401461496005454520324),(1846,93095959106894793888120873),(1847,1319612968828518444),(1848,13614192578988086059081),(1849,1153061709118447799),(1850,1153061708313141311),(1851,32644723813294625893433412),(1852,2535605765745535260714062871642156),(1853,887310293943918725)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739455,get4 s2739455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23640c68bc71059 0x2d6414d83a700da 0x1a7c4988587128e 0x254431e869312b2) (w 0x2544734863c96b3 0xf1c02781389cd3 0x20b4242810d0962 0x16545ac89231cd2)) (q (w 0x2d661fb89510b0e 0x2024734c08d0271 0x39f60c6882d031e 0x2dba6e2c34d1b89) (w 0x7dc2aa859b0b62 0x3325b7c9130bfe 0x2764335817502ae 0x16b43468ad51846))) (q (q (w 0x5d606e85a70b52 0x126409c8081073d 0x20b473e83f10996 0x69472e49d9831a) (w 0x198c5f2831f0656 0x18343d9897f13b2 0x213c0ba89550b62 0xa2c0c781891012)) (q (w 0x17fc1f884790536 0x244c22983f70a62 0x5d62aa8b591cfa 0x2a5c077805d1c55) (w 0x248c1d381d70d76 0x24f42c289471bea 0x244c0c6882d02ea 0x1aee5ac8e7d0536)))) (q (q (q (w 0x42c4e28b4b03e9 0x276614d81f7045a 0x1a2c067816f026d 0x1aec54b84fb00ba) (w 0x11e406e85a90b5a 0x14c45ac85ff07e2 0x37d449183a707ee 0x39f4489818f1012)) (q (w 0x20b44ec88d903ae 0x16144a3829b031a 0x27ba0bac175127a 0x7c21f8c5b50b66) (w 0x34ac1e28583178e 0x16ac1fb822d0b52 0x20b473e829b03ee 0x1aee0c78809031a))) (q (q (w 0x27660c68df51059 0xa6c0fb86bb0b35 0x27645ac8e7d0bfe 0x326c0858d528d77) (w 0x1b43d8834d11b2 0x175c1d38df11bde 0xa2c35d8585128e 0x39f44898b590536)) (q (w 0x248c281818d105a 0x5d60ba895913b2 0x1aee0ba8cff1261 0x2262431c69510c5) (w 0x22666e6898d1322 0x27661aa898d81f2 0x1c141ba834d1545 0x38dc5b687dd0e7e))))) (q (q (q (q (w 0x24f414d8b590516 0x25fc28c8af89547 0x37344ec87e31246 0x1c42228aa311b2) (w 0x251c2c4891316de 0x16c414d828b1602 0x25543208b59127a 0x24c4431895917b2)) (q (w 0x111472a4aa382ea 0x32fc32e4af996de 0x251c2a185d70996 0x13ec57c858908ea) (w 0x25542d886411546 0xa6c5ac828b17b2 0x62c4048183109e 0x5d4498886312b2))) (q (q (w 0x47c72f4aa3927a 0xf641d389230a32 0x69446c85690712 0x2c7410481cf03ae) (w 0x1fac3f2870514b2 0x15a603885ab0b4e 0x1d3c5488d8b1909 0xbb40778b210fa6)) (q (w 0x16741d38e35039e 0x1644489828b11ee 0x19045ac89470bae 0x5d4498886312b2) (w 0x16ae14d8aa30b0a 0x18dc2d58c0d1245 0xd5c27d88d91aa2 0x2c941a6835506a2)))) (q (q (q (w 0x25543208569130a 0xa2c0fb822d17b2 0x218c4ac829b16b2 0x16144a381751262) (w 0x8b655185911226 0x1cd22b4ca571649 0x34cc09c887316ee 0x23042c48885106a)) (q (w 0x20b45ec89551aea 0x5d4498893d045a 0x2db22d5c29b16b2 0x175c7198cbf06de) (w 0xa6c14585ab128e 0x19045ac893d0b62 0x5d44988bd912aa 0x18322d5c6bb12b2))) (q (q (w 0xc7c1ba4735889e 0x18943cf887690e7 0x175c59285690fca 0x2f1c46c4569874e) (w 0x23dc2ce83a7168a 0x75c71c459d928e 0x44c099488583ee 0x1c1444288d914af)) (q (w 0x2d641458b250fd6 0x16ac2c289470536 0x20b45ec89550c82 0x25640ba8931045a) (w 0x16441fb8e4b0d76 0x244a442c5ab0b0a 0x161414585910b3a 0x2f644aa88851246)))))) (q (q (q (q (q (w 0x5d4498822d105a 0x2d6414d86bb12b2 0x218c49841758b56 0xaf2116c959031a) (w 0xa84716829b9386 0x23040d68e230b3b 0x20b417d830111b2 0x229c4a3893d045a)) (q (w 0x25442cb85870b1a 0x18ec4ac8685069a 0x16ae2d485ad02ea 0xaf235dc2f511b1) (w 0x16147364863835a 0x25f44fd8e2d128e 0x22161ba87370e72 0x23041458e230542))) (q (q (w 0xc0c18088d9114e 0x16ac116882d05f6 0x16b44ac8685069a 0x8b60ba863b0b52) (w 0x24c423b818b1011 0x16a44a8861d1cca 0x5d431d80dd0b4e 0x89449840dd905a)) (q (w 0x1bcc46042259cca 0xbe417f894711b2 0x8b40ba88f70b16 0x169e112895501ba) (w 0x27645b784fb172d 0x24c42c4828b0c76 0x230417a88d9031a 0x229c2c2893d1aea)))) (q (q (q (w 0x37411289550b4e 0x16a60ba822d105a 0x2e222d5cc8716d9 0x146422285450996) (w 0x24c42d4892316c6 0x161449e85b1031a 0x255441681750c76 0x229c145822d044a)) (q (w 0x23022d4c0dd0b4e 0x398c6ba8bf30d76 0x255406e822d02ea 0x251c2d388a7044a) (w 0x387c58e45ad8b52 0xa2c1aa81d71c62 0x38c44ef83748c3b 0x15a427d8dca8d77))) (q (q (w 0x18ec0c689310c82 0x16b449e85911226 0x8944aa85a9128e 0x213c0ba822d01ba) (w 0xf1a404c82d0306 0x47c259817f00a6 0xd3440489230a32 0x388c0c689310d76)) (q (w 0x187446c82f51182 0x16b449e85911226 0x229c14585a9128e 0x37411289550b4e) (w 0x5d431d83f7105a 0x6b414d4053845a 0x16344a3893d1c5a 0xd5418188a70b0e))))) (q (q (q (q (w 0xa8431d8e23045a 0xbec46c83011182 0x221206ec17500a6 0xa8406e89510516) (w 0x229c46083551c46 0xbec181830111b2 0x5d431d822d00a6 0x37607a870a80a7)) (q (w 0xaf20bac31f057d 0xa9c16a42258546 0x14142f08678845b 0x11fc28384a08537) (w 0x34c6b743f7874e 0x1ab43d34505804a 0x6a414182088b4f 0x11763b4845c8b53))) (q (q (w 0x1224159811515d5 0x1da61a88c688b5b 0x1e9e38581d50d51 0x1aa2404c28b06e9) (w 0x12e432e482d8902 0x3dc359484f8c86 0x191473c488581e6 0x1914192865e914f)) (q (w 0x236608f8b069183 0xdd247bc6411649 0x181a489c32d050e 0xf52491c60b0472) (w 0x1b4437a49318716 0x1c3a4a3c1e1127b 0x4e24a8c35706a2 0x1dc6e84955805e)))) (q (q (q (w 0x277e0e7857692b3 0x2c94551c61f0ae1 0x75c64d4af98bae 0x2d6607e86a8960f) (w 0x2dbe35186d301d5 0x15c25bec1dd16f9 0xaf212ec25d04c2 0x1c841ba8a7103f2)) (q (w 0x1aba0fcc73f0e5a 0x3dc0964b9783aa 0x1084305405f80be 0x147c6584c0d8852) (w 0x12842128cc29963 0x11c1024d538a12 0x19c431f86789b17 0x387e322865e8cf3))) (q (q (w 0x81a711c607129d 0xa3c3064e2b8516 0xc9c0d882c29c6b 0xbac0cf8bb09c6f) (w 0x2b1402982f30556 0x2ec649b82f30556 0x1c2a71cc3231c3d 0x2e9c6964cf999f2)) (q (w 0x7c6314ba795f2 0x7c012820898c7 0x107c21286069c97 0x69c19382c2884b) (w 0x8e611c82089cbb 0x16a732c5df0cfd 0x9fc3854e6d8156 0x13bc4244e7d850a))))))) (q (q (q (q (q (q (w 0xc941124e7f9256 0x3a06311865c844b 0x3a0e0bf84410d15 0x8126c5c03f1b15) (w 0x362c25280430076 0xfac202860c9b17 0x67c1734e8597ea 0xcc41614e878342)) (q (w 0x3ec2524331834e 0xea403183d89d13 0x3a360eb85769d17 0x8c2602c0fb1809) (w 0x14c50e423180a6 0x1ad602986b4943b 0x2aca19ec0530679 0x14c5694ab380a6))) (q (q (w 0xd7e029835e95a7 0x2f5a19dc0530675 0x14c5cc4bd780a6 0x3e029800e9733) (w 0x6200ac0530029 0x14c459401980a6 0x32460298c909167 0x333a647c053191d)) (q (w 0x14c40e4ccf80a6 0xee602983b8903b 0x36b26e1c0531b85 0x14c14c4dad80a6) (w 0x36ae0298daa8533 0x93a645c0531915 0x14c158424f80a6 0xac615387be80a7)))) (q (q (q (w 0x278a3dfc23d036d 0x1dfa747c21f01a6 0x19141584e918206 0x3a4e00787c68563) (w 0x1c3a74ac28b0c19 0x9442e94e9786a6 0x1dfa128c6710832 0x36ac0078e998032)) (q (w 0x58274dc46908be 0x543e0425184a2 0x1a0a74ec00f0032 0x547494e9f8c5a) (w 0x3bc0994e938032 0x3c00c87629d43 0x101620286069d47 0x5fa752c3690461))) (q (q (w 0x375608480b71baa 0xaf2753c32b0cc5 0x5474c4ea98c46 0xc9c3874e99801e) (w 0xcbc41c4eab8642 0x3aa675486609d5b 0xb2a757c3a90949 0xfe2758c1a1033a)) (q (w 0x174a759c45f08d2 0x584338809d013e 0x3abe07e8eae9d6b 0x157a75bc08b0271) (w 0xa4c0634eb98b62 0x56c0b08163067a 0x2bc0634ebb8132 0x2740a082309d7b))))) (q (q (q (q (w 0x3afe19e816102ba 0x8c2760c6ed0369 0x26ca761c36306ba 0x5400d4ec58baa) (w 0x93a763c00f0032 0x14b46fd424f827e 0x6c415e4ec98a4a 0x547514ecb864e)) (q (w 0x3b362ed860a9d47 0x1f12127c103049d 0x19ea767c1150236 0x5c1274ed18bbe) (w 0x3b4e30f8984849f 0x8c276ac23d0579 0xdd2360cec30d82 0x177c3044c339866))) (q (q (w 0x3b661b782c29daf 0x251276dc3ff07a9 0x16840e781e90ae2 0x2aa442e41e98b46) (w 0x270452f4edd833a 0x3b7e07b86ae9383 0x26e2050c0a102b1 0x26a45b649b98d1a)) (q (w 0x8c432a831c9dc3 0x3b8e6ac8d70863b 0x238c335840d0a8d 0x19343488ee58a3e) (w 0x308603c8c209dcf 0x3ba621383a31ac1 0x8c2775c5d716a5 0x40c3dc45cf8b9e)))) (q (q (q (w 0x2ac65588af69ddb 0x258c1f58b7d0d65 0x21c03e877e92c7 0x3bc608187649ddf) (w 0x39da779cab3059d 0xb5a77ac4530b62 0x6e41184ef78e4a 0x2acc16482cf055a)) (q (w 0x308614b8c209df3 0x258e4ba8a0712c5 0x3bee2ed81db0ae1 0x1f1a71ec5b71c79) (w 0x13b400c4efd8206 0x17e43454eff89ba 0x2f3e5e78bd68bf3 0x29f43d087e90d01))) (q (q (w 0x14242f084a10ee6 0x38fc16b4681875a 0x1ddc3b9872d0f42 0x13ac7494e3f94be) (w 0xd5c6194f0189b6 0x3c0e081878c9867 0x4b2782c2811dad 0x3a42030c0f700c2)) (q (w 0xe9c60b4e918212 0x5fc13b868a9e0f 0x380e1d48e0284ef 0x3bb2029cec300a5) (w 0x40c3c44eed8212 0x358c5cf4f098212 0x3c360d28d6a9e17 0x1dfa59acb350705)))))) (q (q (q (q (q (w 0x3582787c1150236 0x35862eb83a71642 0x16fa788c43b07c9 0x1db44b045a78b4e) (w 0x187c216476d88a6 0x10b62b483a712c2 0x3c4e54489a11379 0x151278ac46d0a95)) (q (w 0x50c0ad4f178a3e 0x2c5e1b38b169e33 0x34b278dc6f71c29 0x841ec4f1d964e) (w 0x3c8622c860a9e3f 0x1f8a35fc6bf06e9 0xa4c11847158e2a 0xd4c6b74f23852e))) (q (q (w 0xa3c6904f25869e 0x3a5e1a78e969a43 0x17d62fa836915a9 0x22c4308ebb1dd9) (w 0x10b62eb842c9d77 0x77a793c2f90c79 0x3ca61a88357050e 0x19ba795c30319fd)) (q (w 0x281c11b4f2d867a 0x29fe53f84a29e5f 0x29da798ca7d0941 0x11062fb843d0882) (w 0x3cce2c3858d1271 0x3cd6469858d11b5 0x3cde466859111a5 0x1e643c787051e5d)))) (q (q (q (w 0xa842a781ad0ab6 0x1a1421e8bec9e5f 0xcc43fe4f398c9a 0x25b609f896c8663) (w 0x1f2e1618a010f95 0x8c2500cabd0259 0x75453f40b5816a 0x18fc52e4abd81fa)) (q (w 0x281c4cf8af89e77 0x3c00a876695f3 0x14746cb4f3d8032 0x3cfe2e482309b2f) (w 0xb02591c2951645 0x183c6d64acf959e 0x3d0e0c780749e83 0x3a927a0c5c91e81))) (q (q (w 0xe9c0364ea586c2 0x3d1e2c489189e8b 0xaf27a4c4610191 0x2f7618f85af17ba) (w 0x35aa2fdc5fb15a9 0x9a414e4b5196a2 0x30ea134c0d10192 0x4da58acc53162a)) (q (w 0x3d3617d8f4b8216 0x744560872314e1 0x1dbc6c54f4f86a6 0x1ce41ba4d8b8dfa) (w 0x19442e74f518fa2 0x30de7648c368b9f 0x13de2e684f70cd5 0x3d4e292852d1e79))))) (q (q (q (q (w 0x20a27aac5251d45 0x34b27abc5d70b0a 0x29a7acce2d0e4e 0x1a9413181ff017a) (w 0x177c0e88a830e52 0x1abc3548eab0d9a 0x263a053c3550516 0x33d4780854516ae)) (q (w 0x2bc45ed8136817b 0x98e2fa833c83ff 0x19ba366c5251d39 0x1034471426384c6) (w 0x19bc2e7867299eb 0x3ce42fd45cf867a 0x33d667a866a8bf7 0x168c5fe8e711289))) (q (q (w 0x12f409e4e718b42 0x314c4f58bfc827b 0x25c64b88e94897b 0x112421385dd168d) (w 0x2a4e5498be693d7 0x173a00fc01f1c96 0x176468745cf89de 0x3a760d382bc9a1f)) (q (w 0x261a780c9cd0585 0x273415f4f5b8be6 0x82a7aec2a106aa 0xaac70c420b84ca) (w 0x3bb60858eec9c33 0x278a05cc52d0171 0x2acc18e49e3843e 0x3be67588ef8863b)))) (q (q (q (w 0x30da30ac6151e81 0x3ac435a4c379962 0x37560088dd49963 0x38f2220c5f30881) (w 0x167c1f84e3d8b3e 0x343e2d08d0e87e3 0x8da774c4491dd1 0x314c2f24237835a)) (q (w 0x3a161bc8e848bcb 0xd0c27a8dff0591 0x37561fa8dd49bff 0x3a1275dc10b1d75) (w 0x1c44404e8597fa 0x1fac3138aa49103 0x2a962eb8d2d05fa 0x19bc33986511e7d))) (q (q (w 0x16444a14651867a 0x270c7164f3f9232 0x281c35282369e83 0x3d8631882ee9ebf) (w 0x1b067618b910d81 0x364a5c8cc930ae9 0x17a27b1c52d0be6 0x27ec56745e98f5e)) (q (w 0x2b3e0d582c08f5f 0x1bf437d899f0f5d 0x146c67947af835a 0x6240c6881099e7) (w 0x3b8c3138ad09ecb 0x32f45f94ee381f2 0x2e5c7554cbd83ae 0x2a5a5cbcf4f1582)))))))) (q (q (q (q (q (q (q (w 0xd0c5fb4f6783ae 0x3da6209816097ef 0x17b42f783f917ad 0x8222f7c68d14b6) (w 0xda42fc4a939526 0x20409845f98a5a 0x3d260588f4897af 0x30f27b5c4650a8d)) (q (w 0x1ddc3b9872d0f42 0x3db65518984987b 0x3dbe26d85130a89 0x1e227b8c45f1431) (w 0x27fc4084f738236 0xcec60482309eeb 0x3bf60848efc9813 0x1f2a7bbc0ef1bbd))) (q (q (w 0x1f2e0d689fb0f22 0x1fca575c48915d5 0x3de671b82c30366 0x3b6261ac9fb1869) (w 0x82437e87af13f6 0x19f47688c849db3 0x188c151836f1ef7 0x397416082c30b66)) (q (w 0x1bec4fd8c35133e 0x3df603882090dfa 0x152c3f88a11195d 0x24cc34d84e71ede) (w 0x242c7be89369eff 0x6b4145892f11d2 0x193c0388f3c9efb 0x284437e88e30412)))) (q (q (q (w 0x139c2a587f10f96 0x3dfc1458f7d0d36 0xcf43a64f7d835a 0x21d442385f5186e) (w 0x139c7724f7f8d1a 0x193434681831efe 0x3dbc4434ee59efa 0x139c2a587f11422)) (q (w 0x1624772892b0d36 0x3dbc7514ee5831a 0x139c2a587f11422 0x634772889f0d36) (w 0x1514508898e9dcb 0x3df634d84e70a96 0x161c0c68ee51172 0xf601e81e29dcb))) (q (q (w 0x20cc326868d04c5 0x177c67c8ac09eff 0xc9c1b78def0f5e 0x24f2193c28b0642) (w 0x2b0474a803d0b6a 0xd441ab86a50f6e 0xc9c1618f010e3e 0x114c14581ad00c6)) (q (w 0xa2c0d685031db2 0x62440884f51efe 0xf641588150ad6 0x367c193c64f11c5) (w 0x139c2a587f11422 0x208401e88250d36 0x205c413882f0b12 0xf62c38ee51032))))) (q (q (q (q (w 0xc145ec818d11a1 0xf62c2803d1036 0x22e249ec4650a85 0x232c4cc4cf9831a) (w 0x67c17548cb8c9a 0x322c0644def8342 0x3b660ad814302c6 0x1474772c0b102fd)) (q (w 0x5fc21880ce9e03 0x99c1184f7f8162 0xf62c5803c9f03 0x3b1a7c1c44f0c0d) (w 0x3a4a763c4df09e2 0x16cc7c14f858a4a 0x1d7a7c1cc6507d6 0x128c47d847f14c2))) (q (q (w 0x3e1e204839e94c3 0x1d327c4c2a3057d 0x3ce42928dfb02ea 0x5d649b868d1b7e) (w 0x5d2131c4f504c5 0x25f47108ddf069a 0x3e437086df13f6 0x162448541758542)) (q (w 0x227c0ba88811f17 0xb441828bd9031a 0x24aa0bac58b007a 0x162444d4f8d8b0a) (w 0xc145ec8cf89f1f 0xf42c5817505a2 0x3e462c5830482eb 0x291a7c9c2d117b2)))) (q (q (q (w 0x30140534f9589ea 0x1c640ea806912fa 0x381c7ae8ac10412 0x209c4f587af035a) (w 0x161c41785850516 0x1624410858b102e 0xa8441582d1000a 0x20647c988250a06)) (q (w 0x3e5e01e817506aa 0x3cb27ccc585104d 0x17d45238f2d89ea 0x3e6e346864d102a) (w 0x3e4c4128f971066 0xe7a01ec175007a 0x26520bac47b1916 0x13d44fb849911ce))) (q (q (w 0x5400c838091cf 0x3e4e1ce839907f2 0x323c00c8385092d 0x3e5e1fc8015001e) (w 0xf741ed838b1c05 0x31f61cf8c7c9c07 0xdee1bd837d0941 0x2ae21bec7430725)) (q (w 0x3e7627a864f090e 0x3e7e72581d5000d 0x64e0d681a70325 0x23aa6f2cde50945) (w 0xaf27d0c69b0b0a 0x1acc75583a915be 0x3afc1f5871304aa 0x62c7018803089e)))))) (q (q (q (q (q (w 0x1e443ab8a610a0e 0x82437e870313f6 0x242c0d680711dd2 0x23a42c285891256) (w 0x13d41458875125e 0x3e8407288471266 0x9564ba80e701c2 0x161410481ad1255)) (q (w 0x3ba6093803c9c07 0x95437d812b1c05 0x24cc44f828b1dd2 0x161c2c5803d1f42) (w 0x1c9c50f4255831a 0xd546ef8d7b143f 0x161c7d04e038a06 0x2a6a7d0ccf91dd3))) (q (q (w 0x9547d04fa38712 0x3e862438f9284ab 0x2b2475a809f18f9 0x64a63ec4f502c2) (w 0x64e16880050542 0x24da131c64d04c5 0x9547748eb5831a 0x211c43a82629f4b)) (q (w 0x3ea62968c229f4f 0x6347d34fab8be6 0x3e940728ee90d1a 0x13c47494fa5807a) (w 0x2bb27d6c4df1f4f 0x231c346885d04c6 0x9547d28ee91172 0xcc01780c884ab)))) (q (q (q (w 0x141c23f84a284c7 0x2dbe10f8b6e95db 0x2a5a728c4811ca1 0xea403184a70086) (w 0x3a3c24084a29f4b 0x9c00f4e8f96de 0x3e940c48e8e803f 0xa2c00f850312ea)) (q (w 0x18c15286ae9f4b 0xdd410482bd12a2 0x209c18f81ad0b6a 0x1fb44088f5718fa) (w 0x63c0c483771d2a 0x1cdc37d87190f62 0x87c145801f1f4a 0x20bc22983cb1056))) (q (q (w 0x3ba4412858b102e 0xf4419881905a2 0x6245b74c7d84aa 0x380c00f80fd01a6) (w 0x162c40b8f578516 0x20bc77488251066 0x206401e8c7d1036 0x1624410403d84aa)) (q (w 0x29c201ec255007a 0xf263ec35b03a2 0x3e6c412403d8b0e 0xf612a803d1dd2) (w 0x3e5c577843f0a85 0xe6c019839d1916 0x95624984870932 0x3e6e145828f0fe9))))) (q (q (q (q (w 0x30727d2c0ab0191 0xe0464c4c1d81fa 0x3c00c83f9070a 0x1fc435c846d002a) (w 0x3ebe34e84e70a96 0x1f425f1cbe30fa1 0x29241614fb19612 0x36942c2885e9f67)) (q (w 0x211c27a89f70c5e 0x217e2c3831f0652 0x1ce44fd88631f19 0x2344150835506ea) (w 0x227c145885f16e6 0x24dc2c389330b16 0x3ed601e8ee91172 0x218a4e6c9cd10c5))) (q (q (w 0x281c12c4fb78542 0x3eee26f8d3a9f73 0x1e8470380e9046d 0x1c9439489fb0d4a) (w 0x18dc1734fbd8542 0x24c622689309f7f 0x3dfc0bb8a4d02fd 0x121c31c4a4d815e)) (q (w 0x3dfe0d081a307f2 0x8c41c2830f0c71 0xfe400c800f002a 0x17ac6d185251972) (w 0x3f061eb864d1b7e 0x3dfc1fa852d0bdd 0x232c3378fc11b86 0xf5c663864d0b8a)))) (q (q (q (w 0x17160c48ec687af 0x17be1eb84f51b46 0xada763c5ed1f51 0x17bc1b0c36106ce) (w 0xe1c1fc83850c72 0x64326800f002a 0x331c1eb84df1d8e 0x19341b48dc2870f)) (q (w 0x1c846318e0687af 0x3cbc6b587990e0a 0x17be0eb82a1035a 0x25d4431862914dd) (w 0x318e3cc878f0e42 0x218a797c72110c5 0x26ee15085ef1376 0xa7c7068bdd0cdd))) (q (q (w 0x2b825eec2ef1ec2 0x2a123cdcbb50f36 0x20cc48c82a101f2 0x2a3c4134fc191be) (w 0x2a3e469890d1286 0x2b4416c86251721 0x2e462c3887c95a3 0x3b8e771862915a1)) (q (w 0x12627e1c4f1183d 0x19344cc88e30822 0xb6c6498bf89f8b 0x36fc611834d0baa) (w 0x36dc1614fc783ae 0x3f266638c369b6f 0x17bc49683d70bd5 0x26642d78fc911a2))))))) (q (q (q (q (q (q (w 0x2ed22f5c8b910ea 0xe3c2ae4fc983ae 0x13c46fd4fcb835e 0x171c7cb4fcd89be) (w 0x24627cbc6b9132a 0x3f3e35c8f3d198e 0x3b8a7e8c5d51cad 0x3f4e0eb8ee381f2)) (q (w 0x3f560eb83a71dc5 0x17dc0f683bf0b05 0x17de23e8a5e83db 0x17aa582cb051c41) (w 0x165c44f8875103a 0x21ec13d8d4c8bd7 0x1d443ce820918b6 0xc7c3338be30dfa))) (q (q (w 0x18bc1d381ad00e2 0x20762fa8c088ccf 0x166a54eca9d1101 0x2c4a5f1c31b1f56) (w 0x18bc5e14c0989ea 0x32663178c989a9b 0x3e5c521c4631485 0x353467a4f9789ce)) (q (w 0x139c5af4d4d89ce 0x193c5e48fba9f57 0x3eee1fc83849793 0x152c47183e11931) (w 0x238e27383e196ae 0x2d5e3d287211375 0x3c3264ccf2f0f49 0x18a452f4f0d8f22)))) (q (q (q (w 0x3f5e27d84a69e5f 0x152205bc0b70885 0x3d044dd4fd98a36 0x19bc27a884a9e83) (w 0x228c431831f0652 0x1b3629686cc9fb7 0x3f7642581851051 0x124c09884891a45)) (q (w 0x40c1c04d239b06 0x360c69184990212 0x2dba7efc4f51a47 0x91414e4fe19ca2) (w 0x15a4310842c853b 0x15a6652885c885b 0x1ad2652c34d1e71 0x17da35ac2f30216))) (q (q (w 0x335c0b045f781de 0x13d41284c2b9856 0x17641d689b284a3 0x2fde27a8bf699af) (w 0x3a8a7f1c6a30e85 0x21427f2c46b08c2 0xbba7f3c8891fbe 0xa545264fe98416)) (q (w 0x3fb604087669fd7 0x2dba7f7c5d718c9 0x3f9c48a4ff1804a 0x29861d18a609fcf) (w 0x6740cf8dc10f91 0x370600b800d0026 0x25125acc0fb16b1 0x388a7f9c5a110f6))))) (q (q (q (q (w 0x179a711c59f0b42 0x21ec5da870904be 0x8c1c9425f9fe6 0x38522f3c3db07aa) (w 0x212a7f9c5e70e82 0x3fd643e81891e5a 0x1b0c35384811d11 0xf541ed802300e6)) (q (w 0x2df610f83a716fa 0x3a2607380e10d65 0x3fde42e8f2d1075 0x1276312849d0add) (w 0x157a7b9c1151ee5 0xe122afc0210046 0xe9c54d4ff9801e 0x3ff624089e29ff7))) (q (q (w 0x39d27d1c3a71f45 0xf5c18b4e758baa 0x121c55d43178d22 0x2aee28e80b68d23) (w 0x312c1ea84010b81 0x31fe0338c7e8b83 0x1be2447c481111d 0x2c8237cc3a70eb6)) (q (w 0x15da7ffc0f7075e 0x40065038b2105a6 0x21da769ced310ed 0x267c7694b27964e) (w 0x129a769c5d7140e 0x38943e74a6194c2 0x2fa41664e258fa2 0x34c5b746718ce2)))) (q (q (q (w 0x400e296868a97d3 0x3f222b3c5670599 0x62441c4b5796ae 0x250a803c89f200b) (w 0x26ea804c94d0bde 0x3d144a1500b8c9a 0x3d02806cb571256 0x226c45a891906aa)) (q (w 0x29a807c90f121a 0x3d62053c20900d2 0x246448a850306aa 0x243c485889b116a) (w 0x25c64b88d6a9eb3 0x129c62b80691ff9 0x399c1b6820912c2 0x318c3828975140e))) (q (q (w 0xe9c0d687990f1e 0x3b1c7514c638a06 0xe1a7fec699198e 0x2d5c49550118d32) (w 0x193434c9011125a 0x2d5c7638e9296af 0x2d5e34c8cc71ffa 0x22d47e78ca51e81)) (q (w 0x2d5c487890d1136 0x1a6435c86750c9a 0x1c545054b578b36 0x1074717471588fe) (w 0x312c75181b30716 0x22942d785c70ab6 0x13d480345c78a9e 0x1e3c38a85c7132a)))))) (q (q (q (q (q (w 0x153c1aa8e031cce 0x228c57488a1115a 0x171e150849b113e 0x27dc574c18910a9) (w 0x32967a2900d0c5e 0x267c3ca8a6b13b9 0x124a7e7c7190e3e 0x3f3c7ed862f0cca)) (q (w 0x19960d682a10b5e 0x19b427a8e0f1fe9 0xca461f466d8cd6 0x27dc4ee884b0fd6) (w 0x1994336862f0c7e 0x24e44a681ad0a06 0x2a0a332c2a1194a 0x24dc0eb8fc91926))) (q (q (w 0x171c332892d1256 0x231a2e3c125043e 0x22e444988f900da 0x1a6435c85c7117a) (w 0x3cea2e3cb570b36 0x75c15083550a06 0x226c45a8919201e 0x2d5c2e3890f1216)) (q (w 0x20f22e3c59b0d32 0x374c27a86658312 0x215c6b583890b5e 0x6b480888df18c6) (w 0x23544578895119a 0x4942e38f3511a2 0x166c34c8e1b0bfe 0x22d47ea88928b8f)))) (q (q (q (w 0x10b2336c8bd1032 0x3f544854b578a06 0xe1c496889f104a 0x205a61fc5c70b36) (w 0x3f045474ca5831a 0x2a3e16881d71e8a 0x253441480f91c05 0x2092547cca5151e)) (q (w 0x2a3c496889f1faa 0x403c31f8d84951f 0x243c48588211232 0x30fe2e38c3f151e) (w 0x1a3434c8a8f1eb1 0x171c33685c7187e 0x16bc7ca89988cdb 0x20bc0d6845312e2))) (q (q (w 0x25c6652818d104e 0x25c44ccc18d1051 0x3f121c3c5c7070e 0x60c42384f50bd6) (w 0xe1c49588d1104a 0x374a1c3c66d0b8e 0x15742d783891f2a 0x153c0d68c631ad6)) (q (w 0x26640c688271066 0x184433545eb994a 0x2b2413c8ce50cce 0x62c40180af052a) (w 0x19441b18bdd1d9e 0x73c0d6854f10ea 0x60c42384f50f36 0x2344412859b00e2))))) (q (q (q (q (w 0x17ac496892b113e 0xe1e33685c7070e 0xe1c2f5c6990b35 0x18460c68820870f) (w 0xe1e2e383871216 0x171c1c38cf91031 0x171e6a6854a870f 0x199e1c38faf0b35)) (q (w 0x15fc336ca471049 0x227a4b8c66710b6 0x37e44684a8f831a 0x2a3c1d38fd3031a) (w 0xb5a4b8c66712e2 0x2a3e314849d1926 0x25c62cd869912e1 0x199c42d857f1fb9))) (q (q (w 0x25c62f58971125a 0x3e46c28d7b1a29 0x15fc3084bdd8a06 0x17ac4b8890b0cce) (w 0x17ac7cb88ea8bd7 0x31522f5c5eb0d36 0x17aa333c5e50c8e 0x30645f349718b0e)) (q (w 0x1d5435284530516 0x216c7b24c198f6e 0x232c40e4c3f807a 0x30fe61f85ea903b) (w 0x209449b8c091039 0x17ac01e8c3f10ea 0x3f145f18fcc903b 0x63c3f74c0992e2)))) (q (q (q (w 0x2f8c2e24c3f8312 0x25c46048fc509ea 0x62447388548b8b 0x25c440e85c5126e) (w 0x3f407d80a68b8b 0xa847ab89cd0f5e 0x20f44f583551c06 0x2c54145821f1086)) (q (w 0x624053c503035a 0x62441d47af824a 0x21223d7c7af103b 0x1ebe3d78b158312) (w 0x1ebc5f1c18910a1 0x239c01e8e1b200a 0x1ebe2e285eb12e2 0x239c3d7857f1ec9))) (q (q (w 0x60c41247af92e2 0x318e4738c09908e 0xd5468ac2a11399 0x386c45c88d10652) (w 0x239c4238c630afe 0x227c499828b1256 0x17164b885c50f5e 0x18dc24a87d70da9)) (q (w 0xb2a36ac2cf1b5e 0x124c24c86371a5e 0xd0636a83410cd2 0x171434685eb1f6a) (w 0xd5442f89cc8dab 0xbec45c88d10542 0x24ac2f586d50602 0x24cc145868d126e))))))))) (q (q (q (q (q (q (q (q (w 0x1b562e2889f12e2 0x60c4018bf7108d 0x1b5401e88250316 0x225236ac9710bd6) (w 0x19c23d7c8ad06aa 0x18bc31b8da50822 0x13d41a189f70932 0x17ac01e8f650ce3)) (q (w 0x1dcc51a8c1890bf 0x18ec75085030946 0x232473d838497ef 0x380a60cc8790c6e) (w 0x18ec60c88d31d42 0x2fde23e8bf71176 0x3d441aa8d4311b5 0x230c128831f067a))) (q (q (w 0x19c45fb8889127e 0x27dc31b862f15e6 0x2fde27a84990712 0x113454181fd07b9) (w 0x350c223866711b6 0x1f4439287510fc6 0x230c128831f067a 0xa0c4a78889127e)) (q (w 0x140c5fb828b04fa 0x19c4092821f0ad6 0xe244fb86370c5e 0x37c20fec4f50932) (w 0x1ecc54083d516e2 0x94622986fd0ea2 0xa2c12887911c49 0x7f455b8ab5118e)))) (q (q (q (w 0x126431786330712 0x196427a867113ee 0xc041a041fd8d1a 0x6245b980a684a3) (w 0x3c0a053cb15024a 0x34ac09c81330102 0x20740538be28683 0x29e34681fd15d2)) (q (w 0x18ec09c8d331a21 0x20e427a8af30932 0x9442f580a70312 0x17144b886d510be) (w 0x34cc0178766814f 0x2bcc24c863b0272 0x62442141fd89ea 0x217c05381fd04a3))) (q (q (w 0x29e4b885c50daa 0x7f60538ee90bd5 0x113632483590cf9 0x6cc36883210579) (w 0x3b2c0f08d550dea 0x29c460282d701fa 0x786150872d0e42 0x1a0459c838b0b81)) (q (w 0xe9c226896f0cfe 0x399c3c7874f085a 0xe2c1c78e2e8b8b 0x1e7c43d85e10b82) (w 0x1e3c76585c50fca 0x10b473387190e9e 0x140c1aa8e030e2a 0x17062a783a70542))))) (q (q (q (q (w 0x388a2e2c5171471 0x20aa2f5c94f08a6 0x6344974649831a 0x1e543ed8cea8ccf) (w 0x16942cf81ad1876 0x1b5667882ec8d03 0xacc3b080890269 0x47c5d0471585d2)) (q (w 0x93430a85d28ec3 0x2b2c64e874d0ac6 0x171449745639732 0x2a2c25587608b8b) (w 0x24bc2e288d70a2e 0x12ae4ab89210c92 0x255c255852b0af9 0x33aa255c92111ae))) (q (q (w 0x22922bec5a50b3e 0x17ac14589110b32 0x2e922e2c94f17fa 0x162c4a2898503d2) (w 0x13ec33f41e98b4a 0x174e1768e5f069a 0x13ec4a285810965 0x16842d2867f130a)) (q (w 0x16042c88cf08c2b 0x12bc258893b0a52 0xba445f86371502 0x73c30a834d159a) (w 0x7a4452828b0ba6 0x1ec43828a07133e 0x24bc4a785c50f7a 0x44c2d08df319a2)))) (q (q (q (w 0x1c541e341e985f6 0x12c45ae84370b02 0x44c1748637095e 0x12145ba45c585f6) (w 0x16842d182fd128a 0xd340e782fb0226 0x15ca171c5c505c6 0xe842c089451ac6)) (q (w 0x169417184fb0966 0x73c08985a30b42 0x15f2171c5c5069a 0x22fc2e987e312fe) (w 0x254c17182eb0556 0x44c2d082fb03d2 0x30e449041e991ae 0xb8e490851911ae))) (q (q (w 0x6b44d98a091875 0xa2c59e42fd8b42 0x20ac17186668ae7 0x7a649084ab03d2) (w 0xb8e1538e3d0cbd 0x256a255c1d10f4d 0x33aa2c0c9350d3e 0x267c3ee867b0c06)) (q (w 0xafc7ae87190e42 0xaf22d2c6410542 0xa8439687210326 0x144c26c85428b8b) (w 0x185628e893c8ba7 0x192628e8d950a85 0x343a333c97f0cc5 0x1e846b5887b0362)))))) (q (q (q (q (q (w 0x12943b787730f22 0x197c70f86210c86 0x1e3c66d83a70b62 0x3d416c47158fa6) (w 0xa8407080e70956 0xd6c0ed8f0a81eb 0xd6e26d854483b7 0x136e0d081a30c71)) (q (w 0x82202cc05905dd 0x6b40388ae104ae 0x217e3c88c4a8f4f 0x36d22bdc57b1971) (w 0x143c1ad493d8a2a 0x10cc309847892df 0x1a42309c68b0d0e 0xebc771469189c2))) (q (q (w 0xc8c642497183ba 0x3a5c6224985865a 0x1f8c72187e49413 0x153c47b85d71602) (w 0x23445a4b3d8b62 0x40c3e44b5d8fee 0x3fb25ccc08d0112 0x34cc5cc87ff0206)) (q (w 0x12425ccc1390266 0x3a725d0cf9309ca 0x13a40a44ba58666 0x1f5a20ac545082a) (w 0x3f847474bf78c6e 0x554188834a97fb 0x306631b84ac8623 0x30e61c183850959)))) (q (q (q (w 0x31161aa86410b55 0x1d7a631c31f0591 0x109c25188fb08fe 0x260c3c085b712ea) (w 0x109e22986411cb6 0x260e32286431c79 0x181a688cd3d1be1 0xa2c35d4d3d9a1e)) (q (w 0x1c562a787149a87 0x25d45908bfb094d 0x2c161508b0497f7 0x1e326c2c4dd07f1) (w 0x3400b85d70b2a 0x27ec8054d958026 0x2a0413786fd111a 0xa2c2c8863b0eca))) (q (q (w 0x16543e0888903ae 0x1d8c2c487c70f72 0x5c181830105f6 0x2162137c013001a) (w 0x1f1c6e9cd750b32 0x1d9444688891d62 0x9bc2c888f50b2a 0x9be009800d002e)) (q (w 0x5c2c48d950f81 0x9bc4488013001a 0x2fe42c8887884df 0x1f0471687290f42) (w 0x1f1c3dc858906aa 0x16643b1830105f6 0x365600b8013001a 0x83439f88730ad1))))) (q (q (q (q (w 0x2fe40eb828b0f4a 0x1d943e0888906aa 0x16442c485950f72 0x16643b18d9516ca) (w 0x4c00680171122 0xd347a0487384de 0x1ee42fd87650f82 0x16442c487630f8e)) (q (w 0xc0c18082fb0b2a 0x5c47a864d0d1a 0x2d961148013001a 0x16443b28c9917f1) (w 0x1624150832b0f82 0xbec3b187c70f72 0x3400b83030602 0x32665b2888d0026))) (q (q (w 0x1f1c2ca8dd31111 0x32642c88eb10eca 0x9bc4398b65111a 0x9be009800d002e) (w 0x21ce13d828f1b81 0x22246ba858510f1 0x34c0128d5496cb 0xbec5104c998086)) (q (w 0x4c00680170f72 0x16761aa859c9443 0x5c3dc81131441 0x1672510c013001a) (w 0x1d943b1859d835a 0x1bcc3c6858d0b2e 0x219c009800d002e 0x2d943b14d558656)))) (q (q (q (w 0x355443e85870b16 0x3556009800d002e 0x21746cac3011d61 0x28846c688911aaa) (w 0x37066de88369aab 0x374e5ec88750312 0xd544e683291b81 0x28846ca87c70542)) (q (w 0xc0c3b188890516 0x370600b8013001a 0x1edc1038b5b0aed 0x38b439486a50f42) (w 0x16143e085d703ae 0x22241458dc110f2 0x36543e3889106aa 0x3418187631442))) (q (q (w 0x20da5adc0170026 0x3d047de862f13ee 0x16343e087651c5a 0x1d8c5ad86990b0e) (w 0x36543e38dd30606 0x28841aa8d55111a 0x9bc3b38d8d1122 0x9be009800d002e)) (q (w 0x28867168c931f91 0xd54510859710b1 0xbec7768dee96b7 0x4c00680170f72) (w 0x2d6c2ca886c9aab 0x9bc43888911aaa 0x340098d950f8e 0xcac2e24b5b802e))))))) (q (q (q (q (q (q (w 0xd3c3d280fb00d2 0x2a143cd888d06a6 0x1d9c0fe8a211f92 0x1ee415081d70b2a) (w 0x276c18182fb0ec6 0x9bc438888316b6 0x4c6ca87c70aaa 0x17165c88017001a)) (q (w 0x17162e2858d10f1 0x21d43b385c10ec9 0xc0c5ec85990b26 0x223413788711106) (w 0x1f1c4338d550de6 0x5c00680131b2a 0x3db22e0c5c51112 0x1ca439687a10fd6))) (q (q (w 0x17043b181d71c5a 0x1f1c2eb8d5506aa 0x5c00680131b2a 0xdd22e0c5c51112) (w 0x13ec69f4a858656 0x2a144468c2316b7 0x1d9c1d385770baa 0x1cdc56088790b22)) (q (w 0x25f435287a114fa 0x21c471687290e56 0x1f1c2e0878904de 0x5c14581d71b2a) (w 0x17144448013001a 0x17ee34685fa9723 0x6ac3858b5915a1 0x1bec38c8201174a)))) (q (q (q (w 0x75c150888310ce 0x34fe1d3834f06a6 0x15dc2ea8b5b0d11 0x2d6e1d38975140e) (w 0x38f44b184d1170d 0x258454b84fd00d2 0x187c312887508a6 0x15dc2ba86950bb2)) (q (w 0x25d45038b5b0552 0x1d9c1d38d3f12fa 0x22346ba88790b22 0xd341a9834f0bf6) (w 0x8a40eb828b1722 0x1714444888310ce 0x1e2413788710ad6 0x20546ca87c70b82))) (q (q (w 0x15d6009800d002e 0x12943d9862119f5 0x18962d884530c1a 0x189443a86951b41) (w 0x2ed443d82d30baa 0xd341d38975140e 0x18963218d0e85a7 0x197c7658cdb0c12)) (q (w 0x1f4c38c878f0f62 0x223419585b105a6 0x8a41a6834f0bf6 0xa842b5888910ce) (w 0x387c73c42d38a9e 0x11246708ecb0cbe 0x25f44fd897f089e 0x16c439b87390d7e))))) (q (q (q (q (w 0x220c433832b150a 0x1a3418d49638542 0x1d941698963111a 0x21cc2cc85930ece) (w 0x21c42ba88590606 0x22246ca87c704de 0x20542e087890b8a 0xb4e0068013002e)) (q (w 0x1e241698b170f71 0x3400981a10b82 0x7f2169c815002e 0x17062c485758b0a) (w 0x162c3b18b65111a 0x1f1c2e282d310fa 0x205413788711b2a 0x9be009800d002e))) (q (q (w 0x3612169c46f19b9 0x3e4c1cf45c589da 0x21ce2018eda902b 0x142a4b1c407166d) (w 0x102c1fc450b936e 0x194c7bf49b78a8a 0x2d961458c4496b7 0x155c24c84cb0cc5)) (q (w 0x122c1fc45578712 0x130e27684c29723 0x28ba67dc42313dd 0x132c57b471d8e3a) (w 0x17162e28544945f 0x18bc2f683c70969 0x2d5269fc6870d12 0x186c5904b5589ca)))) (q (q (q (w 0x186e4cf85d71c62 0x15a618f832b0ad1 0x25426aac2cd10b9 0x2e445434c95992a) (w 0x3400b85830776 0x2a1e0d1819f0026 0x5c1aa8c510f71 0x67c009800d0342)) (q (w 0xfbc5ad4b91869a 0xfd432b4b5b87ea 0x12141178e3b09b6 0x15c41d8856e9b0b) (w 0x15be26584988763 0x1c7a65ac4cd1969 0x365615087191ebe 0x355618f832b1aa9))) (q (q (w 0x12626e0c18d04dd 0x39441b8dd389d2 0x361428786569bdf 0x8be24284db045e) (w 0x2d8a32bc40b0a89 0x145c3418653136e 0xc7c16649b78d2a 0x16ac6c2c19d0342)) (q (w 0x26dc4488b910c82 0x370443a8d7510ba 0x13ac2e345ab8516 0x16ac446869b150e) (w 0x1d8c2c48cef0776 0x21d42c287650b16 0x3400b85ff1b82 0x36c42fe45ab8026)))))) (q (q (q (q (q (w 0x13ac77345c78452 0x25bc2e385f307f2 0x68c2c185850d36 0x145c66c43f9833e) (w 0x198a275c5450a96 0x17fc27584cb1b0a 0x16c46e088750452 0x1ecc4bf8d7510ba)) (q (w 0x8a614585d51c9a 0x22442b48b9106e9 0x1cfc11486950c76 0xfe44468e4d0f7a) (w 0xa2c2d585830baa 0x16143b2858b0ec6 0x21d40d1819f0bfe 0x4c00680171b82))) (q (q (w 0x2db44d48e4c8453 0x18ec3b185690516 0x224444686410b16 0x370443a86950d36) (w 0x1754009800d002e 0x13ec2e2883687f3 0x3e453081830882 0x25d43dc812318ce)) (q (w 0x1d9c17a87050f22 0x21743de87b30f62 0x35d472685890c7a 0x220c43387630516) (w 0x8a4438826f024a 0x16143b283f90baa 0x3400b8dc110ea 0x7f21fcc58b0026)))) (q (q (q (w 0x2234275c5890b16 0x8a4438858507f2 0x15a6758885c87f3 0x35d42b4863b0a91) (w 0x7f43b18437111a 0x162c1e2842f0eca 0xfe42c185850b12 0x68c0cf822910e2)) (q (w 0x3400b8dc110ea 0x60c00d419f8026 0x15020d1c4e90037 0x166c0d18eb30a3e) (w 0x2d24448869516b6 0x1d8c3dc828b03ae 0x17fc2b482ff05ea 0x1f041378dc110ea))) (q (q (w 0x4c0068017033e 0x8a615c888d0aaa 0x175c3208ee10c11 0xd3463443f98b62) (w 0xbe474381df133e 0x95c14380470fa6 0xfe44d98b6d0f72 0x175c32086f313c2)) (q (w 0x1f0444188671cc6 0x35d442c832b033e 0x95e009800d002e 0xe9c07c8bfb0e29) (w 0x219c26d848510e2 0x1ee42cc87670656 0x67c3e08cff05f2 0x95c448869504de))))) (q (q (q (q (w 0x35d442c8dc110ea 0x136e00b8013001a 0xafc62583891bdd 0x1f743ec87210f26) (w 0xa8426d863f16da 0x21d467f82f90f72 0x16c40cf87c11b82 0x35d442c832b04de)) (q (w 0x2244009800d002e 0x223411487c704ae 0x8a6009800d002e 0x6760ce81a11aa9) (w 0x68634a84e91e2d 0x9bc00d8dc110ea 0x95e009800d002e 0x3a1c31d81a30a89))) (q (q (w 0x10b41a687b909f6 0x224443886bb0c3a 0xa2c0ce8257045e 0x16443b385930ec6) (w 0x21d4446822910f2 0x67c3e0826f1b82 0x68e009800d002e 0x139c34d8b5f0b35)) (q (w 0x1a6c7d588ea8453 0x23ac2c9822884af 0x1a6c0cf85ff0796 0x67e6e088750346) (w 0x21b42c885ff11c5 0x21d40d1869b033e 0x13642a2419f9b82 0x8a60868a048347)))) (q (q (q (w 0xe0e1c283831815 0x156226dc5b70cb9 0xe944f74569879a 0x17163a283b08b57) (w 0x5622e3c5170959 0xe1424a45fd813a 0x1c560cf861d8702 0x21da433c18d0f85)) (q (w 0x14746ea48838bae 0x26de28a8c7a92df 0x1292502c50f18f5 0x39943874a618c42) (w 0x43c3d64a8792a2 0x1dc3d64b5b820a 0x3843534b918102 0x301471080069817))) (q (q (w 0x3c5a003c2d1000a 0x3c38a4c698d2a 0x36ac00c8cd9995e 0x152c2888cef88d2) (w 0x355634a85450fe2 0x25726c2c07b1f49 0xf2c2ca8f3f1aea 0x37060c188549b63)) (q (w 0x21bc24a4def89d2 0x383e167886f8fae 0x27ec4bf8ae510c5 0x27ec4bf8ea895cb) (w 0x152c20484989c47 0x144c28e8c1f09da 0x187c3304dcb9b96 0x11942378c1e9c4b)))))))) (q (q (q (q (q (q (q (w 0x372c0c388549c5f 0x34126e5ce2f101e 0x12644ca862f0822 0xc046834d058926) (w 0xc045a68d369a0f 0x1e22162cd07058a 0x1252721c4891a66 0xb140e28e431a5e)) (q (w 0xb1668382490602 0xc0416282110271 0x31fc37c42c5918e 0x25d450387571ae2) (w 0xe9c2a7878f0f2e 0x257c5ec8eb48df3 0x24a437c855b0b62 0x153c482847d090a))) (q (q (w 0x23bc3c480391912 0x165c2cc895d1232 0x162c4a6894303ee 0x6fc0de81a505fe) (w 0x6fe1628833118e 0x60c6978dd310a9 0x924419818d126e 0x25347ea89188df3)) (q (w 0x341e0c688328f2f 0x38bc50c4d2f858a 0x57417281431f26 0x203c274849902c2) (w 0x28660c1818b10aa 0x2c3e0eb854f161d 0x1be46978a19126d 0x6fe1628833037e)))) (q (q (q (w 0x257c145832b1c8d 0xb1634f869b12ba 0x1be601a85650395 0x1be450ccdef0931) (w 0x2b5a697c8330572 0x341c49b4ad783ae 0xa8454e4d2f9a5e 0x35c601a8498953b)) (q (w 0x31a6f7cc8d001d 0x4e2721c0d1086a 0x155479f4e47805a 0xcac4fd8a669cbf) (w 0x2a5c1028ab70dfa 0x23245a14e6583ae 0x399446f886f0c6e 0xe9c784813500ba))) (q (q (w 0x6944488e5f0796 0x391c0e58585129a 0x397e49482b9115a 0x124435084bf1f85) (w 0x28e437c858d086e 0x72c4fa84850962 0xae42988e471cbe 0x2f8442a46f98c7a)) (q (w 0x27d6195832912be 0x9244fa81a514cd 0x93615c81c7049a 0x25744fac28b0401) (w 0x93438f86a50b1a 0x6942c2894d03ae 0x93615c81cb115a 0xca442a84f502c1))))) (q (q (q (q (w 0x80437e89fb14ce 0x75c4ae86a10516 0x6540984be1915a 0x25f435282d901de) (w 0xcac53387190e3e 0x75c5f085ff156e 0x6561508531115a 0x25325f0c5230af1)) (q (w 0x92c12681950b0a 0x6940e581c70492 0x1be417d88df0572 0x13cc6f786a0832b) (w 0x63c42a880f09ea 0x125424385310312 0x36544dd895e838f 0x3d1c79f8db1129a))) (q (q (w 0xe9c56841cb9232 0x35d44af424983ae 0x25744a180a71b63 0x9244a685870b0a) (w 0x72c1e5813101de 0xa8429888ad038e 0x18bc00e82fb11be 0x35c424a84851252)) (q (w 0x65401680350062 0x37f416241958df2 0x6946b8824d1e12 0xa840ca8937115a) (w 0x72e31d8132838f 0x1522126c24d1e12 0xb409c863b1b96 0x136460f851d049a)))) (q (q (q (w 0x65449b81c709ca 0x391c5118132832b 0x2a120e3c8df05f6 0x6540e3424d8516) (w 0x3c2409941959a5e 0x71e0ca83031c8e 0xb16610896d0f11 0x35c416285930399)) (q (w 0x24dc42a880f09d2 0xae40c681830316 0xaf43118b6c839b 0x1e643ca87210fb6) (w 0x1252162c5b11ad6 0x65237cc485006a 0x6fc0e38833039a 0x10e421e84b2832b))) (q (q (w 0x71e0388c80837f 0x73627984e1001d 0x3a3c4c3bb1659 0x25b66b884e509b2) (w 0xb0a511c4e51e29 0x34ea596c0e5066a 0x122424a4c2189b2 0x56c1a481609903)) (q (w 0x1c6e38d81308693 0xe4a0fdc05d03f6 0x143c2bc4d2f87fa 0x372e2918f929a77) (w 0x283a6f7c4e10925 0x283e2a7885703ae 0x218c507838f1b29 0x9947364a0f8542)))))) (q (q (q (q (q (w 0x29360558a4f149a 0x397e47a8cff1269 0x397c49b8bd912bd 0x25564aa84949ccb) (w 0x25f42c28e2d1295 0x18f2733c7371282 0x39e65ec85310b02 0xa2c4e68e6706e9)) (q (w 0x3bbc09c4e678542 0x39ee5ec81330206 0x4e4249802f13e5 0x27ce2748dd31a66) (w 0x39e445587e11ccd 0x39941aa8e7b13e6 0x39965ec888d0a62 0x2f647328bc711b9))) (q (q (w 0x36c43782ca9ccb 0x34cc09c838107c6 0xe1206dc4950266 0x36e06d84891a66) (w 0xf8e7238e1d12a9 0x399446280db81b6 0x1d82723cbd9111a 0xb7c51c47618c5e)) (q (w 0x1a5467f87610d0e 0xfd427c47618a2e 0xecc0074e6587da 0x102c74943b98772) (w 0x662733c4bf0862 0x1fdc6e9816104aa 0x197c479831f120e 0x1f8c3f3897f0f6e)))) (q (q (q (w 0x66645d85b1116a 0x277433e8e11115d 0x25fc51742558c82 0x190412a87e30332) (w 0x13ec45d851f118e 0xe646f041998c6e 0x28be1aa86ba84ab 0x3a4c23281870fed)) (q (w 0x284c2a284e509b2 0xa2c51788c70a3e 0x3a4a6f0c585117a 0x15142318e1189b2) (w 0x39e6511898f0a92 0x241c31d8de11186 0x38c26f0c9d71076 0x1a7c73c4e7b9342))) (q (q (w 0x9544c785449cf3 0x4945208de109d2 0x375a6f0cf7d118a 0x31145c48907088a) (w 0x199c3d94dd78b62 0x13a474a8667920e 0x147c5098545088a 0x22ec2d88dd7118e)) (q (w 0x29047be88c51bc2 0x39e4461828b024a 0x6da6ebc63d13ae 0x8ec67083231cde) (w 0x80474086630042 0x1cb4382897f040e 0xa2c74a87bd0f66 0x189c670423b83ae))))) (q (q (q (q (w 0x6dc37686ad1df6 0x281c10382010042 0x1ef43d8872d0e0a 0x3a4a737c1d70516) (w 0xb6a747c46f08ca 0x2fc1b780a90082 0x1bec381897d0d9e 0x1060db80970402)) (q (w 0xb6c3138e0b0201 0x281c1b781d705aa 0xc00086fb12fa 0x1fdc0378041040e) (w 0x1bb42c888b51d1e 0x1ab436586d90d92 0x17642ed84b70da2 0xc8c73783771a1e))) (q (q (w 0xa2c2aa88bf1162 0x3682020c44503ae 0x39d41bb40978baa 0x1c1439e87bd06ea) (w 0xa2c03782070d4a 0x3a3c2888b6a8153 0x164445a80a90fee 0x16e40208a2f118e)) (q (w 0x22fc222823b0b6e 0x75c145814b0aaa 0x263a020c585117a 0x1042a5854909da) (w 0x10670d88af024a 0x102054cde119fd 0x241c27d85450996 0x231c1aa8a2f154a)))) (q (q (q (w 0x224c0eb828b0152 0x22f470d88af0b26 0x1062c688c30b0a 0x1060208f7d1189) (w 0x175c0eb8e051489 0x2fe2c988928153 0x1cb43f2879f0152 0x23141aa8e310fd6)) (q (w 0x230c34a88c70d36 0x642080c0410d3e 0xcb46c386d10dd6 0x1aec3d88323065e) (w 0x371414585d71da6 0x49445f81cf03a6 0xd5c1a88e3c8323 0x18247188c650892))) (q (q (w 0x1e843d887e706ee 0x23e40c88577140e 0x22d42eb856b1162 0x295c45b41918516) (w 0x16442c988930322 0x49408088af1482 0x231c34f88c30a62 0x10434d88c50d2a)) (q (w 0x4062c288bc8083 0x358c5fc40418082 0x22dc6c181fc8323 0x391c1818197036f) (w 0x231427388c50082 0x1b2631d8dd68477 0x34743fb46cb8996 0x1b3e2cb88930512))))))) (q (q (q (q (w 0x230c1458d791125 0x1a546eb46cf8d9e 0x1fdc22b8b89118e 0x1b2c36781390102) (w 0x132c45d85b1116a 0x230a365c0410476 0x2bc436586cf9cf2 0x360c364c4cb0d92)) (q (w 0xc7c770860c8d97 0x1fdc0b0828d08ae 0x19042d880810056 0x584051847a8dd7) (w 0x152c3f8831f1592 0x290431d828b188a 0x22ec09286eb0272 0x22d4364823b0082))) (q (q (w 0x231a051c5ff0d96 0x28e36480a318d2 0x2f1a375c6951eb5 0x231c62288af1482) (w 0x6641cd8e930dd6 0x1264145832f090e 0x8ec45d81250926 0x1040fb859b0d92)) (q (w 0x28c41d85ff0d96 0x8ee54588b68147 0x28c44989d71af1 0x147c46340a38d9e) (w 0x1b2e272898e8d93 0x2f6c0928a410265 0x33f2376c0a3115e 0x22ec3208dcd120e)))) (q (q (q (w 0x1bb436484fb0082 0x2cf42c488bc8ddb 0x124c4f9819913ae 0x13ec02088bb10ba) (w 0x1b3c37686c90d96 0x6647d788c48333 0x28443278e928d93 0x1042a587f119ea)) (q (w 0x664462869b0d96 0x132c6eb40418d92 0x305a020c0410a8a 0x2fcc52041999cc6) (w 0x224a327c12513ae 0x28c77e46c98b32 0x162445a40a38266 0x10431d80a28d97))) (q (w 0x28e0c787f68083 0x2bf405146cf95de 0x10ec2178e650147 0x22e42c48009078a) (w 0x140c21346ed8082 0x1a2c21f80a2884f 0x10445c85830176 0x147)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1491011),(3,6287762397439232959580875475959812),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294169),(15,34155733401252737667211269),(30,1139537711398584407),(32,123707138973748),(40,113260906021007),(41,824253301151514774),(44,7342659925882862485639),(47,10330568516986596392967),(48,10330568534578782437383),(53,900803498021822473),(54,38387195238940657773371433),(75,1153061707440439407),(80,846771848238809221),(81,1563332545635197890116479057972407716532458931299076317236),(83,9335079445170799050839),(84,108210298408854293053890601),(90,837764099563708551),(91,8781650092566125265031),(92,140201625510042),(93,105014636109975),(94,9445872500153563643956),(95,125906161401896),(107,124824616366432827151122451),(108,68916188137913343383117974),(109,101167217787033),(110,2150098843603716468584700197396484),(120,1396149973036507155),(122,540419908405385789073630399235132445892629),(128,125906161811508),(158,1270067325613342747),(164,981889732597473426),(180,139102650998985),(186,4868342873544436110257308260958405),(200,314473646274732458521425010729),(201,421967749017621098016838501415330152333316),(202,17047003262),(203,16980386007),(204,4686036006804967432262),(205,13245334269153927553118),(206,10939768893),(207,1335409),(208,17114603677),(209,140752589668571),(218,10773348923201055662084),(219,626466576767651714681696985140),(223,131406069620886),(227,89464311009554755215458329),(228,1026915284316102788),(229,17248231574),(230,121509860581509),(237,38387896273771052065546287),(239,262460819745340580137078677510),(240,589386673847065438610858651662851745628200),(241,10847144912193109417990),(244,7181353014),(245,8523251547150365376687),(246,1040455772629491847),(248,819750800968704134),(249,1035927981531660455),(250,1035923583082487942),(252,130868507639794965915516969),(253,93697395971545786210361353),(254,1139536063473451095),(255,60755311661711939268050996),(261,126455716831369),(262,33249260523574189116170278),(265,10920801280799883427865),(266,69521167673662057521291414),(269,38388006954235494054682697),(271,548888),(272,8892253978219175354504),(274,1387177408666705956),(275,1400681610680434729),(276,123709488152729),(278,1396149973305188390),(279,76776087740493725991239843),(280,102266259734690),(283,7261835529744121302002566739337220),(284,10920963408737201324040),(285,999907981007700020),(287,1603336999258267693),(288,130870204740245898366582796),(289,1080961229026295973),(291,138003609215111),(292,31133049917338539434254358),(294,11806479219254102499369),(295,999920074092650643),(296,109961632555080),(297,32644723813290777401393160),(298,15369773261),(299,16980508897),(300,886396201694690895436865437737),(302,1612345298024652847),(303,3992146471252161624255490651304732565120294978),(305,936857034120347781),(308,72543223797123918272233608),(309,8301971695703124467847),(311,1335320),(313,767606847874518221259964350482),(315,77078245453459833969164438),(332,77077913146324988097437841),(333,14093884496543895789647),(334,1080967826297438376),(340,1396163716931960851),(344,15237573608719084118071),(347,837769598330101906),(354,37783101291044111051563044),(361,1013431975707648145),(369,517249969381994377072934743620515988398126),(370,125355601207437),(382,3948067158065498464297),(387,1396149423549374502),(389,126035017979635242799349786),(392,1135028614817218715),(395,9408979012007419863202),(396,123709488177287),(397,17181253785),(398,9408654724793481052317),(403,77380587588826833874542796),(408,51177427936563469212387985891740778502),(411,1026932878649892999),(413,1139514621721690274),(414,1139514621251829917),(416,1080965075907518576),(420,9298149904035226034316),(429,1153060607929073883),(431,1148522920622260386),(432,1148522920420991122),(443,1657386792661942313),(445,188022797295683),(446,1747451636101980164),(448,887298196832829572),(449,9408807840581996822660),(450,950348591616016516),(451,626467181525754474167832739927),(456,1459208065542299652),(457,1459221259950268420),(463,1026932878649892996),(466,13208377720165357969481),(472,886463599641378489965073776712),(476,8043748802220925706402),(481,1035945575865450695),(482,963883583378350214),(483,1035941177416278150),(484,1035945575865442438),(487,11363649242107861958661),(491,9445881522747256332450),(496,77380587588826834210095305),(497,101167217713285),(501,15053020595190753755202),(504,279807395833728110513388732462),(505,932334193106534532),(507,12618144960200965808201),(508,38388006967746293205008432),(514,13577312605486631723077),(522,9445746397714058535058),(530,1657386792527716423),(531,172884213875445636570721399502597370593284),(533,1842030525603495980),(534,4685981958111276752969),(544,1076487318427582614),(547,12101501009351378804804),(550,1720444882952609847),(558,2271892347914856037619194541916176),(577,10920936384940078211079),(590,13208364209366274596947),(596,7379269648765816537155),(597,2150098843603716459575852614696964),(606,572019282264440880),(609,1013431975708008605),(610,222108194734179),(611,1794203),(621,14020088513050473889869),(629,139103724929111),(635,9445872513899338244253),(639,119688342092277903713206338),(642,2150098843603384418180325745795078),(645,262472306053458114634320543810),(670,69521425950599287018160262),(680,104465887043719),(681,1080994217999245484),(683,14020088501502648746021),(687,1603340847749865477),(689,77380661434325732129415330),(691,8744788123567508594866),(692,107598382897339361682595911),(695,1605725),(697,34156213174254881468891177),(698,1139537712740892759),(700,122060489285782),(701,15302680775),(702,208915598762037),(703,17181352089),(704,1157563651021733984),(718,38387195256940211869229097),(722,314474553079592963810383011860),(723,277331515939669825596911108140),(724,1333121018059104264),(725,3991987215781190081523141789265487285484634156),(726,12282208403),(735,13429734148748914294828),(736,139103724437591),(737,307042076661112988414421516332),(738,983032594112195068440603115592),(739,1148541614467727558),(743,77380587539285585618550941),(745,15101288656),(754,945824577910313307724025806892),(755,99143871148963304418385990),(756,311994441502579288907440308268),(757,1657456611449118793),(759,3984960646211910934569),(762,1153061709319823535),(763,12618523288958749302857),(764,140204511453359),(765,9408979020254427988142),(766,846771848238809233),(776,109961364119624),(777,631424986164411113573784813758),(778,123709823770769),(781,68625127698899583332016240310006505542),(782,89070240841860),(786,2535605767862373051751216791896108),(789,828762947891413139),(804,1013430876330508438),(805,262470492037476336092465086468),(807,886420986592765159264221962292),(808,77380587593326032367927453),(810,1148555905367113890),(811,1153045214564851917),(818,100066027905078),(819,13614507860100872241244),(822,123155772538904),(824,1139542662422372509),(828,945862663279975253389777682526),(832,563008784071827497),(840,17114554525),(849,1751936540138848260),(850,3481897),(851,1769950938648330244),(852,1787965337157812228),(853,11437445226701466705942),(854,1751958533056086060),(855,1823994134176776196),(856,3318039),(857,1842008532686258180),(858,100617461973145),(859,15385147558008749203476),(860,2072795),(861,38388006967746290587762736),(862,14094467165),(863,4169450593402741030960),(864,67102135271651103778979985),(866,3318025),(867,3350793),(868,110512998613032),(869,127005673193524),(870,1148544363783618662),(871,515037463649944127347847077940),(872,1769972931565568044),(874,569514685130579030131716055190),(875,3318037),(877,14757638466543202484230),(878,1607847196626649136),(882,3547417),(883,3219739),(884,3318043),(885,9408879932815751930063),(886,5111739215219418429008812472049716),(887,3219749),(888,3252517),(889,38388006967746290856157237),(891,3252519),(892,14429757573),(895,3449129),(896,9298019301845659697308),(898,3547433),(899,14352044320389790793794),(900,14499618272979467206722),(901,1783483730447679532),(902,14794766178158820032578),(903,1819512527466643500),(904,1802455),(905,14942340130748496445506),(906,80273342496881),(909,11437670451213391773734),(910,11400659863431165681693),(912,3547445),(913,2548009),(915,3137847),(918,3547447),(919,1896082519909613618),(920,999903580948406407),(921,1035946125218201747),(922,13577312604386918735920),(927,3547457),(928,3252549),(930,3252551),(931,3318085),(934,140204712763580),(937,37783101282021519170609160),(938,3481929),(939,3514697),(941,12618036865012607426579),(942,1544801748974714930),(943,14610298737421724516418),(944,140202833797303),(945,756685010740740136),(946,1026900988382969956),(947,900800198816596040),(948,210015244632123),(950,279805582297442758076450619465),(952,3449175),(954,1544804499565822014),(959,1134987379439861884),(963,3514721),(964,1040455223410835663),(966,1080944183911415920),(968,3416421),(969,3449189),(970,3481957),(971,628943060570866151695617171481),(973,255046176679795866753950859272),(975,3449191),(976,3481959),(979,89464237222577361268318233),(981,114861087796419309096181828),(982,963850593599782998),(983,1144014372185038888),(987,3481969),(988,819735405523927094),(991,10773389486384832880644),(992,1035908187637710950),(993,684627416702812184),(994,1008886589873487968),(995,810728206269186100),(996,657604719426961424),(997,1032519373351505834276999733268),(998,14020556928097073471548),(999,13134568224770857803817),(1000,15385039458423552778281),(1002,15369732229),(1003,1720525),(1007,3137845),(1008,138548934582325),(1016,140752589652175),(1017,51177427936563469212387987540404125700),(1021,905324690440110215),(1022,51177427936563469212387987541813526534),(1028,1441214007326769193),(1033,4612235513113841639501),(1034,8043708269824212246660),(1038,98966516277300),(1039,8412544059460740776073),(1046,14647106653327127003140),(1050,15302459539),(1056,1337628469735735332),(1063,1711436585126060123),(1067,13134545706772720951337),(1069,140754468380829),(1071,1878060425154437188),(1073,11363649245956354228265),(1074,4612194980714644938793),(1075,684627416702812257),(1076,1544768760739938326),(1077,108210298332287599078989862),(1079,14094500005),(1081,1477231810236194886),(1083,13208364209366475923529),(1085,13208364209366677250121),(1087,4686022490505305563183),(1088,84628017435285879810891796),(1089,108203546837467422681391177),(1090,15089828501747556081668),(1091,1026940575633997924),(1093,10846928735012546469897),(1095,1540282755445891091),(1100,38388006882169101574660118),(1107,309522188201359284755134529580),(1113,1148541615004549255),(1120,1711436585125765173),(1124,828762948696744071),(1125,1153061709319733421),(1132,15101255863),(1137,9445872508401713160393),(1139,1153060608935755933),(1141,1153060608935756001),(1143,900821092691943571),(1144,1148518522240155798),(1145,13577366650332836864017),(1146,17114833080),(1147,14093884498193834369118),(1148,8486403092793753395252),(1149,983027757818548728225922727940),(1151,8855473082259450224692),(1153,100617462030469),(1155,98966516506685),(1161,1441220607819104301),(1169,1657386792661942317),(1176,12101519029247312207942),(1182,1153045214095073425),(1187,262474118076930293647676858374),(1192,1819524075560099884),(1194,115461070200965),(1196,10268844167),(1200,12618036868861838114889),(1201,269902968640626434001976442908),(1202,828761848849604741),(1203,855785096552554646),(1204,846777897163497605),(1205,1720444885033271358),(1206,123708883902597),(1207,1013423726082072711),(1208,463918594066161671),(1209,1148536116574019782),(1210,3383639),(1211,215426352508498191853126230041),(1212,1481735960290443286),(1213,31133308234815862963617800),(1214,3383607),(1215,3416445),(1216,1589839396126556220),(1217,37783470270965980770877486),(1218,2576175536713622981926657091674158),(1219,1153061708313116883),(1220,1802459),(1221,1396183508611162134),(1222,38388006882169101574660121),(1223,1013432525396541492),(1224,1540282755446104086),(1225,2056412),(1226,140754468831452),(1227,1396149973036736534),(1228,126454038577249),(1229,1144019320726470803),(1230,140202162667673),(1231,3383679),(1232,3137917),(1233,84122774044758),(1234,1013428127551529110),(1235,14094508165),(1236,3121521),(1237,37783433377478385121067088),(1238,11363464594523139842073),(1239,140204713017564),(1240,8707854093673433104436),(1241,1612349146651205702),(1242,3121473),(1243,1013428127752904839),(1244,140204712886460),(1245,6247616059698610531864942471454761),(1246,14093884498192760496183),(1247,17114521750),(1248,13245226163519336554518),(1249,2548021),(1250,1148519072331514006),(1251,1148519072331612310),(1252,110511119958040),(1253,83569595187224),(1254,30527664611779644701933609),(1255,15101255833),(1256,3137879),(1257,124258908258427),(1258,1802387),(1259,101715093651496),(1260,4686035996358532849689),(1261,17114734776),(1262,1720444884831944759),(1263,1612380483202375750),(1264,38388006967746293205008422),(1265,1992356458997280194564),(1266,833251703238492188),(1267,14765629641),(1268,8855464086055177527368),(1269,4685981949314176983088),(1270,3023207),(1271,262470492037476332793191841836),(1272,103366442524819),(1273,1013411082101039257),(1274,1333127614860410916),(1275,16980263069),(1276,12617965749),(1277,3416373),(1278,122060220784775),(1279,1139511873076895901),(1280,1391626030229389320),(1281,140754468741342),(1282,1013430327111729287),(1283,3383655),(1284,1000287590490664064107285938198),(1285,1720444883154198590),(1286,950360688727212182),(1287,255046176163273525740431646761),(1288,140754468610253),(1289,140754602959056),(1290,38388006967750141026107440),(1291,38387564232372776082063408),(1292,1144038013564600345),(1293,38388006967750141495722032),(1294,1153045213625245893),(1295,103374632023873477340020758),(1296,255046176679795871702692831273),(1297,140753663434957),(1298,900805693891215385),(1299,1715904446934171668),(1300,3121509),(1301,1391681012522254396),(1302,37783433282875301464145940),(1304,13758963869),(1305,110511187476625),(1306,12349284361),(1307,311992929976338370547801489474),(1308,14899929238),(1309,38388007008281438160666684),(1310,3121463),(1311,38388006873147058443141158),(1312,101708449873944),(1313,1153054010859290831),(1314,1396185707164614694),(1315,85772108308504),(1316,2531625),(1317,34155880916661281571020838),(1318,5152286701149666038388835004514439),(1319,76775054650753708889129102),(1320,1400688211777126460),(1321,37783433282875301464260644),(1322,2271904730338006202848682145497134),(1323,118209849516185),(1324,3449161),(1325,1153061709319880926),(1326,38387896201690914952200230),(1327,12618036865013211799574),(1328,1540298698364862486),(1329,37783433377471237355864141),(1330,1878069772278267964),(1331,1387141674270367780),(1332,11990861078954968186946),(1333,1603349094557589540),(1334,1144052859321188536),(1335,12618144956902162448454),(1336,1396149973036736550),(1337,7674768858908179153032),(1338,13134536697924198768681),(1339,9371945888628964769934),(1340,824242303081619480),(1341,3121495),(1342,3514711),(1343,28412966863738020437475350),(1344,10920927384338698674214),(1345,1396185707164639270),(1346,1441220604396478512),(1347,1000371008844342418965220769836),(1348,1711437685778513980),(1349,14899929286),(1350,8855464076159572877366),(1351,272377941987911969985345806358),(1352,1711436586065731629),(1353,279803768023152502811975254024),(1354,24181209932205710035435528),(1355,34155733401264832295256072),(1356,4686036006802551136309),(1357,12101392913613734617113),(1358,215423631761244696245591810068),(1359,14020088513049064480837),(1360,846777897297813668),(1361,1612356293946564646),(1362,38387564200847577482453030),(1363,14899929223),(1364,12282405028),(1365,12101573072442572193860),(1366,118209849270419),(1367,1148555359906676799),(1368,940942028867029695485570678852),(1369,851279847053607069),(1370,1157550457016516708),(1371,141295700902000),(1372,9224371956933029675165),(1373,8781663603365007376519),(1374,28412966863738020437499911),(1375,2924873),(1376,10920981453922841731110),(1377,940942028867029695485570416676),(1378,101167217918125),(1379,900799097895395409),(1380,990895282651799685),(1381,103366375415972),(1382,104465887043734),(1383,11363433067675876753413),(1384,31133049903827740552118294),(1385,8301953676907440742550),(1386,1153061709319880894),(1387,11437445226701668032534),(1388,1720413),(1389,963856088674517017),(1390,7379508339545664528436),(1391,1540278906014556182),(1392,10920927384338228887560),(1393,120958896808083),(1394,126035128835757662777286697),(1395,89464237222577360865640473),(1396,139648446742625),(1397,97867072192659),(1398,1540300897656692758),(1400,110513267875973),(1401,16979828883),(1402,120960977436829),(1403,14020088513050473963612),(1404,15237582624166085640230),(1405,14020088513050473570349),(1406,7674552683927042113669),(1407,76170444054393367708278924),(1408,38388006967749042118574128),(1409,38387896287284599256899625),(1410,26296424243129542303227924),(1411,124825391327875845084078121),(1412,1802309),(1413,4612194980715517411345),(1414,1144038015242321948),(1415,32644797613767974040444964),(1416,1761476),(1417,123155772080153),(1418,125354795368545),(1419,140200014921881),(1420,120957151789188),(1421,633901773896658357116427010258),(1422,10920801280799883444249),(1423,1612349146651058246),(1424,15237506057473788264470),(1425,1085481871150817416),(1426,14093884496544566927454),(1427,14130701413051953504329),(1428,631419243840446821342454792354),(1429,1607853794636169276),(1430,11363757328497979400217),(1431,14430027926),(1432,1153061709118447806),(1433,1062975421307985957),(1434,60150848751903525773131908),(1435,262472305979671133941301526556),(1436,314470321470415540720478142508),(1437,1612345297018077222),(1438,38388006967746293205286953),(1439,4169450589554852831249),(1440,34156213174254881468710950),(1441,569516195697485668369336287366),(1442,172884213875445638383925584918761343156265),(1443,1855545176266244144),(1444,38388006967746293204910118),(1445,101166278189191),(1446,828761849185116293),(1447,1008890439305035872),(1448,34156213174254881670037540),(1449,1612356293946564678),(1450,140752589529289),(1451,4685981958111478079561),(1452,14647106643980540108804),(1453,7896030706402270937174),(1454,6641516992599805034512),(1455,1153060608197533916),(1456,1153054010859307215),(1457,140752589611216),(1458,38388006967745190941876265),(1459,1153054010859249871),(1460,1153045213625295005),(1462,14020088513050473963580),(1463,1033125766064871882756),(1464,1040455766186188839),(1465,1499289),(1466,69823399128553619046416534),(1467,14093983877),(1468,14765072517),(1469,8781474434586324025489),(1470,487341180580489076776048147448436835418128),(1471,846777897163235461),(1472,9445872513900143747260),(1473,8855401035659521876039),(1474,38388006967746292735410224),(1475,37783433377477284535599152),(1476,38388006967749041380261936),(1477,1400689311288770615),(1478,8523224525002509566087),(1479,13208364209365737611302),(1480,7895895594564756512854),(1481,1135011021691650204),(1482,1031425481885761669),(1483,402913099930017104501879787373371544715268),(1484,101165338001424),(1485,828762948898250902),(1486,314470925933248783541657018376),(1487,1612349146651205670),(1488,8449622215535994978509),(1489,77380661420845722727334094),(1490,11363757328498919055401),(1491,7748766889280406320438368174661726),(1492,13577375657532561612848),(1493,131951059410985),(1494,828762948696850495),(1495,55314555042511816999641128),(1496,67706598221985866740383840),(1497,990895283188768901),(1498,13208332683068834390054),(1499,8855121781692070961176),(1500,8781650092566125265041),(1501,9298239956233342033961),(1502,37782916823603376103587876),(1503,14094316844858177626215),(1504,8855337958878606925848),(1505,16980386002),(1506,140752588628061),(1507,12349530265),(1508,1153060608197492955),(1509,1720444885033402430),(1510,1135007172124975158),(1511,9445881516150320627874),(1512,1135033560404377661),(1513,1616862088905768998),(1514,140200014946457),(1515,84122707042437),(1516,16980385976),(1518,4685936918815998140441),(1519,68916889132204192324452509),(1520,14698602646),(1521,131951865233505),(1522,15385147566807594008612),(1523,12101573072442572177416),(1524,1033125767164584837124),(1525,2150190453584585897409895756611588),(1526,1153061709319749822),(1527,1657456062096048176),(1528,13134644792563942072388),(1530,123314603042287727034376258),(1531,1679539),(1532,13208364209366676987945),(1533,1022615853111144877463259627542),(1534,846779399837820634627183788036),(1535,7010555477762455486575),(1536,118209446625427),(1537,118209647976595),(1538,1396163717401862163),(1539,1153061709319692478),(1540,123155772538976),(1541,118779396986059571631013892),(1542,1657386791655301168),(1543,13208332681418425950249),(1544,1080973868241920017),(1545,4686035998005652791334),(1546,1612358493171146819),(1547,13208440776058035019846),(1548,122060220711091),(1549,1396183508611162150),(1550,11437373169107428777991),(1551,1144034165945630846),(1552,15101288644),(1553,140204713033950),(1554,1657386790648406055),(1555,208924121587772),(1556,14020097521898996146236),(1557,68916889186249586876154013),(1558,208915598762076),(1559,118211393142934),(1560,1711436584052031547),(1561,14094753694022032130095),(1562,15385071001762416369684),(1563,9445881522746182525024),(1564,8191322731717166416004),(1565,195720251220004),(1566,12654930343813439741990),(1567,10470162529),(1568,208915598639163),(1569,1612345298024325127),(1570,38388006967745190941876272),(1571,1459210814321369092),(1572,1396220891536703526),(1573,1603340847884836932),(1574,4685743240939995267094),(1575,1603336998922854436),(1576,968378385771675814),(1577,210015244607582),(1578,63473212927221098099327446318045315116),(1579,1612345298225651719),(1580,14765711556),(1581,12101424440460527869977),(1582,114861087508179586625601596),(1583,12101501004952929615880),(1584,887312493034512518),(1585,101167217918013),(1586,1720444884026613847),(1587,10920927381589449711621),(1588,17114603740),(1589,1135030266031128732),(1590,8412683654554367066212),(1591,8892267488467496321164),(1592,2271899778577775274351287710793772),(1593,1153061709118554175),(1594,1819512527466668073),(1595,981902380337037398),(1596,968389382095954055),(1597,122060220809351),(1598,11437553313092724973609),(1599,12101519016052702519301),(1600,1605779),(1601,1715930838434857028),(1602,2576128491667288936085707345477676),(1603,209461126332464),(1604,125358420066436),(1605,1013429776952729733),(1606,1085481319381696648),(1607,8412697195593711812805),(1608,1026940575902449864),(1609,2941239),(1610,314468810091802611547632033836),(1611,1761373),(1612,252559716987521837670137520149),(1613,15237474527328594370598),(1614,140204713017532),(1615,9408965499558397796542),(1616,8855446076609772716231),(1617,5172633490890096206514906928873608),(1618,92369178075176),(1619,138001058799780),(1620,116011094704309),(1621,1040449725516660871),(1622,1878060425020194884),(1623,1080983771162443888),(1624,101167352160406),(1625,14430052485),(1626,1711436585126076507),(1627,118211594543305),(1628,15436906723),(1629,1080995317645164735),(1630,314470925933374879933646839830),(1631,115154353777909426801123369),(1632,8523395679379461947524),(1633,1720444885033402462),(1634,990904630581108881),(1635,1153061709319905485),(1636,936845491261546636),(1637,1085481871150817420),(1638,887310291930628229),(1639,6789217068525882196125),(1640,16980517048),(1641,1144052859925168312),(1642,792713258406576263),(1643,13208377720165559361615),(1644,8855419053362740609158),(1645,13134644785966536564809),(1646,1013431975909367965),(1647,1067478469435760772),(1648,1396172513025081391),(1649,175933739221052),(1650,936845489248256133),(1651,140202431144134),(1652,8412683654553561759844),(1653,1711436586065690677),(1654,1076486768202145926),(1655,8855450585157538005193),(1656,1035941177416278183),(1657,1153061707440578761),(1659,38388006967749042118557776),(1660,123157382332441),(1661,2150170653798176453410861072367660),(1663,17114603704),(1664,756688860172288040),(1665,16980385988),(1666,140754468864220),(1667,139648178307169),(1668,828761847507263621),(1669,77380661420835825109229702),(1670,314470925933311835585707646984),(1671,279808000370424893023302664236),(1672,279807698139001512914401493030),(1673,1013422626637562001),(1674,30527664611780744414887977),(1675,37783101282035264676986933),(1676,1139532213034221596),(1677,999917328870596761),(1678,101165338599557),(1679,465523892125557326400555437718122614956036),(1680,1657386792527863825),(1681,120959769264281),(1682,8486470663288422318214),(1683,421967749342159458715783104809592705564676),(1684,6198795142532256833576),(1685,101165338599559),(1686,14093884491596093440062),(1687,1459221260285812740),(1688,34714098371530974360876913147404806476809793323014),(1689,12349284487),(1690,1139542661549391900),(1691,8412544059460740776068),(1692,7674638263315883761800),(1693,123709756727446),(1694,61146779985817524438604509915531132972),(1695,42540468476322859470383818767812706438),(1696,38388006967745193089564720),(1697,38388006967746290587762729),(1698,788221753742688392),(1699,55012323650655255618715782),(1700,824251100920053800),(1701,1139537163991171100),(1702,9445872508401713160401),(1703,3969679664935280474793129573946818688950059052),(1704,69520245219352135872135336),(1705,115465033918169381509677135),(1706,1148549861476106441),(1707,33249260510085932839911446),(1708,1544791303614152742),(1709,1724940787072729168),(1710,314470925933311835585707712529),(1711,1035925232349929606),(1712,314470925933311839435676106760),(1714,1860034480363323414),(1715,118210789040263),(1716,6973648462321869226120),(1717,1603340847884836900),(1718,1004423673720004748),(1719,262463237744553761983627837444),(1720,14765301893),(1721,13208332681418627137543),(1722,563012082606710825),(1723,828761847507230771),(1725,12655038445049581330454),(1726,8412679160296561352741),(1727,1387141674270367764),(1728,9445881516150320775343),(1729,14765596805),(1730,936859233143586951),(1731,1657386792661884945),(1732,9335137992517187502225),(1733,15348082927576656674823),(1734,17114521753),(1735,9445881514501254799550),(1736,1153061706366836926),(1737,8781650092015966797969),(1738,93393320049403090404974596),(1739,1153045213558063254),(1740,1603336997177827369),(1741,9408879933364501004454),(1742,16980304077),(1743,981897982155882520),(1745,1153061708514320574),(1746,1139548160517439645),(1747,122060489285767),(1748,1153060609606656188),(1749,1013429776953188487),(1750,77380661434355418943291554),(1751,103366241173657),(1752,76776087272057784441937961),(1753,15237433991081979469849),(1754,1153045214564835473),(1755,1607818055877165076),(1756,21104030009139818081447655068085469228),(1757,118211594543254),(1758,16980304029),(1759,140204712902846),(1760,139648446742553),(1761,77380587633858430155210914),(1763,1612420065151172678),(1764,16175079608),(1765,1031446924644434117),(1766,1720444885033271351),(1767,1080985420429500528),(1768,10268770439),(1769,15101100189),(1770,999912927199961223),(1772,1720444884832075831),(1773,38387564200851427920691238),(1774,1396185707164614678),(1775,1396185707164639254),(1777,15385147558008279416877),(1778,1540352025148710934),(1779,11437553330685045284889),(1780,15101255837),(1781,115465033918153988346667030),(1782,15101214877),(1783,14698561693),(1784,13577312605487772540976),(1785,139103321907353),(1786,14429913241),(1787,12282175638),(1788,17181368501),(1789,1008926177124515936),(1790,10268885001),(1791,139100570427549),(1792,31133566520765789206003734),(1793,4685909891718528278550),(1795,11363649242107862130708),(1796,8154384229017440518280),(1798,1153060608667254963),(1799,945865885528555701),(1800,8302030241950336450612),(1801,846777347407683748),(1802,119687567288493311217205314),(1803,1720389),(1804,1031424932129742981),(1805,17181368473),(1806,116010826244260),(1807,1711436585125773371),(1808,11437373172956055117849),(1809,15385147558008749203492),(1810,1711436584522055740),(1811,14093884498192760496190),(1812,10920927384338698674184),(1813,1333127614860410888),(1814,11437445230550093045801),(1815,9371959419221404950654),(1816,14093884498193834369086),(1817,38388006967746293205024816),(1818,1657386792527724561),(1819,1387164214124453908),(1820,208915598770235),(1821,1035949974515990728),(1822,309519165997544756919495245870),(1823,272377941692741541310297989142),(1824,38387195256937462955900969),(1825,932341889620869256),(1826,12101528030949210136644),(1827,123707407409276),(1828,30527590802285351592599560),(1829,1333091880732368901),(1830,13577366650333441073200),(1831,8449347462419258081413),(1832,1540282755446136851),(1833,819750800968704151),(1834,123709957996701),(1835,108211478923908318638039113),(1836,100617461989529),(1837,106390158108042179981795401),(1838,1387137825308483604),(1839,140200081588320),(1840,14093884496544566927407),(1841,13245334270803194994789),(1842,1135030266232430748),(1843,1004424226965717044),(1844,110513267875985),(1845,2150190453584401461496005454520324),(1846,7305658333200229924999),(1848,8486011239493997764656),(1849,1153061709118447799),(1851,32644723813294625893433412),(1853,14056991010046415265854),(1854,14610330271413866733609),(1855,9335079443514820132892),(1856,1711436585126035507),(1857,9408965499558397722774),(1858,1010270297401675909507230244912),(1859,104465954168995),(1860,15089733919008555704326),(1861,12101455965657785245703),(1862,13208364209364596613161),(1863,8302016732799110881332),(1864,1134991228871409788),(1865,981897982156111924),(1866,1657386792527724585),(1867,1819512527802261548),(1868,1135026966690889852),(1869,9298172442926567202940),(1871,1153061708313157854),(1872,12349284375),(1873,981897982156013608),(1874,140200551743650),(1875,1711436585126035509),(1877,1819512527668027438),(1878,756690507694317608),(1879,12617964804669790674951),(1883,101166412406929),(1884,13134644792563807584292),(1885,626464157034187869881665462326),(1886,792729751416569992),(1887,9335043388883439165585),(1888,14315123785353289572356),(1889,105015642783906),(1890,1612420065151197254),(1891,140204713058511),(1892,1148541065248735328),(1893,1387164214124494893),(1894,13577312601638340788271),(1895,1008906931979452512),(1896,14093884496544566591535),(1897,124826276857168573095288894),(1898,11363685274753373192237),(1899,13577375657532561162287),(1900,557139514391457690721736261765),(1902,12282257460),(1903,122406949266701350246432772),(1905,3800421130838347137049),(1906,999912929481638033),(1908,16980435169),(1909,13208440781556264263750),(1910,84122774044726),(1912,8412404431376664789092),(1913,6789217066326187851933),(1914,309519165702432890982991708228),(1915,1873531533537984534),(1916,828761848916811933),(1917,13208377720165357772847),(1918,810732055700734004),(1919,1013431426018943123),(1920,1013423728363749521),(1922,1657394489444892719),(1923,108203546837467422882717769),(1924,1143998428126150782),(1926,1878091761571389541),(1927,1135007721545826428),(1928,7674777890300112265352),(1929,38388006895682650913603639),(1931,140754602959068),(1932,120960977182860),(1933,89162190343223924555874370),(1934,13245334264205454065726),(1935,12101392913613734584325),(1936,13577312605487772336145),(1937,837766848812695697),(1938,262463237929061735117369688068),(1939,17181368489),(1940,2576145826151499392545709246177286),(1941,140202833420441),(1942,9445872513895646904477),(1943,12618036865012607639574),(1944,1932095923027591238),(1945,16174071908),(1947,100062269603894),(1948,1153061709319626942),(1950,981897982156275784),(1952,5192923331756370241040753789149225),(1953,79792683087188193097859076),(1954,38387195238940657974698025),(1956,932355633516216456),(1957,101167351931016),(1958,12282175624),(1959,4169419054460850004009),(1961,1148540514217820232),(1962,9408843893572164190248),(1968,1130507972356915350),(1969,9408879922918737887377),(1970,10470228065),(1971,279805582297348170387500113928),(1972,990904631185342621),(1973,9445746397716005118097),(1974,945894393560868001294238335014),(1975,140754468741339),(1976,123709823770825),(1977,1144014920800567422),(1978,76471347316702668227051544),(1979,1396198906136027189),(1980,6247244631740855176926266120110086),(1981,519972560624360835845645331322873953337388),(1984,860289795288826018),(1985,4549872033103966266778950729439387015143039042),(1986,9408843893572164288564),(1987,1026935627428962436),(1988,1387141674538803220),(1989,127008626180168),(1990,127008626212960),(1991,127004867887144),(1992,1040433230963441816),(1993,125908712800453),(1996,127003794374680),(1997,92368641335345),(1998,139103120875677),(1999,49182774619264850435807762270327578642),(2000,125908243038405),(2001,99139185689483229163495449),(2002,936828446482432135),(2003,9335047916675275325492),(2004,140204713033935),(2005,140754468774113),(2006,1139532215585505332),(2008,15385575404921151725609),(2009,1337602078234935316),(2011,11363649245956488470569),(2012,1022569606016082725675769102377),(2013,65894242622850078675615876),(2014,93997782959210404992327709),(2015,950363987329343654),(2018,9445881522748598812892),(2019,631425892784452860511542124566),(2020,108202661339699891323461673),(2021,13134536697924534214661),(2024,108211479504872670568833097),(2025,3800421130838347161625),(2026,3800421132487614603289),(2027,1540353673946251286),(2028,1153061707440586959),(2030,1035913686403563617),(2031,1139521217516249241),(2033,1463706163987136516),(2034,8043721778971679006760),(2035,9335133449327758344220),(2036,69520245214845787398389897),(2037,5152328794134201801638031211503752),(2039,14093884491596093415511),(2040,1365185175439622160390),(2041,446468079699696563647250176208109058965570),(2043,77380587633836438780805148),(2044,65894242622850079749456006),(2045,99135717629532080812924953),(2047,15237506057473787895815),(2048,124825649622825273462874167),(2049,1148555359906554046),(2050,92369446510632),(2052,628943061603883831368224251945)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28c05d8e670c25 0xfb473285f30b06 0x5c436740a38082 0x22e42c180bb0d16) (w 0x199c30346138082 0x105c20586130baa 0x231c0518e9309e6 0x23142d886ed084e)) (q (w 0x18bc319848703fa 0x22c45888495116e 0x742c580ef117e 0x114c2c288bb1dfa) (w 0x162445a85871186 0x28e26580411172 0x26ac3d9861f1959 0x328a20bc5b10c0e))) (q (q (w 0x324423c84c1097e 0x123c019802f0736 0x3bf400e8427118e 0x1fdc45888bf01de) (w 0x175444985b1167e 0x162c0fe88c5082e 0x114c26580a30712 0x10445c8589116a)) (q (w 0x161445d85871186 0x184e74f85828983 0xbec31d8d470a5a 0xbc00484c10272) (w 0x7421388c70066 0x22c445f80ef1dfa 0x224c2d88b3f0fee 0x7f446284170baa)))) (q (q (q (w 0x28c1c4858b116e 0x162445a84530996 0x161c46180411172 0x399220bc5851176) (w 0x3284260c43b15fa 0x2cfc3fb8417078a 0x22dc0fe88c50b62 0x242c588930082)) (q (w 0x161c46185851176 0xe6c1c48589116a 0x28e0868efd0146 0x1e444bf87ab1591) (w 0x128c269876f1076 0x22fc4588503084e 0x1d3a20bc5b1003a 0x160c1d083d51aca))) (q (q (w 0x231c2f990030176 0x16c459f87f7082e 0xe241cd88c51d26 0x11f43198487116e) (w 0x1c4424c81b70c5e 0x22d422980a30926 0x161c2c488bb1186 0x162c4498efd0b0a)) (q (w 0x28e07780411172 0x35ac30683730aad 0x1dcc3c8897f0f6e 0x114c2528e770ede) (w 0x22e445e854f074e 0xf2205dc5b10082 0x11641f287f70982 0x22400488b9088a))))) (q (q (q (q (w 0x11847888afc836f 0x1aac52043d58112 0x1ef4311872d0272 0x1fdc146860d170e) (w 0x19640928e6507aa 0x22426585b10082 0x3a4c1e48e0887ab 0x2404481b707aa)) (q (w 0x3bf432c88bd0082 0x121c05180ef091e 0x360c77e41b7916a 0x22d42cc8893036e) (w 0x22dc077847d0176 0xe5c77e41b78146 0x197431080bb116a 0xe2462587950fb6))) (q (q (w 0x3bc0db849515b2 0x16c405188bd116e 0xd5408588ae8177 0x39a43fb8459142e) (w 0x4cc14585d70a06 0x23d446380411172 0x22d20dbc8c50d92 0x231c28181b7085a)) (q (w 0x231402088b911ea 0xf261aa8dda836f 0x155434688e71039 0x231c28183c887ab) (w 0x275c52081d707aa 0x10445c8125036e 0x30fa0dbc8c50bfe 0x28c0538fdf1466)))) (q (q (q (w 0x21740db88bd0b16 0x155446280411172 0x29c2ca88c2814f 0x15ac0208303070e) (w 0x22e2053c8c50aaa 0x154c24b818d062e 0x20ec11184f51362 0x29c40c81831fee)) (q (w 0x193433a85ff10ba 0x23d42aa88c50d1a 0x16240fe41b7918a 0x6dc27588bc862f) (w 0xf5a0dbc8c50aaa 0x2b54292852d1f4e 0xa2c68885d51846 0x275c45a88f903ae))) (q (q (w 0x10431e88b90b22 0x22ec2c288bd10ba 0xe1e462868d036e 0x22ec45a8fd5017d) (w 0xe1c40c8591117a 0x2fe0db88bb0b0a 0x2064182876119f1 0x1a3431e85931b1a)) (q (w 0x45c15b41b7918a 0x18e474983151b76 0x124c65c84f109be 0x18f432683050b16) (w 0x6dc24288c50d1a 0x15ec25842b79b1a 0xadc16e82df0c72 0x2314346863d0c9a)))))) (q (q (q (q (q (w 0x124a0dbc1b7090a 0x3ce42908e9309e2 0x1a3424281b71b7e 0x183c7e241b7918a) (w 0x3eb456a86751362 0xade462868d1e72 0x1a3479380bf115d 0xc5646281b7116e)) (q (w 0x29c7e380f91031 0xd9c45740a7918a 0x22f418a8893014e 0x10f42f685f31186) (w 0xadc45d81b7116e 0x3ea44628fad11ea 0x7f2053c8c51f5a 0x230c2ca83158b2e))) (q (q (w 0x232c1af88af017e 0x1a3442e82b7014e 0x29e0db88b7118a 0x2fc15bc58d1185) (w 0x2fe05381b7116e 0x1a347d683671e71 0x36fc79c8f84836f 0x26c446585cd06be)) (q (w 0x29c05f88af036e 0x2314346867510ba 0x13fc3238b24814f 0x2fe3a587450e12) (w 0x6420dbc5c50e15 0x1e9439681d71836 0x1a6c05e419197f2 0x12c205ec8b5118a)))) (q (q (q (w 0x5a451c85230772 0x2f467c4387890a 0x47c1c340bd9032 0x21747ef881c870f) (w 0x231445a80411172 0x75c55240bd817a 0x63440c43c986aa 0x230c5ab810087ab)) (q (w 0x2f405388c70b1a 0x2d5c2cb88c28203 0x231c05e858b117a 0x4040fe43d7814e) (w 0x231405e83cb07ae 0x22dc6de881c8203 0x30e2080c8c50202 0xf5e660811d022e))) (q (q (w 0x105e396879f10d5 0x7dc0fe8197116d 0x40445c80bd0796 0x23aa213c555118a) (w 0x13062cb84598d36 0x155408088b9118a 0x3572213c4271126 0x150474787f7051e)) (q (w 0x230c21684fb06b6 0x231c45b84e70b1a 0x231434d80bd014e 0x40445c80411032) (w 0x23140cb84271176 0x22f2053c1011172 0x40445c80a71dd2 0x143c74740a7918a))))) (q (q (q (q (w 0x3a4a05ec5450a96 0x2f426e893d09da 0x4060c1883a817b 0x2f4213c18b0fed) (w 0x2f602088190202 0x3a4c1de863b1685 0x34ec275c4af0966 0x20ec08f8cdd0a92)) (q (w 0x285445784450306 0x10440c885d0792 0x22f42ff88ff014e 0x13aa27fc8930516) (w 0x47c66e8549096e 0x22bc2db84450a16 0x2a4304860b181a 0x1f943f3879f0f6e))) (q (q (w 0x14c445f88b110ba 0x17fc47f849b014e 0x13fc449828b117a 0xbbc2618cf08153) (w 0x5fc31b8ad30876 0x22bc08f84af0966 0x2a225bc34d06aa 0x12dc71887eb0e5a)) (q (w 0x206408088bd014e 0x15a44d940a98082 0x1f4c3ec8a070f26 0x260429b44b78a9e) (w 0x6bc4208c668987 0x1fac20b87e489d7 0x2fc1d844178cf6 0xec6503899f017f)))) (q (q (q (w 0x183227fc14302f9 0x140c4c6450b850a 0x15a65d08e928aa7 0x15ee6738da7078d) (w 0x5e40a3813f09f1 0x20403b87c71dfa 0x3062058e670182 0x2640a98efd02f1)) (q (w 0x17160868578828f 0x2e1a307c98712e5 0x136445c46678b62 0x1aac74784268d57) (w 0x109e45c80411032 0x183e219842f0c1d 0x109c0c484e11075 0x231c4c384948d57))) (q (q (w 0x22f447c8b45073a 0x2ec051827b1176 0x4c406389d71dfa 0x11840a388c30272) (w 0x22fc45884670182 0x3a4c21a84331cce 0x13e424d8e1b115e 0x102c21385310d56)) (q (w 0x109a05dc0a70cb2 0x2ec3fb4147831e 0x399c11d8819028e 0x102c3558e93085e) (w 0x7fa05dc427031a 0x2abc16b4147811a 0x8ee59d8a5e83ff 0x2064060863b0271))))))) (q (q (q (q (q (q (w 0x19640c7818d0fee 0x2ec2138531014e 0x3063a085e68177 0x109e1fa850f1c75) (w 0x241a355c0bb1311 0x3762367c31f1592 0xd5c21546ed9316 0x1d2e03b8fa48e8b)) (q (w 0x15123b0c68f198d 0xbaa05dc5490176 0x1d7a3d5c2b30232 0x140c2f08961105a) (w 0x12fc1ef8814905b 0x36ec3888b110fae 0x121451c8b770962 0x217c3d943df821a))) (q (q (w 0x210647985b1102b 0x2bda42ec9ed0c0d 0x126411f84cb114e 0xe244bf87910aae) (w 0xf7c086813090bf 0x21ae73189b287bf 0xf7c40c80bd19f1 0x1c442078e10914f)) (q (w 0x1a842428789092a 0x19d40538659114e 0x21ac2c988ba881f 0x121425680a90742) (w 0x196445386a11186 0x22f447f8675014e 0x1e445f840a9881e 0x1f8c45d838910d7)))) (q (q (q (w 0x14ec47b85690922 0x2a427d850f0a2a 0x230c350840f117a 0x29c32c8675090a) (w 0x1a7c67c40a9914e 0xf7c40c88a70152 0x5160a28c008153 0x3c62207c4e11571)) (q (w 0x2ac066456989c2 0x239e3298ba2914f 0x1a1c6e1827514b5 0x1a5405e48eb8c9a) (w 0x231c1ef881919f2 0x25fc62e49078152 0x205430449818f22 0x20c24c4c5d7102b))) (q (q (w 0x1c4a4c5c8ab0606 0x19842848951080e 0x3194661867b0cbe 0x1c64390899f0fba) (w 0x39c605498d8c82 0xc341228f809363 0x11ae2358d84942f 0x20b212fc56b04bd)) (q (w 0x129c1c7847f18ae 0x1e7c66d855d12c2 0x1f8c3f287910ee2 0x86c1d3854f0a06) (w 0x20b41c78f1e8abb 0x129c66d804308fe 0x15745da896110f6 0x1f8c3c88503074e))))) (q (q (q (q (w 0x1f943cf8a590ee2 0x34c160455d8a9e 0x1ca438f8ddf04e6 0x3142416c3550542) (w 0x12cc31b83a113be 0xe424efc11f095e 0x144c74c43918046 0x327a552cf71145f)) (q (w 0x1e321e2c3c5086e 0x67c444478d8e2a 0x50c2898178833f 0x227471589249113) (w 0x43e0878b8c955f 0x1ae0358bab040d 0x32e05884650195 0x3a8a55cc6951bf1))) (q (q (w 0x14ba569c4d909ca 0x3aba297c3ed07de 0x2d6435782d70c52 0x371c3454aef980a) (w 0x330a59dc63f0c3e 0x33a130c96b04c2 0x26d45444b3f9e46 0x2d0e1aa832f06ea)) (q (w 0x3b225a2c14102f9 0x44c5ad4b6b8a3e 0x171629185c496b7 0x3eaa0a2c2b50289) (w 0x122c50242b58d36 0x1bae28d86ea8917 0x103a307c5270c1d 0x2a64379440f890e)))) (q (q (q (w 0x281626f8bc88de7 0x8da2b1c68d0ac5 0xdec47d42378542 0x8566dd821486f7) (w 0x336247dcaa50a85 0x2e4a54cc143027e 0x12e43304aa58446 0x11bc4434b938c86)) (q (w 0x106a5d0c54b0fe2 0x2bda2e5c0a50b96 0xcd44d64bc98c82 0x41c08887c4935b) (w 0x2fce1aa8cbc97b7 0x3cf2235c09f08d5 0x36a605c46508de 0x306e45a830110da))) (q (q (w 0x2d8a61cc51718f5 0x234a32bc5190cae 0x314646e88df0332 0x136a62bc47718dd) (w 0x285c0be44db8806 0x3d0a62ec13f02b2 0x34bc1ec4c65831a 0x2b5c46e4c6f87b6)) (q (w 0x3a6264fc0ef0216 0x2cc42a286530816 0x365c4af851f1426 0x252a651c34d06aa) (w 0x10cc2178e2d0b06 0x194c67f8e991316 0x3a62656c1250c5a 0x32b4341843309b2)))))) (q (q (q (q (q (w 0x147c50985450816 0x32b66518a71039e 0x68a65ec57f014d 0x16144a041a38a26) (w 0xf244a589cd198f 0x11b4237895b1776 0x13ec28f8e9912be 0x11b615085450fe2)) (q (w 0x4c420a800b0121 0x11946cb896f02f2 0x14e42058e99086a 0x328c0d18e9b08da) (w 0x262c1818e1b11ba 0xc0446287e1024a 0x146449344159c8e 0x166448b446d9bce))) (q (q (w 0xb5c31388830a73 0x1e7c28c892701f2 0x34b43f587e50e5a 0x165c2c5895b1296) (w 0x287a5ddc4fb06aa 0xd543958a7d09f6 0x20c4462846d01f2 0x183e307854888db)) (q (w 0x1c4427284d91d32 0x1522395c5170d2a 0x3e0a50fc5450816 0x31fc21688850a12) (w 0x1e843ab87b10fce 0x3c1c2eb87a3140e 0x391c72f883112be 0x2504298890112a6)))) (q (q (q (w 0x20c2651c917074e 0x328c4ad4ce79c8e 0x162c2c985971296 0x328e49388ab0b32) (w 0x2a3e1aa8a8f1c7d 0x3e0c3b487450cf5 0x1e8453e87e714c2 0x164c4a0887b0f46)) (q (w 0x2a3c46e80530466 0x2c843d8842d0a12 0x22344808953074e 0x397c4af85d7124e) (w 0x1bb23a2c58b1296 0x1e943d0872d0fce 0x1d1429c46ed86aa 0x22ac298859712b6))) (q (q (w 0x2a3c6ab45399946 0x23742eb89410a9e 0x3c9c4ad895f0b26 0x252c1d385971cbe) (w 0x14c42cc858b122e 0x14e407789271156 0x13a404c8ed88e8b 0x1dfc041818310a6)) (q (w 0x361c08d8115101a 0x2c8454787b111ba 0x252c2eb83a7085a 0x14e407788ab0b16) (w 0x1a544af85310b02 0x339c48b89270e8a 0x26ca29cc8ab0b32 0x12b407783a10dda))))) (q (q (q (q (w 0x257c2eb8bbb095e 0x12142cb895b0e56 0x1d1446c88dc8e8b 0x164c4a0858b1296) (w 0x14e667388ab0a72 0x13a43a2c18310a5 0x262c651c7111777 0x18ec2a24ce78a72)) (q (w 0x214c67ec4e919eb 0xc0c17f846d0306 0xbe446e8ce7124e 0x11b645585391316) (w 0x257c0c181a110a5 0x14e44c5846d19cf 0x1f847b48dd288db 0x273229cc4e5063e))) (q (q (w 0x252c2c3895b0516 0xa841aa846d1442 0x34b412a89409a5b 0x391c18088c50a72) (w 0x257c289851d1d32 0x338c06645398a3e 0x13b40b0816b063e 0x214c237809f1a26)) (q (w 0x62c0c18e99101a 0x36cc39b85130a3a 0x257c1aa85391062 0x15120b5c4fb0a3e) (w 0xc0472345398d2a 0xdd418f8bde99c7 0x1d64429873f09d2 0x1c40fb83dd0306)))) (q (q (q (w 0x11145dd854297bf 0x374c4294d1382d6 0x2f7c1c48d2f8306 0xd5414585851a26) (w 0x3f544a5858712b6 0x2f7e671883108da 0x374c46287e11a29 0xe2469788310602)) (q (w 0x256a671c35508da 0x13942eb8e9908c6 0x68c2a485450aee 0xe9c71687290f42) (w 0x25042c2894b03ae 0x11b43f0863b1a5a 0xc04462835502d6 0x220267ec16b19fa))) (q (q (w 0x1c1460282db1f3e 0x60c3ac872d0dca 0x345603880f907ba 0x344c68a8ce3198d) (w 0x252c2c3895b0516 0x20c41828fd50572 0x11b40fb890119fa 0x38a2663c35505a2)) (q (w 0x1a944a0895b0516 0x252c39485850b0e 0x23147ea80711c42 0x331c7238bdf1062) (w 0x36425efc35508da 0x327c6564cc7869a 0x327e34a8cbd08da 0x105650981a10829)))))))) (q (q (q (q (q (q (q (w 0xe7424a85d5130d 0x164448b83a70aee 0x1dfc00e82371282 0x147c20a81090206) (w 0x1a9423681d7197a 0x327e64f87290f42 0x2502656c4e51d31 0x1614144806f1c92)) (q (w 0x322c48b894b101a 0x1dfc74d87e1193e 0x42408181a30342 0x11b470d88dd1426) (w 0x10543958927197a 0x2d8c2178e98882b 0x8a611485c50cae 0x391c17d8bdf11b9))) (q (q (w 0x10544af8e9b122e 0x8a60d18229124e 0x1524289851d1959 0x391a114c2290a96) (w 0x245a114c2290c76 0x250220acbdf0b12 0x252c5f987e18b22 0x2f7c07c8917082a)) (q (w 0x1056114883108da 0x20c420a8ca3124d 0x109c74c44158452 0x161c5118b670b2a) (w 0x2d8e298858112b6 0x2f7c5f9c595122d 0x10544ad8b63124e 0x252c7ea8916882b)))) (q (q (q (w 0x15125b1c5870b2a 0x249c34a816b1776 0x20c420a895f0e56 0x3f6474c416b8452) (w 0x355426c84e51d36 0x249c5b1816b122e 0x10544af86950e56 0x5ae114883108da)) (q (w 0xb6a0c8c5d70321 0x8da20acb1d0e46 0x1c944fd8e0701ce 0x1c8e39487a10d4a) (w 0x2eec6b8472b85b2 0xbd41558aa91a6e 0x20c40b588dd03ee 0x257a5b1c46d0452))) (q (q (w 0x180420f81a11f06 0x1f3c1ee8a9b0d66 0x126449383891d16 0x267c3ab87bd0e22) (w 0x1c0c38284e90f22 0x38a442986fd0df6 0x231407080e501ce 0x24044a9828b16c6)) (q (w 0x2504114883100e2 0x3fea1eec91708da 0x249c1c48a75157e 0x214c27487110932) (w 0x252c462854f01ca 0x256c2c085871bf2 0x8a4418846d0a62 0x250448b816b11ba))))) (q (q (q (q (w 0x11bc51743dd87ba 0x13a42a585450fe2 0x60c0c58853101a 0x249a381c2291062) (w 0x188c184836f1ef6 0x38dc16185b311b2 0x27ec61a899f1c0e 0x6b471486fd0df6)) (q (w 0x5ac46e890112a6 0xa2c114883100e2 0x46c5c6430988da 0xc245b180a68f9f) (w 0x245c381869512be 0x1c0a184c3dd1282 0xc2629883090b02 0x2e7427d87311019))) (q (q (w 0x2d1a1eec3a7085a 0xd342a18ed3088a 0x175c21683dd09f6 0x16b43bf85851296) (w 0xa2c038874509d2 0x20c448b846d0612 0x5ac46e8f0f0452 0xf76114883119ce)) (q (w 0xf743a284e90fa9 0xf7611488310612 0x249a236cfe318dd 0x5ac46e83dd11b2) (w 0x160617a8cb087bb 0x256a381c6951ce5 0xc2618483dd0b1a 0x360c47d846b0efd)))) (q (q (q (w 0x60c42985ad09d2 0x5ac46e82291062 0x62c406830908ea 0x360a0b5c2291062) (w 0x1374264422989d2 0xf1459443098286 0xf760eb820c878b 0x132632985250d0d)) (q (w 0x3a42292c1ab0d65 0x1ace09981391a12 0x1cc604080770efd 0x1d1664486371a6d) (w 0x1aca462c5890b0a 0xe846cd46b38602 0x18cc24384a51d32 0x14b452644a588fa))) (q (q (w 0x1fee08887fa91f7 0x2ef2480c2ab05d5 0xb24165831f034a 0x2a44634a2f8b62) (w 0x2d1e5ae8138957f 0x2ea36dc70d0db5 0x321c70f470d8a3e 0x16a25b1c32306a2)) (q (w 0x18342c488b507a6 0x1e4c3db88bd1d72 0x1f643ed83f90e0a 0x2a440d4832d0fba) (w 0xbb21e9c6410b62 0x5b40b381ef0c76 0xc7c367815f0f8e 0x128402281e282bf)))))) (q (q (q (q (q (w 0x25d46338b1d06f6 0x30a43ee87d30e0a 0x276404f88af02be 0x2cdc642898f0976) (w 0xffc3fb854b0a86 0x22c474a88f3088a 0x2754298814b117a 0x27ac02088190996)) (q (w 0x1c2c37b8c97116e 0x2d8c1e988bf0bbe 0x11605385b10516 0x27641bd80f703c5) (w 0xea40f1415f8dee 0x19dc4c28aef10e6 0x319c58e8c2902be 0x1c144bf897514b2))) (q (q (w 0x1ecc3d887b50e5a 0x1c2c37b80450f7a 0x22c445f85df0e1e 0x16c41458b6307a6) (w 0x206464b88b7014e 0xdbc61440458082 0x393450d87b312fe 0x1b2c053828b008a)) (q (w 0x27ac4f74045917a 0x140c2c48b03116a 0x22fc45c84cd09a2 0x22dc46386411162) (w 0x40440c415f992e 0x22f40af8041008a 0xa2c4638b6307a6 0x2f9a022c0a70b62)))) (q (q (q (w 0x12641c4813100ba 0x1ed41ea8a590146 0x162445a84530c1a 0x132c14580a70b62) (w 0x60c0d0883a82bf 0xdbe020881903c7 0x1140af84bb9172 0x3b402f4045917a)) (q (w 0x1b5c27d888f0d5e 0x319c76b870f0a86 0x1b9438289750f6e 0x11143ee87d30fb6) (w 0x2a45c48bc9116e 0xdbc46383d316c6 0x20640c1883b09d2 0x16c445888bf0082))) (q (q (w 0x2b7202fc28b014e 0x231c5c480a98b12 0x18ec34140ed9172 0x3a4c27d85f30266) (w 0x126427984e10a6e 0xe240c688190146 0x187c3c887870ab2 0x2e1c3d987bb0c7e)) (q (w 0x3b440e80a90c1a 0x16c4022805f1172 0x11645e828b014e 0x3a1472685db0855) (w 0x51a02fc6450c86 0x303c054c8af1482 0x494022854f0f42 0xe241f283a10fee))))) (q (q (q (q (w 0x22d42228d2116ba 0x29c2d88e9508a6 0x17a076c0411172 0x15bc57b8663065a) (w 0x22fc1c480ed0fb6 0x3a54225828b008a 0x10445c80a70b62 0x6bc01f807480bf)) (q (w 0x75c5878c0f040e 0xfac36380a90a9e 0x1c1450387db196a 0x312c3cc878f0f2a) (w 0x114c3fb88b500be 0x3a54690844b08a2 0x49402288b1117e 0x16c402088b90516))) (q (q (w 0x63c5a3403f814e 0x166a02fc0411172 0x155402f80758796 0x1142b585ff03ee) (w 0x18fc63982d480bf 0x15bc57b8e810c76 0x231c0eb8bf90baa 0xe2402f864f1482)) (q (w 0x1e444bf8a071896 0x1ef43d987b10e5a 0x29c2d88125007e 0x1d1c623403f808a) (w 0xfc1ea405f8e1e 0x17e71c805e8153 0x3b62ed81d30ae1 0x231c054870d1171)))) (q (q (q (w 0x108c26d87128153 0x2cf465f8951109e 0xf4c60b88ff1c66 0x17fc45888bf0c82) (w 0x29c022856b0b62 0x2a605481478516 0x39340d485db00bd 0x25fc3d88d6b1d2a)) (q (w 0x16c43ce8a070f22 0x13ac054805f8516 0x153c01f88190516 0x22fc05380450b62) (w 0x2a434a8cf88153 0x22fc02f8147118e 0xfc40c828b09d6 0x29c2d880450a9e))) (q (q (w 0x16c465a8bf480bf 0x22c445f842b0976 0x9a2054c0a7118e 0x16a404a87f700ba) (w 0x6a419682410316 0x111471c80a90466 0x1c143d987db1d2a 0x1e643c887950bb6)) (q (w 0x17c62588151312 0x206402285b10bfe 0xa2c053803f03ee 0x15ac0fb85ff00ea) (w 0x336a022c555008a 0x17e2d8844f0dba 0x317a03aca23131d 0x140c4ec40958746))))))) (q (q (q (q (q (q (w 0x164402288ba8153 0x13a46aa41479186 0x25d456f82d682bf 0x1aac74741a992fa) (w 0x27620d7c4e90a86 0xe6c24c424189f6 0x6640f188c6865b 0x29c020881911f2)) (q (w 0x166445e85931176 0x6bc08041e38b16 0x357421687f709f6 0x224c14580411032) (w 0x164445a404183c6 0x22f402288bb0082 0x231a020c1e31126 0x22ec2c2804106de))) (q (q (w 0x1060f18893008a 0x104461869f00e9 0x104461869f0176 0x10405e88b68083) (w 0x11434a8abe808b 0x342a020c041116e 0x121464440458c76 0x2ee2ca814680eb)) (q (w 0x1b2205ec04119f1 0x275c51a41018176 0x20620a3c0bd1032 0x303a0d7c0bd146a) (w 0x92431386291382 0x28c45e88f903c7 0x6bc520813101de 0x17408088b5028e)))) (q (q (q (w 0x2f440c8907116e 0x22f447c8f668147 0x241c45b80411172 0x290440c89d70146) (w 0x22ec2c283cb017a 0x2f440c89d7007e 0x2ee05d88b48203 0x2f440c89d70202)) (q (w 0x206405d89d68203 0x163445d4147817a 0x22dc3a78a07176a 0x161c45e81d7120e) (w 0x2f440c89d71482 0x4c453e85f6835f 0x22ec7e487a3092a 0x6bc1ec83890b1a))) (q (q (w 0x22dc2c388bd11f2 0x20644eb80a3120e 0x40446180bd1482 0x1f1a1b7c1470796) (w 0x1fdc04080771902 0xf6c1ec84550712 0xdbc2c381af11f2 0x40446181470796)) (q (w 0x241c45b80411172 0x40605e88190146 0x2ee45a80bb0d91 0x15744de8b73115d) (w 0x22fc33a8a6d117a 0x40405386591162 0x22e448388b70176 0x51e05e88190082))))) (q (q (q (q (w 0x2ed466b8c2510bd 0x1e4450387bb0ab6 0x1d443a787570716 0x23e42a783db04a6) (w 0x16c4449858b117a 0x1a4c461803f08a6 0x22fc0a388c70c7a 0x28c05e88191162)) (q (w 0x22dc05d83cb0202 0x29c02088b9120e 0x11f45bb403f9176 0x4cc0778efd14be) (w 0xf6c3a789750272 0x10445c80a308a6 0xfc2c288f9117a 0xf2c48388b70202))) (q (q (w 0xadc05e88190176 0x1884532403f807e 0x12e42f240418f06 0x100432e40a38c8e) (w 0x1ab2053c4d10a6e 0x16e428540bb86a6 0x4062688708817b 0x239a0a3c3531c79)) (q (w 0x9ec67241af87ea 0xade6848b1884a7 0x2a7a1b7c51b16c1 0x146c63b43d38806) (w 0x114c63243d58a22 0x82474a81d50abe 0x1a943ca87b70402 0x1ac436281ad105a)))) (q (q (q (w 0xa2c15089cd1d56 0xf967a7892106aa 0x1c8416b80d31c0d 0xfc450587eb0e5a) (w 0x2e5c6328df10bba 0x273475586c50642 0x8247a783550542 0x6b4145820103aa)) (q (w 0x9cc4e183ce8803 0x1edc20080031c96 0x6b4472882d0d4a 0xa844e68eab0d62) (w 0x3d3c49083550516 0xc046ff400387ca 0x211441185b1124e 0x634001803f0312))) (q (q (w 0x26dc00a42739236 0x194c34343cf8916 0x28cc6e88ef087cb 0xc041a444019b06) (w 0x31c791824503fa 0x2b240ad814102c6 0x434778891d0132 0x21e409881391ba2)) (q (w 0x42477841638802 0x221c47d87648803 0x5040a1813f0462 0x100443c817702fe) (w 0x37a201c09f013a 0x8c43b28487061e 0x2c405780ab110e 0x8c206fc87902ee)))))) (q (q (q (q (q (w 0x2bc443840f0626 0x27443c80b102e2 0x46c3b24171813e 0x35ec6f5430f8b5a) (w 0x103e3b88de48627 0x108e348852d110d 0x55c20787e50625 0x13ec18788d301de)) (q (w 0x5c40be84231286 0x54404e809901be 0x14744434313813e 0x474674440f8a26) (w 0x24ac189891d0897 0x37c0b8817d081e 0x54404c809f013a 0x14a4291888681bf))) (q (q (w 0x1dc5ee882682e3 0x10c40f680cf1272 0x121c2448385110e 0x5c448e84930c66) (w 0x2bc43c840f1256 0x221c1cf8c2083db 0x24ac72a846508ea 0x209c04c809f031a)) (q (w 0x2bc0f681790802 0xc34469836b1286 0x37c7618ea5142e 0x27443c815102ae) (w 0x110a06fc099013e 0x9d402d80c5818a 0x540bf83bd04da 0x5743b28143023a)))) (q (q (q (w 0x2bc06f809915c6 0x5e208ec09f02e2 0x5c408e81530896 0x4760578099013e) (w 0x209c0a8c0a911a5 0x1004187894302af 0x221c49581790172 0x138427481531282)) (q (w 0x9ac06741ed89ea 0x634495426b88ca 0x12c413826b061b 0x2b8c3b280150802) (w 0x26406f80af03da 0x58a135c143013e 0x13c062431380ee 0x16c21780ce818b))) (q (q (w 0x9b413a8267018a 0x50c00a826b02fe 0x7b4571815d0eca 0x2bc06f8099013e) (w 0x209a02dc11d123a 0x2641338403031a 0x2bd2062c92b015e 0x13413c41ed89c2)) (q (w 0x5b40b38a4d0186 0x2dec0a84167815e 0x1dc061804d104e 0x30c06280ce8187) (w 0x59c0ae84f51282 0x250c08e891d015e 0x10f4207892b0846 0x37c0f688870862))))) (q (q (q (q (w 0x3222061c05b013e 0x2a441384011466 0x122446984f51282 0x30c3b285ad15c6) (w 0x108c20789431256 0x27c08e891d00b6 0x5f202dc0df0132 0x31b2061cea50a5a)) (q (w 0x209c054891d028a 0x5e4761840111a6 0x3160a08879168a 0x1dc64484890ec9) (w 0x2a441381311466 0x21e4761817311a6 0x10041878156823b 0x5c448e811d02ee))) (q (q (w 0x24ac0618943018a 0x57427a84e91282 0x21e402d82310282 0x221c0588099013a) (w 0x16e04f80df03da 0x30044cf8e271239 0x19d4544899b0fa6 0x1a4444340c3869a)) (q (w 0x24ac061894309e6 0xcf42658eff1282 0x2bc0ac815b063e 0x4fc02d88790162) (w 0x102c21888868187 0x56c50b84bf019a 0x30c0bc887902b2 0x3bfa061c13f00b6)))) (q (q (q (w 0x56c066830d08ca 0x5bc0b9882718ba 0x16c43c80c30802 0x14740be40c3827e) (w 0x6344958eff0162 0x16c200882702b6 0x221a062c0c3027e 0x2c40bd84bf09e6)) (q (w 0x3140ad813f02ee 0x30e061813f00b6 0x2c92062ccab0f19 0x139419640df9dd6) (w 0x5162bf803e823b 0x215a0a8c1030f19 0x190451d41578712 0x59e0eb872a82bb))) (q (q (w 0x5b615087231c59 0x59a0b7c71d1659 0x144c18441678542 0x5ce08b8a3882e3) (w 0x32ba0f6c02517f9 0x13944f3426789b2 0x2ab43fd878c84d7 0x45c4d2427595e2)) (q (w 0xc366308b108613 0x1e32187c903007d 0xbb219ec1210232 0xfa1b5c04d0096) (w 0x35c41c244018d6a 0x20c2201c49313aa 0x13446dc440b8d66 0x10f609283048847))))))))) (q (q (q (q (q (q (q (q (w 0x110e54289b519d5 0x33aa225c18d1061 0x1a6c48d448b8c46 0x5ac49a44bb807a) (w 0xf9628883e489b7 0x13ae5648ae30e29 0x3de22acc18d1035 0x320c614406180c2)) (q (w 0x126446f831f0712 0x60c41e8c691856 0x15761e588d30b62 0x13a42afc1831079) (w 0x634468855d8aba 0x2dc4304443d887a 0x29643db8b1d1536 0x1f743ec87db0e0a))) (q (q (w 0xe24615831f16da 0x16c444a84e90932 0x157e2af83cb11a6 0x1614145818d11a2) (w 0x187c2a68305112a 0x236c092858b087a 0x275438a443d8b0a 0x1624466456f9b06)) (q (w 0x95c468443d887a 0x10f621e88dd031a 0x236c6ba831711b9 0x1614469858b112a) (w 0x65c0c488d08ae3 0x35d446e8dbd107a 0x15c446788d311b6 0x22542c2843d1482)))) (q (q (q (w 0x11bc2a5443d8b16 0x179627786728ae3 0x161403a8ccd1621 0x10f42fbc10d0b12) (w 0x19764aa8c888c9f 0x35d401f8b4d1189 0x7f446e865d0c6e 0x1614469864f119e)) (q (w 0x162446d858b112a 0x193e4688559087a 0x23342ae854d0abd 0x33fc46f86410b12) (w 0x236c6ba803f0516 0x2f6446e858b112a 0x1614469843d0c9e 0x157406d881a8abb))) (q (q (w 0x2f6446e8d75007e 0x236c44a843d0c9e 0x162c0cf858511a6 0x2e241348bc0887b) (w 0xb946b884cb0a7e 0x2aa4562881f1a6e 0x37e415582f50b62 0xbd406d8ab91066)) (q (w 0x36c40b828b033e 0x16142c4819f05ea 0x4e2134c43d0b16 0x157617d8df7175e) (w 0x1f6c3db88f30fea 0x33fc44d88ad1852 0xcac40b82fb0b12 0x10f4134803f1aea))))) (q (q (q (q (w 0x2dcc21e42698b16 0x9a62c28269104e 0x226a245c48b057d 0x1abc03080390ade) (w 0x225c4528a8704c2 0xb0c0d98e371aea 0xcac15f82a3054a 0x226c78280608073)) (q (w 0xe427d854308ea 0x225c45285b10656 0x22b201cc4e91aea 0x227401c80618342) (w 0x1edc0c587f511b2 0x1f6c3728721133e 0xe66ba87dd0fa6 0xcac01c8c2900c1))) (q (q (w 0x11bc64740399aea 0x3b7c4a8406188ca 0x150c27d896b0946 0x229475c81b100c2) (w 0x267c4ba8389112e 0x1fd43ec87930fa6 0x35d41958c290316 0x121c0d088ad0b12)) (q (w 0x124c24c889d08fa 0xe407380e10e22 0x283201ccd7509d2 0x1860f7811b0c76) (w 0x474645840f0a85 0x27545d080610eca 0x62c243880509d2 0x162c2c280391bda)))) (q (q (q (w 0x34da01cc269087a 0xbd455484e91ae2 0xe401f80618556 0xe62c5843d0b0a) (w 0x73c3ee870500d5 0x3efc61482430196 0xb9418f8aa512da 0x34dc437881f0e02)) (q (w 0xaac32c8aa90592 0xbd43e7406b85ea 0x62c402440f8556 0x25b403580cb0abf) (w 0x207c12182e5032a 0x1c544fc8aa51552 0x196441a8ab9081e 0xbd42c482ab024a))) (q (q (w 0xe4134858b0b0a 0x60c41c406b887a 0x9a42c5806b0197 0x35d4424406b8072) (w 0x32c01f818305cb 0xe4134858b0b0a 0x11bc751403980d6 0xe422c816a80d7)) (q (w 0x1c8459640398b0a 0x13a454488510fba 0x2cda134c32b0996 0x16a454480a3189e) (w 0x1a943ca87dd1aa6 0x1c7c3908975133e 0x16a46b740a38e32 0x1f4437e8d8b0f4e)))))) (q (q (q (q (q (w 0x39c07084990712 0x257405182250586 0xcac0d6894f11fa 0x1214492818308fa) (w 0x2dcc417870300e2 0x28e31785310ad6 0x25741348b73105d 0x28c2728caf0dd6)) (q (w 0x202a051c1ad090e 0x193e0c3840f8682 0x124c274865d90a2 0x22a42c489150146) (w 0x132c572467385f6 0x9a424946779f62 0x22a449f81ad105e 0x60c0d0885084d3))) (q (q (w 0x1aac134895c8d57 0x19cc41789150146 0x22a422c816b0b12 0x20ba051c93f007e) (w 0x214406d82698306 0x28c17a819f00c2 0x10f42c585850072 0x1861b281ea8073)) (q (w 0x20ba051c18d1265 0x202c1a081eb831a 0xe44998341831e 0x31619e80c48ce7) (w 0xcf406282b316e9 0x1ab60c188508d57 0x19cc17d80a3105d 0x20c2339c039087a)))) (q (q (q (w 0x209c4118d75007a 0xbec3398585031a 0x329421e82f5007e 0x1b1621e82fb0b16) (w 0x20c4363cdbd1ec9 0x161440b88271aea 0xfc17d86730b16 0x1b16362843d05ea)) (q (w 0x3272364c5f30d05 0x1b3e18f86cb8b5e 0x245a362c18d0d89 0x283236bc90d1aea) (w 0x316062871503de 0x316062848d0d55 0x124c6dd84f1001d 0x1a82062c0c5090a))) (q (q (w 0x31431e8a390a56 0x19cc01c843d17c2 0x1be455440c58d8a 0x10f408f80c483df) (w 0x24240fe86d6818b 0xc841a889cc891b 0x2f1c41146d78546 0x35d449346dd83fa)) (q (w 0x125431b8b168def 0xa2c51a8a930712 0x6b46ba883114da 0x1b14062848d0dba) (w 0x19cc2c2858b0072 0x1c52246c43d031a 0x4e469981050102 0x63c40246dd9bee))))) (q (q (q (q (w 0x123441386dd0e07 0x161421e86c5031a 0x1fd2246c5890ce6 0x329436e8709831e) (w 0x123433986c5087a 0x7f4536448d8b16 0x19a4201470d8b12 0x39641648e1b14da)) (q (w 0xaac0c68823021e 0x43e01f819f0e1a 0x18466786b51ec9 0xfc087819f0556) (w 0x161436280c5091a 0x31601c843d0b16 0x16c43c8897f1585 0xf447eb868a821f))) (q (q (w 0x80c7268e950baa 0x43c37e876f0f66 0x2aa417381a5039e 0x2b1418f835f0caa) (w 0x67c5d880ef13f2 0x18433a892b0b62 0x80e44f828b0556 0x43c1978ccf108d)) (q (w 0xa2c15582130dfa 0x2a845598b1286bf 0x80c412835f034a 0xaac030892b033e) (w 0x18648d8f8b113e 0x186030865914d9 0x246c03083171269 0x12140f786aa80c3)))) (q (q (q (w 0x35d426d406180c2 0x227c2fb891b03fa 0x16244958061007e 0x16142c5843d0ce6) (w 0x227a0f7c0c50072 0x10f4030803f1aea 0x31449586730b16 0x2c4a101c0390b0a)) (q (w 0xf448d83179b7a 0x7bc4128203126a 0x1614339843d00c2 0x1862c58039018a) (w 0xf448d83171049 0x35d449a82fb05ea 0x227c03082f5007e 0xe433980c51256))) (q (q (w 0xe62c2858b087a 0x200a01ec08d1e99 0x137400740618316 0x161c01c40c589da) (w 0x7be0e684928073 0x2002101c18d1045 0xcac15f435f8316 0x62c40743d18542)) (q (w 0x10f6277854a8807 0x24640388be712b9 0x22b2246c9370b12 0x1dc1c245f78b16) (w 0x35a203bc13117ae 0x307c32ac3490162 0x4bc564839b0066 0x215440780771e12))))))) (q (q (q (q (q (q (w 0x22445368189031e 0x341c24984870912 0x1c444948575126e 0x15d62fb81f70b12) (w 0x19ce1808e1d0925 0x65449b85751a0e 0x38bc31d854a8aeb 0x3874419818b101e)) (q (w 0x6542498673090e 0x7f46d845758aea 0x1614355c1f71286 0x1c44494858b115a) (w 0x161c4ae8575007e 0x4346dd45758b12 0x1a8426f8c910d6b 0x15d424785890a62))) (q (q (w 0x13643c48c908d8b 0x24dc3628d068e1b 0x15d42c4848f0e1a 0xeec2948a8a8d8b) (w 0x1e444bf8ab08e2b 0x2c34246471d8b62 0xc043a888330306 0xe246ba803f0e3a)) (q (w 0x12364ae85750996 0x95c27a8ae9126d 0x257a395c48d12be 0x1b14246892903fa) (w 0x161c4a1858b115a 0x60c419448d8b12 0xfc27480db10aa 0x24a40fe86ab0d42)))) (q (q (q (w 0x12342c588ad0d8a 0x161c4ae85751122 0x1caa246c5850b12 0x16144a1863d0b0e) (w 0x15d4246858b115a 0x63450c8936891b 0x1aac01f857f1066 0x16142c485f712ba)) (q (w 0x24a22bac587091a 0x15d624685751622 0x12522fbc48d1621 0x1aac01f448d891a) (w 0x162c31d88ad0596 0x24a40ca85850b12 0x161c4ae85750bee 0x3222246c48d0c6e))) (q (q (w 0x734196457583de 0x544099432d801e 0x3f41d484a682a3 0x133432184c28bef) (w 0x1b1636388228987 0x1aba1ebc52b07ad 0x3b2c74b80fd004a 0xb6415482bd057e)) (q (w 0x14396872114e2 0x1692395c2a105a2 0x1c9c6ef474786aa 0x12c427d80ef0cfe) (w 0x1e32393c355095a 0x10246cf47838222 0x126424387f10a96 0x146c6da47a78926))))) (q (q (q (q (w 0x2d0c0c3848d0fda 0x13a427288111b3e 0xe43d384cb09b2 0x20bc2c588170516) (w 0x13a461547a78b0e 0x311418f832f1022 0xe43d38695091a 0x209c6ba803f0516)) (q (w 0x162c40b8587105e 0x3ba441885850b12 0xd541a985e88f4f 0x1e9e3d388248f8f) (w 0x1f3e01c83550919 0x221a3fbc5f31b1d 0x287c6578ea31aea 0xfc28f8dbf09b6))) (q (q (w 0x161c2c287f70afe 0xf961a6869507ca 0x16243fdc1fd1235 0xfc6ba84db180e) (w 0x16142bf89331256 0xd3440ac89f0b0e 0x162c3d387cf07ca 0xcac4328f8c9033)) (q (w 0x24cc34684db113e 0xabc69b481d8d26 0xab41e2482d8f8a 0x73c4b286310c6a) (w 0x81c416810d103e 0x1c1469981330272 0x61c47988470f7a 0x227c499828b00de)))) (q (q (q (w 0x20b21e2c90b1256 0x200c31acd1d1a56 0x16142c483c5878a 0x136c40e803f0602) (w 0xf9440c868d0d26 0x9bc2c5834d0f9e 0x34cc3e243e58f4e 0x211c18f896513e2)) (q (w 0x200c22b81870d7e 0xa2c1e28ea50c6a 0x24ac6ba803f0b62 0xf16485889f1266) (w 0xf1231acd1d1189 0x23d426d85850b12 0x17cc6fd43c58b0e 0x211c5b584e31846))) (q (q (w 0x273418f83290e9a 0x1a3440a85f51b86 0x24ac6ba84db0c9a 0x227c2c389330516) (w 0xf14180803f0542 0x1e9c13785850072 0x5121e2c58b07ca 0x17fc35087a70656)) (q (w 0x3e32271c659078a 0x227c14584e3188a 0xf1424680390b16 0x7e615081f889c7) (w 0x86413e89cd0b7d 0x10a43898a550f52 0x373433d84b9080e 0x161c49942198cbe)))))) (q (q (q (q (q (w 0x36f4423427d89c6 0x12e60778dfc8853 0x4ca271cddf1c52 0x35dc16b45bf8602) (w 0xc042df80ef17b6 0x138e14584e3007e 0x16242c2892b0ff6 0xe43f5872d0e0a)) (q (w 0xfc439a45f5913e 0x177c2ee823f13de 0x19f433f861f0c8e 0x1cd61688005089a) (w 0x18bc31d8da91bf5 0x12cc25781330776 0x1cd427d810d0af2 0x16242c2890b1256))) (q (q (w 0x1c9439487910f6e 0x17d418f8039125e 0x24cc14585c11236 0x15e6246889f0b0e) (w 0xb5c01f829f1b5d 0x353a39ac0ef1bbe 0x1c14271423f847e 0x17741f8823f0f32)) (q (w 0x19fc30f86470bbe 0x28e427d844d0cfa 0x16242c2890b1256 0x1cd449782d1000a) (w 0x246c2bc8039063e 0x24cc24685f50b82 0x383a11fc89f0b0e 0xc0438884850cd2)))) (q (q (q (w 0x16240fe891b0afe 0x16144958fb7007e 0x8fc1ba873913f6 0x161c499828b0072) (w 0xf1413e84db113e 0x8fe1f287a70b16 0x1fac5448c270431 0x1432081f90fba)) (q (w 0x86619582a105a2 0x9f62f9842f0c25 0x147c2a48a1f04ce 0x1c644be8a71039e) (w 0xcac634893f1f6e 0x86424685870d2a 0xe41f28ee909b6 0x99e2c2823f0ad6))) (q (q (w 0x162c13385871151 0xf163c18cc084cf 0x10be01f830101b5 0x99e13787a704ce) (w 0x36e3d3826f01b5 0x1f743968f770265 0x1136195864116da 0x2a0c2ee81d51a61)) (q (w 0x25f44fd8dcd1bb2 0x1f743f580d309c7 0x7e462687370e72 0x24ec450828b049a) (w 0xa8419585a5089a 0x142c280db007e 0x190401c826705a2 0xf9411f8ee909b6))))) (q (q (q (q (w 0x138a06dc58b0f4e 0x1f743f580d30b3e 0x313422187370e72 0x14145824d03f2) (w 0x1694150864105a2 0x1614450444d8656 0xc0401f832b1852 0x3b4464c44e389b6)) (q (w 0x267c6ef8a83057a 0x1f743e9872d0e42 0xcac2d2844d09c6 0x36c180803f0542) (w 0xb44002856b0c82 0x3ba426d82670072 0x162c3d383e5047e 0x24f4569854481b7))) (q (q (w 0xa040f0889d0a2e 0x2db422187dd1f36 0x229419582d1000a 0x10c28244438b62) (w 0xb5c15e82bf0502 0x1c841ba891314e2 0xb44002873f0e5a 0x1aa021c32b0542)) (q (w 0x15142a587f10a22 0x1fd44798f8e80d7 0x1f7475384cb00d6 0x110c32280430f7a) (w 0x15ac45288a10b62 0x1a542bf803f0b0a 0x34c25540438072 0x143228a7105ae)))) (q (q (q (w 0x3aa035c2a105a2 0x1a8c18586d3029a 0xb5c0ea80d30956 0x1ac168800514e2) (w 0xcac15f82bd0356 0x25f415089fb174a 0xafc0d5806b0cc2 0x27ec4bf8ba5057a)) (q (w 0x1cdc39c893b12fa 0xcac021824d10ca 0x16142bf803f0542 0x99c06d848d0d2a) (w 0xf9401c8ee909b6 0x10e3d3823f0b16 0x3302035c30d007d 0x30ba069c3c5020e))) (q (q (w 0x3ae1dd80db821a 0x37ba0a6cc971045 0x17e4559423f890e 0xc361da8f6284cf) (w 0x16c44c08557021d 0x132c61543b592fe 0xeee16781a517ca 0x367c31f84fb0d91)) (q (w 0x132c2798b870a6e 0xa2c1dd8c2b0c76 0x1e1c3d98d75007e 0x16c42298e950f76) (w 0x209c4108f650d22 0xeee021858b102e 0x12341dd831f0769 0x1ecc3d8899f137a)))))))) (q (q (q (q (q (w 0x162441084531d2a 0x10c2c288270b62 0x208c2c58039102e 0xeec2c3882e8777) (w 0x30e061878c8777 0x8fc57e80b10659 0xf160c488490186 0xf121f2c3550431)) (q (w 0x1d2c2c280430b0e 0x16c58a43c58776 0xf1602183c50b0a 0x10c1e285850e05) (w 0x110e0c78042878b 0xc4c0b180810185 0x1bc403487be8187 0x385453882070402))) (q (q (w 0x17a43e385b703a2 0x1edc6208df11d2a 0x1cf44be897f0dfe 0x1439b87390e76) (w 0x14dc72d828b05a2 0xc4e180863482c7 0x1a2c71e863f170d 0x9341a68353069e)) (q (w 0x14dc24684fd02c6 0xb44002856b1cb6 0x228414580391276 0x37c20b1c0430b16) (w 0x7e43db834f0f8e 0x15ac0b1878b0f0a 0xa2c49d80390086 0x58e195858b1142)))) (q (q (q (w 0x16e46f187b30a15 0xc4c01f82a102c6 0x10cc2308431121a 0x132c2798887083a) (w 0x228422280c30ad2 0x16c2ff80390b16 0x201402181891092 0x307479240c38886)) (q (w 0xb44002872d03f2 0x30c1e241638542 0x161c49f40c38776 0x2472061c5850186) (w 0x30e06183138b0a 0xfc18083e31189 0x22742c389251aea 0xf1606183bb0b16))) (q (q (w 0x40c31b8b770f19 0x4e40998d33103e 0xd021f1c555007e 0x10c2c583e31aea) (w 0x5421a0c0c30776 0x1c220a8cd2b1a3a 0x34cc08187630102 0x162c1a081390266)) (q (w 0x251a1a0c3bb0086 0xb543ee80fd1c72 0xa041b881e105ae 0x1c943d9860d050e) (w 0x162444d8453076a 0x15ac2d88d75114a 0x10c2c582d1000a 0xe415083c50186))))) (q (q (q (w 0xd04180803f0656 0x29ac67541e18776 0x17cc29681fe87c7 0x122403b8dcf01de) (w 0xe2424a849917c6 0xa8431f861f14ea 0x1c7c3ca871912fa 0xcac7db818f1016)) (q (w 0x110e74b82d683ff 0x1dc22380ef0e26 0x124c24c89d50712 0x7fc33084cb099a) (w 0x24541f185bb0b7a 0x253c15082d1000a 0x1d5438c897d035a 0x1c843ee871f0f2a))) (q (q (w 0xcac7db818f1016 0x348c6e78be283ff 0x63c40581ff061a 0x267c4de848d04de) (w 0x30c7db83c50e32 0x10c2c588a90072 0xd04180803f0656 0x30e2c383bb03c2)) (q (w 0x161422685b11141 0x13ec246835502ba 0x162c13780d307ae 0x34e061832b0072) (w 0x1fd46ba85851009 0x162c08680d317ae 0x34e021818f0186 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,35559425033071141196817581785009692696),(2,1491011),(3,6287762397439232959580875475959812),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294169),(15,34155733401252737667211269),(28,1892406),(30,110513200767121),(31,1474612),(32,1589839394113216572),(33,15502934040),(34,77078245372378546458534022),(40,113260906021007),(41,824253301151514774),(44,7342659925882862485639),(45,1026907036435193956),(47,37783101282035263670394928),(48,123154966773785),(53,968377286326796340),(54,38387195238940657773371433),(58,125358755610756),(59,7785255666367771852945),(74,12101501009351378804744),(75,1153061707440439407),(80,846771848238809221),(81,131956428636185),(83,114860939934234693262360653),(84,4686035998007800291353),(90,837764099563708551),(91,8781650092566125265031),(92,140201625510042),(93,14352044305545041469484),(94,13577366650331427348521),(95,285879038751113741322322267948967764501564111989571650),(96,119997989111268247358480454),(97,127007955329048),(98,1013431426018943109),(101,92369446043673),(105,72544072261759274343374872),(107,124824616366432827151122451),(108,68916188137913343383117974),(109,118211393142937),(110,2150098843603716468584700197396484),(111,115465624213973144219402310),(117,127008023109785),(118,13208377720165357707305),(120,1396149973036507155),(122,540419908405385789073630399235132445892629),(128,973058653721318497156032217154),(135,15385147569556372815908),(142,15101173893),(158,1270067325613342747),(162,17181122612),(163,2535581007851886648684505389809719),(164,981889732597473426),(166,83569125539864),(168,131953744617617),(171,13134969046239419998249),(175,1148549861475950749),(177,71946615422696261450314445896686911492),(179,31133566345106709893292054),(180,139102650998985),(181,16913277052),(182,31133566376633007601950745),(183,38388006895661207014055961),(184,1126023616599310493),(185,14899929235),(186,4868342873544436110257308260958405),(200,38387564200851425773150249),(201,421967749017621098016838501415330152333316),(202,17047003262),(203,16980386007),(204,4686036006804967432262),(205,13245334269153927553118),(206,10939768893),(207,1966243),(208,17114603677),(209,17181712603),(212,15237402456538739040278),(215,9445881515601102094555),(218,10773348923201055662084),(219,487302628465916385529830490323858858819628),(223,131406069620886),(227,89464311009554755215458329),(228,1026915284316102788),(229,17248231574),(230,121509860581509),(237,38387896273771052065546287),(239,262460819745340580137078677510),(241,31133049917346786107006998),(244,7181353014),(245,131951596798049),(246,846779399837861169223054827526),(247,115462546628741),(248,819750800968704134),(249,1035927981531660455),(250,1035923583082487942),(252,15975159623998408925225),(253,93697395971545786210361353),(254,1139536063473451095),(257,117657945514070),(261,126455716831369),(262,33249260523574189116170278),(265,10920801280799883427865),(266,8486470663288422342806),(268,5111481694673263826455454894432297),(269,38388006954235494054682697),(271,548888),(272,8892253978219175354504),(274,1387177408666705956),(275,1400681610680434729),(276,123708548292741),(278,1396149973305188390),(279,76776087740493725991239843),(280,102266259734690),(283,886454532439467932373360123908),(284,10920963408737201324040),(285,886468435086330460110831534102),(287,1794205),(288,8227819882752451731481),(289,1080961229026295973),(291,138003609215111),(292,31133049917338539434254358),(294,11806479219254102499369),(295,999920074092650643),(296,109961632555080),(297,936828446616625201),(298,15369773261),(299,16980508897),(300,886396201694690895436865437737),(302,1612345298024652847),(303,487305287043602413890328299680920874065986),(304,1720444885033271343),(305,936857034120347781),(307,77078245304818503525875869),(308,131951596797981),(309,15101173961),(311,1335320),(313,4543789627942352545594866261221417),(314,1080982121559294105),(315,77078245453459833969164438),(318,77380661335267432793235622),(332,77077913146324988097437841),(333,14093884496543895789647),(334,1080967826297438376),(340,1396163716931960851),(344,15237573608719084118071),(346,16980418785),(347,66497709295864332988522630),(354,37783101291044111051563044),(361,1013431975707648145),(369,517249969381994377072934743620515988398126),(370,68914527665196939723743260),(382,3948067158065498464297),(387,1396149423549374502),(388,1013428127551529107),(389,126035017979635242799349786),(391,100616656429108),(392,1135028614817218715),(393,127007955124310),(394,1139543212178341975),(395,1139533865456238617),(396,123709488177287),(397,17181253785),(398,9408654724793481052317),(403,77380587588826833874542796),(406,119860593139845),(408,51177427936563469212387985891740778502),(411,1026932878649892999),(413,1139514621721690274),(414,1080982120351064196),(420,9298149904035226034316),(429,1153060607929073883),(431,117657408552985),(432,1148522920420991122),(437,855785096552194183),(439,1153061708514468047),(443,1657386792661942313),(445,119998505593084561550655492),(446,1747451636101980164),(448,887298196832829572),(449,9408807840581996822660),(450,950348591616016516),(451,1139528916715102370),(456,1459208065542299657),(457,1459221259950268420),(463,1026932878649892996),(466,13208377720165357969481),(472,37726427264749947154098793598728608058268772270146),(474,1878069771674361916),(476,8043748802220925706402),(481,1035945575865450695),(483,1035941177416278150),(484,4685981958111276490793),(487,1013428127752880263),(488,1387177408398270484),(489,1711436586065436741),(490,9408852910117939150934),(491,1148544913002217604),(494,33249260523575288963399721),(495,1761433),(496,77380587588826834210095305),(497,114861087508179586625478692),(498,623960167806794900689893367849),(501,15053020595190753755202),(504,279807395833728110513388732462),(505,932334193106534532),(507,12618144960200965808201),(508,38388006967746293205008432),(512,100616186830900),(513,139647641436185),(514,13577312605486631723077),(517,138550612819992),(519,1080965075907248144),(522,180757986115227590320183255062),(523,38387896273771049448300582),(529,2576175538225075449395465035399212),(530,1657386792527716423),(531,1035951624051941576),(532,1139533865456238620),(533,1842030525603495980),(534,4685981958111276752969),(535,10872889396),(542,1153060607928959133),(544,1076487318427582614),(545,122112945239815046994165782),(549,138548666663009),(556,139104328909025),(558,2271892347914856037619194541916176),(565,923348435066822791),(566,6652877960071084024494451570294788),(577,10920936384940078211079),(581,114859316620748507757060116),(582,17047543934),(590,13208364209366274596947),(594,56829669458245687793955086457262235670),(596,7379269648765816537155),(597,2150098843603716459575852614696964),(603,115154243088435036375621705),(604,10267844617),(605,77682819003190395255586912),(606,572019282264440880),(608,139103523578025),(609,4612122919274396909628),(610,222108194734179),(611,1794203),(612,140754602909886),(621,16912449632),(629,8117414155483543027825),(635,9445872513899338244253),(639,999919526551462030),(658,123615100264526885496700934),(663,1144037465621446861),(668,140202833854684),(670,69521425950599287018160262),(680,104465887043719),(681,38388006895679900456771609),(684,100065759469622),(686,824251101054378024),(687,125353990062105),(689,9408978989464948220066),(691,8744788123567508594866),(695,120959769034865),(696,1153045214430601361),(697,34156213174254881468891177),(698,1026936177587454109),(701,77077507502626044510847176),(702,208915598762037),(703,17181352089),(704,12282405014),(718,38387195256940211869229097),(723,277331515939669825596911108140),(724,1333121018059104264),(725,3991987215781190081523141789265487285484634156),(726,12282208403),(735,12147957910),(737,307042076661112988414421516332),(738,14698602649),(739,1148541614467727558),(741,72845898136035275568423069),(743,77380587539285585618550941),(745,15101288656),(754,9445872506202488275101),(755,99143871148963304418385990),(757,1657456611449118793),(759,3984960646211910934569),(763,12617996332615961337863),(764,140204511453359),(765,9408979020254427988142),(766,846771848238809233),(775,9445881507354227957967),(776,109961364119624),(778,123709823770769),(781,68625127698899583332016240310006505542),(782,89070240841860),(786,2535605767862373051751216791896108),(789,828762947891413139),(804,1013430876330508438),(805,262470492037476336092465086468),(807,1080965075907248157),(808,77380587593326032367927453),(810,5111711976306391359206839261692040),(811,140752589611213),(814,1080965076108910704),(818,100066027905078),(819,37783433377473436244901936),(822,123155772538904),(824,1139542662422372509),(825,120958427103385),(827,15385147562956551528489),(828,945862663279975253389777682526),(832,563008784071827497),(840,17114554525),(849,1751936540138848260),(850,3481897),(851,1769950938648330244),(852,1787965337157812228),(853,628942456107956358676828561449),(854,131951865233433),(855,1823994134176776196),(856,3318039),(857,138550613057660),(858,118211594543257),(859,15385147558008749203476),(860,2072795),(861,38388006967746290587762736),(862,14094467165),(863,4169450593402741030960),(864,67102135271651103778979985),(866,1139494275118710808),(867,139102650564705),(869,140204712624237),(870,1148544363783618662),(871,140204711977021),(872,1769972931565568044),(874,569514685130579030131716055190),(875,4685927890723740713001),(877,17614096554156082120619024945135108102),(878,828762947018956913),(882,3547417),(883,3219739),(884,3318043),(885,1148544913673707727),(886,1616862092596797462),(887,3219749),(888,3252517),(889,4686036006804967055413),(891,76170222351147474696445993),(892,14429757573),(895,3449129),(896,9298019301845659697308),(898,3547433),(899,14352044320389790793794),(901,1783483730447679532),(902,69823878811473873018175688),(903,1819512527466643500),(904,1802455),(905,14942340130748496445506),(906,15503909071),(909,11437670451213391773734),(910,15385147569556373078084),(912,3547445),(913,770029838001851637697752670233),(915,64987511328579828742283317),(917,1072088114281993254781722206246),(918,3547447),(919,1896082519909613618),(920,9297848144166682435708),(921,1035946125218201747),(927,3547457),(928,3252549),(930,8412616118704247472260),(931,38388006967722650617946132),(934,140204712763580),(937,37783101282021519170609160),(938,3481929),(939,3514697),(941,12618036865012607426579),(942,1544801748974714930),(943,14610298737421724516418),(944,140204713058509),(945,756685010740740136),(946,1026900988382969956),(947,900800198816596040),(948,210015244632123),(950,279805582297442758076450619465),(952,3449175),(954,1544804499565822014),(959,1134987379439861884),(964,1040455223410835663),(966,131951194325124),(968,3416421),(969,3449189),(970,3481957),(971,628943060570866151695617171481),(973,255046176679795866753950859272),(975,3449191),(976,3481959),(981,968375087236694163),(982,963850593599782998),(983,1144014372185038888),(987,3481969),(988,819735405523927094),(992,1035908187637710950),(993,684627416702812184),(994,1008886589873487968),(996,657604719426961424),(997,1032519373351505834276999733268),(998,14020556928097073471548),(1000,15385039458423552778281),(1002,15369732229),(1003,1720525),(1007,3137845),(1008,138551954997348),(1016,140752589652175),(1017,51177427936563469212387987540404125700),(1019,9445881510652964102334),(1022,51177427936563469212387987541813526534),(1028,1441214007326769193),(1033,4612235513113841639501),(1039,8412544059460740776073),(1050,15302459539),(1056,37783101291044111924101137),(1067,13134545706772720951337),(1069,140754468380829),(1070,1616854396015837264),(1073,11363649245956354228265),(1074,4612194980714644938793),(1075,684627416702812257),(1076,1544768760739938326),(1077,15385147569556507369540),(1079,14094500005),(1081,1477231810236194886),(1083,13208364209366475923529),(1085,13208364209366677250121),(1087,4686022490505305563183),(1088,84628017435285879810891796),(1089,108203546837467422681391177),(1090,15089828501747556081668),(1091,1026940575633997924),(1092,1013430323218923662),(1093,10846928735012546469897),(1095,1540282755445891091),(1100,38388006882169101574660118),(1107,936845489248239751),(1113,1148541615004549255),(1120,1711436585125765173),(1124,828762948696744071),(1125,1153061709319733421),(1132,15101255863),(1137,9445872508401713160393),(1141,9445881522747390787746),(1143,900821092691943571),(1144,1148518522240155798),(1145,13577366650332836864017),(1146,17114833080),(1147,14093884498193834369118),(1152,828762948898177174),(1161,1441220607819104301),(1169,1657386792661942317),(1176,12101519029247312207942),(1192,1819524075560099884),(1196,10268844167),(1200,12618036868861838114889),(1201,269902968640626434001976442908),(1202,828761848849604741),(1203,855785096552554646),(1204,846777897163497605),(1205,1720444885033271358),(1207,1013423726082072711),(1208,463918594066161671),(1209,1148536116574019782),(1210,3383639),(1211,215426352508498191853126230041),(1212,1481735960290443286),(1213,31133308234815862963617800),(1214,3383607),(1215,3416445),(1217,37783470270965980770877486),(1218,2576175536713622981926657091674158),(1219,1153061708313116883),(1220,38387564223370526038982704),(1221,1135008819244761112),(1222,6267579042081335271672296522612780),(1224,1540282755446104086),(1225,2056412),(1226,140754468831452),(1227,1396149973036736534),(1228,126454038577249),(1230,140202162667673),(1231,3383679),(1232,3137917),(1233,84122774044758),(1235,14094508165),(1236,3121521),(1237,37783433377478385121067088),(1238,11363757328498918924313),(1239,140204713017564),(1240,14499438108649850052614),(1241,1612349146651205702),(1244,140204712886460),(1245,6247616059698610531864942471454761),(1247,17114521750),(1250,1148519072331514006),(1251,1148519072331612310),(1252,110511119958040),(1253,83569595187224),(1254,30527664611779644701933609),(1255,15101255833),(1256,3137879),(1257,124258908258427),(1258,1802387),(1259,101715093651496),(1260,4686035996358532849689),(1261,17114734776),(1262,1720444884831944759),(1263,108207052178256423948238951),(1264,38388006967746293205008422),(1265,1992356458997280194564),(1266,833251703238492188),(1268,8855464086055177527368),(1269,4685981949314176983088),(1270,3023207),(1271,262470492037476332793191841836),(1272,103366442524819),(1273,1013411082101039257),(1274,1333127614860410916),(1275,16980263069),(1277,3416373),(1278,122060220784775),(1279,1139511873076895901),(1280,1391626030229389320),(1281,140754468741342),(1282,140754468774107),(1283,3383655),(1284,1000287590490664064107285938198),(1287,255046176163273525740431646761),(1288,140754468610253),(1289,140754602959056),(1290,38388006967750141026107440),(1294,1153045213625245893),(1295,140752589668557),(1296,255046176679795871702692831273),(1297,140753663434957),(1298,900805693891215385),(1299,1715904446934171668),(1300,3121509),(1301,1391681012522254396),(1302,37783433282875301464145940),(1303,455616644917961405456374866012),(1304,13758963869),(1305,110511187476625),(1306,12349284361),(1307,311992929976338370547801489474),(1308,14899929238),(1310,3121463),(1311,38388006873147058443141158),(1312,101708449873944),(1313,1153054010859290831),(1314,1396185707164614694),(1315,85772108308504),(1316,2531625),(1317,34155880916661281571020838),(1318,5152286701149666038388835004514439),(1319,76775054650753708889129102),(1320,1400688211777126460),(1321,37783433282875301464260644),(1322,2271904730338006202848682145497134),(1323,118209849516185),(1324,3449161),(1325,1153061709319880926),(1326,38387896201690914952200230),(1327,12618036865013211799574),(1328,1540298698364862486),(1329,37783433377471237355864141),(1331,1387141674270367780),(1332,11990861078954968186946),(1335,12618144956902162448454),(1336,1396149973036736550),(1337,7674768858908179153032),(1338,13134536697924198768681),(1339,9371945888628964769934),(1340,824242303081619480),(1341,3121495),(1342,3514711),(1343,28412966863738020437475350),(1344,10920927384338698674214),(1345,1396185707164639270),(1348,1711437685778513980),(1349,14899929286),(1350,8855464076159572877366),(1351,314470019238983161109105008662),(1353,279803768023152502811975254024),(1354,24181209932205710035435528),(1355,34155733401264832295256072),(1356,8855365009064546492550),(1358,215423631761244696245591810068),(1361,1612356293946564646),(1362,138551150108828),(1363,14899929223),(1364,12282405028),(1365,12101573072442572193860),(1367,89469366052500624518725640),(1369,851279847053607069),(1370,1157550457016516708),(1371,141295700902000),(1372,140202833535157),(1373,8781663603365007376519),(1374,28412966863738020437499911),(1376,10920981453922841731110),(1378,101167217918125),(1379,900799097895395409),(1380,990895282651799685),(1381,103366375415972),(1382,104465887043734),(1383,11363433067675876753413),(1384,31133049903827740552118294),(1385,1013431426019033128),(1386,1153061709319880894),(1387,11437445226701668032534),(1388,1720413),(1389,963856088674517017),(1392,10920927384338228887560),(1393,120958896808083),(1394,126035128835757662777286697),(1395,89464237222577360865640473),(1397,97867072192659),(1398,1540300897656692758),(1400,110513267875973),(1401,16979828883),(1403,14020088513050473963612),(1404,15237582624166085640230),(1405,14020088513050473570349),(1406,7674552683927042113669),(1407,76170444054393367708278924),(1408,38388006967749042118574128),(1410,26296424243129542303227924),(1411,124825391327875845084078121),(1412,1802309),(1413,4612194980715517411345),(1414,1144038015242321948),(1415,32644797613767974040444964),(1416,1761476),(1417,123155772080153),(1418,125354795368545),(1420,120957151789188),(1421,633901773896658357116427010258),(1422,10920801280799883444249),(1423,1612349146651058246),(1424,15237506057473788264470),(1425,1085481871150817416),(1426,14093884496544566927454),(1427,14130701413051953504329),(1428,631419243840446821342454792354),(1429,1607853794636169276),(1431,14430027926),(1432,1153061709118447806),(1433,1062975421307985957),(1434,60150848751903525773131908),(1435,262472305979671133941301526556),(1436,314470321470415540720478142508),(1437,108208269694890482143649862),(1438,38388006967746293205286953),(1439,62871005569953544237334664),(1440,34156213174254881468710950),(1441,4686035995256873680925),(1442,999903583431532686),(1444,38388006967746293204910118),(1445,101166278189191),(1447,1008890439305035872),(1448,34156213174254881670037540),(1449,1612356293946564678),(1450,140752589529289),(1451,4685981958111478079561),(1452,14647106643980540108804),(1453,824242854582845526),(1455,1153060608197533916),(1456,1153054010859307215),(1458,38388006967745190941876265),(1459,1153054010859249871),(1460,1153045213625295005),(1461,140202699489376),(1462,14020088513050473963580),(1463,1033125766064871882756),(1465,1499289),(1467,14093983877),(1468,14765072517),(1469,8781474434586324025489),(1470,487341180580489076776048147448436835418128),(1471,846777897163235461),(1472,9445872513900143747260),(1473,8855401035659521876039),(1474,38388006967746292735410224),(1476,38388006967749041380261936),(1477,1400689311288770615),(1478,8523224525002509566087),(1479,13208364209365737611302),(1480,7895895594564756512854),(1481,1711436584253612092),(1482,1031425481885761669),(1484,101165338001424),(1485,828762948898250902),(1487,1612349146651205670),(1489,77380661420845722727334094),(1490,11363757328498919055401),(1491,7748766889280406320438368174661726),(1492,13577375657532561612848),(1493,131951059410985),(1494,828762948696850495),(1497,990895283188768901),(1498,13208332683068834390054),(1499,8855121781692070961176),(1500,8781650092566125265041),(1503,14094316844858177626215),(1504,8855337958878606925848),(1505,16980386002),(1506,140752588628061),(1507,12349530265),(1508,14020097521898996146268),(1509,1720444885033402430),(1510,1135007172124975158),(1511,9445881516150320627874),(1512,1135033560404377661),(1513,1616862088905768998),(1514,140200014946457),(1515,84122707042437),(1516,16980385976),(1518,4685936918815998140441),(1520,14698602646),(1521,131951865233505),(1523,12101573072442572177416),(1524,1033125767164584837124),(1525,2150190453584585897409895756611588),(1526,1153061709319749822),(1527,1657456062096048176),(1528,13134644792563942072388),(1529,138554639351880),(1531,1679539),(1533,1022615853111144877463259627542),(1534,846779399837820634627183788036),(1535,7010555477762455486575),(1537,118209647976595),(1538,1396163717401862163),(1540,123155772538976),(1541,8302016732800453058632),(1542,1657386791655301168),(1543,13208332681418425950249),(1544,1080973868241920017),(1545,4686035998005652791334),(1546,1612358493171146819),(1547,13208440776058035019846),(1548,122060220711091),(1549,109961431023668),(1550,11437373169107428777991),(1552,15101288644),(1553,140204713033950),(1556,14020097521898996146236),(1557,68916889186249586876154013),(1558,208915598762076),(1560,1711436584052031547),(1561,14094753694022032130095),(1563,9445881522746182525024),(1564,1148541614467727495),(1565,195720251220004),(1566,12654930343813439741990),(1567,10470162529),(1568,208915598639163),(1569,1612345298024325127),(1570,38388006967745190941876272),(1572,1396220891536703526),(1573,1603340847884836932),(1574,4685743240939995267094),(1576,628949710696143916159818317878),(1577,210015244607582),(1578,63473212927221098099327446318045315116),(1579,8892344049661161619596),(1580,14765711556),(1581,12101424440460527869977),(1584,887312493034512518),(1585,101167217918013),(1587,10920927381589449711621),(1588,17114603740),(1589,1135030266031128732),(1591,99143871148959455724503044),(1592,2271899778577775274351287710793772),(1594,1819512527466668073),(1595,981902380337037398),(1596,968389382095954055),(1597,122060220809351),(1598,11437553313092724973609),(1599,12101519016052702519301),(1602,2576128491667288936085707345477676),(1604,125358420066436),(1605,1013429776952729733),(1606,1085481319381696648),(1607,8412697195593711812805),(1608,1026940575902449864),(1609,2941239),(1610,314468810091802611547632033836),(1611,1761373),(1613,15237474527328594370598),(1616,8855446076609772716231),(1619,138001058799780),(1620,116011094704309),(1624,101167352160406),(1625,14430052485),(1627,118211594543305),(1628,15436906723),(1629,1080995317645164735),(1631,115154353777909426801123369),(1633,1720444885033402462),(1634,990904630581108881),(1635,1153061706366836799),(1636,936845491261546636),(1637,1085481871150817420),(1639,6789217068525882196125),(1640,16980517048),(1641,1144052859925168312),(1642,792713258406576263),(1643,13208377720165559361615),(1644,8855419053362740609158),(1645,13134644785966536564809),(1646,1013431975909367965),(1647,1067478469435760772),(1648,1396172513025081391),(1650,936845489248256133),(1653,1711436586065690677),(1654,1076486768202145926),(1655,8855450585157538005193),(1656,1035941177416278183),(1657,1153061707440578761),(1658,123709958095033),(1659,38388006967749042118557776),(1661,2150170653798176453410861072367660),(1663,17114603704),(1664,756688860172288040),(1665,16980385988),(1666,140754468864220),(1668,828761847507263621),(1670,314470925933311835585707646984),(1671,279808000370424893023302664236),(1672,279807698139001512914401493030),(1675,37783101282035264676986933),(1676,1139532213034221596),(1677,999917328870596761),(1678,101165338599557),(1679,465523892125557326400555437718122614956036),(1681,120959769264281),(1682,8486470663288422318214),(1683,421967749342159458715783104809592705564676),(1684,6198795142532256833576),(1689,12349284487),(1690,1139542661549391900),(1691,8412544059460740776068),(1692,7674638263315883761800),(1694,61146779985817524438604509915531132972),(1695,42540468476322859470383818767812706438),(1696,38388006967745193089564720),(1697,38388006967746290587762729),(1698,788221753742688392),(1699,55012323650655255618715782),(1700,824251100920053800),(1701,1139537163991171100),(1702,9445872508401713160401),(1704,69520245219352135872135336),(1706,1148549861476106441),(1707,33249260510085932839911446),(1708,1544791303614152742),(1709,1724940787072729168),(1711,1035925232349929606),(1712,314470925933311839435676106760),(1715,118210789040263),(1717,1603340847884836900),(1718,1004423673720004748),(1720,14765301893),(1721,13208332681418627137543),(1722,563012082606710825),(1726,8412679160296561352741),(1727,1387141674270367764),(1728,9445881516150320775343),(1729,14765596805),(1731,1657386792661884945),(1732,9335137992517187502225),(1734,17114521753),(1737,8781650092015966797969),(1738,93393320049403090404974596),(1740,1603336997177827369),(1742,16980304077),(1745,1153061708514320574),(1746,1139548160517439645),(1749,1013429776953188487),(1750,77380661434355418943291554),(1755,1607818055877165076),(1757,118211594543254),(1758,16980304029),(1759,140204712902846),(1760,139648446742553),(1761,77380587633858430155210914),(1764,16175079608),(1765,1031446924644434117),(1766,1720444885033271351),(1769,15101100189),(1770,999912927199961223),(1772,1720444884832075831),(1774,1396185707164614678),(1775,1396185707164639254),(1777,15385147558008279416877),(1779,11437553330685045284889),(1780,15101255837),(1782,15101214877),(1784,13577312605487772540976),(1785,139103321907353),(1786,14429913241),(1787,12282175638),(1788,17181368501),(1789,1008926177124515936),(1791,139100570427549),(1792,31133566520765789206003734),(1793,4685909891718528278550),(1795,11363649242107862130708),(1798,1153060608667254963),(1799,945865885528555701),(1801,846777347407683748),(1802,119687567288493311217205314),(1803,1720389),(1804,1031424932129742981),(1805,17181368473),(1806,116010826244260),(1808,11437373172956055117849),(1809,15385147558008749203492),(1810,1711436584522055740),(1812,10920927384338698674184),(1814,11437445230550093045801),(1815,9371959419221404950654),(1816,14093884498193834369086),(1817,38388006967746293205024816),(1818,1657386792527724561),(1820,208915598770235),(1821,1035949974515990728),(1822,309519165997544756919495245870),(1823,272377941692741541310297989142),(1824,38387195256937462955900969),(1825,932341889620869256),(1826,12101528030949210136644),(1827,123707407409276),(1829,1333091880732368901),(1831,8449347462419258081413),(1832,1540282755446136851),(1833,819750800968704151),(1834,123709957996701),(1835,108211478923908318638039113),(1836,100617461989529),(1838,1387137825308483604),(1839,140200081588320),(1840,14093884496544566927407),(1841,13245334270803194994789),(1842,1135030266232430748),(1845,2150190453584401461496005454520324),(1846,7305658333200229924999),(1848,8486011239493997764656),(1851,32644723813294625893433412),(1853,14056991010046415265854),(1854,14610330271413866733609),(1855,9335079443514820132892),(1857,9408965499558397722774),(1859,104465954168995),(1860,15089733919008555704326),(1862,13208364209364596613161),(1864,1134991228871409788),(1866,1657386792527724585),(1867,1819512527802261548),(1872,12349284375),(1873,981897982156013608),(1874,140200551743650),(1875,1711436585126035509),(1877,1819512527668027438),(1878,756690507694317608),(1883,101166412406929),(1884,13134644792563807584292),(1885,626464157034187869881665462326),(1886,792729751416569992),(1887,9335043388883439165585),(1888,14315123785353289572356),(1889,105015642783906),(1890,1612420065151197254),(1891,140204713058511),(1893,1387164214124494893),(1894,13577312601638340788271),(1895,1008906931979452512),(1896,14093884496544566591535),(1897,124826276857168573095288894),(1898,11363685274753373192237),(1902,12282257460),(1905,3800421130838347137049),(1906,999912929481638033),(1908,16980435169),(1910,84122774044726),(1913,6789217066326187851933),(1914,309519165702432890982991708228),(1915,1873531533537984534),(1916,828761848916811933),(1917,13208377720165357772847),(1919,1013431426018943123),(1920,1013423728363749521),(1923,108203546837467422882717769),(1926,1878091761571389541),(1929,38388006895682650913603639),(1931,140754602959068),(1933,89162190343223924555874370),(1934,13245334264205454065726),(1936,13577312605487772336145),(1940,2576145826151499392545709246177286),(1941,140202833420441),(1942,9445872513895646904477),(1943,12618036865012607639574),(1944,1932095923027591238),(1945,16174071908),(1947,100062269603894),(1948,1153061709319626942),(1950,981897982156275784),(1952,5192923331756370241040753789149225),(1954,38387195238940657974698025),(1956,932355633516216456),(1957,101167351931016),(1958,12282175624),(1961,1148540514217820232),(1962,9408843893572164190248),(1968,1130507972356915350),(1970,10470228065),(1973,9445746397716005118097),(1974,945894393560868001294238335014),(1975,140754468741339),(1976,123709823770825),(1977,1144014920800567422),(1978,76471347316702668227051544),(1985,4549872033103966266778950729439387015143039042),(1987,1026935627428962436),(1988,1387141674538803220),(1992,1040433230963441816),(1993,125908712800453),(1996,127003794374680),(1998,139103120875677),(2000,125908243038405),(2001,99139185689483229163495449),(2002,936828446482432135),(2008,15385575404921151725609),(2009,1337602078234935316),(2011,11363649245956488470569),(2012,1022569606016082725675769102377),(2013,65894242622850078675615876),(2014,93997782959210404992327709),(2015,950363987329343654),(2020,108202661339699891323461673),(2021,13134536697924534214661),(2024,108211479504872670568833097),(2025,3800421130838347161625),(2026,3800421132487614603289),(2030,1035913686403563617),(2031,1139521217516249241),(2034,8043721778971679006760),(2035,9335133449327758344220),(2036,69520245214845787398389897),(2037,5152328794134201801638031211503752),(2039,14093884491596093415511),(2040,1365185175439622160390),(2041,446468079699696563647250176208109058965570),(2044,65894242622850079749456006),(2045,99135717629532080812924953),(2047,15237506057473787895815),(2048,124825649622825273462874167),(2050,92369446510632),(2052,628943061603883831368224251945)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2739455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34c40b8d751f31 0x1c72069c58b007e 0x121424a87b30712 0x20842298e95029a) (w 0x205c2c288270b62 0x30c24d80430b16 0x4342df414d8b12 0x34e06180d3029a)) (q (w 0xd542bf8219007d 0x2f5c1eb848d0d42 0x20bc454880b021a 0xe42b5818f01a6) (w 0x9bc02185310b16 0xf92061c0c30cb2 0x161c06140d38cb2 0x7f4075891c8187))) (q (q (w 0x30c2c585851282 0x367448e414d9f32 0x162c4a0888703fa 0x5362c2814d0186) (w 0x5320aecfdf1629 0x5367cc85c50b12 0x53448e815d03f9 0x30c2c5826f1282)) (q (w 0x5362c28f990086 0x4c464484890e61 0x63c077880d17ae 0x63c406415d9c06) (w 0x21a425241e180ee 0x17e43458e53069a 0xcb41f685f30a5a 0x12240f080ef1d22)))) (q (q (q (w 0x62442982d10c5e 0x18ec13e41e18542 0x203405882631a8e 0xcc09c8a9300de) (w 0x14b40048b770712 0x7842ba8c89092a 0x249c11f815d091a 0x245c2aa826f05a2)) (q (w 0x624429828b035a 0x1acc01f858712b6 0x162c061814d1156 0x15d20aec0430072) (w 0x214c2aa84850d6a 0x10c061814d0312 0x1a34475415d82ba 0x137c0758c8e83c3))) (q (q (w 0x155458887111b3a 0x2112075c15d029a 0x10c682818909ea 0x32a470741ff8b0e) (w 0x1afc01f831f0602 0x12341aa800304e6 0x114c14581ff0d1a 0x7f444e8909124a)) (q (w 0x14c40ae858701d6 0x155401c858b0086 0x1b140214003829a 0x162c0a6855503fa) (w 0x162400180c31062 0x2bc1b4817c8007 0xc7455985fc8087 0xc72061c13f0086))))) (q (q (q (q (w 0x3ae0218159013a 0x26120a6cc670955 0x3b44171415d83a2 0x25f44cf897f05ae) (w 0x141ba87370e72 0x5f61aa864105a2 0x20220ffc1830fdd 0x2f244508849065e)) (q (w 0x1fac3f1873f12fe 0x19041aa8dd90d5a 0x1102139c5d50433 0x36ac7fc42e385a2) (w 0x3eea186c46908be 0x6340014341801e 0x22aa1ddcb1306eb 0x6343e243c59d5a))) (q (q (w 0x242c4bb891a87af 0xf961c4818d113e 0x124c23e84850932 0x162c00180390742) (w 0x160c13681f08883 0x136a223c5f30d0a 0x227c495893316ca 0x3414223848d031a)) (q (w 0xc7c2c3863b001e 0x12641668e1d0736 0x18dc31984870b0a 0xb442498d710c5e) (w 0x11042c580030072 0x11042c3878c8883 0xe7c24c444193aa 0x111e2c284410012)))) (q (q (q (w 0x10544ec815d1889 0x7f407c828b09b6 0x246c495893306aa 0x14497889f1216) (w 0x161c001803905a2 0xfec0c6815d8b0a 0x162c0018485088e 0x11040048c89091a)) (q (w 0x2464444158b0a 0x11362c28441088f 0x1340a082451651 0x3e940ad80cd1856) (w 0x104c3a988030156 0x12641c4839f0812 0x7f426d8183108e 0x246c495893300e2))) (q (q (w 0x162c001889f1216 0x161c22080090026 0x113424284150b0a 0xa20ac003031a) (w 0x18cc64443bb8776 0x16142208009082a 0x118631b8566882b 0xe8422083c107c9)) (q (w 0xe42c5847d082a 0xf0622684990006 0xe7c204863b16d1 0x241e085850932) (w 0x2c74191814c87cb 0x21244898c290516 0x210c42688511072 0x60c1aa82d1000a)))))) (q (q (q (q (q (w 0x1cb4382897f01e2 0xd543f587e30e7e 0x373427d8cf481e3 0x3ba426d848d01e2) (w 0x161c01c85310006 0x5360c1800281e3 0x162c2c283e501e1 0x3c601f85890782)) (q (w 0x150a1f2c43119e9 0x136c00180390482 0x2d9449242418a62 0x90444e8415923a) (w 0x136c2c3858b0072 0xf9418f848d0a62 0x121408e82cd0682 0x124c6b88637090e))) (q (q (w 0x161c4ea80f10f1a 0x16241e08ee90b0a 0x1bac24940f1807e 0x3e1c24c42418782) (w 0xf0434a85850a82 0x323a1f2c3c10a3e 0x124c2438499023a 0xf04078824107ca)) (q (w 0x3c601f85890b0a 0x4762498d711c39 0x162c2c280f10e8a 0x383a078c589007e) (w 0x32a424a4241891e 0xf0618f863b0482 0xb221f2c63b18c1 0x1254220c6370c76)))) (q (q (q (w 0x121438643e587ca 0x13a42658272889b 0x136400a83bf016e 0x123429d853f09ca) (w 0x139c29884db0d2a 0x161c01c80030b16 0x60c0be885084e7 0x3e44ec8bab0a0e)) (q (w 0x18ec14e8e0e82fb 0x344131858b0166 0x1254017803302fa 0x20d43c680030072) (w 0x2a940f840b3883a 0xe416884410b06 0x2a9453b417d8c66 0x2cc0be843b07ca))) (q (q (w 0x113420a812305c6 0xf04139878d001e 0xe416888350196 0x161c2c58003024a) (w 0x14fc27484e509b2 0x136c34a848d0a76 0x2ce2c2853109ce 0x17542f982190919)) (q (w 0x14c426d80030072 0x350442841238b0a 0x11945d5855f1686 0x32c55d817d888a) (w 0x136c0018039091a 0xefc09185850a62 0x10d402a81788433 0x1fdc05b814904fa))))) (q (q (q (q (w 0x48c1df82191166 0x28742c140b78996 0xb3455281f104fa 0x1254437862d0c62) (w 0xe416886eb0d06 0x48e2c3858b0246 0x1234065817d0a91 0x162c00180390246)) (q (w 0x161429884db0b0e 0x162c26580b70a3a 0x13a427284d90b0e 0x2cc2c2883509ce) (w 0x2de00a8cd88167 0x161c2c288350166 0x246a059c4e509b2 0x2cc1dd4123831a))) (q (q (w 0x52601f858901e2 0x99a0bec18d1215 0x67c01a8241194e 0x20d405b863b0e8a) (w 0x161c350858b0b0a 0x2cc27a84e109e6 0x18dc2fc8cce83e3 0x1a840f884950c5e)) (q (w 0x20d405b819f0c76 0x138427985870b0a 0x2e20f8c0b309ea 0x18c443782cd02aa) (w 0x20d405b85f90c5e 0x138427985870b0a 0x18c443782cc8173 0x2acc2968683130e)))) (q (q (q (w 0x7c42f9819f0172 0x161c2c28835016e 0x2e2205cc4e109e6 0x57414585b1089e) (w 0x242c499892b09b6 0x1c54001818d113e 0x20d405b80b9091a 0x138427985870b0a)) (q (w 0x132c059814909ea 0x162401f858b01e2 0x3bfc26e80b68167 0x6405b40b989da) (w 0x56c04c847a816f 0x202a078c0091532 0x25e404a41499822 0xd0204ac5010746))) (q (q (w 0x12fc05b415b802a 0x1934346874d0cde 0x23ac2e683d482bb 0x7c634d8871135e) (w 0x25f4703812705b1 0x2b8437e86fb13f6 0x1d7a10cc0710542 0x381a120c6a90716)) (q (w 0x3e4431e42679402 0xc092803905a2 0x2da139c0b30572 0x12ea13ec4df09e2) (w 0xdd4139869b062e 0x2cc15c8003024a 0xb8e0c684da84e7 0x9cc18bc37509b5))))))) (q (q (q (q (q (q (w 0x19045c58dde8683 0xefe4bf8c288777 0x196073806504cd 0x13642728f93191d) (w 0x1e242c48711092a 0x1c540f743c1890a 0x1f741f141ef890a 0xaf438f87210f2a)) (q (w 0x1c413343d58656 0xf8e195874684cf 0x211c2c481ef00e9 0x5341ba85850782) (w 0x1bdc2c5889c829b 0x9cc2c389250166 0x5360a68313029a 0x7be001858902f9))) (q (q (w 0xdec240813d01ad 0x1ba454e81ab0326 0x14385870f01ea 0xb640e8897505a2) (w 0x35e15080f912fa 0x2cda07ac5851275 0x31bc23f8be70746 0x13143a182b10726)) (q (w 0x16dc07086af0d46 0x23046bf81ab0cc2 0x35c19282250c8a 0x25f43aa8ba5183a) (w 0x1b7c37189fb12fe 0xa8416880050dc2 0xd3c710413d80e2 0x1c1c1be41d192fa)))) (q (q (q (w 0x25604a84cd17ce 0x1abc25184c50eb9 0x135c1d4847f1726 0x19843a1877918de) (w 0x316c30282068563 0xac435183a903aa 0x230433085b7012a 0x7443e986fb0e9e)) (q (w 0xb4400283250c8a 0x38407c80710542 0x25609e888101ce 0x1d0435483a918dd) (w 0x1bec3a782071cfa 0xb4400280d70956 0x292410940d780e2 0x74614281a7174a))) (q (q (w 0x84e0728a011359 0x220407380e101ad 0x84c0e8813d012a 0x3d415080f900e2) (w 0x53400180390ad6 0x180c52840958166 0xcac6268de70776 0x228206bc64101f2)) (q (w 0x2562c280950b16 0x20e407ac1a10919 0x6340c180d7113e 0x53400180390166) (w 0x144405b413d8b16 0xa162b885450fe2 0x1f6c2f584d71859 0x30ec3c887950f66))))) (q (q (q (q (w 0x12ac3bd83e707d2 0xc940ea80e10d52 0x74403282670426 0x1c40d688650432) (w 0xb440028095027a 0xc0a680f90542 0x19605985ff0072 0x60c06b80f51085)) (q (w 0x53405980030072 0x1940f7858900ca 0x22a2032c273062e 0x25603285870b16) (w 0x35e1998ed50cbd 0x3d60328587129d 0x295467584071511 0x141c284825b12fe))) (q (q (w 0x379c4ec83bb0e4a 0xb44002832b189a 0xd0407a864101f2 0xc059814d00ca) (w 0x3d6246856b0072 0x152c375840902e9 0x13a411f84990926 0x214407a85890d2a)) (q (w 0x53407c83410426 0xc05980390542 0x25403880a300ca 0xc03285870b0a) (w 0xc2c389148007 0x210a001c58900ca 0x208201cc1830342 0x1a542cc80390636)))) (q (q (q (w 0x196014864a8073 0x312c2ad84cf09aa 0x27a42a78bc919ae 0x24444708593121a) (w 0x1e7c3f1897f0f22 0x24643208b250fca 0xc48789150072 0xbfc01f409589f6)) (q (w 0x133c21280648167 0x2f2460b8c4b0ab6 0x238448689e90a9e 0xfec2c989151222) (w 0x242428785151e7a 0x25fc3cf87b7012a 0x1f8c3f287e70f22 0x24644218641164a))) (q (q (w 0xe4001890f122a 0x2684614406589f6 0x19207ac8f7012b 0xafa032c16b0b32) (w 0xcbc1508a89029e 0x5362cc8914827b 0x164c3f183bf1219 0xc487891911ee)) (q (w 0x5ac2cc84fb0072 0x27a47864175829a 0x164c56587e3121a 0x243c48c88cd11ee) (w 0x13ec01c80030b32 0x5d4195803f063e 0x343a0bac14d02d6 0x746304860d07fe)))))) (q (q (q (q (q (w 0x8ac0568211167d 0x3be470e83851816 0x13a4249823f023a 0x1ffc056c2ff11de) (w 0x67c379818b007e 0xc487817500ca 0x5ac01c85991232 0x1bcc60d4065829a)) (q (w 0x243c48c80651042 0x5ac0a681750b32 0x2422032c0390006 0x1fac3968de70a32) (w 0x208401f83550cfe 0xbe418182ff119a 0x245448c85d717b2 0x13ec01c8003121e))) (q (q (w 0x1962cb859900ca 0x243c37985971229 0x233417f803f0006 0x53601c891905f2) (w 0x302c0bac18b0ffd 0x1a6c273835b0a82 0x194298814d09b6 0x5360c1884280cb)) (q (w 0x21b40c587ff015a 0x1c8415d87f2815b 0x6cc11a82810e5e 0xebc24e87dd0fb2) (w 0x3d45b682c507f2 0x24342a78e630332 0x175c48888e10b26 0xcac3208003121e)))) (q (q (q (w 0x7be46c88cc83ab 0xfc0ea86f31212 0x2454001890f015a 0x1945ec816b0b2e) (w 0x77a032c0391232 0xa04143899f0ed2 0x27841fc80470fa6 0x1bcc195819919d6)) (q (w 0x24344f486410bae 0x165c2c98e47122a 0x19441083031836 0xc488890f1232) (w 0xe62cc803903ee 0x2752032c54f1a2d 0xebc79440ad89d2 0x1f4c22883b083ab))) (q (q (w 0x175c2d88af71356 0x2fa109c6410a9e 0x84c268853310ba 0x19042a788f70536) (w 0x2d4205fc5d70b62 0x84e14385b50362 0x2b4a10cc1d713e9 0x227c34a8d5519e6)) (q (w 0xd3c05d42358bfe 0x99e27a8d828177 0x2c414e80b902c1 0xbc13180d1015e) (w 0x137c24942738132 0xac60868816853b 0xc9a15dcf930921 0x14440d742ff87de))))) (q (q (q (q (w 0x16dc2f343138006 0xc7c0ae43178b62 0x13cc62c431b857e 0x2fc4d08bc8864f) (w 0xd067c98c58817f 0x10e452d435b84fa 0x3d521bac52712e6 0xb2401f437b8a5a)) (q (w 0xdf62968e828593 0x4b21c2c52d1dc9 0x2b4a033c06701ce 0xe8e2a4854b0a36) (w 0x2b4c75185110a89 0xe8e51183a308c6 0x24a06dc3b301b5 0x1d8a067c0cf19ca))) (q (q (w 0x15fa1d4cac915c6 0xc45143b18d2a 0xece45688a90bae 0xfa1dfc52b179d) (w 0x160444a43c1945e 0x386a1f2c0ef01f2 0x340403b43e78d26 0x13cc19687d713aa)) (q (w 0x6240c788390fea 0xfb442c818d102e 0x36c75143e987de 0x165435043ef8b8a) (w 0x1096566803e882b 0xfbc39980770429 0x6343fa8817021a 0xfbe0018859031e)))) (q (q (q (w 0x10d61fa85210af5 0x10ee01f86930afd 0x22521f7c3e907dd 0x34046a4881713b2) (w 0x110627d889d115a 0x2252157c2af007d 0x14b42d688ad1e26 0x256440b444d8656)) (q (w 0x118e0c7818d0fea 0x6343fa8afd102d 0x10fc2268763031e 0x1104099444d8862) (w 0x205c29689d715fa 0x11340c7818d0fea 0x13e421f843108c6 0x22ac26584bf1d46))) (q (q (w 0xfbc44e83e90a62 0x34cc15b8138889b 0x21640c6881713ae 0x159469b42b7807e) (w 0x124c24c863708c7 0xfc4eb8673023a 0x4742318e1c88d3 0x118e24986370932)) (q (w 0x1da246c2fb1191 0x1fd429682630882 0x10c40c68817031e 0x121c2448ea3087e) (w 0x216422684990926 0x98e1f783e91156 0x31a218c23f1d45 0xcc32a443f95fe)))))))) (q (q (q (q (q (q (q (w 0x1d8c1d48ea316f2 0x93c4ac8499047e 0xadc3fa88170572 0x134c41c818f031a) (w 0x22ac13183e90996 0x2de4019843e8883 0x12641d482b90ec6 0x98c4ac82b7049e)) (q (w 0x63440b81891072 0x31a15bc18f0fea 0x55412281791a52 0x199c4504155813a) (w 0x22a43458e4f0c7e 0x1114219827b0486 0x2bf40b280c7191a 0x4fc3b18bd70102))) (q (q (w 0x88c04e815502b2 0xadc0c4883912b2 0x3c4c45682630162 0x225445584410656) (w 0x1fd40c688170aba 0x5561f7889d031e 0xe243ec8a591c89 0x3f9424a86611136)) (q (w 0x2bf4317863f088a 0xe141188d010bf2 0x22b40aa8ea5168a 0x228c42c832b1e26) (w 0x225405883f50882 0x22ac1f7889d04c6 0x205c2ae81891072 0xc0c787f5031a)))) (q (q (q (w 0x4cc68e8d0082ab 0x63c3fa815513ae 0x20e4218818d102e 0x368a0aac3e90312) (w 0x2ac54c41598d26 0x3c040bd817f05a6 0x9161b384c88487 0xfa131c33f007d)) (q (w 0x6e401f41c18382 0x9ee180803e8373 0xfa15bc2c7007d 0x259401f42c78596) (w 0xc064b3803e8597 0xfa17ac2f5007d 0xb3c01f42cd859a 0xcfe4b4803e859f))) (q (q (w 0xfa0dec1bd007d 0xbcc01f42f185e2 0xaae155803e85e7 0xfa1a3c2b9068d) (w 0xce401f42ad855a 0x70e0e1803e8673 0xc120e2c1c5007d 0xd0c01f43058572)) (q (w 0xe16565803e8687 0xfa1d4ccb1007d 0x2acc01f43e993fe 0x10c6554803e87eb) (w 0xfa219cb7f007d 0x2b1401f443f97aa 0x1136380803e8883 0xfa19dc33b007d))))) (q (q (q (q (w 0x2e5401f448f9736 0x1276601803e8923 0xfa251c81f007d 0x154401f44a5999e) (w 0x36606c803e8957 0xfa14cc299007d 0x384c01f44bb90b6 0x131670c803e897f)) (q (w 0xfa18ec31d007d 0x37fc01f44d39de6 0x13767ba803e89af 0xfa1b0c2b906c1) (w 0x158c01f44e398c6 0x13e66fc803e89db 0xd22282c671007d 0x383c01f42b98572))) (q (q (w 0x142e4f8803e8693 0xfa29fcab9007d 0x1acc01f45419202 0x155e653803e8aa3) (w 0xfa2aece1d007d 0x396401f455f9a12 0x102e205803e8ac7 0xfa061c0c3007d)) (q (w 0x118401f40eb81d6 0x47608e803e88c3 0xfa1d8c3b1007d 0x118c01f43e587ca) (w 0x118e0d382c2807f 0x159608d81150f59 0x159e27084f3016d 0xa8416c8c7d01b9)))) (q (q (q (w 0x15a62c8890881bb 0x2b3a2b5cfb90df5 0xd6406e457981ce 0x71c0d581a714e2) (w 0x1c6438f897d0d4a 0x246c6a6843c81bb 0x15540c18845031a 0x71e37989270bfe)) (q (w 0xb445ec85930609 0x24743798927024a 0x246c34d891b038e 0x1eb20e3c6f3124e) (w 0x117c677443d9696 0x3ac02183f488bf 0xccc0d882c481d7 0x27ec4bf848a8af7))) (q (q (w 0x136418480188917 0x1e32184c71109ca 0x121424a83970632 0x3f2a184c5950612) (w 0xc6638f8d950f2a 0x33a1cbc5170c1d 0x69c11c40cf88ee 0x6461aa81908473)) (q (w 0x1a6c34f86f71249 0x16060eb8c128aff 0x16044678b730405 0xc48f4583913a) (w 0x9ec21945838b06 0x58427789270656 0xb1a015c02b063e 0x2a0c522827b053e)))))) (q (q (q (q (q (w 0xec419587cc8867 0x25fc4be84331252 0x75c10386fd0df6 0xad44938b73119e) (w 0x174001891f0512 0x21c5c88801113a 0x2c48d802d005e 0x3adc58588008763)) (q (w 0x161e18181388b0b 0xcac42285e5124d 0x3edc2c4c31f0652 0x15fc2f78d950b5e) (w 0x4e417d827b119e 0x227400e8003123e 0xad448e458b8b0e 0xa8438d45a58b16))) (q (q (w 0xe740d287cc8b7f 0x1c944fd897f14ce 0x75c2c5891d0b7e 0xc48f8587113a) (w 0x17062d28927065e 0x28fa2eec27b0271 0x20022efcdcd178a 0x11944848aaf00de)) (q (w 0x3c5c5098591018a 0x18ec2ef89290b1a 0x211435287eb0272 0x16fc2e087290e5a) (w 0x247c46781d70542 0xcac2c3889d0006 0x249c2c5891d0bba 0x24a2062cf4d0b4a)))) (q (q (q (w 0x1bec4be8cff0866 0xb402e8289040e 0x75c0058b911002 0x21c44e8bc7119e) (w 0x2e001891f018a 0x299c01583291089 0x9ec4678d7d1b2a 0x227448e800b05f6)) (q (w 0x7406280870762 0x2e2988003123e 0x8e102802310ad 0x1c7c6ca86a50f2a) (w 0x17bc2d785891f6e 0x386c467402b83ae 0x22746be857f0056 0xae48e8003123e))) (q (q (w 0x37cc493832b0b09 0x165c49283030072 0x1bcc7958928818b 0xc48f8597124a) (w 0xc0c72380c5119e 0x10ba015c91d0056 0xae01580c590e2 0xaac1a68e7b19d5)) (q (w 0x2e7c0e782eb05da 0x16c42eb86411cc6 0x25604a8e308763 0x105c3118bd31545) (w 0x175c219c355085f 0x163467f89251252 0x247c70d88cf03ae 0x1e84551457f8006))))) (q (q (q (q (w 0x2a0c2eb8729082e 0x139c0f8458586aa 0x163449285851252 0xc48f889d03ae) (w 0x1194048813083e3 0x284c50f8c7712de 0x16440d089a30a3e 0x2c494858d0626)) (q (w 0x28fc5e28a5c8b0f 0xcac2c383550c82 0x9ec15081f1124e 0x386c46781d70afe) (w 0x7c644e8003123e 0x105e0eb8355082d 0x10f22bfc32b0751 0xd3417482ed0566))) (q (q (w 0x2d6c17d857f0d76 0xa2c2eb8417119e 0x249c49489250c82 0x7c434d86950d3e) (w 0x2c001891f113a 0x2e01585930056 0x3b02015c4891911 0x3adc40040bb8176)) (q (w 0xc0c005891b031e 0xbb634c814483e3 0xc6a21ec5951211 0x8413b837d1a4e) (w 0x2abc1a680ef034e 0x1c8453882d90402 0xeac3de872d0e0a 0x24742b48d111be2)))) (q (q (q (w 0x246c472892107ba 0xc48f81d70016 0x19345b988cf0542 0x2274492828b1252) (w 0x1b2c306402183e2 0x15a44048453063e 0x25f448e87b70e6e 0xd347168f410e52)) (q (w 0xa2c01085d515aa 0x246c001891f124a 0x233c0f8889d0016 0x24a4346864d16e6) (w 0x153c18c89ba8043 0x8421e858d123a 0x247c494864d0d1a 0x233c0f8889d0006))) (q (q (w 0x9c11b402196e6 0x9e1508e0710ae 0x1e84013858d1239 0x24944fd87910d4a) (w 0x2a0c2c287250e52 0x2dcc46781d70042 0x7c444e8003123e 0x8de1a782588043)) (q (w 0x1c644be8a0714e2 0x75c2f78fb70b7a 0x1bdc49283e7119e 0x2274001891f123a) (w 0x249c2c189290656 0x7c4005891b0042 0x86218cc58d05b3 0x1c9437e8aaf03f6))))))) (q (q (q (q (q (q (w 0x247c0f8889d03ae 0x2a5a18dc9250006 0x75c0fd8d270756 0x4c20fdc28b003e) (w 0x1a94557805d1346 0x1f341ce81fb0e52 0x35fc5338ba5034a 0x242418d89fb12fe)) (q (w 0x246c47289210b22 0x84493832b0016 0xc48f81d705b2 0x227418c89250542) (w 0x2dcc467400b83e2 0x2baa005c0c50016 0x3b43f94021855e 0xafc0d381ab0c4e))) (q (q (w 0x9fc76640c58586 0x1224243815a83e3 0x12e02582ee82b7 0xcc202bc05700b1) (w 0x15dc39081d903a6 0x1adc330879d0fba 0x16619a85d70c82 0x198c330860116a5)) (q (w 0x281c58f84a083f7 0x14042ec83ad12ea 0xb6617a84ec84ff 0x150a18cca231d45) (w 0x68c18c431b888a 0xcc60ad84928633 0xb321bec4990812 0x33120e0c2630382)))) (q (q (q (w 0xdd41ad43ab89e6 0x1c4427480ca87bb 0x12bc15883ef113e 0xfbc44f8519090a) (w 0x26343ee8afa8197 0x205a158c6410e42 0x198407c84cb08d2 0x226c441862705ae)) (q (w 0x1cb44bf879f0b22 0x1fac3f187e51142 0x1ebc3798dd9012a 0x19d4065889d112a) (w 0xc45185d70c82 0x18241298d4887cf 0x38f405884651e02 0x19ec7f787f5069a))) (q (q (w 0x1edc0c38c330ed2 0x1f4c3ed873f133e 0x198420e88390fba 0x225c2658ad309d2) (w 0x175c32080cb113a 0x181a129c0031146 0x197c3ed87b70636 0x3fbc28483571c7a)) (q (w 0x225c59287690cf6 0x175c32080cb113a 0xf9c12980031146 0x18541be85428637) (w 0x164444d8d870fea 0x25fc3db8c291142 0x94c18d87e30fce 0xc45185d707ce))))) (q (q (q (q (w 0xc6e34f854484a7 0x1a7c18d8b6115a5 0x38fa129c2531152 0x226c1f288950f5e) (w 0xc3440b82f50766 0xc6c01f854308fa 0x13a44ea849308d2 0x94c1e2832b047e)) (q (w 0xc45188590cea 0xfe32c80cb113a 0x94e01f85391159 0x152423281870fe9) (w 0x68441c825315a6 0xfe01f88ad0d2a 0xfc0b5869b1405 0xfc0c4889e807f))) (q (q (w 0x16542c681fc84a7 0x226a18dc8a9061b 0x1a344568b571fbe 0xc45188591a0a) (w 0x20e418688a909ea 0xfc44f815504a6 0x205a186c0cb113a 0x228c44a830d17ba)) (q (w 0x22b4065889d0006 0x94c41c84f503c2 0x216401f889f02aa 0x13d42ff8d04861b) (w 0x227c0aa82531072 0x32c44e831b007e 0xdf601f889f02aa 0x3f94360809d1f49)))) (q (q (q (w 0x35240c787f500f6 0x226c2b782671f3a 0xdf434c88a916ae 0x227400188a3061a) (w 0x13d40f088ad0196 0x227c0aa82531072 0x346201fc859007e 0x1a6c47142538312)) (q (w 0xdf62c885ff061b 0x2f7440b8fdf2009 0x227400188a310b2 0xdf444f88950196) (w 0xf1625d8f6486fb 0xf9601f84f106f5 0xdf4456868d1a0a 0x94c682437d8bfe))) (q (q (w 0x3afc1b18a4c84a7 0x15bc3fa8d4900f6 0x40140c784f504ce 0x1a34065853110b2) (w 0x94e2ff837d04a6 0x1644129830d113d 0x95c44f42538bfe 0x226c2ff88ad16ae)) (q (w 0x228c065889d04a6 0x17341bd430d8006 0xfc18683e5135e 0x32c44e825303fa) (w 0x94e065889d0636 0x35fc15e813d03d9 0x774390897f0ee2 0x29743f587e30fca)))))) (q (q (q (q (q (w 0x22b43d7864112d6 0xfc27d80cb113a 0x22ac19580031146 0x4f644a82a104a6) (w 0xe8c45482350b35 0x49470d8145027a 0x94c0aa889f0006 0x13ec4ec88ac827b)) (q (w 0x32c44e8895007e 0x94c455813d102e 0x55444f803f0a3e 0x147c01f413d84a6) (w 0x7761298155113e 0x3d4454851d0631 0x13e419581dd115a 0xc45188a1027a))) (q (q (w 0x227c455803f09f6 0x163407ac25302aa 0x164472b889a827b 0x175c3f287710f3e) (w 0x228c09e88a911ee 0x13ec065889d0006 0x3d412988ab007e 0x227c01f851f115a)) (q (w 0x2fc207ac25302aa 0x1e44454853b1612 0x1a7c1d98cc30fc6 0x227c07a8695115a) (w 0x22ac01f84fb02aa 0x4f600188a304a6 0x22842c8842d1135 0x1a7c45688a9027a)))) (q (q (q (w 0x55444f80f50d2a 0x227401f84fb04a6 0xfe00188a30196 0xe12023c04703bd) (w 0xcec11880cb8386 0x181a07ac2f5091e 0xc213413d8892 0x70e12e85aa82ab)) (q (w 0x31da0eec51d1ed5 0x340c4ca84111486 0xc34d859b0d72 0x13041e584e703fa) (w 0x175c547842c83db 0x66c60b423581f2 0x281c4cf8f6c8337 0x2b6433042538bae))) (q (q (w 0x3145f58d72857b 0x189c15182a50356 0x12ba062c2bf0586 0x33fc28b82df130e) (w 0x6fc65d430d8d2a 0xc67f830d05be 0x1fb45db8f20837f 0x4a437642df905e)) (q (w 0x105c37d8aa3155e 0x247c49285d704a6 0xd5400588230006 0x7b4484412983ee) (w 0x208c091858d0b2a 0x2c10141ed8016 0x13fc64585648407 0x88c43885470d82))))) (q (q (q (q (w 0x24a129c363015e 0x334139820b0096 0x11bc706841b0192 0x144c05b85cd013e) (w 0x173c057836304a6 0x7b400188710b22 0x60c42284ef03ba 0x2c411818b1002)) (q (w 0x12e101891b0d36 0x12c17f8571016d 0x200442284ef03ba 0x246c34d818b0306) (w 0x7b400588230406 0x21c428f81e08097 0x247c0eb81291252 0x233c01f81ed0006))) (q (q (w 0x246a025c4e70096 0x12e02580938406 0x57405b84f7068d 0x36fc26482230456) (w 0x193400185fb1e72 0x2cc409140cd8d1a 0x1a34326800b1046 0x77617c8bd882bb)) (q (w 0x21c41b484e71b85 0x48c326815d0d1a 0x246a091c00b1046 0x208c5ec84d715b6) (w 0x57602580b30016 0x233a105cd5b0cf5 0x80c48d81c703ba 0x24a4025800b1046)))) (q (q (q (w 0x247c0f689250246 0x38d2025c15d0006 0x18dc164412388ae 0x71e15782c682bb) (w 0x303a0a4cac70291 0x57425841dd9926 0x13e0888135009e 0x2c8c14c8d390639)) (q (w 0x57631882c88223 0x1e320f6c593007d 0x80e6998139005a 0x242c401828d1a19) (w 0x8ae4998937125a 0xfa129c5911255 0x75c54a407d80fa 0xc083873284e7))) (q (q (w 0xa3658d866a820f 0x234217fcb5711a9 0x25fc15e430d96e6 0xe4432803e857b) (w 0x2344507892a8633 0x6b47d98e288637 0xcac0dc84be8677 0x148c6fd4347863e)) (q (w 0xa741dc437b8a52 0x38c214ec48502d2 0x267c4608afb0386 0x1ecc3d8897f140e) (w 0x33dc30384d1099a 0x114c32085b10a9e 0x134467b41c38bae 0x945f4437d8b6e))))))))) (q (q (q (q (q (q (q (q (w 0xb9c0f283f48747 0xece17882ab1d0e 0xc7404c802d1a89 0x45421884410f86) (w 0xbd4255842505ce 0x31a016c3670556 0xee613280c78946 0xf9629681cd1ad9)) (q (w 0x10fc3f6802d1ec9 0x3542016c26f031e 0xf9e15582c9154a 0x10fc016853f1049) (w 0xfbe1b38424805b 0x7d424880af018d 0x46c15582e11abe 0xb9a063cecf0132))) (q (q (w 0xd9c15580c705ea 0xbc41d9833e818f 0x200c7678367018e 0x60c1f7853f108e) (w 0xc016818b031a 0x31e7b28c08805b 0x302a170c2f3178d 0x1347d242f388ea)) (q (w 0x1fb40c68802809b 0x62c0c78824867f 0xc3c05783b88767 0x26476182e7094a) (w 0x1f0c1dcc4910596 0x3b3a1f7c2ab04de 0xfbc0c688750772 0xcfc1d4811b022a)))) (q (q (q (w 0xee617082ab0766 0x11bc23a80b901e1 0x2646728c5708ca 0x165406740b9815e) (w 0x79413280b90f1a 0xb9c05781150236 0x129205cc2ab06c6 0xb8405c8edd0556)) (q (w 0x2ed441040b98772 0x20bc37d8595140e 0xa240e78b490402 0x694413803f05ce) (w 0x5ac248830f1d86 0x13743e184410862 0x47c08d81151046 0x20cc3f680031052))) (q (q (w 0xb8401682ab04de 0x33e05c83b90296 0x73c4f08dc91015 0x5ac761831f05ce) (w 0xfa416582c9100a 0x1f24403800d0922 0x203c08d81150006 0xaac05c80cf0316)) (q (w 0x2e61d483b9005a 0x20a4417832f1a85 0x32a067c8331022 0xec46a18849063e) (w 0x60c42a884b10a2 0xfc34f816b019e 0xbac0f3863d17b2 0x31c016834d1d86))))) (q (q (q (q (w 0x46c1558b8d0026 0x46c21282e10172 0x33e22683e68197 0xc3c00182ab17b2) (w 0x31c1d481150f86 0x3c617080b90196 0x7d2067c2ab019d 0x45615582eb091e)) (q (w 0x2122067c003019d 0xe9c42881990b26 0x5ac06780390b2e 0xc425884517b2) (w 0x21244f088508073 0x164c2cb81cf068e 0x150408a805302d6 0x212c01c811f17b2))) (q (q (w 0x3c40c1883710aa 0x2e406380cb0006 0xb617a82e1005a 0x2da01cc54d1665) (w 0x7f2029c5210a4e 0x1dc3dc839d1d76 0x3f7c4fb89d50932 0x36f44ac8861119e)) (q (w 0xfb41e385c6816f 0x16341cf822f090a 0xffc59b40b98006 0x3f54001887c8197) (w 0x16541c0803f0ece 0x1e32067c78d0f5a 0x196405c40f18b1a 0x2e63c683090702)))) (q (q (q (w 0x2e4446869d1445 0x1e3418480f1073e 0x165c06740b98702 0x2e41c0878d04de) (w 0x19dc3a840cf8f72 0x13e401f8ffb033a 0x1a7c2cb826f0f82 0x1d941c480cf0006)) (q (w 0xe643b383150efe 0xe0405c87ad072a 0x16543c640b98f1a 0xf5c07880b9073e) (w 0x117a05cc38104de 0x1a5418940cf88e6 0x45629489fc81e3 0xdea0cec11f0ac9))) (q (q (w 0xecc19f41fd8a32 0x8be0018e3a8403 0x157a170c0030bf5 0xc5d1412f825e) (w 0xc4e17d86dc861f 0x138a18ac59f0b4d 0x178c0ed432f8656 0xcfe2cf8c7083b7)) (q (w 0x122a061c0170185 0x190461943478656 0x64e0d5819286f7 0xfa1c0c2a11411) (w 0x165c01f43038606 0xa5e14b803e872b 0xfa0ddc1bb007d 0x166401f41b98372)))))) (q (q (q (q (q (w 0xbe617c803e8763 0xfa149c293007d 0x23c01f408b8116 0x21e043803e811f) (w 0xfa041c083007d 0x6f401f407980f2 0xbde17b803e837b 0xfa178c2f1007d)) (q (w 0x79401f420f841e 0x846108803e83cb 0xfa0f3c1e7007d 0x85c01f40b38166) (w 0x7ce0fb81f2807f 0x7220fac1f703e9 0x7dc2cd41c983ee 0x2460fb8090842f))) (q (q (w 0x388a0fbc1f70609 0x9bc30e43058d7a 0x6c3e1426f824a 0x6e05c8dd304de) (w 0x6c3e2826f10cd 0xa5c04180d08037 0x79c00d40b98136 0x70631881c084df)) (q (w 0x3a940b282630141 0x155c2fc831c8143 0x17844d941658596 0x1fa43d180de84c7) (w 0x83c315801a8597 0x83e17b808700fa 0x6400a800f0035 0x764014846c801f)))) (q (q (q (w 0x1bfc3ad8b1d0412 0x3fec03883a70ee2 0x176409e401594b2 0x4f61498cc88033) (w 0x6d21d9c55d092d 0x89415f8025804a 0x1bbc36883250546 0x2cbc6dd86d4836b)) (q (w 0xd540b643b9890a 0x38415282c0878f 0x7360e68d828583 0xf5e518823f1bf5) (w 0xf9e08481030035 0xc31e82170605 0xfb61ca893287d3 0x24ac2a781671a2e))) (q (q (w 0x47c1c188d1073a 0x132c5888389022e 0x21d42958c7b0e22 0x12140018825125a) (w 0x200a1c1c9bf01de 0xb3418e83110086 0x24cc31881c11082 0x28437c81590d16)) (q (w 0x24b443a85551912 0xe2432c89bf1216 0x25cc21c85271622 0xe0c24984f31bf6) (w 0x10e0018435090a 0x24ac1ce81170035 0xef458889bf0086 0x124c2798dfb12e6))))) (q (q (q (q (w 0x10e2428003086a 0x136c34684f51a09 0x165449940a18b2a 0xc7c2b0831a822f) (w 0xbec181827b0932 0x397c27a89b9135e 0xc46001892d09b6 0x1d7c3898b590701)) (q (w 0x198c32185b70637 0x64a18ec32b0cc2 0x75c1864193869e 0x1bf409c805d040e) (w 0xe0e1458003125a 0x1f34081839d0035 0x299c6998133034a 0xe0c4fd897f061a))) (q (q (w 0x157c04843838656 0x2460a88d330272 0xc7c19786370691 0x13cc1cc8498865f) (w 0x1224246801a8693 0x72c0d743bd8c6e 0x6c244810318d6 0x1240c041cb8006)) (q (w 0x18e431d8361026a 0x31ac32984c7035e 0x12608480110006 0x72c0248dd502b5) (w 0x64c10c40498cb2 0x1a9416a82a919c2 0xa8438c871f12fa 0xe74024410983ae)))) (q (q (q (w 0x1f342a6839916d6 0x58c3d287dd181e 0x2e9407480e3034a 0xe9c0848d7f14ce) (w 0x242c4998d8d1236 0xca449785910b1a 0x24b418682a1108e 0x89c71640498006)) (q (w 0x292c49580cd069a 0x24b40eb83291266 0xf720c0c2a10006 0x38946074193890a) (w 0x1c643908a070fba 0x189c624868a835f 0x281c7468c0f0baa 0x48a0e5c1d712fa))) (q (q (w 0x5441da88030f66 0x4e2113c9330b62 0x1ecc47988030116 0x6f42b142a9876a) (w 0x59e07c816685ab 0xc9a1b0c39d1621 0x26b442381fd0732 0x77471643278542)) (q (w 0xe7637d82068733 0xf762b183bd10dd 0x19a424943ef898a 0x2cd46b3801a87ff) (w 0x104637c84308813 0xe8427d8f1d182d 0x274a213cb2f1472 0xedc16e819b02b6))))))) (q (q (q (q (q (q (w 0x2ac7368a4f0742 0xc7c33c42dd88d6 0x1bf437d8fb1133e 0x33440fb83948873) (w 0x16342428446887b 0x111e2428d24887f 0x7d2226c02f1621 0x1eac136c2e904da)) (q (w 0xe72174c2b30232 0x9b4175439d95f2 0x2243e281050566 0x9b617d800300fe) (w 0x21c3e28105041d 0xc0c09b410580fa 0xaa2082c10b020a 0xcbc113410b8656))) (q (q (w 0x242c1818e5f0216 0x29846ec410b8bfe 0x1e8c3d08a7d0fce 0xe9c49b88830bae) (w 0x242c08288d10216 0x3bc001892d0a9e 0x7b4495410587da 0xc0c09981050217)) (q (w 0x2714159826e820b 0x2d400d420f938e 0x5ec0bf813f0282 0x4161d88104816b) (w 0x4de09b8af1169d 0x16c458781a5038d 0x24d4499892b1aea 0x24b447a85950b22)))) (q (q (q (w 0xabc06c41418006 0x2d3c12985551c82 0x6c1448141126e 0x23404488d11006) (w 0x24b409b807f04da 0x94a03fc1050006 0x1e4435287a1004e 0x2914392872913f6)) (q (w 0x23440eb827b0542 0x24b4082807f05f6 0x35d408b40278006 0x26ec08489328113) (w 0x24d4326868d0b2a 0x24dc2c8892b0112 0xbec13d88d1004e 0xc496892f00fe))) (q (q (w 0x1c145404027820a 0x3f24507836d0f4a 0x1fe1d381d71442 0xc70d8693042d) (w 0x9c485807f11a2 0xc4968555020a 0x22421d82168113 0x9c08280030aaa)) (q (w 0x9c13d80908113 0x224495858d020a 0x4141c18e5e8123 0x224495858d1266) (w 0x299c0a583a281b3 0x49419583d10092 0xc440c088468093 0x92407e8049126a))))) (q (q (q (q (w 0x24cc04882a10212 0x242c1d3892f0b1a 0x24ac001892d004e 0x1982024c1050112) (w 0x3641f740919676 0x24ac02488d105f6 0x1002024c0270112 0x3cbc124408990ea)) (q (w 0xd5461e813301de 0x9ec04488d103ae 0x9c48583a7020a 0x12449b8003125a) (w 0x24ac2c689328113 0x24b40eb807f0b0a 0x24dc044830d0006 0x414013890b0092))) (q (q (w 0x2261fe845c804f 0x170a06cc5d70561 0x175c5d4860b089e 0x4de1928f88820b) (w 0x16dc112852507d5 0x71c00d41419c7a 0x5ee03e80870422 0xa0c63a8e970459)) (q (w 0x3b3c76183008303 0x10c443a81bd0372 0x7947df84968423 0x30dc17084f10736) (w 0x7961ca868d06ce 0x22142158a611cc1 0x1ec43f38f830ed2 0x1e8c50387a114fa)))) (q (q (q (w 0x175c1d38f070426 0x24dc085842d0a12 0x24bc474801d03ca 0xc4968027104a) (w 0xec448583951266 0x3b3c107410b8422 0x1e466a41e58216 0x1b0400d8297013a)) (q (w 0x3b3c40180c70b5a 0x24dc21684fb0316 0x24cc485810b03ca 0x209443a83950762) (w 0x42e001892d004e 0x7961ab85e31795 0x6a085c2f90215 0x75c2c241cd839a))) (q (q (w 0x330c12e8cfa8423 0x153c59c867b1366 0x6c42ad42278c82 0x16f459581b18b7a) (w 0x30e429e422d8666 0x2d9c007425d8a2e 0x347a136c6570346 0x2584314847f0af2)) (q (w 0x68c28e800e84df 0x33a158ca230553 0x33e2a4854509b2 0x33c28d8511001d) (w 0x21c00d40cf96aa 0x17ac488407d80fa 0x79c0908540810f 0x9c48d412185e2)))))) (q (q (q (q (q (w 0x91c67684ac8567 0x91e34386890c5e 0xb860c6802d1035 0xc2a175c1cf171d) (w 0x1b4409d8645054e 0x4ee14887170dce 0x5c00680130035 0xd3404b9000801b)) (q (w 0x134432d8d3c8027 0xc541a34017899a 0x190c0e84097826e 0x2ec2d88b6d1d4e) (w 0x24205dc34f0656 0x2092048c97f140e 0x40c03e41d18566 0xab415b42918272))) (q (q (w 0x27414b80d0854f 0x18bc1d081ca856f 0x7d20e5c4af0966 0x15c34582ef04e2) (w 0xd3413b42718c6e 0x2ecc16642779012 0x346c13884b285e3 0x392c3fe41138226)) (q (w 0xa845d240018002 0xc061928c3084e3 0x7e2185c32b14a5 0x13c03541f98656) (w 0x2a2a027c7110cd2 0x67c0b48053053a 0x1e4041878c80d7 0xa7675587f2833f)))) (q (q (q (w 0x12d2186c4df001d 0x230202accf100aa 0x1f5a10ec21d067e 0x5c0624311890a) (w 0x5e09b8453017a 0x1fe209bc467001d 0xc5205bc8dd016e 0x2d2192cba510c6)) (q (w 0x3404c809d1d4a 0x1e40f38e6c813b 0x6b46db8856816b 0x18bc02a8f6083cf) (w 0x47c0ac86871a7e 0x156349800306ce 0x2e120a0c1d90281 0x20bc410828b08a6))) (q (q (w 0xdb62948dca865f 0x212a1c1c2fb14ad 0x2fac10643eb8312 0x175c14586d70426) (w 0xff6001821687db 0x1520f9c26503e5 0x10dc6b340558a56 0x85c50281f706b6)) (q (w 0x24aa132c0030c7a 0x9b21adc69b06da 0x44174436d8d3e 0x112471e40118006) (w 0xba62eb8b01142a 0x1006232846f001d 0x10ae42882111079 0x6a136c69d04d9))))) (q (q (q (q (w 0x75c06e407980f2 0x10de1498ebc81bb 0x209a105c5d70415 0xccc23141c38386) (w 0x143c28a83408667 0x115e0f684588683 0x35fa0dbcefb036d 0x1384007445d9456)) (q (w 0x32dc0e6445f89e6 0x73624285ad18f2 0xfd2118c00d0461 0x341f943f5801a) (w 0x118e00684a487e7 0xa62232c00d1b59 0x347614299801a 0x11b600684d288d3))) (q (q (w 0x1b02237c00d0ca1 0x347964473801a 0x12260068fde890f 0xb62245c00d1a45) (w 0x3475242d9801a 0x123e00688ea891b 0x1da1c3c00d070d 0x341df4077801a)) (q (w 0x12860068b18877f 0x27ca075c00d01d5 0x340f044a3801a 0x3d600680f483c3) (w 0x1022088c00d0221 0x340b24409801a 0x5960b8800e801b 0x36ec5f0827d0575)))) (q (q (q (w 0xdd413e4171890a 0x18bc089428d851a 0x44e2958367133a 0x70a15dc11f088d) (w 0x20cc363883103da 0x87c4158829105e 0xa320e1c003031a 0x7b4146c64d090a)) (q (w 0x1f0a1bac1c30d1a 0x14ac0b98aa706c2 0x70e0c681c3094b 0x1214032ce1700c9) (w 0xdd441881c3104e 0x325c0c68829105e 0x4541f941c38006 0x64e3468192822b))) (q (q (w 0x47c0b84375886a 0xc41482111036 0xdd44194171905e 0xc10b800302e2) (w 0x325435d4171831a 0x16e4145832b065e 0x87c419837d19ee 0x114c00188291056)) (q (w 0x6340b88831105e 0x209a197c18d094a 0x5c4418832f1aea 0x325c0e1818d105e) (w 0x109c1a683b882e3 0x260a0e1c11f0006 0x5c4308432f883a 0x10d40c9821682e3)))))))) (q (q (q (q (q (q (w 0x3bc3768c1686eb 0xd5439384270742 0x70a1bec5d7090a 0x24dc1be88d105f2) (w 0x7b422c892b125a 0x70e22b89330006 0x10d434681930519 0x64e0b880030386)) (q (w 0x117415e81271ded 0xcac150864106aa 0xe944c18ea68387 0x1c943ce87dd19c2) (w 0x117435b87210c3e 0xa3619582a107a2 0xa340728b0d0e21 0x121400181c3129a))) (q (q (w 0x2f2425b8cf6857b 0x250a1bec5d70b62 0xc0e1894d00ca 0x236446a4065890a) (w 0xbe431e43a5925a 0x31421dcc6a111a2 0x13ec54583a111b2 0x2a243e9899f11ee)) (q (w 0xfcc46c88de87e7 0x19419583a50772 0x19626d800303da 0x20cc37988d91035) (w 0xc0328829104a 0x236446d406589b6 0x20bc499895d0386 0x19624284db00ca)))) (q (q (q (w 0x97612e8695072d 0x1c44732852b045d 0xe5e26d822f8086 0x194242800304ba) (w 0x19664b81710326 0x12520c9c1ed1219 0x28e4223826506b6 0x24dc10888d1023e)) (q (w 0x1214001892d1266 0x9762428bc30aaa 0x2a9c0b983610f89 0x24bc47480dd064e) (w 0x7f206ec003125a 0x28e4223805717ee 0x1aec08f834d165e 0x374468828b0656))) (q (q (w 0xc4968933126e 0x3a02bc25d09b6 0x37628a834109ca 0x1415e81c312b9) (w 0x70e2428c9705a2 0x20f446a80e500b1 0x16600288db11be 0x69c60a87210189)) (q (w 0x1984516879d0fba 0x162062c6410d6e 0xe840e181e911b2 0x3743888a8b09d2) (w 0x97426d805702aa 0xc0b88c970936 0x23640fb405780ca 0x19402b821680b3))))) (q (q (q (q (w 0x2b5c40d40578006 0xd843ee833d0e5a 0x136c19a86410cc2 0x13a427380ef1022) (w 0x209406e87111472 0x136a072c0031052 0x394413845906fa 0x20bc412883302aa)) (q (w 0x5c464b80571052 0x7ba02bc00300ca 0x245448c890b0422 0x5c402b8003121e) (w 0xc1ba405780ca 0x5c40328057072e 0x18f40df81f681cb 0xc28b8695048e))) (q (q (w 0x15e032805701ca 0x1214001810d0429 0x7e43ee8a8880cb 0x15a072c3550656) (w 0x62469a405780ca 0xe0c46d417192b6 0x1405f88d2834f 0x9f438840bf83d2)) (q (w 0x15c0dfc485196e 0x7be1d880568387 0x24da0dfc1bf1061 0x8444cc41fd8612) (w 0x25240b6893e842b 0xd5410a816d905e 0x292c183856a842b 0x1c8c0eb85b51582)))) (q (q (q (w 0x25344ae89432012 0x854123c2a11066 0x2f646ba816a842b 0x844496893904bb) (w 0xd5410a816d0006 0xb440fb8591048e 0x2efc4ef416d8006 0x8562eb8a07133e)) (q (w 0x6344138d75037d 0xe1c02b41bf8b22 0x5bc0e68850848f 0x6b402b824712b6) (w 0x6fc4178591127e 0x15c0f7816d0ab2 0x257c6de885482df 0x16444a18d750306))) (q (q (w 0x7bc0b7883312ba 0x974469416f80ae 0x8520dfc1f711a2 0x2a246a187d3069a) (w 0x35d419586411272 0x16440df81c309b6 0x7bc0b68003192e 0x24ca0b6c16f00ae)) (q (w 0x15c0b681bf8612 0x15c0b781fd02de 0x5be035883082db 0xc244998d751255) (w 0x16440c6806b09b6 0x5ba0e6c4a50387 0x20bc0e688271aea 0x15c0f7816d0386)))))) (q (q (q (q (q (w 0x5be2c8805682db 0x273c49681891a95 0x25241d88d751296 0x70e00189390006) (w 0x73637d83211f71 0x250c2da8ac11496 0xa84108900903ae 0x2fc0b488dc83df)) (q (w 0x7bc24d83cb11be 0x171400783830006 0x2fe1d881c301b6 0x70c0f7830911a1) (w 0x5bc05f80030762 0xe0c64b805702da 0x3940b840bf82da 0x25740df83b1034e))) (q (q (w 0x325c02b816d017e 0x35d4035894a817f 0x5a600189491272 0x9dc560832b1569) (w 0xc3c0e587370df6 0x36c4ce852b0c5e 0x75c33a8003021a 0x1ac46e40db82d2)) (q (w 0xe0c06d88d31aea 0x191412c40db8762 0x2b9418585bd0f3a 0x17bc035895b0656) (w 0x1ae1d881ad0542 0xc035811311b5 0x5a406d893f0762 0x5b41d8816f017e)))) (q (q (q (w 0xaea02bcc9700ae 0x15c001843d087e 0x60c136842880d7 0x372446840bf80ae) (w 0x24aa086c1f701b7 0x36645f5411391b2 0x16a411282c11f96 0x44c0d6854f15ce)) (q (w 0x1c843c983a5021a 0x1f743ec81e90e0a 0x136c1958a8901ca 0x325c24d8071017e) (w 0x372205fc0570006 0x2fc485805980b2 0x63402b83950b1a 0x2fc1b68936817f))) (q (q (w 0x324205fc18d00ae 0x206c08f8be11b76 0x20a403588310b02 0x2fc1ca88330006) (w 0x1ae24280570b1a 0xe5403580591049 0x7da02cc057017e 0x1a4c31e839500aa)) (q (w 0x15c2ca805700b2 0xe6430f8a5c80ab 0x1ae069894a80b3 0x165403240bf91aa) (w 0x186a02ac05700aa 0xe9c2eb8a0705d6 0xeb4284819a80af 0x188479840658c82))))) (q (q (w 0xeb4284819b0596 0x1ec42028e4481a7 0x113c3d18a070eae 0xddc00a87b48227) (w 0x174420d411f8516 0x100472a40a5814a 0x2e4c53d8a5e82d3 0x1d44439416d88fe)) (w 0x16dc4d8828d068e 0x5b42868a370efa 0xe9c4b8832b01f2 0x2df))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,419277059632539073082280557641188797390853),(1,231),(2,1491011),(3,6287762397439232959580875475959812),(5,14362550358),(6,77076658781231627568717876),(7,14631420108),(8,968375087236538409),(9,8377269068685576498975337391579191),(10,8539149489011801589452036743962649),(11,275402997032959603723732352842327266724021835552595988),(12,13577312604388663615561),(13,9798992004),(15,34155733401252737667211269),(16,86321730314292),(17,7221270710536817952140875106910213),(18,10773348923201055662101),(19,123155570753623),(21,125357748543620),(22,1499188),(28,1062975412785160229),(30,110513200767121),(31,6789194543930004275240),(32,1589839394113216572),(33,631417127814443117374782546016),(34,77078245372378546458534022),(35,262464748901864310168371920935),(36,1148541060550230103),(37,16980295766),(38,936840541445914759),(39,9482765982802283536436),(40,113260906021007),(41,1148549861341847756),(42,1761333),(43,8377090783555639188407467368964169),(44,21103583754028601479540343600329334822),(45,1026907036435193956),(47,37783101282035263670394928),(48,123154966773785),(50,38388006967746293205229647),(51,10330505473188882989061),(53,623991297720436953685980258345),(54,38387195238940657773371433),(58,125358755610756),(59,950343644082225297),(60,657605269384101928),(62,84122438541352),(63,31133566489232894025179177),(65,79723788017704),(67,1657456617690325089),(68,2271892347914856037619194072154128),(69,84122371432488),(71,110511187370024),(72,69294386546871570443854339943717978172),(73,15034138710),(74,38388006967746293205024828),(75,69292256571965528023586914565917868052),(78,9408839363030877872269),(80,1148528416435175520),(81,131956428636185),(82,69219120677191388044304541),(83,114860939934234693262360653),(84,4686035998007800291353),(86,15100780691),(89,12415565864),(90,7305734894393895215144),(91,66497635400796697344262160),(92,936843839980740648),(93,2329668603827892082157158499142365764940547413457278115844),(94,13577366650331427348521),(95,623991299749646361289153749033),(96,119997989111268247358480454),(97,9408839363030676545588),(98,172884213875445638384110065866998651625492),(99,15033663640),(101,262472305979671135590703185948),(102,9408979020254360879157),(103,140754602959049),(105,4685981958111746515023),(107,114859316620756203868667949),(108,51344007512731205239976233224437727285),(109,1085468677480644662),(110,1031448024693031127),(111,115465624213973144219402310),(114,4686035995256873721897),(117,9408839363031146307636),(118,13208377720165357707305),(120,140203840512219),(122,9335083927878564495412),(128,973058653721318497156032217154),(130,4103510000577356596779294784278745862937903148),(131,118210923012243),(132,765081100343942785382335553577),(133,9335061408225321213992),(134,72844495931224161595596841),(135,15385147569556372815908),(136,77077913267911181779140660),(137,108505261770026216487231561),(138,118211392716932),(139,123158792110176),(142,120958628175924),(143,18777576760564212836885408214944129049),(144,968374534258720808),(145,1657386792527667217),(148,72543444955345733537832998),(151,689133765310586932),(155,1085487370991141009),(157,2556296108500785316852285253154249161761815697828438229008),(158,936844939492425768),(160,230484381442216198711414741526715674851204344075051026),(162,17181122612),(163,2535581007851886648684505389809719),(164,1080973871396167761),(166,109961632350233),(168,131953744617617),(170,123709756727496),(171,13134969046239419998249),(172,140203907473598),(173,14161658060),(174,138001327259700),(175,1148549861475950749),(177,71946615422696261450314445896686911492),(178,9224385462233481183389),(179,31133566489222998286213145),(180,1013431976580063377),(181,16913277052),(182,309516143166491394830590509078),(183,94295812869169257294517059908871902180277888674603033),(185,14899929235),(186,109960827043865),(189,828746453270036520),(190,123158724673561),(192,122112945239815046927032358),(200,4685981958111746252841),(201,109957874253864),(202,17047003262),(203,16980386007),(204,4686036006804967432262),(206,100615448461398),(207,1080944184649654312),(208,17114603677),(209,17181712603),(212,15237402456538739040278),(215,765084727010671615886188011561),(216,13134644785966536368173),(218,7971749583082149293950498632990760),(219,3991987216445864939026229294179097435582160940),(220,95118829191208),(221,95118829854760),(222,90718635196456),(224,1130498624762978356),(226,125905155432500),(227,101166076813364),(228,1026915284114505769),(230,735367516901888012698054393897),(232,123159664394264),(234,172882219891467661308025218158220500336679),(237,4686022490508392587311),(238,11474338738489728098345),(239,262460819745340580137078677510),(240,140204712902876),(241,31133049917346786107006998),(242,1720444885033345071),(243,31133566403657354145243156),(245,131951596798049),(246,1876008),(247,628943061603825281824289366057),(248,13577312601638340780073),(249,1035927981732978729),(250,1035923583015108649),(251,833265996822650921),(252,15975443351874444894249),(253,7708202052238864384415947920293948),(255,85771570847760),(256,15033630864),(257,1080965076712890514),(261,38387896287284599861149758),(262,33249260523574189116170278),(263,9408668240538688847912),(264,4685981958108659228713),(265,4169459613248996679725),(267,1080990369708572713),(268,10920981455022487576612),(269,38388006954235494054682697),(270,63140865378312755687914631901024313397),(271,548888),(272,8892253978219175354504),(274,1387177408666705956),(275,4259929638372809800673419578667973449609592876),(276,123708548292741),(277,42207857213996080662117167804149211144),(278,4612235513113841410093),(279,631425590627289390739687972960),(280,12483674284),(282,38387564200843729929953305),(283,886396201694713413435002290217),(284,10920963413135516311560),(285,886468435086330460110831534102),(287,1794205),(288,17614319690372887953074616392818409476),(289,72543851211614501198807185),(290,140754602909879),(292,31133049917338539434254358),(294,11806479219254102499369),(295,999920074092650643),(296,109961632555080),(297,123158792011872),(298,15369773261),(299,16980508897),(303,487305287043602413890328299680920874065986),(304,1720444885033271343),(305,13208440770560342483014),(307,139101711081605),(308,131951596797981),(309,15101173961),(311,31243031957005462884253126987209399862195376168985),(312,11363757329598632009769),(313,255039829302720546188015509512),(314,1080982121559294105),(317,12416393268),(319,15237519568273341603919),(322,9445881515600766533777),(328,101165338648616),(329,97318524297256),(331,97318390079528),(332,9408924942419383951412),(333,14093884496543895789647),(334,67132261031759413856219153544220033028),(339,846779546632224820),(340,140752589676748),(341,12282388532),(342,12550823988),(343,12013690932),(344,140753663434975),(345,123159664861280),(346,16980418785),(347,7674624743720103247912),(348,9298149899636172750901),(354,37783101291044111051563044),(355,101167016476724),(356,103366442500148),(358,103366039732276),(359,103366442385460),(361,1013431975707648145),(362,824242853374230568),(364,140204712583220),(366,856071288939399738040929768851856085133891706184581019513273260482654),(367,911196410071675537309932265496),(368,83569393713204),(369,16912449561),(370,68914527665196939723743260),(372,172884213875438208023717472479437646069806),(374,139104395403316),(376,8117414167029220417588),(377,1013429776952729672),(378,12416639028),(379,101717107744808),(380,12416639016),(382,3948067158065498464297),(383,569507428882049346893318266934),(384,1711436584052023349),(385,12416393256),(386,126038265210110299943116836),(388,15101255881),(389,4612235508163019161636),(390,139103053660364),(392,1761485),(393,100615582785649),(394,33853944789819433645621292),(395,812186593374793230411010482246),(396,68006689548303606527524917),(397,1182062011631151234645120292689467393502969860),(398,34712057837009096456689305059443095843228386426884),(402,419248647505930095806747381927993737068585),(406,119860593139845),(407,62566523405080371067895854),(408,14765637836),(409,11363757328498583478292),(411,1026932878649892999),(412,103916399468596),(413,30527590793275403088855048),(415,277331515718263861816842534956),(417,139100905775156),(419,1878069771338424340),(420,15369609373),(431,117657408552985),(432,15369691269),(437,855785096552194183),(438,16175079639),(439,1153061708514468047),(443,1657386792661942313),(445,14094753694022233456687),(446,38388006967746293205270601),(448,1000287590490664065756553379862),(450,103366375276596),(456,1459208065542299657),(457,1459221259950268420),(458,1974312),(462,314470925933343347038734303240),(463,1026932878649892996),(465,1365185175439756402694),(468,101167351906356),(469,112712559599761),(472,1646632),(473,990899682510405684),(474,1878069771674361916),(477,4686036005152478371862),(478,116010758905988),(479,1153061708514386092),(480,455615736268187773978060488756),(481,1035945575865450695),(482,1153060603029102644),(483,38387195256937462955843609),(484,4685981958111276490793),(487,1013428127752880263),(488,1387177408398270484),(489,1711436586065436741),(490,4612172462716038299684),(491,1008919579718819936),(494,900820541056778292),(495,1761433),(496,77380587588826834210095305),(497,4686036006801745813524),(498,9408843866630572310661),(499,10268893316),(500,1153053461304639641),(501,126454307012705),(502,21103786607845174016001107705754435588),(503,1031434278112796724),(504,279807395833728110513388732462),(506,103915527053364),(507,12618144960200965808201),(508,38388006967746293205008432),(510,131956697792553),(511,141304224432317),(512,123709689569425),(513,139647641436185),(516,7932928714643803881604),(517,138546787024920),(519,1080965075907248144),(520,118209781997620),(522,1157564759124213961),(523,4686022494356817502249),(529,2576175538225075449395465035399212),(530,104465886789684),(533,594266230737731162357490851868),(534,4685981958111276752969),(535,4685968447310246895654),(536,12282265652),(537,572017632728244262),(538,1148544363515273416),(539,788209658779205672),(540,49352721377518919802917836337361362985),(541,140203907031092),(544,101167016550452),(545,122112945239815046994165782),(549,138548666663009),(550,14429528197),(555,139104328884264),(559,14832746653),(560,8744788131264694026292),(561,828760199649271860),(562,9445881522748464226476),(564,12819292332),(565,923348435066822791),(566,828757999954927668),(567,9445872508950931685533),(569,8191178622027387027601),(577,10920936384940078211079),(579,1153060609606402205),(580,139101711081625),(581,14765596825),(582,17114325164),(583,1153061709319749852),(584,1031425481684066356),(590,118208037281844),(592,14765047940),(593,123707407442073),(594,1148543813490507800),(596,7379269648765816537155),(597,104465886666804),(604,10267844617),(605,140754468184116),(606,572019282264440880),(609,4612122919274396909628),(619,139100570230836),(621,16912449632),(629,8117414155483543027825),(636,17181368372),(642,1139542662422175796),(645,103366442246196),(663,1144037465621446861),(680,138548733771828),(681,38388006895679900456771609),(683,138001058660404),(686,116010826104884),(691,131956228079773),(695,120959769034865),(697,34156213174254881468891177),(698,1026936177587454109),(701,4612194981816908029997),(702,208915598762037),(704,38388006922706995309355049),(718,38387195256940211869229097),(724,1333121018059104264),(726,12282208403),(741,72845898136035275568423069),(745,15101288656),(755,99143871148963304418385990),(759,3984960646211910934569),(763,12617996332615961337863),(764,140204511453359),(778,123709823770769),(786,2535605767862373051751216791896108),(804,1013430876330508438),(807,1080965075907248157),(814,1080965076108910704),(818,100066027905078),(822,123155772538904),(827,15385147562956551528489),(832,563008784071827497),(840,17114554525),(851,1769950938648330244),(852,1787965337157812228),(853,628942456107956358676828561449),(854,131951865233433),(855,1823994134176776196),(856,3318039),(859,15385147558008749203476),(860,2072795),(863,4169450593402741030960),(870,1148544363783618662),(871,140204711977021),(875,4685927890723740713001),(877,17614096554156082120619024945135108102),(878,828762947018956913),(882,3547417),(888,3252517),(889,4686036006804967055413),(898,3547433),(899,14352044320389790793794),(901,1783483730447679532),(905,14942340130748496445506),(912,3547445),(917,1072088114281993254781722206246),(918,3547447),(927,3547457),(928,3252549),(938,3481929),(939,3514697),(941,12618036865012607426579),(943,14610298737421724516418),(944,140204713058509),(948,210015244632123),(950,279805582297442758076450619465),(954,1544804499565822014),(968,3416421),(969,3449189),(970,3481957),(971,628943060570866151695617171481),(973,255046176679795866753950859272),(975,3449191),(976,3481959),(987,3481969),(997,1032519373351505834276999733268),(1000,15385039458423552778281),(1002,15369732229),(1007,3137845),(1008,138551954997348),(1016,140752589652175),(1022,51177427936563469212387987541813526534),(1033,4612235513113841639501),(1050,15302459539),(1067,13134545706772720951337),(1073,11363649245956354228265),(1077,15385147569556507369540),(1079,14094500005),(1083,13208364209366475923529),(1085,13208364209366677250121),(1087,4686022490505305563183),(1089,108203546837467422681391177),(1092,1013430323218923662),(1093,10846928735012546469897),(1095,1540282755445891091),(1100,38388006882169101574660118),(1107,936845489248239751),(1125,1153061709319733421),(1144,1148518522240155798),(1145,13577366650332836864017),(1146,17114833080),(1169,1657386792661942317),(1176,12101519029247312207942),(1192,1819524075560099884),(1196,10268844167),(1200,12618036868861838114889),(1201,269902968640626434001976442908),(1205,1720444885033271358),(1207,1013423726082072711),(1208,463918594066161671),(1210,3383639),(1213,31133308234815862963617800),(1214,3383607),(1215,3416445),(1218,2576175536713622981926657091674158),(1220,38387564223370526038982704),(1221,1135008819244761112),(1224,1540282755446104086),(1225,2056412),(1226,140754468831452),(1227,1396149973036736534),(1231,3383679),(1235,14094508165),(1236,3121521),(1239,140204713017564),(1241,1612349146651205702),(1244,140204712886460),(1252,110511119958040),(1253,83569595187224),(1254,30527664611779644701933609),(1255,15101255833),(1256,3137879),(1258,1802387),(1260,4686035996358532849689),(1261,17114734776),(1262,1720444884831944759),(1264,38388006967746293205008422),(1265,1992356458997280194564),(1266,833251703238492188),(1269,4685981949314176983088),(1270,3023207),(1271,262470492037476332793191841836),(1275,16980263069),(1277,3416373),(1281,140754468741342),(1283,3383655),(1288,140754468610253),(1289,140754602959056),(1290,38388006967750141026107440),(1295,140752589668557),(1297,140753663434957),(1298,900805693891215385),(1299,1715904446934171668),(1300,3121509),(1304,13758963869),(1305,110511187476625),(1306,12349284361),(1307,311992929976338370547801489474),(1310,3121463),(1312,101708449873944),(1314,1396185707164614694),(1315,85772108308504),(1317,34155880916661281571020838),(1324,3449161),(1326,38387896201690914952200230),(1329,37783433377471237355864141),(1331,1387141674270367780),(1332,11990861078954968186946),(1335,12618144956902162448454),(1337,7674768858908179153032),(1338,13134536697924198768681),(1340,824242303081619480),(1342,3514711),(1343,28412966863738020437475350),(1348,1711437685778513980),(1349,14899929286),(1350,8855464076159572877366),(1355,34155733401264832295256072),(1362,138551150108828),(1363,14899929223),(1365,12101573072442572193860),(1371,141295700902000),(1374,28412966863738020437499911),(1384,31133049903827740552118294),(1386,1153061709319880894),(1387,11437445226701668032534),(1394,126035128835757662777286697),(1398,1540300897656692758),(1400,110513267875973),(1401,16979828883),(1408,38388006967749042118574128),(1410,26296424243129542303227924),(1411,124825391327875845084078121),(1412,1802309),(1416,1761476),(1417,123155772080153),(1424,15237506057473788264470),(1427,14130701413051953504329),(1435,262472305979671133941301526556),(1438,38388006967746293205286953),(1440,34156213174254881468710950),(1442,999903583431532686),(1448,34156213174254881670037540),(1451,4685981958111478079561),(1452,14647106643980540108804),(1455,1153060608197533916),(1456,1153054010859307215),(1462,14020088513050473963580),(1463,1033125766064871882756),(1465,1499289),(1468,14765072517),(1469,8781474434586324025489),(1470,487341180580489076776048147448436835418128),(1472,9445872513900143747260),(1473,8855401035659521876039),(1479,13208364209365737611302),(1481,1711436584253612092),(1484,101165338001424),(1487,1612349146651205670),(1490,11363757328498919055401),(1491,7748766889280406320438368174661726),(1492,13577375657532561612848),(1494,828762948696850495),(1498,13208332683068834390054),(1500,8781650092566125265041),(1504,8855337958878606925848),(1505,16980386002),(1507,12349530265),(1508,14020097521898996146268),(1510,1135007172124975158),(1512,1135033560404377661),(1515,84122707042437),(1516,16980385976),(1518,4685936918815998140441),(1521,131951865233505),(1525,2150190453584585897409895756611588),(1526,1153061709319749822),(1527,1657456062096048176),(1528,13134644792563942072388),(1529,138554639351880),(1531,1679539),(1533,1022615853111144877463259627542),(1534,846779399837820634627183788036),(1535,7010555477762455486575),(1538,1396163717401862163),(1542,1657386791655301168),(1543,13208332681418425950249),(1548,122060220711091),(1549,109961431023668),(1550,11437373169107428777991),(1552,15101288644),(1553,140204713033950),(1556,14020097521898996146236),(1567,10470162529),(1568,208915598639163),(1569,1612345298024325127),(1570,38388006967745190941876272),(1574,4685743240939995267094),(1576,628949710696143916159818317878),(1577,210015244607582),(1578,63473212927221098099327446318045315116),(1581,12101424440460527869977),(1587,10920927381589449711621),(1588,17114603740),(1589,1135030266031128732),(1591,99143871148959455724503044),(1594,1819512527466668073),(1599,12101519016052702519301),(1602,2576128491667288936085707345477676),(1604,125358420066436),(1606,1085481319381696648),(1608,1026940575902449864),(1611,1761373),(1613,15237474527328594370598),(1616,8855446076609772716231),(1625,14430052485),(1628,15436906723),(1631,115154353777909426801123369),(1633,1720444885033402462),(1635,1153061706366836799),(1637,1085481871150817420),(1641,1144052859925168312),(1643,13208377720165559361615),(1645,13134644785966536564809),(1646,1013431975909367965),(1647,1067478469435760772),(1648,1396172513025081391),(1650,936845489248256133),(1653,1711436586065690677),(1663,17114603704),(1665,16980385988),(1666,140754468864220),(1672,279807698139001512914401493030),(1678,101165338599557),(1683,421967749342159458715783104809592705564676),(1689,12349284487),(1697,38388006967746290587762729),(1707,33249260510085932839911446),(1708,1544791303614152742),(1712,314470925933311839435676106760),(1717,1603340847884836900),(1722,563012082606710825),(1727,1387141674270367764),(1728,9445881516150320775343),(1729,14765596805),(1731,1657386792661884945),(1732,9335137992517187502225),(1737,8781650092015966797969),(1738,93393320049403090404974596),(1746,1139548160517439645),(1757,118211594543254),(1760,139648446742553),(1764,16175079608),(1769,15101100189),(1772,1720444884832075831),(1774,1396185707164614678),(1777,15385147558008279416877),(1779,11437553330685045284889),(1780,15101255837),(1782,15101214877),(1786,14429913241),(1787,12282175638),(1792,31133566520765789206003734),(1793,4685909891718528278550),(1802,119687567288493311217205314),(1805,17181368473),(1809,15385147558008749203492),(1812,10920927384338698674184),(1814,11437445230550093045801),(1815,9371959419221404950654),(1816,14093884498193834369086),(1817,38388006967746293205024816),(1820,208915598770235),(1824,38387195256937462955900969),(1825,932341889620869256),(1826,12101528030949210136644),(1831,8449347462419258081413),(1832,1540282755446136851),(1834,123709957996701),(1838,1387137825308483604),(1839,140200081588320),(1841,13245334270803194994789),(1845,2150190453584401461496005454520324),(1846,7305658333200229924999),(1848,8486011239493997764656),(1851,32644723813294625893433412),(1855,9335079443514820132892),(1860,15089733919008555704326),(1866,1657386792527724585),(1867,1819512527802261548),(1872,12349284375),(1875,1711436585126035509),(1884,13134644792563807584292),(1890,1612420065151197254),(1891,140204713058511),(1893,1387164214124494893),(1895,1008906931979452512),(1897,124826276857168573095288894),(1905,3800421130838347137049),(1910,84122774044726),(1914,309519165702432890982991708228),(1923,108203546837467422882717769),(1933,89162190343223924555874370),(1945,16174071908),(1947,100062269603894),(1950,981897982156275784),(1952,5192923331756370241040753789149225),(1954,38387195238940657974698025),(1956,932355633516216456),(1957,101167351931016),(1961,1148540514217820232),(1970,10470228065),(1975,140754468741339),(1976,123709823770825),(1977,1144014920800567422),(1987,1026935627428962436),(1993,125908712800453),(1998,139103120875677),(2000,125908243038405),(2001,99139185689483229163495449),(2002,936828446482432135),(2011,11363649245956488470569),(2014,93997782959210404992327709),(2020,108202661339699891323461673),(2024,108211479504872670568833097),(2025,3800421130838347161625),(2026,3800421132487614603289),(2030,1035913686403563617),(2035,9335133449327758344220),(2036,69520245214845787398389897),(2037,5152328794134201801638031211503752),(2039,14093884491596093415511),(2040,1365185175439622160390),(2041,446468079699696563647250176208109058965570),(2045,99135717629532080812924953),(2047,15237506057473787895815)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2739455 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bb20b8cb210fa5 0x8945f5419b93a2 0x38406b813a834f 0x2c1412d89fb12fe) (w 0xd5462683bb0e4a 0xcac15080f91bce 0x258c32f40d78c82 0x25a09dc6411512)) (q (w 0xb0c2038261035a 0x1adc1a3899f0666 0xcac37086df13f6 0x75c5684097825a) (w 0x1764534412d8542 0x6fe306860b062e 0x1e0432f80a70649 0x1db20e1c7d30e32))) (q (q (w 0x10622985370082 0xa841d381d700b1 0x21fc1ac81c280b3 0x140c1508b0700b2) (w 0xe8c6bf40598c82 0x1d643828721040a 0x3f41d381d707b6 0x6ac71187508397)) (q (w 0x38543a08b590bce 0x22c7a541e9893e 0x8561b18fea83fb 0x390c01b839b08f1) (w 0xa5c05c809b0376 0x26e3478bec806f 0x378c1a980010639 0x1c1439081f912fe)))) (q (q (q (w 0xcac14587bd0f66 0x7a41c040018542 0x3a5405e85b70e26 0x13f428085350002) (w 0x35d4195828b08a6 0x394400f86ae8003 0x307413883d11d2e 0x1cb439081f912ea)) (q (w 0xa8414587bd0f62 0xf441d18a66817b 0x17dc4be89fb05ae 0x9343bb87370e72) (w 0x6ee150832b03f2 0x198209fc13f0035 0xbdc5e341e9865e 0x91e1d3827283f3))) (q (q (w 0x212c42a8b571085 0x2d5c3ff425990a2 0x202c403880f1006 0x8d4468425b9002) (w 0x97658981d0846b 0x25d45038a5916f9 0x996181813884c3 0x12e4123408b8116)) (q (w 0x30fc045828b0492 0x114c001884b0542 0x1b7461f426d9022 0x2044136883d05f6) (w 0x6244228851031a 0x15412e825100aa 0x20cc045880e84db 0x281c4cf8ba684e7))))) (q (q (q (q (w 0x9f62c8893884ef 0x7bc2f786cf1495 0x164442483b103ae 0xa84001884b10a6) (w 0xec42c882e4851b 0x30fc01e883d051a 0x624428818d1022 0xf602a825d04da)) (q (w 0x15242a584e50551 0x284a12ec1a30802 0x1a54078826d8802 0xaee0058822851b) (w 0x15142a58a110551 0x2844200847a857b 0x139c7b7854b0fe2 0x139c15e42c18d36))) (q (q (w 0xaf629884db0d36 0x22c161c187100d 0x3142045c0031052 0x196433a86f303da) (w 0x1fb2045c08b074e 0x3c4165c18704da 0x9ca16bc8330d2a 0xb5c1818cff030e)) (q (w 0x53c1f1408b8116 0x100416140e581ca 0x253434a80f11426 0x39600188d501ca) (w 0x4cc09c80811dd9 0x61c3fc825d0c76 0x1982040c6f31036 0x1f74607861f029e)))) (q (q (q (w 0x38c07481630f4a 0xa840848ba5057e 0x7c40f440e98652 0x111423d84cb1d2a) (w 0x284c12e8a1f0a8a 0x1ce44bf86950a3e 0x9b20b1c73d0f6e 0x61c3fc41e98d2a)) (q (w 0x3a446f80f103d2 0x39c407283a70102 0xaf404580030516 0x1540c182bb007a) (w 0xbcc0c387fe8103 0x246434a80f11426 0x243c46682bd0de6 0x20601e80030102))) (q (q (w 0x22e29882c109b5 0x39600181f91051 0x3a60cc81f9104d 0x2db471c86251365) (w 0x1e444bf8a070362 0x48c02f87b30f62 0x16c40fe880f051e 0x3a441989430a9e)) (q (w 0xbe410f81ed19fe 0xca4072805f874e 0x64a072c0550576 0x39619480e50632) (w 0x3a60018b731051 0x133c26a8c8505d1 0x502062c0c50666 0x3fbc5d483770842)))))) (q (q (q (q (q (w 0x267c3db80df171e 0x2a243e987db140e 0xd5c06280e3029e 0x175c6a180d906a2) (w 0x3161d3828b0652 0xa2c0018e7105ae 0x36610f80550576 0x33fc0c386dd101d)) (q (w 0x39c406280d905f6 0x15415d821f01d2 0x22c072828b0006 0x22c5b988208117) (w 0x2060c1803d0102 0x18ec12e81871015 0x60c040882f0c9e 0xbec3274081807a))) (q (q (w 0x139c2c883e08117 0xf429884db0d36 0x1bcc4a140c58102 0xec404040d991a6) (w 0x33e34a80ce81bf 0xc6ba827d01b2 0x38b43d2823681c7 0x17bc7de872b0b7a)) (q (w 0x249446d893f03ae 0x16440718949129e 0x20401e800300aa 0x38e06f80c5066a) (w 0x60c2c88b73104d 0x31407180811aea 0x22c134408181be 0x210a040c0e30102)))) (q (q (q (w 0x95c26d408b8762 0x1c62062c03d0a62 0x4e6bf8b050026 0x1abc3928e97000d) (w 0x6cc00980e1076a 0x7b4424857b058a 0x1bcc4b888550d2a 0xe9c195884d107e)) (q (w 0x2152003c0031096 0x7b467f88490332 0x4e001884b05f2 0x215440889e519fd) (w 0x4c41e86f3000e 0x212c02a8845074e 0xf4062808b0006 0x932003c08110a2))) (q (q (w 0x58c509800f198e 0x215434a80f104aa 0xc425842b0b22 0x1c172832b107e) (w 0xf40408851018a 0x27ac7f7813a8027 0x22c14688548117 0x1f643f2818b03fe)) (q (w 0x213441f8531002a 0xc42588510516 0x37c5b9881081bf 0x37e4288d750656) (w 0x4c06f85911085 0xf41728055108a 0x2044288007018a 0x4e0258926800f))))) (q (q (q (q (w 0x2bcc01ec07d0271 0x634414807d8606 0x206001892d1296 0x634485810b0469) (w 0x3b1449540c58102 0x123406687a115aa 0x13ec07c84a70ee6 0x1a340f088cb11a2)) (q (w 0x242c49b810b074e 0x20427a80c5031a 0x31602a8013000e 0x37e04c80370571) (w 0x3161d880c505c5 0x20cc181824f0079 0x2b52071c4f503c2 0x1ec430385d5091a))) (q (q (w 0x26bc5fd88cb0b5e 0x63c139864d0d1a 0x13d41d38b5708a6 0xf6181803c81cb) (w 0x314003807d1041 0x804181813280fb 0x3c2068419027a 0x13d44d786910a5a)) (q (w 0x9cc326868d090e 0x3bc5ab80e3031e 0xec403e40e381ca 0x1c009808101c6) (w 0x1f602a80c503a2 0x262c040c2910265 0x1f6062807d1062 0x19c714874118dd)))) (q (q (q (w 0x1b7c37d874f0ebe 0x35845908507089e 0xe9c2eb842d13d6 0x1ec45f740c580e2) (w 0x232c5fd85af08ca 0x24dc326868d135e 0xe9c7ea88d1018a 0xc496892f11d2)) (q (w 0xfc40cd8fee818b 0x34c1068b5103a6 0x24ac2eb81ad0dae 0x242c0508591126e) (w 0x4c474828b018a 0x13d402a8003125a 0x38a408240c589b6 0xd3476986fb0f62))) (q (q (w 0xd1427580ab02fe 0x13ec28384730466 0x19d421689eb0456 0x13d449688e90516) (w 0x15ca069c0710796 0x3342ea892b0a9e 0x26bc1b385af15aa 0xe9c06989370d1a)) (q (w 0x136c27a8003125a 0x16cc6428438819b 0x2d440e98c670b5e 0x1b5c109820d07da) (w 0x24dc49585d7035a 0x33448580a10b22 0x3bc07c80f311a2 0x24bc26d84f5018a))))))) (q (q (q (q (q (q (w 0xc0c6892d11d2 0xa2c02a8013000e 0x2dcc46a40c580fa 0x96a066c0031c06) (w 0x3340778077031e 0x2bcc346894d0912 0xc41489f71a0a 0x1c27a805503a2)) (q (w 0x27dc3ea83bc80ef 0x13d441986ab11be 0x16bc3d8860c819b 0x193434689af17f6) (w 0x2d5c229812d019a 0x13d414583cb074e 0x20845b988cc81a7 0x1ecc16e82de81c7))) (q (q (w 0x215c3c7879104ee 0x1d04104839100ba 0x16bc2d9870b0872 0x8345a881cf03a6) (w 0x46c0d686d70426 0x19d4244881b104e 0x32e42b784bd0bae 0x1540e880e30b22)) (q (w 0x1c27a82110516 0xef44fb40e58006 0x74428180e481d3 0x154009807d00ee) (w 0x1a3468240e5818a 0x41627a891901e7 0x164400180f303dd 0x3a446f410b89ea)))) (q (q (q (w 0x99c08580f31066 0x1c27a80e5020a 0x4c03e80c500ee 0x397414e40e580aa) (w 0x1a42ed8b6f0d5e 0x91c07d81091a22 0x87c14581d701fa 0x2b52074c453074e)) (q (w 0xd344ba8a071fa2 0x16bc30686bf0f62 0x7844d7831f09f6 0x3a4066868d1372) (w 0x2d5c2298e7101a6 0x13d403b80e50796 0x4c003814b0006 0x3140e8807d0516))) (q (q (w 0x2dcc46e407780aa 0xc4a583a7025a 0x3a46fb88dc819b 0x252c0a580cd01de) (w 0x33641889530006 0x34e2498d830779 0x8644318ecb0399 0x2dcc46e82a10212)) (q (w 0x33448b87e1035a 0x1dc4a589531062 0xc03e80c503a2 0x1de02a8013000e) (w 0xc0c040407d8146 0xef43ea82168103 0x3f9a062c00301a6 0x20406288db1e8a))))) (q (q (q (q (w 0x20bc4fb8d05156e 0x24cc4ad84f500fa 0x52c00180771292 0x1de02a8013000e) (w 0x1f634d84ef16bd 0x13bc03e83e1042d 0x5ac22b869b0006 0x29a203bc00700ee)) (q (w 0x3914303831707a6 0x141c1d385d70c82 0x1d3c3e9842d0a12 0x46c00d407d8f62) (w 0x21a072c20f019b 0x37a043c57d1352 0x1c2d680e5033e 0x37e17c80770cb2))) (q (q (w 0x142402b87d30275 0x27b400c40578a0e 0x4ac1ed401999ae 0x2c8438c874f07a2) (w 0x3e40b784490bb2 0x8c2079c3a70de6 0x4160588437168a 0x3942b380370132)) (q (w 0x67c49b836701be 0x234417c85ad00ae 0x52c27d820101e6 0x1dc1958125000e) (w 0x24bc4748003125a 0x63448580551236 0x15ec227839280af 0x2ec1ed83d90e92)))) (q (q (q (w 0x299c1b8812b1d12 0x1edc4cb806707a2 0x1b94390897f0eaa 0x1ddc3b787730e5a) (w 0xcac07c8971094e 0x14b40824067874e 0x67c2b380370132 0x16b41b380df01ca)) (q (w 0x80403388d105f2 0x242c02b842d126e 0x24b403b8125000e 0x246c49788e90006) (w 0x28c1d88055031a 0x113c2db8e94806f 0x2e4c606808b146e 0x543ec87b50fca))) (q (q (w 0x52c195828b1aea 0xc496892f11d2 0x25d413740579216 0x1d3c2ec85b70e42) (w 0x316c08f8e950eb2 0xa2c00a87b5074e 0xe443b408b9aea 0x1d543d082091ff6)) (q (w 0x18043bb87730e0a 0x11fc67589610b5e 0xe614580710c86 0x18843d18a7d12c1) (w 0xe459b866103f6 0x1f640458449089e 0xa2c6ba80151256 0x242c1d380570656)))))) (q (q (q (q (q (w 0x24b449788e90296 0x35d412940398006 0x63402a891b0072 0x28c0038077006e) (w 0xc0408828806f 0x338418089ee8073 0x1d44396897f1bc6 0x38543a085e70eb2)) (q (w 0xa841d3850109fa 0x1f4c13087d880af 0x87c02b85b71d4e 0x176c445405788a6) (w 0x21ec5da8b7d07b6 0x1f644ba8a0714b2 0x63c29a8ea70fa6 0x22e2d88453074e))) (q (q (w 0x388c753823d0049 0x179c3a8897f0d6e 0xcac70a86f10e82 0x222c01d823a804b) (w 0x6d436186f500e6 0x18341c68281050e 0x29643db8aab07b6 0x1f6c3908975140e)) (q (w 0x3a9c3ee87d30fb2 0x14d402b80250b6e 0x64c1d38453031e 0x2044104025843e) (w 0xe2c78d808a8077 0x87c012854f1dea 0xe401d8087074e 0xdc02a82bb03a2)))) (q (q (q (w 0x7b4413402580ee 0x3bd201ec9d5007a 0x132c01e854f1612 0xcac01c8041074e) (w 0x74403b82bb0076 0xec40128055006e 0xa840748248804b 0x385452c80c08077)) (q (w 0x1d44048874e807b 0x3a544d48ea680af 0x14d402b8ff30b6e 0xcac1d3845309f6) (w 0x9fc38340579aea 0x179c0df87430f62 0x2ff2039c3a708a6 0x1eec00b81d9003e))) (q (q (w 0x1c844ba8a071936 0x1cc3ac874f0eae 0x15c261804109a2 0x20cc229821f06ce) (w 0x35d4145832b16ae 0x5e415803b1036 0x87c5b9800111a9 0x51a000c0031052)) (q (w 0x2f40dd8e95069e 0x130c403831311aa 0x3c20e8001031e 0x24e411f84530692) (w 0x52c0018829121e 0x66ba832b043e 0x1c0a580171041 0x5e03b80550576))))) (q (q (q (q (w 0x1afc39d85b70079 0x35d4145832b049a 0xd3402b401f88a6 0x237a00fc3a7003e) (w 0x2d5c00f803d96e6 0x6c4ac87f8803f 0x275424987d5018a 0x7c0c780410996)) (q (w 0x87c0a5803b07fa 0x21c00080170656 0x74401280770576 0x7e003803700aa) (w 0x1f743968c1d1a4d 0x299c0d58535063a 0x75c084827107a2 0xcac10f80e30542))) (q (q (w 0xe8c53f403b8516 0x11445314041957a 0x104310847f0636 0x9c41e88a670356) (w 0x233415081d70212 0xec0c787ff0626 0x24341a4800f083a 0xcac10f814b003e)) (q (w 0x5c11f8d750516 0x1dc15d80870002 0x9401b805503a2 0x3142494001800e) (w 0x23402d8f48802f 0x8fc007818f100a 0x1c4e485911462 0x401280771aea)))) (q (q (q (w 0x602a803703a2 0xdc0008081105d 0x2f5c09f8178803f 0x14b40a489590162) (w 0xd2402e800f0396 0x2574077893f0262 0xa8402c824900fe 0x2454417832b0296)) (q (w 0x945b988da804b 0xaec0018949003e 0x8fc02a81d100ee 0x1c01b8001105e) (w 0xbec56b88da803f 0x234098813901de 0x19dc392818f1016 0x7c2c8893f0762))) (q (q (w 0x44a4882f0656 0xc02a803703a2 0x684494400180ee 0xc02a891f0de6) (w 0x7e03b80070002 0x14246f38a3d0275 0x31a44a689d90a0e 0x14c40a58003128a)) (q (w 0x9616880050656 0x14c4634895701e5 0x9437982d1000a 0x5c42be403789d2) (w 0xdc033403b8b42 0xb4400283a70076 0xde274802501f2 0x1bcc01b8c691231)))))))) (q (q (q (q (q (q (q (w 0x400f84e9004a 0x11a012c077000e 0x2544f0835706a2 0x24a401bc57b0332) (w 0xbe40f68cff123a 0x154490891f119e 0xae201dc32b0006 0x10040078413056e)) (q (w 0x18540cf823f0932 0x1964001818b100e 0x77a020c0ad09d2 0x15dc0f287691246) (w 0x281c4cf8fff0f6e 0xe9c09d807d0fb6 0x10b428485070bae 0x11c0f6893a808f))) (q (q (w 0x13ec2a184450952 0x14c40a5842d0332 0x7b44a14047874e 0x7b417c88d280af) (w 0x100a02bc05719fe 0x39dc1c48c211c5e 0x2d42014059888a 0xf0c196801b1ee6)) (q (w 0xc02a85d30a3a 0x16472a88df015a 0x15c2d8854f074e 0xcac01d8041008e) (w 0x4012800709d2 0x1c00081a100ee 0x243401b89188077 0x233417c81ed19fe)))) (q (q (q (w 0x10401d832b1222 0x403b8007004a 0xde18184a2804b 0x1bcc01dc1a11065) (w 0x206a020c0031052 0x20a4410804100be 0xcac01282bb006e 0x1dc003800300aa)) (q (w 0x31343cb40258002 0x7c0fb80f919fe 0xc168832b0516 0x494012800100ee) (w 0x11e5fb82ee803f 0x144c1ce800f039e 0x11c23d405789f6 0x5fc121854300a2))) (q (q (w 0xd340ce864900ae 0x1c4145832b1a86 0x35d448e87d51212 0xa141af404789d2) (w 0x233c02389290d2a 0x1c2748055123e 0x1dc00f80030002 0x18ec1b54047804a)) (q (w 0x27c0528fa508d2 0x10040078f930a96 0x201c30a80ab1112 0x1f5400d811b0316) (w 0x2b427488d51272 0x7c0018001000e 0x14601280771aea 0x150c22284a9023d))))) (q (q (q (q (w 0x1662eb842d09f6 0x17e0fb8cff11bd 0x2fdc4538fe91f49 0xd34200800f013e) (w 0x1cec055824d1112 0x5430a8f730036 0x1aac482880f0faa 0x35d40c580590516)) (q (w 0x16402f81a109d2 0x49400180ad09d2 0x17453940159aea 0x222402b8401001e) (w 0x46c32480ab0486 0xd340ba805789d2 0x17e145832b1a86 0x6c02f81a11231))) (q (q (w 0x54466890d0faa 0x7c6ba804700a2 0x1c05684e900ee 0x1fc200ac0250002) (w 0x13a411f8f930c76 0x7bc34a83e8803f 0x374c251801f1272 0x1060018d750082)) (q (w 0xc414801711a9 0x14244bf813a802f 0x361c50a87b30a0e 0xd3402b87ed1782) (w 0x14c40a585d71a86 0xec145832b043e 0x206c41387d50036 0x1046ba80ad09d2)))) (q (q (q (w 0xee001828b1ce2 0x374c251801f07f9 0x11c01d8820808f 0x5415d8041002e) (w 0x13a403b8055004a 0xec400ac0070002 0x1ec02d8fa4802f 0x35d40c5880508ea)) (q (w 0x15bc03b80170b22 0x1c00084e9002a 0x34c0af80d8802f 0xc6413e8591104e) (w 0x541e580170656 0x427480770006 0x62c06b4015800e 0x257200bc9d90a0e))) (q (q (w 0x253c0a580170342 0xcc200bc037105e 0x2d2012c4e905a6 0x144c196801b0236) (w 0x202c30a83c3004a 0x20bc00b88db0316 0xc05684e9006e 0x400a8055124a)) (q (w 0x3fa200bc077000e 0x2944538fa508d2 0x10047c9809f17ee 0x18540558889001e) (w 0x13a408d818b1016 0x24fc4a48fd511b6 0x943ea801a804b 0x902012c4e9127e)))))) (q (q (q (q (q (w 0x31fc3ad83f704c6 0x1dbc3ce81d91ff6 0x9433b879b0ea2 0x2b403881a112ba) (w 0xc4a4894f11fa 0x1fc49f40258656 0x128c17d801f11b6 0x5c012882f1ba6)) (q (w 0x403b8b83122a 0x24940018949000e 0x3a00bc055002a 0x3dc423a846b0ba6) (w 0x6c274818b1016 0x20ba00fc0ad0452 0x5400b801f0916 0x6003800109d2))) (q (q (w 0x1e23b82b10a91 0x246c34f818b1002 0x5602a8001031a 0x1e200bc4671771) (w 0x3d4c04d401f8106 0x17b41864025869a 0xde3b08c23091e 0x3a01dc3950001)) (q (w 0x288c0d182a916c2 0x24b45ec80be8083 0x4940fb80010bfe 0x11e001803b031a) (w 0x11c7ea80db0001 0x49401d81f7031a 0x16544874047802a 0x15e00080518006)))) (q (q (q (w 0x242c1e3858f1255 0x63402b8dc911a2 0x49401d81f7008e 0x1b3401b40478002) (w 0x68442540378ec2 0xc4ed894c80af 0x3f54086405b8002 0x40fb818d00b6)) (q (w 0x11c01d8015024a 0x16e0008051008f 0x17e48c858f1285 0x19e2c685951219) (w 0x59c039c5951199 0x4023801500ce 0x102023c05b0076 0x634496805b8d3e))) (q (q (w 0x203bc0010006 0x49c3e540798b1a 0x17544d98d570f3a 0x356203ec29516f6) (w 0x18a41778a6f039e 0x69a041c29f0c4e 0x153c3cd822d0e42 0x21e0708777035a)) (q (w 0x16842d18b2718a5 0x24ac73f8d888117 0x11c4007408d900a 0x2dec76785f119ca) (w 0x88c14a80af08e6 0x8047ce84f508de 0x1e6c0e78a03108e 0x11c00a8125011a))))) (q (q (q (q (w 0x434c803b00e2 0x2360c180790316 0x11ba048c0411255 0x211c10084f500fa) (w 0x1042a78183024a 0x13ec048879b039e 0x434c8079011a 0x63403883a7008e)) (q (w 0x1f600a803b00ee 0x29647fd808918b5 0x141c284813b0fb2 0xd4418a4089874e) (w 0xf4c1bd896b0472 0x1c144bf87e919d6 0x1ddc3b78a7d0e7e 0xcac1d3897b094e))) (q (q (w 0x18a4513408d8c82 0xcac1fb89610276 0x8e41bd87fc8133 0x1c1439083470fd2) (w 0x1ddc3b78a7d0e7e 0x1f7c661409b8656 0x26431485e1057e 0x3dc093809b12c2)) (q (w 0x60c195818d00e2 0x23407380868133 0x22404c8097094e 0xcac32081830316) (w 0x42ff807d09b6 0x1dc0c683a700e2 0x23b203ec0150076 0x1d442c6879114ea)))) (q (q (q (w 0x41bc837f1ff6 0x24ea043c03b002a 0x21c03e82fd0b1a 0x5401d8001074e) (w 0x1c3ff407d80ee 0x1a642ca890b0316 0x1e0c6807d0002 0x89411385bb1ad5)) (q (w 0x1c84503899f0f26 0x4ec3ee87d30fb2 0x6b419585070a12 0x226320854f045a) (w 0xdc44a88c670d5d 0x1f8c241888f12d6 0x22433b86fd0ede 0x6b400a832b0306))) (q (q (w 0x19c2a7803b045a 0x190403b800100fa 0x2260c6800709b6 0x22204bc59511c1) (w 0x136c03380970d02 0x403e818d000e 0x39ac43140078076 0x1f638287210b52)) (q (w 0x242044c58d1285 0x1c04486930b1a 0x24da048c18d0002 0x1d647d1409780b6) (w 0x39c15c807d0b96 0xe9c17e80710f36 0x39ac2d783d480fb 0xe241c782830836))))))) (q (q (q (q (q (q (w 0x117c03e81e70676 0x200c4238471013e 0x136c195818b0082 0x9140ac800f0ec2) (w 0xbf43cd81ad06ce 0x60c02380970d26 0x63403b83a70122 0x5401d800700e2)) (q (w 0x5603b80870002 0x102023c5951231 0x165448580010d26 0x40038015008e) (w 0x3fc45334007831a 0x2ffa00ac2a1057e 0xe9c7008d57039e 0x73c5bd40418a9e))) (q (q (w 0x50c007879b0be2 0x8540bb852f00ba 0x2bc02080ef08e6 0x11bc1118363052a) (w 0x209c0c4881109ea 0x14c4000869900f2 0x63c3f68f451036 0xaec28180031052)) (q (w 0x3152038c00700aa 0x16ec38c84cd133e 0x87c1ea88630616 0x15400382bb0a06) (w 0x1de0d686410656 0x29bc2118ae50edd 0x8b403b86290546 0x1c15d821f0a9e)))) (q (q (q (w 0x178c320832b00aa 0x35472e407d8bc2 0x87419f86a90386 0x197c05384cd0ebe) (w 0x1c844bf87810cc2 0x1a43bb876f12ea 0x17fc04684a700c6 0xcac281821f0002)) (q (w 0x1f42f085e30c82 0x1c15d83a70436 0x404185406380aa 0x278c07f81ab0db2) (w 0x29c10e4087843e 0x326c3e987810386 0x29bc240808703b2 0x87c00085ff07ee))) (q (q (w 0x19041958f450a06 0x86c03e85e10bc6 0x15400382bb074e 0xd444b5408780c6) (w 0x25d453e81c30fd2 0x140c00085ff010e 0x86c2f186410656 0x21e02a80070576)) (q (w 0x20c537834d0ee9 0x18c07780870c52 0x3d1440d80711062 0xc414882b074e) (w 0x1c15d85030076 0x2de466f407180aa 0x13d409889950932 0x624077884b00f2))))) (q (q (q (q (w 0x1a6470d88d51c06 0x1c15d83cb0002 0x20e001807100aa 0xc0418b73017d) (w 0x1c401d80010bfe 0x237427a80b68107 0xaec0c78f450cca 0x2365b98055000e)) (q (w 0x29c62184cd0db5 0x25fc3d087811512 0x29bc3b7877312ea 0x189c31482a50bc2) (w 0x190403180870436 0x3d14045808d0656 0xec10f8083074e 0x15400382bb0a06))) (q (q (w 0x1fc044406380e2 0x17fc55b8e1b11be 0x253402a82bb0002 0x1c600388330006) (w 0x134458385331fe5 0x1c6438f81af0eaa 0x3f4041c189002a 0xa8403f824901f6)) (q (w 0x25341d38957043e 0x15400382bb0006 0xec03180710656 0x1c0318833007a) (w 0xc01b894a807b 0xde000803d0d26 0x14d44e68c4118e9 0x13f428087131d2e)))) (q (q (q (w 0x15415d8945043e 0xa841ea85bb0b7a 0x3edc39087dd035a 0x386c46a80370656) (w 0x1c4148f330076 0x401e86930006 0xae015801a80c7 0x2f5c35780ef0885)) (q (w 0x39444ac802b003a 0x63c60e880700c6 0x19dc2de87250ede 0x6b401b832b07aa) (w 0x163446a8f330542 0xc4a288291c36 0x15400382bb043e 0xf400086930796))) (q (q (w 0x1634413401d8076 0x1c15d800100fe 0x3b1c007403780aa 0x1d84349824500c7) (w 0x1c01b881b0002 0x1f441c4830480e3 0x1a1c12f862f0f3a 0x17fc27d84fd0a02)) (q (w 0x15400382bb043e 0x6b400086930cea 0x129c33b876e810f 0x15400382bb074e) (w 0x1e540ab841a8113 0x218c1ea871f0b5e 0x7d2045c32b035a 0x22c14f88f1009a)))))) (q (q (q (q (q (w 0x27c665808901de 0x1fb4408847108be 0xfec043818f0312 0xd9c1228159001e) (w 0x206c00086930006 0xcac03c8827006e 0xde00380711062 0x1363b086b900c5)) (q (w 0x1344a0832b0105 0xa8412480fb01fa 0xe9c10f88d31276 0x386c02a80070576) (w 0x7401b858d0d26 0x18e000803d0076 0x1c627e850104bd 0x3bc23e8bd71911))) (q (q (w 0x24c403884a712c2 0x1dbc3ce818f0ff2 0x17fc19586770ea2 0xe9c1e5821f0002) (w 0x15400382bb00fe 0x1c402688dc80e3 0x386c2c6806300fe 0x15400382bb006e)) (q (w 0xf400086930cea 0x208200ec01d0076 0x140c02340378762 0x15400382bb0002) (w 0x1c2ca8820807b 0x122442540638002 0xc487894b0312 0x19bc27a884880e3)))) (q (q (q (w 0x62400a831f1702 0x3ec392863f13f6 0x380c52283af14ba 0x7402f806d06aa) (w 0x15400382bb0542 0x434c803b03ae 0x39041b9859c802b 0x1c40008015008e)) (q (w 0x7401d803d00c6 0x3bc519880c802b 0x1f847208e030512 0x1c400a891712be) (w 0xec03180550576 0x1ca00ac01d000e 0x5403186991c36 0x45f98001003a))) (q (q (w 0x1ac4a64015803a 0xf600085ff0006 0x36543cc86fd0045 0x8e7db872b0cee) (w 0x16044ab805f035a 0x4195803d03ae 0x196400380550576 0xa9407f8990807b)) (q (w 0x254403b83af0d62 0x330c4b5829b00fa 0x140c320822d06f6 0x15400382bb0656) (w 0x1f8c02386810a9e 0x19c33b87390ede 0x5401e832b00a2 0x5601d801d0002))))) (q (q (q (q (w 0x19343b080251e81 0xcac0114025919a 0x23340eb8025122e 0x208448682fb035a) (w 0x165431e80511222 0xaec00a86930b1a 0x1c00e800100aa 0x16c00040158076)) (q (w 0x154003801503a2 0x1e1e7801a8003 0x3dc44c9815b02c9 0x390a00ac4e904d6) (w 0xdbc79e401d8066 0x3762011c1a31446 0x3e845e140258ada 0x54c7a4403b9a06))) (q (q (w 0x51413d804e807b 0x42a880478002 0x41a18da4809f 0x1441a1846080a3) (w 0xbb202ac96f0002 0xf24487405f8002 0x5444034063922a 0x140c0318f45031e)) (q (w 0x42c883ee80c7 0x3cdc17f88da80cf 0xc13d806300ce 0x7b42c8855500be) (w 0xffc16740638002 0x51447a81950aba 0x4005806304f6 0x1f5402a84a08017)))) (q (q (q (w 0xec6818bc31326 0x13c00582b309ce 0xb32005c0010aa2 0x41a189f70c6e) (w 0x13d44c980508077 0x136c005844a809f 0x27dc0cb80c680a3 0x15602884850016)) (q (w 0x272a031c0010059 0x20bc001882916ae 0x2c00985550b1a 0x15402882b503a2) (w 0x20cc34683c480cf 0x15400581d100ce 0x19e0008051056a 0x31a035c18504b1))) (q (q (w 0x415a86990976 0xbd426b806a80db 0x15545ee8f370b22 0x1ae00086750006) (w 0xc0358591121d 0x1c62c8890a80d7 0x3d2035c2b500d6 0x1244767842506ba)) (q (w 0x3f5446882ab05ea 0x1b4035818d125a 0x19c001800b03da 0x14415a80550026) (w 0x12ec512406b8002 0x42c889190d1a 0x1b415a807080db 0x1c60c6806680db))))))))) (q (q (q (q (q (q (q (q (w 0xb644688fd503d9 0x1b415a8071126e 0x4c028806700d6 0x3f7202ac00100aa) (w 0x2534496868d0976 0x14415a806b00aa 0x2e000800b0006 0x82028c5d7082d)) (q (w 0x71472740218002 0x117c24b40558002 0x1a4423685f91f26 0x19e00085570aba) (w 0x91a035c221026d 0x1b622a806f0512 0x71a037cca11cd9 0x37a448440718002))) (q (q (w 0x512039c8431216 0x1de00088330d42 0xc4400d8053154d 0x1444174053820e) (w 0x1a8203cc81b1052 0x5140838311000e 0x19d4320858d00f2 0xd84001800b0cb2)) (q (w 0x40f68591090a 0x1dc02984a4800f 0x16441b0800b0cb2 0x6a003c0070b1a) (w 0x55406e8aa702e6 0xd842c8800700a7 0x45422f40078576 0x42428493093a)))) (q (q (q (w 0x6340c1884700fb 0xd842c8805306c2 0x60c0d0884480a7 0x4a4494818d1236) (w 0x233c0f681d70b1a 0xc0038053123e 0x208413d8b98800f 0x2262029c0011e8a)) (q (w 0x14c414827b1d42 0x140c0c783550006 0x3f540a640538002 0x20e0c1884a80ff) (w 0x21e005859100a5 0x14413d84a30cb9 0xc04381d100f2 0x19040f680070936))) (q (q (w 0x1e6000858d0016 0x4cc09c812f07cd 0xc03c882904f6 0x164448a40798002) (w 0xb6c39687eb1c62 0x2c07c8fd503ae 0x201c11f8168810f 0x60c0c584fb1096)) (q (w 0xc043892d13b2 0x1e41aa800b0aa6 0x2e0f680070b1a 0x9ec0a8818f0ffd) (w 0x2a5a03cc0011042 0x75c13d840f146a 0x21e000806d074e 0x390c06481f300dd))))) (q (q (q (q (w 0x2c42968003013a 0x2261d381e280df 0x17402a806f0035 0x20cc3f68a970042) (w 0x8fc043800f105e 0xe9c29881d70692 0x1e404480ef00da 0x7b4005858d0b22)) (q (w 0x17454b4021800e 0x75c13d8135081e 0x291c000806d074e 0x1e404480ef0042) (w 0x16340f680070b22 0x61c0a8880e8043 0x9ec67f84a310aa 0xb2c40840558002))) (q (q (w 0x20cc34a80f10342 0x126c01081d100aa 0x86005858d000e 0x19c09981030405) (w 0x33fc02481891096 0x84414894d04f6 0x2c00380030b1a 0x1260c680218002)) (q (w 0x1e5c48581a100fd 0x2c00180490b22 0x7b400380211faa 0x24b40c1805680ab) (w 0x2c4a680210092 0x3bb2005c00300aa 0x29040998139025e 0x86000800b1036)))) (q (q (q (w 0x2c0c6805b11a1 0x63401040498042 0x68402c88de80ab 0x23340c1883d09d2) (w 0x236c02a88d10b22 0x2c46a80210092 0x1c001855503da 0x81401483d8800f)) (q (w 0x2e3a786fb00d2 0x1e000802d000d 0x442010c1cf1759 0x347400d402d8002) (w 0xce415340499a66 0x21400d40558002 0x4163405780f6 0x19e00082c880b3))) (q (q (w 0xb3a034c0010599 0x4157406f8002 0x1ee00082aa80f3 0xe1203fc0010559) (w 0x41d440858002 0x22e0008a40810f 0x10c2046c00107e9 0x422040918002)) (q (w 0x2660008462812f 0x51204dc0010955 0x414c409d8002 0x28e00084ba813f) (w 0x13e2052c00105b1 0x428240a78002 0x2b6000850a8157 0xf02058c0011835)))))) (q (q (q (q (q (w 0x42ab40b58002 0x2ee000855c816f 0x4ba05ec0010815 0x426b40bf8002) (w 0x31600082f48183 0x3aa064c00104f5 0x408e40d38002 0x30e00080c281ab)) (q (w 0x572059c0010165 0x40de40d78002 0x36e00081b881b3 0x10ea06ec00107b9) (w 0x40bd40df8002 0x38e00083b281c3 0x482006c0010019 0x420840e58002))) (q (q (w 0x3a600082d481cf 0xb82075c0010381 0x417840f18002 0x2bc41f381328003) (w 0x3d60598bd881e7 0x212058c0b11041 0x7d2042c31f034a 0x113400e40f7954a)) (q (w 0x121464485751622 0x32cc03e401d800e 0x40606c805881ff 0x40400d8119010d) (w 0x39603d82f901ca 0x2b400d80d900dd 0xd601a81c8815b 0xe5435080b30c79)))) (q (q (q (w 0xe5405540d98cea 0x12c02380c7000e 0x1c03a404b81b2 0x36620a863c80eb) (w 0x113441080c90271 0x3fe07f8075031a 0x364081c0c91ec9 0x16540f540d98cea)) (q (w 0x94407f80d9008e 0x3234100404781fe 0x366064818d105e 0x186400e81390401) (w 0xcc06c863d0d42 0x1d45888575089a 0xf2c242867513ee 0x102200ec007008e))) (q (q (w 0x1d603d804781ce 0x740818df51ec9 0xe840ee82da803b 0x75c25784ad01de) (w 0x13ec3f589dc81b3 0x75c16d80d90e5a 0x4402340d986aa 0x364468807b018a)) (q (w 0x136c6dd864101de 0x121424989f708be 0x74496892b0a9e 0x76003804b0006) (w 0x5a023cc1900d1 0xd5421782010baa 0x74063401783ae 0x4403a401d87be))))) (q (q (q (q (w 0x209c0c888288023 0x4440d4075800e 0x175c0eb843281b3 0x32413a821681cf) (w 0x1c2ff800300ea 0x22c1ef80d881df 0x634025801d01de 0x3be03188d081b3)) (q (w 0x24ac00e804b0322 0x1c00180d9125a 0xe545f1401d8126 0x63405980bd0182) (w 0x20bc350809c8097 0x12c32c8675072a 0x12e025801d0152 0xe54049c06311b5))) (q (q (w 0x172401a404b8096 0x13d4027803b0932 0xd600380ab000e 0x72201dc59510a1) (w 0x18dc05d804f812e 0x3660038d830926 0x3fe48a805f1041 0xd601a81890075)) (q (w 0x1c001805f042d 0x20a47a280f08077 0x2f401a80ff0076 0xd6001804b003a) (w 0x19c0e4866901a9 0x31403d8091012e 0xd201dc007014e 0x3245cc4035831a)))) (q (q (q (w 0xf2c0c78595105e 0x14e029801c80bf 0x18c024818f0ff1 0x22c0788007106a) (w 0xd4025805f00a6 0xf241d84035831a 0x1c0018939121a 0x12e0c883ea8093)) (q (w 0x140c49c8b570091 0x1ffa024c0070006 0x17fc05983b102a2 0x745ab818f018e) (w 0x1c01a85ff0156 0x17fc055800307d6 0x63405e8007006a 0x2ac025804880a7))) (q (q (w 0xd42ff801d017a 0x63400380530006 0x12e07480dc8093 0xde01b83b1119a) (w 0x2d5c414804b11a9 0xde00180370796 0x17fc055803b0cc9 0x63405e8037000e)) (q (w 0xde00e80350092 0xee1d8809d1041 0xc5ab809d1051 0xec04e80748093) (w 0x7405480030092 0x17fc01b86590d42 0x2c02025c675006a 0x29c14588d5151a))))))) (q (q (q (q (q (q (w 0x17fc28180490076 0x12c0c680070006 0x19d42ff86590d42 0xd600e8035006e) (w 0x31a01bc3b11219 0x1a64051803b804e 0x24cc01a8935003a 0x2ac01d4049806a)) (q (w 0x7449a80490bfe 0xb6a01dc007006a 0x25f44cf81a9004a 0x126c01a81d101f2) (w 0x2612012c355003a 0x4ec4858cdb03b6 0x24bc47481830762 0x141c284892b0a9e))) (q (q (w 0x7424d81d113b2 0x24b4012878f0fa6 0xec32080350006 0xf5c0634049800e) (w 0x242c7e983a1002e 0x276427d80491faa 0xec013849b03a2 0xd4001892d003a)) (q (w 0x5e01a893301de 0x82c0c180cb1791 0x27641aa87d30a0e 0x16c449788e9004a) (w 0x7424d81d100ca 0xc496892b0c82 0x1c01d8017006a 0x2e7c0108e30803b)))) (q (q (q (w 0x175c01d8a07133e 0x5c4958003125a 0x7446880c500f6 0x35aa010c007006a) (w 0x1f4c3c78c29010a 0x24b400e88d10042 0xec00b85b10006 0x5e00380351256)) (q (w 0xc2410b401d939e 0x741b6882e8043 0x5a012c0170576 0x16c00b40279bd2) (w 0xd40138924806b 0x9601a80250d5a 0x3cc09980bf0055 0x9e00381391a66))) (q (q (w 0x4034824b0391 0x631b800702c2 0xae003804f00b1 0x9a01dc08f0271) (w 0x95c00b40278192 0x543564049806a 0xc4a48fd5122a 0xd4013882f002e)) (q (w 0x13ec44c404b804a 0x3541cf8f8719ba 0x214427480150932 0xd5402580b30306) (w 0x9c417802501f2 0xd400b804902d6 0x20d40664025800e 0x1ec1d88101010e))))) (q (q (q (q (w 0x3dc033404b818a 0x1ec001809b05ce 0x94049404f818a 0xd60738025806a) (w 0x24e200ec01d0575 0x14e00388d3006a 0xa2c01a8bd11889 0xf344354035804a)) (q (w 0x664718820b0fc6 0x20840b586410b62 0xd5403a83b101ea 0x74413881b1052) (w 0x1c00b8003004a 0xd3453c8094803b 0x398c5cf81cf05ce 0x2dcc41388290bae))) (q (q (w 0x1ec0628bd902d6 0x9400b8003003a 0x8407a401d800e 0xc01285ff02d6) (w 0x2122010c007002e 0x5c6f4801d0306 0x325c1be405f800e 0x9429880731096)) (q (w 0x60c00b8de90006 0xec400e802100be 0x234c0288938803b 0xd2028c007004a) (w 0x17e32c80171bd2 0xe8418f81a5008d 0x6641fc851916a2 0x16c402f88d50bae)))) (q (q (q (w 0x9400e828b00a2 0x8432080170006 0x31400880e4803b 0x4e0098011803a) (w 0x1e440db83cd17e1 0xa1c3f18323083e 0x38cc71880950416 0x175c2a781991cc6)) (q (w 0x19042d88003123e 0x248448e80250026 0x233c00383550022 0x14a008c0630022) (w 0x220c01b40138006 0x209c07c8ddd0c4e 0x1f94396879f0102 0x2f640b58e310fd6))) (q (q (w 0xd5449c80130166 0x9400b88d30006 0x5a009c0070022 0xa4353401d81ea) (w 0x30145f8855b0ed6 0x204c396879108b6 0x82c3f587e3051e 0x14c41aa8dd91c66)) (q (w 0x1942d88641002e 0x398c783854f0bae 0x440128199075e 0x8401d881a8043) (w 0x947318f070162 0x136c00980050022 0x2cc00b8531003a 0x28a461440298072)))))) (q (q (q (q (q (w 0x19c0d2831f1d72 0x126431b80bb0712 0x5c01284e91bda 0x136c0108082806f) (w 0x252010c0170a62 0x27841fc819903aa 0x845e688d711aa 0xa40598003006e)) (q (w 0x5c298801d09b6 0x4c0028011004a 0x37b418f8000803b 0xa2c01a8c4509d2) (w 0xc29884db004a 0xf4c4c24001802e 0x2cf41fc8cbf01da 0x175c2a78e631312))) (q (q (w 0xc00088d711aa 0x4c2d88641000a 0xa2c298804909b6 0x5c00e8011004a) (w 0x994419400180c6 0x2cc41980e10002 0x2cc47a40118002 0x31ac0068c908027)) (q (w 0x121421a886f1912 0x3600380030576 0x125c00bc5f908bd 0x36c31b807f0462) (w 0x2cc06b806f00ce 0x2dc00b80e2803b 0x1ecc4798b7c802f 0x43c3a8876f0f3a)))) (q (q (q (w 0xc7c0468017034a 0x3bd44088389003a 0x153c00683a70312 0x2f441380031052) (w 0x2094229881b0026 0x20441783b11042 0x1c0598011072a 0x4600880b319fe)) (q (w 0x257c5ec80c1018d 0x400881250166 0x2cc2988cd28027 0x2e41a540178cb2) (w 0x1640378c8900fe 0x203c20080070166 0x37a40aa8855030e 0x860008659090a))) (q (q (w 0xa5c11880551b81 0x73c00f803f0526 0xe9c0c58ee3101e 0x5c49b80211252) (w 0x4c1ca83b11232 0x237c4a6819500e2 0x400880b30006 0x5e0c680108027)) (q (w 0x7e05980131cbe 0x2b41d583370039 0x7600380b30762 0xec400b8cff1215) (w 0x8ba010c0130166 0x9667f8659024a 0x5b443b8113146d 0xa4c13c80410baa))))) (q (q (q (q (w 0xc7c0468369015e 0x642a7892f003a 0x24b41ca89330b62 0x2cc67f892b0006) (w 0x73c06380070002 0xe9c0c58ee31006 0x24b4012891b01f2 0xc00b8cff11a2)) (q (w 0x4c0088125000a 0x841e5801f0166 0x2572002c0070096 0x4600089190b2a) (w 0x4e41080df1229 0x20bc00bc0c901e5 0x63400880130b2a 0x13a00cc1170027))) (q (q (w 0x1ac016401d86ce 0x242a00fc691013e 0xf92009c0190026 0x21c1b28d810062) (w 0x1a4c04880990056 0x7400280c500f6 0x33c0084019814a 0x1a5c011401d8026)) (q (w 0x740098011122a 0xcc068880e8023 0x185c30c818f005e 0x2ec04e84951912) (w 0x6541e588330192 0x6340038001126e 0x4e0088001126e 0x2a2a00ec68f0145)))) (q (q (q (w 0x14ac0758009008a 0xaec00683bf00fa 0x81a004c693009a 0x2c357805d0302) (w 0x3ec00f872d0e0a 0x1fb43d28a0701fa 0x1b47e483a70112 0xc41481d70012)) (q (w 0x209c41588251036 0x1410f83cb01be 0x37c3364009800e 0x6400980110012) (w 0x246a004c0050026 0xc4968fd50086 0x740c688d109b6 0x4c00481250796))) (q (q (w 0x49406380050022 0x1400980190012 0x441e583fc8013 0x16c00280070012) (w 0x1400383fc8013 0x441e580090017 0x27433480768013 0x20cc06480d900de)) (q (w 0x40ca80090bfe 0x246449b818d000a 0xf42b7400d8002 0x34c06183b700ae) (w 0x28c4007852d1b26 0x804063800f847e 0x75c2d88b410baa 0x1414588270a9e)))))))) (q (q (q (w 0x2ac0634011800e 0xc4148011017a 0x4600385ff002e 0x1e44d38d330035) (w 0x2f426580b50c6e 0xc47a80d911aa 0x44469881b0116 0x17fc0058007000a)) (q (w 0x46031800d0012 0x33c00080271065 0x634008c0110162 0x4c05080c68027) (w 0x5f4008800d024a 0x3c03040178022 0x60c5a088470baa 0xc496854f03ae))) (q (w 0x4c49588d10b62 0x5c00680110516 0x18c00380050012 0x2152001c01102fa) (w 0x33c0008183002a 0x17fc00580030022 0x17fc00540018012 0x83cb0012)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h32 h44 h52 h58 h59 h64 h74 h79 h96 h106 h108 h116 h122 h123 h124 h188
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2739455 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3908,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1011 u28 28) u52 52),(R u37 Z1908 37),Z2862⟩,⟨⟨Z178,Z4006,Z178,Z178⟩,(R u32 Z1191 32),(R u57 Z2080 57),(R Z3237 u59 59)⟩,⟨⟨(R Z534 u15 15),Z4099,(R Z534 u15 15),(R Z534 u15 15)⟩,(R u124 Z1436 124),Z2387,Z3512⟩,⟨(R u79 Z776 79),(R u101 (R u65 Z1692 65) 101),(R u116 Z2630 116),Z3758⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3928,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1960 37),(R u57 Z2924 57)⟩,⟨⟨Z290,Z4026,Z290,Z290⟩,(R u57 Z1239 57),(R (R Z2191 u44 44) u59 59),(R Z3314 u96 96)⟩,⟨⟨Z558,Z4127,Z558,Z558⟩,(R u32 Z1501 32),Z2420,Z3570⟩,⟨(R u85 (R u65 Z873 65) 85),Z1765,(R u37 (R u21 Z2716 21) 37),Z3789⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3948,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1102,(R u101 Z2000 101),(R u57 Z3106 57)⟩,⟨⟨Z386,Z4045,Z386,Z386⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2310 101),Z3341⟩,⟨⟨(R u79 Z647 79),Z4146,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1544,(R Z2482 u108 108),Z3620⟩,⟨Z926,Z1811,Z2777,Z3835⟩⟩,⟨⟨⟨Z150,Z3986,Z150,Z150⟩,(R u21 Z1144 21),Z2044,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z462,Z4079,Z462,Z462⟩,Z1375,(R u106 Z2362 106),Z3433⟩,⟨(R (R Z723 u74 74) u80 80),(R u79 Z1595 79),(R u116 Z2579 116),Z3666⟩,⟨Z959,(R u116 Z1856 116),Z2823,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3913,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1015 u28 28) u52 52),(R u101 Z1932 101),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z182,Z4010,Z182,Z182⟩,(R u32 Z1199 32),(R u121 (R u106 Z2100 106) 121),(R Z3262 u123 123)⟩,⟨⟨(R u79 Z543 79),Z4104,(R u79 Z543 79),(R u79 Z543 79)⟩,(R u21 Z1452 21),Z2399,Z3519⟩,⟨(R u32 (R u16 Z793 16) 32),Z1712,(R u124 (R u116 Z2681 116) 124),Z3763⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3933,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1065 85),(R u37 Z1972 37),(R u57 Z2928 57)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4030,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u57 Z1251 57),(R Z2196 u59 59),Z3321⟩,⟨⟨(R u16 Z570 16),Z4132,(R u16 Z570 16),(R u16 Z570 16)⟩,(R u32 Z1512 32),(R u79 Z2426 79),Z3577⟩,⟨Z896,Z1774,(R u101 (R u85 Z2742 85) 101),Z3816⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3953,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1107 85),Z2017,(R u57 Z3118 57)⟩,⟨⟨(R Z401 u80 80),Z4051,(R Z401 u80 80),(R Z401 u80 80)⟩,(R (R Z1337 u74 74) u122 122),Z2325,Z3372⟩,⟨⟨(R Z669 u69 69),Z4150,(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1548 u96 96),(R (R Z2486 u80 80) u108 108),Z3641⟩,⟨Z932,Z1817,Z2794,Z3841⟩⟩,⟨⟨⟨Z157,Z3992,Z157,Z157⟩,(R u85 Z1158 85),Z2048,Z3200⟩,⟨⟨Z476,Z4085,Z476,Z476⟩,(R Z1390 u123 123),(R u106 Z2368 106),Z3447⟩,⟨(R u79 Z764 79),(R u79 Z1599 79),(R Z2592 u122 122),Z3689⟩,⟨Z971,(R u37 Z1885 37),Z2832,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3918,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u116 Z1031 116),(R u101 Z1937 101),Z2888⟩,⟨⟨Z190,Z4016,Z190,Z190⟩,Z1205,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3293⟩,⟨⟨Z547,Z4108,Z547,Z547⟩,(R u85 Z1481 85),Z2411,Z3525⟩,⟨(R u16 (R Z799 u15 15) 16),(R Z1734 u42 42),(R u124 (R u116 Z2687 116) 124),Z3776⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3938,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1986 101),(R u121 Z2941 121)⟩,⟨⟨(R u79 Z335 79),Z4036,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u121 Z1274 121),(R (R Z2220 u108 108) u123 123),Z3326⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z4136,(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,Z1517,Z2435,Z3602⟩,⟨Z901,Z1787,Z2764,Z3826⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3957,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1111 85),Z2025,(R u121 Z3138 121)⟩,⟨⟨(R Z405 u80 80),Z4056,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1341,Z2343,Z3401⟩,⟨⟨Z705,Z4155,Z705,Z705⟩,(R u32 Z1557 32),Z2511,Z3653⟩,⟨Z941,Z1825,Z2798,Z3868⟩⟩,⟨⟨⟨Z161,Z3998,Z161,Z161⟩,(R u85 Z1168 85),Z2053,(R Z3209 u122 122)⟩,⟨⟨Z515,Z4089,Z515,Z515⟩,Z1422,(R u106 Z2372 106),Z3491⟩,⟨(R u79 Z768 79),(R u32 (R u16 Z1614 16) 32),(R (R Z2616 u52 52) u59 59),Z3719⟩,⟨Z983,(R u101 Z1892 101),Z2842,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3923,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1044 21),(R u101 Z1941 101),(R u116 Z2903 116)⟩,⟨⟨Z284,Z4021,Z284,Z284⟩,Z1224,(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),(R u124 Z3301 124)⟩,⟨⟨Z554,Z4113,Z554,Z554⟩,(R u85 Z1490 85),(R u79 Z2415 79),Z3563⟩,⟨(R u21 (R u1 Z847 1) 21),(R u106 Z1755 106),(R u124 (R u116 Z2693 116) 124),Z3783⟩⟩,⟨⟨⟨Z88,Z3943,Z88,Z88⟩,(R u21 Z1080 21),(R u101 Z1996 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u79 Z346 79),Z4041,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1288,(R u37 Z2278 37),Z3333⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z4141,(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,Z1532,Z2463,Z3615⟩,⟨Z920,Z1800,Z2768,Z3830⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3982,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1131 21),Z2031,Z3158⟩,⟨⟨(R u65 Z443 65),Z4060,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1365 u28 28) u59 59),(R u106 Z2356 106),Z3424⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4161,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,Z1566,(R (R Z2562 u52 52) u58 58),Z3660⟩,⟨Z946,(R (R Z1842 u44 44) u52 52),Z2812,Z3876⟩⟩,⟨⟨⟨Z173,Z4002,Z173,Z173⟩,Z1180,Z2058,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z522,Z4093,Z522,Z522⟩,(R u124 Z1429 124),Z2379,Z3505⟩,⟨(R (R u79 Z772 79) u80 80),(R u37 (R u1 Z1666 1) 37),(R Z2620 u59 59),Z3742⟩,⟨Z990,(R u101 (R Z1904 u69 69) 101),Z2852,Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3909,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1012 u52 52),(R u37 Z1910 37),Z2863⟩,⟨⟨Z179,Z4007,Z179,Z179⟩,(R u32 Z1193 32),(R u57 Z2083 57),(R Z3258 u123 123)⟩,⟨⟨(R u79 Z539 79),Z4100,(R u79 Z539 79),(R u79 Z539 79)⟩,(R u124 Z1440 124),Z2388,Z3514⟩,⟨(R u32 (R u16 Z789 16) 32),(R u101 (R u65 Z1698 65) 101),(R Z2646 u123 123),Z3759⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3930,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1060 85),(R u37 Z1969 37),(R u57 Z2925 57)⟩,⟨⟨Z291,Z4027,Z291,Z291⟩,(R u57 Z1242 57),(R (R Z2193 u44 44) u59 59),Z3317⟩,⟨⟨Z562,Z4128,Z562,Z562⟩,(R u32 Z1504 32),(R u79 Z2421 79),Z3572⟩,⟨(R u85 (R u65 Z875 65) 85),Z1770,(R u37 (R u21 Z2719 21) 37),Z3791⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3949,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1103 85),Z2009,(R u57 Z3111 57)⟩,⟨⟨Z391,Z4046,Z391,Z391⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2311 101),Z3352⟩,⟨⟨(R u79 Z648 79),Z4147,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1545,(R (R Z2483 u80 80) u108 108),Z3632⟩,⟨Z927,Z1812,Z2778,Z3837⟩⟩,⟨⟨⟨Z151,Z3989,Z151,Z151⟩,Z1154,Z2045,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z465,Z4080,Z465,Z465⟩,Z1378,Z2365,Z3436⟩,⟨(R u79 Z761 79),(R u79 Z1596 79),(R u116 Z2580 116),Z3668⟩,⟨Z962,(R u116 Z1860 116),Z2824,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3914,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1021,(R u101 Z1933 101),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z184,Z4013,Z184,Z184⟩,(R u32 Z1200 32),(R u121 Z2102 121),(R Z3263 u123 123)⟩,⟨⟨(R u79 Z544 79),Z4105,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1470,(R Z2404 u15 15),Z3521⟩,⟨(R u32 (R u16 Z794 16) 32),Z1724,(R u124 (R u116 Z2682 116) 124),Z3764⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3934,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1066 85),(R u37 Z1974 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u79 Z331 79),Z4032,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u121 Z1265 121),Z2211,Z3322⟩,⟨⟨(R u16 Z576 16),Z4133,(R u16 Z576 16),(R u16 Z576 16)⟩,(R u32 Z1513 32),(R u79 Z2427 79),Z3578⟩,⟨Z897,Z1775,(R u101 (R u85 Z2745 85) 101),Z3820⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3954,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1108 85),Z2019,(R u57 Z3124 57)⟩,⟨⟨Z402,Z4052,Z402,Z402⟩,(R (R Z1338 u74 74) u122 122),Z2329,Z3384⟩,⟨⟨Z671,Z4152,Z671,Z671⟩,(R Z1550 u96 96),(R (R Z2487 u80 80) u108 108),Z3644⟩,⟨Z933,Z1818,Z2795,Z3854⟩⟩,⟨⟨⟨Z158,Z3993,Z158,Z158⟩,(R u85 Z1159 85),Z2050,(R Z3205 u122 122)⟩,⟨⟨(R Z481 u42 42),Z4086,(R Z481 u42 42),(R Z481 u42 42)⟩,(R Z1391 u123 123),Z2369,Z3470⟩,⟨(R u79 Z765 79),(R Z1601 u96 96),Z2594,Z3690⟩,⟨Z980,(R u37 (R Z1888 u5 5) 37),Z2837,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3920,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u116 Z1033 116),(R u101 Z1938 101),Z2893⟩,⟨⟨Z191,Z4017,Z191,Z191⟩,Z1214,(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),(R u124 Z3295 124)⟩,⟨⟨Z548,Z4109,Z548,Z548⟩,(R u85 Z1482 85),(R u79 Z2412 79),Z3534⟩,⟨Z830,(R Z1737 u42 42),(R u124 (R u116 Z2688 116) 124),Z3778⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3939,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1076,(R u101 Z1987 101),(R u121 Z2942 121)⟩,⟨⟨Z336,Z4037,Z336,Z336⟩,(R u121 Z1277 121),(R (R Z2221 u108 108) u123 123),Z3327⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z4137,(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,Z1518,Z2437,Z3603⟩,⟨Z903,Z1796,Z2765,Z3827⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3959,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1112 85),Z2028,(R u121 Z3143 121)⟩,⟨⟨(R u1 Z408 1),Z4057,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1358,Z2345,Z3412⟩,⟨⟨Z706,Z4158,Z706,Z706⟩,(R u32 Z1558 32),Z2537,Z3654⟩,⟨Z943,Z1831,Z2802,Z3873⟩⟩,⟨⟨⟨Z162,Z3999,Z162,Z162⟩,(R u85 Z1169 85),Z2054,(R Z3210 u122 122)⟩,⟨⟨Z516,Z4090,Z516,Z516⟩,Z1423,(R u106 Z2373 106),Z3495⟩,⟨(R u79 Z769 79),(R u32 (R u16 Z1620 16) 32),(R Z2617 u52 52),Z3721⟩,⟨Z984,(R u101 Z1894 101),Z2849,Z3899⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3924,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1045 21),Z1957,(R u116 Z2904 116)⟩,⟨⟨Z285,Z4022,Z285,Z285⟩,(R Z1229 u96 96),Z2170,(R u124 Z3302 124)⟩,⟨⟨(R u79 Z555 79),Z4124,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u85 Z1493 85),Z2416,Z3564⟩,⟨(R u21 (R u1 Z849 1) 21),(R u106 Z1756 106),(R u116 Z2696 116),Z3784⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3944,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1081 21),(R u101 Z1997 101),(R u124 (R u116 Z3096 116) 124)⟩,⟨⟨(R Z349 u69 69),Z4042,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1296,(R u37 Z2281 37),Z3335⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z4142,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,Z1533,Z2464,Z3616⟩,⟨Z921,Z1808,Z2770,Z3831⟩⟩,⟨⟨⟨Z139,Z3983,Z139,Z139⟩,(R u21 Z1133 21),Z2033,Z3178⟩,⟨⟨(R u65 Z446 65),Z4061,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1366 u28 28) u59 59),Z2358,Z3427⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4163,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,Z1571,(R (R Z2563 u52 52) u58 58),Z3661⟩,⟨Z954,(R (R Z1843 u44 44) u52 52),Z2813,Z3877⟩⟩,⟨⟨⟨Z174,Z4003,Z174,Z174⟩,Z1182,Z2060,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z528,Z4094,Z528,Z528⟩,(R u124 Z1430 124),Z2382,Z3508⟩,⟨(R (R u79 Z773 79) u80 80),(R u37 (R u1 Z1672 1) 37),(R u116 Z2623 116),Z3745⟩,⟨Z992,Z1905,Z2855,Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3910,(R u1 Z11 1),(R u1 Z11 1)⟩,(R (R Z1013 u28 28) u52 52),(R u37 Z1911 37),Z2875⟩,⟨⟨Z180,Z4008,Z180,Z180⟩,Z1195,(R u121 (R u106 Z2093 106) 121),(R Z3259 u123 123)⟩,⟨⟨Z541,Z4101,Z541,Z541⟩,(R Z1441 u96 96),Z2390,Z3515⟩,⟨(R u16 Z790 16),(R u101 (R u65 Z1703 65) 101),(R u124 (R u116 Z2675 116) 124),Z3761⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3931,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1062 85),(R u37 Z1970 37),(R u57 Z2926 57)⟩,⟨⟨Z293,Z4028,Z293,Z293⟩,(R u57 Z1245 57),(R (R Z2194 u44 44) u59 59),Z3318⟩,⟨⟨Z565,Z4129,Z565,Z565⟩,Z1507,(R u79 Z2424 79),Z3574⟩,⟨Z883,Z1771,(R u37 (R u21 Z2720 21) 37),Z3792⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3951,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1104 85),Z2011,(R u57 Z3112 57)⟩,⟨⟨Z392,Z4048,Z392,Z392⟩,Z1319,(R u101 Z2317 101),Z3357⟩,⟨⟨(R u79 Z656 79),Z4148,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1546,(R (R Z2484 u80 80) u108 108),Z3635⟩,⟨Z929,Z1813,Z2790,Z3839⟩⟩,⟨⟨⟨Z155,Z3990,Z155,Z155⟩,(R u85 Z1156 85),Z2046,Z3192⟩,⟨⟨Z471,Z4083,Z471,Z471⟩,Z1384,(R u106 Z2366 106),Z3439⟩,⟨(R u79 Z762 79),Z1597,(R u116 Z2583 116),Z3670⟩,⟨Z967,(R Z1866 u108 108),Z2829,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3916,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u116 Z1022 116),(R u101 Z1934 101),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z185,Z4014,Z185,Z185⟩,Z1201,(R u121 Z2106 121),(R u124 Z3291 124)⟩,⟨⟨(R u79 Z545 79),Z4106,(R u79 Z545 79),(R u79 Z545 79)⟩,(R u85 Z1475 85),(R Z2406 u15 15),Z3522⟩,⟨(R u32 (R u16 Z796 16) 32),Z1725,(R u124 (R u116 Z2684 116) 124),Z3773⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3935,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1068 85),Z1983,(R u121 Z2939 121)⟩,⟨⟨Z332,Z4033,Z332,Z332⟩,(R u121 Z1268 121),(R (R Z2217 u108 108) u123 123),Z3323⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4134,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u32 Z1515 32),(R u79 Z2428 79),Z3579⟩,⟨Z898,Z1782,(R u101 (R u85 Z2746 85) 101),Z3823⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3955,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1109 85),Z2022,(R u121 Z3132 121)⟩,⟨⟨(R Z403 u80 80),Z4053,(R Z403 u80 80),(R Z403 u80 80)⟩,(R (R Z1339 u74 74) u122 122),Z2332,Z3385⟩,⟨⟨Z678,Z4153,Z678,Z678⟩,Z1553,Z2488,Z3645⟩,⟨Z934,Z1819,Z2796,Z3861⟩⟩,⟨⟨⟨Z159,Z3994,Z159,Z159⟩,(R u85 Z1166 85),Z2051,(R Z3206 u122 122)⟩,⟨⟨(R Z484 u42 42),Z4087,(R Z484 u42 42),(R Z484 u42 42)⟩,(R Z1392 u123 123),Z2370,Z3488⟩,⟨(R u79 Z766 79),(R u32 Z1608 32),Z2613,Z3716⟩,⟨Z981,(R u101 Z1889 101),Z2840,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3921,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u116 Z1034 116),(R u101 Z1939 101),(R u116 Z2896 116)⟩,⟨⟨Z247,Z4018,Z247,Z247⟩,Z1218,(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),(R u124 Z3296 124)⟩,⟨⟨(R u79 Z550 79),Z4110,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u85 Z1484 85),Z2413,Z3540⟩,⟨(R u21 (R u1 Z836 1) 21),(R u106 Z1749 106),(R u124 (R u116 Z2690 116) 124),Z3780⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3941,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1077 21),(R u101 Z1988 101),(R u121 Z2943 121)⟩,⟨⟨(R u79 Z343 79),Z4038,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u121 Z1280 121),(R Z2222 u123 123),Z3328⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4139,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,Z1519,(R u16 Z2439 16),Z3613⟩,⟨Z906,Z1797,Z2766,Z3828⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3960,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1129,Z2029,(R u121 Z3144 121)⟩,⟨⟨(R u1 Z414 1),Z4058,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1363 u28 28) u59 59),Z2349,Z3417⟩,⟨⟨Z707,Z4159,Z707,Z707⟩,(R u32 Z1560 32),Z2541,Z3656⟩,⟨Z944,(R (R Z1839 u44 44) u52 52),Z2806,Z3874⟩⟩,⟨⟨⟨Z163,Z4000,Z163,Z163⟩,(R u85 Z1170 85),Z2055,Z3211⟩,⟨⟨Z520,Z4091,Z520,Z520⟩,(R u124 Z1424 124),(R u106 Z2374 106),Z3500⟩,⟨(R u79 Z770 79),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R Z2618 u52 52) u59 59),Z3722⟩,⟨Z985,(R u101 Z1895 101),Z2850,Z3900⟩⟩⟩,⟨⟨⟨⟨Z35,Z3926,Z35,Z35⟩,(R u21 Z1046 21),Z1958,Z2909⟩,⟨⟨Z287,Z4024,Z287,Z287⟩,(R Z1230 u96 96),Z2181,Z3304⟩,⟨⟨(R u79 Z556 79),Z4125,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1496,(R u79 Z2417 79),Z3566⟩,⟨(R u85 (R u65 Z862 65) 85),(R u106 Z1758 106),Z2700,Z3786⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3945,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1083 21),(R u101 Z1998 101),(R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124)⟩,⟨⟨(R u16 Z358 16),Z4043,(R u16 Z358 16),(R u16 Z358 16)⟩,(R (R Z1310 u28 28) u58 58),(R u37 Z2291 37),Z3337⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z4143,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,Z1536,Z2469,Z3617⟩,⟨Z923,Z1809,Z2771,Z3832⟩⟩,⟨⟨⟨Z141,Z3984,Z141,Z141⟩,(R u21 Z1140 21),Z2035,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4063,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1368,Z2359,Z3428⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z4164,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,(R u79 Z1591 79),(R (R Z2565 u52 52) u58 58),Z3663⟩,⟨Z956,(R (R Z1844 u44 44) u52 52),Z2814,Z3879⟩⟩,⟨⟨⟨Z175,Z4004,Z175,Z175⟩,(R u32 Z1187 32),Z2064,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z532,Z4095,Z532,Z532⟩,Z1434,Z2383,Z3509⟩,⟨(R (R u79 Z774 79) u80 80),(R u37 (R u1 Z1677 1) 37),(R u116 Z2626 116),Z3752⟩,⟨Z995,(R u37 Z1906 37),Z2856,Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3911,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1014 u28 28) u52 52),(R u37 Z1913 37),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z181,Z4009,Z181,Z181⟩,(R u32 Z1197 32),(R u121 (R u106 Z2096 106) 121),(R Z3260 u123 123)⟩,⟨⟨Z542,Z4102,Z542,Z542⟩,(R u21 Z1449 21),Z2394,Z3517⟩,⟨(R u32 (R u16 Z791 16) 32),(R u101 (R u65 Z1704 65) 101),(R u124 (R u116 Z2678 116) 124),Z3762⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3932,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1064 85),(R u37 Z1971 37),(R u57 Z2927 57)⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z4029,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R u57 Z1248 57),(R (R Z2195 u44 44) u59 59),Z3319⟩,⟨⟨(R u16 Z566 16),Z4131,(R u16 Z566 16),(R u16 Z566 16)⟩,(R u32 Z1511 32),Z2425,Z3575⟩,⟨Z894,Z1773,(R u101 (R u85 Z2736 85) 101),Z3810⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3952,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1105 85),Z2016,(R u57 Z3117 57)⟩,⟨⟨(R Z400 u80 80),Z4049,(R Z400 u80 80),(R Z400 u80 80)⟩,(R Z1336 u122 122),(R u101 Z2320 101),Z3359⟩,⟨⟨(R u79 Z657 79),Z4149,(R u79 Z657 79),(R u79 Z657 79)⟩,(R Z1547 u96 96),(R Z2485 u80 80),Z3639⟩,⟨Z930,Z1814,Z2793,Z3840⟩⟩,⟨⟨⟨Z156,Z3991,Z156,Z156⟩,(R u85 Z1157 85),Z2047,Z3193⟩,⟨⟨Z473,Z4084,Z473,Z473⟩,(R Z1389 u123 123),(R u106 Z2367 106),Z3443⟩,⟨(R u79 Z763 79),(R u79 Z1598 79),Z2586,Z3680⟩,⟨Z970,(R u37 Z1876 37),Z2830,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3917,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u116 Z1025 116),(R u101 Z1936 101),(R u116 Z2886 116)⟩,⟨⟨Z187,Z4015,Z187,Z187⟩,(R u32 Z1202 32),(R u106 Z2148 106),Z3292⟩,⟨⟨Z546,Z4107,Z546,Z546⟩,(R u85 Z1478 85),Z2409,Z3524⟩,⟨(R u32 (R u16 Z797 16) 32),Z1728,(R u116 Z2685 116),Z3775⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3936,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1069 85),(R u101 Z1985 101),(R u121 Z2940 121)⟩,⟨⟨(R u79 Z334 79),Z4034,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u121 Z1271 121),(R (R Z2219 u108 108) u123 123),Z3325⟩,⟨⟨Z599,Z4135,Z599,Z599⟩,(R u32 Z1516 32),Z2429,Z3591⟩,⟨Z899,Z1785,Z2753,Z3825⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3956,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1110 85),Z2023,(R u121 Z3137 121)⟩,⟨⟨(R Z404 u80 80),Z4055,(R Z404 u80 80),(R Z404 u80 80)⟩,(R (R Z1340 u74 74) u122 122),Z2339,Z3397⟩,⟨⟨(R u16 Z684 16),Z4154,(R u16 Z684 16),(R u16 Z684 16)⟩,(R u32 Z1554 32),(R u57 Z2490 57),Z3652⟩,⟨Z936,Z1822,Z2797,Z3866⟩⟩,⟨⟨⟨Z160,Z3997,Z160,Z160⟩,(R u85 Z1167 85),Z2052,(R Z3207 u122 122)⟩,⟨⟨Z512,Z4088,Z512,Z512⟩,(R Z1393 u123 123),Z2371,Z3489⟩,⟨(R u79 Z767 79),(R u32 (R u16 Z1609 16) 32),(R (R Z2615 u52 52) u59 59),Z3718⟩,⟨Z982,(R u101 Z1891 101),Z2841,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3922,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1036,(R u101 Z1940 101),(R u116 Z2902 116)⟩,⟨⟨(R Z272 u5 5),Z4020,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1220,(R (R u106 (R Z2168 u74 74) 106) u122 122),Z3298⟩,⟨⟨(R u79 Z551 79),Z4112,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u85 Z1487 85),Z2414,Z3546⟩,⟨(R u21 (R u1 Z842 1) 21),(R u106 Z1753 106),(R u124 (R u116 Z2691 116) 124),Z3782⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3942,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u21 Z1078 21),(R u101 Z1995 101),(R u121 Z2944 121)⟩,⟨⟨(R u79 Z344 79),Z4040,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1282,Z2276,Z3331⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4140,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,Z1525,(R (R Z2456 u44 44) u64 64),Z3614⟩,⟨Z908,Z1798,Z2767,Z3829⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3981,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1130 21),Z2030,Z3155⟩,⟨⟨Z429,Z4059,Z429,Z429⟩,(R (R Z1364 u28 28) u59 59),(R Z2351 u42 42),Z3418⟩,⟨⟨Z717,Z4160,Z717,Z717⟩,(R u32 Z1562 32),Z2560,Z3658⟩,⟨Z945,(R Z1841 u52 52),Z2811,Z3875⟩⟩,⟨⟨⟨Z172,Z4001,Z172,Z172⟩,(R u85 Z1171 85),Z2057,Z3231⟩,⟨⟨Z521,Z4092,Z521,Z521⟩,Z1428,Z2375,Z3501⟩,⟨(R (R u79 Z771 79) u80 80),Z1659,(R (R Z2619 u52 52) u59 59),Z3724⟩,⟨Z989,(R u101 Z1896 101),Z2851,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3927,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1053 21),(R u37 Z1959 37),(R u57 Z2923 57)⟩,⟨⟨Z288,Z4025,Z288,Z288⟩,Z1235,Z2188,(R u124 Z3307 124)⟩,⟨⟨(R u79 Z557 79),Z4126,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1500,(R u79 Z2418 79),Z3568⟩,⟨(R u85 (R u65 Z868 65) 85),Z1761,(R u37 (R u21 Z2710 21) 37),Z3787⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3947,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1085 21),(R u101 Z1999 101),Z3105⟩,⟨⟨Z376,Z4044,Z376,Z376⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2304 101),Z3339⟩,⟨⟨(R u79 Z645 79),Z4144,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1543,Z2475,Z3619⟩,⟨Z924,Z1810,Z2776,Z3833⟩⟩,⟨⟨⟨Z149,Z3985,Z149,Z149⟩,(R u21 Z1142 21),Z2042,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z455 u74 74),Z4064,(R Z455 u74 74),(R Z455 u74 74)⟩,Z1373,(R u106 Z2361 106),Z3432⟩,⟨⟨(R Z721 u80 80),Z4167,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1592,(R (R Z2567 u52 52) u58 58),Z3665⟩,⟨Z957,Z1848,Z2815,Z3880⟩⟩,⟨⟨⟨Z176,Z4005,Z176,Z176⟩,Z1189,(R u57 Z2076 57),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z533 u15 15),Z4096,(R Z533 u15 15),(R Z533 u15 15)⟩,(R u124 Z1435 124),Z2385,Z3510⟩,⟨(R (R u79 Z775 79) u80 80),(R u37 (R u1 Z1678 1) 37),(R u116 Z2627 116),Z3756⟩,⟨(R Z1010 u28 28),(R u37 Z1907 37),Z2859,Z3906⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
