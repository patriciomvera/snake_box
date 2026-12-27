import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2742652 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15302418532) (lf 57349) (lf 57349)) (lf 1333088032240467976) (lf 14094467220) (lf 3490067)) (node (lf 84122371432583) (lf 1387137825643986964) (lf 1585320401457348640) (lf 3342661)) (node (lf 10268876947) (lf 56630151028807) (lf 62129722662989) (lf 3441009)) (node (lf 85837127663781805736230924) (lf 1695823) (lf 2056315) (lf 10469859356))) (node (node (node (lf 2483101701) (lf 131954818023496) (lf 2483101701) (lf 2483101701)) (lf 1417261) (lf 1794139) (lf 3293473)) (node (lf 1155085) (lf 16711491737) (lf 130307497435301) (lf 3342667)) (node (lf 47830433718279) (lf 118211393151111) (lf 9298240007368015970476) (lf 3416479)) (node (lf 1297089471455658000) (lf 13893165199) (lf 1711436586065559612) (lf 15301640227))) (node (node (node (lf 1543577607) (lf 15772418144) (lf 1543577607) (lf 1543577607)) (lf 4228243495) (lf 68725718491165) (lf 3260715)) (node (lf 13892968591) (lf 68723570745373) (lf 1071984270166999238) (lf 3211615)) (node (lf 10330320810210796666888) (lf 128107132035209) (lf 140203773452495) (lf 109960827043856)) (node (lf 55528894275589) (lf 123709085573321) (lf 2089185) (lf 13087604776))) (node (node (node (lf 7305658333200028598407) (lf 138553901154406) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11216124826914795126800) (lf 15101321431) (lf 3408183)) (node (lf 12013707411) (lf 55530505183301) (lf 136904835899593) (lf 3359079)) (node (lf 12550627475) (lf 1053962173398220994) (lf 1085498367919587536) (lf 126454038577176)) (node (lf 2751782919) (lf 8855446076609906933904) (lf 3293443) (lf 123157382692916)))) (node (node (node (node (lf 1106053) (lf 16107724912) (lf 1106053) (lf 1106053)) (lf 483373) (lf 47834326425623) (lf 3408153)) (node (lf 110512261111943) (lf 4228177943) (lf 15101313232) (lf 3342663)) (node (lf 86321931657349) (lf 56630687948871) (lf 62129722466349) (lf 3539313)) (node (lf 10537353364) (lf 6375989319) (lf 8523833435) (lf 139648446742556))) (node (node (node (lf 4630814725) (lf 123159664394326) (lf 4630814725) (lf 4630814725)) (lf 7315267629) (lf 8255135771) (lf 3211559)) (node (lf 112710479093893) (lf 4094124059) (lf 1062975421309026468) (lf 3359063)) (node (lf 10268893331) (lf 8486430125394151096454) (lf 62129856897103) (lf 3539325)) (node (lf 811043) (lf 8781650092566125265038) (lf 2089087) (lf 1335403))) (node (node (node (lf 4764917767) (lf 139653010145376) (lf 4764917767) (lf 4764917767)) (lf 7449600047) (lf 53332690034775) (lf 3506479)) (node (lf 82209907429036952849055752) (lf 8523341871) (lf 1071983720075411622) (lf 3440993)) (node (lf 1261025489527668744) (lf 1044945627757707400) (lf 8855513644349823500462) (lf 138548129792016)) (node (lf 125906229469349) (lf 132505178595473) (lf 2072801) (lf 125355600674856))) (node (node (node (lf 22541666164743) (lf 2031723) (lf 22541666164743) (lf 22541666164743)) (lf 3557187603) (lf 17114587355) (lf 3522871)) (node (lf 14161240211) (lf 11953940561512599404548) (lf 9150666052579047833768) (lf 3506535)) (node (lf 1286173) (lf 7315529805) (lf 811091) (lf 16644243480)) (node (lf 6912532487) (lf 5839151123) (lf 3449251) (lf 15772057652)))) (node (node (node (node (lf 1335431) (lf 16913031292) (lf 1335431) (lf 1335431)) (lf 1417379) (lf 1540278906820018198) (lf 3522841)) (node (lf 110511187370117) (lf 170428463366166) (lf 15504023779) (lf 3457353)) (node (lf 10537312389) (lf 98531217821735768159698950) (lf 110016824868412175078228012) (lf 3506547)) (node (lf 14899429526) (lf 7449731087) (lf 16980598971) (lf 12080930868))) (node (node (node (lf 13221568645) (lf 15772336214) (lf 13221568645) (lf 13221568645)) (lf 11611185293) (lf 14698569883) (lf 3408169)) (node (lf 918828892453707908) (lf 12550824091) (lf 61029808136231) (lf 3490135)) (node (lf 118207768879239) (lf 40136939708425) (lf 69826438291535) (lf 3441023)) (node (lf 1859747) (lf 62128917192783) (lf 1720444884831944766) (lf 2031651))) (node (node (node (lf 11208302727) (lf 131956697071716) (lf 11208302727) (lf 11208302727)) (lf 16040452239) (lf 69825498701903) (lf 3326257)) (node (lf 114358941237384) (lf 581699) (lf 128108608659625) (lf 3539297)) (node (lf 1269787) (lf 876621) (lf 62129856716849) (lf 10939990040)) (node (lf 125906229436549) (lf 123709085556881) (lf 1974497) (lf 131952670539816))) (node (node (node (lf 40133852209157) (lf 17046683755) (lf 40133852209157) (lf 40133852209157)) (lf 12148170899) (lf 17114587343) (lf 3211583)) (node (lf 29138736029715) (lf 13490495621) (lf 876643) (lf 3342701)) (node (lf 33537319477269) (lf 100344827939109294114897932) (lf 2056419) (lf 92369446043676)) (node (lf 127005338427527) (lf 1728659) (lf 3383707) (lf 139650057355316)))) (node (node (node (node (lf 873787397950718084) (lf 123158724870216) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532079) (lf 122060220809366) (lf 3326235)) (node (lf 110512261177481) (lf 16711590041) (lf 1603340847750594596) (lf 3195211)) (node (lf 1237015) (lf 127008023060679) (lf 139104127590573) (lf 3187075)) (node (lf 53328528777241) (lf 16040730831) (lf 2072701) (lf 13423108168))) (node (node (node (lf 13221666949) (lf 139652339056726) (lf 13221666949) (lf 13221666949)) (lf 1433647) (lf 68725718605853) (lf 3522857)) (node (lf 11745239183) (lf 68723570860061) (lf 1612349146650951718) (lf 3178845)) (node (lf 1253401) (lf 1477220814650114056) (lf 110621361574202983892762670) (lf 83572547584016)) (node (lf 29139809902597) (lf 62128917192777) (lf 17114800369) (lf 17046683683))) (node (node (node (lf 13355835527) (lf 15435915366) (lf 13355835527) (lf 13355835527)) (lf 26941055115281) (lf 12913288357382577635406) (lf 3473717)) (node (lf 1812127763) (lf 1630403) (lf 136904835915977) (lf 3391845)) (node (lf 1270064576834265106) (lf 1679555) (lf 1657386792661942320) (lf 109961363914776)) (node (lf 8412526040113556504708) (lf 132505178546321) (lf 3195139) (lf 12080144436))) (node (node (node (lf 40134926016521) (lf 139654083887216) (lf 40134926016521) (lf 40134926016521)) (lf 33538661834789) (lf 53332690051105) (lf 3547567)) (node (lf 29138736029701) (lf 15369543813) (lf 1925347) (lf 3309935)) (node (lf 51129237020685) (lf 15906480325) (lf 1859763) (lf 117658213859356)) (node (lf 22542605918217) (lf 14161584277) (lf 3457297) (lf 14362894422))))) (node (node (node (node (node (lf 548869) (lf 15435874371) (lf 548869) (lf 548869)) (lf 1333091880732508168) (lf 1605780) (lf 3178773)) (node (lf 92918464454791) (lf 1387141674136010772) (lf 12986944728738600452128) (lf 3211591)) (node (lf 99516339626131) (lf 56630687899719) (lf 62129722662957) (lf 3457393)) (node (lf 86322065875085) (lf 5436465223) (lf 8523849851) (lf 131951865233436))) (node (node (node (lf 4630585349) (lf 16644636744) (lf 4630585349) (lf 4630585349)) (lf 3288703013) (lf 6376104027) (lf 3178789)) (node (lf 86321394720901) (lf 136351522816152) (lf 1062977070778040516) (lf 3490125)) (node (lf 5838675991) (lf 127007486173319) (lf 9298226494919463764140) (lf 3441021)) (node (lf 303139) (lf 16040845519) (lf 14020088513050138345532) (lf 15302156388))) (node (node (node (lf 2617319431) (lf 131956428636256) (lf 2617319431) (lf 2617319431)) (lf 3154436111) (lf 12839366271999406604316) (lf 3309867)) (node (lf 1187857) (lf 11658617006051033448476) (lf 1071984270166999206) (lf 3318163)) (node (lf 1261025489527685140) (lf 1044949476249747652) (lf 140203773452463) (lf 117657408552976)) (node (lf 88255274378863047984037892) (lf 132505178595529) (lf 16980582625) (lf 109962437656616))) (node (node (node (lf 1122313) (lf 139653412798566) (lf 1122313) (lf 1122313)) (lf 1466419) (lf 15101321423) (lf 3424567)) (node (lf 14161191059) (lf 42336097181701) (lf 136904835899561) (lf 3408231)) (node (lf 14698111123) (lf 1679437) (lf 1007715) (lf 10201423896)) (node (lf 6912548903) (lf 8855446076609772716176) (lf 3326211) (lf 125356405981236)))) (node (node (node (node (lf 1335429) (lf 2031683) (lf 1335429) (lf 1335429)) (lf 483375) (lf 52232641372183) (lf 3424537)) (node (lf 84122371432581) (lf 170428463464486) (lf 1859683) (lf 3375433)) (node (lf 10537345173) (lf 56630687883271) (lf 68726792429645) (lf 3359091)) (node (lf 10537304204) (lf 7449731143) (lf 8523833403) (lf 11274616867))) (node (node (node (lf 9463472261) (lf 125358687682646) (lf 9463472261) (lf 9463472261)) (lf 4094009381) (lf 104576584825608357357961242) (lf 3227943)) (node (lf 112711552966797) (lf 8254890043) (lf 1062977070777794724) (lf 3408215)) (node (lf 118207768879251) (lf 8486466157489704943750) (lf 62129856897071) (lf 3359103)) (node (lf 1351843) (lf 1712209) (lf 69826438225983) (lf 1925283))) (node (node (node (lf 4765048839) (lf 126459138850916) (lf 4765048839) (lf 4765048839)) (lf 91277957943850287122137102) (lf 69825498701915) (lf 3178801)) (node (lf 79724123619464) (lf 1432213954964701230) (lf 132506789404901) (lf 3473761)) (node (lf 10268893333) (lf 1044949476249747592) (lf 9372026984762365821102) (lf 139647641436176)) (node (lf 125905424130181) (lf 123709085556937) (lf 16712081633) (lf 126455112319016))) (node (node (node (lf 40133852209159) (lf 2031851) (lf 40133852209159) (lf 40133852209159)) (lf 483379) (lf 140202699579599) (lf 3391803)) (node (lf 7748434236364146507923) (lf 13758963909) (lf 9150666052578913616040) (lf 3539303)) (node (lf 18143888236565) (lf 6241755205) (lf 811059) (lf 138548666662936)) (node (lf 88859811084653856798556166) (lf 6107586579) (lf 3482023) (lf 131953475846196)))) (node (node (node (node (lf 1597575) (lf 17046683715) (lf 1597575) (lf 1597575)) (lf 1532077) (lf 1540282755446259734) (lf 3244315)) (node (lf 110512261111941) (lf 1482921) (lf 8634112179769926238370) (lf 3490121)) (node (lf 12147990677) (lf 118211393167559) (lf 132507057823949) (lf 3539315)) (node (lf 14899429518) (lf 100949364644900102929432590) (lf 17114816731) (lf 1335363))) (node (node (node (lf 11074117765) (lf 131955757547606) (lf 11074117765) (lf 11074117765)) (lf 15906218149) (lf 1126021967331868826) (lf 3424553)) (node (lf 1216014783430647814) (lf 137451504287898) (lf 1612349146651181126) (lf 3539287)) (node (lf 14429642899) (lf 44535120437257) (lf 69826438291503) (lf 3473791)) (node (lf 1351717) (lf 53331750395977) (lf 1720444884026638398) (lf 2031779))) (node (node (node (lf 13355786375) (lf 16644866148) (lf 13355786375) (lf 13355786375)) (lf 130853629116558) (lf 69825364451415) (lf 3375413)) (node (lf 114358941221000) (lf 680003) (lf 136905372803303) (lf 3228003)) (node (lf 1270046982634954770) (lf 876635) (lf 62129722499121) (lf 92369177608216)) (node (lf 6641602578041397330052) (lf 132505178579089) (lf 1144052860462170336) (lf 16644374568))) (node (node (node (lf 40134925950981) (lf 17047576702) (lf 40134925950981) (lf 40134925950981)) (lf 12550824083) (lf 9371954918371161194702) (lf 3277119)) (node (lf 29139004465171) (lf 125907571875973) (lf 1007723) (lf 3211631)) (node (lf 51129505521685) (lf 14027432133) (lf 2056403) (lf 98966515908636)) (node (lf 783718705347707014) (lf 14698602707) (lf 3178761) (lf 13422362691)))) (node (node (node (node (lf 1089541) (lf 125357748158536) (lf 1089541) (lf 1089541)) (lf 1925295) (lf 118211594469526) (lf 3490077)) (node (lf 110512261243017) (lf 1384601) (lf 1603336999258325028) (lf 3244363)) (node (lf 1677910035) (lf 118210990497927) (lf 130307497500845) (lf 3219847)) (node (lf 53328528777233) (lf 14027448463) (lf 68726792364093) (lf 14362001443))) (node (node (node (lf 13221798021) (lf 125359358771296) (lf 13221798021) (lf 13221798021)) (lf 3288719399) (lf 68725987057741) (lf 3162411)) (node (lf 13892722831) (lf 33538661785629) (lf 128108608413863) (lf 3244381)) (node (lf 18143619768341) (lf 1477224663142154248) (lf 140203907735783) (lf 10939924496)) (node (lf 55528894308389) (lf 53331750363153) (lf 17114800353) (lf 17046986878))) (node (node (node (lf 11208417415) (lf 15772467302) (lf 11208417415) (lf 11208417415)) (lf 62125695672361) (lf 123710025195735) (lf 3506485)) (node (lf 82814444134824463330082835) (lf 1728707) (lf 136904835915945) (lf 3424613)) (node (lf 10537361555) (lf 1794253) (lf 1657386792527724592) (lf 117657945423896)) (node (lf 1368103) (lf 8855446076609906966728) (lf 3227907) (lf 13087703092))) (node (node (node (lf 40134926082057) (lf 16913465468) (lf 40134926082057) (lf 40134926082057)) (lf 33538661720085) (lf 53332689952801) (lf 3178821)) (node (lf 29139004465157) (lf 8412634141899923931268) (lf 2056427) (lf 3342703)) (node (lf 51131384569877) (lf 13758931085) (lf 1728691) (lf 123155772080156)) (node (lf 26940786663433) (lf 1720516) (lf 3490065) (lf 15033172035))))) (node (node (node (node (node (lf 155655) (lf 15436636262) (lf 155655) (lf 155655)) (lf 1333091880732491784) (lf 1761367) (lf 3277077)) (node (lf 110510650499207) (lf 12148056213) (lf 1585320401457250336) (lf 3227975)) (node (lf 10537312403) (lf 47833655336967) (lf 68727060930637) (lf 3482023)) (node (lf 86321998758028) (lf 6376005711) (lf 8389615707) (lf 16644276252))) (node (node (node (lf 2483200005) (lf 138551887888456) (lf 2483200005) (lf 2483200005)) (lf 4094042157) (lf 6241869907) (lf 3227941)) (node (lf 95118293082253) (lf 4228358203) (lf 1062977070778040484) (lf 3359055)) (node (lf 5838659603) (lf 127008023044231) (lf 1957999) (lf 3473789)) (node (lf 319523) (lf 14966972559) (lf 1711436585126035516) (lf 15435874339))) (node (node (node (lf 4764803079) (lf 16644833376) (lf 4764803079) (lf 4764803079)) (lf 7449468967) (lf 12839492372788972978204) (lf 3326251)) (node (lf 26939175854089) (lf 11658900734477227884572) (lf 1044962122311188646) (lf 3375457)) (node (lf 1261021641035644936) (lf 936859236700815496) (lf 131407143362735) (lf 125353990062096)) (node (lf 88255274414894044026257412) (lf 114912858284177) (lf 2072825) (lf 117659019165736))) (node (node (node (lf 13745036271623) (lf 16107044971) (lf 13745036271623) (lf 13745036271623)) (lf 434227) (lf 140202699612375) (lf 3473719)) (node (lf 10403111059) (lf 55530236715013) (lf 128108474212521) (lf 3424615)) (node (lf 14698373275) (lf 5436448837) (lf 1007699) (lf 15771828248)) (node (lf 56627600613383) (lf 1728595) (lf 3350935) (lf 126455917625396)))) (node (node (node (node (lf 1597573) (lf 2031811) (lf 1597573) (lf 1597573)) (lf 10994736881380318609442) (lf 1540282755446358086) (lf 3473689)) (node (lf 92918464454789) (lf 170428463464470) (lf 6913040483) (lf 3408201)) (node (lf 10268876933) (lf 98530627489893313900199942) (lf 68726792429613) (lf 3391859)) (node (lf 10335993998) (lf 5302181903) (lf 8255135803) (lf 11275624488))) (node (node (node (lf 10000343173) (lf 126458199326806) (lf 10000343173) (lf 10000343173)) (lf 7315234853) (lf 16846151899) (lf 3309863)) (node (lf 774704907479523460) (lf 8254873627) (lf 1892455) (lf 3424599)) (node (lf 10268893319) (lf 1646665) (lf 69826572574799) (lf 3383707)) (node (lf 1368227) (lf 53331750412361) (lf 1720444884832075870) (lf 16107044899))) (node (node (node (lf 9597689991) (lf 15301697636) (lf 9597689991) (lf 9597689991)) (lf 11745419407) (lf 53332690001999) (lf 3211569)) (node (lf 936828446616682632) (lf 1597507) (lf 136904835916005) (lf 3490145)) (node (lf 10268876937) (lf 1044949476249731208) (lf 1974385) (lf 85772107743256)) (node (lf 125906229502117) (lf 132505178579145) (lf 2040049) (lf 11275165736))) (node (node (node (lf 40134925950983) (lf 16912449643) (lf 40134925950983) (lf 40134925950983)) (lf 417811) (lf 14967038159) (lf 3178813)) (node (lf 1220629) (lf 125907840344261) (lf 893035) (lf 3178861)) (node (lf 33537319477275) (lf 7315497029) (lf 679987) (lf 139648178307096)) (node (lf 127005338443943) (lf 1761491) (lf 3514795) (lf 16644472884)))) (node (node (node (node (lf 1335443) (lf 17047249022) (lf 1335443) (lf 1335443)) (lf 1925293) (lf 12617996332616565440534) (lf 3277083)) (node (lf 92919001391241) (lf 1482905) (lf 1876069) (lf 3539273)) (node (lf 12147925125) (lf 127007486189767) (lf 132507057823917) (lf 3252619)) (node (lf 14899396750) (lf 14027448519) (lf 17114816699) (lf 1597603))) (node (node (node (lf 13221601413) (lf 16644751446) (lf 13221601413) (lf 13221601413)) (lf 15906218125) (lf 68725987057755) (lf 3457321)) (node (lf 9731956871) (lf 33539064504349) (lf 1612349146651181094) (lf 3391835)) (node (lf 14429642887) (lf 1477224663142154308) (lf 69826438094895) (lf 3506559)) (node (lf 29140078370853) (lf 62127843418185) (lf 140204511707358) (lf 16912449571))) (node (node (node (lf 10134610055) (lf 138553766936676) (lf 10134610055) (lf 10134610055)) (lf 26941189333009) (lf 69825364418639) (lf 3391797)) (node (lf 1204243) (lf 811075) (lf 132506789404873) (lf 3309923)) (node (lf 1270064574820999186) (lf 12175328519692063703106) (lf 1657386792662171728) (lf 98966247473176)) (node (lf 8412490009117514285188) (lf 132506252353737) (lf 3162371) (lf 138549740404776))) (node (node (node (lf 22541666230281) (lf 16644964464) (lf 22541666230281) (lf 22541666230281)) (lf 837768498751226002) (lf 1843297) (lf 3309887)) (node (lf 15944596496389) (lf 15369609413) (lf 1941739) (lf 3244399)) (node (lf 51131384602653) (lf 15906513101) (lf 2056371) (lf 10469531676)) (node (lf 1384489) (lf 14430134419) (lf 3227913) (lf 13423370312)))) (node (node (node (node (lf 872488965) (lf 126457259802696) (lf 872488965) (lf 872488965)) (lf 1532067) (lf 122060220711062) (lf 3211553)) (node (lf 7379454313395251101828) (lf 2039977) (lf 1603340847750348836) (lf 3260747)) (node (lf 47830433718291) (lf 127007083520135) (lf 9298240007368016167084) (lf 3375485)) (node (lf 53328528744465) (lf 14966972615) (lf 1711436586065690716) (lf 14362632278))) (node (node (node (lf 7231862348606289805445) (lf 126458870415456) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4228259887) (lf 53332555702301) (lf 3195179)) (node (lf 11745222791) (lf 68723570810925) (lf 127008828350631) (lf 3277149)) (node (lf 13745439023113) (lf 1477224663142137864) (lf 132507192058063) (lf 92368640737296)) (node (lf 55528088969221) (lf 62127843385361) (lf 2089209) (lf 98967321215016))) (node (node (node (lf 13355901063) (lf 131956831289446) (lf 13355901063) (lf 13355901063)) (lf 62125695639569) (lf 15101321435) (lf 3522869)) (node (lf 10134659219) (lf 1859779) (lf 128108608430249) (lf 3457381)) (node (lf 12550643867) (lf 1695939) (lf 16175194321) (lf 123155503644696)) (node (lf 3154452519) (lf 8855378520966094717072) (lf 3252619) (lf 109963242962996))) (node (node (node (lf 79791760533807327459983364) (lf 17047683198) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1387141674136125476) (lf 53332555735073) (lf 3227973)) (node (lf 10182728842672787832836) (lf 1630279) (lf 1941613) (lf 3375473)) (node (lf 51131384569869) (lf 15906480269) (lf 137454121795762) (lf 125354795368476)) (node (lf 26940786647049) (lf 1720468) (lf 3522833) (lf 15033983072))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16107044931) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1044928033423917192) (lf 52232641470535) (lf 3375385)) (node (lf 110511187370119) (lf 99517749035156) (lf 1585320401323032608) (lf 3293511)) (node (lf 12147925139) (lf 56629748359175) (lf 68727060930605) (lf 3506545)) (node (lf 86321998758028) (lf 7449747535) (lf 8389615675) (lf 138548935098396))) (node (node (node (lf 4630683653) (lf 139651399532616) (lf 4630683653) (lf 4630683653)) (lf 3288702989) (lf 6376087579) (lf 3309861)) (node (lf 112710479126669) (lf 4094124083) (lf 1044961022799544484) (lf 3457359)) (node (lf 5838659591) (lf 7896134315035445444742) (lf 69826572574823) (lf 3506557)) (node (lf 417827) (lf 16040714383) (lf 16980590828) (lf 15436374118))) (node (node (node (lf 2617434119) (lf 138553498501216) (lf 2617434119) (lf 2617434119)) (lf 4228243471) (lf 1826911) (lf 3457327)) (node (lf 82209907429028706310520840) (lf 8523341883) (lf 1071984270166769830) (lf 3408225)) (node (lf 1261025489527685128) (lf 8560226109437932765320) (lf 140203773255855) (lf 16644177936)) (node (lf 125905692598437) (lf 123709085573265) (lf 2072817) (lf 123156577386536))) (node (node (node (lf 40133315338247) (lf 16108052592) (lf 40133315338247) (lf 40133315338247)) (lf 3959857203) (lf 14967070935) (lf 3506487)) (node (lf 12013756563) (lf 11953832472922519257092) (lf 132506789159081) (lf 3457383)) (node (lf 981886983818403986) (lf 6241787981) (lf 1007667) (lf 131951596797976)) (node (lf 6912598055) (lf 6107619411) (lf 3416479) (lf 12080472116)))) (node (node (node (node (lf 1204359) (lf 16912449603) (lf 1204359) (lf 1204359)) (lf 1433773) (lf 1540282755446358038) (lf 3490073)) (node (lf 110510650499205) (lf 170427658059798) (lf 106993846205060452603936802) (lf 3424585)) (node (lf 99516339626117) (lf 98531217785703672605851654) (lf 110016382146554406048989228) (lf 3473779)) (node (lf 122056126677134) (lf 7449862223) (lf 16980599003) (lf 12080021539))) (node (node (node (lf 11074084997) (lf 14362173526) (lf 11074084997) (lf 11074084997)) (lf 7315365933) (lf 14967070875) (lf 3375401)) (node (lf 918828891648401540) (lf 94905178124558541550665754) (lf 61029808365607) (lf 3473751)) (node (lf 14429659287) (lf 44535120453701) (lf 69826572574767) (lf 3408255)) (node (lf 1466531) (lf 62127843434569) (lf 1720444884832075838) (lf 16107462768))) (node (node (node (lf 10134560903) (lf 15772450916) (lf 10134560903) (lf 10134560903)) (lf 16040452263) (lf 69825498701911) (lf 3309873)) (node (lf 114358941237388) (lf 565315) (lf 128108608659657) (lf 3514795)) (node (lf 84122707067016) (lf 647245) (lf 62129856946257) (lf 10200834072)) (node (lf 125905692565637) (lf 114912724066449) (lf 2040033) (lf 15771959336))) (node (node (node (lf 22541666164741) (lf 16913358972) (lf 22541666164741) (lf 22541666164741)) (lf 12550840499) (lf 17114587351) (lf 3277117)) (node (lf 15944596496403) (lf 15369576645) (lf 909419) (lf 3309933)) (node (lf 18143888187405) (lf 7315628109) (lf 1666398938913718322) (lf 10469269532)) (node (lf 127004935774343) (lf 1794259) (lf 3547567) (lf 138550545711156)))) (node (node (node (node (lf 1597587) (lf 117661166649416) (lf 1597587) (lf 1597587)) (lf 1433763) (lf 122060220809414) (lf 3293467)) (node (lf 110511187435657) (lf 2039989) (lf 1603340847750594628) (lf 3162443)) (node (lf 6641530511650192507012) (lf 113812943986823) (lf 139104127590605) (lf 3449251)) (node (lf 18143888220177) (lf 14966989007) (lf 9372081034554964132026) (lf 13422362659))) (node (node (node (lf 11074183301) (lf 138552827412566) (lf 11074183301) (lf 11074183301)) (lf 129753983254668) (lf 53332555816989) (lf 3506473)) (node (lf 113809185431687) (lf 68723570860085) (lf 1612345298024710182) (lf 3440987)) (node (lf 963853893275631750) (lf 12101424440460528091144) (lf 110620845065368920025317422) (lf 3539327)) (node (lf 55528357437477) (lf 62128917192781) (lf 2089213) (lf 16912769148))) (node (node (node (lf 11208351879) (lf 139653278580836) (lf 11208351879) (lf 11208351879)) (lf 62125695688745) (lf 12913288357932669026382) (lf 3424565)) (node (lf 1543675923) (lf 1614019) (lf 132506789404841) (lf 3375461)) (node (lf 1270064576834273307) (lf 1695949) (lf 1657386792662171696) (lf 10201096216)) (node (lf 8412526037914533249156) (lf 123709085524113) (lf 3187075) (lf 139649252048936))) (node (node (node (lf 40133852274697) (lf 138554572243056) (lf 40133852274697) (lf 40133852274697)) (lf 1482805) (lf 53332690051153) (lf 3350935)) (node (lf 29139004497941) (lf 13758931077) (lf 1958123) (lf 3285391)) (node (lf 33537050976269) (lf 14027432077) (lf 1859795) (lf 109961632350236)) (node (lf 26940786663461) (lf 14698569875) (lf 3211535) (lf 14362001475)))) (node (node (node (node (lf 1409359877) (lf 13422649416) (lf 1409359877) (lf 1409359877)) (lf 1053944579064430754) (lf 999917328870719638) (lf 3277089)) (node (lf 7379454317793297612932) (lf 2039961) (lf 128108474179749) (lf 3293515)) (node (lf 1677910023) (lf 127008023109831) (lf 8855504637150434525356) (lf 3391869)) (node (lf 1297054836503805968) (lf 16040714439) (lf 1711436586065690684) (lf 15033720928))) (node (node (node (lf 1105927) (lf 15033262176) (lf 1105927) (lf 1105927)) (lf 7449485359) (lf 68725987057693) (lf 3244331)) (node (lf 13892706439) (lf 68723570810909) (lf 131407143297191) (lf 3342685)) (node (lf 18143619751945) (lf 128107132035269) (lf 132507192058031) (lf 13087408144)) (node (lf 55528894341157) (lf 62128917192721) (lf 2089201) (lf 11274838056))) (node (node (node (lf 13356032135) (lf 16644882534) (lf 13356032135) (lf 13356032135)) (lf 11215841098488869093392) (lf 123710025162959) (lf 3359031)) (node (lf 10403094675) (lf 1613893) (lf 132506789388489) (lf 3539301)) (node (lf 14698127515) (lf 1794255) (lf 16175145169) (lf 125354526933016)) (node (lf 56628003282983) (lf 8855446076609906966672) (lf 3260675) (lf 117659824472116))) (node (node (node (lf 79791760605864921497911300) (lf 139654889193596) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1387141674136125460) (lf 1585320401457348688) (lf 3293509)) (node (lf 10182836931262867980292) (lf 47834058006599) (lf 68727060930661) (lf 3408241)) (node (lf 85837127663781805736280084) (lf 1062963875027648652) (lf 2040041) (lf 126454307012636)) (node (lf 1333091880732508196) (lf 14094467220) (lf 3358995) (lf 15301640259))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1032440c3030819 0x1b22441c309089a 0x1204305c60b0e2e 0x221e2c185b0910b) (w 0x1b62444c5650b61 0x222e37f86d98e42 0x181c2f886a90825 0x223e1bd80ae911b)) (q (w 0x1aa2448c46b082d 0x225634588938e5a 0x15ac14748978826 0x17b43738667096e) (w 0x104c35786b10bd6 0x197a2f5c30303c6 0x226e30388998e5a 0x22761328143051a))) (q (q (w 0x1b1c44fc7210e3d 0x1204451c59d1143 0x229e285843b114b 0x22a6034806f000d) (w 0x83416481dd0515 0x1774311863f0386 0x1c2ea85db0bae 0x22b629385ae9157)) (q (w 0x103c457c8930c0d 0x16c42b3828c9163 0x17b439886671167 0x22d635686b10bd2) (w 0x6245bc56d081d 0xfec1fe8039020a 0x22ee2b983fc9173 0x106245ec2650519)))) (q (q (q (w 0x1cb439548bf825e 0x1072461c71d1183 0xffa462c45f0626 0x232608a88c785e2) (w 0x1674465c89f0dfd 0x3dc13f48cd8aaa 0x211e2e78846919f 0x123425948d18b8a)) (q (w 0x16f42e2887e91a7 0x235e38d869891ab 0x405983550bee 0xa6c3e940018006) (w 0x1cb43624003853e 0x121414dc72b0167 0x17c4385856e8bef 0x236638b86568e17))) (q (q (w 0x236e1f6846f0831 0x21ec46ec5b710f9 0x1aba470c8d511bf 0x194a471c6e70e0a) (w 0xbbc1a448e59132 0x23a627284a291cf 0x1b32475c0b30d51 0x236c43e46cd8d9e)) (q (w 0xab40ac48ed906a 0x195414041598852 0xc6420d42ad8bce 0x1d4c14e87688853) (w 0x118420c48ef8006 0x23ce2b285ac91e3 0xbac1fd48f5881a 0x23e618d841c91ef))))) (q (q (q (q (w 0x1cb438e48fb88de 0x91c121828a91fb 0x91e17584028487 0x1bf247fc65f0515) (w 0x240e37089018e5a 0x1bfa30dc5ed0c35 0x1b0c34f49058e42 0x241e10683550c86)) (q (w 0x62484c0e10031 0xe4447a490b820e 0xc6c00c438d871a 0x8342f286448723) (w 0x23d61f683fc8c8b 0x22fa486c56b0935 0xdcc1a548bf88de 0x1c8432a490f8692))) (q (q (w 0x1ecc40680189223 0x244e367865a901b 0x100a48ac31b0835 0x24661758917820a) (w 0x1b821c8c2d90721 0x247636b891b8e5a 0x10ca48fc5890b61 0x37c0c649218b1e)) (q (w 0x190e321820c9247 0x1564480c9010e55 0x249e444840e924b 0x1cae2f886a90e56) (w 0x9d20c0c43f0301 0xa7414b81f30432 0x197c1474929835a 0x24b6329892b8be2)))) (q (q (q (w 0x37400c803907f5 0x6b4497c41907fa 0x2364391493187da 0xafc2d0827f11b3) (w 0x209a499c0f7087e 0x994499858308de 0x24de38b8722926b 0x242a49cc8d90b41)) (q (w 0x1714412490b822a 0x6408387dd126a 0x1ddc1fe83fb0072 0xc9c1f689311172) (w 0x24c602f81ad05b2 0x100a49ac43f0b41 0xd8400c82eb0222 0x24ee45c83ef07e2))) (q (q (w 0x120a49ec097029d 0xfb420c493f8336 0x1db42dc87669283 0x13fc252875e9287) (w 0x1c84318494589fa 0x10bc23949478caa 0x6540c6839d1293 0x253617784a69297)) (q (w 0x253e0d981bb0ebe 0xafc21f893904f9 0x16f42c1876c92a3 0x1d54132894f12a2) (w 0x17143b5494f91de 0x1db24a7c94f12a7 0x253a4aac44f0b6a 0xc5449d874d052e)))))) (q (q (q (q (q (w 0x12ec02f81ad05b2 0x24224a7c765097a 0x15f41fd83fd0072 0x25542064909835a) (w 0x25144a149558d52 0x16842d281b30b06 0x17c4329871d04fa 0x17143b5843f12aa)) (q (w 0xb6448483e504ca 0x254a484c05f05fa 0x99413f4943857e 0x1c8c2f48657128b) (w 0xff42d080ed0bd3 0x16042e2876b087e 0xc9c1ce89090ae6 0x250c02f82d9080a))) (q (q (w 0xfb4216892e8caf 0x24a407083fc9213 0xd84484857d1253 0x195c3ad831f07da) (w 0x12fc02f81ad05b2 0x12ec4a78765097a 0xfb449444bf8eaa 0x16f410c85968caf)) (q (w 0x15f40f985c50433 0x23bc1f681f50cae 0x12fc1ab835b064e 0x12f402f81ad05b2) (w 0x7ca25fc94f0eca 0x23ba10cc1ad0432 0x235c379476583ea 0x652494c53706aa)))) (q (q (q (w 0xe7445c83f1026e 0x22e2497c2d9063e 0x6b416c832707da 0x6b4497494380be) (w 0x1d344a183a100be 0x1ab225fc94f097e 0x103439886ad8e2e 0x12fe14b84be925f)) (q (w 0x1b244a7c7170d1d 0x255e242833b12ab 0x198e39887170cc5 0x176a4acc5b10516) (w 0x1c31f895b8e2a 0x129c119852092bb 0x1c5c319495f8946 0x256c34d46338e02))) (q (q (w 0x11fa4adc355000e 0x141421d88a39146 0x179c38f85a092c3 0x259645085a092c7) (w 0x99413e4967890e 0x25ae2b1849892d3 0x10ca4b6c44f0819 0x145c251496f82be)) (q (w 0x25ce132828a92e3 0x11fa2f1c5e50bc5 0x25d639a85e58d9a 0x1ac24bbc2df0945) (w 0x25e633386b18d9e 0x7fa4bdc0e5026d 0x2284243497d8376 0x26061dc848692ff))))) (q (q (q (q (w 0x12024c1c9650901 0x165410f498591d6 0x261e4bc828e8b2b 0x262609182650826) (w 0x1b3c349498b889e 0x18462f78610931b 0xefc242498f8292 0x17742ed80069323)) (q (w 0x23fe2f888fe9327 0x642442c8850291 0x1d40a3499582ba 0x266603d8338932f) (w 0x19a231cc5ef0c71 0x17343f546698bde 0xcea4cdc7e309fe 0x267e03d899d8772))) (q (q (w 0x8322f7c5ef0cb9 0x2554243465d92ba 0x26861dc833492bb 0xa2a31fc63f0419) (w 0x158c24b49a38ad6 0x1a6e34d8354934b 0x1b2c381c7050e05 0x26a6243855b134f)) (q (w 0x26ae1dc895d1339 0xa1a4d6c9550669 0x11a44b749af8aea 0x1c8430449b18b26) (w 0x1b6431849b38caa 0x1a463828690936b 0x39c13a49b78c1a 0x26e6051818a81cf)))) (q (q (q (w 0x26ee0a4860b090d 0x26f62ee85db1151 0x51a4dfc1b91155 0x175400349c19136) (w 0x56c0c845d58bae 0x26fe0dd89be8baf 0x183431ac7050c69 0x27160cc84809387)) (q (w 0x9944e3c9870821 0x13ec2ca49c98246 0x272e08f81468b2b 0x17742ed88a9000e) (w 0x17764d982808bb7 0x96c4df48a98292 0x80408d811f058e 0x18dc147828b0406))) (q (q (w 0x1a4c2f885ed0cbe 0x99403d899d0d16 0x1f7c40b88390bdb 0x1fdc3cd882f0f8a) (w 0x2736132828e937f 0x12124e7c0ed07f9 0x12024d6c3b9135a 0x15b414749d18d8a)) (q (w 0xbe425349d38822 0x275e2b6841093ab 0x1aa632f86a913a5 0x5224e9c07b028d) (w 0x6ec10049d981f2 0x1e042f6878293b7 0x22e43b8876f0eea 0xbf416c829d0b9a))))))) (q (q (q (q (q (q (w 0x1dbe02f81db035a 0x17343ea85ed10ed 0x21b43da880f053a 0xbf4132876f1266) (w 0x242410c45ed83b6 0x86614e86570afa 0x15f22f6c3ed0bd9 0x24c42f685810cae)) (q (w 0x17c18c831f07da 0x17b62e284bf097a 0xc9a32bc98b106d 0x17c0d682d91276) (w 0x26fa3c0c8310edf 0x20cc3c08315053a 0x262c49987790b9a 0x160c2d4829704ca))) (q (q (w 0x12fc2e285ed0cae 0x3422f6c2fd03b6 0x294067465780c6 0x9fc2b385a08f03) (w 0x20c62f386550e3e 0x1dbe3b783191285 0x22e6307891304fd 0x3e4035843b12b5)) (q (w 0x24260a18147090e 0xc6424383b9104d 0x27242f388390d8e 0x24cc13f85650caa) (w 0x99417e80f7057e 0x1aa405984868bcf 0x20e441381230772 0x1e243b7831f062a)))) (q (q (q (w 0x12fc0ed82fd0bce 0x1b1448440b390e6 0xfa435485f10c0e 0x209c4e481230772) (w 0xe0418f83151072 0x10fc21a87890ede 0x12fc0ed82fd0166 0x21cc40987b910e2)) (q (w 0xcdc09f82808167 0x257c25282df0366 0x167427e84ff10ae 0x17c4329868b0e3a) (w 0xee42b284790d52 0x209c4e489890246 0xd5c18f83151072 0x2cc0cc87890ede))) (q (q (w 0x173446a887310f2 0xbf42f682650b7a 0x12fc25e84bb03b6 0x23ac24240b38b8a) (w 0x26dc0a344bb8826 0x17b617c84028bcf 0x1f5a2f8c07b13b5 0x65232ac7c5089e)) (q (w 0xe7402f819312f6 0x1b42484c31f0742 0x1fa410c4913931e 0x6b419383ed0166) (w 0xa5c2e284bd05b2 0x1fc210cc05f1212 0x1b14240844f0b7a 0x1dcc3968199087e))))) (q (q (q (q (w 0x1fa4091876f0d52 0x76c05987df0fde 0xa5c2e284bf05fa 0xa7c10c83191212) (w 0x86604580cc8167 0x344065837707b5 0x12fe396862e897b 0xfc41fe465f8cbe)) (q (w 0x1dbe0af81888d53 0x167a484c4ff0b39 0x11fa498c507057a 0x235c360493b91d6) (w 0x86222cc45906aa 0x24042ab42198146 0x14bc12b88d78b5a 0x2396472827e9287))) (q (q (w 0x12924adc4610911 0x262e253897b86f2 0x21224c7c2df0805 0x80a4dfc0b30b9e) (w 0xbc1a649c98c66 0x26fe2de89be93bb 0x12624efc3ed07fd 0x278e14089e18ad6)) (q (w 0x80a4f2c9c30291 0x15a425949e780f6 0xcea4f5c41113d3 0x3040c949ed877a) (w 0x27c629385ac93df 0x1cc2492c9250b59 0x124426249f38e2e 0x24dc36d49f5899a)))) (q (q (q (w 0x27de22f8416926f 0x27e61f9845b082d 0x106a4fdc3f50835 0xfbc0b349fd87da) (w 0x280636786e893ff 0x12d42cf88fd0dc1 0x1a4a47ec48d09fe 0xe7c2a546939402)) (q (w 0x280e118818a9403 0x242a502c569096d 0x1c5c380490b85b2 0x28263728557140f) (w 0xb1c1648453120d 0x16b41c283690a0e 0x1cc42ac85570b5e 0x1b9439687170dfa))) (q (q (w 0x160c0f184b90dc2 0x1bf42ac4a0b8a4e 0x282650484b4941b 0x149c47e4a0f89fe) (w 0x149c50748fd8b06 0x222c2ab4a0f891a 0x284e2b184b29423 0x1b9236dc7170db5)) (q (w 0x160c49249f393e6 0x1b9e38286e6924b 0x167a25fc4bf0dc1 0xbf426446e189fe) (w 0x285e199849c942b 0xffa36ec7050db9 0x281c3474a198062 0xef419e855b0d1f)))))) (q (q (q (q (q (w 0xbf42624a0780f2 0x5741594a1b83b6 0x287e16f849a943b 0x288641983031041) (w 0x156a511c0530989 0xcf2512c59d1196 0xef419e4a2785be 0x178e2f180069453)) (q (w 0x2892515c45b0839 0x1e419e4a2d8b06 0x28c612e8746945f 0x12d2519c0b501a1) (w 0xc741a54a35891a 0x1c7c4828556946f 0x2416019818a8e3f 0x28e6181848d096d))) (q (q (w 0x28ee27e85810b4d 0x1ce639c825d0ecd 0x1b9251ec0bb0751 0x124426046e58e2e) (w 0x28fe44a833a8e2f 0x12a2520c5830b5d 0x8c40ea4a438ae2 0xd44474a458066)) (q (w 0x29160d58a44911f 0x165a13ac1af04e9 0xb6419544fb89f6 0x152627b85488657) (w 0x124a194c2d90651 0xb64193449385ba 0xbee16b82fa864f 0x152a0f9c1ad03e5)))) (q (q (q (w 0x13d428f454b89ee 0x148627a85208a3f 0x148a28ec4f50a39 0x6ac0ea452389ea) (w 0x74e0d581d283ab 0x7620ebc1ab03ad 0xac407341d98356 0xac627b8a0081cf)) (q (w 0x143a288c4ed0a21 0x6940f5450f89da 0xba616782e883d7 0xc42186c2d10619) (w 0xb44187431185a2 0xb9e16782e6861f 0x14da29cc4ef0a71 0x13c4247453789de))) (q (q (w 0x70e0d181c2891f 0x23ea0e2c1a30389 0x11541c64597826a 0x23ee12e8a06871b) (w 0x1a455c1a31155 0x176400345e18bc2 0x1e2ef80068bb3 0x36a2efc5ff01b5)) (q (w 0x18ec10640db8c02 0x180631e820c8bff 0x92a106c6410419 0x1924125463b8c8e) (w 0xabe33582ae8497 0xd5231ec69706a9 0x1a741aa46418d32 0x192634f83548c8f))))) (q (q (q (q (w 0xdc21aac6a106a9 0x1a941c943718d46 0xe4e35383928cd7 0x10aa34bc6b50855) (w 0x1b4c247442b8d6e 0x123e36a848e8d33 0x15ba34ec70d0add 0x1c442b7469f8e26)) (q (w 0x15be387856e8d43 0x19aa2efc72d0bbd 0x1c84157466b8e5a 0x1a5e3908696855f) (w 0x17e234ec7210d39 0x1c1431d45f98e0a 0xe4e38283928c77 0x183a2fdc6cf0bf5))) (q (q (w 0x1b3c06d460f8d9e 0xdc6367837081b7 0x17fa2fec6790bf9 0x1c6431e45ff8e32) (w 0x176638d85d88c7b 0x1902300c71b0c01 0x1c542fa46418e36 0x189638a86248beb)) (q (w 0x19f2315c7150c55 0x1c5434246798e2a 0x1a1638a86988cfb 0x832003c6f7000d) (w 0x1bdc323420d8dee 0x185e36186168c8f 0x19fa310c6c30c41 0x1b0c343467f8d86)))) (q (q (q (w 0x178636185e08d0f 0x1862324c6c30c91 0x19dc32846198cee 0xd761ae80188ca3) (w 0x6216dc2db0031 0xb3400c42d785ae 0xb6616c8018859b 0x6216ec2dd0031)) (q (w 0x1f0400c435986b2 0x1a6640080188cef 0x62351c7f50031 0x205400c46a59022) (w 0x1ad640480188d4f 0x6235bc7f90031 0x1ff400c46c3900a 0x1b4e3ed80188d9f))) (q (q (w 0xd8200cc73f0031 0x1e541b04017802e 0x3600683608dab 0x1b52009c01306c1) (w 0x6c424943618f56 0x39e0d780e68927 0xb72166c7930599 0x6a424742dd8362)) (q (w 0x1a160d48684891f 0x1a6233bc78d0ced 0x1e6435146998f46 0x1a963db86a48d47) (w 0x1ad2353c7bb0d4d 0x1e7435b46b58f5e 0x1b0e3d386c28d6f 0x1b4a367c79f0d9d)))))))) (q (q (q (q (q (q (q (w 0x1cec00c46d38f22 0x1b560dd89e28033 0x127237bc4fd0951 0x243413e47058376) (w 0x99c32e470d8376 0x9fc0dc870f84d2 0x1b6438647118506 0x5c406470d9222)) (q (w 0x1c4e435800d0026 0x9f238ac6d90931 0x1c8c2f786db13c2 0x6ec27f859f0e52) (w 0x1cdc334828c8e33 0x1c8616f83fe8e37 0x104c1f483051325 0x149c3f2472d881e))) (q (q (w 0x18cc2ad473b8fd6 0x97403a83bf040a 0x196436e84988e7f 0x6ec38c827d0ac6) (w 0xf3c069479589fe 0x1c642b387948f3b 0x1e5608c841a8e33 0xbf418c899f1045)) (q (w 0x12642b1859c8f57 0xcf23e0c6d9113e 0x257419e47db8772 0x77c0f2865c8feb) (w 0x1ff608d89928ff3 0x123429381e30969 0x7fc0db86429003 0x20161648289058e)))) (q (q (q (w 0xd52404c44b123d 0xd52408c3b1076e 0x12142ad84510a02 0x178440288091022) (w 0x1bc034811b0bc6 0x55240ac1490286 0x16242d640d981b2 0x147c2ba85a682ab)) (q (w 0x291405280a7050e 0x14042aa490d8316 0x20442258154923f 0x162c32241558aa2) (w 0x20242a888110b5e 0x257607a81488aa3 0x28724f1c1e31469 0xa241014a0184de))) (q (q (w 0x16ac2424a07828e 0xfcc4b74a1d8ab2 0x1c22523c58f08ce 0x4cc0754a498c22) (w 0x56c13880eb87ea 0x2144064a4b8206 0x281a527c08f149b 0x2012503c6390c22)) (q (w 0x1bc034811b0bc2 0x20163088a070286 0x294632486ef0a21 0x178a529c11f0bc5) (w 0x120252ac06f00d2 0x46c1464a578536 0x77432285e304d6 0x80c0de81b703c2))))) (q (q (q (q (w 0x9b41464a59840a 0x296252ec11b14b7 0x120252cca5d14aa 0x2d40ca4a5f8896) (w 0x243411a888e94c3 0x44c2d3818b0802 0x62c5228286921b 0x15d44864a638226)) (q (w 0x1c302490d94c6 0x297e21b8a5e8c0b 0x205407785e31022 0xff2531c06900de) (w 0x11bc20b4a658226 0x46c077814294cf 0x281c4de863e94d3 0x29ae0f184b6937b))) (q (q (w 0x1e12536c3170689 0xb5a537c199121a 0xfec09a8133022a 0x217c18c841b07fa) (w 0x191428185570a4e 0x1ec43d982c9058e 0x2962538c3ed10d2 0x264a539c6690c72)) (q (w 0x3d40a38a75823e 0x183c534881514c6 0xec434d8a590cce 0x20445398737076e) (w 0x464459481594be 0x298e20b841b088e 0x2264400885f0632 0x1bac39b88150c5e)))) (q (q (q (w 0xee441187b114e6 0x202c4348a5f1022 0x21a452f881114e2 0xee441183ed1016) (w 0x298c4e78804902b 0x2304400885f0632 0x1b1433486391236 0x202c43487b10da2)) (q (w 0x29a452a480587da 0x1c245398611140e 0x201452f88151022 0x21a43d883b91046) (w 0x1eac20b48059016 0x111c53986950f57 0x297c2428a1d06aa 0xfb440588690f62))) (q (q (w 0x14b4429855b0a02 0x20562ac852710be 0xd524dec2c71379 0x29a44de880914e6) (w 0x1b4436286111182 0x1404297852d102a 0x1ec42ad85590a06 0x2056429880b10d2)) (q (w 0x121442f84470f55 0x246c4a786cd1002 0x205437e87010e0e 0xfb45378853100a) (w 0x1e12380c1f50a9a 0x1c043d5c3ed14ca 0xc4c448470190fa 0x1c062db8700900b)))))) (q (q (q (q (q (w 0x1c4a40ac11507f9 0x20d2448c46d08ce 0x3bc2f047018e02 0x4cc40a82d8937b) (w 0x1ecc20b84190636 0xfb447b8891102b 0x123429384b2943b 0xbf418c885f14ab)) (q (w 0x155451d85ac94c7 0x159c1454a3b8a5a 0x29ce0f0828e94e3 0x21cc00680130d4d) (w 0x28c04780d294ef 0x29ee0428a3294f3 0x2d453ec0a50195 0x2a060fe814894ff))) (q (q (w 0x68c0d484990f41 0x1ff608f87fc9507 0xb7c542c0ed0801 0x2a2619e8149150f) (w 0x1912545c07b0772 0x5560aa8551058e 0x20522a8c13511f1 0x3d4529481587da)) (q (w 0x23e60a48a69028e 0x20044cf81e10621 0x226448d86910516 0x1ec47c86070c1a) (w 0x9ac16388151046 0x19241aa867d0c86 0x10f422384510d36 0x21a43d88487090a)))) (q (q (q (w 0x294e52f88351016 0xb1c14581fb11f1 0x1914334861104d6 0x95c0aa88110e6e) (w 0x95c52f8a5304b6 0x202c43487b104b6 0x208c03d8a8883f7 0x253c0aa83ed143a)) (q (w 0x1b1436486111182 0x1ec412d82570da2 0x20d40fd880b10d2 0x19a446088b282ab) (w 0x214a459c6d10d8a 0x24343c28a6f02aa 0x1534380883507da 0x125a0aac8dd03ea))) (q (q (w 0x1ffc407870189fe 0x1b823ffc2cf05aa 0x19b4161490d8b06 0x19b615585ff0587) (w 0x161415586451021 0x294e2d2859d090e 0xa94165820d0ce5 0x1674279866c94d3)) (q (w 0xd417d466d8b4a 0x44c0c5840106f6 0x2a26279859c94df 0xfb45324a5394a6) (w 0x294c2a9848694cb 0x245609a891494a7 0xae4546c5870b41 0x294c0cc866c951f))))) (q (q (q (q (w 0x2a4653d880c94a7 0x6643d54a9394f2 0x111c40a4a95906a 0x1b3454584811046) (w 0x1c8c3938611129e 0x1ec413b866d0e52 0x96c12b885309fe 0xbac542466d87da)) (q (w 0x108408c87130286 0x21f422c88ed100a 0xfb4405886903f6 0xedc3088823106a) (w 0x121c39483b90762 0x1ec413b8a530902 0x96c12b84ff1016 0x51c0778a7483f7))) (q (q (w 0x7f40de863f0292 0x184444f87c1151e 0x19b40fd86d10d8e 0x20d440588690f62) (w 0x55443d885309fe 0x7ee54a825b04ae 0x105a336c43f0f55 0x4cc40647ab94c6)) (q (w 0x1eac43e88ed0b2e 0x165e41a83ed1192 0x12340838721092d 0xc6418d885f101a) (w 0x165a390c3ed1192 0x19b40fd4597888e 0x7ee0aa887b106a 0x28223d5c3b91351)))) (q (q (q (w 0x20562b1852b03be 0x246c36685970905 0x165e2ad86fd0e0e 0xffc1a281071499) (w 0x105c232871305d6 0x191440a885f0632 0xeac1df88110e8e 0x232440588690f62)) (q (w 0xb042cb83ed100a 0xaac43e8a650f0a 0x16942ce85850b06 0x2032155c4ff106a) (w 0x106c2cbc133026a 0xaac39186db0e42 0x2a543d588231192 0x214c27f883507da))) (q (q (w 0x19b40fd815510f6 0x5560aa883510f6 0x7ee11e823f0b5d 0x7ea155c0ed0291) (w 0x19b611e823b14e2 0x1c8613085ff0c95 0x1a023d5c319082d 0x9c402c2e70bc6)) (q (w 0x13c424c4815859e 0x8f411d829091db 0x29360de82009413 0x2a22529c23d0515) (w 0x181407f4a6389da 0x12602484b681ff 0x181611f823b1469 0xb9a024c0470091))))))) (q (q (q (q (q (q (w 0x123424b4a7186ca 0x2a1603d820094eb 0x16b2544c3ad0d35 0xcea545c4f309de) (w 0xe1c2d64a8f80f6 0x23b254ac451090a 0x8942cf48ed89da 0x26942cf4a978a1a)) (q (w 0x2a6e1d6833a9533 0x25ae286896b152d 0x8024e5c0691395 0x4c34c4a9d804a) (w 0x81254fc00d002e 0x10a2550c1bd00de 0x18d41014aa387da 0x270c1024aa58c1a))) (q (q (w 0x1002554c149154f 0x14da555c3ed0226 0x162c2d74aad8dea 0x2ac600b82d8955f) (w 0x1bbe32486ef0a1d 0xcf2559c6fb0a6d 0x2ade2428ab592aa 0xa2431f8a4d1325)) (q (w 0x2ae62b885b4949b 0x107a55dc10707f9 0x2afe17e8abd87da 0xb7c30882ab13bd) (w 0x121455b82ab8da2 0x1a6c52e85da9583 0xb9417086690c22 0x1ec24387f50da2)))) (q (q (q (w 0x29762c885a68bb7 0x2b0e2cb88910839 0x2b1630686910679 0x89424c85630b45) (w 0x227c36c82290446 0x2b1e2df887c8b47 0x29ba564c15510ea 0x2b2e3c28a6f87da)) (q (w 0x168c3224acd887e 0x1b1c16382c906aa 0x1fd424385db05c2 0x19b41304acf80f6) (w 0x1a2c33485a31182 0x982568c6950d1a 0x181c2d188991412 0x8022d1c1470c12))) (q (q (w 0x12340f1849b136a 0x6f417283390622 0x168c08d811f1326 0xd5433e865115a2) (w 0x2b3c1dd83b30d36 0x281c36845a380f6 0x176e03d84870bb6 0x143416382c90c89)) (q (w 0x226431a859d14b2 0x1824303860d113e 0x23e456546518b06 0x176c1d983550ca2) (w 0x11442258acd0b46 0x20d440588690f62 0x208c03d885302aa 0xb1c52645a39592))))) (q (q (q (q (w 0x221c08d850d0492 0x272c0a3859d0b5a 0x184431c889f1182 0x120436886c70d8a) (w 0x1ec42c185a3159a 0x214c41a880b10d2 0x168e564882300f6 0x21ea2edc1e30401)) (q (w 0x21d42d186518b8e 0xd8c38945a382aa 0x26d64e0829091f3 0xd942ce8937092d) (w 0x287441a450b8a16 0xe2c25b45a38b46 0x24de0f1848d13c6 0x16b23d5c3ed0f55))) (q (q (w 0x46455f49c18a4a 0xf0c1e68712940f 0x29361f688f6943b 0x292c53783d91525) (w 0x6640ce87850e8e 0x55441a88750b46 0x168e52b888682ab 0x1baa52bc00d05f5)) (q (w 0x112c3244a598cd2 0x112c34d4a6f88a2 0x23fc3174abf88a2 0x21cc00b8a7691ff) (w 0x1e5617e879490e7 0x80c4e1c9c3028d 0x2b2627f855a94ef 0x107a188c6830621)))) (q (q (q (w 0x1212565c11905fa 0x2b3e0a48acd8c16 0x4d4568c3250835 0x55614b815495a7) (w 0x2ac255acab508fd 0x1ad2558c3130636 0x2b5643380170026 0x105a56bc3ed1191)) (q (w 0xd2a56cc31308da 0x93c0f94adb810a 0x124a56ec4c50982 0x41c1ff449389f2) (w 0x28d40fb855695bf 0xb6a570c7030932 0xa6c2d643f587ea 0x4d43534ae38902))) (q (q (w 0x2b9e2c185ac95cb 0x32a574c0a70315 0xe642a54aeb816a 0x2bbe035814695db) (w 0xa3a186c04b0619 0x18fc2f087fd03d2 0xcd43f94af18c86 0x130a579c2d1059e)) (q (w 0x16a426089bf937e 0x2bde1dd848495eb 0xac0584af9833a 0x2332015c0cf01a2) (w 0x235a058c5270b06 0x23c246bc5270b06 0x14451148f1825e 0x2bee2b2840e9447)))))) (q (q (q (q (q (w 0x23ae24088eb081d 0xca257ec08705b5 0x2bfe20d8419073a 0x2c0629483010965) (w 0x121a581c5270b65 0x23aa582c559134e 0x2c264c18b078aca 0x10024bfc97f0b49)) (q (w 0x28144404b0b87de 0x130405984c2940b 0x2c3624884a48167 0x2c3e26684910945) (w 0xc0c2094b1189fa 0x133424880b29627 0x2c5e29685ac962b 0x1cb408e81210bc5))) (q (q (w 0x19aa58cc69b06aa 0x224c29682ff071a 0x238c259438d9182 0x1c0624687008cd7) (w 0x1552471c8e3096d 0x149c4f889019202 0x2c761f683fa9637 0x28a258fc2ef07f5)) (q (w 0x246c4f54b2180ee 0x1a2c19d49eb9126 0x2c9602b81949647 0x1262593c9f30b5d) (w 0xf9c4754b29891a 0x2cae21a844911d7 0x14144c088a10b49 0x48c2084b2d8876)))) (q (q (q (w 0xfec01c83fc965f 0x2cce07b81429663 0x65259ac5251629 0xbc42014b3784a2) (w 0xfb445f4b398222 0x2cee1cd8194917f 0xffa59ec23303a5 0x4441664b3f85de)) (q (w 0x2d062f786de859b 0x2d0e20c839d0835 0x1c2c5a2c65304fd 0x2d2614f880a968f) (w 0x2d2e32c86dd0935 0x2662478c3ed11e1 0x1a824ccc6e9131a 0x9943504b4d8d62))) (q (q (w 0x1a862c182d505a6 0x105a5a7c0ed11e9 0x17420c4b5187da 0xc8420e4b53882e) (w 0xfb45a94b55826a 0xe5c1f9801296af 0xd2c487841b083a 0x107a487c05100b6)) (q (w 0x1ec4ab4b59826a 0x125c445855496b7 0x146e28d81d29117 0x201c3ab899f0f7d) (w 0xb442e6829f053a 0x203c35087d88f7f 0x51a350c5c5052e 0x17144074b5d80ee))))) (q (q (q (q (w 0x113c4f8858316bf 0x2d8e0ce899096c3 0xff2190c321083d 0xf0c1a64b658216) (w 0x10c621883fc96cf 0x100a5b4c4610aa1 0x8d42904b6b85de 0x2dbe1f88b3e96db)) (q (w 0x202a5b8c4630911 0x2c543ff4b738b9e 0x2d842d688030a4a 0x1aac35886d90e6a) (w 0x113c16982d1081a 0x204c2c18b730ff6 0x203e2e2880f0b7a 0xee4440889515e5))) (q (q (w 0x1efa579c2d30fe6 0x2dcc3fd86a1131a 0x1a863f985bd1026 0x1ffc59f81050599) (w 0x1b5c3ba83ed122a 0x160c132870b1266 0xa5c40987570fb2 0xb5416985bd053e)) (q (w 0x1fdc2cc8b730ff6 0x1312166c6a1101e 0x136418c8add121e 0xb361668b5e8d43) (w 0x1a823bac5f70b65 0x173440347bf8922 0x29c06942cd859a 0xb3440547ff87a6)))) (q (q (q (w 0x203e1778342859b 0x2c72409c329082d 0xfcc20c490f85de 0x129c59e84a296bf) (w 0x4045b74b3d8aee 0x2dce27e855a96c3 0x8c40e94b758b4e 0x5860b082b296ef)) (q (w 0xfd25bcc8b7051d 0xfd620e8419064a 0xd525bdc0a7030d 0x241a5bec36f0846) (w 0x74a5bfc2c70592 0xf1451e4b818076 0x2e0e2c18ae2947b 0x4a52eca5d043d))) (q (q (w 0xa325c2c3c10796 0x224c44c8123116e 0x219c0068ad4970f 0x942f18b7c95ab) (w 0x9f42d0827f0b3e 0x1c3e387827e804b 0x24d25bec12d029d 0x168249ac583057e)) (q (w 0x29cc0e14b89857a 0x18fc2f08625024e 0x8b42d241c38c86 0x9441d385488c4b) (w 0xaf4312827c8a93 0x249a312c89f1222 0x13fc24c4b8b889e 0x2e3e29384b4971b))))))))) (q (q (q (q (q (q (q (q (w 0x2a160d181a51509 0x103a50fca1f0801 0x23cc2074b91888e 0x2e4e24d87a091e7) (w 0xa3a5cac0750291 0x15dc4a64b978246 0x2e6e14b87b09733 0x15624c8c19b1321)) (q (w 0x198c2d74b9d8c66 0x1c5638a8630973f 0x2e5e0d381a5172d 0x2e3e0d481a5171d) (w 0x2e862c1844f0b59 0x121a5d1c669051d 0x13fc5414ba5887e 0x65c0a447a18f42))) (q (q (w 0x2e9e1cf83269507 0xa7c3d84ba98986 0x2eb629285549757 0xffc59f82df1725) (w 0x1e2a5c9c1a90346 0x1e5c542878b853a 0x199431a87b11726 0x69c0d28123051e)) (q (w 0x2eac3a7828101da 0x68c0d3869d07ca 0x24445cd878f0352 0x16f43dc41a98db2) (w 0x6a60d487b10b06 0x6a60d48661172d 0x6a60d48bab0e9d 0x1e925c9c3750945)))) (q (q (q (w 0xf941fe47a5971e 0xdf411a851e971f 0x6a42e287b48a3f 0x2e5e2b984008353) (w 0x1baa5d5c0ed131d 0xa7c3a74baf8bde 0x2ec61b384448e9f 0x2a541c1856512d9)) (q (w 0x6a60d487b0952b 0xa040d48b4f0f35 0x2e6c3c781a3034e 0x1ee418c87a4834f) (w 0x138417785bd0692 0x1e5c2e287b50f42 0x6941008a8500c6 0x1e6c2e687ad0346))) (q (q (w 0x18d4329891b0352 0x1e2c0d386590dba 0x696543849a8347 0x27c20d1c1a30e9d) (w 0x68c3d841a793e6 0x6a65a487568347 0x1a12247c2d5091d 0xdf45b6468585aa)) (q (w 0x1d5e2768a508e9f 0x25aa285c3670a15 0x11541c6478b8446 0xf8c1ab83e0871b) (w 0xf8e1f88aba87c3 0x1d1a1c6c3af0719 0x203204cc7d30132 0x27ea3c7c7d30112))))) (q (q (q (q (w 0xaf4390479781ba 0x26f23cdc1a3056e 0x62a3d0c1a301ea 0x12432e47a58a3e) (w 0x9f411e82a501ae 0x25cc14781ff0502 0x99433486390bde 0x9f232ec1a303c6)) (q (w 0x17bc32e81ff044a 0x19760f182650c72 0x181412488ff03fd 0x1782302c9e303c6) (w 0xa3c013804901ae 0x1b6444c82810936 0x994318862f1222 0x78c0dd848d059a))) (q (q (w 0x7c14040498346 0xb3413285ef0cba 0xcc41b682e68cbb 0x1b7c24d84990046) (w 0x19fc02482010cba 0x12340f184b70c86 0x13bc0dd82650c0a 0x1a7a024c1a313c6)) (q (w 0xb9a1f5c58d07d6 0xdb42c6c69b0cf2 0x18141f588048c0b 0xcc41b682290092) (w 0x197436f849b0932 0x278c2778937059a 0x12dc100804503fe 0xcc60d1848d03c6)))) (q (q (q (w 0x8021f5c1c10501 0x2de224dc1e500d2 0x1042302c8991126 0x197618183e9023a) (w 0xa2a34fcb4b0501 0x12d2145c2a5054e 0x8fc11e87ad9346 0xee427f897e8f63)) (q (w 0x1ee618184b28f6b 0x2a7a402c1230289 0x35c40a48ff909e 0x24de0d18149028e) (w 0x1b1a4b5c11d081d 0x268e27f89810f82 0x115e32086c108ad 0x15a41708501092d))) (q (q (w 0x494136828e8d83 0x278e1228538937b 0x1c4a0e2c2230389 0x2c24fdc47108d2) (w 0x9142ac4a5189fe 0x159458b4a858476 0x2a7e36c86d4950f 0x15542ac82290ead)) (q (w 0x2c5e2fb89f09577 0x2d262c484530b59 0x241a344c689061d 0x2d2e0d1845308aa) (w 0x12025b6c5770801 0x282a5cdc48506ce 0x68c3884a0b8346 0x1fe60d187f88e23)))))) (q (q (q (q (q (w 0x1a2eac1a30ba9 0x68c2ec40078346 0x178e0d185e28bb3 0x17824c9c1a31325) (w 0x68c32145e18346 0x19160d186448c87 0x17fa31fc1a30c7d 0x68c30045ff8346)) (q (w 0x8360d1820c8c03 0x241a396c1a30e59 0x68c39049078346 0x20560d188148e43) (w 0x29a207fc1a301fd 0x68c3fe4a698346 0x2bc60d18af08ffb 0x2dfa58cc1a31631))) (q (q (w 0x68c3874b7f8346 0x960d180248e1f 0x7aa0d1c1a30385 0x1af20e1c5e10c5a) (w 0x2ec65d886bd8c8e 0x12da5d9c5e10c85 0x6ec3e24bb5860e 0x17542f94bb79056)) (q (w 0x15625dcc07f0be7 0x4c3674bbb8772 0x21064208017001a 0xcd25dec5e306a9) (w 0x25ca5dfc3ad05fe 0x79c29982c9173e 0x2f060dd8280973f 0x27fa5e1c2350315)))) (q (q (q (w 0x1ae422140e981d2 0xe142aa49ff8c7a 0x1134224869a870b 0xbc40868402978b) (w 0x100c0168344978f 0x15e41594bc985e2 0x76c50a42b38ae2 0x994091828c942b)) (q (w 0x2f3615b89069797 0x13025e7c1bb0409 0x13dc5e8c4c300be 0x19f41874bd389f2) (w 0xc945ac4bd58d36 0x2f5e0f1897296b3 0x204a456c5831159 0x241a409cb5707da))) (q (q (w 0x17943834bd98a0e 0xb1c11780488bcb 0x24441328bd704fa 0x1264317891b1132) (w 0x12340dd86310db2 0x9f25eec1ff17b7 0x6ec1328205128e 0x2f8602d819497bf)) (q (w 0x104a5f1c1230c09 0x178c3444be58246 0x2f9e27f85568d13 0x128a5f4c1b30949) (w 0x8545f5c4a51702 0x1a7210ac4f909ea 0x1a1434e44f587d2 0x2fbe17c84a897db))))) (q (q (q (q (w 0xb625f8c125081d 0x2cc201cc03901be 0x8bc24c4bf387da 0x9244834bf58456) (w 0x78c0dd8bdc97ef 0x28161818a0497bb 0x81203ec5f300f9 0x246c50245f380f6)) (q (w 0x191437d4a059126 0x2fee295890697f3 0x12fe4be84bf1469 0x2f4e2618bd303e5) (w 0x6ec594891d0091 0x86c27b8bd2923b 0xadc48e421b89f2 0x13de27f8719057a))) (q (q (w 0x86c42d8215109e 0xa5c14e87e90f9e 0x171443785cd10ce 0x158c48d87b8842b) (w 0xee42428b170d8a 0xff210dc44f0a4e 0xbec1fd44f98af6 0x2ca40fb84b48f9f)) (q (w 0x2b823f4c6d90dca 0x1c8c392891b0db6 0x11fa427c48d0e3a 0x219e1dc885b889e) (w 0x21be2818501120d 0x1c6e45a88b70e35 0x1ee248ec92f13e1 0x247439885690dca)))) (q (q (q (w 0x1ee6181852713e2 0x852497c1bb04f9 0x244c4c042158afe 0x2b8602c83289227) (w 0x2e3624681bb1719 0x18fa5e9c0710ff9 0x113c5f24bfd8ffa 0x2ffe133827c97cb)) (q (w 0x16b23cdc79b0e42 0xb9a298c4510a62 0x1e2c5d94c0181f2 0x1bb62ff86ec9807) (w 0x1222602c07b0679 0x7844c94c0787ae 0x108c2ce4c098c7e 0x10d44084c0b8b0a))) (q (q (w 0x178a606c481090a 0x264a607c11d0242 0xadc2cf4c1180de 0x30564838c138b0e) (w 0x27c260bc52f0c7d 0x8a42aa4c198b06 0x10fc4e24c1b8ab2 0x30761828992938b)) (q (w 0x307e0f586010c51 0x17b210ac21510d5 0xd40c5486b8222 0x308e2b184b49843) (w 0x2812612c52713e2 0x9242ac4a0583c6 0x30a60938992984f 0x3f62ea860301f9))))))) (q (q (q (q (q (q (w 0x180e12082490969 0x11fa117c22f0ab5 0x4840a24c2b8772 0x49c2f14c2d80d2) (w 0x178c1858410985f 0x1d41024c31981e 0x30d602582009867 0x219261bc6710595)) (q (w 0x7141014c398aaa 0x83433741c58402 0xbfc1aa420d858a 0x19be1358642858b) (w 0x18254ec01f1539 0x1c2a61dc0b50102 0x155261ec4f309e2 0xd521c1c3830716))) (q (q (w 0x16c41c58c3f8b12 0x6d44554c418b66 0x182455c1bb04ca 0xa942d84c43816a) (w 0x19242474c458b16 0x18fa623c2ff0606 0x2ffa624c25b04ae 0x159c2ce4bff856e)) (q (w 0x31360228c349897 0x11c627c0410401 0x2dda626cc4d0822 0xa0a5bbc4a90066) (w 0x36a628c1b50576 0x1b419c4c53824a 0x78c25c4c55860a 0x316626584a298af)))) (q (q (q (w 0x316252dc12514b5 0x85410f4c598922 0x257e10a895e843f 0x4a006c2150019) (w 0x85400b4013842a 0x295e10a8a56802f 0x1a82558c2151561 0x8543df46a1842a)) (q (w 0x2e1610a8b848f7f 0x1c2a10ac21514b9 0x95c2ad4a5d84d6 0x297262dc5550a72) (w 0x17fc1614a5d8b0e 0x115e5bf84568587 0xcea033c0670675 0x5c33b40418082))) (q (q (w 0x2fc0ca4c5d801a 0x159c13e4c5f825a 0x1042631c5a118c3 0x1272632c127060a) (w 0x1940a3449d89fe 0x319e0ae821e80cb 0x31a60c58189014a 0xd1a635c8931105)) (q (w 0x161434b4c6d86ea 0x31760098c5c8d2f 0x7aa637c52b0ab1 0x26f452d8c718482) (w 0x31ce02a819094b7 0x16ba63ac1290bad 0x8b413e4c778a5e 0x31e62978556845b))))) (q (q (q (q (w 0x131263dc3670669 0x130a5d4c4db1752 0x9c3ed4c7d8562 0x1b9c39a8c2498ff) (w 0x1f92640c6af0d62 0x2cd64f885ad166a 0x4da641c8cb0dc1 0x4b44064c85809e)) (q (w 0xf443894c878252 0x16545004c89878e 0x238c5974a01843e 0x322e091814291c7) (w 0x1d1a646c4630e25 0x3443a34c8f833a 0x29fe0418a7e9923 0x324e1c682ff1645))) (q (q (w 0x242264ac5271425 0xde429049a5934a 0x264c5e24379894a 0x31e60fd8c78992f) (w 0x11341d883090975 0x326e2de88629933 0x327629581e70969 0x16ba5ecc50517b1)) (q (w 0x131c42f4c9f848a 0x2b1656281469943 0xcaa651c06b0289 0x32961a4834d072a) (w 0x2ef2653c525098d 0x26cc0a14ca9860a 0x28d65938a349957 0x29a2593c52d120d)))) (q (q (q (w 0x32be1478cad8482 0x1bb42874cb19796 0xee449d88808ddb 0x155416f8b109277) (w 0x22042b1866a9623 0x121a335c7b90606 0x61a659c19d077e 0xaf46564cb582be)) (q (w 0x32de3158bc4995b 0x32e618583091779 0x342653c2fd194d 0x1a3c2aa4cbb8176) (w 0x17242278844997b 0x271a65fc59911c2 0x1322660c1e90616 0x264c3094cc3864e))) (q (q (w 0xa94115820c8c27 0x33161588b148457 0x331e1c686fd0aa9 0x50a335c5270cd5) (w 0x269c2424cc98c0e 0x270405949a78aaa 0x332e48d83309383 0x103a455c1b91155)) (q (w 0x49c6604987930e 0x78418289c69983 0x333e02c8326999b 0x332a668c0791451) (w 0x126436f86d70c72 0x332e132848d0376 0x2b72669c0791339 0x6744cb4ba7974e)))))) (q (q (q (q (q (w 0x2e560ce8b94932f 0x131a553caa70289 0x22ac1404cd58a7a 0x33664d9814499af) (w 0x261a66dc0bd043d 0x25da66ec12703c2 0x21c406497789fa 0xbcc0e884a699bf)) (q (w 0x338602d84c485e7 0x338e48d88c11849 0x335263ecc7d0989 0xbb44b84cd5862a) (w 0x134c26a882292e3 0x57c055871299cb 0x337a055c1890316 0x163c2d34cdf8122))) (q (q (w 0x329e0ed8ca699cf 0x2ca2586c4cb1619 0x1aac6264a119422 0x14bc5934c4d8c62) (w 0x2f5c3318b02964f 0x33ae034814699d3 0x2832213c42702ad 0x28361d7838d0a5a)) (q (w 0xdfa5fdc52917f5 0xbb41e78ced814e 0x6d413e4cef8a2e 0x33ce08489b899e3) (w 0x330a666c1271999 0x2f606080bd04a2 0x2052060c4d519a9 0x11c44f744d586d6)))) (q (q (q (w 0x1f60d4807c93df 0x314a344c2d10d11 0xb445ea4c5384da 0xb5616a8c4697ab) (w 0x21ba5ecc4ed17b1 0xb4465c486f89da 0x2fee2778bfa988f 0x1ec205ec24d0179)) (q (w 0x1452d424d83ce 0x296e1d78c928f63 0x3102198c1bb0661 0xfa46294c4185a2) (w 0xb5627882d498a7 0x2012278ca8b1881 0xe54260480580f6 0x246c31a83309883))) (q (q (w 0x323622e8c8c9927 0x1a2629685270d11 0x28f265cca59096d 0x181a51ec4710a82) (w 0x2fe429c4cc39256 0x33560af819097f3 0x271a67ac1b90501 0x238e09188e30ad6)) (q (w 0x33de147865f03fd 0x53a67cc1e310b9 0x150457a4cfb8116 0x315a67ec491099a) (w 0x199267fc3030a4e 0xf045b84d018e06 0x5c00682dc96e3 0x6ec45442dd8026))))) (q (q (q (q (w 0x22c40a148a980f6 0x47465582809163 0x4744584d0384d2 0x22340a1411d87d2) (w 0x22c6212840c911b 0x100a54fc911153d 0xf1c2444d05806e 0x342608286a89a0f)) (q (w 0x342e03d83b9159d 0x341617c8d0513a9 0x1212686c5c91089 0xdac1744a95952a) (w 0x2fde1c58bf69a1f 0x28c688c1110315 0x345605d81949a27 0x133c4a64d1788c6))) (q (q (w 0xe5c0684d198922 0x12a268dc0bb032a 0x21f268ec51705ea 0x23dc3894b8b9716) (w 0x131a68fc5730b1e 0x72c4ea4d21864e 0xed41b84d238922 0x10aa692c50105c2)) (q (w 0x10ae22983e70b12 0x349e15a82bb0c85 0x1cb41f386c10d35 0x113c1c68d29881e) (w 0xdcc17d4d2b9126 0x34be133827e9a5b 0x23ca698c3e90385 0x2f943028ca7994e)))) (q (q (q (w 0x34d6082880c9a67 0x181420782c91a61 0x48c1668893170e 0x17402c894a9a63) (w 0x224c4608d329a6f 0x16c2699c44f0246 0x343269cc6690e6e 0x64a69dc475053a)) (q (w 0xe641cb825318ce 0x34f637e8bac98cf 0xc7427e8d33098e 0x4c1ed8ce709ba) (w 0xeac2e3887518ce 0x2d406580d1014e 0x342440681ef14fe 0x6743c287471a26))) (q (q (w 0x5140a180630332 0x34ec42287b30246 0x214c1f58d3094ff 0x18145f284d10096) (w 0x181c48888931a66 0x21142278a7f0c12 0x9940fa8123095a 0x29fe14e88dd1a76)) (q (w 0x29fe53f829d0fd9 0xb1c20783e919ad 0xa3c0f082cd089e 0x29fc1514cd784ca) (w 0x12c2094a7f8b8a 0x171453f876899cf 0x4c00b82d694ff 0x34ee17c82f506c2)))))))) (q (q (q (q (q (q (q (w 0x295c00b82db0801 0x295e1b08013001a 0xcf419d82e11951 0xb44169840c9953) (w 0x1cb41c58aac85a3 0xba2169c41311e6 0x2e3c2074aad8cf6 0x33ae0908cea9a7f)) (q (w 0x23cc20782491111 0xfbc4b742d385a6 0x6ec0da81a292df 0x34c40258be48347) (w 0x113c09188930c0a 0x19a439b8b8a9a83 0x48c2d48bcb116a 0x344c6474b8b889e))) (q (q (w 0x10c4068147191f 0x261a021c1c3007e 0xb246848043171e 0x48c6a086071716) (w 0x21142278265059a 0xa8c25681f50b92 0x3e407b80ed0f0a 0x34c2021ca7f01e2)) (q (w 0x224c091860519ce 0x10e02187ec94ff 0xb4a4e8c44f13a1 0x10a169c8931182) (w 0x9940d140438b8a 0x10c43e41a3859a 0x166446a4b8b8b6e 0x51a021c0431716)))) (q (q (q (w 0xc40664b8b959a 0x19a5c7c2fb006a 0xf9c2074067877a 0x3f2698c45319cf) (w 0x142460b40fd8352 0x31241da855b0ab2 0xfa45f845098d36 0x121452f8a8897e3)) (q (w 0x10c3b44a899736 0x7744b94b9b8b8a 0x2d40664c178592 0xdcc1cc80129a83) (w 0x29ce0938a729a87 0xfea6a2c42b0a11 0xd846a3c2db05ae 0x3526009800d002e))) (q (q (w 0x1c363868bab0505 0x1782559c6451565 0x2eae69380f301f6 0x2f026a5c265125d) (w 0xa7c3b64d4d9756 0x35461f783fa9a9f 0xcc26a9ccc30285 0x18d43738bc101f6)) (q (w 0x99433086651222 0x50c4d989449aab 0x356616f8a749aaf 0x66407b88b90285) (w 0xa8a45cc2650246 0x28fc2094d5b84ee 0xf942b48a1e947f 0x6344a48194943f))))) (q (q (q (q (w 0x265a4a4c0b91a36 0x1dc4114d5d8246 0xfbc2be4d5f8e8e 0x17bc54e8bc09ac3) (w 0x332c59486df0c72 0x332e0f182650376 0x2f024b6c56d12d9 0x32ae07b81991956)) (q (w 0x22644498cd7170d 0x335e30486071222 0xcea664c6051991 0x15a465c45e78bce) (w 0x20124e3c9c7051e 0x32e6091844f19ae 0x238e471856d138d 0x2eaa66bc2df0e09))) (q (q (w 0x78c51c4d6394e6 0x3596028834a9473 0x238a6b3c1231aad 0x35a60f188e38246) (w 0x35ae0f1830311c5 0x15140f883230991 0x35be06e81169adb 0x2f2a6b8cd6b1045)) (q (w 0x177440248e591ca 0x35ce5bf828c8bbb 0x5121b0c36105b5 0x1640ca4d7581da) (w 0x1dfc0cc87609aef 0x35ee21e84869af3 0xfc457e4d7d8766 0x35fe5e383fd029e)))) (q (q (q (w 0x100c096812905ad 0x42c094cbc71afe 0x322e0cc8c8a825b 0x19ae3dc85650cd5) (w 0x2d923dcc1e319c5 0x42c3d285a70ae6 0x29144d785a69aff 0x26be089818b0f4a)) (q (w 0x19da522c3b71af5 0x11126bdca7914f6 0x5cc14144458d7a 0x29cc4c946bd82ea) (w 0x1cc17287da9b03 0x36160378c0e9b07 0x30be1688bf1185d 0x10f421b83551a56))) (q (q (w 0xb44433838d1b06 0x361e4608a8b1126 0x27624aec06f12b9 0x224c54a4d8980de) (w 0x2a2c4384a959182 0x16b412485369b17 0x36362b288890a6f 0x13a26c7c10b0805)) (q (w 0x6cc25484ab0922 0x156c10282df09fa 0xcb412e8079145e 0xf3c1e28c5c8957) (w 0xf3c1e28872945f 0x3176693827e90e7 0x20426c8c5770951 0x364e2428481086e)))))) (q (q (q (q (q (w 0x34a25a4c5271691 0x13941a64d2985fe 0x30a204dc2ef0136 0x13bc61c4c29824a) (w 0x48c5994c3989da 0x3e407885e29667 0x32ee1e28cba9b2b 0x2ca26cbc6870c59)) (q (w 0x13944a6427984f2 0x366e5cd87609b33 0xdce1ba83730945 0x3416d4d9d87b6) (w 0x36860868b3c9b3f 0xd0a4d8c3ef1361 0x104a6d1c34d00a6 0x25aa6d2c1210616))) (q (q (w 0x974619496b87d2 0xe9c1d181929867 0xa3c0b381db0992 0x98c2bc827104de) (w 0x130c02f832684df 0x34a42094da78982 0x128625082869a53 0x19aa5f7c1d117dd)) (q (w 0x208c42f8875197e 0x17142e3859911c2 0x2f045d5892e997f 0x36ae227866a9b53) (w 0x1d9a6d6c5ff0c95 0x1af42424daf9b56 0x1af622783b910ce 0x34aa6d8c59911c1)))) (q (q (q (w 0x1b1c36286d90246 0x66455b848505ca 0x1e1414a876900f6 0x202c6d8844f135e) (w 0xee43e9885310d2 0x361a4d7c84510ea 0x196c34886dd0d9a 0x34ae22786530cb2)) (q (w 0x1b443348c171ac5 0x34ac35e892f1782 0x21146bf878504ca 0x2e6c43a88691016) (w 0x238442987ed0376 0x1f4c65f8599135e 0x364a35ec5c71046 0xa5c5cd49af8bc6))) (q (q (w 0x1af414f8cbf0d7a 0x32fe14f8b9a8d7b 0x1af2695c5c30d79 0xb1c2d846bd8b92) (w 0xee461c4d638b16 0x14f438b4c3990ca 0x35fe36c88ec8e2f 0x13026c3c3b9162d)) (q (w 0xafc4c14db189b2 0x36d60cc8db3887e 0x1222604c1dd1811 0x36841fd4db788ba) (w 0x118c6834da18806 0x118c59d84889a0f 0x36e644f85a49677 0x3e460487fd051d))))) (q (q (q (q (w 0x28d26ddc26501e2 0x7ca51ac2c903ce 0x17e26184c100be 0x15f26dec1190289) (w 0x8120d7c1af0362 0x6ec03d89db0476 0x114429685b29b7f 0x370615f88b88b67)) (q (w 0x370e0a3801f0285 0x37160f4830b11c5 0x371e24884cd0981 0x235c39787e90e61) (w 0x13fc2468c190a4e 0x5862c881608fd3 0x33c22c8cd3b07f5 0xb6c20b4cf1857a))) (q (q (w 0x17bc34a4dc985b2 0x12ae1de84aa9b97 0x144632286f10a21 0x129a48fc3b7123d) (w 0x16145ec4dcd899a 0x2fec2aa4dcf8b0e 0x2f3615e8bcc9ba3 0x27d2472c26511c9)) (q (w 0x331610b81ad198a 0x374e18183b90975 0x253263dc36b18f5 0x37560d881ab09be) (w 0x203257bc19b15ed 0x2c3a88dd7853e 0x2e926ecc011002a 0x2f642aa4ba58772)))) (q (q (q (w 0x6c40d5898a9bb7 0x20324c5c4a50a42 0x377600880150016 0x50c5e9cbd30291) (w 0x378617f84129bbf 0x6c40d68bad0991 0x1e9c2808bad8772 0xc0c17f86ff0d36)) (q (w 0x1cb436c83e705fa 0x1e4c694840f0826 0xe8432b47938f52 0xbf41938395133a) (w 0x156c12e8bad0032 0x19dc69587b709fe 0x4400580151752 0xee419681b1035a))) (q (q (w 0x1c0c3488495080a 0x1e3200cc7b30d5e 0x1b0c51c8657853a 0x4400580150032) (w 0x663d986af0dce 0x4435e8ba90f65 0x1ea620281b1035a 0x125c36c86ff1759)) (q (w 0x1e9c3d487b709fe 0x15a417e830305ca 0x6420784130f26 0xc9a00cc32d092a) (w 0x4466289f519fa 0x35a432b41ad835a 0x6b43618dd90606 0x4400580150a9a))))))) (q (q (q (q (q (q (w 0x643d18405065a 0x6ac108898a8033 0x6440641ab8362 0x66008800b002a) (w 0x1d420d6c2bf0e31 0x640918211853e 0x440058015101a 0x4fc51389de8033)) (q (w 0x36b412f465781da 0x1ecc14b87908f27 0x30642de87ba8f53 0x1edc0d584cd0d86) (w 0x4400580150a9a 0xb7c3ed868b1182 0x19dc1f6807b07f6 0x15342e281ab09c6))) (q (q (w 0x5400580190d6e 0x1ecc10887b30022 0x2f046e58c0489c7 0xb7c076829d0cee) (w 0x5434c83fb11ea 0xee41f680110016 0x99400c86b70f66 0x2c00a84e30f52)) (q (w 0xd6c3e740198022 0x6410844e389f6 0x138c0d740198f66 0x1eec22786b707da) (w 0x874008800b002a 0x203400c832d0b7a 0x846008800b002a 0x2c00a85bd1019)))) (q (q (q (w 0xd7c27d44e38022 0xfb410e8813035e 0x331440641af865a 0x1eec22786b7035e) (w 0x542a6821109c6 0x6422380110016 0x642e287b28033 0x6be1638aae8033)) (q (w 0x84625a830d0965 0xfaa0d5c4e10355 0x70448886d913c2 0x6ac27f8698843b) (w 0x2c00a854d0f6e 0x377400c87990022 0x194c6498658861b 0xac456e44b384ca))) (q (q (w 0x332c3d384d90166 0x4400580150cee 0x16f414e82170362 0xc3434c82970da6) (w 0x542a685c50356 0x643cc80110016 0x173c3cf40199bba 0x3c45d940198032)) (q (w 0x6c607684028357 0x155a10bc8cb17cd 0x13fc29385831906 0x2c00c880c861b) (w 0x127200cc011002a 0xb6453344e384f6 0xcbc24b44fb85b6 0x1b0e58089068d6f))))) (q (q (q (q (w 0x1314260824f0a95 0x1e9e00c8d468f33 0x19a437387371849 0x136456e47a98cca) (w 0x61605281848f67 0x156a3dbc4e112bd 0x31823e7c3bf04ba 0x204e49882bd037e)) (q (w 0x262e5e18a030951 0xfea4f0c5bd0f31 0x31e44834a2785b6 0x299e2318c5e9473) (w 0x1042557c45b16a5 0x164c6b044118aca 0x2e4e5c9895e9753 0xdd40e9802f068d))) (q (q (w 0x2eb64af84a30466 0x29725e1c52d15cd 0x4341ff4c2587ce 0x320e07885d898c3) (w 0x324e56a800d0f4d 0x33161e58b85002e 0x318a695c0851a81 0x1682631c911113e)) (q (w 0x32dc5f84d418ac6 0x2f142074cb78f62 0x3f607e89930246 0x351e07881bb1a05) (w 0x121a6b0c9c30409 0x372e1d98dad8876 0x1c5a5c5c07b1715 0x35ac4134717863e)))) (q (q (q (w 0xa5c3f84ddd90c6 0xec0eb4de390fa 0x2c7a6f2c40316d6 0x75c27082ef167a) (w 0x27320ebcde5006e 0x379609189cd83c6 0x1f6c34a85ef0501 0x23d41fd80ed05be)) (q (w 0x379e03d81b307da 0x2e022eec2650bb9 0x3dc20187891406 0x379c41c85dd01da) (w 0x212413b81b304ca 0x1db43eb887d0b9e 0x2e061778b3c9407 0x209c50185cd10f1))) (q (q (w 0x280e43e827703ae 0x379e069839b0195 0x2d7a5c0cb81167d 0xc0c4e34de988ce) (w 0xa7c5014deb83c6 0x10442ce4a0390fa 0x17bc44987291bdb 0x123434f4def8ca6)) (q (w 0x11341d684ba9be3 0x330e66181469be7 0x280a6fac06b03d2 0x1b82501c87d053a) (w 0x17bc392827d0ace 0x13fc59486df0dba 0x37e607881c29bef 0xffa572c13315c9)))))) (q (q (q (q (q (w 0xde1f6803b006e 0x105a01dca031bc5 0x1072260c4c10746 0x176a501c39f0746) (w 0x338456e45db80f6 0x1ec4e189da99c3 0x27de18f89f69387 0x378e07b82bf0505)) (q (w 0x302256fc3f115bd 0x141c2d24dfb856e 0x32bc1464dfd8582 0x37fe1b282e8995f) (w 0x2d7a6f8c1bb1be1 0x12446e64b5f88b6 0x38062338d3a9b9b 0x31825adc19916b5))) (q (q (w 0x88c14142f185e2 0x26fc6e34c61844a 0x138440749bf8922 0xc4c006480f8fc6) (w 0x286c20943139562 0x286e091889317c6 0x53a558c2f50805 0x16244f84dc78212)) (q (w 0x1a0c33e8641157e 0x32043d48b788cfb 0x17143f74e0383c6 0x4d40998dc88fdf) (w 0xbf42f343f587ea 0xfb44a084170232 0x2e2c3ca89569b93 0x45a3cacdc9088e)))) (q (q (q (w 0x1b943d64dc98012 0x266425b47ad8cd2 0x1adc46944b7891a 0x1c74391891b0db6) (w 0x2cd43f146b7891a 0x1b1444f88c11212 0x160c43388d38d8e 0x1a4c25c49998fde)) (q (w 0x160c46944b9933e 0x242440746938fde 0x160c349847f0756 0x29543f2480f8fde) (w 0x11fa469c2fd0632 0xefc5664e0592ca 0x3022566c19d132e 0x1c545504e0784d6))) (q (q (w 0x16f43f641bd837a 0x266c1c18bd48e2b 0x76c40789f50876 0x2de41f382fd14e6) (w 0x1f9c2078be5116e 0x1fbc70187e5065a 0xb0a550c123089e 0x1b84245843f17ea)) (q (w 0x14943f180b31212 0xb1c1648ba1166a 0x1f9c35888b50e6a 0x2de622787ef0b06) (w 0xff45ea80ed1859 0x203c39b843b150e 0xf941f382fd0cd2 0x2de42078be51542))))) (q (q (q (q (w 0x1c7430386d70dfa 0x1fac70187e51a66 0x1f9c19685cd0afe 0x113c14e87bd0fde) (w 0x1d5409187150fe2 0x2c62550c7ed053e 0x30144028b79004e 0x1a2c36b843b086a)) (q (w 0xee452d871d0c0e 0x15fc3f58d331332 0x1fbc3f387d90b9a 0x48c38a87f1089e) (w 0x1d546b587e500f6 0x1fb414e87bd053e 0xb0a4cccaa10fba 0x1a82161c2c70592))) (q (q (w 0x1b6c3ee84970916 0x228c39187e50772 0x160c27f89090fd2 0x1fb2350c7ef0f7a) (w 0x13641a14aa18b9a 0xee448d87dd11a6 0x1c7416f87e50756 0x242435087e91146)) (q (w 0x160c55087eb09fe 0x1fb414e87bd0fde 0x26643ef87150fe2 0x315c17e880e8d43) (w 0x1f743df87e50e76 0x1cc41dc889f0dca 0x1a4c59a847f0e5e 0x1a843f185cd0fd6)))) (q (q (q (w 0xa743de87ef0b06 0x26643ef87150fe2 0x12dc3f146938fda 0x1f7420d8d3b05fa) (w 0x2454236813508ce 0x12de16f83ed03c6 0x2d5c25b8ad30fc9 0xfec59881050da6)) (q (w 0x10fc3b983ed11ea 0x266c2ce44b78fde 0xcea350c7ef092a 0x18444a789d308f6) (w 0x1ec35087290e46 0x1f8c17c8dcc8d43 0x4643ee82fd0d42 0x25043d58037082e))) (q (q (w 0x1e441fa844707da 0x1a4c22387ef0b06 0x1d544cc87df096e 0x1fb414e87bd053e) (w 0x1cc201bc7150fe2 0x1a862d787370f5a 0x2dfc381825b0aad 0x2c42ce83b70e4a)) (q (w 0x1a8416382c917b2 0x78c2e687eb0e76 0x112c22880370fca 0x26643ef84b70d26) (w 0xa7414f87bd0eaa 0x1fc42c187e70fb2 0xde3f687ef0e2a 0x2304108c67d0421)))))))))) (q (q (q (q (q (q (w 0x1c6c44344b79236 0x1a4e0af81928cfb 0x2f92369c25b0ab5 0x48c33e471585fe) (w 0x173c3f0471b889e 0x15f201bc7ed006e 0x3740708419085a 0x34ec2898c5881c3)) (q (w 0x1c403589928e77 0x63e05a818e8eab 0x2cfc17785770f6d 0x1e461df893e8ee7) (w 0x1c5a3d6c09115f9 0x14dc2d847178996 0x16c617789168a6f 0x15523dbc10d1431))) (q (q (w 0x37416c47bd9206 0x1f665a88b571282 0x10ca3eec00f1b91 0x2d7201cc3fb0072) (w 0x2afc5444433833a 0x3ae0b180ea8fbf 0x277a3f0c0b5019d 0x1f6447a47e385f2)) (q (w 0xc823f2c3ed1662 0x160c6d94321826a 0x1b6444f8a988fcf 0x1fb607c8c828fd7) (w 0x34aa3f7c44f1529 0x2ddc1bf47f1879e 0xb9e01182e6901f 0xb5a469c107050d)))) (q (q (q (w 0x1ad2481c4a713aa 0x240c0e886b58f4e 0x6600c87ae9207 0x1ebe2a08ba90025) (w 0x203a48bcd3b0945 0x24fe1be837b06ee 0x34ec48b851b1b99 0xd7228dc4cd0922)) (q (w 0xd321aec101021a 0x31c24ccc2eb079a 0x2a0a4cdc30f1b2e 0x13344df4a1981ee) (w 0x2a0e2b68c64937f 0x2a261468c71051d 0xe1c28782e50669 0xcd62778649071a))) (q (q (w 0xcd41c380411325 0x10341f383e9120e 0x2d2c3788ae70826 0x224c32186450c7e) (w 0x92457340419182 0x375400c4335910e 0x143e2688d22870f 0x14421f9c3f3155d)) (q (w 0xc7c260451189da 0x1bc6025899a8983 0xcc24cdc4ef1565 0xbfc6f9433184ca) (w 0x1cb6168872c952b 0x3322550c0f11a05 0xd9c5d84aaf8246 0xe6e1cd8c669567))))) (q (q (q (q (w 0x34a257ec11f1be9 0xd7c13742d185a2 0x12ae0fa84aa84df 0x1bec1aa84530a6d) (w 0x108c2d04b35987e 0x88c24c4b5d8b0a 0x1c0c39186db0ab6 0x24225bbc5690e4a)) (q (w 0x294c0ff4b798b06 0x233e15f88ce94a7 0xa9e15382a50519 0x1a7a3f8c0a70fe1) (w 0x8042598023003e 0x9940f18bdb12d2 0x115a00fc1bb091a 0x2cbc5e5840f0712))) (q (q (w 0x8e09188991126 0x12ce19d8dff0671 0x512234c46919a9 0x26de03b8b21136e) (w 0x371a5d4c29d0fa9 0x3940c940918122 0x78c29386a081cb 0x279c32f82909763)) (q (w 0x30b61f685908cbf 0x24445e080f90661 0x199437386350cc2 0x2c7a61fc28f0663) (w 0x3c46234c5987de 0x320e25888f298cf 0x1fba25fc1e3097d 0x1fbe30386110da2)))) (q (q (q (w 0x2f4193805d1295 0x2b7205ec2b1073e 0x97403e4cc9864e 0x380a03ec20103fe) (w 0x2092681c123089e 0x2eb2691c8611b56 0x34a62488d1905de 0x31b61768c6d0945)) (q (w 0x264c2f18bc51b25 0x1ec4424d2b81fe 0x50c6c28148910b 0xd544088dac9b0b) (w 0x3036606844d0892 0x148e11a837d0a45 0x2b6a6cbc44f0669 0x1a041734adb863a))) (q (q (w 0x33ac40a89371b0a 0x190c33f8a70902b 0x14ac0ef84b48cff 0x2a6e17f8a9a926f) (w 0x226444989d70519 0x36b617b840293af 0x75e1fd81d71731 0x258e363856512c5)) (q (w 0x33ea5ccc3ad0909 0xda42ce4cfb8212 0x29ea1b4c43b08fe 0x141c3694db387b2) (w 0x34a62678d289b8f 0x1e4a651c11f1945 0x37262aa85590452 0x317a570c3a115c1)))))) (q (q (q (q (q (w 0x32c1bb83db072e 0xdde05a808101a2 0x774334863914a5 0x317e21d8a2c94a7) (w 0x162c13582c7055d 0x162e5418a72855f 0xb42541c7fd13a5 0x215a6eac6d91126)) (q (w 0xe8c5d088ff1362 0x11c447f4df38a4a 0x118c47f4df59362 0x119c47f4dff88ba) (w 0x1aa434c4e0388da 0x382402780d09c13 0x1a62704c15d031a 0x34412980511a12))) (q (q (w 0xe8c1cb8e09043e 0x1dbc47f80bb0146 0x38263d180a5014e 0x13c02d839b01a1) (w 0x64c0ca815b0d32 0x1dbc47f80bb1c12 0x28c05380a50f46 0x5140fc82808737)) (q (w 0x19a430885ef051e 0x37cc14e87370f92 0x147c2d388550ba6 0x37fc41d82650aba) (w 0x10b4701882b1bea 0x174a0fcc39711fe 0x340c10a87c9053a 0x215c3d188510a3e)))) (q (q (q (w 0x81c15142159076 0x212c10a85cd0abe 0x94c10f82b30992 0x3b43d180d103f2) (w 0x17402780a503b2 0x37fc085875f00b6 0x46408980371bea 0x64c701882b031a)) (q (w 0x28c0828699016a 0x60e053839b0306 0x56c0c18105030d 0x22245438b7e8307) (w 0x7664608ae6830f 0x1ad210acc9513e1 0x4c456842a38202 0xe6e1368e068567))) (q (q (w 0xda216c4b117c9 0x1d439044b1852e 0x214417781d68a3f 0x9943e882771782) (w 0x34cc67c8be28abf 0xc2c6c64699889e 0x33744c487370702 0x264c604866915aa)) (q (w 0x36ec37d876f048e 0x191407680f101f2 0x194c678855f0c7e 0x19f416482c70d32) (w 0x201c432844f0246 0x99449987830fa2 0x342435a430b8b06 0x1e0c1f689151662))))) (q (q (w 0x20cc2c182651266 0x16f443c857f0616 0x1ad2185c5c510ee 0x231a2afc111020a) (w 0xc2c3b3457f8222 0xa7c41085cf1086 0x30fa185c29d0962 0x33c43cd469983c6)) (w 0x18e42f78997040a 0x79b8c22 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,32039854985043496312889349),(1,1253416),(3,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,1966243),(15,4685936921013209440297),(17,562164084371668669231604741025379803037721),(18,34714098371530974360876913147404806476809793323014),(21,7674764363555627212942),(27,1474612),(28,619037123106298518987569537158),(29,17047003262),(32,309073252423276170384538187657179788771233073170071596),(33,9335092931777203462169),(36,108202661339683947062591529),(47,8781695141208057561256),(50,10330320810210796642311),(51,12101573059248230899719),(62,49183727934602858485059269188141498372),(72,905309847033135237),(76,1117003217700716560),(77,1031438677367398553),(85,1117005968896663700),(88,38388006967749042118557776),(89,9187550532977523703905),(94,5152326322788222405887375858794695),(96,1085494517682479270),(108,1270064574820999191),(109,129660319644891343849947155),(112,8338914727846705537171),(114,122055925325966),(115,12081062043),(116,116010960257179),(117,986406527840714899),(126,3813571724790965256683877418213338007088447492),(127,19949194611137382822494212),(142,3468379716618840866835),(148,110511791480980),(150,110511791513753),(170,8412530502476195242009),(172,155039394127890),(176,139100771729555),(192,703187724824897537175839735820),(193,1026907036569444452),(194,779209057533853841),(195,63473212944555885574409613688323981356),(199,999883789739106439),(209,51509734987502575367690101888523583492),(210,13135027591934862721045),(211,13245334269153927553118),(212,548888),(213,17613609726801040847736056702350442500),(214,4612194980714175078429),(215,210015244632123),(216,1605653),(222,32644723813277031559536645),(225,252559716987521837668862312452),(226,732948758531360015135107252228),(233,810742502202318980),(234,1026915284316102788),(235,75264192591695696098656424),(236,1860056473481887838),(245,10847144907794660253702),(249,95668787273862),(252,2665249425799511272530881656822927994923434004),(253,1720444884831576111),(262,37480611392548597035008028),(264,285879038751113741322322267948967764501564111989571650),(266,115465624213973144219402310),(267,14056981996249889415216),(268,7674552683927042113669),(269,38387564200849228427763744),(270,15385071001762416197637),(271,102266259734690),(277,37480611401557445557133340),(278,11363685274753373192237),(279,13577312588992682000429),(289,170427658133519),(291,13758963860),(293,129359121261711106125381646),(294,1612459097813557295),(311,767592647460862374032086106134),(314,102266662445202),(316,107598382906348208862437427),(325,170428396429350),(333,3137889),(337,1080948033208762500),(339,170428396429334),(341,13024369627894126944264),(342,1878030185027371028),(343,1878070867628875802),(344,1144046262788087982),(345,1040449725516685447),(353,38387305766268417840873500),(354,1010191111911895880212456988738),(358,67),(360,59157582676319694354885823030704128004),(361,68623971425745345577507974570825662468),(362,30226798351064124178899015),(363,887298196832829572),(364,896305396087570564),(365,950348591616016516),(366,124809201172684),(371,1459208065542299657),(372,1459221259950268420),(376,115462211051653),(377,8560320698774204096645),(381,1026932878649892996),(389,136905304703048),(390,38388006967746293205008432),(391,12027736546106405347334),(392,14462706768234515324934),(393,8043748802220925706402),(400,999917328870793351),(403,963883583378350214),(404,1035941177416278150),(405,1035945575865442438),(408,93997782959209305279373337),(410,1720444885033271343),(426,15053020595190753755202),(428,923326993851793540),(430,932334193576419462),(432,65894242622850078675615876),(436,114860939934234693262360653),(440,129661279064764051601522700),(441,1044961022799651021),(443,8855446071658547388551),(444,623994323909329235073576566948),(449,1657386792527716423),(450,13577312605488510918735),(451,15369576611),(454,15237582624165011775561),(456,7933005284632488460420),(457,128452427041132916653998094),(461,32038969419713175794016260),(496,1080987069898621072),(497,1482899),(501,11363649242107861958661),(505,123709756727431),(506,1040453574143000708),(520,1540298698364862486),(531,1270067325613342747),(532,1040449725517078678),(533,15495837029652341907482),(534,846789374361613980964590247961),(536,14698111124),(537,10330613570575056158737),(546,307041169708493860410606764060),(555,2150173131189928839054456693186604),(556,311992929939422362203222278210),(564,140202430668950),(583,222108194734179),(585,15436906723),(589,10920936384940078211079),(590,13134644792563807584292),(592,8744788123567038808212),(597,61151141169391593414703951042989858833),(600,2039860),(601,99143871148959455724503044),(603,37726427264749947154098793598728608058268772270146),(604,2292184663154700393794776561139737),(605,29319919505397767626555414),(606,72543814246074256494542984),(607,4058747622506614882345),(608,8560329705974398599375),(618,3431418694817707868166),(625,881451091072472774498098520085),(632,123324527485173324740878398),(634,15385134050510213890067),(635,4612194981816908029993),(636,1466516),(637,9408807840581996822660),(644,539068416266718458408634578121970246172713),(645,4612235513113841639501),(647,127008962322565),(648,37480722248663321169739820),(653,5050891988826462662457761843183748),(654,1135039063399366828),(655,2271892336428547960621492194189321),(656,1135039063399170220),(657,138554371768461),(664,14093884496543895789647),(667,945896811412547764048678862926),(668,13503584176538181550126),(676,131957436235919),(677,1144046262788145326),(680,122060220735623),(687,131951932645510),(695,1909593318791725106),(703,115462211084421),(709,12618969110135473250311),(710,262470492037476336092465086468),(712,125908712833230),(714,1148555905367113890),(715,136353871487108),(721,38388006895683750760792096),(728,125907571548307),(729,14093884491595690663998),(746,1751936540138848260),(747,122056328003731),(748,1769950938648330244),(749,10920936402532599889945),(750,26296830039966268799524884),(751,124824616366432827151122451),(752,1823994134176776196),(753,1842008532686258180),(754,1661881595122647120),(755,24181209932196912868540424),(756,209460992057364),(757,3800452665382795550742),(758,15369142405),(759,3547445),(760,89464237222577360865640473),(761,10920801280799883427865),(762,3252489),(763,1724931989905735712),(764,3481873),(765,3514641),(766,3547409),(767,1751958533056086060),(768,1769972931565568044),(769,1612345298024652847),(770,1860038328989302806),(773,2892057),(775,3514649),(776,3547417),(777,1274554979637575684),(779,3318043),(780,3350811),(781,3514653),(784,3318049),(786,15385147558008279416877),(789,3252519),(793,3023145),(794,3481897),(796,3547433),(797,128452426897000134244352014),(798,14352044320389790793794),(799,1783483730447679532),(800,14499618272979467206722),(801,1819512527466643500),(802,1842030525603495980),(803,14794766178158820032578),(804,14942340130748496445506),(808,16644972668),(810,9371909852130196578344),(811,99139849668679392011952149),(814,12618036865012607426579),(815,22065183820427447075282966),(817,3137847),(820,3547447),(821,4685981958111276752969),(822,1720545490481061935),(823,1819512526996881452),(827,756685010740740136),(828,3252549),(830,4686035996358532907030),(831,262467771732989741396790706180),(834,218259904036963),(835,3318087),(836,314470926228392185669124931588),(839,3023177),(840,3481929),(841,122060488810638),(843,126035128804232467466305562),(844,31133566336097861371109398),(845,14610298737421724516418),(846,1878068121400131634),(847,30528992813381748808515604),(848,4686022494356817559590),(849,900800198816596040),(850,1134987379439861884),(851,1143994578694602878),(852,1212563),(854,3449175),(856,3514711),(858,131951194325124),(859,115154243088435036375621705),(862,1139536063473451095),(864,13134590742770001485897),(865,3991987215781190081523141789265487285484634156),(870,3514721),(871,1008886589873487968),(873,13577312604387119833129),(874,107605761626495690282967060),(876,3416421),(877,3449189),(878,3481957),(880,14020088513050473963580),(882,3449191),(883,3481959),(886,277331515939669825596911108140),(887,2271899778577775274351287710793772),(888,30830486416546752706707495),(891,1031448572636463213),(896,13134644792563942072388),(897,3481969),(898,13134568224770857803817),(901,1860053722890649650),(902,126041880344071047817273380),(903,51177427936563469212387987540404125700),(904,51177427936563469212387987541813526534),(905,136354073264332),(906,103367843486942514576433177),(907,1085494519158989007),(908,4612194980714644938793),(909,4686035998007800348697),(911,1715933587817988144),(912,33853833920188962826453008),(917,15237582613719651172374),(918,119998505593084561550655492),(924,8855121781692070961176),(925,8892371100950639263949),(927,34156139337704901708029969),(935,138554573168781),(938,14647043593583743614985),(939,307042076661112988414421516332),(946,1384472),(951,14698127508),(953,76171514195260163705348244),(954,38387453493361538668937248),(960,936843840786145422),(965,14021128846212858257453),(967,9150490364358582894632),(968,106389641527148872808505361),(969,32038674262801896899411984),(970,4361238028921011934355982607654920),(971,118210788761747),(972,76775645027646455489872070),(973,39553282009306583006883116846330561052059925397512),(974,923348434261475464),(976,14942159953224739758086),(978,1080994217998917780),(979,80273342496881),(980,11474446833129337110566),(981,127008492937417),(982,7785431311701242953865),(983,77077839584555615481380999),(984,11438305440071300743187),(985,75264155684696749931561094),(986,309519165702428384634585186336),(987,115458989695109),(988,15237582624166085640233),(990,1616854396015837264),(991,9187519006129790722216),(992,15385147566807594008612),(999,13577312604388260651025),(1004,999917325649092740),(1005,12101573072442572177416),(1006,810733705035423879),(1007,65803925514002631188444720421774032925),(1008,114358941220999),(1009,125908510998661),(1010,14899929250),(1011,38388006895683748143300637),(1012,38388006967746293205286953),(1013,15385147566807593812028),(1014,14499438108649850052614),(1015,10367642179909597126688),(1016,923348435066822791),(1018,29319845686892426971840520),(1020,2150190453584585897409895756611588),(1022,1787965337627713540),(1023,1085480220675416200),(1024,13208440776058035019817),(1026,10330568534579856220180),(1028,1720444883154198590),(1030,136349240836228),(1031,584376917884737610024945615016),(1032,123314603042287727034376258),(1033,114859316620751259287593005),(1034,46524744610296222429038937919946170386),(1048,15385147558008749203476),(1056,1008926177124515936),(1059,138555176222816),(1063,115154353777909426801123369),(1069,12987079838376689066064),(1075,106390158108042179981795401),(1077,15369216133),(1079,279807395833728110513388732462),(1081,9371927889075674161278),(1088,12618036868861838114889),(1089,12618036870511105556559),(1090,240188780772654411993527296020),(1091,1720444885033271358),(1093,34156213174253781957345348),(1094,28412966809682178847457300),(1095,108313439240333),(1096,136354408882380),(1097,3383639),(1098,2810185),(1099,1481735960290443286),(1100,3383607),(1101,2547993),(1102,2287634973514098982932),(1103,3416445),(1104,3121505),(1105,37783433354953239219109968),(1106,37783433354953239219109920),(1107,37783433323428041827393568),(1108,250085952787434856848778534932),(1109,51510160965148391581751650419803832326),(1110,14093884498193834369086),(1111,2810137),(1112,12617996335915704442950),(1113,1589840493758890006),(1114,1544804497485185046),(1115,1540282755446104086),(1116,3579060196456140087321),(1117,2056340),(1118,170428463489046),(1119,17114521753),(1120,3383679),(1121,3137917),(1122,1013428127551529110),(1124,115462211281029),(1125,3121521),(1126,37783433377478385121067088),(1127,11363757328498918924313),(1128,16711123040),(1129,99517749035155),(1130,16711139452),(1131,38388006967749042118574128),(1132,3121461),(1133,17114521750),(1134,16980574334),(1135,16644030588),(1136,1032316),(1137,463918595072901145),(1138,3210012724991264759828),(1139,1044961021121839240),(1140,8707894651363880632489),(1141,29319919527921814218211350),(1142,195720251220004),(1143,327704),(1144,15101255833),(1145,115465033918161135642271766),(1146,1761428),(1147,14094541001),(1148,136354073264205),(1149,4169450589554852831249),(1150,38388006967746293205008422),(1152,1724940787072729168),(1153,594281345004146879235148103814),(1154,90720246595717),(1155,262470492037476332793191841836),(1156,14020088513050473963612),(1157,896315842521899142),(1158,14020097521898996146236),(1159,15369691337),(1160,3416373),(1161,279803768724151286813908172808),(1162,118211594494087),(1163,8707908163813708087502),(1164,112713432014995),(1165,3383655),(1166,314473646385412919117069566022),(1167,13577312605488041173069),(1168,1139532766213980314),(1169,82473372508302),(1170,38388006967750141026107440),(1171,115465033918152339079282710),(1172,2271904730338006202848682145497134),(1173,227052506890262),(1174,169877902245910),(1175,11363649245956354228265),(1176,14020088513050473570349),(1177,37783433305389451108917273),(1178,14020097521897922011165),(1179,13208377720165357707305),(1180,1391681012522254396),(1181,279805582297442758076450619465),(1182,905307647808536721),(1183,8449626711986783191181),(1184,14899929238),(1185,38387896287284599256899625),(1186,169328817643540),(1187,2531625),(1188,76775054650740512065200264),(1189,9371954913422083276942),(1190,1044961022799585444),(1191,3449161),(1192,37783433305389451108974621),(1193,136899399221272),(1194,2892105),(1195,29319919473868721944264712),(1196,4686022485557972975654),(1197,15101255888),(1198,10330361346456203501573),(1199,76171182117838041390874820),(1200,37783433377471237355864141),(1201,1589839394113216572),(1202,1589839396126556220),(1203,37783433305410893599178784),(1204,169328817643556),(1205,1540282755445891091),(1206,12618144956902162350131),(1207,137453853434013),(1208,9335097462319832735945),(1209,170428463489062),(1210,1724931989905834064),(1211,1044961022798831685),(1212,2810167),(1213,8560320698774472663204),(1214,10920927384338698674214),(1215,37782916796576829731733536),(1216,12987016787981905764384),(1217,37783433305411993916112928),(1218,1544788004811014176),(1219,3468379744108309430294),(1220,3468379737511440990233),(1221,8449626707038511014036),(1222,3514697),(1223,1212485),(1224,12987016787982039621649),(1225,1787965337157812228),(1226,122058341326998),(1227,10330613552982870114321),(1228,1085495067304075400),(1229,33854018585804027250196524),(1230,12101573072442572193800),(1231,99136086609449551411879961),(1232,12101573072442572193860),(1233,309519165702428384634584989728),(1234,940942028867029695485570678852),(1235,34156213174251582665654304),(1236,34156139337732942207516704),(1237,34155733486834876428845064),(1238,34155733495842075683880992),(1239,479136350120297425260026517543042636890116),(1240,17114554525),(1241,2531609),(1242,2287567419519688425480),(1243,34154847935006555813085201),(1244,86321596080261),(1245,29319845686869884097691656),(1246,170430141087763),(1247,1121527164602982526),(1248,7748497032860723172618638663098462),(1249,250085952787394322802864758806),(1250,12987070831177568067609),(1251,3800421130838011592726),(1252,1661854653530554376),(1253,1261030437799796743),(1254,1396172512890789910),(1255,1720341),(1256,15200689127221835259936),(1257,10330505466592283009046),(1258,1044961022799282309),(1259,1860034479557951510),(1260,10330415389651463372805),(1261,10920927384338228887560),(1262,8560226109437798293637),(1263,14430011540),(1264,75264487753128169021489350),(1265,13503584176538181550119),(1266,1337586683192967176),(1267,10920801280799883444249),(1268,1612349146651058246),(1269,15237506057473788264470),(1270,12101573059248230899720),(1271,140201625510042),(1272,14093884496544566927454),(1273,3137895),(1274,1121523316177813670),(1275,1040455223410835663),(1276,123709756727494),(1277,140204377366732),(1278,14430027926),(1279,262472305979671133941301526556),(1280,9408654724793481052317),(1281,131406069620886),(1282,15237474527328594370601),(1283,122060219670551),(1284,170427591024662),(1285,21104030014092485154287791127778426921),(1286,4685981949314176983088),(1287,38388006967746293204910118),(1288,34156213174254881670037540),(1289,1612356293946564678),(1290,1071983720074371111),(1291,107598382897330015296585737),(1292,10330415388002196004872),(1293,124830151204916428565831705),(1294,1117025213370474697),(1295,1603362837983027236),(1296,8855401035659521876039),(1297,1044962122310688903),(1298,37783433377477284535599152),(1299,882794597205459076),(1300,12101573059248096681992),(1301,1013430327111630998),(1302,38388006967749041380261936),(1303,8043721778971679006760),(1304,1116971880008785961),(1305,114358941188231),(1306,4686022494356817879087),(1307,8560329696077853819015),(1308,34897455101275552221723189660698893114725278105644),(1309,945897420524059596485428904015),(1310,9408879922918737887377),(1311,28412966854740718129430536),(1312,1720444885033402430),(1313,1130533264211607716),(1314,12987016787980898795549),(1315,139102919516317),(1316,3023129),(1317,118209647976595),(1318,14430085321),(1319,1117003218305556617),(1320,38388006967746293205270608),(1321,1950086129596571684),(1322,13208440776058035019846),(1323,8412697195593711812756),(1324,2941239),(1325,4685981949314176983048),(1326,1860055372158091323),(1327,12987079838376621506589),(1328,122055858200711),(1329,208915598762076),(1330,14429888669),(1331,123708950913159),(1332,4649056922774018572332),(1333,1612345298024710185),(1334,7674777890300112208007),(1335,122408425186410819356295234),(1336,1459210814321369092),(1337,1396163716596441095),(1338,1603340847884836932),(1339,14508622639543973983731720),(1340,936859233948934277),(1341,114362699358343),(1342,779209056929824904),(1343,1022576859608056048776135254020),(1344,84626615338611193600483348),(1345,983009018693486857191271112708),(1346,1657386790648406055),(1347,14093884491595489370191),(1348,93702598165043754723098630),(1349,210015244607582),(1350,1711436584052031547),(1351,12101424440460527869977),(1352,9150521919793148338308),(1353,9150521919793886544017),(1354,3579060206902842753046),(1355,14020088513049668231213),(1356,114861087508179586625601596),(1357,12101501009351378804744),(1358,1333088032240345093),(1359,15385071001762416369684),(1360,3209972179399069605907),(1361,127008023060630),(1362,1265537886321950728),(1363,14508622630532926236950536),(1364,14508622630536774728974344),(1365,118210654806173),(1366,1747451636101980164),(1367,3468379719917845553172),(1368,15369609364),(1369,307041169708493862060008423452),(1370,29319919527915765965029384),(1371,29319919473868721810046984),(1372,140203706310878),(1373,61147003104704680988997221355635703874),(1374,122060220711062),(1375,119688342092277903713206338),(1376,532343536812187386926017486856),(1377,1117010918779699332),(1378,24181209923189713613799432),(1379,16644972670),(1380,13577366650332836921392),(1381,999917328869679127),(1382,34155733495824480477560849),(1383,29319919473846178935898120),(1384,1040449725516660871),(1385,127008023134343),(1387,118210990350469),(1388,118211594543305),(1389,8560329696077853892743),(1390,8560329705973257404550),(1391,13154820243),(1392,126457260597391),(1393,38387896273767753061204000),(1394,1144032512986611838),(1395,1720444885033402462),(1396,112710479151249),(1397,79723989368967),(1398,1144046262788169902),(1399,10330505461644010897415),(1400,421967749342159459622477478531062644752388),(1401,60450460408816211336028227),(1402,9408961004756541432034),(1403,12986944728737324965905),(1404,12986944728737324933137),(1405,1540298698834763798),(1406,3800358069446904061959),(1407,8486470663288422318214),(1408,13208377720165357969481),(1409,14093884491596093440062),(1410,34156213124709237045723168),(1411,37178048044889095121666070),(1412,309514329740872988338164072470),(1413,14698446996),(1414,1085497268072390820),(1415,1121526065091354820),(1416,911199133069738041490151178309),(1417,12618036868861838041110),(1418,1121527164602982497),(1419,314473646385412920766806753312),(1420,465523892125557326400555437718122614956036),(1421,38387896287284599861264464),(1422,1761476),(1423,15369650377),(1424,12101573059248096747537),(1425,1855527031841275912),(1426,122056999092359),(1427,2576145827664243249198766473297964),(1428,1603340847884836900),(1429,4612122917624860639254),(1430,37783101264009320020279328),(1431,1540278906820018201),(1432,1720453),(1433,10330568523584135995417),(1434,67798375979969928268801065987965812802),(1435,131406539120790),(1436,13490167941),(1437,15101190294),(1438,70126147096801536703266948),(1439,125908175888532),(1440,2924853),(1441,118211594543254),(1442,1855516035382657044),(1443,36875853429412795251048468),(1444,14093884491596093415511),(1445,2576128491667288936085707345477676),(1446,1544801748974714930),(1447,1761301),(1448,14899929286),(1449,122060220809351),(1450,122060220784775),(1451,14899929223),(1452,1040453574143393927),(1453,240188780329932570168020672537),(1454,1711436584253612092),(1455,123709756727446),(1456,125907571515539),(1457,12987016787982039588881),(1458,14094147737),(1459,8892375592454497796232),(1460,123709488177287),(1461,15369576596),(1462,15235317908),(1463,125907571474579),(1464,15101190345),(1465,1657454962584191024),(1466,13577943186402492153904),(1467,115154353768898377913335853),(1468,14020097521898996146268),(1469,923324245609709713),(1470,84122572750983),(1471,314468809833471633322033012780),(1472,70126147051756743531069572),(1473,38388006954232195318513696),(1474,1013429776953188487),(1475,1860038328989499417),(1476,14020088513049064284205),(1477,240188780329932554224498057238),(1478,107599010140683813456879657),(1479,68916446482412814499717262),(1480,1540353673946349590),(1481,76171182117838041390915780),(1482,10330613552982870097937),(1483,16845930644),(1484,12986944728737727979552),(1485,1139537711398584407),(1486,1337631219118637104),(1487,572024229797994543),(1488,14093884498193632993367),(1489,238047623168022),(1490,106390084321065883868069917),(1491,591805464999363113124680237190),(1492,138555176222760),(1493,262463237855265752723526688774),(1494,343044507402265591544174252189366915236005),(1495,2941237),(1496,4686022496006085001257),(1497,262463237744553761983627837444),(1498,13208332681418627137543),(1499,8412679160296561352741),(1500,178283314408939000453610389508),(1501,13577312605487772540976),(1502,262470492037476332790507159556),(1503,12101501009351378804804),(1504,11363649242107862130708),(1505,14093884498193834295375),(1506,119687567288493311217205314),(1507,13490135173),(1508,114362699792517),(1509,1396163717401845785),(1510,2535563670948496279326199803977774),(1511,10920927384338698674184),(1512,1071984270166999175),(1513,983009018693486852242999009300),(1514,262474119257666047147497807878),(1515,1396172513494868009),(1516,309519165997544756919495245870),(1517,10957937993567776972841),(1518,4685936921012739637289),(1519,3726512548007251353608),(1520,122056999026823),(1521,1860038328989302809),(1522,12618144956902162350105),(1523,13577366650333441073200),(1524,1062977070778040357),(1525,71335183677961894102401192),(1526,126045163959114853190877234),(1527,1062975421308903557),(1528,188022797295635),(1529,1761413),(1530,1603336999258267693),(1531,2251609936497299083896645445173292),(1532,311994441502579288907440308268),(1533,279808000370424893023302664236),(1534,262463237744553761984097738756),(1535,1387177408666705956),(1536,97925795618181276881854485),(1537,4237626170582651432904893260144566382616428548),(1538,12101424440460393652249),(1539,123709957939345),(1540,262463237744544753136515039236),(1541,1711436585126060123),(1542,8276094665860639745236720230613024),(1543,15089828501747556081668),(1544,119988322751631005075972102),(1545,1711436585125765173),(1546,517249969098023311461261407400700556984364),(1547,1396185707030372393),(1548,14093884498193834369118),(1549,1657386792661942317),(1550,119989097659022580941733892),(1551,262474118076930293647676858374),(1552,108312432640133),(1553,1612356293946564646),(1554,15237573608719688327227),(1555,13577312588992816218159),(1556,1787976885251268612),(1557,12987016787982040137801),(1558,125908712874190),(1559,15090976935049859096580),(1560,8296352310013454361379438493581316),(1561,10920981420936351916049),(1562,10920792269752002215943),(1563,1765480327390117934),(1564,1657456611449118793),(1565,7305658334849832984711),(1566,227056332455986),(1568,8781695141208057848015),(1569,7305658333200229924999),(1570,1720444882952626235),(1571,262474421489161483201370275844),(1572,14610330271413866733609),(1573,1711436585126035507),(1574,15348082927576656674823),(1575,10920657160113913782279),(1576,11363433064927097757716),(1577,1932092070642745363),(1578,12101455965657785245703),(1579,1612349146650951721),(1580,15369724105),(1581,7464832944337904382840132212473897),(1582,1000348642941646050462498267156),(1583,314474553079800149735885086768),(1584,1387137825576951828),(1585,15385147558008749203492),(1586,1540278906820042759),(1587,17614360255194815450199061698120425476),(1588,783715406141620369),(1589,15237474528977861886031),(1590,70126147164360480325681288),(1591,13577312601638340788271),(1592,10847144917140509089798),(1593,122056126619783),(1594,122056328028307),(1595,14093884496544566591535),(1596,115465993148859566883962927),(1597,1477231810236194886),(1598,76775645027646455489609894),(1599,99136086609449548123275269),(1600,12655038453846748413990),(1601,7748727257969004527485739950465046),(1602,963853893275631753),(1603,136349710737540),(1604,1117016417277452433),(1605,10330613578271906013204),(1606,136354543165644),(1607,9150292198825467846681),(1608,1117007066327744528),(1609,8855419053362740609158),(1611,2150175607069896720337864199553028),(1612,34155954870289456265691158),(1613,136904633729126),(1614,1612350795918622767),(1615,14093884496541143916583),(1616,9150657044827889516646),(1617,1261048029516038151),(1618,70126184003803232857030790),(1619,63477573957288180182837350397078986774),(1620,3657466509065925752195006043365936717879115780),(1621,250093206342352544623625445398),(1622,38085775481295445602770983),(1623,93696400077055434808459286),(1624,51510140682745134901314672666249207830),(1625,12987016787981905371153),(1626,120407060545676),(1627,56830784629256405100430172050558353427),(1628,2576128492271751832375075084115988),(1629,113812943544456),(1630,1481746407194722384),(1631,1139547610426015831),(1632,463918595878305799),(1633,1844845561750659186696),(1634,8855450585157538005193),(1635,314470926191660835908545536073),(1636,574474002033391397288128348294),(1637,486445391383273513),(1638,3210102804130436554759),(1639,963883583378350223),(1640,12101573059248096878609),(1641,99136086609449551411879953),(1642,122060488810646),(1643,13134969048988199067689),(1644,1391626030229389320),(1645,837764099563708551),(1646,3468379744108309454855),(1647,1117003218775326857),(1648,8560329705973257404567),(1649,15237582624166085640230),(1650,132506789404744),(1651,1540282755714834454),(1652,38387564200847577482436649),(1653,10330568516987066195975),(1654,8707800064226497896593),(1655,9335083938325132976273),(1656,11363757328498919055401),(1657,86321931624581),(1658,11363433067675876753413),(1659,1844890602695607746582),(1661,707149264204210309),(1662,1148554809681158351),(1663,108203546837467421943078953),(1664,3023159),(1665,38387564200849228427501593),(1666,127558718603397),(1667,15101190289),(1668,1286291),(1669,279803768797938268057018507284),(1670,16980574304),(1671,1459221261091119108),(1672,10537238661),(1673,10537279621),(1674,122059683446929),(1675,123708950888593),(1676,127008962584740),(1677,113809520992392),(1678,1139536614974398628),(1679,1139548711078707401),(1680,589329584920738304981307015302),(1681,623991300413729154540505931863),(1682,129661463572743782413180940),(1683,14905446626656480772125),(1684,623994323872435733182329290920),(1685,32154296157679423409373186054131757113508085415940),(1686,1026935627428962436),(1687,1387141674538803220),(1688,1540300897656692758),(1689,124830151204862002941583385),(1690,1116979029250982020),(1691,1144037465017344135),(1692,1400689311288639550),(1693,125908712800453),(1694,1855614445700350032),(1695,1540312442730110998),(1696,1711436584522055740),(1697,1076480171736342663),(1698,314317488360671302127272026096118809958098534073180186),(1699,30528586917451534510006291),(1700,14631420108),(1701,1387164214594281513),(1702,419245490366227133614272204014627229769734),(1703,139654687866904),(1704,1794244),(1705,1844845561750659186708),(1706,11474338740137854574621),(1707,2213847997219260776468),(1708,1603389776487833701),(1709,136350717378613),(1710,10330613578272711319569),(1711,1117002668414541833),(1712,14508622630536774728990728),(1713,210015244501051),(1714,8560226109437932527751),(1715,3210003713942310035476),(1716,463918595072925721),(1717,463918595274252313),(1718,1040455772629491847),(1719,6641530511650326749316),(1720,9150485837116099338265),(1721,51510160965155645874642697679431630870),(1722,1261089810957910024),(1723,122059146576007),(1724,8486204919017993150497),(1725,62871558967769407184576552),(1726,12986944719391476154397),(1727,229255355867172),(1728,983018086153642805922355101700),(1729,99136086627477144262221829),(1730,1012719580152844817852717539348),(1731,314473646385412920766806695968),(1732,10330415394599735599109),(1733,210023767433310),(1735,13154623641),(1736,1062975420302393508),(1737,8276094662233603991441753449431069),(1738,15089733919008555704326),(1739,14093884498192760496175),(1740,1031448572972048548),(1741,9334863232799689334808),(1742,594281345004146902877802709192),(1743,65894242622850079749456006),(1744,8560320682280120287385),(1745,1044949476249731207),(1746,12618036868861837647879),(1747,71939646596776410226475208),(1748,51177428023221085351112044226535464966),(1749,4685981958111478079561),(1750,13758529669),(1751,594257162724064806676216750104),(1752,9187550532427432140998),(1753,132504641216647),(1754,37783433305411991298613273),(1755,15101288656),(1756,1878069771338743868),(1757,65969227100266819955268136196873854997),(1758,1261090910469521416),(1759,89464237222577361268318233),(1760,4612122915423555657753),(1761,1261025489527685125),(1762,56630687506439),(1763,13577366650331427348521),(1764,7464206541842064321420503518871568),(1765,12987070831176427577376),(1766,1121523316177797284),(1767,37783470270965980770877486),(1768,61146779985817524438604509915531132972),(1769,279805582297442755326731616278),(1770,69294386195261537154377452120183062532),(1771,84122438516868),(1772,1335320),(1773,61147023387114284271687726732105170990),(1774,76775275948592059533041689),(1775,119996218102232281767944212),(1776,12617996332616364138518),(1777,11363757328497979400217),(1778,11437445244293854076953),(1779,113809185407112),(1780,14698602646),(1781,3800421132487279058966),(1782,940937797626638517488289628182),(1783,93394131737687874263891990),(1784,31133566403653505653219348),(1787,37783101291044111051563044),(1788,16948995716527066676862577939511820292),(1789,20771337532983820851159295846537904132),(1790,14020088508101261893661),(1792,1031446924644434117),(1794,37783433305411993916276796)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742652,get4 s2742652 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742652 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x147a185c5cd0615 0x13b41148c170516 0x2f6c198801f0402 0x9940dd8ccb17ba) (w 0x23645c4422983c6 0x16f4413433199e2 0x1a6613286988a3f 0x1ad23d1c1331281)) (q (w 0xfb42a887a30afe 0x79c126863a8aff 0x14ce16482430a66 0x100a31dc30b10e9) (w 0x1ad2444c59b19ae 0x21e048814f010e 0x325a048c3170685 0x119c0ca48c781de))) (q (q (w 0x1fc406883c50026 0x23fe09a8085016a 0xe960c883a50319 0x152a27ac26909e9) (w 0x373256ac5cd0b7a 0x74c266849106f2 0x152c1d3878086f3 0x2b423c0c20f15da)) (q (w 0x6525c4c32519c2 0x25b413e405d80ba 0x1cdc39885ef0d5a 0x2c443ed496d9742) (w 0x124405985250772 0x12446824b11899a 0x14845f54c3f899a 0x1a443818b10992b)))) (q (q (q (w 0x8cc61f81d29623 0x26142094b0f961e 0x325e68487a6930b 0x1a343ed4ccb9a26) (w 0x1c417280f9043a 0x33e617d8d5099af 0x1f0454f80ed1111 0x241a444c1bb0db2)) (q (w 0x2ce464b4d8d9286 0x161422488a4992f 0xae412b8906914b 0x26a417082ff0582) (w 0x1fd44d5897f114a 0x1ec1dc843f0332 0x24045d04df389fe 0x6ec488870c9beb))) (q (q (w 0x1d5454a869a8e1b 0x30326ffc0f1027a 0x3032701c5e30d9a 0x36146064e078bc6) (w 0xc7c236841e9c13 0x1e5603d87949c17 0x331a0aac155006d 0x10ec21a86490a5a)) (q (w 0x160c4a188a30c86 0x66c3f34cc78772 0xd2c2ae8aec9c1b 0x27d43d9824f00a2) (w 0x1274470424f8922 0x2f0432c830b0dba 0xb7c07682650376 0xf8c1fd83fd006e))))) (q (q (q (q (w 0x9c446947b387e2 0x215c19687b291a7 0xa743eb803b1a32 0x23c04286a68f67) (w 0xff4076869e9c1f 0xb7c3cc83ef0916 0x2b6c1a483c510e6 0x1e247078c97063a)) (q (w 0x6ec39f82bf0e96 0x13fc424871904ca 0x173c6a788e1006e 0xcb414b830b0b9a) (w 0xec68c885709b2 0x1cfe3d9829d0fae 0x53c67d808105b5 0x1ece2248ce68e97))) (q (q (w 0x2efc32286fb18b5 0x1b7c34686ff14a6 0x127444482bd056e 0xee40dd84ff0e32) (w 0x1a3c602487384ca 0x14946a784fd0aaa 0x124426689bf094a 0x12b443f887310ae)) (q (w 0x209c1dc803b10e2 0x212413b8cbf0e7e 0xb7c43c84b10b9e 0x1a3c14e87d68d1f) (w 0x994529879a8d1f 0x287c1d980fc8f37 0x1acc36f8c55067a 0x3c407c879b0d2a)))) (q (q (q (w 0xb340dd8cab0bba 0x21ce091807b04ca 0x3012347c5cd0d1d 0x2d0424e49bf8aa6) (w 0x1db224ec1bb1782 0x40417e878916b6 0x2b94353841b1a12 0xee414e87d715a6)) (q (w 0x173443c85cf1092 0x23d43f28b31088e 0x1eec347883907da 0x1272347c73f104e) (w 0x11b45a846a784ca 0x227c4d247bb863e 0xda4d2c4ff0db2 0x6ec2ee4295852a))) (q (q (w 0xa5c6a780ed006e 0x20e43eb88270806 0x215c14e873f163a 0xee01d868f1b9a) (w 0x287c1708ccd01f9 0x99465582cd10e6 0x177407c80f101da 0x6ec3cd86df0d66)) (q (w 0x32a207ec12300f6 0x22644498691196e 0x2b14303860d05c2 0xb3454a8b2b028e) (w 0x286c69e468f8246 0x375437e473f8166 0x378458c479b8dfe 0x1e2c609879290e7)))))) (q (q (q (q (q (w 0x21cc35586d9113e 0x1e6c2ad8555047e 0x2a2250dc4ff19ae 0x37fc31681431136) (w 0x2a5413282cd0c92 0x9fa44dc06b0246 0x196c5e5828f195a 0x287e13281230cce)) (q (w 0x179a56dcdad0019 0xc142094ae5860a 0x16147024b41824e 0x350c1a54b5b886a) (w 0x1e9a5dfc349098e 0x1e9e47a8d090222 0x305262dc46f07e9 0x2ddc0c34c159262))) (q (q (w 0x305438e88c10e16 0x14bc29680b30916 0x10d421d8df50a4a 0x99416683b91146) (w 0x61e27f844f0b06 0x1d72188c5d90621 0x1d9a5bbc5cf053e 0xac41274ca9853e)) (q (w 0x17e266849100be 0xb34146839b0521 0x122c46089c0849f 0x2f0434f86530ac6) (w 0xfec1fe82df01da 0x36a21cdc1bb04ca 0x19a42f78a5314e6 0x27060dd8265059a)))) (q (q (q (w 0x294e16682bd1bf5 0x113c6634cad84fa 0x16f401d4cb789fe 0xadc15e8cb7197f) (w 0x1dac3b182cd0e32 0x1d4c14b80371736 0x2ddc2e687670eca 0xe9c5f04cb7853e)) (q (w 0x83c2a58c7d0746 0x30fc1bc8ba70b7a 0x1d7c24884cd162a 0x173414b8b9b196e) (w 0x1014196829f0eca 0xd6c28d43a796ee 0x84c13a851b8f5e 0x1ce45698cca8f5f))) (q (q (w 0x22243a686ff0ab6 0xa5c01b8719057e 0xe9c3ad84ff07da 0x1d4c3b38b770772) (w 0x254a39cc765053e 0x1ce639c8953853e 0xb5a5f0c20f06f1 0x2e242608d3b01c2)) (q (w 0xfb458e88f51a0a 0x1d7c26684910eca 0xe9c3ad87510e72 0xe6a1d3c5cd053e) (w 0x1eac1f6875f088e 0x13643b287530f7e 0xdc2de803b16ee 0xa7c1d38759052e))))) (q (q (q (q (w 0x2cc2bb839a8983 0x22243978ba10a4a 0x113c26c84ff0e32 0xbbc5878d188737) (w 0x13043ad839b0ebe 0x16f401d8297006e 0x1d6418585c50ed6 0x1d9414f8753074e)) (q (w 0xfbc1fe429796ee 0x130618a8a3c874f 0x37320c1c1830d69 0x288c51b473992f6) (w 0x1d4e5d38af48ea3 0x316a3b2c4ff0f91 0x2e40c947bf987e 0x25ec0c28a0092f7))) (q (q (w 0x367a081c10302b6 0x6161e583c1170a 0xf2e18e8a230691 0x27421b0c00d06c1) (w 0x16c5df497b9a66 0xfe425049d1809e 0x182440243f98af6 0x28de0098c928943)) (q (w 0x28da51ec44716a1 0x1b742b74a37802e 0x14b43ba4497892e 0x280a2b7cabf0d36) (w 0x1ce218fc31f19c2 0x130a39cc4cd0922 0x17ca05ec4c5017a 0x1b4a0dbc25b036e)))) (q (q (q (w 0x228a0dbc1b70c66 0x130e22484350b0a 0x113417f88971535 0x7ae08f81ea898b) (w 0xd82089c113006d 0x10dc47543618026 0x14b45ec46338892 0x242878cc88da7)) (q (w 0x26cc1f5450f8922 0x1dd244bc07113b2 0x1a6c31f83ad0a6a 0x3e444b4535957e) (w 0x47c0f089c28eeb 0x2f0409d828e912f 0x18c431789111132 0x23ae03d826513b6))) (q (q (w 0x30144c982e10d35 0x1a4440485b31b06 0x2f0432986591182 0xb3408d813b0512) (w 0x4ee47583b904ca 0x1f222d9ccd91781 0x214440d83b90f2a 0xdd44ee81d29367)) (q (w 0x32545f582ed0e72 0x16f414e805f041e 0x13642e284b104ee 0x278202fc5cd0922) (w 0xe9a39cc5cd09b2 0x1f1c41d849d01da 0x17142588265108e 0xff406e8922893b))))))) (q (q (q (q (q (q (w 0x127405982b104a2 0x1ce414e85bd0c76 0x17c19682df0b9a 0x2ce00b83f709b2) (w 0x5c05983f707f5 0xb641f78b308167 0x6451b8799063a 0x2cc26c85cd0b7a)) (q (w 0xe643a88adc8167 0x2cc18a8db1053a 0x119c16e40b389b2 0x15dc18c841715b2) (w 0x304c3e68c1e8563 0x13fc14788131782 0x7e433485ef113e 0xc2c06587370e5e))) (q (q (w 0xf7c14e8ae70472 0xec2ae852515da 0x1544d8834b098e 0x12b408c804f00b6) (w 0x17c26c832d04ca 0x3b4223831d007e 0x15dc16e83fd022e 0xa5c09c80090166)) (q (w 0x16e2588277001e 0x131c56a82510319 0x632065c31d09b2 0x10bc02d80cb00ae) (w 0x152a02dc0b305ba 0x2c9418e84c7166e 0x16c26c85bd0b9a 0x45c21881928197)))) (q (q (q (w 0x16c065805512de 0x9dc09c800f0012 0xb742b882970962 0xe6c3be405b8166) (w 0x99449987710ef2 0x32e2c182970962 0x1f1c0c9c1ad0ef5 0x32fc25880cb1076)) (q (w 0x2cc158830b053a 0xc2c64b832d00be 0x131a02dc32d00b6 0x6541d183971aca) (w 0x136464b89d1017e 0x7e602d831506be 0xe9211cc32d0615 0x2cc408b80dd01be))) (q (q (w 0x16c11c81f907fa 0x12c413b82970272 0x2f0202dc0b30aee 0x6ec32986d7034a) (w 0xa7446a87d51a66 0x211c26c829704ca 0x20dc42a84b10b8a 0x15dc24582b100b6)) (q (w 0x16e02f85c50166 0x1d24059c7f1192d 0x113c6558acd0f0e 0x235452688370246) (w 0xa5c25882650faa 0xcb418585c5108e 0x17c2e28855053a 0x15dc1e541a580b6))))) (q (q (q (q (w 0x7e617583fb192e 0x16c26c84b10326 0x1f1c02f883b034a 0x64e196830b053a) (w 0x16f40fc80cb0075 0xa7402d805f09b2 0x6940c9832d0616 0x243202dc05b149a)) (q (w 0x173c02d405f913e 0x3e403785b280b7 0x1c141b2855a8197 0x17bc656828e8327) (w 0x24ca0d2c2650cd2 0x74003861502b2 0x6040bf811b023e 0x183c30d81490286))) (q (q (w 0x233c15f843f0cb6 0x12c407b8265059a 0x1f92003c2970332 0x7623085cb0032) (w 0x2c720acc52d16fd 0xafc27f8a9905be 0x17bc39486590dba 0x9942e28847119e)) (q (w 0x20ea0bfc2970962 0x16e4421817f0f7e 0x119c48b41818f3e 0x133461f84fd07ea) (w 0x5fc41d859f0922 0x1e7c2f78729057e 0x60401d87bb0b06 0x9942e28847119e)))) (q (q (q (w 0x210a0bfc2970962 0x173c414817f0b9a 0x1714003883682ff 0x1e543ea418182fe) (w 0xa5c0cc83b9053a 0x1c02d882507da 0x173443b41f98b8a 0x60400381f90473)) (q (w 0x1a920bfc5c502fe 0x17141fe810515a6 0x17143c38bf307da 0x18445778a888303) (w 0x1ad408c8ad083f3 0xff407681050b66 0x21443e88bf300f6 0x12c413287830c76))) (q (q (w 0xa742e683ed052e 0xb6603d85b28563 0xbf454f868d133d 0x4143cb87770ee2) (w 0xff40768ad30d6a 0xfb4258805b052e 0xfb4598818109fe 0x1d1456981828303)) (q (w 0x26cc3be819d17e6 0x16c14b82b10302 0x60614e85cd07da 0x30fc18f8be115a9) (w 0x9dc24884cd162a 0xa742e685c50962 0x3c416c41818302 0x784529813b0307)))))) (q (q (q (q (q (w 0x6060bf81808277 0xff40828ad30d9d 0x743bd83ed17e6 0x27d200ec17f0302) (w 0x226414781db1a6e 0x1f145d389d30c0e 0x205c14b84b104ca 0x2c54266849100b6)) (q (w 0x16f400e85cf1052 0x4641d181948303 0xa745d380570302 0x173c4148b15099a) (w 0x606248801d00b6 0x7c40c085cd0a95 0x133414e8ba70b7a 0x16c2e78829162a))) (q (q (w 0x2f20c0c491003a 0x16c2de81810b9a 0x742e784cd0922 0x17343c08378817b) (w 0x16f414e8ba70012 0x9dc14b819d0e86 0x1de402d85c50962 0x2c54266849102fe)) (q (w 0x2f400e85cf1052 0x5fe14e87c4817b 0x2f441584b111d6 0x7414b805b102e) (w 0x1f1409d87188303 0x20bc1328181053a 0x171441b84ff19ae 0x173441980bd1056)))) (q (q (q (w 0xa5c2e788290962 0xec02d801d102e 0x190c16485348277 0x17844c984350876) (w 0x225c4d180f1056e 0x2edc4548719036e 0x20bc13282cd0f8a 0x20ac27f8cd70772)) (q (w 0x10d421d85348303 0x9ec32189a30592 0xac616682bd056e 0x2afc38e852d03b1) (w 0x2cb42cf84350d36 0x17844c982b10f6a 0x13fc66b82cd01e2 0x17a42cf41d98b06))) (q (q (w 0x14bc4808c768563 0x1ff46a942dd8592 0xaf415b863f183e 0x99416681d90562) (w 0x13fc2c182dd19ae 0x12c49541d98772 0x1ac0a385e70c0e 0x7d40ec8315823e)) (q (w 0x12b401d813b0302 0x171441b84b104ca 0x20a41dc8297105e 0x20ac2e688330b9e) (w 0x16c00e8817017a 0x12c44e1817e8277 0x205c14b80bd1056 0x190a0c0c01d00b6))))) (q (q (q (q (w 0x304c2aa855b047e 0x244444f87031026 0x76627f86610cca 0x227c4a2881314d1) (w 0x1b44363813d0bde 0xe3c1c5848512ae 0x1bd41dc82490a72 0x13fc66b82cd0ffa)) (q (w 0xa746df87c48493 0x227c4098c130c86 0x1c2437f86390bde 0x7644b982490aaa) (w 0x12b40c0811b0bc2 0x13fc66b882f059a 0x171441b813b0b52 0xee405e882b062a))) (q (q (w 0x173c41485cd1066 0x99402d801d102e 0x5fa0c0c2970962 0x5fe00e818103ba) (w 0x5fc31f8a83183d 0x17bc44f88131826 0x12b438486ff0c22 0x13fc66b882f059a)) (q (w 0x20ac18a85c5106e 0x173441983b9017a 0x7440b85cf1052 0xa5c258826500b6) (w 0x36ec624417f8302 0x99416688a9036e 0x70c0788c608493 0xc541668249183e)))) (q (q (q (w 0x37e44a2431f84ca 0xb3418f82b71a96 0xc7e132831509fe 0x304c3c58249183d) (w 0x19642f786dd0e52 0x99418a84ff063e 0x12141c78bf88493 0x227c3668c130f16)) (q (w 0x92433086670db2 0x5fc2aa855b150a 0xee441784ad0302 0x171441b84ff19ae) (w 0x173441980bd1056 0xa5c2e788290962 0x16a402d801d102e 0x46c0c1413b8276))) (q (q (w 0x1f1438c88eb14a6 0x20bc132813b053a 0x171441b84ff19ae 0x173441980bd1056) (w 0xa5c2e788290962 0x7602d801d102e 0x1a3a05ec755028d 0x2cac13287751136)) (q (w 0xa743e6413b8246 0x26044d286c682ff 0x4ea0c0c43b05c2 0x7425884ad02fe) (w 0x4ee14b81810772 0x181c60484071879 0x2e2c6a385e7056e 0x1c640db89c313a6)))))))) (q (q (q (q (q (q (q (w 0xb341dc813b00f6 0x743ba84ff0246 0x4ee14b84b104ca 0xadc6048d7f0c11) (w 0x270c6a38147057a 0xb3403d81bb0e32 0x60613287750246 0x19840ec83330fd5)) (q (w 0x1fb42f086291512 0xb340a3814300d6 0x60e132877509fe 0xb842b285850045) (w 0x227c3f588130dc2 0xb3430486071222 0x3c40c1402389fe 0x60409180230286))) (q (q (w 0xa3c1208c1e8047 0x22740a186071132 0x16132800501e2 0x104436083af1829) (w 0x70c1828c65062a 0xa3c16882411816 0x227c44c88931796 0xb3430486070db2)) (q (w 0x9943ba84ff0246 0x1b6450b41838302 0x18a4544866103b2 0x1ac13d87ed0bc2) (w 0x140c181470286 0x5fc01182bd056e 0x12b43ba813b0302 0x740918265059a)))) (q (q (q (w 0x8e27f84b1052e 0x1f04307843b1029 0x1b7c33086670e0a 0x351c60481a5051e) (w 0x48c13282cd0196 0x173c40c413b8376 0xaf415b813b0303 0x207c14e87c30e32)) (q (w 0xa5c25884ff0046 0x146a011c01d00b6 0x83c4fa8c7d073e 0x241bc821304ea) (w 0x3c25882770b8a 0x101402d84cd174e 0x1d0209dc491003a 0x199c307899714fa))) (q (q (w 0x4ec0ed8057051e 0x2e9c0048a2306f2 0x20640038b150eee 0x99413b81f50b9e) (w 0x48c20285c50962 0x12442a68297003a 0x8c02d881b099a 0x15e14e87c2800f)) (q (w 0x37fa003c05b000e 0x51c0a189810876 0xa3c333860f0d9a 0x1f3458a813b03b6) (w 0xb34595829d0f92 0x153409184b104ca 0xa5c00e80070046 0x6962e787c68307))))) (q (q (q (q (w 0x60e0c181b7853a 0x1cb41f484270bbd 0x185c2ee81b90346 0xb3431f86431b76) (w 0x226414781dd1126 0x20fa107c2650246 0x9d661c82498b9e 0x123c6068c250885)) (q (w 0x264c2f085e30d76 0x6e42d0850501e2 0x2ffc2c38c131aae 0x29cc13a820f056e) (w 0x1c0c36888cf19e2 0x1844488889f1132 0x51c30486070c1a 0x8c003818300f6))) (q (q (w 0x48c13282cd095a 0x12c42a68297003a 0x1f6c17f89fe800f 0x297417484b307ce) (w 0x17842ea848f0cf6 0x6e42d0850501e2 0x2ffc2c38c13128a 0x33c4539820f056e)) (q (w 0x244444f88990d22 0xb3430486070c1a 0xba2011c07b04ca 0x1c0c668855b06da) (w 0x60e12e83bd0d22 0x304c2d085050885 0xadc0d081830e4a 0x141446641838b0e)))) (q (q (q (w 0x131429c869b0876 0x29741f381830772 0x1bcc35d848f0cf6 0x264c2f085d50c3a) (w 0x2f2c53982c70fda 0x1ec13282cd1132 0x201407c80f10246 0x60e2c3820b0046)) (q (w 0x1f6c105c63d1559 0x2d3213ac4c5086a 0x2d742f0840f091e 0x12cc221830507ce) (w 0xc562d0867b0d72 0x78454785530405 0x9d418a85d5060a 0x1a2c60985a10a0a))) (q (q (w 0x161c0c1871d0c5e 0x1ec13282cd056e 0x201407c80f10246 0xc1425941838046) (w 0x80c62486791326 0x83c604862f0d16 0x17ca13ac07b059a 0x96c0da8cf1128e)) (q (w 0x3dc66c88ce862b 0x3e40788274863f 0xc540118183100a 0x994091807b063e) (w 0x1cfc23c88cc8047 0x1c00e82970772 0x213424884cd0492 0x8c27684f309de)))))) (q (q (q (q (q (w 0x12c400e8297095a 0x1ab438a4023800e 0x1cc44988435120e 0x1b1423f8369058e) (w 0x1c6c1648ba10e3a 0xb342c18d33089e 0x367406841838772 0x33f439e8a23016a)) (q (w 0x60c01d829d0ea6 0x12442668b150a4a 0x8c0bf840500b6 0x7425884750a9a) (w 0x5fe14b8007033a 0x8c0bf829d0f91 0x286a011c023036e 0x61c65f417f8876))) (q (q (w 0x1f34011801d0962 0xafc1584183834a 0x60e14e8182830f 0x228a0c3c0f7030d) (w 0x130c2c1844f02fe 0x67465f84ff0772 0x1f342e787c7000e 0x12c400e81230046)) (q (w 0x60c26d82cd052e 0x30e42218a6282ff 0x1b6436e86ff0e4a 0x1aec1a8835311da) (w 0x78407889931812 0x32c16c831f056e 0x6ec38c88eb062a 0xb34011817f00f6)))) (q (q (q (w 0xa5c00e812304ca 0x8e00384b10a9a 0x3024534844f17e1 0x1aac5e5828f03ba) (w 0x48c13282cd0cc2 0x13542b48cdc82ff 0x1c1424c80f108f2 0x5fc36c8a9f0f82)) (q (w 0x99406585cf1032 0xa5c00e881f0246 0x12c415b82bd0376 0x1c27f871900b6) (w 0xde20bfc0230962 0x2451180b514fa 0x2c543bb8741174e 0x173c40c8199033a))) (q (q (w 0x5fc40d8491099a 0xa5c258827703ea 0x74202805b0b8a 0x15c01180070a9a) (w 0x1eba003c05b0046 0x143c6648379001e 0x2c44332402399fa 0x1ec09d81db051e)) (q (w 0x48c258826503ea 0x16c41282970a9a 0x1c4238b15003a 0x17140038ba90b8a) (w 0x312415288b480af 0x1b5c5e78d4b05a2 0x142209dc62f0ca6 0x224c46087b31ac6))))) (q (q (q (q (w 0x23ac0f089930276 0xec2278b8b0f36 0x32c1dc886d059a 0xb64078807b098a) (w 0x74091829d0faa 0x2094423805710aa 0x9942e2805b000e 0x1e2de82970962)) (q (w 0x15e00385c50471 0x18fc6dd89790e59 0x4ee07c8123059a 0x201409d85cd10c9) (w 0x7425880070616 0x181c3298cf1052e 0x4ee02b84b104ca 0x208442880cb05a5))) (q (q (w 0x4ec69984d3099a 0x16c13282cd095a 0xb1c22780070246 0x12c400e871b0592) (w 0x1f42065c29700ae 0x4ee00384d309b6 0x1ac39689791511 0x34820bfc12300e2)) (q (w 0x76c0c1c5250702 0x1cd44c48ba1166a 0x264c358803f060a 0x12b4322863f0e5a) (w 0xb1c0918405059a 0x1c741b4871b0592 0x34cc362844f0b06 0x167a0d2c0f901e2)))) (q (q (q (w 0x5120dbc2bd045a 0x48c25681a502fe 0x18a431f8607089e 0x1c7432981b70c02) (w 0xb2413285831a66 0xa743e6871b058e 0x12c4065813b0616 0x1c00e805b052e)) (q (w 0x33c410740cb80ae 0x210a0bfc265119e 0x32c00385cd0b9e 0x32e2dd803b8076) (w 0x214406580fd1085 0x134c266813b10ca 0x7402b80070962 0x219407e40cb852e))) (q (q (w 0xa5c258829d0fa2 0x15e0038057003a 0x214424880231629 0x16c2e2827700ae) (w 0x12c40658007080a 0x16e400e803b053a 0x16ec421401d8076 0xec003801d0b9a)) (q (w 0x742dc8820803b 0x1e02d80070076 0x7660c88c31219 0x29d460981c10cfd) (w 0x13fc5948a351636 0x160c49886d90a4e 0x8e60c872f113e 0x61201dc50516fd))))))) (q (q (q (q (q (q (w 0x316458f834d07e2 0xedc25b405785de 0x13fc48488cd0e3a 0x16e2c1848d0a4e) (w 0x10ec23b87bd0421 0x123460c853100b6 0x16e29384ff0b06 0xeac36c8d590699)) (q (w 0x160c60c8b1b0e5e 0x245c040cb89fe 0xffc3d68299194a 0x2d8417784e1000e) (w 0x163c01c83fc81fb 0x4ee4ba8c188073 0x15542ad852b04bd 0x83e64280d0834b))) (q (q (w 0x8463b8819911dd 0x1dcc36c87010f91 0x2e843e1872f048e 0x100c3e282df1b56) (w 0x1f2c293859911ea 0x35ea116c7d1000e 0x19543e480cb067e 0x1f1c47f82ef010a)) (q (w 0x1f2c2de87d70b9e 0x32e2e687d1000e 0x119c58d8d3b0ec9 0x1f143f2844708da) (w 0x32c3e183b91b56 0x1f4400387cb0f1a 0x23bc0ce873d0b06 0x8b468481110cee)))) (q (q (q (w 0x173c3e385bd0fae 0x28bc1a240cb8b9a 0x24743e182fd010a 0x1f1432a83e51b56) (w 0x32c58e8d5107f6 0x1cf411681110cee 0x1f2c68488ef033a 0x1f442e787c7000e)) (q (w 0x16f43eb85830b9a 0x32e2e787c70422 0x2b8c22387e50ca9 0x1f1c3c68771087e) (w 0x160c00387cb0a4e 0x35ec39e42118fae 0x2c5c3e183ab077e 0x1f2c3e286550436))) (q (q (w 0x1f1c2e687d1000e 0x1f0a10dc7d70b9e 0x1f9448a84471b0e 0x1f2c3c6821b07da) (w 0x44433b8583000e 0x34243e387d7045a 0x173c2de80cb0422 0x2de2065c5cd0fa2)) (q (w 0x1a7a02dc05b1186 0x17143ea42118382 0x42c12340cb8196 0x11bc09985d68437) (w 0x8e60db8906845b 0x36a124ca09184d 0x11c468a40db81e2 0xa5e5cb85b484eb))))) (q (q (q (q (w 0x512065c0cb0fa5 0x221a14cc07101f2 0x32d452b42d196fe 0x28c4ef87e305ee) (w 0xbde1778da085b3 0xda18aca65006d 0x7ec2ac427184e2 0xa1c01b43338a5e)) (q (w 0x45e13b8116850f 0xda087c10f006d 0x45401b4107820e 0xa161428036822b) (w 0xda149c293006d 0x73401b41c98392 0x7460e88036839b 0x39a0e9c27703a5))) (q (q (w 0x292c01b40e784ee 0xd2e5558036867f 0xda1a8c3e3006d 0x9dc59e43539192) (w 0xdb656b803686cb 0xda1bcc90b006d 0xbcc01b43979402 0x10e13b804285e7)) (q (w 0xda1cdc2771b35 0x2fbc01b426f84de 0xe8e13b8b9a873f 0x2eb21e5c2771add) (w 0x2b7c01b43df84ee 0xfde481803687c7 0x203a1ffc277127d 0x9dc3ee441784ee)))) (q (q (q (w 0x122e13b8d28884f 0xda0ebc27703ad 0x40c01b449d91a6 0xde1fc80368207) (w 0x294a13bc27705ed 0x285419d42f78372 0x6d414143f98406 0x1bbc6df8906896f)) (q (w 0x133603b8a188987 0x20e2269cb6d0951 0x6c44a244d98b7a 0xa3c60b8bfc8363) (w 0xb1c45544db84ca 0x2bc416384d889e7 0x80412d825700de 0x20bc2ed830b03fe))) (q (q (w 0x25cc32c86350fee 0x194c44c828f0236 0x1f140f184b104ca 0x146e003882d053a) (w 0x47c28d84f309b1 0x22644b9828f0236 0x9943fb882f0ca6 0xa743e281e30962)) (q (w 0x20ca28dc007105a 0x3e457845358b9a 0x13cc16382810a73 0x78c1328973182e) (w 0x6c22a9c11f0236 0x176c3ed827b05be 0x20b433286350d22 0x2e720d8c07b000e)))))) (q (q (q (q (q (w 0x312431f89e70a56 0x183c0d881448abb 0x78c132828f0cce 0x15c603d8007105a) (w 0x15c42c7c5cf1051 0x1f1425885350a36 0xbbc0eb4571853a 0x15c440b81d789c2)) (q (w 0x75a2b8c29d0962 0x15720ebc4b1053a 0xa0415b81b90ffa 0x99467881e3128a) (w 0x154c26c455d8772 0x1fdc417855d0362 0x1f146788007105a 0x171441b851b053a))) (q (q (w 0x15c429a84b104ca 0x6c60eb88170b1e 0x20aa0ebc0f919e9 0x18fc29584bf0362) (w 0x1fdc41787fd1892 0x1c416853519e2 0x2ffc14e87c503ae 0x99428d85c5106e)) (q (w 0x15c441544bf8962 0x1c41684bf0d32 0x12fe14e87c50962 0xa7425f81b1176d) (w 0xb1c26d41b18962 0x12fe0dc81b512e6 0x196444c86350bb6 0x160c49944d98ca6)))) (q (q (q (w 0xf061e08cc489b7 0x133c1a1831d07ed 0x32421a1c3e30922 0x338a28dc3ab077e) (w 0x6fc6fb4535889e 0x2ce469a4553857a 0x15c608685ec8abb 0xd6208ec0ef0239)) (q (w 0xf2a1accb39020a 0x172c406458f9662 0x28ac00945b38d6a 0x5a2dcc31b118a) (w 0x293406e88c516be 0x2da41b685b2802f 0x374598811681bb 0x16e200bc3ed002e))) (q (q (w 0x37641fd82d70262 0xfb409c8bc70202 0xf544ad40dd949a 0x41459c8b690d6a) (w 0xfb41fe80dd002e 0x18146538412802f 0x29aa06ec8c11126 0x137c25142d78ad6)) (q (w 0x1d6a176c2ed0a26 0x20d40d8c1b1053e 0x1a843738c2286db 0x16ce0f18bd70cca) (w 0x73c25482350079 0x21ec12e8a0a807b 0x21a441a885f0e8e 0xc5c1ae8b6a839f))))) (q (q (q (q (w 0x2d841c387ad068a 0x73c43e423585de 0x6a4066c5c1019a 0x17a42d241cf8272) (w 0xafc0e78845087e 0x18ec3e9878510f6 0x363c07684fd0a2e 0xa541ff8b6b082e)) (q (w 0x8d41b0832b00b2 0x138426f84cf05fa 0xcb404d834d068a 0xfb41f7857705de) (w 0x26e5b083870f5a 0x156c295825b0e21 0x1c942f787030aaa 0x4e40d485a50e52))) (q (q (w 0x158c53541cf90d2 0x99441889510dc6 0x12a40d9843f057e 0xafc21f81cf09fa) (w 0x21143c2885f10ea 0x137c01f87d310f6 0x4341b282db09c2 0xeac2bb82ef01da)) (q (w 0xfbc1c3809b030a 0x32746e7423596c2 0x20c44a886e30ac6 0x6cc21f82bf04ca) (w 0x8d427e83090952 0x10fc267885f039e 0x21143c28875057e 0x138426f87d310f6)))) (q (q (q (w 0x4e40d482ef04ee 0xfb41b683ab0aee 0xb6c01f8b6b01da 0xfbc04d8185178e) (w 0x14820e7c38716c2 0x23a40e38a1d06ea 0x15dc1778d990542 0x33da11ac09b07de)) (q (w 0x21c08c826503c6 0x21e3e9887504ba 0x148401e8b7d05b5 0x217c04381b30952) (w 0xf141ca87470916 0x91c07e8361143a 0x15dc17781cf0216 0xfbc1c3809b0f5a))) (q (q (w 0xf611a83ed16c2 0x1c3a006c3950019 0x6d40dc856b126e 0x31ba043c28304fe) (w 0x10fc41840fd84ae 0xe541b041cf857e 0x1394474834906ea 0x1eb41f7857705de)) (q (w 0x8d604d8b61070e 0xd241b289710019 0xdd42d3400d8aee 0x9de1f7857306c2) (w 0x14d2150c5730b4d 0x156c37e88e103c6 0x21d442f874704ba 0x13f41b687d3108a))))))))) (q (q (q (q (q (q (q (q (w 0x133c13b83c50542 0x166400684e109be 0x1eb41f682ef007a 0xe1c04d81850756) (w 0xa5411a8b6107de 0xf14536400d963e 0xefc0cd8486807b 0xfc468281168137)) (q (w 0xbbc1fd84030aee 0x4a0c2c4df001a 0xb6c176808916ce 0x34242bb83ef06ca) (w 0xbbc1c383fb10d6 0x2420c2c18509be 0x289a048c0130786 0xbbc0c283e3070e))) (q (q (w 0x2441e68da2846b 0xbcc2bb83528123 0xbbc048823484ef 0x316426f818504ee) (w 0x6162278ace8123 0x8d61f883ef06c1 0x2f8c5f28c8314fd 0x2304449844f0246)) (q (w 0x76c0f18ca084ef 0xf43f880128543 0x1bdc2ab4013810a 0x1d1c619825d0366) (w 0x1ccc31c87030026 0x1f4c29389f10e6e 0x133c272858310be 0x17046d1857710fa)))) (q (q (q (w 0x3424223880d07f6 0x21d417784891672 0x2444228c590782 0x343b48d0d10f6) (w 0x31641e08a908027 0x133c195403d8122 0xf40048d051792 0xfec683857707e2)) (q (w 0x31641e0801705de 0x65c3a38091108a 0x343b480130f0a 0xf61e28a928027) (w 0xfec64b87f10469 0x21d417785b1007a 0x1e140ce87470122 0x343b480130332))) (q (q (w 0x224c46088f28027 0x2142d886b4807b 0x2b3a176c091011e 0x111c2318845077e) (w 0x1da40488875032a 0x2fc0768013001a 0x13c0828111101a 0x18c0828111101a)) (q (w 0xbbc20182ed0e8e 0x25c41ef894c86a7 0x2e521aec09105de 0x9741df855b1492) (w 0x111c46b887c86c3 0xd8442284890b82 0x105c27e851710f6 0xd74267834110be))))) (q (q (q (q (w 0x14c076876905de 0x21d412e880d0112 0x4443c782ed0e8e 0x2dac08980910b62) (w 0x354451b4053801a 0x2441a982ef00a6 0x14c2bb8b1e80a7 0xbb6223819080a7)) (q (w 0x2aa414182571a4d 0x10dc2f186490372 0x12046c98da50762 0x21a440582ed159e) (w 0x291430388931222 0x10c42f86110da2 0x52430481cf10f6 0xbb63b480f700c6))) (q (q (w 0x2641df818511b9 0xf2c06a80df05da 0x73c43d802d022e 0x18c00981490c12) (w 0x21d4029878501ee 0x35600687690122 0x2240498b6f0d69 0x156a044c0910196)) (q (w 0x97421b844d0eae 0x37e1df8cb316c6 0x2dbc06f8a4f0e8d 0x125406a808918a2) (w 0x183438189111016 0x73c30886d1148a 0x18c00981490c12 0x21d4029878501ee)))) (q (q (q (w 0x22600687690122 0x35606481791965 0x37e04482ef07c5 0x1d1c1df825d01a9) (w 0x17e406f86b5011e 0x34ac01f8ceb0c1a 0x4c434880b148a 0x224048887500c6)) (q (w 0x14c3c280f501de 0x51a06ac00d0ed2 0x35436886110246 0x343b480630026) (w 0x9ac12d864481ab 0xa3c53b8355047a 0x48c0f18c99136a 0x288c1f1880c81bf))) (q (q (w 0x217c24884cf05e6 0xbbc091863301be 0x226404488691016 0x18443688a450c0e) (w 0x1da403180d50292 0x4c0298785001a 0x32a06ac09110ea 0x22406a80df8526)) (q (w 0x22448788348113 0x78c55281408113 0x1d1c12e80d58246 0x1ad41a1808510be) (w 0x3b401681170f1e 0x1da443a82ef070e 0x14c0318013001a 0x20d40488c590782)))))) (q (q (q (q (q (w 0x2dac0448845002e 0xb41f883fa805b 0x3bc695402d85de 0x1b14645895d148a) (w 0x1bc06a40538c0e 0x18042ec87a104b6 0x180c16586710cea 0xa3c4de856b04d6)) (q (w 0x14c44c891b0522 0x14e6e28d0303c6 0x19a437382d7051d 0x111c20a86b30d5e) (w 0x113c2938b828113 0x202c091805281ab 0x14e3b487d310d2 0x1e1468c885f0526))) (q (q (w 0x340098113050a 0x24443a890f106a 0x4c00680528283 0x21d442f890f106a) (w 0x304462440538122 0x26f40ff820104d6 0x48c0f181b3051e 0x226431a82871b8a)) (q (w 0x21a440586070c1a 0x5e63e9885f0ed2 0x8d42da8547072d 0x62c4c380a7088e) (w 0x21f43a380ff04da 0x35740e681431b86 0xa1c0918d0303c6 0xf942bd85731016)))) (q (q (q (w 0x14c0bc8ceb0f0a 0x1da4009838710be 0x21d44878835001a 0x50459f857b0122) (w 0xe6411a40538fa6 0xc745e8834718da 0xbbc1c384cf07ee 0x366207fc3f10122)) (q (w 0x2db407f80530392 0xb41778141167e 0x48c0f1808880a7 0xbf43e9885f0912) (w 0xd141a183e509ca 0x31641e08b1f00ae 0x243c41a8053108a 0x1da404882ef070e))) (q (q (w 0x332029c02d001a 0xffc28b832b00b2 0x202c43a8357082e 0x122202bc7d305fa) (w 0x15dc02b8235073a 0xd1400b8053163e 0xf041a684e5099e 0xb4048884518b2)) (q (w 0x153c509405785de 0x365202cc5a50b42 0x2cba044cd8519d6 0x1e12066c56505fa) (w 0x5063a380ff9996 0x1b142d28cb3057e 0x3343558893113e 0x1d1a066c87510f6))))) (q (q (q (q (w 0x1c9c3668cb301a6 0x21ec43a80cd0b3a 0x22460640cd8ed2 0x16c468886b482f3) (w 0xc74066843f0f0a 0x31b41be837509fa 0x1244267895f0946 0x21ec048802d05de)) (q (w 0x15c487883500a6 0x22bc61840cd801a 0x31ac36241858112 0xf940c28c0d06aa) (w 0x10d43c28111167e 0x21a4405843f0876 0x24443a887b0026 0x1da402b890f106a))) (q (q (w 0x343e980cd10be 0x2eca0c2c01b00a6 0x33ac5ff82bd01fa 0x18442f78c630e06) (w 0x204436886c70d96 0x126a0e4caa1181a 0x2242f1860d0c6a 0x36d4619814083ff)) (q (w 0x1b442c284490c72 0x6140ff8c0d0392 0x21a440580090036 0x217c04888750fa6) (w 0x1da402b8aa1019a 0x243c41a887b001a 0x2caa0a0c01300a6 0x15c43d80130246)))) (q (q (q (w 0x3448788350ed2 0x2246c481c8830b 0xeac2d88a928393 0x30cc24387850e8e) (w 0x244431a86d11bc6 0x724304860d0c22 0x21ec00988691016 0x1da402b890f106a)) (q (w 0x21d43e98053001a 0x614066885f0122 0xaf412b86448393 0x18d4141820517fe) (w 0x183407c806f1222 0x2a8404485e30c12 0x246c4f4840c80df 0x113429483091126))) (q (q (w 0x30341aa86c503ff 0x16c435a803f00de 0x72421f843b0f0a 0x21a44058141030a) (w 0x1da402b887b0026 0x14c006890f106a 0x217c04888750fa6 0x9ec540406f819a)) (q (w 0x10ec28285a51352 0x54a0a0c81106aa 0x36d44b582a90c26 0x161422486970b42) (w 0x7fc0a083e7086a 0x227c4498ceb0112 0x1b4436386c50c22 0x9ec50f41418372))))))) (q (q (q (q (q (q (w 0x319c418415390d2 0x121c1db815300b2 0x303c595885f01aa 0x21d44058869181a) (w 0x3b42694059913e 0x99c609827f09fa 0x15a423b840e81ab 0x3520a9c93701fa)) (q (w 0x1640a98645056e 0x227c449891b0e06 0x181c306860f1222 0x30340448c0f0c12) (w 0x6cc0da81b90282 0x202c17787d300de 0x21ec029801310d2 0x1da402b809110ea))) (q (q (w 0x20d4066885f001a 0x16a42e94059921e 0x50c3078a1f00df 0x11d400988690246) (w 0x15c029887b0122 0x243c41a800d0ed2 0x36641778b6d01da 0x380a02cc0590366)) (q (w 0x25a46b3865b01f2 0x370c70340d59542 0x14e20a0c60f0d9a 0x22f414782810482) (w 0xaf40a086670cb6 0x99455080d5056e 0x3b415640d58246 0xf941478b3f0cc2)))) (q (q (q (w 0x48c06a8cc103d2 0x24443a805904ca 0x21ec00988691016 0x343b4805700a6) (w 0x243c41a80cd10be 0x3363228d9280b3 0x2304449844f11e5 0x14c0098b3281ab)) (q (w 0x243c41a800d0ed2 0x2dc28d41418c0e 0x108451b8d130d6a 0x1d1c1d88ab319de) (w 0x113c2408b63090a 0x1e142d885b710fa 0x21a440586c50282 0x15c2cc802d0026))) (q (q (w 0x1da402c809110ea 0x4e4878835001a 0x113c29381230079 0xf2016c5b710fa) (w 0x15a01ec44f0a4e 0x217c0488875005a 0x1da402c80530086 0x4c4878835001a)) (q (w 0x1b443088b328027 0x10e0e68286805b 0x308a02bca851845 0x1b0a0a0c1fb0476) (w 0x2fc03041538c06 0x208c589883480c3 0x6161cc8c40817f 0x29520e4c1231119))))) (q (q (q (q (w 0x25c35e41a7834e 0x327c4b94095812a 0x7a616488991182 0xf720fdc11105b1) (w 0x110a11ac35f06b6 0x2ed211ec6450d7e 0x9a40dc80870ff2 0x9fc141856b04ce)) (q (w 0x46c08f85d4810f 0x1ec4f285da823f 0x1c43fe87de84cf 0x1b340a481431afa) (w 0x2964535426b8c1e 0x4ac098880c84db 0x20346438a608257 0x9ee00988528263))) (q (q (w 0x315a142c7270b49 0xa4e2938c1913e6 0xaa62e785bd1091 0x2444156c9cf1289) (w 0xafc21f85a485af 0x11b4233884085b3 0x293401c831285db 0x22b201cc31b07da)) (q (w 0x2304609893102a6 0x1bfc37e889f1236 0x2c42aa843b086a 0xee42c184ff091a) (w 0x10ec05841538a4e 0x34e445e42f38a0a 0x217c3f488528637 0xcae43e887510f6)))) (q (q (q (w 0xd06232846b146d 0x1ad21a1ca430b4d 0xa7406543478b9a 0xd3627380ca853b) (w 0x326a1a9c3d50781 0x9cc0b0435d800e 0x9ce2368b5482c3 0x2b6a176c46105d9)) (q (w 0xd5c39d435f8222 0xd9627686ec86c3 0xfda070c0e301c1 0x13bc49440e38032) (w 0xe1e27686ee86fb 0x40a167c2cf0b19 0x8fc0a04103802a 0x8fe29786d28283))) (q (q (w 0x68a1ccc4351149 0x14040c941a38372 0xe76444870c8327 0x32a1d8c4d10195) (w 0x137406543c189ae 0x23604680ca8787 0x32a041c0830195 0x7bc06541ed83da)) (q (w 0x71e0e380ca83df 0x32a0e5c1cb0195 0x81c06540938126 0x7ce0fa81f28197) (w 0x74a0eac1f503a9 0x7d427541d383ea 0xf360fa84e8840f 0x27a04ec1f50139)))))) (q (q (q (q (q (w 0x7d46ad409f83ea 0x1608d800483eb 0x12aa08dca8b05a1 0x11bc55e42d18a9a) (w 0x129c11981d287ab 0x11c60142338946 0x17c46df8bcf17fe 0x2032023c07b0376)) (q (w 0xabc6a24347868e 0x5c40b580ef1326 0x70a1efc2cd01ea 0x70e02583030532) (w 0x3e40a280210501 0xa6628a8b0c8043 0x114423b8333120d 0x1d82199c5830876))) (q (q (w 0x3221f1c007053e 0x264a0bbc19b02ee 0x2afc0f080d70002 0x311414582a71012) (w 0x140c296820d054a 0x156c5dd8193182e 0x2840638ac911c2 0x3b40bb87850316)) (q (w 0x23042fd87091782 0x18e448886d91132 0x2f7c318862f0c6e 0x202c434825d179e) (w 0x61dd807904ca 0x28639a86e90429 0x208c3a38d5f13d9 0x8c401981d2818f)))) (q (q (q (w 0xf7a06bc4a906fe 0x1254342417782e6 0xd41f282fb0e16 0x62c1fe863f06f6) (w 0x13fc1ce4035856e 0x3c4134828083a7 0xa2e08887d8842b 0xbe441d86990539)) (q (w 0xa2c4ef813309f6 0x20f43cf846f16a6 0x4641f680070eba 0xa2e42284b111b6) (w 0x246c3948d4114d5 0x2752153c6530bde 0x72e1d884910396 0x111c20d82fd0525))) (q (q (w 0xa4e1f68b57026a 0x2c7217dc2fd1479 0x272176c2ed05ea 0x6521cec7b71a2a) (w 0x2f5a1efc41d15c2 0x15dc119426d84da 0xfde1f68afe87df 0x56c0ae8cdb068d)) (q (w 0x21121ffc191032a 0x9144be4415853e 0x30da122c25717ce 0x204c60984178c02) (w 0xadc697444389fe 0x122e0418aea88d7 0xfea251ccd90505 0xbbe27082ef07de))))) (q (q (q (q (w 0x277a1f7c44f1b49 0x2b41bf44ab9a76 0x25ac0e18412815b 0xf9c0eb8b1886ff) (w 0xa62267c8810ada 0x89411741c7838e 0x29c05b8a36844b 0x28da05bc7e101a2)) (q (w 0x8be05b83d1078e 0xd1a14cc0bb1a91 0x2e00a800b0022 0x10d421d859b1ba1) (w 0x11a413a8d488023 0x11a60cc8a44802b 0x379c11b837507b5 0x1d7211bc0a501a6))) (q (q (w 0x2940694375882a 0x20c09a8c4287b7 0x19a192c32503de 0x2e41294067860a) (w 0xa1a0f6c54303da 0x712087c10f120a 0x2a7408f813d0c46 0x4f61b48c46823f)) (q (w 0x2a32129c26519e1 0xe45a84415856e 0x6600c8a4d0682 0x236041808d0d69) (w 0x122a1a0c7030021 0x7ec6a48347014e 0x15402784bc8917 0x2b8402e832880ab)))) (q (q (q (w 0x12f608887e28653 0x82610483871825 0x375a1c3c10b15d1 0x4404344d1821a) (w 0x21e23583b91b8e 0x24c1fe83590795 0xc64551834913a2 0x24e00582eb07da)) (q (w 0xa663ff829901a1 0x1ffc14c83c91a91 0x1b40f282008633 0x33c4497836480db) (w 0x14bc12b8bba83cb 0x9fc11582808693 0x28c05283fe8457 0xa643a343598016))) (q (q (w 0x2b02269ca1d0132 0x208c3a38d5f0776 0x224401c8ac289af 0x2b0a01cca4d1662) (w 0xacc1a343138626 0x382159c3ed0202 0x29344878d490926 0x109c08b83f71686)) (q (w 0x1da2070c3ed0796 0x1c4a08bc3ed16ca 0x38021b0c71706c2 0x9946f843cb88da) (w 0xf2c58e442790ae 0x2cc407044938fca 0x38600383ed11ea 0x235c49283af17b1)))))))) (q (q (q (q (q (q (w 0x28c1a344dd8a4e 0x28e0468de7045e 0x28c06980a71a91 0xff2051c08d1912) (w 0x227c02340d38b1e 0x3c431c85ef0db2 0x2e2c36886c701f2 0x11e1dd8af9159e)) (q (w 0x14c2117c1e309b1 0xa0448384bf0cc6 0x2e7c0f1826508d6 0x273225fc2530b06) (w 0x8a442844d98f52 0xa4c42a44df90ba 0x212a272c2651be2 0x137c27288610d4e))) (q (q (w 0xb7c3f280070796 0x23d42af80ed163a 0x1d6226fc00b01c2 0x17bc3728703010e) (w 0x1cdc3988733121e 0x1d9c3f48c190ebe 0x6a43b087630ed6 0x17342e2800709be)) (q (w 0x23d407687e5088e 0xbb441d40878016 0x20f442388430fd2 0x111c2e28007010e) (w 0xa7400585cd0fca 0x8e0a98022810f 0x251423582bd120d 0x6bc60d833282a7)))) (q (q (q (w 0x194c32c88c10e06 0x149c57e8d9502a6 0x2e7c23c847704ca 0x112c21d83550b06) (w 0xaf425b433388a2 0x97c062833a896f 0x192c1d783010726 0x149c26e85ff120e)) (q (w 0x3064398894f0e66 0x24c4630871e818b 0x11ac06243938a0e 0x306439b85ef0726) (w 0x3722062c5830a4e 0x109c43144dd80ee 0x124e0058492884f 0x3b424985bd084d))) (q (q (w 0x1c58e88f505be 0xadc1a0860c884f 0xa721a0cd570286 0x382043c087084e) (w 0x21c0fa428b8516 0x124e1908346884f 0x137e2af87e3068d 0x114419088f90889)) (q (w 0x202c43484470896 0x346c245432187da 0x2366848a47011a 0x1d1c190819d09ad) (w 0x16644228135011a 0x277a190ca4702d2 0x135e2af83471842 0xc4a190cd090642))))) (q (q (q (q (w 0x135c0048321149a 0x171c0058a471a12 0xc8601482e88627 0x16ac4b981eb1179) (w 0x29bc55d862d0a4e 0x14bc55d41eb88a2 0x37220f5c45103d6 0x15bc34d82c90a5a)) (q (w 0x1dc30881430ffa 0x2b3c6b186d100e2 0x1c61dc81eb090a 0x58605c8161043d) (w 0x199c383873500e1 0x1664405886904d6 0x21d424a80f70332 0x10f442280131046))) (q (q (w 0x21141898785086e 0x2a1412540718b8e 0x2dfc297866d0486 0x1cd43838667120e) (w 0x7ac2288a3a83d7 0xa0413f81bf056a 0x9ac38387350cb6 0x66440588690772)) (q (w 0x99443a885301ee 0x2c1f68038837f 0xe40df88228073 0xc4c3c28437087a) (w 0x21143b4842700e2 0x21c46e85c7010e 0x146c1ed816080e3 0x208c3a380991526)))) (q (q (q (w 0x2c1d583b9077e 0x2d6468484de82c3 0x7e439441bf87da 0x1dd416e8c150ffa) (w 0x6fc42984ff03b2 0x10d4132833310be 0x11e423b88750b06 0x29bc3168abf08a2)) (q (w 0x208c434880b0876 0x111c21f87850afe 0x2b9c0ac888683d7 0x1b1444f88c11262) (w 0x3120acc5830d8e 0x12aa062c583173e 0xc9423684670abe 0x253c32b41bf837e))) (q (q (w 0x217c60c80c50e62 0x208c1dc8485037e 0x1d1c21f87850026 0x10ec21a815916c6) (w 0x31643a88691016 0x15fc54989191121 0x21d41d583b91046 0x7e61928cca837f)) (q (w 0x214c0fc802310bd 0x5645b18747018a 0x10d421d880b10d2 0x7ac43a843f0f0a) (w 0x1c43b481f510f6 0xd1a011c087108a 0x3161f68b590396 0x54c32d860f1bbd)))))) (w 0x217c57e8b9f1b2a 0x160c0098823018a 0x994434880b06aa 0x18b))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,614052415366631921813066948625),(1,1253416),(2,2150187975286471219978800287916051),(3,2040039),(5,163),(6,15369576601),(8,500916415587222887709215670744273933254700),(9,16644874441),(10,1148530065702830225),(11,15101255881),(12,1148557009308278985),(14,38388006967746293205286972),(15,4685936921013209440297),(16,93097618525725993520513029),(17,72543814286580263653449781),(18,34714098371530974360876913147404806476809793323014),(21,7674764363555627212942),(22,13023793158345730531353),(26,309061561190747167733102180154396535637979854285422636),(27,1067479019929772084),(28,139104865673417),(29,21104030014093391959346481738845511724),(30,124826276857168573766492182),(32,309073252423276170384538187657179788771233073170071596),(33,1031422182813761588),(35,11419163618633396203728082431050960066812120801288),(36,108202661339683947062591529),(41,136354811420724),(42,72543814246074256897220743),(43,911232072313303401007386591279),(44,138555109974217),(45,172884213875445638384442215364310881337410),(46,122059146510471),(47,15385156583353502965820),(48,7637843850511506276487),(50,10330320810210796642311),(51,12101573066945013620743),(54,10920936402532599889927),(55,1135043461647171711),(56,9335061425821265403957),(62,49183727934602858485059269188141498372),(65,79723788034088),(67,9187487473231588991029),(68,1012719580152844824450391343129),(70,626470203360580054791750819880),(72,16175112393),(73,4706091022239727576340185552953384),(74,9335079406134445023319),(76,1117003217700716560),(77,12987016787981905403921),(78,7379346223155702169641),(79,7379382251952721133609),(80,15790984946377372188742),(81,614090803336742198309974843432),(85,1117005968896663700),(86,584370570249367320785822285956),(88,38388006967749042118557776),(89,923348435066822769),(91,72543592894128931734618247),(94,983009018693486852242999001106),(95,103372308125991632708026390),(96,1085494517682479270),(98,2433788515447151095484678365264644769794447732233851895833),(99,99141067694259250158682137),(101,1044926384022028328),(102,479136350120297425260026634645980542402589),(105,945841693856555061),(106,15237582622516415488022),(107,584376917884737610024944574505),(108,1270064574820999191),(109,1062177338641738441851440119827),(110,124830151204862002740256790),(111,426024),(112,1121514515185467445),(113,72544109497576520995094580),(114,122055925325966),(115,12013756469),(116,116010960257179),(117,986406527840714899),(126,13577312601638340780073),(127,1116972431174410268),(129,9408839363030676545588),(131,10000425012),(135,97867072053300),(137,10537312308),(138,10000310324),(139,136353871536152),(141,7748194943147316844747545991725100),(142,3468379716619109343251),(143,6003840850637946191236890502553621),(148,110511791480980),(149,1117010915356762244),(150,110511791513753),(152,9150584943799652458628),(157,314474553079777631738687881296),(158,34714588987925342034605839717266166789459553697796),(160,14094924830806597050415),(169,51177813401390209603075898020060315668),(170,8412152194057900466201),(172,58654761489548242540906641309271867445),(176,76473708382813125652127784),(187,2574904578716223888894788862364394205348266793294178197510),(188,3925312291963820732886496538083335138504343577),(191,68627642574071256218776735125933989913),(192,136902620217416),(193,574474001590606467129653715023),(194,1044962122311278799),(195,4612235516959112011801),(199,999883789739106439),(201,911231467481404650877782196265),(209,6287809446716622969688733140688914),(210,7464679435843839591967667626770448),(211,38387896287281850947977286),(212,548888),(213,17613609726801040847736056702350442500),(214,4612194980714175078429),(215,210015244632123),(216,16711860310),(219,114859316620756203868667949),(222,32644723813277031559536645),(223,74962256221622630695575633),(225,3122222758188621402443607571442206877851762706),(226,732948758531360015135107252228),(227,1085494519158644776),(228,3468379737510031597588),(229,127008962027560),(230,125905692565556),(231,15385147560757058314260),(232,125905155432500),(233,15385147569556372758569),(234,1026915284114505769),(235,11363433067675876794373),(236,1000349550337257283003001471029),(242,419248647505930095806747381927993737068585),(244,1860056473280094255),(246,1148544910317723688),(247,127004801294376),(249,95668719894569),(250,136349642825769),(253,7933027803180045574277),(255,15237519568273341603919),(259,9150666052578913615913),(260,63140865378312755687914631901024313397),(261,262473514794756239832709087236),(262,37480611392548597035008028),(263,64685205879547490307547278),(264,30528992813381748808384517),(266,1387137824704372755),(267,14056981996249889415216),(268,7674552683927042113669),(269,112713432015001),(270,15385071001762416197637),(271,102266259734690),(274,1657386790648520749),(276,38387527307363277749952537),(277,6247289199093316013143160040685588),(278,140202162233491),(279,6267579036338679225455442561146905),(281,70126147164355527891656745),(282,1080984321119551632),(283,594278926082357793575209672840),(284,34714098371530974360864533747380914579881737994286),(286,2150173130585465920230045904109596),(287,314474553079813667132507963450),(290,911213334036886345598858813481),(291,13758963860),(292,111232612894822326581190678),(294,1612459097813557295),(295,93695662009124756369096708),(297,1387177408263987241),(307,31132533264378840922398740),(309,71282427402458384919758657875681157140),(310,3800470670434718097449),(311,767592647460862372931030122518),(312,12013690932),(313,14430101639),(314,140201625305233),(315,124826276785102179809828868),(316,107598382906348208862437427),(317,16644644964),(322,1927609367239819324),(323,97867541938228),(325,77078208487905841476534325),(329,64984743997212099456327721),(330,1253428),(331,1148548761762955412),(332,8892312542606517215368),(333,3137889),(334,2039848),(336,9150657044827888492583),(337,1080948033208762500),(339,93394131715169874986106921),(340,16711139424),(341,13024369627894126944264),(342,169338884030517),(343,1878070867628875802),(344,4612235516959581970452),(345,1040449721691447428),(353,38387305766268417840873500),(354,1010191111911895880212456988738),(358,67),(359,32039854985043498058162180),(360,7464738912279247193402483138699281),(361,68623971425745345577507974570825662468),(362,30226798351064124178899015),(363,229262267744309),(364,14020088505352818434077),(365,950348591616016516),(366,4686022496006420693039),(371,1459208065542299657),(372,1459221259950268420),(374,125909048418400),(375,9187509983531801944105),(376,115462211051653),(377,38388006967746292936736845),(379,309517048606306346713332621330),(381,14429184071),(389,16711024712),(390,38388006967746293205008432),(391,12027736546106405347334),(392,252565762797351157964002607108),(394,14429691956),(396,1085487367500996744),(397,4686022485557973000214),(399,37780887443024900887068680),(400,1459221259950268453),(402,1040449721154461736),(403,963883583378350214),(404,1035949973911961799),(405,628949711434274952216406900777),(408,37783433282871452972195881),(410,1720444885033271343),(415,118208037281844),(416,11419241673963849976011507070670249606231756029972),(417,1139540463466348708),(419,9798992004),(420,111225861386500695405223977),(421,118210654609460),(422,132506789158952),(424,1204276),(425,123709689569481),(426,15053020595190753755202),(428,999885439006548109),(430,16711139430),(431,119860593139845),(432,9150670555079096615127),(434,33853944789819433645621292),(436,114860939934234693262360653),(438,1753174),(440,129661279064764051601522700),(441,1044961022799651021),(442,15033171992),(443,8855446071658547388551),(444,896305396288897076),(446,277332120254960645426268094510),(447,3813808560819881709149160973381030672651722774),(449,1657386792527716423),(450,13577312605488510918735),(451,112710479192209),(454,15237582624165011775561),(456,7933005284632488460420),(457,762608847633171727719290216468),(459,9408623198495906701364),(460,4612172460519565484064),(461,9334737104521325355032),(462,4503214929396461245651506584141865),(463,1062975421308510260),(465,1139537709519003701),(466,13892796566),(467,1794196),(472,128108608659496),(480,132506789404712),(481,128108608430120),(485,125909048418501),(486,9150666052579047833641),(490,140202162569366),(495,1035949974515941526),(496,1080987069898621072),(497,16710942744),(501,11363649242107861958661),(503,103367843513969610435272711),(505,123709756727431),(506,1040453574143000708),(507,1035946125218201734),(508,54504352009753514187713982967000145928),(511,8191129076933927813252),(520,1540298698364862486),(522,1711436584052023349),(523,4649056922773817245740),(532,1040449725517078678),(533,15495837029652341907482),(534,846789374361613980964590247961),(536,14698111124),(537,10330613570575056158737),(545,63144577093940101678641795301426765870),(546,307041169708493860410606764060),(555,2150173131189928839054456693186604),(556,311992929939422362203222278210),(564,12987016787980898770969),(565,1387177408666705940),(581,539806844492189450789429846056),(583,222108194734179),(585,8191322758109539221636),(587,36876222449883555029352498),(589,10920936384940078211079),(590,11007057972),(592,15348082922628854259732),(593,18135842811234582790307848),(597,1031444175865364628),(600,2039860),(601,99143871148959455724503044),(603,11363757328498583478292),(604,2292184663154700393794776561139737),(605,29319919505397767626555414),(606,125908511072389),(607,28135322786098785690732179162280601593737963053076),(608,1148544912465666193),(609,221503727867769223378922877402191958147041980997509145),(610,3579060206902842671112),(614,10330505473189151449105),(615,31243031957005462884253126987209399862195376168985),(616,84122639941766),(617,74962293128645767057440784),(618,3431418694817707868166),(619,1080982118606192774),(620,314470925933343349787513372694),(621,38388006895661207953580057),(622,500914421684389404026014313828180451074057),(623,8855468597903289892998),(625,881451091072472774498098520085),(632,123324527485173324740878398),(633,51510160965148391766219091156899348486),(634,15385134050510213914643),(635,4612194981816908029993),(636,1466516),(644,539068416266718458408634578121970246172713),(645,4612235513113841639501),(647,70126220964852522183884933),(648,37480722248663321169739820),(654,1135039063399366828),(655,136902620463176),(656,1135039063399170220),(657,138554371768461),(664,14093884496543895789647),(665,128461577598996836237328431),(667,945896811412547764048678862926),(676,131957436235919),(677,1144046262788145326),(680,122060220735623),(681,4612194981816908029997),(686,1117003219043786886),(687,131951932645510),(696,15369183365),(703,1080985970789654685),(709,12618969110135473250311),(712,125908712833230),(714,1148555905367113890),(715,136353871487108),(721,38388006895683750760792096),(729,4685968447310246879273),(746,1751936540138848260),(748,1769950938648330244),(749,10920936402532599889945),(752,1823994134176776196),(753,1842008532686258180),(754,1661881595122647120),(755,24181209932196912868540424),(757,3800452665382795550742),(759,3547445),(761,10920801280799883427865),(762,3252489),(763,1724931989905735712),(766,3547409),(767,1751958533056086060),(768,1769972931565568044),(770,1860038328989302806),(773,2892057),(775,3514649),(776,3547417),(779,3318043),(780,3350811),(784,3318049),(786,15385147558008279416877),(789,3252519),(793,3579078225696647258134),(794,3481897),(796,3547433),(797,16107044936),(799,1783483730447679532),(800,14499618272979467206722),(801,1819512527466643500),(802,1842030525603495980),(803,14794766178158820032578),(804,14942340130748496445506),(808,16644972668),(814,12618036865012607426579),(815,22065183820427447075282966),(817,3137847),(820,3547447),(821,4685981958111276752969),(823,1819512526996881452),(828,3252549),(830,4686035996358532907030),(834,218259904036963),(835,3318087),(836,314470926228392185669124931588),(840,3481929),(841,122060488810638),(844,3800484171886341857302),(845,14610298737421724516418),(846,1878068121400131634),(849,900800198816596040),(852,1212563),(854,3449175),(856,3514711),(858,131951194325124),(859,115154243088435036375621705),(870,3514721),(871,1008886589873487968),(874,107605761626495690282967060),(876,3416421),(877,3449189),(878,3481957),(883,3481959),(888,30830486416546752706707495),(896,13134644792563942072388),(897,3481969),(898,13134568224770857803817),(905,136354073264332),(908,4612194980714644938793),(909,4686035998007800348697),(912,33853833920188962826453008),(917,15237582613719651172374),(918,119998505593084561550655492),(933,522459663867091640850098307217),(935,138554573168781),(938,14647043593583743614985),(951,14698127508),(954,30528070408622418444886021),(967,9150490364358582894632),(968,106389641527148872808505361),(969,32038674262801896899411984),(972,76775645027646455489872070),(974,923348434261475464),(976,14942159953224739758086),(977,14899929235),(978,1080994217998917780),(979,118208037175409),(980,11474446833129337110566),(981,127008492937417),(984,11438305440071300743187),(985,1540284404982276118),(987,115458989695109),(988,15237582624166085640233),(992,15385147566807594008612),(999,13577312604388260651025),(1005,12101573072442572177416),(1008,114358941220999),(1009,125908510998661),(1010,14899929250),(1011,38388006895683748143300637),(1012,38388006967746293205286953),(1013,15385147566807593812028),(1014,14499438108649850052614),(1015,10367642179909597126688),(1018,29319845686892426971840520),(1022,1787965337627713540),(1023,1085480220675416200),(1024,13208440776058035019817),(1026,10330568534579856220180),(1030,136349240836228),(1032,123314603042287727034376258),(1033,114859316620751259287593005),(1048,15385147558008749203476),(1059,138555176222816),(1063,115154353777909426801123369),(1069,12987079838376689066064),(1075,106390158108042179981795401),(1077,15369216133),(1079,279807395833728110513388732462),(1081,465523892125557326400481637227177852452868),(1089,12618036870511105556559),(1090,240188780772654411993527296020),(1091,1720444885033271358),(1093,34156213174253781957345348),(1095,108313439240333),(1096,136354408882380),(1097,3383639),(1098,2810185),(1100,3383607),(1102,2287634973514098982932),(1103,3416445),(1104,3121505),(1105,37783433354953239219109968),(1107,37783433323428041827393568),(1109,51510160965148391581751650419803832326),(1110,14093884498193834369086),(1112,12617996335915704442950),(1113,1589840493758890006),(1114,1544804497485185046),(1115,1540282755446104086),(1116,3579060196456140087321),(1117,2056340),(1118,170428463489046),(1119,17114521753),(1120,3383679),(1121,3137917),(1123,144295842390971137499199812168315419279364),(1125,3121521),(1126,37783433377478385121067088),(1127,11363757328498918924313),(1128,16711123040),(1132,3121461),(1133,17114521750),(1134,16980574334),(1135,16644030588),(1136,1032316),(1137,463918595072901145),(1138,3210012724991264759828),(1139,1044961021121839240),(1143,327704),(1144,15101255833),(1147,14094541001),(1149,4169450589554852831249),(1150,38388006967746293205008422),(1155,262470492037476332793191841836),(1156,14020088513050473963612),(1158,14020097521898996146236),(1159,15369691337),(1160,3416373),(1161,279803768724151286813908172808),(1162,118211594494087),(1164,112713432014995),(1165,3383655),(1167,13577312605488041173069),(1168,1139532766213980314),(1170,38388006967750141026107440),(1171,115465033918152339079282710),(1174,169877902245910),(1176,14020088513050473570349),(1178,14020097521897922011165),(1179,13208377720165357707305),(1180,1391681012522254396),(1181,279805582297442758076450619465),(1182,905307647808536721),(1184,14899929238),(1185,38387896287284599256899625),(1186,169328817643540),(1188,76775054650740512065200264),(1189,9371954913422083276942),(1191,3449161),(1193,16711122968),(1194,2892105),(1195,29319919473868721944264712),(1196,4686022485557972975654),(1197,15101255888),(1198,10330361346456203501573),(1199,76171182117838041390874820),(1200,37783433377471237355864141),(1201,1589839394113216572),(1202,1589839396126556220),(1203,37783433305410893599178784),(1204,169328817643556),(1205,1540282755445891091),(1206,2576175537922622588514282166984740),(1211,1044961022798831685),(1213,574473998380409086857487581209),(1214,10920927384338698674214),(1215,37782916796576829731733536),(1216,12987016787981905764384),(1217,37783433305411993916112928),(1218,29319919527919614054105110),(1219,3468379744108309430294),(1220,3468379737511440990233),(1221,8449626707038511014036),(1222,3514697),(1223,1212485),(1224,12987016787982039621649),(1225,1787965337157812228),(1226,122058341326998),(1228,1085495067304075400),(1229,33854018585804027250196524),(1230,12101573072442572193800),(1231,99136086609449551411879961),(1232,12101573072442572193860),(1234,15385147569556373078084),(1235,34156213174251582665654304),(1237,34155733486834876428845064),(1238,34155733495842075683880992),(1239,479136350120297425260026517543042636890116),(1240,17114554525),(1243,34154847935006555813085201),(1244,86321596080261),(1245,29319845686869884097691656),(1246,170430141087763),(1247,812122821947332581836175253529),(1248,130870131137938629264220189),(1250,12987070831177568067609),(1251,3800421130838011592726),(1252,1661854653530554376),(1253,1261030437799796743),(1254,1396172512890789910),(1258,1044961022799282309),(1259,1860034479557951510),(1260,10330415389651463372805),(1263,14430011540),(1265,13503584176538181550119),(1269,15237506057473788264470),(1271,140201625510042),(1272,14093884496544566927454),(1275,1040455223410835663),(1276,123709756727494),(1277,140204377366732),(1278,14430027926),(1279,262472305979671133941301526556),(1282,15237474527328594370601),(1283,122060219670551),(1286,4685981949314176983088),(1287,38388006967746293204910118),(1288,34156213174254881670037540),(1294,1117025213370474697),(1295,1059714759403766823952855539732),(1296,8855401035659521876039),(1298,37783433377477284535599152),(1300,12101573059248096681992),(1302,38388006967749041380261936),(1304,1116971880008785961),(1305,114358941188231),(1307,131956026753228),(1308,34897455101275552221723189660698893114725278105644),(1311,28412966854740718129430536),(1312,1720444885033402430),(1315,139102919516317),(1316,3023129),(1320,38388006967746293205270608),(1321,309517048606306346713332465668),(1324,2941239),(1325,4685981949314176983048),(1327,12987079838376621506589),(1328,122055858200711),(1331,123708950913159),(1335,122408425186410819356295234),(1336,1459210814321369092),(1337,1396163716596441095),(1340,936859233948934277),(1341,114362699358343),(1343,1022576859608056048776135254020),(1346,1657386790648406055),(1347,14093884491595489370191),(1348,93702598165043754723098630),(1351,12101424440460527869977),(1353,9150521919793886544017),(1354,3579060206902842753046),(1355,14020088513049668231213),(1357,12101501009351378804744),(1359,15385071001762416369684),(1363,14508622630532926236950536),(1367,3468379719917845553172),(1368,15369609364),(1369,307041169708493862060008423452),(1370,29319919527915765965029384),(1371,29319919473868721810046984),(1372,140203706310878),(1373,61147003104704680988997221355635703874),(1374,122060220711062),(1375,119688342092277903713206338),(1377,1117010918779699332),(1378,24181209923189713613799432),(1379,16644972670),(1380,13577366650332836921392),(1381,999917328869679127),(1382,34155733495824480477560849),(1393,38387896273767753061204000),(1394,215425748045417224110983938055),(1395,1720444885033402462),(1396,112710479151249),(1400,421967749342159459622477478531062644752388),(1401,60450460408816211336028227),(1403,12986944728737324965905),(1404,12986944728737324933137),(1405,1540298698834763798),(1406,3800358069446904061959),(1408,13208377720165357969481),(1409,14093884491596093440062),(1410,34156213124709237045723168),(1411,37178048044889095121666070),(1412,309514329740872988338164072470),(1413,14698446996),(1420,465523892125557326400555437718122614956036),(1424,12101573059248096747537),(1425,1855527031841275912),(1427,2576145827664243249198766473297964),(1428,1603340847884836900),(1429,4612122917624860639254),(1430,37783101264009320020279328),(1432,1720453),(1433,10330568523584135995417),(1436,13490167941),(1437,15101190294),(1440,1540282755446284295),(1441,118211594543254),(1442,1855516035382657044),(1443,36875853429412795251048468),(1444,14093884491596093415511),(1445,2576128491667288936085707345477676),(1447,1761301),(1449,122060220809351),(1451,14899929223),(1452,1040453574143393927),(1453,4612122919274396909628),(1457,12987016787982039588881),(1464,15101190345),(1465,1657454962584191024),(1466,13577943186402492153904),(1468,14020097521898996146268),(1469,923324245609709713),(1471,314468809833471633322033012780),(1475,1860038328989499417),(1477,240188780329932554224498057238),(1478,107599010140683813456879657),(1479,68916446482412814499717262),(1480,1540353673946349590),(1481,76171182117838041390915780),(1483,16845930644),(1484,12986944728737727979552),(1487,572024229797994543),(1489,238047623168022),(1490,106390084321065883868069917),(1493,262463237855265752723526688774),(1495,2941237),(1496,4686022496006085001257),(1500,178283314408939000453610389508),(1501,13577312605487772540976),(1502,262470492037476332790507159556),(1504,11363649242107862130708),(1505,14093884498193834295375),(1506,119687567288493311217205314),(1507,13490135173),(1509,1396163717401845785),(1510,2535563670948496279326199803977774),(1512,1071984270166999175),(1513,983009018693486852242999009300),(1514,262474119257666047147497807878),(1516,309519165997544756919495245870),(1517,10957937993567776972841),(1518,4685936921012739637289),(1519,3726512548007251353608),(1521,1860038328989302809),(1522,12618144956902162350105),(1524,1062977070778040357),(1526,126045163959114853190877234),(1528,188022797295635),(1529,1761413),(1530,1603336999258267693),(1531,2251609936497299083896645445173292),(1533,279808000370424893023302664236),(1536,97925795618181276881854485),(1538,12101424440460393652249),(1539,123709957939345),(1540,262463237744544753136515039236),(1541,1711436585126060123),(1543,15089828501747556081668),(1545,1711436585125765173),(1546,4237311749177297981555786200275051154778791982),(1547,1396185707030372393),(1548,14093884498193834369118),(1550,119989097659022580941733892),(1551,262474118076930293647676858374),(1552,108312432640133),(1556,1787976885251268612),(1557,12987016787982040137801),(1558,125908712874190),(1559,15090976935049859096580),(1561,10920981420936351916049),(1562,10920792269752002215943),(1564,1657456611449118793),(1565,7305658334849832984711),(1569,7305658333200229924999),(1572,14610330271413866733609),(1573,1711436585126035507),(1574,15348082927576656674823),(1575,10920657160113913782279),(1576,11363433064927097757716),(1577,1932092070642745363),(1578,12101455965657785245703),(1582,1000348642941646050462498267156),(1583,314474553079800149735885086768),(1588,783715406141620369),(1592,10847144917140509089798),(1593,122056126619783),(1594,122056328028307),(1596,115465993148859566883962927),(1597,1477231810236194886),(1599,99136086609449548123275269),(1600,12655038453846748413990),(1603,136349710737540),(1604,1117016417277452433),(1605,10330613578271906013204),(1606,136354543165644),(1607,9150292198825467846681),(1613,136904633729126),(1617,1261048029516038151),(1620,136905304703000),(1623,93696400077055434808459286),(1624,51510140682745134901314672666249207830),(1625,12987016787981905371153),(1628,2576128492271751832375075084115988),(1629,113812943544456),(1630,1481746407194722384),(1633,1844845561750659186696),(1637,86321394663537),(1639,963883583378350223),(1641,99136086609449551411879953),(1642,122060488810646),(1647,1117003218775326857),(1650,132506789404744),(1652,38387564200847577482436649),(1653,10330568516987066195975),(1654,8707800064226497896593),(1657,86321931624581),(1660,1026941125255561348),(1663,108203546837467421943078953),(1664,3023159),(1665,38387564200849228427501593),(1666,127558718603397),(1667,15101190289),(1668,1286291),(1669,279803768797938268057018507284),(1670,16980574304),(1671,1459221261091119108),(1673,10537279621),(1674,122059683446929),(1675,123708950888593),(1677,113809520992392),(1678,1139536614974398628),(1679,1139548711078707401),(1681,623991300413729154540505931863),(1682,129661463572743782413180940),(1683,14905446626656480772125),(1686,1026935627428962436),(1688,1540300897656692758),(1689,124830151204862002941583385),(1693,125908712800453),(1695,1540312442730110998),(1697,1076480171736342663),(1700,14631420108),(1701,1387164214594281513),(1702,419245490366227133614272204014627229769734),(1703,139654687866904),(1706,11474338740137854574621),(1707,2213847997219260776468),(1710,10330613578272711319569),(1711,1117002668414541833),(1712,14508622630536774728990728),(1713,210015244501051),(1715,3210003713942310035476),(1716,463918595072925721),(1717,463918595274252313),(1718,1040455772629491847),(1720,9150485837116099338265),(1721,51510160965155645874642697679431630870),(1722,1261089810957910024),(1723,122059146576007),(1724,8486204919017993150497),(1726,12986944719391476154397),(1728,983018086153642805922355101700),(1733,210023767433310),(1734,11602029745596728857628841806401344117648094756905),(1735,13154623641),(1736,1062975420302393508),(1737,8276094662233603991441753449431069),(1738,15089733919008555704326),(1739,14093884498192760496175),(1745,1044949476249731207),(1746,12618036868861837647879),(1747,71939646596776410226475208),(1749,4685981958111478079561),(1751,594257162724064806676216750104),(1753,132504641216647),(1755,15101288656),(1756,1878069771338743868),(1758,1261090910469521416),(1760,4612122915423555657753),(1761,1261025489527685125),(1762,56630687506439),(1763,13577366650331427348521),(1764,7464206541842064321420503518871568),(1765,12987070831176427577376),(1769,279805582297442755326731616278),(1773,61147023387114284271687726732105170990),(1774,76775275948592059533041689),(1777,11363757328497979400217),(1778,11437445244293854076953),(1780,14698602646),(1781,3800421132487279058966),(1782,940937797626638517488289628182),(1783,93394131737687874263891990),(1784,31133566403653505653219348),(1785,170159960956095204863065969667191207075865),(1786,314474553079809162983594713168),(1790,14020088508101261893661),(1796,3925312291963820732886496538083328540830539796),(1797,1040449725517127830),(1798,38388006895683748143276049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742652 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x355c44e82bd16fd 0x22640db8d7283d7 0x18243038911113e 0x7ac0788755028e) (w 0x9942c187750ffa 0x2ce42a8834683f3 0x31442981f91046 0x11e42288abf1a12)) (q (w 0x10ec4058869088e 0x31621f8785086a 0x90e1d685f70a61 0x196c3078bd303d5) (w 0xd5434d8d9502a6 0x160c57e8b9f0486 0x165c1ff415384ca 0xd840e5846703d7))) (q (q (w 0x7aa0e3c00b038e 0x358c48382211a26 0x7ae005880b10d2 0x17bc44f82090471) (w 0x21a40f587370e5e 0x7ae13285831016 0x165c1a3815f031d 0x7ac1c081fb0916)) (q (w 0x4c24a854d1a12 0x160c0e3885f173e 0x144c1e98cec831f 0x1d1c0c788910796) (w 0x71c42f8153033a 0x202c43480131046 0x34241c8841c831f 0x26620e3c00b1672)))) (q (q (q (w 0x71c44889190f1e 0x7ae59c834d0b2e 0x51a0fcc1f90d35 0x18fc3aa81fb8ffa) (w 0x7a40db8d63000a 0x18442f7889f1182 0x121436886c70d8a 0x1dd40a981f9075a)) (q (w 0x1a4a0a9c2650b06 0x20c3ff83191122 0x344c6848347016a 0x8260ce87470107) (w 0x214c0f5882302a6 0x21144058869031e 0x10d421d80c510f6 0x211443d843f0f0a))) (q (q (w 0x12dc60b8906818b 0x181c488889908d6 0xfc6ca81490c12 0x12f4411834700f6) (w 0x21a440583550026 0x21a40fc41539a12 0x165c0e3418f9016 0x214c0c788231672)) (q (w 0x111c23c845102a6 0x10fc3c284350876 0x75c16381aa82a7 0x2e7c4ac8253097e) (w 0x9942c181e3045e 0xd842338b58831f 0x29c3f041ab87da 0x63c42f40a787a6))))) (q (q (q (q (w 0x202c434803f0356 0xd1a0c7c0131046 0x12f40c781ab9a12 0x2e2c5658956831f) (w 0x323c03d81f9075a 0x214c1f6880b10d2 0x2ce441141c7831e 0x8a442f41c7838e)) (q (w 0xfb40e3834716b2 0x54c0c788530a9a 0x10ec21a843f0f0a 0x119c236835e838f) (w 0x1d40ce80468453 0x11c47b8822808f 0x8a41a380a70e8e 0x202c43481c71122))) (q (q (w 0x54c0c7885307da 0x10fc3c28023018a 0x1c443d843b086a 0x342404388450ed2) (w 0x1c443d843f0f0a 0x31a011c087108a 0x11641c78389197a 0x21a4202857f1a26)) (q (w 0x11e22388751016 0x2adc29282df052d 0x1d1c6af819d134e 0x21f42378d13008e) (w 0x208c43a83b90222 0x10d421d87691672 0x21d442984ff0046 0x21ec21f8785097a)))) (q (q (q (w 0x11e043884500e2 0x165c1a38d771579 0x11c053c46f045a 0x10fc3c2802310fa) (w 0x21c422807110f6 0x21c011887d0b7e 0x116c22f8c2c8047 0xff45a9855e808f)) (q (w 0x1c64429407187da 0x18d434883f8810f 0x54e00587e4818b 0xc011c02308c2) (w 0xf2c1948ac2831f 0x214c17a800d04e6 0xd1c42f82651be2 0x3b408082b305be))) (q (q (w 0xfb41fe8b3107f6 0x1c4a0c7c18f0046 0xa7c0c741c7885e 0x26b441140238046) (w 0xb7c214844705fa 0xfec06984190836 0x1da43c2819907da 0x214a0c7c84510ea)) (q (w 0xb6441184ff121e 0x17bc36387291302 0x13346e44229839e 0x1ba41268611035e) (w 0x1b4433387070e6a 0xee44c0826b160a 0x8c29380391046 0x3dc0cc880b10d2)))))) (q (q (q (q (q (w 0x1e1442f887511ba 0x63e0c788450ed2 0x66401182291289 0x241a114c2bf01ee) (w 0x1c0c5808bfb00ae 0x16142c385071236 0x25fc36286cb0ac6 0xee44c08b2d12ce)) (q (w 0x15e40588691046 0x63c43d822910e9 0x63e3b48785108a 0xb6441184ff04f5) (w 0x17bc36387291302 0x3dc0cc89451062 0xaac3fa4229857e 0x1d1c6af819d1966))) (q (q (w 0x208c26b8135011a 0x8c0b080391a12 0x63c3b4884510ea 0xaf417989068073) (w 0x208c02b83b9056e 0x111c22584510afe 0x202c434802315c6 0x23643a85270b06)) (q (w 0x241c45688c30829 0x141c225845116fe 0x6fc17980b10276 0x8c046819d0e8e) (w 0x21d45cf880b10d2 0x7ea046c85f0b06 0x1431f875513b2 0xadc15e861103d2)))) (q (q (q (w 0x26044b386d10d8a 0x24a09dc5830772 0x1eac1e1889108ce 0xc9468981aa8127) (w 0x67409d41ab8e8e 0x8c04988230356 0x1da443a880b10d2 0x21ec0c7808d095a)) (q (w 0xe63b488450072 0x30c2198a07018d 0x26e43a3408d9046 0x1b24308894f011a) (w 0x44441189810da2 0x21d423780a70afe 0x344c053408d8046 0x63c046819d0e8e))) (q (q (w 0xe443e8769108a 0x246c2998c5c8073 0x181c30689111132 0x2b1a046c2650c12) (w 0x1e142e3887b09b6 0xe43b4884504ca 0x29e2e380388127 0x26ea088c9391289)) (q (w 0x208c3a38d5f0776 0x24c10480230106 0x7ac3b488450072 0x18fa041c0930072) (w 0x2afa09dc2b7057a 0x4ec4c189670766 0x9945cf8afd1326 0x1ff409d418f8b06))))) (q (q (q (q (w 0x18440f48433037f 0x259c24386d10d8a 0x217c0d585830776 0x202c4348023031e) (w 0x7ac41185bf10fa 0x20c07c80f10412 0x21ec01c88450ed2 0xe60fa8093014e)) (q (w 0x11ac2ce8dcb0985 0x227c31a86d1096e 0x182430686111222 0x22140a4844b08a2) (w 0x80a041c58300f6 0x227c31a84150e42 0x27345cf86610cca 0x160c132833103c6))) (q (q (w 0x21f42c181108127 0xafc3b480f70046 0x29e01c85c910f6 0x1e1405380d311b5) (w 0x11c03840a787da 0x2c401f8c7080e3 0xeac2af88bd051e 0x256c1fe862b0ffa)) (q (w 0x4440f483eb0276 0xfb4405886904ca 0x19a438e84ff0b06 0x214c5bc87290bde) (w 0x21d401c876900e2 0x2fcc69640d38046 0x34c076895b0806 0xe42e4887b00e2)))) (q (q (q (w 0x170443e4071814e 0x7d401c8071014f 0x34e005821e80e3 0xb6a0c7c00b0b29) (w 0x2c1bc41ab8016 0x7ee005839683d7 0x4b2104c00b18d1 0x2c094412d8016)) (q (w 0x87e00583f48253 0xffa116c00b0e95 0x5c038400b8016 0x5e01c85d10072) (w 0x27245dd40398006 0x1642038c52703c6 0x4bc1f68b431bd2 0x2cc4159412f802e))) (q (q (w 0x353211cc3ed07fa 0x1b437582570bde 0x7c4008bdd17b6 0x217a036c2650376) (w 0x202c434806d0472 0x214c43a8823002e 0x34041a4406d825e 0x1b4470412f982e)) (q (w 0x1b63c285990072 0x1ca42f782bf0559 0x21ec3c28239926a 0x5a121c3ed108a) (w 0x90c125c87d117e 0x2ebc5e0406d80da 0x1f2121c2651002 0x35545ed89cd189e))))))) (q (q (q (q (q (q (w 0x90c07980fb03c6 0x10a442f81bb0272 0xbc4429887d0256 0x21d41f680130032) (w 0x1b401c8017065a 0x3442940198f0a 0x1e1401c800d835a 0x6443d8875002e)) (q (w 0x23c400b401980da 0xe62e380198032 0xfb401c823910f5 0x174412588450f0a) (w 0x24442940198032 0x1e412e80708073 0x253c38182d080db 0x1494062407d8c72))) (q (q (w 0x45a079cb050d96 0x5e00b80190272 0x272200cc1af0c85 0x45e07e825703be) (w 0x80a095c937120d 0x5a0a0c1df0282 0xbec23f41df853a 0x184434886d1133e)) (q (w 0x11fa11cc3b90c1a 0xbf4223899f12aa 0x36f41dc89fd1282 0x8e65a7807b0472) (w 0x2e7c04981d7037d 0x1ec132822f128a 0x2174041819d0b06 0x2d3c4328807000e)))) (q (q (q (w 0x20c2de88788107 0x20e2e2823910ee 0xfdc537811909b1 0x16cc16382930c86) (w 0x1d8c0d481e3025e 0x1c3b082f30a4e 0x1db405885070772 0x1d9c1dc80070ec2)) (q (w 0x16f404185c50ed6 0x20e00b802303be 0x1a8a049c5c5002d 0xfdc2af81330fc6) (w 0x99426d82930eee 0x20944108007103a 0x16c40d8759104e 0x207c3f98405104e))) (q (q (w 0x20944108007103a 0x20c0ef80930b7a 0x2c202dc0170046 0x149c27f8b790d6e) (w 0x24e14580168107 0x1e8c367855f0fc5 0xbb44678b570ef6 0x20fc3fd8265045e)) (q (w 0x211c4248007107a 0x11c0a941338b8a 0x5c02d8133008f 0x20c468413383be) (w 0x20f442188491076 0x8c09985cf000e 0x1d72099c01700b6 0x20c4234047808e))))) (q (q (q (q (w 0x1db4023875f0b86 0x4cc3b087670eba 0x5c003805b0046 0x24c00b805b0302) (w 0xa7c00b85cf00b6 0x1e9c0704023802e 0x18ea023c3ed122a 0x90420b405b865a)) (q (w 0x233c46c82d88107 0x18ec02380168127 0x5c14f8023065a 0x8c2e680168047) (w 0x9b42b18958802f 0x217c1d185d28047 0x21f443a84751b56 0x11e00b8823106a))) (q (q (w 0x1a2c4678c7b13fd 0x27ac21184550ca6 0x217c29383030cd6 0x99441188691016) (w 0x38600b88350246 0x194c283838d16fd 0x1104467818711ca 0x9942c180f70872)) (q (w 0x94402e83268267 0x6146d387990a96 0x4ce15f813280bb 0x1a3436c84e30fd5) (w 0x1d1c6af8a29136e 0x5c41a81231046 0x19c60f415389fe 0x1c74329868b036e)))) (q (q (q (w 0x19f453f8987058e 0xb744ff8453084a 0x54c1de836b05ca 0x48c13285830e8e) (w 0x5c41a88230266 0x384256880b10d2 0x20d46af8a5b09fe 0x131a0a9c0171046)) (q (w 0x8d41ee8d43072a 0x6062488b9306e6 0x37455886071ae9 0x6042448447191a) (w 0x342435a81231abe 0x1746db418190d6 0x7bc0c080a308ba 0x342424883b10d6a))) (q (q (w 0x4cc3c2886b01c2 0x208c42285c910f6 0x5c41a887510fa 0x2dea070c80b10d2) (w 0x28c389810502b6 0x28c1ad8cf88147 0x1e140a98d131a0e 0x21142e4887b0266)) (q (w 0x21a400b883510ea 0x38441188531016 0x11e43e80470ed2 0x172442f8dab1089) (w 0x28e00b88350746 0xc844c9869118a9 0x128c134860d0372 0x3dc03d831f028a)))))) (q (q (q (q (q (w 0x11a070c679057e 0x10ec6c6404783ea 0x4162c1844f086a 0x192407b808d1665) (w 0x202c0cc843d086e 0x23600b883510d2 0x2acc1b7836b1115 0x99434e4153888a)) (q (w 0x16242128b490e5e 0x123400b883510fa 0x202c04681528303 0x21ec2e4884510d2) (w 0x220a046c48d0a4e 0x69c05085650d62 0x232050c44f0612 0x172442280a10302))) (q (q (w 0x5c41a887d10f6 0xe8c42f801310a6 0x5c41a876910f6 0x166423a85d2811b) (w 0x11ac1c9890682a7 0x60660a87290bde 0xc320c2c59900b1 0xafc0c088fd0476)) (q (w 0x149c2c189ff01ee 0xd9c445418189fe 0x202c0c041a986d6 0x13fc24681a910d2) (w 0x69a0c0c87d0a4e 0x69e2c1830908aa 0x1cbc36c82790d39 0x114c2128b49003a)))) (q (q (q (w 0x13fc24681a70302 0x5c41a818510a6 0x61a00ec87d0b06 0x60642984ff0b06) (w 0x57c3498c730ab9 0x2dc464687130ede 0x27fc0efc363037f 0x1e1442288691016)) (q (w 0x8be3318a4083df 0x204c11e42399796 0xb2416385ef113e 0x2b9c18d87370e5e) (w 0x7bc1a7852d08aa 0x61442981810246 0x160c00b883510d2 0x11c046815310fa))) (q (q (w 0x15720f7c76910ea 0x6fc17582471b46 0x108421c83530f0a 0x7442f83c303de) (w 0x2343b48153108a 0x305200ec875008e 0x213c0d48a1104ae 0x12340d381bb0846)) (q (w 0x614429832b09fe 0x21a4405885f0a4e 0x21d42cc8017106a 0x30d20a9c87d0b06) (w 0x1922034c30f00d2 0x1e14434880b03be 0x1a0c22380691162 0x1d1c3008643180e))))) (q (q (q (q (w 0x1aac37f8c33048a 0x6ec19681d30c62 0xaf40828845035a 0x21f427f8719056e) (w 0x202c4348017106a 0x2a7c600870480d3 0x17fc397867b0db2 0x14b422a894315ce)) (q (w 0xadc15e8069069e 0x61442984ff0e32 0x160c00e8153095a 0x21a4023832d011a) (w 0x20d443e88750ed2 0x194c115401d802e 0x22e4164803d1b2a 0x2c0c2b381231b8a))) (q (q (w 0x113c434880b13e2 0x20d443d85c9108a 0x7041414047802e 0xfbc4b58d951326) (w 0x1cdc39885ef0d5a 0x21144058047089e 0x5c41a887b0b92 0xf436b8bf4808f)) (q (w 0x2c0c246812316fe 0x284434880b089e 0x1a643d85c9108a 0x12040b081990f09) (w 0x1a439a86cd10b6 0x21ec2e48845089e 0x1a6c1aa80471a06 0x214c05088691016)))) (q (q (q (w 0x172442288230026 0x11e00b883510f6 0x1a61db85e5123d 0xeac046cd091525) (w 0x1b343c2874710b6 0x2b8c39a8199033a 0x21d429385891692 0x11c2e48845089e)) (q (w 0x113c009885300d2 0x172405188451046 0x217c293801d0ed2 0x5c41a887b0746) (w 0x2f2a023c87d10ea 0x20d443e80698b56 0xec44bb40a1802e 0xef41688b210aaa))) (q (q (w 0x1c8c4a787290c72 0x28e24887250e06 0x378c07081b9181d 0x12ca070c0890342) (w 0x1ec401087550386 0x99409182c9051e 0x28452080a301c2 0x21d443e88351016)) (q (w 0x19a400b882310be 0x230439485ef0c22 0x18ac391894f0e3a 0x2512050c8530cf2) (w 0x284051cb1901f2 0xd5444987290bde 0x202c323861f0d36 0x208c38e838d10d2)))))))) (q (q (q (q (q (q (q (w 0x5c41a887510fa 0x365420581448143 0x30c03b8067018e 0x5c41188351016) (w 0x1c8c4a787290c22 0x7e40c381a080cf 0x1ca42f780a300ce 0x1c9c36688671126)) (q (w 0x202c323861f06aa 0x168438e838d10d2 0x1da443e8583003a 0x13fc4118017106a) (w 0x1da4050804710ea 0x168439386cd10ce 0x7443e80470b06 0x5c41a882310ea))) (q (q (w 0x1414034855480cf 0x21f44118875076a 0x372034c017106a 0x21f441a83b10246) (w 0x17846b1864280ef 0x371c602830505c6 0x1a44b58077151e 0x19a4434880b18f2)) (q (w 0x1c7446088930e52 0x1c943818723129e 0x20d443e85830b42 0x21d41da8505002e) (w 0x442034c8531046 0x1ac12f864d0fda 0x1c14590833d044e 0xb846928c79145a)))) (q (q (q (w 0x19c28283b500d2 0x23043b4885f1016 0x1c8c36d894f0e3a 0x168439387250e06) (w 0x7443e80470b06 0x2a22033c82310ea 0x99409182c9045e 0x20d40e586b5007e)) (q (w 0x21f4297885f002e 0x77432f406990ea 0x1ae12b81230592 0x1a6c3158d0900d2) (w 0x21a440584551696 0x208c43a887d106a 0x296a034c853002e 0xb2411f83af09ba))) (q (q (w 0x48c18d859d16fe 0x202c03b871d0dfa 0x160c43a883510d2 0x1de00b882310fa) (w 0x17bc1de83b901c1 0x187c39b89250c22 0xd54297833504ae 0x296c483869b0c8e)) (q (w 0x202c034807700f6 0x21d443e883510d2 0x214c00b882310be 0x2dfc297823880d3) (w 0xaf415b84551696 0xaf415b806880ef 0x743b482bf0f0a 0x28e2034c067008e))))) (q (q (q (q (w 0x1c94460838d0e06 0x1a427f89090e3a 0x7441a88691016 0x208c43e858310ea) (w 0x19c15e82b7002e 0xfc2af4069808e 0x7a41478035183e 0xec44af82650246)) (q (w 0x166400b883510d2 0xaf415b887d0b06 0x217c24882bf0f0a 0xd8c15b886902fe) (w 0x1ca42f786690e3a 0x21f42c185050b3a 0x5c41a882310ea 0xd6023801d0ed2))) (q (q (w 0x31e459087050f25 0xd442982e1145a 0x23044a786db0e06 0x167438e87230e4a) (w 0x21a40348505076a 0x21f42c18875003a 0xaf415b87691046 0x6fa01ac04700ce)) (q (w 0x34cc0768845048e 0x160c00b88350222 0x1c743b481810f0a 0x166402c88531212) (w 0x1c641e1887d0b06 0x19e2cc805910a6 0xaf403b8bc30235 0x242438e88c100ce)))) (q (q (q (w 0x21a4405805910a6 0x166400b88350ed2 0x21d400e887d0b06 0x2112033c85f008e) (w 0x6043c28d33037e 0x21f43b48017106a 0x11c2cc805910ea 0x1c741b180698786)) (q (w 0x160c43a85050b3a 0x1c64023801d10fa 0x166402c885310ea 0x31344c940a1808e) (w 0x85462480f90ad2 0x6ec0c986d50932 0x214c05082b700d2 0x1da4434880b00b2))) (q (q (w 0x217c2cc8017106a 0x1ca42f7889f06c6 0x1c0c39186db0e3a 0x19c282859d0e4a) (w 0x21f42c18875006a 0x34c201ac01d008e 0x20d438e88930246 0x2fb409d4067802e)) (q (w 0xc6c69882c90d56 0x114c2c182650246 0x2de42d0806987ce 0x743b4886900ce) (w 0x21f4023858310ea 0xd600b8835006a 0x168438e812313d5 0x208c18185270b06)))))) (q (q (q (q (q (w 0x2c2033c017106a 0x2e7c03b8bd9076a 0xadc22a84530b06 0x202c411866b00ce) (w 0x1da400b883510d2 0x142c01482ce80cf 0x123452887011652 0x21a402c885309fe)) (q (w 0x115419685830b32 0x1c8c46086db1832 0x1de00b88350e3a 0x2de4050c05910a5) (w 0x19c2cc80770147 0x21f400e8047006a 0x227c051407790ea 0x19c03b8b490e5e))) (q (q (w 0x7400b8835006a 0x21d443e80470b32 0xd62db887a803b 0x1d545724047803a) (w 0x359c1aa80f11b2a 0xee423c8a95178a 0x21a440580678246 0x5c41a882310ea)) (q (w 0x28e2e0884480ef 0x2f45e2407780ee 0x10ec05140b188f2 0xdfa03bc077017b) (w 0x2f8c381860f0492 0x196432d88991126 0x48c4a288e50ca6 0x2d0444a89a0818f)))) (q (q (q (w 0x4fc26240e1860a 0x3846ca8355152a 0x31c076840305be 0x21a440583b90246) (w 0x20d43b4882310ea 0x31e00e80a3002e 0x3654402860f143d 0x342443586b5007e)) (q (w 0x1ec09184c506aa 0xbfc1d78a3e81c3 0x214c3c280e113fe 0x31c03d8719063e) (w 0x16a443a88691016 0x9940238823003a 0x5c41a87690246 0x11c00e8077017a))) (q (q (w 0x99465840778ed2 0x22400240bd8246 0x2f4333860f0162 0x10ec23c844d06aa) (w 0x28c15e82b70246 0x16a441a88691016 0x5c3b48823003a 0x21ca002c04700ee)) (q (w 0x244430786b10042 0x2f4044c6610cce 0xaf409182650876 0x1dc00280a30163) (w 0x16a441a88691016 0x1da400b8823003a 0x10d40514005808e 0x1600e8047000a))))) (q (q (q (q (w 0x16d454285251b91 0x1bfc2c08587051e 0x20c4088819d0cc2 0xee409182651aae) (w 0x62c1bd871280ef 0x100c45d85b50a82 0x38607680c79362 0x111c43a82290f0a)) (q (w 0x20c425080768237 0x20d443484470236 0x20a03bc01710ea 0x18945c38be3082a) (w 0x11fc36386c5113e 0x21a442283b900ee 0x208c00e85a910ea 0x994002885f008e))) (q (q (w 0x1de00b88350ed2 0x20c408886ab15f5 0x170403b40838246 0x1546654077803a) (w 0x34c2da89950a82 0x7b40318237031e 0xa0440281450366 0x1d1c070812304ca)) (q (w 0x199c488860f0866 0x21a442280bd0cc2 0x7441185a910ea 0x5c41a87690246) (w 0x11c15f8785057a 0x15600e85c1088e 0xaf436886690179 0x38461580a281c3)))) (q (q (q (w 0x16a443a886900aa 0x1442f8823003a 0x1dc00b88350ed2 0x2f340334005808e) (w 0x15622684490876 0x44450f86b10821 0x36e434640678246 0x4fc1aa833b0a0a)) (q (w 0x202c02b80671b2a 0x20d46e2830310d2 0x15e41183b9002e 0x199c44f86b11bd9) (w 0x2f45ec80678cc2 0x15402b82b7057a 0x21a44058449089a 0xc0c47181e70246))) (q (q (w 0x1564118017106a 0x15402bc0a30039 0x742d48047000a 0x287a02ac76910ea) (w 0xee46e9833b027e 0x1a4405181230606 0x15405f86af0d62 0x11c00e85a910d2)) (q (w 0x1da400b88350246 0x164118875000a 0x2f540ec804b051d 0x99421d84770c92) (w 0xa3c3788bca808f 0x169438c87290cd2 0x15627f812304ca 0xb3c2da8525123d))))))) (q (q (q (q (q (q (w 0x1c0c2ce80290b02 0x199444f89a50f82 0x15415e80bd0cc2 0x13fc09185a9008e) (w 0x11e2268449088e 0xb2c2aa88cb1825 0xa3c5e5824113c6 0x192433986f303b2)) (q (w 0x10ec23b86470c82 0x112427f812304ca 0x2640654055889a 0x1b341478cb303b6) (w 0x1c9c1e181b30cd2 0x169438c89690e52 0x5c41a812304ca 0x19c05e407789fe))) (q (q (w 0x1546f78077057a 0x16a4434880b008e 0x13fc091885f065a 0x330a023c017106a) (w 0x1165ea80450096 0x1d1c26080b30e25 0x2f433386cd1966 0x21d42d48869057a)) (q (w 0x15600b88351362 0xa3a023c04710e9 0x114025847d03b2 0x10d4132864917aa) (w 0x90422140458876 0x227c5f18b870097 0x1c2437f86fd0bde 0x13fc1c1804480cf)))) (q (q (q (w 0x19c091832d1016 0x21a400b88350b52 0x227c0258bca808b 0x1acc35586690bde) (w 0x21a402289890826 0x5c41a81230b52 0x169446c8076808b 0x11c022805509fe)) (q (w 0x214c27f80930f0a 0x21ec42f887500b2 0x743b4805704ca 0x20d442f83a3000a) (w 0x36541a04045802e 0x113423c847706aa 0x371421d84350246 0x12e15b8bfa808f))) (q (q (w 0x11f42b285550562 0x183c3588143081e 0x13fc0918067143e 0x154c023843b086a) (w 0xd54294888a808f 0x3c46ca84d51022 0x10d421d8dc5008e 0x214c051848d09fe)) (q (w 0x21d4434880b00b2 0xd42cc832d0b52 0x1400b8835008a 0x842023c769003a) (w 0x17d433c807f05ce 0x32ec3894055978a 0x18c3a3805506c6 0x183c36681451966))))) (q (q (q (q (w 0xcb4434880b143e 0x5c41a812304ca 0x67412f8a2480ab 0x79c20b897f0b0e) (w 0x7641478bcb017a 0x1fb42f088110c9a 0x15407c80f11b2a 0x994434880b0892)) (q (w 0x48c34c848d09fe 0x5c41a85531b8a 0x1562cc805910a6 0x2d8c330821d1771) (w 0x1b3405e814517e2 0x287c041860f0d62 0x228a02bc4ff0246 0x1de1df819d160e))) (q (q (w 0x29c42c283e7092d 0x193403b81a51022 0x3e46ca87ed0d02 0x26c402a806700ae) (w 0xcb42d488691016 0x1a6424684ff04ca 0x214c2a98dc50246 0x8a43c2859900b2)) (q (w 0x28c00b8835006a 0x74002804510ea 0x912002c0470ed2 0x1200ec6310dfe) (w 0x13d457840458b8e 0x358c0db8021095e 0x227c2c18265051e 0x17bc39a8d9715ce)))) (q (q (q (w 0x1aac35886690c22 0x202c22780bf0d66 0x11443d876910d2 0x11600b883510be) (w 0x11e42285d10009 0x12022c87d008a 0x2be2022c0450b7e 0x22202ac4330c16)) (q (w 0x307c147898707ce 0x1b141b48ca3036e 0x37438e86070ca6 0x9942568cb90782) (w 0xb1c164844f0b06 0xf040c140578e36 0x29cc29b8ae703b6 0xc1433487351312))) (q (q (w 0x1bec35986b1007e 0x18fc322872d1326 0xb4c38e8653036e 0xb1c02b80f901e2) (w 0x160c227871b0592 0x2b1c13284ad0a9a 0x208c00288691016 0x20d41d1887b0ed2)) (q (w 0x48c0238045002e 0xfe00b88350ed2 0x21f448883eb04ed 0x322c01a86090c0e) (w 0x20d413280f71b82 0x1fbc4834035802e 0x50c59588a7057a 0x113c2c181231ace)))))) (q (q (q (q (q (w 0x11638d82c70592 0x6743a383d90119 0x116434880b008a 0x16fc43e809110a6) (w 0x20d400285c710f6 0x369202bc769002e 0x2bc42f086670d62 0x1c7432981b70c86)) (q (w 0x99407c80f104ee 0xb1c164844f0b06 0x16fc43e80570e36 0x5c41a88691016) (w 0x171c43d885f0ed2 0x214c01a8785000a 0x1401f87690122 0xd434c8852806b))) (q (q (w 0x48c01f80050122 0x217c00b88350ed2 0x1143c24035808e 0x1404888531b82) (w 0x1163b48017106a 0x134a023c19d00c9 0x3c42f080470ede 0x6dc321804501da)) (q (w 0x1c7430386530042 0x1c6c16482c71a66 0x202c2df887d0b06 0x3394091826510d2) (w 0x37043c28005065a 0x20d43b483a310f6 0x2112010c1f5002e 0xd401080458ba2)))) (q (q (q (w 0x34a002c03f000a 0x158429e853f0156 0x62c50e815d0a46 0xcb4672876f0312) (w 0xc5c03040218122 0xfe0018004806b 0x249c13e83e909e5 0x224c46088b7081e)) (q (w 0x1b4436286690bde 0x113c25d8485060a 0x20d4434880b10fa 0x16dc41183b9002e) (w 0x11e43a887b007e 0x15e4a583a1199d 0x18145f88d631811 0x6e45a288931182))) (q (q (w 0x1662278265036a 0x1f6c12d836b16fd 0x14243968073040a 0xa346988d6310ce) (w 0x18d434887030d9a 0x196c44c88931182 0x16414186530cb2 0x186227826505fe)) (q (w 0x1acc2f780590505 0x16622780610826 0x82464381f11875 0x5cc3c28cf31996) (w 0x1bf416888670e8e 0x3b4317868b0d8a 0x1cb40398c7e80c3 0x196434887030a12))))) (q (q (q (q (w 0x2fc46b184f312d2 0x224c460828d1a62 0xbfc18280611132 0x9946f5885f05fa) (w 0x20d40028059089e 0x1864058869002e 0x1abc348898f1341 0x3b422780610826)) (q (w 0x5c41a882300b2 0x194a02cc80b10d2 0x214c1038d4b01ba 0x217c43a844f00b2) (w 0x5c41a82651bd6 0xfc02388e11046 0xefc12e8b74808f 0x310c01a87471a3e))) (q (q (w 0x321c080880d063a 0x2f7a01acbc70252 0x20d403180951462 0x1664298017000a) (w 0xa3c42f81db006a 0x196444c8703139a 0x141328d4b0ca6 0x11c009885310ea)) (q (w 0x271a023c03f10f6 0x11a030c26503c6 0x30aa023c87b0b8e 0x19621f89351142) (w 0x227c4498afb0b41 0x19e61586c70d8a 0x1de49888cb1b8d 0x296c50681fd12d9)))) (q (q (q (w 0x1dc5bf852d05fe 0x19f40338b5b0876 0x1fe1dc844f0b06 0x1bfc05a82d10e8d) (w 0x65435a86310d1a 0x4040a5810d039e 0x21d4411800501da 0x66c079809a8107)) (q (w 0x2361dc807904ba 0x58c2be8d3b172d 0x64468d83f101ce 0xddc2b88c870d6a) (w 0x1d1c2238083000a 0x12443c2843f011a 0x208c23a871910a6 0x10fc033809190ea))) (q (q (w 0x9946f5885f0f0a 0x5c41a88751046 0x25608580c68127 0x6cc0fb8b730951) (w 0x1abc2f7870312d2 0xf944c3840f0d66 0x111c4fd82f50802 0x21d41dc810b012a)) (q (w 0x9946f5885f0922 0x5c41a8823000a 0x1fc43e871910a6 0x5c41a88751046) (w 0x1ad204cc80b10d2 0x20404dc08b0d52 0x10fc0a6808d0e8e 0x124404c87850126))))))))) (q (q (q (q (q (q (q (w 0x217c43a871910a6 0x208c00282651bd6 0x182046c017106a 0x5c41a885f0606) (w 0x11c046803e80c3 0x21e0098086811b 0x232049c7190141 0xfc0238875010e)) (q (w 0x2362278ac6810f 0x1b142cf836903c9 0xcc204cc71d0ca6 0xe2c1be899b0876) (w 0x224c06a87b30826 0x19f416482c70132 0x28656382650b06 0x37ac046854d1016))) (q (q (w 0x5c41a882304ca 0x24446a580388167 0x217c05989cd0cc2 0x5c04688348073) (w 0xe425680a0811b 0x153400b88351016 0x11c01f8087011a 0x11fc4b1893a8073)) (q (w 0x1f442940478772 0x436886c90d96 0x20d422788231322 0x1244264407d802e) (w 0x7cc2a584c7040e 0x15c1bb89491a36 0x21f46d5885f08ea 0x1d1c4118875106a)))) (q (q (q (w 0xfc08c878500fa 0x5c43e80050072 0x343c47d408790ea 0x17541a1867b09fa) (w 0xce00d803305f2 0x23628b8519015d 0x1a341b782af0a21 0x223c3ed88fb0442)) (q (w 0x2342d38b9705be 0x1e400088530066 0x49c092880b0e8e 0x62c411803f025e) (w 0xe4085818902a2 0x21ec00b8005106a 0x2ce4a482088143 0x18e415788ab0409))) (q (q (w 0x219c36886c70cd2 0x1d1c050807904ba 0x49c09288691016 0x6240a8803f1046) (w 0x1441a80390216 0x42c05980a1802e 0xe408c8475010e 0x21f443a8017000a)) (q (w 0x20404581aa810f 0x28403e87848117 0xff41f8808b0e8e 0x1443e8087029a) (w 0x21ec2db803f10ea 0xc0c0f1802280fb 0x171c03e402384ca 0x76c01a407d90f6))))) (q (q (q (q (w 0x214c002825d12fa 0xf3c0e340358026 0x34468d8195031a 0x217c01a8747016a) (w 0xd600988531002 0x40408686b511c2 0x46443a8059029e 0x18d4329891b0072)) (q (w 0x214c6a586590e06 0xfc43d807d0026 0x16643d85c7000a 0x221c06c82af0e5d) (w 0xd545bf89070c32 0x1f42828c5e80fb 0x2d6c03c825d14b6 0x296a043c3b9089e))) (q (q (w 0x187403e85d900e6 0x121442d819f0876 0x113c1dc8127024a 0x227c21d85a08117) (w 0x21c04586c702b2 0x4bc0328b5b00ee 0x21e1dc844f0b06 0x940ee85870345)) (q (w 0x17bc44f8203040a 0x1a5434686690c72 0x994226840b19a6 0x97403c8127024a) (w 0x149424880c4804b 0x11c58286cb10be 0xee421f819b15ee 0x22e12e882300f2)))) (q (q (q (w 0xc0c502868b19a5 0x35c3a7818a8143 0x42c04a89fb05ea 0x217c05ec491000a) (w 0x9404587850142 0x21a440580c307c2 0x214c41184750b32 0x5c41a88750e32)) (q (w 0x1ad40b18d3a804b 0x25a40d989d5094e 0xf342a482a71572 0x21d438c885310be) (w 0x22c04d80908117 0x140b4843f0106 0x111c43a871910a6 0x65405a80ff016a))) (q (q (w 0x21d4223840b0322 0x464012874704ea 0x1032041c017106a 0x159428285e3058a) (w 0x224c2d085a501f6 0x1b1c362889f039e 0xee45ad843f1856 0x42c55880148117)) (q (w 0x1d1c041808b0f0a 0x464434880b004a 0x214c4118127024a 0x20d400288750e32) (w 0x21d4043887d002e 0xfc09c88691016 0x208c02c80050072 0x2c8a012c017106a)))))) (q (q (q (q (q (w 0xeec03c8303140a 0x1be439785368107 0x102416a86490d3a 0x358c1b2408785fe) (w 0x23040f482530b3e 0x1a3434585ef113e 0x994043833b0d2a 0x2a6c03e408b8b06)) (q (w 0x196412c82550d22 0x1e40458d4b17be 0x20c1dd8b5b1c1a 0xdf44b6407d889e) (w 0x30a44ac81b90592 0xe0429e869b0542 0x153413288691016 0x160c00b8835089e))) (q (q (w 0x10ec03e408b90be 0x21f42a688691016 0x1f600b88351046 0xeec03e896510b5) (w 0x160c00b88351046 0x230429b407d90fa 0x19246a586f90ca6 0x21e13282ff010e)) (q (w 0x34ec05a815f0319 0x22c2878233068e 0x21c23a811900ae 0x21a42a6844f0b06) (w 0x20d4411887d1016 0x217c2658491002e 0x167c286804080af 0x7a434887291ac6)))) (q (q (q (w 0x194c32c85ef1182 0x21c02b88531a96 0x153441188691016 0x160c00b8835089e) (w 0xb1c04c404190fa 0x9945028023173e 0x102011c583089e 0x10ec21f87851a12)) (q (w 0x8c03e8747086a 0x20d4411854d10fa 0x358c4554023802e 0x19a42f788c112d2) (w 0x8c2d087290e3a 0x202c43e844f0b06 0x20d4093812510d2 0xfc01285bf002e))) (q (q (w 0x21d2011c0590072 0x1642cc803f0126 0x8442f40258046 0x4c0858853003e) (w 0x1664002843f0f0a 0x25a46b181a2803f 0x19a42f788c103d2 0x7c2d087290e3a)) (q (w 0x20d4434844f0b06 0x20d40928ac7002e 0x1640118025002e 0x192200fc03f0072) (w 0x349c21e8437152a 0x894106402382ea 0x1abc45a8703058e 0x8c3c2810b1a7e))))) (q (q (q (q (w 0x113c00f88691016 0x21d4001812f0772 0x5c41a8823000a 0x3ec106402390fa) (w 0x89460481a30502 0x181438182c717e2 0x22cc33485ef1126 0x113c36886c50d96)) (q (w 0x8c433402584ca 0x7c434880b004a 0x4bc1dc8017106a 0x14001887d10ea) (w 0x166c08240239046 0x8c2cc85d2804b 0xe34362402388ea 0x10f421b84850c92))) (q (q (w 0xee422781751a4e 0x33cc01987468073 0x1d1a019c8531016 0x208c67980330002) (w 0xce002810b0316 0x234020c8bb0b4d 0x62c3a3800110a6 0x49c43d80330216)) (q (w 0xe43c28023024a 0x202c4348875025e 0x208c002801f0006 0x15e43e8017106a) (w 0x1ad402b80810165 0x1e140858d090066 0x7c434880b0072 0x21f443a812f08ea)))) (q (q (q (w 0x49408c88230006 0x20d40028023024e 0x13c2019c87b002e 0x8044ce82e30512) (w 0x68c2f08073156a 0x358c11286450c86 0x18e4460894f0e06 0x1b1436486cb0cd2)) (q (w 0xee422788670da2 0xe60938125025e 0x166c012852d1be9 0xe401982b7057a) (w 0x202c43a83b90046 0x21f4411801f10d2 0x140018017106a 0x2a019c5c70047))) (q (q (w 0x2ac38980a9190e 0x202c5bf838108e6 0xe60c5887d10d2 0xbfc1d68027066d) (w 0x241c03981b90502 0x77452985ef129e 0x256409287370e62 0x10ec01c867d110e)) (q (w 0x113c434880b086a 0xaf415b858304ca 0xafc3c2810b0ede 0x21f423a8823000a) (w 0x14da01cc017106a 0x1b24460894f1536 0x1e41dd885b0d8a 0x2b8a02bc44f0bd6))))))) (q (q (q (q (q (q (w 0x15c0cf8a951336 0x191432186fb0c42 0x21a42f5867d0592 0x21f42c1844f1046) (w 0x216c14d853680af 0x16622783bb0106 0x294040894901a5 0x6c1a380590e8e)) (q (w 0x191432186fb0bc2 0x208c23a88691016 0x305a02cc87d106a 0x2a039cd970cc6) (w 0x1641c084730156 0x34240c5818902ba 0x6c085876f08ea 0x202c43486430bc2))) (q (q (w 0x464092812700e6 0xaf43c2803900ae 0x21ec2c182bf056e 0xc011854d0066) (w 0x21f400f80050272 0x2382005c017106a 0x4c2011c00b0b52 0x182019cc7519e6)) (q (w 0x8c15f8785012a 0x1401f8823003e 0x81201cc4470016 0x1a5431c820305ee) (w 0x15e03c825d19a6 0x102c02b80330e8d 0x21a42238039024a 0x1e1400b88351046)))) (q (q (q (w 0x21d400f8023057e 0x214a019c005007e 0x1d1c1f08001017a 0x11d404a89fb070e) (w 0x1e142cc800b1046 0x21d400f8023057e 0x217c000c005007e 0xfc41a88230bd6)) (q (w 0x4201cc033002e 0x442f8a050dfa 0x8c15e82b71016 0xee400b8835003e) (w 0xcc43a8823007e 0x80c0ee81a28003 0x4603c825d040a 0x443a383870029))) (q (q (w 0x30ac36886690c72 0xe408c81250002 0xadc00588690066 0x7c01182bf0f0a) (w 0x208c01f8017106a 0x2c2df800510ea 0x2b240e986fe8003 0xefc12e801310a6)) (q (w 0xfc00087470017 0x541ac879c8023 0x26e46434015812e 0x1e1400880150296) (w 0x113c43e88e1057e 0x1400b8835088e 0x4643a8001003e 0x64c2ac8437164d))))) (q (q (q (q (w 0x5612e83bf0f22 0x196440686350069 0x4a45e08c870202 0x99400f817b178e) (w 0x1e144e087090dd6 0x4c4298869025a 0x5c43d88350006 0xa8a011c0050002)) (q (w 0x6c643893d006a 0x305c53986430bc2 0x196c44c863518a6 0x5c45e086530cb2) (w 0x25c375826502da 0x1b7c38480150e8e 0xaec00189c10da2 0x4c429801f056a))) (q (q (w 0x4443d812d0f0a 0x21a443a8017106a 0x6e00080051016 0x2032019c14b0251) (w 0x24f4080810d1466 0x6c24183ab0066 0x543a380970046 0x1b7c36880111016)) (q (w 0x21d443489c10e12 0xc00988530576 0x4b43c282b5106a 0x7c00b8001000a) (w 0x864643401191c2 0x1c4c49e80bb078a 0x86c005876f0e8e 0x21d400080030216)))) (q (q (q (w 0x4415f8785000a 0x21ec2e38003803e 0x12452c89cc8017 0x1cdc0ed8ba28023) (w 0x4442f85370182 0x461c082650a9a 0x53c66f815b0749 0x1dbc38980110232)) (q (w 0x4c085821b10a6 0xc000887d000a 0x160c22782bf0f0a 0xfc03986450df6) (w 0xaf400b883510fa 0x7c00582b710d2 0x1342000c0030b7e 0x59406940038202))) (q (q (w 0x6540c887130172 0x298411a400b9a2a 0xbd469d8c8d1b6e 0x18fc22a8d628023) (w 0x2d1c24786850c92 0x33fc00883fb07ca 0x24c42d085050872 0x23040f487290b3e)) (q (w 0x299c32985ef1236 0x202c0768003128a 0xafc2c1826510d2 0x21ec01f81ad10a6) (w 0x20d441188750b92 0x140008845002e 0xc40178d908007 0x1484005809d0f6e)))))) (q (q (q (q (q (w 0x3a41ce87128017 0x84c0a781910862 0x32340a785c90016 0x44201400b9562) (w 0x214c001800b14ce 0x21ec0028169035a 0xfc00088450b92 0x8b4447400390ea)) (q (w 0xff4055818b1a12 0x1e146c7810b1676 0x442280050006 0x442285c110fa) (w 0x6b42b888528007 0x363a005c005007e 0x43400587851842 0x21142e4887b000a))) (q (q (w 0x21d40028c870002 0x402240038006 0x12001c0030017 0x21d4001803f001a) (w 0x34686887a801b 0x21ea006c7850002 0x321c66a40118b92 0xd4c0af81890212)) (q (w 0x442280030912 0x86c0014013800a 0x21140098c8d000a 0x6005800d0002) (w 0xe15f843f12cd 0x1613e8bab0501 0x1dda005c12307c5 0x1e0c3bf87891b56)))) (q (q (q (w 0xf40918758801b 0x19440b40139b56 0x5641988390ef2 0x218c43c8047104d) (w 0x3415f843f0fce 0x40038017002a 0x205c1dc80028037 0x113c2c188330ef2)) (q (w 0xe41c8837002a 0x113c00d8d2310ed 0x5c0018001000e 0x1db46e0887e802b) (w 0x5c001800d002a 0x121200ac001000e 0x36ac1dc839b005a 0x400b81b1089e))) (q (q (w 0x288407b81c88037 0x1c00d885d0ece 0x400b81b1089e 0x6646d78d788037) (w 0x5c0d8800d0036 0x2cca00dc001000e 0x1d640cc80130c0e 0x6c003881d1042)) (q (w 0x1c00b81b1001a 0x35ac14e40138002 0x218c3b688270037 0x5c0d880070026) (w 0x6c41e40138002 0x6c400983751032 0x4e0008007002e 0x1de43ad81990005))))) (q (q (q (q (w 0x5600980148007 0x1d9c3ac8dab0ed9 0x3400a81991af2 0x400380170006) (w 0x4cc08840038026 0x211c2c182bf01ee 0x1fec41f88290ef6 0xdd442188191092)) (q (w 0x400b80130006 0xc14f80008007 0x362de80008007 0x5c1b640038006) (w 0x22644e6829c8027 0x218c0918b330c0e 0x562278d4f000e 0x23043688d8b0199))) (q (q (w 0x227430386110482 0x2ccc15a82bb155e 0xb3407b88b90246 0x8e1f18000803f) (w 0x332016c29f0ec5 0x1b1416482c718a2 0xbe3dc8ce90ca6 0xa3c07d8c2f1b25)) (q (w 0x1ea4640802f0d8a 0xb340168d4f0f72 0x8c47781e304ca 0x7c00080150002) (w 0x18ec0098001002a 0x1200ac003065a 0xb1c53989bd0346 0x33a43d486530592)))) (q (q (w 0x23bc13281e30f72 0x18ec0168d4f089e 0xcb400a819907c6 0x400982cd0006) (w 0x5614f875e800b 0x1e22002c00d0009 0x1c3bf8d030b7a 0x7e3668178801b)) (w 0xa7c3a6800d0539 0x5c00287790f06 0x58002 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2031669),(1,1080987069294280757),(2,1080987066341007413),(3,2040039),(5,136896043474967),(8,16644841596),(9,704565),(10,136904499298328),(11,1761333),(12,122115601665567493672255532),(13,1121452937903153177),(14,125732897434902148344569897),(15,4783890982107249723835621691580297056484589593),(16,76171477306276715223556244),(18,11602063196714194164020444661372512812633290014761),(21,7674764363555627212942),(27,1067479019929772084),(29,21104030014093391959346481738845511724),(32,16980476052),(33,1031422182813761588),(34,16644972640),(37,20771479621278345034845632212507205676),(41,136354811420724),(42,3579091728798478155793),(45,16107774064),(46,5152326320672602221560675291504840),(47,15385156583353502965820),(51,2535581004225256826855147868487702),(52,21104029996760115567810411951781486617),(53,38387564128778437565685785),(54,38387564200849227487977489),(55,1135043461647171711),(56,314470925933356871581981548552),(57,38388006895679899852726313),(59,37783433377461888755277865),(63,1416267480067650654785838030910396815718555670),(68,3467910173715340959178941938939006758993207318),(79,7379382251952721133609),(81,17114792032),(83,16644841598),(86,584370570249367320785822285956),(88,11510719334851611015503951448067665693275740086297),(91,72543592894128931734618247),(105,12483674284),(106,15237582622516415488022),(109,1062177338641738441851440119827),(110,124830151204862002740256790),(111,426024),(112,874023753510959782718524006425),(113,72544109497576520995094580),(114,122055925325966),(117,986406527840714899),(126,13577312601638340780073),(129,9408839363030676545588),(131,10000425012),(135,97867072053300),(137,10537312308),(138,10000310324),(139,4169428075403597389832),(142,3468379716619109343251),(143,6003840850637946191236890502553621),(149,3991987215781190081523141863065974379204935721),(158,34714588987925342034605839717266166789459553697796),(160,945894399795930544750801002504),(170,8412152194057900466201),(172,58654761489548242540906641309271867445),(187,2574904578716223888894788862364394205348266793294178197510),(188,3925312291963820732886496538083335138504343577),(191,68627642574071256218776735125933989913),(212,34156213174253781957451853),(215,210015244632123),(216,16711860310),(222,32644723813277031559536645),(226,732948758531360015135107252228),(230,125905692565556),(232,125905155432500),(233,15385147569556372758569),(234,1026915284114505769),(235,11363433067675876794373),(245,109411407282228),(253,1148513574035103796),(255,15237519568273341603919),(259,9150666052578913615913),(261,262473514794756239832709087236),(263,64685205879547490307547278),(266,1387137824704372755),(267,14056981996249889415216),(271,127008492937348),(291,13758963860),(295,93695662009124756369096708),(307,31132533264378840922398740),(309,71282427402458384919758657875681157140),(311,767592647460862372931030122518),(312,12013690932),(314,140201625305233),(322,1927609367239819324),(323,97867541938228),(330,1253428),(332,8892312542606517215368),(334,2039848),(336,9150657044827888492583),(340,16711139424),(353,38387305766268417840873500),(358,67),(360,7464738912279247193402483138699281),(363,229262267744309),(372,1459221259950268420),(375,9187509983531801944105),(389,16711024712),(391,12027736546106405347334),(392,252565762797351157964002607108),(394,14429691956),(397,4686022485557973000214),(415,118208037281844),(419,9798992004),(421,118210654609460),(424,1204276),(426,15053020595190753755202),(430,16711139430),(432,9150670555079096615127),(436,114860939934234693262360653),(438,1753174),(440,129661279064764051601522700),(442,15033171992),(450,13577312605488510918735),(460,4612172460519565484064),(463,1062975421308510260),(467,1794196),(485,125909048418501),(486,9150666052579047833641),(490,140202162569366),(495,1035949974515941526),(497,16710942744),(505,123709756727431),(520,1540298698364862486),(522,1711436584052023349),(533,15495837029652341907482),(534,846789374361613980964590247961),(555,2150173131189928839054456693186604),(564,12987016787980898770969),(585,8191322758109539221636),(589,10920936384940078211079),(590,11007057972),(597,1031444175865364628),(600,2039860),(604,2292184663154700393794776561139737),(610,3579060206902842671112),(615,31243031957005462884253126987209399862195376168985),(623,8855468597903289892998),(635,4612194981816908029993),(636,1466516),(644,539068416266718458408634578121970246172713),(654,1135039063399366828),(655,136902620463176),(656,1135039063399170220),(681,4612194981816908029997),(709,12618969110135473250311),(712,125908712833230),(715,136353871487108),(721,38388006895683750760792096),(746,1751936540138848260),(749,10920936402532599889945),(752,1823994134176776196),(753,1842008532686258180),(755,24181209932196912868540424),(759,3547445),(761,10920801280799883427865),(766,3547409),(770,1860038328989302806),(775,3514649),(776,3547417),(779,3318043),(786,15385147558008279416877),(793,3579078225696647258134),(794,3481897),(796,3547433),(797,16107044936),(799,1783483730447679532),(801,1819512527466643500),(802,1842030525603495980),(804,14942340130748496445506),(808,16644972668),(814,12618036865012607426579),(820,3547447),(823,1819512526996881452),(835,3318087),(836,314470926228392185669124931588),(840,3481929),(844,3800484171886341857302),(845,14610298737421724516418),(854,3449175),(870,3514721),(878,3481957),(883,3481959),(897,3481969),(908,4612194980714644938793),(917,15237582613719651172374),(918,119998505593084561550655492),(935,138554573168781),(951,14698127508),(976,14942159953224739758086),(978,1080994217998917780),(985,1540284404982276118),(992,15385147566807594008612),(999,13577312604388260651025),(1008,114358941220999),(1009,125908510998661),(1012,38388006967746293205286953),(1018,29319845686892426971840520),(1022,1787965337627713540),(1024,13208440776058035019817),(1026,10330568534579856220180),(1030,136349240836228),(1032,123314603042287727034376258),(1059,138555176222816),(1063,115154353777909426801123369),(1069,12987079838376689066064),(1075,106390158108042179981795401),(1079,279807395833728110513388732462),(1096,136354408882380),(1097,3383639),(1100,3383607),(1103,3416445),(1107,37783433323428041827393568),(1117,2056340),(1120,3383679),(1123,144295842390971137499199812168315419279364),(1125,3121521),(1126,37783433377478385121067088),(1127,11363757328498918924313),(1128,16711123040),(1135,16644030588),(1136,1032316),(1139,1044961021121839240),(1143,327704),(1149,4169450589554852831249),(1158,14020097521898996146236),(1160,3416373),(1161,279803768724151286813908172808),(1165,3383655),(1168,1139532766213980314),(1171,115465033918152339079282710),(1174,169877902245910),(1176,14020088513050473570349),(1186,169328817643540),(1191,3449161),(1193,16711122968),(1198,10330361346456203501573),(1199,76171182117838041390874820),(1200,37783433377471237355864141),(1213,574473998380409086857487581209),(1216,12987016787981905764384),(1218,29319919527919614054105110),(1219,3468379744108309430294),(1221,8449626707038511014036),(1222,3514697),(1225,1787965337157812228),(1231,99136086609449551411879961),(1237,34155733486834876428845064),(1239,479136350120297425260026517543042636890116),(1240,17114554525),(1245,29319845686869884097691656),(1247,812122821947332581836175253529),(1250,12987070831177568067609),(1253,1261030437799796743),(1254,1396172512890789910),(1259,1860034479557951510),(1263,14430011540),(1271,140201625510042),(1275,1040455223410835663),(1276,123709756727494),(1277,140204377366732),(1279,262472305979671133941301526556),(1287,38388006967746293204910118),(1296,8855401035659521876039),(1302,38388006967749041380261936),(1307,131956026753228),(1312,1720444885033402430),(1315,139102919516317),(1316,3023129),(1325,4685981949314176983048),(1327,12987079838376621506589),(1335,122408425186410819356295234),(1340,936859233948934277),(1341,114362699358343),(1347,14093884491595489370191),(1351,12101424440460527869977),(1355,14020088513049668231213),(1363,14508622630532926236950536),(1368,15369609364),(1372,140203706310878),(1373,61147003104704680988997221355635703874),(1375,119688342092277903713206338),(1378,24181209923189713613799432),(1379,16644972670),(1380,13577366650332836921392),(1382,34155733495824480477560849),(1393,38387896273767753061204000),(1396,112710479151249),(1401,60450460408816211336028227),(1412,309514329740872988338164072470),(1413,14698446996),(1432,1720453),(1436,13490167941),(1452,1040453574143393927),(1453,4612122919274396909628),(1468,14020097521898996146268),(1471,314468809833471633322033012780),(1477,240188780329932554224498057238),(1478,107599010140683813456879657),(1479,68916446482412814499717262),(1480,1540353673946349590),(1483,16845930644),(1484,12986944728737727979552),(1490,106390084321065883868069917),(1496,4686022496006085001257),(1502,262470492037476332790507159556),(1512,1071984270166999175),(1516,309519165997544756919495245870),(1521,1860038328989302809),(1522,12618144956902162350105),(1524,1062977070778040357),(1531,2251609936497299083896645445173292),(1538,12101424440460393652249),(1541,1711436585126060123),(1548,14093884498193834369118),(1550,119989097659022580941733892),(1557,12987016787982040137801),(1564,1657456611449118793),(1573,1711436585126035507),(1604,1117016417277452433),(1606,136354543165644),(1613,136904633729126),(1620,136905304703000),(1623,93696400077055434808459286),(1629,113812943544456),(1637,86321394663537),(1653,10330568516987066195975),(1665,38387564200849228427501593),(1666,127558718603397),(1668,1286291),(1669,279803768797938268057018507284),(1674,122059683446929),(1675,123708950888593),(1678,1139536614974398628),(1688,1540300897656692758),(1689,124830151204862002941583385),(1693,125908712800453),(1700,14631420108),(1710,10330613578272711319569),(1712,14508622630536774728990728),(1713,210015244501051),(1716,463918595072925721),(1717,463918595274252313),(1718,1040455772629491847),(1720,9150485837116099338265),(1726,12986944719391476154397),(1728,983018086153642805922355101700),(1749,4685981958111478079561),(1753,132504641216647),(1755,15101288656),(1761,1261025489527685125),(1762,56630687506439),(1763,13577366650331427348521),(1765,12987070831176427577376),(1773,61147023387114284271687726732105170990),(1774,76775275948592059533041689),(1778,11437445244293854076953),(1785,170159960956095204863065969667191207075865),(1786,314474553079809162983594713168),(1790,14020088508101261893661),(1796,3925312291963820732886496538083328540830539796),(1797,1040449725517127830)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2742652 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x182448888cf11a1 0x1384473400d84ca 0x35a434c82fd1076 0x48c003883d053a) (w 0x48c006814500c6 0xdd4414877b01ee 0x400b8003000a 0x2734402881c8007)) (q (w 0x194c32d88990c1e 0x2002c123128a 0xe001800d8b9e 0x78c4a281231259) (w 0xa74000402384ca 0x1c2e28860805b 0x1714000402f8002 0x211c681887e8063))) (q (q (w 0xb401780310b7a 0x254c00b80010362 0x6c654402f8002 0x1c017885d0c76) (w 0x6e00b80010362 0xbba017c3c51a91 0x113c64d40319672 0x48c5c54033800e)) (q (w 0x200c005807e806b 0x5fa01cc00710b2 0x219c36886c50bde 0x1dc01c82b7004a) (w 0x2164401858314b6 0x9603d83b9000e 0x3c40448d810d35 0x19c002843b01f2)))) (q (q (q (w 0xee442c880316b6 0x2c2002c265103a 0x140708c2b086a 0xcc012800b098a) (w 0x207403d88591006 0x1600080070036 0x10440eb81211325 0x18fc5ec859d1896)) (q (w 0x11240bc8479082a 0x10ec2674025859a 0x371c0128af31856 0x1c1c365865d1872) (w 0x17bc44f889303fe 0x1a2c4c686910c22 0x267c08b86950d1a 0x9618183b900f6))) (q (q (w 0xe6012844f0a3d 0x1b142b283e70279 0x261c07c80f10e3a 0x48c0f180230c0a) (w 0x946b4881f04ca 0xda409540238072 0x15942b483e70dce 0x261c332871d0d8a)) (q (w 0x48c0f189cd17c6 0x1fcc40f830904ca 0xaf415b8039004a 0x40028d690046) (w 0x1601680130036 0x1c38c80311095 0x14b42cd8df48047 0x25840ac8b7f10b6))))) (q (q (q (q (w 0x962c182bd1022 0x1a43d981d30d55 0x19142c1831b004a 0x2c15e82b700e6) (w 0x2164401802306ba 0x7a005c033000e 0x199c6f2401f8c1e 0x7e166800b003e)) (q (w 0x185c2f0815701b5 0x75c20a80fd0c86 0x244444f86250e06 0x101c33086650cce) (w 0x48c6b48dc51bca 0x75c2f0402384ca 0x126c32182151896 0x18c400e85ef0e4a))) (q (q (w 0x154c36f86dd056e 0x6ec5c6871903a6 0x11e4011401d89fe 0x2c0b4844908f6) (w 0xc00d8013003e 0xda4025401f8002 0x1b9c16b84b51262 0x15a41f3871d0d8a)) (q (w 0x1984332856507ca 0x78c6f2898717c6 0x2c00f82650246 0x6c0168013000a) (w 0x21c200fc0010006 0xb3400f85bd1a06 0xb400980050016 0x1600080030036)))) (q (q (q (w 0x1c41e8d6b1031 0x740d489fe8017 0xc441d848d09fe 0x5a4293845308aa) (w 0x1c41e883f0ff6 0x3792005c2a90016 0x20f460c87370cd2 0x20a4154800b000e)) (q (w 0x6c0018017000a 0x2172002c02d0002 0x217451080071ad2 0x5c4198001000e) (w 0x16016800500b6 0x16f43b6400b91de 0x1d6400387611b56 0x5c002837506da))) (q (q (w 0x4e000829f0002 0xf8c27b80310029 0x6c002800b0026 0x1465480010006) (w 0x1812001c00d0002 0x113c44980d5085a 0x42e68002800b 0xb340cc826a8003)) (q (w 0x14b422885ac8007 0x362238b588017 0x82c34d8c1d0671 0x565ac83468027) (w 0x297c5378b990c91 0x11b468a40179afa 0x761e7802e8037 0x34ec3f183cb0925)))))) (q (q (q (q (q (w 0x29e41a3401f87da 0x21405b40239b66 0x9600e8a79068e 0x322011c3d90045) (w 0x2ba46a4402d8bfa 0x414a402f8ede 0xbe41e580148063 0x4d400d401587da)) (q (w 0x44c19f84df005e 0x12c443d40338002 0x4543f140398002 0xfe00080de807b) (w 0x1d1c08c801b005d 0xd2c16f806d158a 0x21141dc807b0226 0x6200dc0010b92))) (q (q (w 0x99c31787a11182 0x224420f40198bb6 0x15e40718d1d026a 0x2aea023c00107da) (w 0xc225843d0e0e 0xa1c0768d0b1226 0x640d9849d008e 0x12e417e8301060e)) (q (w 0x125403881e304b6 0x149c1e6880b10d2 0x1e1403d83b9022e 0x171c43a885f0036) (w 0x14c41185c9108a 0xe401f80310ed2 0xcc3c240038002 0xc03681990e8e)))) (q (q (q (w 0x2114029882310be 0x1da42e388750b92 0x401c803f0062 0x127400a84008007) (w 0x5200cc00107da 0x277c233892102c6 0x7442cb8e0b0956 0x5600083ed0032)) (q (w 0x454685800d1019 0xfb400a80ed020e 0x14c41185c710ea 0x3600085c9108a) (w 0xd2c19f8a47003d 0x340cc87850226 0x1da42e488450006 0x401c803f0062))) (q (q (w 0xe00084b111c2 0x3600081130081 0xff42d380370805 0x44c45d80010226) (w 0x113c01a40158002 0x66447080198772 0x171c43a80150f0a 0x20d42e48845007e)) (q (w 0x1da443d80531046 0x12c400080030062 0xa543b440038002 0x6e13880ea802b) (w 0x83a00ac0010029 0x11c405d82750206 0x44c4d8802f003a 0x774337401d8002))))) (q (q (q (q (w 0xf200fc291051a 0x165c1ef40338002 0xef4562403588c2 0xea42a280d2806f) (w 0x2ec0ae8323014a 0x332c0c58463078e 0x4089802f0312 0x418a87848073)) (q (w 0x372c55f89c4807b 0x47c3fe86370d9a 0x1ec166814912ba 0x10600081e30332) (w 0x88c1dd864f04c1 0x176c1018487002e 0x230431a86d10282 0x181c30686111236))) (q (q (w 0x78c0cc807b059a 0x5c0208146802f 0x2b1c21f819900f6 0x21a4001849510ea) (w 0x14c4118015007a 0x71200bc001007e 0x9c3d086390c4e 0x26ec3fa86d1060e)) (q (w 0x5c1dc89811356 0x1ec166849503c6 0x664029803f1046 0xf4001843f002a) (w 0x11942da40178002 0x9e1b0853b0b26 0x107c0f5801b068d 0x3414233859716b2)))) (q (q (q (w 0x12441f684cb06c2 0x2c188401b8002 0x3d430888c11396 0x244c36886c501de) (w 0x6c43a89811356 0x208c03d82cd0b06 0x540cc8053007e 0x217c01e8003087e)) (q (w 0x2e0008835002e 0x18440a3811907a9 0x26044d586d105fa 0x2c43e802710ea) (w 0x66421f801710be 0x14c411807b0006 0x20d401e8015007e 0x12b401a400b8002))) (q (q (w 0x2c422803300a6 0x27e200bc001106a 0x16441fe83f303d6 0x211400b885f13ee) (w 0x441a83ed0016 0x14419184c68017 0xf2414c4017813e 0x48c22780550e8e)) (q (w 0x14f46828017158e 0x35ac42f84910996 0xe9c6a48823007e 0x5409c800b1562) (w 0x5e000811300a6 0x11d400dc59900dd 0x38a013c003002e 0x127c6b689ef02b6))))))) (q (q (q (q (q (q (w 0x2e5c021828703f6 0x15044fd85b50aea 0x352400b802710fa 0x217c2488ab1074e) (w 0xfc00a800b1ad6 0x408980531046 0x2dfa013c045002f 0x19a4449828d1a62)) (q (w 0x23ec34a868b0a0a 0x262c13182df180a 0x2bc1de82210086 0xb3452d80390e8e) (w 0x21d4091807b10d2 0x2ac40c5874f073e 0x9c00b88450226 0x217c24880030b32))) (q (q (w 0xfc00a800b1ad6 0x29c00080531046 0x25ea00bc017108a 0x132c0228199087e) (w 0x35ac42f80170f0a 0xfc02988230016 0x2b1c0008003002a 0x660cc8018804f)) (q (w 0x7a019c197006d 0x7e166864908ae 0x96c2908be91ac1 0x374698801f0442) (w 0x181c1da88991126 0x296c0918147158a 0x12444af82df00f6 0xed41b88284806b)))) (q (q (q (w 0x34c45de40378a0a 0xb3444c88930b16 0x16944df85f28073 0xe438e862f0d16) (w 0x5bc0b98171006e 0x296c09180ef01ea 0xed400f403780f6 0x3743488d31180a)) (q (w 0x183412d88991126 0xdc4028aa70c0e 0xde03d8a5b0246 0x1274406805d0fc1) (w 0xdc0d984a50e9e 0xb7c0198747006a 0x21a42cc8d0512be 0x35ac42f8491080a))) (q (q (w 0x2ac464681230b52 0xc00c884500f6 0x5c3c2802710ea 0xfc02988230016) (w 0xaa019c001002a 0xa3405a8b7f0442 0xa1c24e8263101a 0x21a416682f9093e)) (q (w 0x34c444c803314b6 0xeac1da86071126 0xb443a3812300f6 0x183431a86910e06) (w 0x5c01388751562 0xfc02988230016 0xaa019c001002a 0x9bc143802b839a))))) (q (q (q (q (w 0xcc5858d490176 0x2b1419c83ab05fa 0x5c5588d6b10be 0xb443a386071132) (w 0x1a4401388750e06 0x1ec0a3860d0c6a 0x540058123007e 0xd600080531046)) (q (w 0x14942d7803b0aa9 0x179c6e382fd0752 0x181c4608583059a 0x1ec0a3860d0e06) (w 0x7c12d8aa6806f 0x82c20980f50052 0x2ec01b83b5065e 0xb7c5858c891a92))) (q (q (w 0x34c41688747006a 0x224c31a86910e06 0x51c303860d1132 0x48c43482cd092a) (w 0x1ec5588c8d14b6 0x21d40018019108a 0x2c00b8785004e 0x5401f80531046)) (q (w 0x5dc0a240298002 0x184444987070b16 0x1a2c4c6894f0cd2 0x296c09186950d1a) (w 0x232c2aa403580f6 0x19ec17485050b4a 0x3d40b981710baa 0x6bc6ed403781de)))) (q (q (q (w 0x224c46087031a62 0xdc40286070c1a 0x352405d83a90a4a 0xbf41828b0b1912) (w 0xb346028a8f05be 0x1ec52d806b0246 0xde0cb8747191a 0x4c69886ad0855)) (q (w 0x3bc07a816b02e6 0xae000802a8027 0xac254874f019d 0xcc5858d490176) (w 0xeac1da8013100a 0x65c3a38035006e 0x166424a8ab10052 0x217c2488869059a))) (q (q (w 0x644228a5b1ad6 0xc013887500f6 0x48c00b8785007e 0x54029800b1046) (w 0xb8c00f40138002 0x7e6988927049e 0x164424483e51721 0xa61ab835b07a2)) (q (w 0xb8c2aa85ab0e59 0xb1c5bf8bd90a12 0xb346028dc7003e 0x34c403d8a5b00d6) (w 0x13c0ca401f8246 0x323400f83ab01a2 0xb443a380b50052 0x230431a86910e06)))))) (q (q (q (q (q (w 0x181c30688991126 0x41c08a8805101a 0x64422801301da 0xc013887510d2) (w 0x48c00b8785007e 0x54029800b1046 0x2e9405140138002 0x1ec0a386110da2)) (q (w 0xfc001802710ea 0x208c09180170f0a 0x21f400a80530016 0x28a001c0010026) (w 0x4c43e80030332 0xe00a80170f0a 0x257467588c71c11 0x2e0cc89c508d2))) (q (q (w 0xc009c0010961 0x21404783468007 0x660008286802f 0x41a00fc0010225) (w 0x408a40278002 0xae00083508053 0xb0a019c00102a9 0x408740358002)) (q (w 0xde6b888348003 0xe612d82570c85 0x217a01dc0130ed1 0x1494150403d8026) (w 0x275c1488a4105fa 0xd1a020c8991182 0x1912013c0270052 0xfa014c2c10572)))) (q (q (q (w 0xc43b488450066 0xd2021c0130006 0x78c5d88a0f04b6 0x13fc427890d0b06) (w 0xc42940358a4e 0x11e3288874808b 0x261415282c117ed 0x2c2445385a315c6)) (q (w 0x113c0cc843f0c66 0x1430340498b06 0x843a3885f1aba 0x7c0918d090046) (w 0x214c02487850b32 0xc166812310d2 0xf245c78402800b 0x1d1c0178ae90176))) (q (q (w 0x7c002882300aa 0x214c43a80490f0a 0xb3400a812310d2 0xfc0238043089e) (w 0x6f2002c0130006 0x15a443786870072 0xb240f0830f0d12 0x2f942078d63150e)) (q (w 0x230439580d517c6 0x48c681844f1126 0x370c4d74021859a 0x8430386c51396) (w 0x48c227811d0c66 0x92010c199059a 0x1e1400f8d090ede 0x21a42a6832d0042))))) (q (q (q (q (w 0x113c0918acd0e8e 0x3b43d2800c8043 0x181c0cc88050f0a 0x81c1dc8d331716) (w 0x21ec42f80211046 0x15342278d030246 0x1da4022803f000a 0x4c00180430062)) (q (w 0x342a6801a801b 0x4c4228013000a 0xc0098852800b 0x6e018803a801b) (w 0xfb42308b31043d 0x6411881d48043 0xc00f818b0002 0x21d42e880048003))) (q (q (w 0x8400240198026 0x1400980108043 0x86010803c8023 0x1bf4220838508ad) (w 0x302c48d8b79152e 0x200401a884f141e 0x149c5d881e30fd2 0x13fc2c1800508ea)) (q (w 0x21a401080238032 0xb34006803f0026 0x2006c36d0022 0x29ea000c01f09f2) (w 0x39400b402187ae 0x28dc65d8d170176 0x840138247191a 0x642a683d71b6e)))) (q (q (q (w 0x5f40164017800a 0x642ad8a2d0e12 0x9664684888043 0x2b2016c00505d6) (w 0x59c64682130a3a 0x134027818d032a 0x15346db802d068a 0x3c00c80050b32)) (q (w 0x1bfa004c0030012 0x13fc2ad802100be 0xc74004400f8032 0x9c12380248013) (w 0x97400783ab0012 0x5c3a3819700ea 0x1400087850032 0x51a004c00310a6))) (q (q (w 0x181c4868b7902ea 0x2332007c0190e3a 0x243200bc441076a 0x19240148039042e) (w 0xb1c2d5801706aa 0x224c02080dd1a62 0x1ac03d8a5b001e 0x160c2a68823040e)) (q (w 0x217c00c84ff0246 0xfc00688690046 0x5400882cd10a6 0x43c280090006) (w 0xfc434802310be 0x5400882cd10a6 0x600285cf0006 0x37f42d28c4b195d)))))))) (q (q (q (q (w 0x4185887c800b 0x21f2004c63b0b7e 0x1db40198ddd000e 0xc424832d0062) (w 0x16fc004803f0002 0xfc6b58032801b 0x1504017400f8006 0x217400388748023)) (q (w 0x210c004801b001e 0x172c43e4007801a 0x1c2e08001000e 0x21e42dd88748013) (w 0x1e00080070012 0xfc00180331089 0x3600088de8013 0xfc6ae8a490f9d))) (q (q (w 0x101400e8784801f 0x1d1c09c882310fa 0x5442984ff001e 0x5e0008003000e) (w 0x1c0c40881fd1591 0x1b1c36585e30f82 0x370c0a1800b01de 0xe6421f814719d6)) (q (w 0x2e01f84ff0332 0x181c44f88990009 0x5c21f800b0c12 0x21a442984ff0246) (w 0x1c1668009108a 0xc000800d002a 0x2ae45e88136800b 0xbc00889fb04ea)))) (q (q (w 0x1e143a3801f15d2 0x3427f8df3001e 0x21a4429803710be 0x1014015887d108a) (w 0x5409c82cd0012 0x1534002832d040e 0x4001803f000e 0x98001014e)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h44 h52 h58 h59 h64 h79 h92 h96 h106 h108 h110 h122 h123 h128 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u95 := (R u128 (R u96 (R u92 Z1639 92) 96) 128)
  have u94 := (R u128 (R u96 (R u92 Z1645 92) 96) 128)
  have u88 := (R u128 (R u96 (R u92 Z1650 92) 96) 128)
  have u80 := (R u128 (R u96 (R u92 Z1651 92) 96) 128)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2742652 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4088,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1013 u28 28) u52 52),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3408⟩,⟨Z172,(R (R Z1312 u28 28) u58 58),(R (R Z2458 u44 44) u64 64),Z3641⟩,⟨(R u106 Z489 106),Z1771,Z2765,Z3828⟩,⟨Z697,Z1958,Z3105,Z3955⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4110,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1076,Z2276,Z3473⟩,⟨Z247,(R u92 Z1440 92),Z2586,Z3670⟩,⟨Z521,Z1809,Z2803,Z3875⟩,⟨(R (R Z801 u15 15) u32 32),(R u101 Z1997 101),(R (R Z3181 u58 58) u64 64),Z4001⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4136,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1140 21),Z2349,Z3522⟩,⟨(R u79 Z346 79),Z1520,(R Z2641 u123 123),Z3752⟩,⟨(R Z586 u28 28),Z1863,Z2849,Z3906⟩,⟨Z903,Z2042,(R u128 (R u96 Z3300 96) 128),Z4021⟩⟩,⟨⟨⟨Z139,Z4152,Z139,Z139⟩,(R Z1206 u32 32),(R u79 Z2415 79),Z3574⟩,⟨(R u65 Z440 65),Z1724,Z2687,Z3784⟩,⟨(R u79 Z656 79),(R u101 (R Z1904 u69 69) 101),(R Z2908 u88 88),Z3933⟩,⟨(R u27 Z944 27),Z2062,Z3325,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4096,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1046 21),Z2185,Z3433⟩,⟨Z177,(R u27 Z1358 27),(R (R (R Z2483 u80 80) u108 108) u110 110),Z3651⟩,⟨Z496,Z1782,Z2769,Z3832⟩,⟨(R (R (R Z720 u80 80) u94 94) u110 110),(R u37 Z1969 37),(R u57 Z3117 57),Z3960⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4124,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1080 21),(R u37 Z2296 37),Z3500⟩,⟨Z291,(R u21 Z1455 21),(R Z2592 u122 122),Z3716⟩,⟨(R u79 Z539 79),Z1814,Z2812,Z3879⟩,⟨(R u21 (R u1 Z849 1) 21),Z2009,Z3211,Z4007⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4140,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1144 21),Z2383,Z3542⟩,⟨Z379,(R u27 Z1571 27),(R Z2646 u123 123),Z3760⟩,⟨(R (R Z591 u28 28) u44 44),(R Z1868 u108 108),Z2855,Z3916⟩,⟨Z924,Z2047,(R u128 (R u96 Z3306 96) 128),Z4026⟩⟩,⟨⟨⟨Z149,(R Z4156 u60 60),Z149,Z149⟩,(R u57 Z1245 57),(R u79 Z2424 79),Z3579⟩,⟨(R u65 Z450 65),(R Z1737 u42 42),Z2698,Z3791⟩,⟨Z671,(R u37 Z1908 37),(R u57 Z2926 57),(R Z3937 u60 60)⟩,⟨(R u27 Z956 27),(R u57 Z2080 57),Z3333,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4100,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1061 85),(R (R Z2194 u44 44) u59 59),Z3439⟩,⟨Z182,(R (R (R u27 Z1366 27) u28 28) u59 59),(R u121 Z2516 121),Z3656⟩,⟨(R u106 Z503 106),Z1791,Z2778,Z3840⟩,⟨(R (R (R u79 Z773 79) u80 80) u95 95),(R u37 Z1974 37),(R u121 Z3138 121),Z3984⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4128,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1108 85),(R u101 Z2320 101),Z3509⟩,⟨(R Z298 u69 69),(R u85 Z1490 85),Z2613,Z3722⟩,⟨Z547,Z1822,Z2823,Z3883⟩,⟨(R u85 (R u65 Z875 65) 85),Z2019,(R (R Z3234 u59 59) u64 64),(R Z4011 u60 60)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4144,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1171 85),Z2390,Z3551⟩,⟨(R (R Z404 u80 80) u88 88),(R u37 (R u1 Z1672 1) 37),Z2677,Z3764⟩,⟨Z618,(R u37 Z1876 37),Z2869,Z3921⟩,⟨Z929,Z2052,(R u128 (R u96 Z3310 96) 128),Z4030⟩⟩,⟨⟨⟨Z156,Z4160,Z156,Z156⟩,(R u121 Z1271 121),(R u79 Z2428 79),Z3608⟩,⟨Z462,(R u106 Z1753 106),(R u37 (R u21 Z2719 21) 37),Z3817⟩,⟨Z683,Z1931,(R u121 Z2939 121),Z3943⟩,⟨Z981,(R u121 (R u106 Z2100 106) 121),Z3341,Z4049⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4105,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1066 85),(R (R Z2219 u108 108) u123 123),Z3449⟩,⟨Z186,(R u92 Z1436 92),(R (R Z2563 u52 52) u58 58),Z3663⟩,⟨Z512,Z1799,Z2797,Z3866⟩,⟨Z790,(R u101 Z1987 101),Z3158,Z3994⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4132,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1129,Z2339,Z3515⟩,⟨(R u79 Z334 79),Z1510,(R (R Z2619 u52 52) u59 59),Z3742⟩,⟨Z565,(R (R Z1842 u44 44) u52 52),Z2832,Z3895⟩,⟨Z897,Z2028,(R u128 Z3295 128),Z4015⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4148,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1194,(R Z2408 u15 15),Z3568⟩,⟨(R u1 Z417 1),(R u101 (R u65 Z1698 65) 101),Z2681,Z3776⟩,⟨(R (R Z644 u5 5) u15 15),(R u101 Z1890 101),(R (R Z2884 u52 52) u64 64),Z3928⟩,⟨Z934,Z2056,Z3319,Z4036⟩⟩,⟨⟨⟨Z160,Z4164,Z160,Z160⟩,Z1293,Z2439,Z3620⟩,⟨Z473,(R u106 Z1758 106),(R u101 (R u85 Z2745 85) 101),Z3824⟩,⟨Z689,(R u101 Z1937 101),(R u121 Z2943 121),Z3951⟩,⟨Z992,(R u106 Z2152 106),Z3395,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4089,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R Z1014 u28 28) u52 52),(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3412⟩,⟨Z173,(R (R Z1314 u28 28) u58 58),(R Z2459 u64 64),Z3644⟩,⟨Z491,Z1773,Z2766,Z3829⟩,⟨Z702,(R u37 Z1959 37),(R u57 Z3106 57),Z3957⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4111 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1077 21),(R u37 Z2278 37),Z3488⟩,⟨Z284,(R u92 (R Z1444 u91 91) 92),(R Z2588 u122 122),Z3677⟩,⟨(R u27 Z522 27),Z1810,Z2804,Z3876⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1998 101),(R Z3183 u58 58),Z4002⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4137,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1141 21),(R Z2351 u42 42),Z3524⟩,⟨Z353,(R Z1521 u32 32),(R Z2642 u123 123),Z3756⟩,⟨(R (R Z588 u28 28) u44 44),(R Z1865 u108 108),Z2850,Z3908⟩,⟨Z906,Z2043,(R u128 Z3302 128),Z4022⟩⟩,⟨⟨⟨Z141,Z4153,Z141,Z141⟩,Z1235,(R u79 Z2417 79),Z3575⟩,⟨(R u65 Z441 65),Z1725,Z2688,Z3786⟩,⟨(R u79 Z657 79),Z1905,(R u57 Z2923 57),Z3934⟩,⟨(R u27 Z945 27),Z2063,Z3327,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4097 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1050 21),Z2188,Z3434⟩,⟨Z178,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2488,Z3652⟩,⟨(R u106 Z498 106),Z1785,Z2770,Z3833⟩,⟨(R (R (R Z723 u80 80) u94 94) u110 110),(R u37 Z1970 37),(R u57 Z3118 57),Z3981⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4125,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1081 21),Z2299,Z3501⟩,⟨Z293,(R u21 Z1456 21),(R Z2593 u122 122),Z3718⟩,⟨Z542,Z1817,Z2813,Z3880⟩,⟨(R u85 (R u65 Z862 65) 85),Z2011,Z3231,Z4008⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4141,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1154,Z2385,Z3545⟩,⟨(R (R Z400 u80 80) u88 88),(R (R Z1577 u15 15) u32 32),Z2674,Z3761⟩,⟨(R u92 Z594 92),(R Z1869 u108 108),Z2856,Z3917⟩,⟨Z925,Z2048,(R u128 Z3307 128),Z4027⟩⟩,⟨⟨⟨Z150,(R Z4157 u60 60),Z150,Z150⟩,(R u57 (R u27 Z1248 27) 57),Z2425,Z3591⟩,⟨Z455,(R u106 Z1749 106),Z2699,Z3792⟩,⟨Z672,(R u37 Z1910 37),(R u57 Z2927 57),Z3938⟩,⟨Z959,(R u57 Z2083 57),Z3335,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4101,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1062 85),(R (R Z2195 u44 44) u59 59),Z3445⟩,⟨Z183,(R u96 (R u92 Z1431 92) 96),Z2537,Z3658⟩,⟨(R u106 Z504 106),Z1796,Z2791,Z3841⟩,⟨(R (R (R u79 Z774 79) u80 80) u95 95),Z1983,(R u121 Z3143 121),Z3991⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4129,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1109 85),(R Z2325 u110 110),Z3510⟩,⟨(R (R Z326 u5 5) u15 15),(R (R Z1496 u94 94) u95 95),(R (R Z2615 u52 52) u59 59),Z3724⟩,⟨(R u79 Z551 79),Z1831,Z2824,Z3884⟩,⟨Z883,Z2022,(R (R Z3236 u59 59) u64 64),(R Z4012 u60 60)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4145 u60 60),(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1180 u88 88) u95 95),Z2394,Z3563⟩,⟨(R (R Z405 u80 80) u88 88),(R u37 (R u1 Z1677 1) 37),Z2678,Z3769⟩,⟨(R (R Z639 u5 5) u15 15),(R u37 Z1885 37),Z2875,Z3922⟩,⟨Z930,Z2053,(R u128 Z3311 128),(R Z4031 u60 60)⟩⟩,⟨⟨⟨Z157,Z4161,Z157,Z157⟩,(R u121 Z1280 121),Z2429,Z3610⟩,⟨Z465,Z1754,(R u37 (R u21 Z2720 21) 37),Z3820⟩,⟨Z684,(R u101 Z1932 101),(R u121 Z2940 121),Z3944⟩,⟨(R Z983 u91 91),(R u121 Z2102 121),Z3351,Z4079⟩⟩⟩,⟨⟨⟨⟨Z35,Z4106,Z35,Z35⟩,(R u85 Z1068 85),(R (R Z2220 u108 108) u123 123),Z3456⟩,⟨Z187,(R u96 (R u92 Z1437 92) 96),(R (R Z2565 u52 52) u58 58),Z3665⟩,⟨(R u27 Z515 27),Z1800,Z2798,Z3868⟩,⟨Z792,(R u101 Z1988 101),Z3178,Z3997⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4133,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1130 21),Z2343,Z3517⟩,⟨(R u79 Z335 79),Z1517,Z2630,Z3745⟩,⟨Z566,(R (R Z1843 u44 44) u52 52),Z2837,Z3899⟩,⟨Z898,Z2029,(R u128 Z3296 128),Z4016⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4149,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1195,Z2409,Z3569⟩,⟨Z429,(R u101 (R u65 Z1703 65) 101),Z2682,Z3778⟩,⟨(R u79 Z645 79),(R u101 Z1891 101),(R (R Z2885 u52 52) u64 64),Z3930⟩,⟨Z936,Z2058,Z3321,Z4037⟩⟩,⟨⟨⟨Z161,(R Z4165 u60 60),Z161,Z161⟩,Z1305,Z2444,Z3632⟩,⟨Z476,Z1761,(R u101 (R u85 Z2746 85) 101),Z3825⟩,⟨Z690,(R u101 Z1938 101),(R u121 Z2944 121),Z3952⟩,⟨Z995,(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3397,Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4090,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1015 u28 28) u52 52),Z2170,Z3417⟩,⟨Z174,(R u92 Z1328 92),(R (R Z2460 u44 44) u64 64),Z3645⟩,⟨(R u106 Z492 106),Z1774,Z2767,Z3830⟩,⟨(R (R Z718 u80 80) u94 94),(R u37 Z1960 37),(R u57 Z3111 57),(R Z3958 u60 60)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4112,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1078 21),(R u37 Z2281 37),Z3491⟩,⟨Z287,(R u21 Z1449 21),(R Z2589 u122 122),Z3680⟩,⟨(R u27 Z528 27),Z1811,Z2806,Z3877⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1999 101),(R (R Z3184 u58 58) u64 64),Z4003⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4138 u60 60),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1142 21),(R Z2354 u42 42),Z3525⟩,⟨Z359,(R Z1524 u32 32),(R Z2644 u123 123),Z3758⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1866 u108 108),Z2851,Z3910⟩,⟨Z908,Z2044,(R u128 (R u96 Z3303 96) 128),Z4024⟩⟩,⟨⟨⟨Z146,Z4154,Z146,Z146⟩,(R u57 (R u27 Z1239 27) 57),Z2420,Z3577⟩,⟨(R u65 Z443 65),Z1728,Z2689,Z3787⟩,⟨(R u79 Z660 79),(R u37 Z1906 37),(R u57 Z2924 57),Z3935⟩,⟨Z946,Z2064,Z3328,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4098 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 (R Z1059 u5 5) 21),(R (R Z2191 u44 44) u59 59),Z3436⟩,⟨Z179,(R (R (R u27 Z1364 27) u28 28) u59 59),(R u57 Z2490 57),Z3653⟩,⟨(R u106 Z500 106),Z1787,Z2771,Z3835⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u37 Z1971 37),(R u57 Z3124 57),Z3982⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4126,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1083 21),(R u101 Z2316 101),Z3505⟩,⟨(R Z294 u69 69),(R u21 Z1467 21),Z2594,Z3719⟩,⟨(R u79 Z543 79),Z1818,Z2814,Z3881⟩,⟨(R u85 (R u65 Z868 65) 85),Z2016,(R (R Z3232 u59 59) u64 64),Z4009⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4142,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1167 85),Z2387,Z3546⟩,⟨(R Z401 u80 80),Z1659,Z2675,Z3762⟩,⟨(R u92 Z605 92),(R Z1870 u108 108),Z2859,Z3918⟩,⟨Z927,Z2049,(R u128 (R u96 Z3308 96) 128),Z4028⟩⟩,⟨⟨⟨Z151,Z4158,Z151,Z151⟩,(R u57 (R u27 Z1251 27) 57),(R u79 Z2426 79),Z3598⟩,⟨Z459,Z1750,(R u37 (R u21 Z2710 21) 37),Z3810⟩,⟨Z674,(R u37 Z1911 37),(R u57 Z2928 57),Z3939⟩,⟨Z969,(R u121 (R u106 Z2093 106) 121),Z3337,(R Z4047 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4102,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1064 85),(R Z2196 u59 59),Z3446⟩,⟨Z184,(R u96 (R u92 Z1432 92) 96),Z2541,Z3660⟩,⟨(R u106 Z505 106),Z1797,Z2792,Z3854⟩,⟨(R (R (R u79 Z775 79) u80 80) u95 95),(R u101 Z1985 101),(R u121 Z3144 121),Z3992⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4130 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1112 85),Z2332,Z3512⟩,⟨(R u79 Z331 79),Z1506,(R (R Z2616 u52 52) u59 59),Z3735⟩,⟨(R u79 Z556 79),(R (R Z1839 u44 44) u52 52),Z2826,Z3885⟩,⟨Z894,Z2023,(R (R Z3263 u95 95) u123 123),Z4013⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4146,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1188,Z2399,Z3564⟩,⟨Z406,(R u37 (R u1 Z1678 1) 37),Z2679,Z3773⟩,⟨(R (R Z640 u5 5) u15 15),(R u37 (R Z1888 u5 5) 37),(R (R Z2880 u52 52) u64 64),Z3923⟩,⟨Z932,Z2054,Z3317,Z4032⟩⟩,⟨⟨⟨Z158,(R Z4162 u60 60),Z158,Z158⟩,(R Z1282 u91 91),Z2435,Z3611⟩,⟨Z470,(R u106 Z1755 106),(R u101 (R u85 Z2736 85) 101),Z3821⟩,⟨Z687,(R u101 Z1934 101),(R u121 Z2941 121),Z3947⟩,⟨Z989,(R u121 Z2106 121),Z3353,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4107,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1069 85),(R (R Z2221 u108 108) u123 123),Z3470⟩,⟨Z190,(R u96 (R u92 Z1438 92) 96),(R (R Z2567 u52 52) u58 58),Z3666⟩,⟨Z516,Z1801,Z2801,Z3873⟩,⟨Z795,(R u101 Z1995 101),(R (R Z3179 u58 58) u64 64),Z3998⟩⟩,⟨⟨⟨Z87,Z4134,Z87,Z87⟩,(R u21 Z1131 21),Z2344,Z3519⟩,⟨(R u79 Z343 79),Z1518,Z2636,Z3746⟩,⟨Z567,(R (R Z1844 u44 44) u52 52),Z2838,Z3900⟩,⟨Z899,Z2030,(R u128 (R u96 Z3297 96) 128),Z4017⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4150,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1201,(R u79 Z2412 79),Z3570⟩,⟨(R u65 Z434 65),(R u101 (R u65 Z1704 65) 101),Z2683,Z3780⟩,⟨(R u79 Z647 79),(R u101 Z1894 101),(R u128 Z2893 128),Z3931⟩,⟨(R u27 Z941 27),Z2060,Z3322,Z4038⟩⟩,⟨⟨⟨Z163,(R Z4166 u60 60),Z163,Z163⟩,(R (R Z1310 u28 28) u58 58),Z2450,Z3635⟩,⟨(R Z481 u42 42),Z1765,Z2753,Z3826⟩,⟨Z691,(R u101 Z1941 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3953⟩,⟨Z1001,(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3399,Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4095,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1038 u88 88),Z2181,Z3432⟩,⟨Z176,(R (R Z1339 u94 94) u122 122),(R (R Z2461 u44 44) u64 64),Z3649⟩,⟨(R u106 Z495 106),Z1775,Z2768,Z3831⟩,⟨(R (R Z719 u80 80) u110 110),(R u37 Z1961 37),(R u57 Z3112 57),Z3959⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4113,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1079 21),(R u37 Z2291 37),Z3495⟩,⟨Z288,(R u21 Z1452 21),(R Z2591 u122 122),Z3684⟩,⟨(R u27 Z532 27),Z1813,Z2811,Z3878⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z2000 101),(R (R (R Z3209 u94 94) u110 110) u122 122),Z4004⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4139,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1143 21),Z2382,Z3540⟩,⟨Z376,(R u27 Z1566 27),(R Z2645 u123 123),Z3759⟩,⟨(R (R Z590 u28 28) u44 44),Z1867,Z2852,(R Z3915 u60 60)⟩,⟨Z922,Z2046,(R u128 (R u96 Z3305 96) 128),Z4025⟩⟩,⟨⟨⟨Z148,Z4155,Z148,Z148⟩,(R u57 Z1242 57),(R u79 Z2421 79),Z3578⟩,⟨(R u65 Z449 65),(R Z1734 u42 42),Z2692,Z3789⟩,⟨(R Z669 u69 69),(R u37 Z1907 37),(R u57 Z2925 57),Z3936⟩,⟨(R u27 Z954 27),(R u57 Z2076 57),Z3331,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4099,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1060 85),(R (R Z2193 u44 44) u59 59),Z3437⟩,⟨Z180,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2511,Z3654⟩,⟨Z502,Z1788,Z2776,Z3839⟩,⟨(R (R u79 Z772 79) u80 80),(R u37 Z1972 37),(R u121 Z3137 121),Z3983⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4127,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1085 21),(R u101 Z2317 101),Z3508⟩,⟨(R Z296 u69 69),Z1470,Z2607,Z3721⟩,⟨(R u79 Z545 79),Z1819,Z2815,Z3882⟩,⟨(R u85 (R u65 Z873 65) 85),Z2017,(R (R Z3233 u59 59) u64 64),Z4010⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4143,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1168 85),Z2388,Z3550⟩,⟨(R (R Z403 u80 80) u88 88),(R u37 (R u1 Z1666 1) 37),Z2676,Z3763⟩,⟨(R (R Z613 u80 80) u108 108),(R u37 Z1873 37),Z2862,Z3920⟩,⟨Z928,Z2050,(R u128 (R u96 Z3309 96) 128),Z4029⟩⟩,⟨⟨⟨Z155,Z4159,Z155,Z155⟩,(R u121 Z1268 121),(R u79 Z2427 79),Z3602⟩,⟨Z460,(R u106 Z1752 106),(R u37 (R u21 Z2716 21) 37),Z3816⟩,⟨Z682,(R u37 Z1913 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3941⟩,⟨Z972,(R u121 (R u106 Z2096 106) 121),Z3339,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4104,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1065 85),(R (R Z2217 u108 108) u123 123),Z3447⟩,⟨Z185,(R u96 (R u92 Z1433 92) 96),(R (R Z2562 u52 52) u58 58),Z3661⟩,⟨Z506,Z1798,Z2796,Z3861⟩,⟨Z788,(R u101 Z1986 101),Z3155,Z3993⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4131,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1128 u88 88) u94 94),Z2333,Z3514⟩,⟨Z333,Z1507,(R (R Z2618 u52 52) u59 59),Z3737⟩,⟨(R Z562 u91 91),(R Z1840 u44 44),Z2829,Z3886⟩,⟨Z896,Z2025,(R u128 (R u96 Z3294 96) 128),Z4014⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4147,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1189,(R Z2406 u15 15),Z3566⟩,⟨(R u1 Z408 1),(R u101 (R u65 Z1692 65) 101),Z2680,Z3775⟩,⟨(R (R Z642 u5 5) u15 15),(R u101 Z1889 101),(R (R Z2881 u52 52) u64 64),Z3926⟩,⟨Z933,Z2055,Z3318,Z4033⟩⟩,⟨⟨⟨Z159,Z4163,Z159,Z159⟩,Z1288,Z2437,Z3613⟩,⟨Z471,(R u106 Z1756 106),(R u101 (R u85 Z2742 85) 101),Z3823⟩,⟨Z688,(R u101 Z1935 101),(R u121 Z2942 121),Z3949⟩,⟨Z990,(R u121 Z2109 121),Z3384,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4108,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 (R Z1075 u69 69) 85),(R Z2222 u123 123),Z3472⟩,⟨Z191,(R u96 (R u92 Z1439 92) 96),Z2583,Z3668⟩,⟨(R u27 Z520 27),Z1808,Z2802,Z3874⟩,⟨(R (R Z798 u15 15) u32 32),(R u101 Z1996 101),(R (R Z3180 u58 58) u64 64),Z4000⟩⟩,⟨⟨⟨Z88,Z4135,Z88,Z88⟩,(R u21 Z1133 21),Z2345,Z3521⟩,⟨(R u79 Z344 79),Z1519,Z2639,Z3749⟩,⟨Z576,Z1856,Z2839,Z3905⟩,⟨Z901,Z2031,(R u128 (R u96 Z3299 96) 128),Z4020⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4151 u60 60),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1203 u32 32),Z2413,Z3572⟩,⟨(R u65 Z437 65),Z1712,Z2685,Z3783⟩,⟨(R u79 Z648 79),(R u101 Z1895 101),(R u128 Z2902 128),Z3932⟩,⟨Z943,Z2061,Z3323,Z4040⟩⟩,⟨⟨⟨Z164,Z4167,Z164,Z164⟩,(R (R Z1311 u28 28) u58 58),(R (R Z2456 u44 44) u64 64),Z3639⟩,⟨(R Z484 u42 42),Z1770,Z2764,Z3827⟩,⟨Z694,(R Z1957 u110 110),(R u128 (R u92 Z3096 92) 128),Z3954⟩,⟨(R (R Z1011 u28 28) u52 52),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3401,Z4087⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
