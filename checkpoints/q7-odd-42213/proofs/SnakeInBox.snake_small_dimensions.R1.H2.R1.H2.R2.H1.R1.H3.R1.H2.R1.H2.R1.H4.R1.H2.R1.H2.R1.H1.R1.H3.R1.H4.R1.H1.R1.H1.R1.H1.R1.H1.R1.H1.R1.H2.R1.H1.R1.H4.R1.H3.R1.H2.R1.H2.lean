import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2731185 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441021) (lf 57349) (lf 57349)) (lf 319523) (lf 106115557138605) (lf 13208337187768711561254)) (node (node (lf 79791760605864921497911300) (lf 12214255651) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 10920940888539839889416) (lf 13758931077) (lf 1859763)) (node (node (lf 10403094675) (lf 125357211287616) (lf 10403094675) (lf 10403094675)) (lf 16040583343) (lf 13758931085) (lf 3375385)) (node (lf 119307280507017) (lf 34638307581975) (lf 972895731106496662) (lf 3342663))) (node (node (node (lf 873787397950718084) (lf 100065222246416) (lf 873787397950718084) (lf 873787397950718084)) (lf 88255274378863047984037892) (lf 11732417495893935570990) (lf 876643)) (node (node (lf 110512261243017) (lf 876579) (lf 110512261243017) (lf 110512261243017)) (lf 385069) (lf 127007486189767) (lf 2089087)) (node (node (lf 10537312403) (lf 1597547) (lf 10537312403) (lf 10537312403)) (lf 106114751783057) (lf 13893165199) (lf 3408169)) (node (lf 12550627475) (lf 101717107974313) (lf 14967070875) (lf 3342675))) (node (node (node (lf 13221798021) (lf 100065759117336) (lf 13221798021) (lf 13221798021)) (lf 8412526040113556504708) (lf 1581121) (lf 69826438291503)) (node (node (lf 918828892453707908) (lf 126455112319016) (lf 918828892453707908) (lf 918828892453707908)) (lf 1053944579064430754) (lf 57729796874309) (lf 3187075)) (node (node (lf 30238247673863) (lf 15772336214) (lf 30238247673863) (lf 30238247673863)) (lf 3959857203) (lf 14027399313) (lf 3375413)) (node (lf 14966595739) (lf 136902151184553) (lf 17114587343) (lf 3309923))) (node (node (node (lf 13356032135) (lf 12215091254) (lf 13356032135) (lf 13356032135)) (lf 127005875314855) (lf 811075) (lf 1958065)) (node (node (lf 82209907429036952849055752) (lf 139650057355316) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8707709976289488437388) (lf 972888033719779464) (lf 3178761)) (node (node (lf 118209782145171) (lf 17047683198) (lf 118209782145171) (lf 118209782145171)) (lf 11363464594523139899412) (lf 118761350267028) (lf 3309887)) (node (lf 35736342700049) (lf 12819325083) (lf 13134568224772871192612) (lf 3244399)))) (node (node (node (node (lf 155655) (lf 3359103) (lf 155655) (lf 155655)) (lf 1368227) (lf 864795044787683500) (lf 130857387704518)) (node (node (lf 92919001325703) (lf 548899) (lf 92919001325703) (lf 92919001325703)) (lf 101716168335525) (lf 47834058006599) (lf 16711876792)) (node (node (lf 12013756563) (lf 16644571200) (lf 12013756563) (lf 12013756563)) (lf 35737416622121) (lf 5436465223) (lf 3490073)) (node (lf 6789122479188201341064) (lf 1396149973036613654) (lf 16711885015) (lf 3457353))) (node (node (node (lf 4630585349) (lf 109960827043856) (lf 4630585349) (lf 4630585349)) (lf 125905692598437) (lf 106115691372719) (lf 1925347)) (node (node (lf 7379454317793767399558) (lf 2031651) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 876591) (lf 127007083520135) (lf 1720444884026638398)) (node (node (lf 10537345173) (lf 17046683715) (lf 10537345173) (lf 10537345173)) (lf 97318390276241) (lf 8781650092566125265038) (lf 3522857)) (node (lf 88521223397517) (lf 106115288719513) (lf 1826911) (lf 3473751))) (node (node (node (lf 2617319431) (lf 109961363914776) (lf 2617319431) (lf 2617319431)) (lf 30239321546759) (lf 1441187619047702560) (lf 16040911055)) (node (node (lf 9731956871) (lf 139649252048936) (lf 9731956871) (lf 9731956871)) (lf 7315267629) (lf 12101532530700077023300) (lf 3252619)) (node (node (lf 47832446984199) (lf 15301697636) (lf 47832446984199) (lf 47832446984199)) (lf 92484965266054652776169490) (lf 1761491) (lf 3506485)) (node (lf 12819062935) (lf 9150449853405433594024) (lf 663585) (lf 3457381))) (node (node (node (lf 22541666164743) (lf 13423050824) (lf 22541666164743) (lf 22541666164743)) (lf 127005338427527) (lf 1859779) (lf 130857723101360)) (node (node (lf 114910844559501) (lf 109963377180726) (lf 114910844559501) (lf 114910844559501)) (lf 7449485359) (lf 181426532761666) (lf 3326223)) (node (lf 118209782145159) (lf 101716973740181) (lf 52232641470487) (lf 3440961)) (node (lf 10805813401) (lf 9224227824150620029082) (lf 129757741859012) (lf 3482023)))) (node (node (node (node (lf 1106053) (lf 3506559) (lf 1106053) (lf 1106053)) (lf 29140078370853) (lf 1564735) (lf 1071983720075411622)) (node (node (lf 92918464454789) (lf 13422362659) (lf 92918464454789) (lf 92918464454789)) (lf 101716168335497) (lf 47833655336967) (lf 8523833403)) (node (node (lf 29138736029715) (lf 14362001475) (lf 29138736029715) (lf 29138736029715)) (lf 26941055115281) (lf 7449731143) (lf 3178789)) (node (lf 7969822190145161576584) (lf 105015642841255) (lf 136903762043033) (lf 3195211))) (node (node (node (lf 9463472261) (lf 9664552976) (lf 9463472261) (lf 9463472261)) (lf 99517413499013) (lf 12819325111) (lf 1639370194860933164)) (node (node (lf 95118293082253) (lf 98967321215016) (lf 95118293082253) (lf 95118293082253)) (lf 1417379) (lf 127008023044231) (lf 17114718399)) (node (node (lf 99516339626117) (lf 126457259802696) (lf 99516339626117) (lf 99516339626117)) (lf 11879686289) (lf 5436416017) (lf 3260715)) (node (lf 6936696433977169445004) (lf 136901614297241) (lf 69825364418639) (lf 3318163))) (node (node (node (lf 4765048839) (lf 10201423896) (lf 4765048839) (lf 4765048839)) (lf 56628540137479) (lf 12953575609) (lf 140203773452495)) (node (node (lf 11745222791) (lf 13087703092) (lf 11745222791) (lf 11745222791)) (lf 11879686309) (lf 12101532530700077006856) (lf 3326211)) (node (node (lf 100615582834835) (lf 15435915366) (lf 100615582834835) (lf 100615582834835)) (lf 12550856883) (lf 14430134419) (lf 3424567)) (node (lf 14966513807) (lf 9150449853405299277976) (lf 106993846205060452603936802) (lf 3424615))) (node (node (node (lf 22541129293829) (lf 1278059) (lf 22541129293829) (lf 22541129293829)) (lf 8486285992611741450374) (lf 1459221259480481796) (lf 811091)) (node (node (lf 7674638256168252850316) (lf 12214689846) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7449600047) (lf 1695939) (lf 3277077)) (node (lf 13745439023113) (lf 103915996881045) (lf 1540282755446358038) (lf 3547567)) (node (lf 12953329817) (lf 4094124085) (lf 129757741613220) (lf 3539315)))) (node (node (node (node (lf 1335431) (lf 9663963152) (lf 1335431) (lf 1335431)) (lf 55528894308389) (lf 69823350956087) (lf 57731139051561)) (node (node (lf 110512261111941) (lf 15301640227) (lf 110512261111941) (lf 110512261111941)) (lf 792726454291169416) (lf 56630687883271) (lf 1144052309766652090)) (node (node (lf 86321931657363) (lf 15435874371) (lf 86321931657363) (lf 86321931657363)) (lf 11215908654132681342992) (lf 14966989007) (lf 3227943)) (node (lf 12550643867) (lf 828762948696850582) (lf 136903761928345) (lf 3342667))) (node (node (node (lf 11074117765) (lf 10200834072) (lf 11074117765) (lf 11074117765)) (lf 6641602578041397330052) (lf 140200551833775) (lf 130307497500845)) (node (node (lf 112710479093893) (lf 13087604776) (lf 112710479093893) (lf 112710479093893)) (lf 1532079) (lf 1646665) (lf 2089153)) (node (node (lf 6641530511650192507012) (lf 139651399532616) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12953460881) (lf 14027448465) (lf 3211569)) (node (lf 846763051944411276) (lf 101716973658265) (lf 17114587355) (lf 3473761))) (node (node (node (lf 11208351879) (lf 1277987) (lf 11208351879) (lf 11208351879)) (lf 100617059377319) (lf 1597507) (lf 9372022478413690945710)) (node (node (lf 44532435656713) (lf 126455917625396) (lf 44532435656713) (lf 44532435656713)) (lf 15906218149) (lf 119310502125705) (lf 3482023)) (node (node (lf 100615582834823) (lf 2031723) (lf 100615582834823) (lf 100615582834823)) (lf 1482805) (lf 14161584277) (lf 3359035)) (node (lf 999903581619568782) (lf 12819341499) (lf 59930430971941) (lf 3178861))) (node (node (node (lf 22541666230281) (lf 11274616867) (lf 22541666230281) (lf 22541666230281)) (lf 57727649128487) (lf 15369576645) (lf 2056419)) (node (node (lf 3422724115) (lf 12885450816) (lf 3422724115) (lf 3422724115)) (lf 12819226791) (lf 1053962173398220994) (lf 3227927)) (node (lf 1261025489527685128) (lf 846776247694688404) (lf 122610110881991) (lf 3342661)) (node (lf 106113677893777) (lf 4094074925) (lf 61029808365607) (lf 3219847))))) (node (node (node (node (node (lf 155653) (lf 3473789) (lf 155653) (lf 155653)) (lf 417827) (lf 106115557138589) (lf 13208364209366475784230)) (node (node (lf 84122371432583) (lf 12215148598) (lf 84122371432583) (lf 84122371432583)) (lf 10920940892388331929608) (lf 15369543813) (lf 1728691)) (node (node (lf 12013707411) (lf 126456722931776) (lf 12013707411) (lf 12013707411)) (lf 16040452239) (lf 15906480269) (lf 3408153)) (node (lf 101715094446217) (lf 1396149973036711974) (lf 999917878962077846) (lf 3375433))) (node (node (node (lf 1089541) (lf 105562780467216) (lf 1089541) (lf 1089541)) (lf 88255274414894044026257412) (lf 11732696719070832541742) (lf 1007723)) (node (node (lf 6198790635083801870468) (lf 1925155) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 368675) (lf 113812943986823) (lf 1720444884832075870)) (node (node (lf 12147925139) (lf 1925315) (lf 12147925139) (lf 12147925139)) (lf 12953460911) (lf 16040845519) (lf 3424553)) (node (lf 14698111123) (lf 101717107974297) (lf 14698569883) (lf 3359063))) (node (node (node (lf 7231862348606289805445) (lf 105563317338136) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1368103) (lf 35738356260913) (lf 13503516619794991923246)) (node (node (lf 1171471) (lf 11275165736) (lf 1171471) (lf 1171471)) (lf 1417261) (lf 44535120437257) (lf 3195139)) (node (node (lf 47830433718279) (lf 16644751446) (lf 47830433718279) (lf 47830433718279)) (lf 3557187603) (lf 1728595) (lf 3391797)) (node (lf 10805764239) (lf 136902151184537) (lf 1144036915530088654) (lf 3375461))) (node (node (node (lf 7305658333200028598407) (lf 12886179904) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 127004935774343) (lf 1614019) (lf 1941713)) (node (node (lf 97316510998665) (lf 105565330604086) (lf 97316510998665) (lf 97316510998665)) (lf 1433647) (lf 972891882211819656) (lf 3211529)) (node (lf 12282159239) (lf 1387141674136010772) (lf 14094467220) (lf 3350935)) (node (lf 2214797329) (lf 16845889723) (lf 13134568226422339960868) (lf 3285391)))) (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (lf 1466531) (lf 864795044787683484) (lf 130857387704486)) (node (node (lf 110511187370119) (lf 1597475) (lf 110511187370119) (lf 110511187370119)) (lf 92919941079177) (lf 56630151028807) (lf 2056315)) (node (node (lf 14161240211) (lf 139650862661696) (lf 14161240211) (lf 14161240211)) (lf 26941189333009) (lf 6376005711) (lf 3522841)) (node (lf 7969714099905612644488) (lf 101717107957927) (lf 14564384921) (lf 3490121))) (node (node (node (lf 2483200005) (lf 117657408552976) (lf 2483200005) (lf 2483200005)) (lf 99517145063557) (lf 12953575607) (lf 2056427)) (node (node (lf 7379454317793767399556) (lf 2031779) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 876603) (lf 127008023109831) (lf 17114816751)) (node (node (lf 99516071190661) (lf 17047249022) (lf 99516071190661) (lf 99516071190661)) (lf 11879686313) (lf 1712209) (lf 3162411)) (node (lf 86322065875085) (lf 136902151184567) (lf 6376054863) (lf 3490135))) (node (node (node (lf 4764803079) (lf 117657945423896) (lf 4764803079) (lf 4764803079)) (lf 56628540153895) (lf 1441187619047604256) (lf 16040911023)) (node (node (lf 96216999387271) (lf 100067638165556) (lf 96216999387271) (lf 96216999387271)) (lf 3020201997) (lf 12101424440460528091144) (lf 3260675)) (node (node (lf 10256632912558071889926) (lf 15772450916) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 12282405043) (lf 1794259) (lf 3522869)) (node (lf 14966546583) (lf 9150449853405433594008) (lf 193520355377184) (lf 3539301))) (node (node (node (lf 40133852209159) (lf 14362574934) (lf 40133852209159) (lf 40133852209159)) (lf 127005875298439) (lf 1613893) (lf 1007715)) (node (node (lf 6493974569610265067656) (lf 117659958689846) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4228243495) (lf 1695949) (lf 3457297)) (node (lf 7896026202252887867526) (lf 103915996995749) (lf 47834326425623) (lf 3473729)) (node (lf 10805813393) (lf 1548349) (lf 129757741858980) (lf 3359091)))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (lf 24741763391493) (lf 35738356244535) (lf 57731273498697)) (node (node (lf 110510650499205) (lf 13423108168) (lf 110510650499205) (lf 110510650499205)) (lf 101716168319113) (lf 56629748359175) (lf 17114816731)) (node (node (lf 29138736029701) (lf 14362894422) (lf 29138736029701) (lf 29138736029701)) (lf 35737416605713) (lf 7449862223) (lf 3309861)) (node (lf 7969822190145161560200) (lf 105015642742935) (lf 16711885001) (lf 3244363))) (node (node (node (lf 10000343173) (lf 16644177936) (lf 10000343173) (lf 10000343173)) (lf 125906229502117) (lf 140200551866551) (lf 15906676941)) (node (node (lf 112710479126669) (lf 100066832859176) (lf 112710479126669) (lf 112710479126669)) (lf 1532077) (lf 7896134315035445444742) (lf 1148555359906676926)) (node (node (lf 10537312389) (lf 13422649416) (lf 10537312389) (lf 10537312389)) (lf 106114751733905) (lf 1513254010252492816) (lf 3309867)) (node (lf 720662262378037388) (lf 106115288703145) (lf 1576329145188270158) (lf 3375457))) (node (node (node (lf 10134560903) (lf 15771828248) (lf 10134560903) (lf 10134560903)) (lf 88858040197222780681601030) (lf 12953559225) (lf 140203773452463)) (node (node (lf 13892706439) (lf 109963242962996) (lf 13892706439) (lf 13892706439)) (lf 12685025453) (lf 114912455614661) (lf 3350935)) (node (node (lf 10268893319) (lf 15772467302) (lf 10268893319) (lf 10268893319)) (lf 12282388627) (lf 14698569875) (lf 3473719)) (node (lf 855771900466610318) (lf 4228358203) (lf 15504023779) (lf 3457383))) (node (node (node (lf 22541666164741) (lf 1925276) (lf 22541666164741) (lf 22541666164741)) (lf 8486322024707295297670) (lf 13758963909) (lf 811059)) (node (node (lf 7674638256168252850312) (lf 15772074038) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879702695) (lf 1794255) (lf 3293461)) (node (lf 10330320810210796666888) (lf 846777897163571364) (lf 1540278906820018198) (lf 3178821)) (node (lf 12953329809) (lf 35738221977645) (lf 1892455) (lf 3252619)))) (node (node (node (node (lf 1597575) (lf 10939924496) (lf 1597575) (lf 1597575)) (lf 55528088969221) (lf 69823350956079) (lf 1925227)) (node (node (lf 92919001391241) (lf 15302156388) (lf 92919001391241) (lf 92919001391241)) (lf 828755251310133384) (lf 98530627489893313900199942) (lf 1007725)) (node (node (lf 99516071190675) (lf 15436636262) (lf 99516071190675) (lf 99516071190675)) (lf 106114751783081) (lf 16040730831) (lf 3309863)) (node (lf 14698127515) (lf 855785096552431766) (lf 1117012018962432152) (lf 3457359))) (node (node (node (lf 13221601413) (lf 10939990040) (lf 13221601413) (lf 13221601413)) (lf 8412526040113757855906) (lf 17114325175) (lf 1067481769849749676)) (node (node (lf 112711552966797) (lf 109962437656616) (lf 112711552966797) (lf 112711552966797)) (lf 1925295) (lf 40136939708425) (lf 2040001)) (node (node (lf 1237015) (lf 125358687682646) (lf 1237015) (lf 1237015)) (lf 7084346957107568115856) (lf 14027432137) (lf 3309873)) (node (lf 846764701413179532) (lf 136901614280873) (lf 140202699579599) (lf 3490145))) (node (node (node (lf 13355835527) (lf 1335452) (lf 13355835527) (lf 13355835527)) (lf 96218610196615) (lf 565315) (lf 1958125)) (node (node (lf 44533509398537) (lf 12080472116) (lf 44533509398537) (lf 44533509398537)) (lf 12684992653) (lf 114912455598217) (lf 3514795)) (node (node (lf 118209782161559) (lf 2031851) (lf 118209782161559) (lf 118209782161559)) (lf 1387141674136125476) (lf 14564237461) (lf 3391803)) (node (lf 999903581619536014) (lf 12685107379) (lf 13134568226422340206660) (lf 3309933))) (node (node (node (lf 40133852274697) (lf 11275624488) (lf 40133852274697) (lf 40133852274697)) (lf 57727649128457) (lf 13490495621) (lf 2056403)) (node (node (lf 1812127763) (lf 13087801408) (lf 1812127763) (lf 1812127763)) (lf 11745419407) (lf 14027432133) (lf 3277079)) (node (lf 1261025489527668744) (lf 846777897163456660) (lf 119311441649815) (lf 3211591)) (node (lf 864779649611399312) (lf 106115557187765) (lf 61029808136231) (lf 3375485))))) (node (node (node (node (node (lf 286725) (lf 3506557) (lf 286725) (lf 286725)) (lf 811043) (lf 106115557073053) (lf 127008828350631)) (node (node (lf 92918464454791) (lf 12885426211) (lf 92918464454791) (lf 92918464454791)) (lf 10920940892388331913224) (lf 8412634141899923931268) (lf 137454121795762)) (node (node (lf 14161191059) (lf 12885778496) (lf 14161191059) (lf 14161191059)) (lf 8781505959783715618958) (lf 1062963875027648652) (lf 3424537)) (node (lf 101715631349897) (lf 1396149973036711958) (lf 999917328870719638) (lf 3408201))) (node (node (node (lf 1409359877) (lf 9664225296) (lf 1409359877) (lf 1409359877)) (lf 99517413531813) (lf 106115691405495) (lf 1941739)) (node (node (lf 7379382255801213173892) (lf 1335403) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 483373) (lf 127008023060679) (lf 1720444884832075838)) (node (node (lf 86321931657349) (lf 2031683) (lf 86321931657349) (lf 86321931657349)) (lf 11879702673) (lf 14966972559) (lf 3457321)) (node (lf 981886983818403986) (lf 136901614297269) (lf 16846119067) (lf 3408215))) (node (node (node (lf 1105927) (lf 10201096216) (lf 1105927) (lf 1105927)) (lf 30239724216359) (lf 35738356162593) (lf 13503584176538449985582)) (node (node (lf 1215997189231337478) (lf 15771959336) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 3288703013) (lf 57729259970569) (lf 3219847)) (node (node (lf 47832447000599) (lf 139652339056726) (lf 47832447000599) (lf 47832447000599)) (lf 3959873587) (lf 5839151123) (lf 3424565)) (node (lf 14966595735) (lf 136901614182553) (lf 778321) (lf 3391845))) (node (node (node (lf 1122313) (lf 1278019) (lf 1122313) (lf 1122313)) (lf 100617059360903) (lf 1630403) (lf 1941681)) (node (node (lf 114908697043081) (lf 12214362166) (lf 114908697043081) (lf 114908697043081)) (lf 3288719399) (lf 972891882211803272) (lf 3227913)) (node (lf 14429642887) (lf 103916265447603) (lf 14497120404) (lf 3375425)) (node (lf 4362346521) (lf 12550824091) (lf 125909316706469) (lf 3309935)))) (node (node (node (node (lf 548883) (lf 3408255) (lf 548883) (lf 548883)) (lf 1859747) (lf 864795044787617948) (lf 127008761233574)) (node (node (lf 110512261111943) (lf 1335363) (lf 110512261111943) (lf 110512261111943)) (lf 101716705222823) (lf 43435608825863) (lf 1040507)) (node (node (lf 7748434236364146507923) (lf 13422362691) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416622097) (lf 7449747535) (lf 3195163)) (node (lf 7969822190145161576596) (lf 105015777091751) (lf 136903762043081) (lf 3539273))) (node (node (node (lf 4630683653) (lf 125353990062096) (lf 4630683653) (lf 4630683653)) (lf 125906229469349) (lf 12953575599) (lf 1941613)) (node (node (lf 86321394720901) (lf 17046683683) (lf 86321394720901) (lf 86321394720901)) (lf 10994736881380318609442) (lf 118211393151111) (lf 17114816735)) (node (node (lf 10268876933) (lf 117661166649416) (lf 10268876933) (lf 10268876933)) (lf 106114751766673) (lf 5436465225) (lf 3195179)) (node (lf 103914386186381) (lf 101717107875993) (lf 8523604055) (lf 3539287))) (node (node (node (lf 2617434119) (lf 125354526933016) (lf 2617434119) (lf 2617434119)) (lf 56627600613383) (lf 1441187618913386528) (lf 17114718415)) (node (node (lf 11745239183) (lf 105565196386356) (lf 11745239183) (lf 11745239183)) (lf 7315234853) (lf 12101532526851584983048) (lf 3293443)) (node (node (lf 10256777044238822162438) (lf 16644866148) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 12550840499) (lf 1728659) (lf 3359031)) (node (lf 12819062927) (lf 9150418326558640242840) (lf 1859683) (lf 3359079))) (node (node (node (lf 40134925950983) (lf 15302099044) (lf 40134925950983) (lf 40134925950983)) (lf 6715398561535624495238) (lf 55530236715013) (lf 1007699)) (node (node (lf 7674566190327676371080) (lf 125356540198966) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7449468967) (lf 1679555) (lf 3178773)) (node (lf 1253401) (lf 103916265447589) (lf 52232641372183) (lf 3506497)) (node (lf 12953329821) (lf 35738222026805) (lf 125909249589412) (lf 3391859)))) (node (node (node (node (lf 1597573) (lf 83572547584016) (lf 1597573) (lf 1597573)) (lf 55528357437477) (lf 69823350956091) (lf 57731273498665)) (node (node (lf 92919001325701) (lf 14362001443) (lf 92919001325701) (lf 92919001325701)) (lf 6789194545579406164104) (lf 56630687948871) (lf 17114816699)) (node (node (lf 1243006692703223812) (lf 15301640259) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 35737416572945) (lf 100949364644900102929432590) (lf 3326245)) (node (lf 18924920850) (lf 855785096552530086) (lf 14564270233) (lf 3260747))) (node (node (node (lf 11074084997) (lf 139647641436176) (lf 11074084997) (lf 11074084997)) (lf 125905692565637) (lf 17114325179) (lf 15906676909)) (node (node (lf 112711552868493) (lf 105564391079976) (lf 112711552868493) (lf 112711552868493)) (lf 1925293) (lf 8486430125394151096454) (lf 2089209)) (node (node (lf 12147990677) (lf 15772221512) (lf 12147990677) (lf 12147990677)) (lf 12953460905) (lf 14027448521) (lf 3326251)) (node (lf 846764701413228692) (lf 106115288703129) (lf 140202699612375) (lf 3408225))) (node (node (node (lf 11208302727) (lf 16644243480) (lf 11208302727) (lf 11208302727)) (lf 88859811084653856798556166) (lf 12953559201) (lf 131407143362735)) (node (node (lf 927837190414786694) (lf 117659824472116) (lf 927837190414786694) (lf 927837190414786694)) (lf 12684992677) (lf 119310502125765) (lf 3416479)) (node (node (lf 12282175639) (lf 16644882534) (lf 12282175639) (lf 12282175639)) (lf 12550824083) (lf 14564352197) (lf 3506487)) (node (lf 999887088542466190) (lf 4094124083) (lf 8634112179769926238370) (lf 3506535))) (node (node (node (lf 40133852209157) (lf 2031772) (lf 40133852209157) (lf 40133852209157)) (lf 1384489) (lf 125907840344261) (lf 679987)) (node (node (lf 7674638256168252833928) (lf 16644489270) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819243183) (lf 1925327) (lf 3326229)) (node (lf 1261025489527685140) (lf 846777897163571348) (lf 1540282755446259734) (lf 3227973)) (node (lf 88521223381137) (lf 4362575925) (lf 61029942616163) (lf 3449251)))) (node (node (node (node (lf 1335443) (lf 92368640737296) (lf 1335443) (lf 1335443)) (lf 55528894341157) (lf 69823216705591) (lf 893035)) (node (node (lf 110511187435657) (lf 15435874339) (lf 110511187435657) (lf 110511187435657)) (lf 828759099802173576) (lf 98531217785703672605851654) (lf 892989)) (node (node (lf 10268876947) (lf 876611) (lf 10268876947) (lf 10268876947)) (lf 97318524493969) (lf 14966972615) (lf 3326247)) (node (lf 120407060603027) (lf 855784546461073558) (lf 14967070931) (lf 3178833))) (node (node (node (lf 11074183301) (lf 92369177608216) (lf 11074183301) (lf 11074183301)) (lf 8412490009117514285188) (lf 17114325167) (lf 1957999)) (node (node (lf 918820095555379332) (lf 117659019165736) (lf 918820095555379332) (lf 918820095555379332)) (lf 1532067) (lf 57729796874311) (lf 17047683264)) (node (node (lf 30238247673875) (lf 126458199326806) (lf 30238247673875) (lf 30238247673875)) (lf 1466419) (lf 114912724066449) (lf 3326257)) (node (lf 10805797015) (lf 136901614280857) (lf 14967038159) (lf 3514795))) (node (node (node (lf 11208417415) (lf 11275567144) (lf 11208417415) (lf 11208417415)) (lf 127005338443943) (lf 581699) (lf 16040960177)) (node (node (lf 82209907429036952849072140) (lf 15772057652) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 15906349229) (lf 972891882211819716) (lf 3547567)) (node (node (lf 12282159251) (lf 17046683755) (lf 12282159251) (lf 12282159251)) (lf 1387141674136125460) (lf 14497235140) (lf 3211583)) (node (lf 999903581216882830) (lf 12685107355) (lf 13134568226422340206628) (lf 3342701))) (node (node (node (lf 40134926016521) (lf 12080021539) (lf 40134926016521) (lf 40134926016521)) (lf 10920688686960707141640) (lf 125907571875973) (lf 2056371)) (node (node (lf 5570224147) (lf 109964048269376) (lf 5570224147) (lf 5570224147)) (lf 16040452263) (lf 15906513101) (lf 3293463)) (node (lf 101715094462613) (lf 1499191) (lf 999917878962176198) (lf 3227975)) (node (lf 1335331) (lf 106115557187741) (lf 13208364209916567371846) (lf 3391869))))) (node (node (node (node (node (lf 548869) (lf 3539325) (lf 548869) (lf 548869)) (lf 1351843) (lf 103915996946589) (lf 131407143297191)) (node (node (lf 110510650499207) (lf 12886237248) (lf 110510650499207) (lf 110510650499207)) (lf 97318121824421) (lf 1630279) (lf 16711884985)) (node (node (lf 14161207443) (lf 15772155968) (lf 14161207443) (lf 14161207443)) (lf 1450033) (lf 1695823) (lf 3473689)) (node (lf 119309428072601) (lf 1396146124410372118) (lf 14564384969) (lf 3424585))) (node (node (node (lf 2483101701) (lf 13087408144) (lf 2483101701) (lf 2483101701)) (lf 95119098552453) (lf 12953575611) (lf 1958123)) (node (node (lf 7379454317793297612932) (lf 1925283) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 385059) (lf 118210990497927) (lf 1720444884831944766)) (node (node (lf 99516339658901) (lf 2031811) (lf 99516339658901) (lf 99516339658901)) (lf 106114751766697) (lf 16040714383) (lf 3506473)) (node (lf 88521223397525) (lf 106115288719529) (lf 1126021967331868826) (lf 3424599))) (node (node (node (lf 1543577607) (lf 13087473688) (lf 1543577607) (lf 1543577607)) (lf 56628003282983) (lf 1441187619047702576) (lf 17114718439)) (node (node (lf 1216014783430647814) (lf 16644374568) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 4094042157) (lf 57729796874249) (lf 3227907)) (node (node (lf 47832446984211) (lf 126459138850916) (lf 47832446984211) (lf 47832446984211)) (lf 3691405331) (lf 1522263958621798418) (lf 3473717)) (node (lf 14966595727) (lf 7084382990303170461848) (lf 778273) (lf 3424613))) (node (node (node (lf 13745036271623) (lf 1597596) (lf 13745036271623) (lf 13745036271623)) (lf 127005875364007) (lf 1728707) (lf 1712305)) (node (node (lf 97317584773261) (lf 13087719478) (lf 97317584773261) (lf 97317584773261)) (lf 4228259887) (lf 647235) (lf 3244303)) (node (lf 14429905047) (lf 101716973740197) (lf 1761367) (lf 3408193)) (node (lf 4362346513) (lf 16845856923) (lf 130307497435301) (lf 3342703)))) (node (node (node (node (lf 9518817198302440767492) (lf 3441023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1351717) (lf 864795044384964764) (lf 130857387475110)) (node (node (lf 84122371432581) (lf 1597603) (lf 84122371432581) (lf 84122371432581)) (lf 97318121824393) (lf 56630687899719) (lf 1007675)) (node (node (lf 1220629) (lf 13423370312) (lf 1220629) (lf 1220629)) (lf 35737416605737) (lf 6375989319) (lf 3326235)) (node (lf 7969822186296669536392) (lf 101717107859607) (lf 119311441666201) (lf 3162443))) (node (node (node (lf 4630814725) (lf 126453501706256) (lf 4630814725) (lf 4630814725)) (lf 125905424130181) (lf 17114341567) (lf 7315693613)) (node (node (lf 112709673787525) (lf 17046986878) (lf 112709673787525) (lf 112709673787525)) (lf 1433773) (lf 127007486173319) (lf 17114816703)) (node (node (lf 12147957909) (lf 125357748158536) (lf 12147957909) (lf 12147957909)) (lf 12953460909) (lf 5436465169) (lf 3244331)) (node (lf 103914386137229) (lf 136901614297257) (lf 8523604047) (lf 3211615))) (node (node (node (lf 4764917767) (lf 126454038577176) (lf 4764917767) (lf 4764917767)) (lf 56628540203047) (lf 106115691421881) (lf 17114718383)) (node (node (lf 13892722831) (lf 12080144436) (lf 13892722831) (lf 13892722831)) (lf 7315365933) (lf 12101532530700077023240) (lf 3318163)) (node (node (lf 10268893331) (lf 139653278580836) (lf 10268893331) (lf 10268893331)) (lf 12148170899) (lf 14698602707) (lf 3408183)) (node (lf 14966546575) (lf 9150449853405433495704) (lf 6913040483) (lf 3408231))) (node (node (node (lf 13745036271621) (lf 15436316774) (lf 13745036271621) (lf 13745036271621)) (lf 8486322024707362447522) (lf 1459205866317692932) (lf 1007667)) (node (node (lf 7674638247921714299016) (lf 126456051843126) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4228243471) (lf 1794253) (lf 3227925)) (node (lf 18143619768341) (lf 101716973625493) (lf 1540282755446358086) (lf 3522881)) (node (lf 10805780625) (lf 4362575931) (lf 1062975421309026468) (lf 3506547)))) (node (node (node (node (lf 1204359) (lf 10470162448) (lf 1204359) (lf 1204359)) (lf 29139809902597) (lf 35738356211759) (lf 57731273269289)) (node (node (lf 110511187370117) (lf 14362632278) (lf 110511187370117) (lf 110511187370117)) (lf 828759099802173604) (lf 47834057990151) (lf 16846119099)) (node (node (lf 1243022085866012676) (lf 15302418532) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 11215841098488869093392) (lf 14027448519) (lf 3211559)) (node (lf 10537361555) (lf 855785096552530070) (lf 16711884953) (lf 3293515))) (node (node (node (lf 13221568645) (lf 10470227992) (lf 13221568645) (lf 13221568645)) (lf 125906229436549) (lf 12819292335) (lf 15906480301)) (node (node (lf 95118293049477) (lf 11274838056) (lf 95118293049477) (lf 95118293049477)) (lf 1433763) (lf 8486466157489704943750) (lf 17114800321)) (node (node (lf 12147925125) (lf 16644636744) (lf 12147925125) (lf 12147925125)) (lf 11879653521) (lf 114912858284177) (lf 3178801)) (node (lf 846764701413228684) (lf 136902151184565) (lf 14967070935) (lf 3440993))) (node (node (node (lf 13355786375) (lf 139648178307096) (lf 13355786375) (lf 13355786375)) (lf 88859811120685952352403462) (lf 7121298999747529801888) (lf 140203773255855)) (node (node (lf 1187857) (lf 125356405981236) (lf 1187857) (lf 1187857)) (lf 11611185293) (lf 110514274869385) (lf 3449251)) (node (node (lf 14429659287) (lf 139653412798566) (lf 14429659287) (lf 14429659287)) (lf 6863008549520194945170) (lf 14564352149) (lf 3522871)) (node (lf 999903581619568790) (lf 94905178124558541550665754) (lf 1876069) (lf 3539303))) (node (node (node (lf 40134925950981) (lf 17046929534) (lf 40134925950981) (lf 40134925950981)) (lf 26940786663461) (lf 112713432342661) (lf 1666398938913718322)) (node (node (lf 1543675923) (lf 139650191573046) (lf 1543675923) (lf 1543675923)) (lf 16040468655) (lf 1794243) (lf 3211543)) (node (lf 1261021641035644936) (lf 828761849185206420) (lf 12617996332616565440534) (lf 3293509)) (node (lf 106113677893785) (lf 4362575917) (lf 57731273252903) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 98965710602256) (lf 1597587) (lf 1597587)) (lf 55528894275589) (lf 69823216672815) (lf 909419)) (node (node (lf 110512261177481) (lf 15436374118) (lf 110512261177481) (lf 110512261177481)) (lf 828759099802157192) (lf 118211393167559) (lf 208915397443644)) (node (node (lf 99516339626131) (lf 1925187) (lf 99516339626131) (lf 99516339626131)) (lf 11879702697) (lf 16040714439) (lf 3375401)) (node (lf 120409073885339) (lf 106115288719541) (lf 16846151899) (lf 3211601))) (node (node (node (lf 13221666949) (lf 98966247473176) (lf 13221666949) (lf 13221666949)) (lf 8412526037914533249156) (lf 9371810785588751548590) (lf 69826438291535)) (node (node (lf 918828891648401540) (lf 125355600674856) (lf 918828891648401540) (lf 918828891648401540)) (lf 1925307) (lf 44535120453641) (lf 3162371)) (node (node (lf 47830433718291) (lf 14362173526) (lf 47830433718291) (lf 47830433718291)) (lf 3691421747) (lf 14027432081) (lf 3309875)) (node (lf 12819112091) (lf 106115288604825) (lf 17114587351) (lf 3539297))) (node (node (node (lf 13355901063) (lf 12080873524) (lf 13355901063) (lf 13355901063)) (lf 100616656707719) (lf 680003) (lf 1958097)) (node (node (lf 82209907429036952849072136) (lf 16644472884) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 15906218125) (lf 936859236700815496) (lf 3383707)) (node (node (lf 14429642899) (lf 17047576702) (lf 14429642899) (lf 14429642899)) (lf 1387137825643986964) (lf 14497235092) (lf 3277119)) (node (lf 1318945) (lf 16845873339) (lf 13134550210374361710628) (lf 3211631))) (node (node (node (lf 40134926082057) (lf 12080930868) (lf 40134926082057) (lf 40134926082057)) (lf 10920940892388331929636) (lf 15369609413) (lf 1859795)) (node (node (lf 10134659219) (lf 117660629778496) (lf 10134659219) (lf 10134659219)) (lf 12819226767) (lf 15906480325) (lf 3326231)) (node (lf 101715094462601) (lf 34638307680295) (lf 999917878962176150) (lf 3293511)) (node (lf 303139) (lf 103916399665309) (lf 13208364209916567371814) (lf 3416479))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ba4b1c48f0add 0x3a4b2c4950b56 0x1eda4b3c1470292 0xdea4b4c7050fea) (w 0x25ae0988231080e 0x1a9a4b6c34b072d 0x19b4353496f8d1a 0x1f163ff87c492e3)) (q (w 0x1c0436f87a30ae9 0x2fa4bac17912e7 0xed41ba49778a02 0x25ee2dd857c92f3) (w 0x1e0c4bec80b0f45 0xe1a4c0c57512ff 0x1f4c3aa86010ce6 0x1ea43d586d90db6))) (q (q (w 0x123c30b824b0aea 0x260e405874c8db3 0x5d41c289858e02 0x1ffc3fe4987867e) (w 0x262e28081b89313 0xab420f82450705 0x1b24388872f0442 0x3c35f86c70d82)) (q (w 0xc0e18180d4931b 0x1c024c7c6810c15 0x264e2b8899192fa 0x1d54353866f0709) (w 0x1eac36b86db101e 0x19d42b849958f4e 0xfc0908020932f 0xe124ccc55d0abe)))) (q (q (q (w 0x55c2bf499b867e 0x267e4058808933b 0x47c0d849a18ff6 0x54c01041b1832e) (w 0x11ec2b049a3829e 0x6924d3c137134b 0x22d24d4c35306a2 0xb024d5c909078a)) (q (w 0x642213c427085a 0x173c2fe49ad83e2 0x237c2c988d2935f 0x24242c988fc9363) (w 0x165c2ca89369367 0x21542c98848936b 0x4bc2af49b7936a 0x26ee3ff87669373))) (q (q (w 0x1e424dec3c31355 0xefc46349bf8ff2 0x1eca4d5c9ab137a 0x172c40489bd9016) (w 0x1b7c3f586769383 0xee41de88c68fd7 0x1d163fa87448773 0x270e3e987e90f51)) (q (w 0xe6a4e2c9830e81 0x10ec1cb49c78876 0x26f64de87a29393 0x1db43ddc7bd0f75) (w 0x27364dd87429397 0x21524e7c4a50b01 0x26ac41e88430782 0x274e33686a293a3))))) (q (q (q (q (w 0x1ed24eac6db1021 0x11cc2ae49d78ffe 0x22c41e288de93b3 0x252c16043b98772) (w 0x276e1038225045a 0x1a9a4eec4a70b05 0x202c3b249df8832 0x1c363fc870c93c3)) (q (w 0x1d9237bc6f70295 0x7a40e949e39306 0x279e11282c093cb 0xb024f4c12f10bd) (w 0x11cc2b24327864e 0x27b60f481d493d7 0x237a4f7c74d0705 0x1b3c37e49f1825e))) (q (q (w 0x1bf64f1844a8d9f 0x13a439987b10f2d 0x193c16049f3855a 0xd3c1ba49f58c4e) (w 0x824fcc12313ef 0x129c01049fb8246 0x27fe112837a93fb 0x1cd615686d30e69)) (q (w 0x15ba500c5490abd 0x19cc2ef4a0392e2 0x26762df899c940b 0x1be2503c1e90315) (w 0x4a44f446f98fe6 0x138427d84e293d3 0x1bfe36986fe9413 0x1d0a505c2d10581)))) (q (q (q (w 0x249c0104a0d8ffe 0x16644a149279156 0x1644496458f8b1e 0x16022c7c58f126e) (w 0x9641cd4a0f894e 0x10ce21982c09423 0x1132509c9e11011 0x11944fe4a15939a)) (q (w 0x285e19a829e93fb 0x286610382090535 0x1f0c50dc80b0f99 0x1ccc1564a1d8c02) (w 0x287e131829c8e67 0x169a510c51f0cb1 0x15c2511c553033a 0xe644414a2592e2))) (q (q (w 0xa72513c2090416 0x12844964a29866a 0x278c2244a2b8956 0x1b7c3a68386945b) (w 0x1d163a28800945f 0x2002518c5bf1271 0x4dc4fd4a338fea 0x15244cc886893f7)) (q (w 0x18410484650966 0x28de35a8944946b 0x28e62a589eb09f1 0x159251dc9fb0abe) (w 0x13e401084730266 0x28f64cc854b0a9a 0x134c51fc63b0cd1 0x28e42b0847308f2)))))) (q (q (q (q (q (w 0x47401044d388ca 0x11942698a39825a 0x290635d88fe89a7 0x157a521c62d0cd1) (w 0x28e42af4a4582fa 0x26864d0869e9473 0x291e2a48999106d 0x215a524c5491471)) (q (w 0xe944204a4b8d6a 0xef44654a4d907e 0xe0a526ca4d0762 0x1d942244a4f8832) (w 0x1064516838294a3 0x26ee4dd87fc94a7 0x29563a187ff0e41 0x295e39187f50ed1))) (q (q (w 0x14742d0c5a10b85 0x134a52cc1db03a6 0x181c03082090942 0x296e23c85ec89a7) (w 0x139252ec6970d09 0x29862398a5f8a76 0x28ee2c982091475 0x12842c98a3d106d)) (q (w 0x214c030820908ca 0xfc07f802094c7 0x167c2ae855f0afe 0x19ec4cc4a658a92) (w 0x20dc030820908ca 0x13a44df87de94cf 0x106c535c64314d3 0x29b6407896f0d46)))) (q (q (q (w 0x1a342b787a70dae 0x147435988570b5a 0x152442584b30a0e 0xe341c586850a86) (w 0x121c2328441078e 0x29be422885100c2 0x119425985491331 0xf1a538c0610412)) (q (w 0x29d63448a738d76 0x29bc4214a7784ea 0x17cc13a8a770756 0x299c34486050c0e) (w 0x1eac5014a6794c6 0x1d5436b86db101e 0x10642d683830ea2 0x210419f8a4b0db7))) (q (q (w 0x299c4e8883d04c2 0x20dc53884ab1096 0x298c1218487107e 0x1fd43d34a038d12) (w 0x277c2b7880f14cf 0x16b436d866f0cea 0x1b6c523884a8db7 0x293442186b510ae)) (q (w 0x1a245018359076e 0x90c104848708ca 0x1fd43c34a0380c2 0x133c537c7b7148f) (w 0x79c03e8a778b96 0x203c3fa875094f3 0x29ee35383830ea3 0x1cbc53ec7f30d8d))))) (q (q (q (q (w 0x1a643424a7f801e 0x2a0e3fa87229503 0x13a2542c1df14b1 0x29b2543c6c50f22) (w 0x1a342d6884510a2 0x3c53e879294db 0x1b403b80fd09d2 0x1e9c266856f0aea)) (q (w 0x121c53686d70f0e 0x16b442288511072 0x106c3214a7d9096 0x2a26346896f0d46) (w 0x76c0ee81eb1351 0x10c454049a9872e 0x259c42089a90722 0x4ec422883910a6))) (q (q (w 0x259e316869e8723 0x1b1c1c8802f0501 0x150c27487930d92 0x1c8c3d3856f0aea) (w 0x130c53688150dae 0x211442882430a62 0x29b2261c5ad0d42 0x2a0601484cf148e)) (q (w 0x1b24545c79309d1 0x21442a183910d8e 0x29b2546c6a1108a 0x2052547c7a70dae) (w 0x15bc53c8575151a 0x29f42618a81151e 0x130e42585ad090e 0x1edc36b872304f9)))) (q (q (q (w 0x29e618a81e70b96 0xd3c06081a90219 0x8e407980ef0246 0x2a340118021014e) (w 0x150c09d8a79102a 0x15d431a8665041e 0x2a3c2f485ed0ade 0x121c232846b098a)) (q (w 0x16b403082430412 0x212441e8619109a 0x1b0c36286f68353 0x3f42b744c5801e) (w 0x1b403b86db098a 0x1e1c3d384cb0aea 0x121c0d48a6d0dae 0x212442288390486))) (q (q (w 0x1a6207ec83d0b5a 0xd4c342839707c6 0x131636d88408353 0xe4401180210352) (w 0x13a43c986c90d8e 0x15bc2ba85430276 0x29b440a86d70f4e 0x20f426180fd0a62)) (q (w 0x214c1218209090e 0x13ac424884510a2 0x145c290850709e6 0x18423284b30a3a) (w 0x3f642585ad0d42 0x210c07e82610989 0x1a1c12185f30d76 0x298c50185891096))))))) (q (q (q (q (q (q (w 0x1aca07ec4870c0a 0x1fec34f41a98cfa 0x130e4f383768723 0x1772262c33f06b5) (w 0xd2c1bb46c58cd6 0x3f607e8a4a93cf 0xa7a501c5ad0add 0xd341604a638122)) (q (w 0x29e619f838294db 0x10fa53ec2190bbd 0x2a060ed81d507c2 0x432368c6d30da1) (w 0xb5416046d3869e 0x25b41bb83750862 0x47c0104a8d8696 0xd2c1ba8131151f))) (q (q (w 0xfd441f8a4d106e 0x1a12548c37d07d6 0x25f43fd4a9386a2 0x2a5e3de87aa952b) (w 0x47c4fb4a998eaa 0x2a6e10c827e93ef 0xb0254ec5a30d09 0x106453c4a9f86a2)) (q (w 0x2a8e20c8a7a9543 0x15ba4ebc9d70e85 0x1122552c6df0f46 0x18cc2f44aa79396) (w 0x2aae4e684489553 0x7ac0794aad86ba 0xbcc146826c955f 0x2ace34a82c09563)))) (q (q (q (w 0x113455ac9bb0d3d 0xfd45294ab787ea 0xe1a55cc33f03ca 0xcfc2ba8abb9532) (w 0x2afe2d68abd828a 0x1c9c560c7bd0f15 0x2b1614184cf1587 0x1c2a563c1eb03ad)) (q (w 0x16dc2bf470b8dba 0x2b2e363800e9593 0x1b7c4f746c98d92 0x2b3630c84cc93df) (w 0x5e2567c19903ad 0x153c52e4ad180f2 0x2b5603f8acc95a7 0x290a56bc7350fcd))) (q (q (w 0x4ec0ba4ad98a56 0x2b76295866895b7 0x2b7e42e807f10d1 0x8241338a9f072d) (w 0x2b8e1a5837295c3 0x2b841a883e30d09 0x2b8613382090582 0x1d5a394c6dd0e51)) (q (w 0xd3c01047578dba 0x2b9e12e82c095cb 0x22d2574c6bb1199 0x6640db4aeb8d76) (w 0x2bbe35d88e295db 0xab236ec6dd0e95 0x8cc5714a7f94fe 0x2bce1d289e695e3))))) (q (q (q (q (w 0x242a57ac6bb1215 0x1ad44704af78d6a 0x1cbe39782ac95f3 0x176a57dc6730705) (w 0x1fc2664afd8cd6 0x2c061fd82c095ff 0x2c0e20383ff0581 0xdec1ba822b15c9)) (q (w 0x2c1635a895e95cb 0x130a583c6b510ed 0x130e315867d07be 0x16e42d3c19b0b4d) (w 0x1940bd4b098d26 0x1d0c3ff87029617 0x2c3e3e28784961b 0x1c82588c1eb01e9))) (q (q (w 0xf41ba4b138f8a 0x2c5e01a80a6962b 0x293a58cc2d506e9 0x1e2237ec4190dfa) (w 0x2c6e38387898fd2 0x5ea084c10906ad 0x19bc4ef4b1d9636 0x1d344048a4f163f)) (q (w 0x172c3d98b218dbe 0xcf41bc4b2383ca 0x2c9e1d28ae2964b 0x2ca603f807b1039) (w 0x218a595c3a512d9 0x19bc3534b2d83ca 0x2cc64c28178965f 0x1afe36086bf001d)))) (q (q (q (w 0x2a3a360c7670899 0x2c0c5938375007a 0x1a12547c34b074a 0x1fa43924b33820e) (w 0x15ca59ac7070e4b 0x51419f8abb9576 0x2ce609d8574966f 0x2be259dc43b0d65)) (q (w 0x232c5748b3d8db6 0x4ec2088b2a967f 0x2ace3158ab29683 0x2a3a5a1c5b90d65) (w 0x5e2547c20904ce 0x1fd43824b458282 0x5d45a4c769168f 0x2d361a883e89697))) (q (q (w 0x23aa558c2091561 0x2b5a5a7c8ff0756 0x1a9c1788643082a 0x2c341af4ad78d46) (w 0x27843d14b5182f6 0xe1a5a9c44d13c3 0x2d044b84b55867e 0x20245a0ca030aea)) (q (w 0x157a5abc5ad0f46 0x26440bc4b59821e 0x2d6e0f581ba9323 0x238c4668abf11fd) (w 0x11942508a3a96bb 0x164c3444a3b80c2 0x158c01b802096bf 0xddc14f8683069e)))))) (q (q (q (q (q (w 0x27ec572822505a6 0x8ac2a6802096c3 0x29b44fd83770d0a 0x164c25984f516c2) (w 0x2b9434484c30b12 0x27ec302825d0776 0x29b6232820900c2 0x11941368a8f10b9)) (q (w 0x2b9646280610412 0x1b5c40789df15d5 0x280c34685ad0f4e 0x1a1435985431192) (w 0x2abc40e4aeb890e 0x1b7c380817900f6 0x2d860a287a3155f 0x19d41c38aaf0e99))) (q (q (w 0x22d40f28b610ae6 0x2bac34c86b7081a 0x27ec2438377162e 0x51445d88c508ca) (w 0x11540ed46b79166 0x1b5c40789df116a 0x1a342d685750f4e 0xd3c359816b1192)) (q (w 0x13cc24386b70cfa 0x12cc28e85170a42 0x22f4459814508ca 0x84020856282d7) (w 0xdd41bd8683069e 0xbe4179826702d6 0x162457282af0572 0x181430382430d12)))) (q (q (q (w 0x82403089fb01fa 0x29b44628a3b08ca 0x15cc33a838682d7 0x1ade35a88c888ab) (w 0x280424388bd0db6 0xe941db88b3116a 0x27ec121816b0d0e 0x29b4232820900c2)) (q (w 0x1e9e35a869882d7 0x18423284b309e6 0x2b9624185ec955f 0x1534575c021147e) (w 0xd941b68aaf0d0a 0xabc10486050c0e 0x145c27582f30572 0xaec51d84650966))) (q (q (w 0xd3c575436580c2 0x13ac4fd8377155f 0x2bae23284b30a2e 0x8451fc237147d) (w 0x13ac342854d16c3 0xdac23284b30a2e 0xbcc51d836515d6 0x181c30282af0576)) (q (w 0x11521b2c20900c2 0xd9222ac74d0f46 0x12cc27982b90f4e 0x18415d8a3b08ca) (w 0x1a241db840c86cb 0xd942c485491332 0xabc030820908ca 0x162450043658572))))) (q (q (q (q (w 0x82403089fb0e9b 0xd3c5b047a788ca 0x2aba575c37506f6 0x179c3344aaf86ce) (w 0x8f42a685610bcf 0x2abc1bc8a3f0042 0x18143038aeb0d0e 0xabc536820913f6)) (q (w 0x145c275836505e6 0x28ec23287a70966 0x5e21b2c0610576 0x1fc3d3c44d1692) (w 0x9f251dc92d11fe 0x113403f8a3f94ae 0x5e2557c90b1272 0x11344d94aeb80fe))) (q (q (w 0x1b7c380876515d6 0xc1c51d8aaf16ae 0x8411b863b0cd2 0x1a14595854d0276) (w 0xf7c1ec8b2d0d66 0x147454782c107f6 0x12cc27584f50a2e 0xb542c4859307d6)) (q (w 0x2bcc3448375041e 0xd9413683a50696 0x11944fd8a6d02d6 0x1841218209090e) (w 0x5ae07e86050c0e 0x2b621b2c11302f5 0x11342e5869f060e 0x27ee3b287b30ff6)))) (q (q (q (w 0x28ee10c86190501 0x29e2536c1ed08ad 0x26644314a8f945a 0x82423286bb155f) (w 0x2b662a4858900c2 0x2ae42a4899910c1 0x90c104846515b2 0x2b6607e858900c2)) (q (w 0x29025abc1970369 0x3f456c8abf1572 0x28f255cc4870486 0x82423284b30b26) (w 0x4243424a3d80c2 0x14740ee81990d32 0x218451e84f30a42 0x25bc2a1813b0822))) (q (q (w 0x1e8c4048a030aea 0x7941fa89fb0dbe 0x23ac2d686bb16ba 0x2b643468ab911e6) (w 0x90c10484870d42 0x5ac07e86050c0e 0x2afe05880f09573 0x28f4252858914e1)) (q (w 0x2b6635a88f694e3 0x2c145384b5d9572 0x1a7c1838a4296c3 0x1d943fd8a43889a) (w 0x51433684550dbe 0x12ac35a8945166e 0x90c2438b610a2e 0x7945ae8ab90c0e)))))))) (q (q (q (q (q (q (q (w 0x2c1a22ac3f501fa 0x2ae457b84551572 0x26f42e544558d76 0x2c6c0bc4ab98aea) (w 0x2b8431a85e8960f 0x132c2a1890108d6 0x1c8c3c3856f1476 0x1edc36f86d70f46)) (q (w 0x241c12185cb0f66 0x3c23c3c261116a 0x8405b8b1b8662 0x75421881970582) (w 0x208c0f589a9166f 0x25d409d87870a62 0x13cc29085170a3a 0x1a1c4d984b300fe))) (q (q (w 0x82424384650b26 0x99c07e860500c2 0x115413088b5120e 0x1e1e47f890b0b5a) (w 0x150c2e589bd1405 0x7ac41189990a62 0xe3c1c688fd14b2 0x29c434485210942)) (q (w 0x121c23288630f0e 0x115448380610412 0x1aec47f890b0b5a 0x119459b8a848f0f) (w 0x77c48380610412 0x26660f18823165a 0x6640568b1b0581 0xe4c0ae81d90042)))) (q (q (q (w 0x148428b851d1332 0x78c596882314e2 0x824232878703be 0x115413380fd00c2) (w 0x1e1e35a86bb120e 0x1e1c2c48549155d 0x18410484650d76 0x266624185648f0f)) (q (w 0x21b40bd8b351475 0x157442e847f00fe 0x29c42af84f9021e 0xe2c342862b14ca) (w 0x16242a48a350d12 0x82423284a50956 0x98430280610486 0x1e1c07e81e508aa))) (q (q (w 0x1ab42cf85c29353 0x19ec4ec46ad8a3a 0x1b543da85ca937b 0x2b5c35187430a1a) (w 0x1b7c10c880906c6 0x43c23c89fb10da 0x157c2ae85ad0586 0x1a4c34b88770582)) (q (w 0x21742c989bd09f2 0x12cc435885910e2 0x1841048465147a 0x19ec31583f503ca) (w 0x4040ee46df8d16 0x11942af803f0042 0xe342ae80610412 0x1a624dec689071e))))) (q (q (q (q (w 0x2b841cb82b30d5e 0x28d633e867b0c56 0x290a51ec3070cd1 0x1b5436b87fd0ed2) (w 0x4ec0ba87030e0a 0x18144de8687146a 0x1a2c33d83f503ca 0x145c29084f30d5a)) (q (w 0x99c3c389a90dbe 0x181c07e845504c2 0x28f422646ad8be6 0x79438286d70ed2) (w 0x6e407381b48e0b 0xf9c1ef833b15be 0x1ad433486990566 0x1a7c316870502f2))) (q (q (w 0x1a2c31581e50882 0xacc31d40e78276 0x18ac35a86690d32 0x57401085630906) (w 0x1b543b3844d060e 0x79423280e70ffa 0x157a073c67b07ea 0x43c0738a350d0e)) (q (w 0x13cc28b84a10d5a 0x17cc33d86df09d6 0x181430380610412 0x3f422a826704c2) (w 0x253a073c9a90f0e 0x83c10c833b8bda 0x19bc346835b1192 0xc1c334862d0d3e)))) (q (q (q (w 0x1d043b287fb089a 0x7ac41a46ad87ea 0x1134208831503b6 0x83c19d46df8892) (w 0x1d0c391835b1476 0x1d9c3b486d50dae 0x19bc2b9813b0dbe 0x21dc2f489670cda)) (q (w 0x1ff43918a3b129e 0x1d9c3b487ff0fea 0x8219dc07f07ea 0x57407880f30062) (w 0x20d418386df03d6 0xcec43b844d062a 0x90c4648939128a 0x202c3d183f50412))) (q (q (w 0x76a19dc1e50d5a 0x1fc0f581790276 0x1b56496882b10d6 0x150c1ae810f0ac5) (w 0x1d2c50186d78cea 0x1b5236fc8070ee2 0x12ac290851d062a 0x1c0c07e81e50942)) (q (w 0x18b434f87fd0ffe 0x181c28b83070cd2 0x1b7c45e868d07ea 0xc1c334862d0d3e) (w 0xfd4224844d0822 0x794356880b0f46 0x128422a833b0d1a 0x147428b85210956)))))) (q (q (q (q (q (w 0x184302860701fa 0x2b5a36ac48708ca 0x22f445f85ad0c5e 0x1b7e30e868d10f2) (w 0x24ec382c07f1475 0x1b7c36b8a03125a 0x1c8c34f862d0bd2 0x1ffc3fa87430ffa)) (q (w 0x1a3436a87670ed2 0x202c3d188090676 0x121c2f982430d5a 0x181c302806108ca) (w 0x148428b851d0a0e 0x3f40f284a10956 0xcee35a83f508aa 0x1ab645e85ad1191))) (q (q (w 0x128451585ad1271 0x15341a986848dab 0x2b545618a3a8daf 0x50c56546df80fe) (w 0x1e4c4ba87f3027e 0x252449d84e90b5a 0x1b7c4a78899122a 0x202454446df80fe)) (q (w 0x27ec3fc880b0fbe 0x1c8e274868d0f22 0x243449989390daa 0x1b5625085070be6) (w 0x230c46486ad0e45 0x8c36a86df116e 0x1ad436b80210906 0xfd419d846b01ce)))) (q (q (q (w 0x17cc104824308aa 0x18140308465090e 0x79425585070c0e 0x65c086433b81fa) (w 0xd4c36fc1210dab 0x8c01087238a9a 0x1e4c3f986c7001e 0x4fc0a1885f09d2)) (q (w 0x16b446589750276 0x1fc35a88e10db6 0x233c46d88d31162 0x79419d88d510fa) (w 0x119424382090486 0x141c0b580fd00c2 0x2ba207ec4a10956 0x3f60b580fd0f0e))) (q (q (w 0x233219dc4350d65 0x2cfc46a46c7967a 0x90c07e826108aa 0x3f6255816b090e) (w 0x1d0e47182611169 0x1d2e46e8a7110bd 0x5ac23284b31352 0x1d2a3c3c06101fa)) (q (w 0x115607e816b08aa 0x5ae07e816b0e95 0x13e42b2803314bd 0x1a14010854b08f6) (w 0x119410480e70dae 0x3f422a838b0c0a 0x1e1c2c9868900c2 0x4cc43940e782d6))))) (q (q (q (q (w 0x1b5c010847b0aca 0x119410480e70c56 0x164c22a80610c0a 0x165c34440e78f0e) (w 0x5ae2cc868881fb 0x6d222ac80b0e3d 0x42c342474b8336 0x2aac1ad410b834a)) (q (w 0x1e1e1d880fc834b 0x1a64085479181ce 0x42c2d28a9c8217 0x7740ed810903d2) (w 0xae415d82fb05f2 0x82407e83c504da 0x2922084c35900c2 0x28e2085c2090b22))) (q (q (w 0x170c259859d0b32 0x18423282090216 0xf1407e410b8a3a 0x1e4408581088b3b) (w 0x2922084c0e70c0a 0x26644d1410b88ca 0x19a431d84650412 0x119425984eb0a2e)) (q (w 0x5f60be80611562 0x134c0be85491489 0xf14558826d055e 0x8242cb80fd0762) (w 0x424073860700c2 0xf9c1f2868482fb 0x5ae1e2816a87cb 0x5540ab826d0966)))) (q (q (q (w 0x4240be82bb09ea 0x39c03084650412 0x5f60f488768213 0x16cc27489bf0f5d) (w 0xf761ee840887cf 0x35219dc6950675 0xc5422640d585f6 0x42635a81088813)) (q (w 0x42a269c3bd0d11 0x39c03082090b22 0xf0c36388d48217 0x121c1218a4d077a) (w 0x42c08480e702da 0x2c02073c0e701fa 0xb5420641098802 0x102c159840e8217))) (q (q (w 0x103e4e2835c8817 0x159227ac4ff0bd5 0x2d2c22645a588d6 0x18162a485608b67) (w 0x1a22363c3c301f9 0x2cd40bd47918b12 0x15cc33885fc8f27 0x1ebe06680f28f47)) (q (w 0x25ba3fec7f5101d 0x268e384880993aa 0x6ea4d4c5d30c19 0x28cc3e349bd8162) (w 0x2c9a4dfc69f0f8f 0x16024eac34b162a 0x28ce0b089fb8aa2 0x20a251ac161124d))))))) (q (q (q (q (q (q (w 0xb0251cc07f00f2 0xe6251ec3fd080a 0x6ea521c05f00c2 0x19044f94a4585ae) (w 0x19c43004a498c7e 0x29c62e9860a94cb 0x4ac0c9803506ed 0x15de33a8576950b)) (q (w 0x1f4a3fec7fd0fa1 0x11543e647d38fd2 0x1f36243861088ab 0x1f22544c41112dd) (w 0xf6408547c98fd2 0xc12085c37706ea 0x121c3064a9d819a 0x99c1ca4aaf8486))) (q (q (w 0x2b7e2a185729597 0x177a570c19907d1 0x6640da4ae988d6 0xe4c02e826c9603) (w 0xbd45054b1585f2 0x2cde02b860c9417 0x1e2e3de878b099d 0xdca59ec12f0ac1)) (q (w 0x1a041bb4b3f8d02 0x2d7628180c09697 0x1342368c6d1001d 0x9ac1cc4b6180fa) (w 0x2d9606681da96c7 0x10ca5b3c0c901e5 0xae420644338872 0x2dae11b837696d3)))) (q (q (q (w 0xe625b6c2fd0729 0x2dbe1a5896d05f2 0x138a5b8c5cf0bfd 0x2c641bb4b738952) (w 0x1dbe3b8876e9633 0x6ea3b8c43312d9 0x173c300496d8072 0x2dbc5464b75891e)) (q (w 0x1eae40487aa951b 0x202602a805901d5 0xe525bbc1050d09 0x1fd43e84b7980ba) (w 0x18cc23a85e88fa3 0x2dee2e986088feb 0x25ba5bec0370ac1 0x5540c649a19342))) (q (q (w 0x2e0634686a496ff 0x2e0e1a581551391 0x2e1601c82d70479 0x25da181c5270605) (w 0x16406a49778076 0x2c561048b1481ab 0x9ba5c2c2071709 0x82c1ab426f8412)) (q (w 0x1a66315869886af 0x12da32cc6270cb1 0x119425a44b788ca 0x175623485d4896b) (w 0x1212259c4650965 0x824136448588c6 0x9ce104827284db 0x18ea138c20904e1))))) (q (q (q (q (w 0x81c11e463b8c4a 0x8e61038238847b 0x90211fc207047d 0x81c11d4241840e) (w 0x28863138a208477 0x282a5c1c3a31705 0x18743184a0b840e 0x94e10082528c63)) (q (w 0x95212bc20104ad 0x80c1a442558402 0x151e22f85468693 0x126a238c45b08e1) (w 0x117424e449b88ba 0x191630f8644893b 0x190a237c45b08dd 0x18842e846438c3e))) (q (q (w 0x8860ff82208ba3 0x2752111c1ff0445 0x184c5ba49d5874a 0x2e1e1d7868896eb) (w 0x2a42524c61f1491 0x7fc4c64a91908e 0x1b36366800e931b 0x3a361c6c3001d)) (q (w 0x1cac156400f8d96 0x1cae39682ac8d97 0xd22156c7310559 0x1d641eb43498e7e) (w 0xf5e3ad83d68e5b 0x13a2398c78f09d1 0x1e5c274473f8f2a 0x13a63cc84e88eb3)))) (q (q (q (w 0x151a28ac79b0a29 0x1f042e845478f42 0x1d6e3f686768ba3 0x19da3c7c7f10ced) (w 0x202c39646778fde 0xf5e3ff83d68e5b 0x1baa3adc7ff0eb5 0x1fa428a46eb8fd2)) (q (w 0x1c263de87088a2b 0x1cc2365c7f70d95 0x1fe436147318fee 0x1cae3fc872a8d87) (w 0x1bba372c7f30dc9 0x1fcc38c46ef8fe6 0x1dd63f987748e33 0x3a3bec7f30ef9))) (q (q (w 0x1f8c156400f8fc6 0x1cfe3f1873e855b 0x1dda379c7b10de5 0x1ec43bf47778f62) (w 0x1b363d886cc8eff 0x1ba23acc7b10eb1 0x1d8c38a46e98ec6 0x1c3e3b1870e8e2b)) (q (w 0x1bd238ec7630e39 0x1d8c39e46f58ec6 0x1d8e49180208e7b 0x82278c4f10041) (w 0x118c010446788ce 0x1e56445802088c7 0x823cbc9210041 0x1194010445988b2)))))) (q (q (q (q (q (w 0x11a6234802088cb 0x82276c4ed0041 0x22e401044f789ee 0x1e6e48b80208f33) (w 0x823d0c90f0041 0x24ac01047b191f6 0x1f0648980208f7b 0x823f1c8e70041)) (q (w 0x211c01047e99236 0x1fbe46880208fdb 0x823f8c8270041 0x7c27c402190ce) (w 0x1fce44784f8803f 0x13e200ac01509f1 0x229c3f9401b8036 0x1d8e453876289f3))) (q (q (w 0x1e522eac20d0ba9 0x22943cb479583fa 0x116644684588f2f 0x1742234c20d08d1) (w 0x21ec3cc45d1840a 0x1e6e44d879a8f33 0x1ec23d0c8930f41 0x22bc3de47b1910e)) (q (w 0x1f0644b87c08f7b 0x1fa23f1c8830fc5 0x20ec3f647e9913e 0x1fbe43f87ee8fdb) (w 0x823f8c81b0fe1 0x20ec548402190b6 0x864502835a8fe7 0xd0c1a08a7e8fef)))) (q (q (q (w 0x1ffe23c84e48ff3 0x1fde50687c50fed 0x5400d801f124d 0x544231480b92b6) (w 0x544493481b82b2 0x984306482782b2 0x204c3ab8384908f 0x2c64206837490b7)) (q (w 0x27ca433c67d0d2a 0x222e2ee861d0592 0x223e469848f11b1 0x15d42a284910d91) (w 0x8ac1bb48a58ae2 0x26e42a68462914f 0x5443f748b98aca 0x28541ad415182b2))) (q (q (w 0x239e5c281ba91a3 0x29fa47dc20f0bbd 0xb02123c247049a 0x1b22487c32d0642) (w 0x3ec0ca4913827a 0x245e1258b7081f7 0xa0a48dc34d15c1 0x9fa490c1790702)) (q (w 0x432491c20103fe 0xd3c495c55102be 0x20ca4dcc11f032e 0x2816455895b121e) (w 0x2486394870b1241 0x1bee0a6800f0df5 0x2a4603980690da1 0x1b441a2813d0709))))) (q (q (q (q (w 0x85412482450e6a 0x2b8614282830436 0x4f45c4c3470709 0x2e2c5488ae09717) (w 0x10ac21788f69523 0x2b861cf8ae2885f 0xe125c6c5b51015 0x83c1bc4b8f8cea)) (q (w 0x3c3784b91821e 0xac08b8141001f 0x5ec0bc82851716 0x1ca438587571242) (w 0x2e56168823c9727 0x218a060c5010181 0x1ec25cbc82303d6 0x92c3004b99826e))) (q (q (w 0x48c09b84589737 0x1d5c3948a90973b 0x2e7e09a855e9523 0x157a4bdc49f12f5) (w 0x16dc4054ba1826e 0x7c3d84ba38b7a 0xe1a5d2c0150036 0x6c3de4ba78492)) (q (w 0x3d25d4c95f002a 0x2d9a5d5c0ad0126 0x14dc07a4b67810e 0x2eb60568093002a) (w 0x3245d7c0b101d5 0x244e0a089129763 0x1a7a4eec16513b9 0x12125d9c61d0c46)))) (q (q (q (w 0x6ec2b185010076 0x161c2af4bb5826a 0x283e0b28a0e976f 0x2ee65d58b67124d) (w 0x2ede09a8549176d 0x2eee0af8165124d 0x1a9251ac1691469 0x5ea5dec2e705d2)) (q (w 0xd2c1e74bbf821e 0xa025e0c37b06f2 0x1c2c0348179009a 0x1b2c39b4bc38e52) (w 0xb42f143198632 0x14cc398879c8bc7 0x11bc36887788f3b 0xdd25e2c45b005a))) (q (q (w 0x2a725e3c34b073e 0xb40bd4bc9886e 0x117422d8ad49797 0x1bfe37f84e8979b) (w 0x13a25e7c6210bb9 0xb941c44bd18e7a 0x7fc1404bd385ce 0x3c08b4bd58402)) (q (w 0x2f5e2df890a801f 0x18025ecc20f1781 0xb945b84bdb809e 0x144c2fe4bdd85d2) (w 0x11ba287c50f17bf 0x3c3bc817b00fe 0x1cc5e54be18da2 0x2f6e0268bda9797))))))))) (q (q (q (q (q (q (q (q (w 0xa025f1c5cf0bb5 0x86c2f14be580fe 0x2f9e0b3839c8bc7 0x2fa6311861f0d45) (w 0x2fae20a86910d4d 0x2f6a5f6c5410cd1 0x15242b14bef8b9e 0x2fce03f84ce97e3)) (q (w 0x95c38d86cf0299 0x1a8a367c5df0b9e 0x16bc2e58bf58a1a 0x2f3e30e8bce97ef) (w 0x2fe631782c70d3d 0x1a7a5fdc4150891 0x14b42674afd95fa 0x2ffe07b800e97fb))) (q (q (w 0xa02600c04108c5 0xc0398bcb0d9e 0x1a7634e84488007 0x1b145fc43818702) (w 0x2e440bd46c58c5e 0x1b3e38580691786 0xa025a2c0691689 0x6c3cd4b918056)) (q (w 0x1aca5e1c015003e 0x1cc1424bcb8c8e 0x161c4e74c038436 0x1345ff4c058a92) (w 0x248c141817902f6 0x30263848174980f 0x302e0bd8b350509 0x2fda606c6470c1d)))) (q (q (q (w 0x43c5ec4c0f8cd6 0x158a5ecc17b050a 0x2f02608c549026a 0x104435348e791ce) (w 0x30061038c009827 0x2f62603cc03180d 0x9d40b6870b0e52 0x2e964838ba497b3)) (q (w 0x3c23f0c7e10c85 0x18c260ac0cf0a72 0x190a60bc7590fb6 0x25a40bc4c198fce) (w 0x2fee1f78bfa9837 0x3076184830f0e65 0x307e32582670c15 0x7c00a801b0f81))) (q (q (w 0x83c0014c219282 0x1b3c5e08309001e 0x9d41ac816d17b2 0x3dc3c287c50e52) (w 0x1e34385817902f6 0x14c40f588328007 0x5b4473800309a2 0x253449288a904ea)) (q (w 0x11ac47a834b1212 0x161c49b807f1822 0x21d409a85490abe 0x29bc26840039286) (w 0x7ac5b246cf8b96 0xc5441985bf02ce 0x2a0c60348e78872 0x29be2268769168e))))) (q (q (q (q (w 0x23d448488e712c1 0x2fea473c94310ea 0x27cc3c68bc18ede 0x2f662e285af09a2) (w 0x301e3b2899f0d4d 0x14b44f9841517f6 0x239c3468bd90d9e 0x2c0c1718a6f061e)) (q (w 0x24dc03f800307d6 0x30442af846b0b0e 0xd6443a8549026a 0x256c4ac88a91156) (w 0x24244a1894d124a 0x239e0f58bb88007 0x18223afc75f0845 0x129432385850cfe))) (q (q (w 0x112c52b828297b3 0x178c1c082809847 0x5e40bd8bff0436 0x1c2c39487c5168a) (w 0x13443c687850ede 0x304449b846b00fe 0xd642e28875176e 0x308a1c0c9251152)) (q (w 0x250a2f1c245082e 0xc484894d0702 0x5e409e81948703 0x1d943b4872d168e) (w 0x1a3c20983450892 0xfdc399472d87de 0x1cb460e85e314de 0x14b43ac84e90e1e)))) (q (q (q (w 0x24dc235807f0d9e 0x21d409a8bb717e2 0x24944ac88a906b2 0x24244a1894d0702) (w 0x307454840038006 0x1344387878d0e5a 0x16bc2e2875909d2 0x30721c0c07f0832)) (q (w 0x1dbc5c9875917f6 0x277c36788130a5a 0x21d21c0c07f0702 0x19e435945e3976e) (w 0x2f643048b1514df 0x16fc2528647181a 0x1af2548c27512c2 0x25545488b158d42))) (q (q (w 0x253430c89370c2a 0x1602001c9430006 0x202a548c4a702d2 0x16042da80531412) (w 0x129c2a4897b0afa 0x2d162a48584894f 0xa025c9cc070891 0x2efc5f84bb78486)) (q (w 0x1b3c3df846b0e16 0x2fac4f94bd98b96 0x2d1c3b48448980f 0x2c760878b1c9823) (w 0x5ea612c4310581 0x1b3460e4c279692 0x267c58f83849853 0x11541414b1f9306)))))) (q (q (q (q (q (w 0x1c1c3c484d09857 0x30be35c8960985b 0x152420181ed1769 0x11b42664c3190ea) (w 0x177c58982809867 0x250a61ac5cf0496 0x2f1a001c0031862 0xa025e3c403026a)) (q (w 0x2cc41c44c378496 0xc2f189429663 0x245c28886008007 0x178e12585cf0c2a) (w 0x1a8a61cc2c90bb9 0x70c0774c3b8c7a 0x14ec40541c381ea 0x15045dc4c3d8a6a))) (q (q (w 0x20cc4dc83391862 0x7940f188751212 0xe4a1800303be 0x157a5dcc3a50f21) (w 0x2e843d04c318246 0x15fc2be805f1862 0x2e2a61fc5490b12 0x30fc0014985930a)) (q (w 0x2e2c6144c3f80fe 0x1dbc3ab8bfb0896 0x24e420c896f1026 0x23a461f85a90b7e) (w 0x1a403980031772 0x2434499889111fa 0x192c3074c2980fe 0x310659a8280987f)))) (q (q (q (w 0x1e242b0846b0999 0x5e42328707026e 0x15f409d8165090e 0x15242c48c310afe) (w 0x311600d8c009887 0x2182623c0150909 0x2ee42a48589173e 0x18646214c498006)) (q (w 0x313649c88af1897 0x2fdc2ef845b1115 0xd14122827904ee 0x112c101866f0ce6) (w 0x313420c83850712 0x267c4c187030f8a 0x2d1c3db87690e02 0x16242bf813b02f2))) (q (q (w 0x9e42254c4d8a92 0x253c62184190712 0x260c626889b125e 0x5e45a387690e02) (w 0x15242c4857f0276 0x1d5c3eb42798d6a 0x2ad655a84489887 0x2a2a626c5af0eb1)) (q (w 0x14b45454c4f8b5e 0x11b44898c4f1646 0x5e2591c4191662 0x261648986c9130a) (w 0x1d5c3858b8b17c1 0x14b453b4be19026 0x2f843548a8b0a22 0x18642368985189e))))) (q (q (q (q (w 0x9e400149858832 0x221c62588fc84f3 0x30a400182791202 0x28ac30742799892) (w 0x1ad44ae4a2b8c92 0x312e35a88ac97c3 0x1c7a628c6b51251 0x2c4c2ef49ef93de)) (q (w 0x257c00f8ba89627 0x314e35a894e9753 0x31562a485890ab9 0x16043c484871599) (w 0x2b360bd81650e0e 0x311c087813709da 0x257c2db85bd0abe 0x30c451885bf115e))) (q (q (w 0x10642a4858918aa 0x2b5458e855e9463 0x16fc2c08939090e 0x1d3258ec5490b12) (w 0x16fc4a74c57821e 0x11ac5184c598832 0x1ef2518cc5918aa 0x30c458e81651742)) (q (w 0x315423585490b12 0x25ba58ecc530b7e 0x268c0bd4c53933e 0x15242c4855f021e) (w 0xc51885a9163a 0x43c5668b989347 0x240462a846b0abe 0x15242c48c3111fa)))) (q (q (q (w 0x312461480031346 0x16f45d2427984f2 0x30ac30049a38b6e 0x28c630a85cf0496) (w 0x5e2566c1671391 0x2cd61418b1d966a 0xb025ccc51f0d65 0xdca197c32f0646)) (q (w 0x9e2614c20b040e 0x161213cc0030d76 0x172a615c13b090e 0x1d32624c17b12d2) (w 0x8262ccb2d026a 0x3162010c135026e 0x9e613c80030d76 0x31663b289830709))) (q (q (w 0x139262dc12308c9 0x26ec2264c5d88ee 0x317e35a80029377 0x127e24f85bd0af9) (w 0x82630c08709c5 0x283c3a680218246 0x2c7a631c58d0a92 0x24c2714b1f8832)) (q (w 0x182417e826c98cb 0x15042714c678c1a 0x9e2635c08718d3 0x175213cc00318c6) (w 0xdc26e45d58c52 0x1d942254c6389c6 0x1d9258fc419163e 0x31b62258c5398a6))))))) (q (q (q (q (q (q (w 0x308a637c1230ac1 0x267c3524c718496 0x31d62a8846698e7 0x6ea63bc68d0d45) (w 0x3340784c798166 0x10dc5654c7b864a 0x4d4581837498fb 0x5e41218c4098ff)) (q (w 0x10dc09d820f072a 0x4d463f8a8d15e6 0xc1a583a510d6 0x23fc0f288971282) (w 0x24ec496861900fe 0x1a341c04c4184f2 0x26121c0c1e50c32 0x23ac1c08b230492))) (q (q (w 0x244444a83591882 0x24b403f81e5127e 0x23fc62f89451276 0xe945af438184f2) (w 0xc1c088eb130b 0x3240754b2384f2 0x2e1434183789883 0x11cc2838c2098bf)) (q (w 0x157c2b284e90a96 0x3082640c93f1222 0x15342a584670946 0x11ec2af8c83912e) (w 0x150427284e308e6 0x321603280791056 0x126c5158a311279 0x138c3bd8c1d00aa)))) (q (q (q (w 0x141c29a8a870eb2 0x1f046108c83008a 0x152c239847b0e5a 0x157c2b2870f0a9a) (w 0x24fc48888951902 0x4d464284b903ca 0x21ac1c080030b26 0x9e447f8b231276)) (q (w 0xe00186bb04f3 0x112a1c0cbd1062d 0x122c5ef472d97ba 0x28c613182988ef7) (w 0x126a287c50f0b95 0x93c1c1449b80a2 0x9441c34b23882e 0x1cbc366891317a3))) (q (q (w 0x14242fe4bdf8e66 0x1ec2287c50f0a1a 0x1912640c0850122 0xc40784c838fbe) (w 0x25ac31d403181e6 0x19a2642c4ff090a 0xc4c2264c878c8e 0x322e2da857c9913)) (q (w 0x1822646c15f0f35 0x39c3054c8f8c8e 0xfd434f4c918c12 0x1abc1f186989927) (w 0x325623c823c8d5f 0x325e0f185310b95 0x1e6264cc75b1019 0x2cda64dc14f02a6))))) (q (q (q (q (w 0x123c53b4b3780aa 0xe6402a818e993b 0x32863368570993f 0x74a651c08f0325) (w 0x22c2334ca5819a 0x15fc28e84b4994f 0x32ae0a981909953 0x32b60c680530325)) (q (w 0x8f264ac47b1929 0x3d2657c3771632 0x152c2b14cb18162 0x32d64c783949967) (w 0x17aa532ca6512c5 0x17aa65bc6350466 0x1bd42744cb98ba6 0x49404781889977))) (q (q (w 0x32fe2e985e8997b 0x330606682f301d5 0x1e625b6c30116d9 0x1602661c15d02c6) (w 0x32542b24cc58a92 0x48c3cc4c958b26 0x9ac4d44cc7826e 0xd2c5bc8b2a9993)) (q (w 0x332e247857496f3 0x1b42666c5d31921 0x13a4452813f0286 0x270c2fe4ccf9516) (w 0x270c3004cd18aea 0x163425284dc99a7 0x335e2a4855c99ab 0x1e8e4be8a1b0f45)))) (q (q (q (w 0x133a66cc2f304e1 0x1ff43524cdb8f06 0x2bc62038af099bb 0x3aa66fc1691989) (w 0x72c0d94ce185a6 0x5142b941c5838a 0x33962e9868499c7 0x1d22673c33f06b9)) (q (w 0xfc2af4c099812 0xd3c600403f8aba 0x5d2674c37b06ea 0x10644ca4ceb83ca) (w 0x18f46664ced8b5a 0x117c22e8ce299df 0x4cc23d856499e3 0x33d63f58a5099e7))) (q (q (w 0x194467bc4a10c11 0x15242c5899c99f3 0x33ee16c8238933b 0x33f6230845d1735) (w 0x138267fc4790ac1 0x116c53e4d01894a 0x1b743e54d0388c2 0x15fc28e85809a0b)) (q (w 0x34262c4857e9a0f 0x1d3a685c3b706e9 0x1dbc2264d0d8eb6 0x344619b829c9a1f) (w 0x112267ec61719f9 0xc542254d1398b2 0x345e2528a089a2b 0x326468cc68d13bd)))))) (q (q (q (q (q (w 0x17c2bf4c998d1a 0x346e2a485890afa 0x23e268ec0570b01 0x153c00d4d1f8d76) (w 0x28242c085830a32 0x15402e858d09c6 0x34860b285849413 0x8e2691c05d0b01)) (q (w 0x346447c4d258c72 0x34a63238c909a4f 0x2a5c40886bb1a4d 0x117c22e85ad1406) (w 0x34ae4888d2798a2 0x1b6a696c07b02f1 0x16b468c46db8496 0x34c6087835c9a5f))) (q (q (w 0x115a699c4ad0b09 0x14d42724d35884e 0x168e2d1855e9a6f 0x157a69cc4790ac9) (w 0x153467f4d3b8a9a 0x34fe2e985ec9a7b 0xd6a6a0c4190709 0x28243064d4387ea)) (q (w 0x1aa2504c4a518ce 0x283c5ce4d459382 0x22dc001854919fe 0x134c34488450776) (w 0x1d325cec58d0ace 0xfd43c786dd1a62 0x1aec49488f90d1a 0x2e74467833f0d6a)))) (q (q (q (w 0x1e3e472846108be 0x118422f85ad1931 0x244462888e5067e 0x134c4224b9d8f1e) (w 0x34644078a6719e2 0x164c35a89290b5a 0x1e3c4888b9d119e 0x1d323c7cd1f11ca)) (q (w 0x34ac4328b9d8252 0x156c1bb4c5191ca 0x33c605980f49933 0x349c4724d1f8a7e) (w 0x31441e387909a4f 0x34ae35d8d271222 0x5ec60e86f3022d 0x1dbc3858bfb0896))) (q (q (w 0x34003891d1112 0x1a946778918800f 0x24343eb881319fa 0x1aec47c84190f1e) (w 0xc35a89290d1a 0x211469382751a56 0xd6400388e518a2 0x24a420c81e51a56)) (q (w 0x9d435d86b511f2 0x21143c7890d00fe 0x33d2003c8e518a2 0x794346833f07ea) (w 0x23e449488cf0832 0x1e4435d86b50776 0x2114472846108be 0x22dc693891118a2))))) (q (q (q (q (w 0x1372003c925000e 0x12d42be400d88f2 0x1e3e23c8cd68de7 0x1a22472c54f1591) (w 0x10441ce491d8762 0x31462a7857e9593 0x335e2f68cfb0bd1 0xec44924cef8cfe)) (q (w 0x33ee08e8d3c99eb 0x17c20acc159193d 0x196c2f44c9f8c6a 0x33d407e892499fb) (w 0x9841cc4cf5800e 0x34ae09783769a4f 0x17aa698c5991239 0x13ec3344d3d8cb6))) (q (q (w 0x352638c82569a8f 0x17aa6a5c2d70471 0x10ec1ce4d4d8c6a 0xe8411689e69a9f) (w 0x354e2ad85ec9aa3 0x90c31e81a91a9d 0x11220d4c6010bfa 0x265c1c34d5587ea)) (q (w 0x246e21a891a9aaf 0xc941608ab31606 0x12c463a4d598662 0x6ca63ac5830afe) (w 0x171c53d4d5b8166 0x294e20c868d14a6 0x3576116834d06e5 0xa7218dc31b064d)))) (q (q (q (w 0x27ca193c25d063e 0x8e26afc41d083e 0x17a416a8d618082 0x180417682529ac7) (w 0x4d41bb42538bfa 0x1fb26b2c34b074a 0x214c00a801b003e 0x5144cb83849acf)) (q (w 0xb026b4c97d1306 0xda41ab4d6b87b2 0x1fe41ae43698206 0x322e2a78c8a8ff3) (w 0x17ba503c153140d 0x16b45124d6d8c72 0x80c6a14d6f8832 0x7f45464d7183fe))) (q (q (w 0x2aac6b84d739146 0x111a555c87d07ea 0x270c2ba4d758eca 0x35ca6bbc48f16ea) (w 0x5ec0bc810f0276 0x12f45a04d73874a 0x1c943df8bd50b96 0x1c1c385897d133e)) (q (w 0x16b403f8d730e02 0x32ec08b4b4183ca 0x1ecc408817517ee 0x1eb44be8a970e16) (w 0x222400580050ae2 0x79434685ad1142 0x32146a38484800b 0x2d0443c8d51063e)))))))) (q (q (q (q (q (q (q (w 0x157c02085931122 0x4d46b28b6d0ac6 0xd2c45181fd18fe 0x142a18859074a) (w 0x31fc42c400586b2 0x7f4002813b16de 0x161d2834b1146 0x27541ba80ff0f29)) (q (w 0x45e00280028017 0x1e542ea83e316ed 0x89412f82610582 0x2d061a588a303fa) (w 0x3fc0b181310f29 0x2f56608817496ef 0x2162002c0051895 0xf7c5494b7796ee))) (q (q (w 0x99c3ca82c1020e 0x2de41ca82370ba6 0x185c2088899113a 0x1db414084490c32) (w 0x5e438387090e4a 0x228c0fe820100fe 0xfac0f28b1903fe 0xe94579834b06ea)) (q (w 0x35ca083c13b16ee 0x1da414e8b4700ca 0x10441ec84491416 0xe941a588a3072a) (w 0x17545994a9387d6 0x96413087950986 0x35441158a9300ba 0x7940fe810710f2)))) (q (q (q (w 0xe945bb8af306ea 0x1444a41078696 0x41c44886890b1a 0x100c42c4005874a) (w 0x1740058005110a 0xe52005c3a50696 0xe941a5800b0856 0x2162002c005110a)) (q (w 0x2dbc45181fd1606 0x2d02005c005074a 0x8cc6124107845a 0x2c1b988a303fa) (w 0x2cac1d28b6f0696 0x45c45641fd800a 0x41c43c81fd0d6a 0xdd44ea83730732))) (q (q (w 0xe945b7834b0016 0x2212002c0051656 0x16002800b8d76 0x20e4083c3a501f9) (w 0x56c2c04005800a 0x7fc1008be4822f 0x130e09b88a683fb 0xe6a002c0051151)) (q (w 0x29c2451c259086e 0x274c2b848a784ce 0xc1c31e8bec93a7 0x2a4e03c817a94e3) (w 0xe1a599c68306ed 0x1d5c1c34b41828a 0x2f9633f8a5a96ef 0x224217bc2f7131d))))) (q (q (q (q (w 0x19403f848718d2 0x1f4c40c82810c02 0x1bf43a983150e4a 0x80435a88ad149e) (w 0x79410281ff0406 0xedc44283bd1072 0x1444083bb10f2 0x2eac3ca41ff8d0e)) (q (w 0x27740f585411372 0xc542d4881910b2 0x106437e8a7b060e 0x163435a88ad0d1a) (w 0x8040ff86171122 0x21e400288810406 0xedc44281e50776 0x1a920ffc3bd1072))) (q (q (w 0x304620c8bed8ea2 0x80c100868d149e 0x22b2527c0051102 0x333431e8a4f0c8e) (w 0x20e413c81ff113a 0xedc1de8879110a 0x16120ffc5670776 0x1a2213cc6b30cf6)) (q (w 0x2d020ffc58903fe 0x1a8a527c2030402 0x2a8a612c68d0b5a 0x1ad4456868d0b5a) (w 0x1444082030402 0x1600581ff112a 0x34d20ffc25d187d 0xfec6ae4aa383e2)))) (q (q (q (w 0x1445443fb8766 0x30fe28f84b2800b 0x1aec4544c4b8c16 0xf0c4544c69910a) (w 0x28346b88c68990b 0x21f2634c00510fa 0x158a65dc0051ae2 0xeac4544d3588f2)) (q (w 0x32ee5068cba9a8f 0x224440c8a711849 0x1c8449181fd062a 0x1a3434f862d101a) (w 0xfd46b886dd100e 0x5ea40cc00510fa 0x43c0f2844d04f6 0x132a491c5930abe))) (q (q (w 0x11ac24485b117ea 0x22743ec8cbf0e62 0x186430b88990c62 0xa8c491889100fe) (w 0x206431688a11112 0x1a343f5869f0a86 0x81410186b5115a 0x20343c287030ece)) (q (w 0x1b74403874107ea 0x21f463488a91ae2 0xebc43c8819800a 0x22666a388851152) (w 0x80444c8b411101 0x2266634874f0406 0x2a8445686b51151 0x2204002887d110a)))))) (q (q (q (q (q (w 0x32141008c690e9e 0x22a2491c8991072 0x226441c89230762 0x9842088cb49133) (w 0x2212491c4490c7a 0x206645486bb1032 0x79461289231101 0x221445683f5149e)) (q (w 0x1443e86bb0d6a 0x31a4406874f0ece 0x22a444c881910f2 0x325c1c0844c9247) (w 0x18fc2d683f503ca 0x1ad435d88ad110a 0x228444482a70546 0x123c301800510fa))) (q (q (w 0x2d7c4488923113a 0x1d9c10282011032 0x226463487cf0f6a 0x3f441c42059152) (w 0x81644c88a9040a 0x1692151c67b0ac5 0x19b450142a7821e 0x172a1c0cbf70a12)) (q (w 0x1455545a58a56 0x227430b81fc9033 0x337c54884b11122 0x4a409088390f2a) (w 0x220442c874d007e 0xfd465d8a530e42 0x80c10086b5115a 0x81444a85890a92)))) (q (q (q (w 0x2062002c00510fa 0x22b420c883903ca 0x1e4435a8881078a 0x16240028879170e) (w 0x160058205112a 0x22a2005c46b0bc1 0x33d44224005800a 0x80623085d083fb)) (q (w 0x3422101c3a516f1 0x161c3c742058a92 0x1e3e2ca8cfa8ba3 0x345a3cacbcd03f9) (w 0xef407e48198b1a 0x211609788b89073 0x30d2253c587094d 0xb1436248598c2a))) (q (q (w 0x2a400880aa8d8b 0x2ae30a89168153 0x20ca43cc54d1861 0x249a43ec8c7013e) (w 0x27ea440c8c7011a 0x14040db488581fe 0x22462e78a7c9113 0x29fa44ac01f1889)) (q (w 0xb9c1e980f717b6 0xe1c13f835f06b6 0x1d5c39486dd14f2 0x2266002824b067e) (w 0x226413f82c706b5 0x92c19f87290dba 0xbc44f7827e9133 0x2ac125861517ba))))) (q (q (q (q (w 0x2f6c07b86cc913b 0xd7c2ef8387005a 0x1c7c50687c51306 0xdf4003833f0e42) (w 0x92c30a82190b9e 0x941af48a1800a 0x1c19f86dd1132 0x1f2c445489986fa)) (q (w 0x2284140827f1132 0x178c1be80070e66 0x22742e7824b0c2a 0x2ac30f8219067e) (w 0x1dd4237489d800a 0x177c25d88a19516 0xdf400388990f96 0xa04055861f0bc6))) (q (q (w 0x173c12586150c02 0x12ee10f835e8157 0x178e12680690501 0x355a44cc5d50d09) (w 0x15ca454c98312fa 0x22b62478545027e 0x22e61af8d050bbd 0xf561e983d50705)) (q (w 0x17f248bcafb0bfd 0x27be2e78923891e 0x2f0a4fdc14502ed 0x3dc5e24a4f9296) (w 0x29c6002817b02f2 0x15ca53ec13f0ae1 0x310c1c34a7f891e 0x4dc62d4aa196ea)))) (q (q (q (w 0x158c26a855e9557 0xd1c1c344d59556 0xb141114afb828e 0x2d060958ca28447) (w 0x1a125bcc13b1aed 0x194c35946ab8d56 0x2f0e341855e8ca7 0x2f0c1ba4bcd86ee)) (q (w 0x2fd631e830497bb 0x30c619f83f514a5 0x111a61ac1e11911 0x311620c833f18b2) (w 0x6d417f82db1ad5 0xb6e0eb89ed0366 0x27ca17fc7810939 0x158a3c0c0050b62))) (q (q (w 0x1456b49ed8cfe 0x29260028a4895af 0x222a123c005048d 0x1435f488b800a) (w 0x1b0e00286c28d7f 0x1b22368c0050da1 0x1436646c9800a 0x1cce00287328d9b)) (q (w 0x1cba39ac0050e69 0x14365472f800a 0x1cae002872a8d97 0x2292156c0050559) (w 0x1437d48a5800a 0x301e0028c068df7 0x30724f9c00513e5 0x1418c4c1d800a))))))) (q (q (q (q (q (q (w 0x3e002800e8633 0x2f125ffc00517fd 0x144894bc5800a 0x2f7e0028bde9227) (w 0x357a62cc005199d 0x143fc4c5b800a 0x1fe629689f2800b 0x31a642a858b1285)) (q (w 0x31a42c485971095 0x321612f829c98d3 0x952644c47b09c1 0x1cca651c6cd0e36) (w 0xc4c4f94cb58d9a 0x19643344cbb8f3a 0xb641688668999f 0x20435f86e099eb))) (q (q (w 0x88436687128dc3 0x33ee36884e88e27 0x112422684131839 0x107c5f68a789a13) (w 0x6ea5f6c24f0c82 0xd7a0e0c1b90382 0xd414b4d178432 0xb740dd4d47853a)) (q (w 0x8245734d5185be 0x1c4a6abc60f15cf 0x1c4e1ad835d0056 0x1d7a37bc6c30ded) (w 0xe8457142ad855a 0x35762d58a8a8ebf 0xe6c1cb8259153d 0xe8c5b54a9f875e)))) (q (q (q (w 0x10cc3594d5f8256 0x4b42ca85649ad7 0x4dc2b14d7188f6 0x19e434083e89ae7) (w 0x1f3612187cc9af3 0x35ee19f81450709 0xa126bec0570965 0x1a0c59e4d7f8432)) (q (w 0x4bc656837519d2 0x33a60938852967b 0x1276545877d0939 0xd7a3bec4b11a41) (w 0x92c53c4d21938a 0x360e35d895a9b03 0x1bce68d85490de5 0xd6c20e82cf1139))) (q (q (w 0x260c506833f1b02 0x1f142ee871f1436 0x18542e782190e42 0xd6a6c2c27f059f) (w 0x86419f828514aa 0x361e0a288a894ab 0xbfa6c4c1450ae9 0x1cd460c42ff8da2)) (q (w 0xe742438b389833 0xe1c33a8ce29673 0x17ac6b085e89b17 0x18a431282b51ac3) (w 0x363e2a2875a9b1b 0x6326c8c1470ae1 0x189c6484d93823a 0x51458f4d958c52))))) (q (q (q (q (w 0x15d258fc5ad03ca 0x256a6cbc5ad19da 0x276c2f54d959b2a 0x189415f82bb1296) (w 0x33a443949db8c52 0x2e3e5c78ce290e7 0x27ca574cae90ac5 0x1ad44ad4ce9882e)) (q (w 0x15d41fa8b529b33 0xe6c1a5813b11ba 0x360c4838307072a 0x267c4b8896296a7) (w 0x112c3b28d9b92fa 0x23cc1d78b530822 0x16b424781e5163e 0x164c4a08853126a))) (q (q (w 0x241c18385890b2e 0x256c6ca89531b06 0x111a6cecd9912be 0x2c7c4a049cd939a) (w 0xd5c081874c9b3f 0x5144a085490d0a 0x18ac46e83f5188a 0x23cc1838629057e)) (q (w 0x367a6d0cd83120e 0x23cc6d083bb0f22 0x36744838307170e 0x360c4ad8d9912be) (w 0xddc093840c9b3b 0x16744294d9f86e6 0x23ca6cec95b1b3a 0xa6d0c419170e)))) (q (q (q (w 0xc1c42983c7163e 0x23146c1890706fa 0x92c10c8d849b47 0xef46d14d858c2a) (w 0x252c6c288dd0d12 0x23146ca8953060e 0x36962a489409b47 0xef44298685163e)) (q (w 0x17ac6c6868906ce 0x18a4312862b1b46 0x368e6c18907060e 0x9fc1a08343048d) (w 0x2834541835b1806 0x2adc3b387690c5e 0xfd430a8219089a 0x36344a581e50d1a))) (q (q (w 0x241c183891f0c36 0x360c4628d9512a6 0xe94429827f91ba 0x1a246d188f30762) (w 0x1fc611461b9b3a 0x16b464e4c0383ca 0x32762c489409847 0x23cc5a9841118d9)) (q (w 0x327458f85ad091e 0x36544a98307126a 0x165c42981e50d0e 0x164c6c189070c36) (w 0xfdc4f9461b8c36 0x186c4ad4b5387de 0x29962478a648c37 0x186e30d8d9912bd)))))) (q (q (q (q (q (w 0x1592636c1e50895 0x1fc1424d99826a 0x15414782709b3b 0x9bc0308cde851f) (w 0x1846914da384e2 0x25f450d8a649a47 0x189414385ea94cb 0x12d26d3c61b0c52)) (q (w 0x4c42064da980c2 0x2bcc34281050ec6 0xad4139834b164e 0x18a415f82bb0c56) (w 0x256c1438d951b06 0x5142d942b58c36 0x1e4441c894110a6 0x256c6c18907060e))) (q (q (w 0xad412f88f3051a 0x16ce1f5810f0c36 0x16cc3b1c1e510e5 0x1bf22d9cd83120e) (w 0x97c4798243060e 0x360c4838763056a 0xa1c2d98373067a 0x256c582861b051a)) (q (w 0x79437e8b048b67 0x90c6c18907060e 0xcf415a825f11e6 0xa1c14685b306ee) (w 0x1f5a37ec95b0c36 0x77c3b1cb751a1e 0x16640c48941126a 0x1a2437e88530b22)))) (q (q (q (w 0x1742d9837b07d6 0x241c18389db056a 0xa3c12189531b06 0xa344ad82bb1b2a) (w 0x256a143c61b050e 0xa3e30d828d01fa 0x256c30d828d0f21 0xfd43b18934856b)) (q (w 0x254c18381e50b26 0x214c30d82431b2a 0x23746c18907051e 0x256c6d3894b050e) (w 0x256a143c2b51282 0xa1c30d828d0d12 0xa0c532871e850f 0x327430b807f0b5a))) (q (q (w 0xc1c5af8689126a 0x254c35a895f0486 0xaec137878710a6 0x23144ad8d950c36) (w 0xe9413f428d850e 0x257c3c38853051a 0xa1c137895b0d6a 0x9fe6ca861b0576)) (q (w 0x17aa143c5891b45 0x35ea146c6290c4a 0x216c354428f945a 0x51420c8ced132e) (w 0x30c458242b58b5a 0x23cc46288dd0496 0x3f41d883c5077a 0x18a43138c9112a6))))) (q (q (q (q (w 0x1c6a15dc6bb120e 0x4fc2d9c2530d9a 0x1d403f8a1b028a 0x308c3d98ab900d6) (w 0x172c2e7848f0c26 0x19a42d689530a56 0x250449a8c9103ca 0x1894313879116be)) (q (w 0x241c13f891f0c52 0x257c15d88530d76 0x1b3a37ec6b50c37 0x1fc4a9852b0c2e) (w 0x32440f286690b5a 0x1e445af8941126a 0x9fc31486250c4e 0xaec42986bb120e))) (q (q (w 0x17a4462846b12be 0x189437e894b13b6 0xd6a37ec6b50c52 0xcf429585cb13ae) (w 0x1a140f286690b5a 0x18ac3c885551282 0xaec429827f0c4e 0x1aec48383f512be)) (q (w 0x83c31286290bd2 0x237430d894b051a 0x186e35a86890dfa 0x365c4cb85fb14f5) (w 0x106415a85ad19da 0x231400186fd828a 0x241c1d283bb11e6 0x186c15d88530d76)))) (q (q (w 0x189c64889530d1a 0x1d8e35a895f0c52 0x11343628a491849 0x26244cf861517f6) (w 0x1ecc462876f0f8a 0x172c1d787bf0f6a 0x247c37e85ad11e6 0x214c0f2868d0c36)) (q (w 0x18a464889530576 0x1ad4334852b12be 0xfd4312862704fe 0x241c2eb876311ba) (w 0x27f8d76 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1026920226614485017),(2,51177427936563469212387987540404125700),(3,1491011),(5,13134969048988199436324),(6,1031443075883933894),(7,2435204416456364179460),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,12147925126),(24,7674638256168252850309),(31,14497235077),(84,900812294652559497),(85,7261835529744121302002566135316484),(96,887303695062114436),(106,113260906021007),(115,136904701436071),(125,18924920855),(126,16711614617),(131,136901480063129),(132,8633945525140149616802),(133,58035486826500206619754644),(139,7969961829224420925593),(168,6752319063033396625460),(172,65288783485265699161669767),(181,136902687924377),(190,139648782508158),(210,19647332235247982129479712),(212,59488125375526724659727937540952178758),(216,6936791011218812985484),(224,1004406081533935756),(225,7674638251220450508936),(226,1004389038701052044),(254,548888),(255,127006881996969),(256,222108194734179),(257,1121500773102297223),(258,136904097587350),(272,10773348923201055662084),(273,10773348927599706152964),(284,810742502202318980),(285,1026919682631073957),(286,1026915284316102788),(287,1026919682362613892),(288,1026919682631049348),(291,2150190453584585897409895756611588),(297,7261830578286269596025549368918022),(298,10847144907794660253702),(299,10847144912193109417990),(310,819750800968704134),(311,1035927981531660455),(312,1035923583082487942),(313,1035927981531652230),(316,77077802650529023699435670),(319,136904969068631),(323,9187514494830830223527),(326,15772459172),(327,215421214167891416914290016281),(337,16845930644),(339,14496079893),(342,38085074311363111413989420),(346,4685968438514355200025),(349,16712032409),(359,89767428043307229095829545),(365,4746633541599332947691594805592212),(379,1040429932092973222),(383,252563344724350999821138575364),(385,131401304367238),(396,32038895664264827462058000),(397,8633945523490613698722),(403,1040432680737775752),(407,1053948428160475298),(413,140203706269883),(420,14905230450026009223186),(427,837769598330101906),(434,10330415389651463372805),(436,837771247731761301),(448,945892588104301568794506682400),(456,226507583488060),(476,101715093651496),(490,1396149423549374502),(491,126035017979635242799349786),(494,864795044384964763),(498,124258908332187),(499,4649056940367882600514),(509,1031430430090764457),(516,11806208974137992675345),(517,105565801316508),(519,1400652473018236948),(531,1053948428495978658),(535,106115690905654),(537,9408893424920318804130),(554,2941225),(556,80273342496835),(561,887298196832829572),(562,896305396087570564),(563,950348591616016516),(564,124804368744580),(567,178125716103172),(568,178127595151364),(578,1026932878649892996),(589,12027664488512367419431),(590,32040297706899067997011974),(591,972895731106570441),(595,1148554258851373191),(601,963883583378350214),(602,1035941177416278150),(603,1035945575865442438),(605,11363649242107861958661),(609,828761849185247365),(610,1387141674270367780),(617,136903694655641),(618,7748537843896668143750),(628,224307486244930),(630,923326993851793540),(632,932334193106534532),(634,1031448573240713380),(635,986377388634980484),(636,119860593524899),(647,108211847831768195333218336),(650,128452427041132916653998094),(675,224306144108562),(699,12617996332615759978518),(711,119307279974472),(718,16711491737),(720,1144036915261587611),(721,120411020026004),(722,193528073011232),(723,1126021967331868829),(729,487301631484059930168359232224634370834436),(744,15369691337),(746,15436906723),(753,89464348038143194538647559),(755,8781681617762845589669),(770,118761685811348),(781,16712032440),(792,200118431940652),(797,130307430383788),(801,1648378493358686254),(802,1648386740299874350),(809,9408965504507206680751),(812,1144045712428351662),(827,1927607717301207090),(844,139654822838458),(846,1441211808504856608),(853,1148549311787319474),(854,1144031964371345448),(855,16846110911),(859,136900472979496),(863,1751936540138848260),(864,1873533183140954144),(865,1769950938648330244),(866,14021128834667986165805),(867,16711688345),(868,1787965337157812228),(869,1751958533056086060),(870,1823994134176776196),(871,31435539658194322865782792),(872,1842008532686258180),(873,7748447747163028619411),(874,7748434238013413949587),(875,137454121574547),(876,31133308234815862091358230),(877,38387195193895315315286057),(878,3547445),(879,945853788819996819),(880,178283314408939000453610389508),(882,3252489),(884,3350799),(885,3481873),(887,3252501),(889,75264118773202451481346248),(890,3350805),(891,19949268380100378662846468),(892,3252503),(893,25994340335139282386731012),(894,38387896242237056165011481),(895,153388986253378),(898,89464237222577360865640473),(900,3514649),(901,3547417),(902,3219739),(903,3350811),(905,51177306242105847302383458256748167174),(906,3350821),(908,3252519),(910,3350823),(913,100615851262099),(914,3481897),(916,3547433),(917,1769972931565568044),(918,7261894951168312449307894763348000),(919,1783483730447679532),(920,213862125781058),(921,1819512527466643500),(922,1842030525603495980),(926,3350833),(927,220459195547714),(929,8523260544995784310824),(930,3121461),(933,986391683225854100),(934,16711868564),(936,3137847),(939,3547447),(940,222658218803266),(941,1878068121400131634),(943,846777347407683748),(945,136904970109109),(951,3547457),(952,631420148985217473379543826582),(954,3252549),(955,3318085),(957,108202698242201286787850313),(958,1040453574143393927),(959,3318087),(960,314468810017979600957679714348),(963,16711606425),(964,3481929),(965,15827774833589406449672),(967,125907571515539),(968,16711868600),(969,1337586683192967176),(970,1477236208014221353),(971,80273342496875),(972,756685010740740136),(973,1026900988382969956),(974,3911074578082027814928),(976,900800198816596040),(977,124825649627337670324174870),(979,19647258394216945212899336),(981,188574767759422),(983,7674638264415596716168),(984,864771401797632064),(989,3514721),(990,1143994578694602878),(992,963850593599782998),(994,3416421),(995,3121509),(996,3481957),(998,1071983720074371111),(1000,3449191),(1001,3481959),(1008,1783486482179801134),(1009,819735405523927094),(1012,1035908187637710950),(1013,1860053722890649650),(1014,684627416702812184),(1015,810728206269186100),(1016,657604719426961424),(1017,75262384463962458823303192),(1018,125909249663177),(1019,126034354072493372836585513),(1020,32039522921126674651529260),(1022,3137895),(1023,1031443075883933832),(1028,6494006103054195196039),(1029,136354073264332),(1036,9187518998432538239112),(1037,7268841412844082880644),(1043,1116993323170717828),(1052,16711590041),(1058,7969808680445790961796),(1059,1040455772025577641),(1068,31133566403654604560826376),(1069,1724912745834758166),(1075,77078282130749907755303060),(1084,14496997523),(1086,1117003217700716560),(1088,9150490364358582894632),(1090,972895730300788883),(1092,7564052382712339865754),(1093,59152755433121045614160223604234895396),(1095,8486403092793753395252),(1096,107598235332395619655786537),(1098,8634058124478226407589),(1100,1126026365982359730),(1102,886396201694690895436865437737),(1104,3911061063984409493508),(1105,828762948495548566),(1106,983027757818548728225922727940),(1107,1071983720276615343),(1108,15237433991081509568534),(1110,12618036865012607426579),(1116,257522057164172478927826354196),(1128,19647258416744840498020384),(1138,120411020517526),(1139,74961075566961964667256977),(1149,13134824931601100324932),(1159,8633945523490613641361),(1161,14647012062339038109700),(1163,886458763938104537795170590758),(1165,9408965480865357799581),(1166,136903694672025),(1168,8782540868951955669640180626825224),(1169,108202919607636519910301769),(1171,136349240836228),(1173,968371786755506323),(1201,12618036868861838114889),(1202,1540287703248683087),(1203,208923115077692),(1204,2892057),(1205,828761848849604741),(1206,6936718953624775065733),(1207,210015244501054),(1208,1720444882952806462),(1209,1265563178176659478),(1210,28412966809682178847457288),(1211,108313439240333),(1212,7121289988699581522068),(1213,9408812373322977894601),(1214,3383639),(1215,2810185),(1216,1481735960290443286),(1217,3383607),(1218,136902688039093),(1219,18740379584583234373206036),(1220,3416445),(1221,7564052382712138514580),(1222,28318010464902690997973752619012672195767316824068),(1223,130857387319462),(1224,1544752266052026376),(1225,1265563178176757782),(1226,12655038443398636167190),(1227,1540282755446104086),(1228,125908578107525),(1229,1396149973036736534),(1230,17114521753),(1231,3383679),(1232,4686022493256701952060),(1233,1004420928095387712),(1234,972892981723037829),(1235,972892981723308165),(1236,127008962560166),(1237,101715093749800),(1238,7969862735735947444360),(1239,13208364209916567396422),(1240,119309091799092),(1241,119309897105472),(1242,14563876936),(1243,14563213336),(1244,118209647976595),(1245,1715907196182986784),(1246,6936754982421794029713),(1247,196271013724220),(1248,210562785607712),(1249,2941271),(1250,2548021),(1251,1148519072331514006),(1252,1148519072331612310),(1253,2892097),(1254,1391648023146627120),(1255,8523368657784919367830),(1256,101709120864280),(1257,115465033918161135642271766),(1258,1121499673590669445),(1259,2892085),(1260,118761350340809),(1262,999917878962102407),(1263,14093884496543291547703),(1264,2810177),(1265,2629943),(1266,7010469897823791005838),(1267,828762948898160788),(1268,10268876852),(1269,118761014763668),(1270,15235317908),(1271,108202919607636520111628361),(1272,136349710721076),(1273,3911061060685136248876),(1274,1148549309102653602),(1275,846777897163399315),(1276,103366442524819),(1277,10330568524683177787400),(1278,7933005284632488460420),(1279,6936804533563641110676),(1280,14497276052),(1281,1540300897388216390),(1282,1116998822943662096),(1283,7969700589106596216967),(1284,616564870247980526487073112232),(1285,1053947328648847525),(1286,3416373),(1287,972895731106521223),(1288,7010591510958125162646),(1289,3137857),(1290,1391648023012311072),(1291,869295894495002760),(1292,101166412488840),(1293,3383655),(1294,13171443699621292458022),(1295,8523224521153614774407),(1296,1144045712428294318),(1297,1126021967331434643),(1298,115465033918152339079282710),(1299,101166009729078),(1300,869295894495019144),(1301,1040445324516835400),(1303,1860016886029533206),(1304,8523188488507969568903),(1305,972895730301067411),(1306,1117010917370028164),(1307,136903559987286),(1308,900799093062967305),(1309,89464237222577360865640456),(1310,8633945525139679756445),(1311,11843025890646184722440),(1312,136903559659584),(1313,896317493198864519),(1314,6936754985170774499476),(1315,3449161),(1316,4685972950910142726188),(1317,136899399237656),(1318,1121498015665127448),(1319,1026940575633997924),(1320,1855518784765788192),(1321,4685765761687045423142),(1322,257522055762161382530610438152),(1323,2629929),(1324,76774685648313290471948430),(1325,125909249630372),(1326,1017933926403367090),(1327,972890232944361608),(1328,118761014763656),(1329,6789194545579271790725),(1330,124825428261900238379884582),(1331,3449175),(1332,201767497875522),(1333,4095654622004349780014),(1334,7121298999747529801885),(1335,1148548762098712766),(1336,84627464014936624557260806),(1337,9187311814706059346072),(1338,9187451426294507831448),(1339,31435539658194323000000520),(1340,1396149973036736550),(1341,38387896201690914952200230),(1342,12617996332616565071891),(1343,12618036865013211799574),(1344,628940642424331266672850813070),(1345,3449129),(1346,65288783476258500376731781),(1347,216061149036610),(1348,210019539738718),(1349,217710416478274),(1350,70728949673533180319285396),(1351,19647332235249081842450464),(1352,7969961829224622252167),(1353,10330361346455935025169),(1354,3121495),(1355,3514711),(1356,2810167),(1357,89464348029142593159110694),(1358,8781505959783715618961),(1359,616564868735153834017265303702),(1360,255046176679795867854066466838),(1361,579414275993158905325264584857),(1362,1860038328989663302),(1363,1589806406750928928),(1364,125909249663172),(1365,896315842521899142),(1366,19647332235247982129446932),(1367,127008760193063),(1368,833265998501306502),(1369,1148555905367113890),(1370,4501491978483175751712),(1371,4501491978482571673632),(1372,3468379743010139930646),(1373,26297162157928486757777430),(1374,28412966809694825110355993),(1375,62870636653085369849487502),(1376,3514697),(1377,2695465),(1378,257515709381291302889053274120),(1379,8191210138978240086161),(1380,824256599484973119),(1381,8523251547150365376687),(1382,1148536114828992690),(1383,8191210155471317213334),(1384,10330361346455935041553),(1385,1017933926738911410),(1386,99135643779503741924089881),(1387,7748194942241065255946334895611948),(1388,136901412503606),(1389,1261090910939324436),(1390,130857722839121),(1391,1540347076876484630),(1392,869298094457921700),(1393,846777897297813668),(1394,125909249327237),(1395,8634116660276118233255),(1396,107602146244802880794804260),(1397,10330505466592283009046),(1398,846779545021554828),(1399,136901411995702),(1400,8449437548707872874653),(1401,1121496924677243028),(1402,139654687866944),(1403,136902083592256),(1404,136901278285876),(1405,1396163716931960851),(1406,114861087431616193937047612),(1407,99135754459968184181399577),(1408,846779545021554836),(1409,8633927506343123763357),(1411,1481701871268839432),(1412,140202431103133),(1413,1261083214357930004),(1414,2531609),(1415,2924873),(1416,7674638254518985392264),(1417,10957834409676634619940),(1418,16644571263),(1419,7379454324941129851014),(1420,828761849185280148),(1421,7674624745369370738828),(1422,1337586683192983560),(1423,4685864843627626627097),(1424,15237582613718174720038),(1425,11437445232199360462895),(1426,846776246755033139),(1427,1121499673590669476),(1428,756683907134595081),(1429,1121500773102297238),(1430,105563585519641),(1431,1720444882952634419),(1432,18740379517029239962648584),(1433,950360688592978068),(1434,257506036793998641153001570312),(1435,127008760733831),(1436,846811137941312940441556729943),(1437,1148555359906676919),(1438,7969840217739689722009),(1439,1022420481855627428),(1440,65288783476248604302254213),(1441,1148555359906652350),(1442,122060220711062),(1443,3449113),(1444,2629913),(1445,1022418282630906004),(1446,9224227824150620070042),(1447,9187442420738211446838),(1448,16020111946448387969286152),(1449,3911061060685606133806),(1450,1396146124611698710),(1451,846764701413179539),(1452,14497234965),(1453,846763051541733516),(1454,1067447680156934276),(1455,16711753912),(1456,99135754491495030840434705),(1457,8523224525002509566087),(1458,8191210148874247389329),(1459,7674750854956036792455),(1460,864795044049420444),(1461,8449437547608159715461),(1462,1076461478293684399),(1463,828762948898250902),(1464,13208364209916567396390),(1465,8523368653936024158343),(1466,13208332683068834390054),(1467,1950088878576943126),(1468,45640750174646680762785830),(1469,130857387729094),(1470,972892978166177925),(1471,7969822202790015082644),(1472,210015244632126),(1473,140200014946457),(1474,125355601207437),(1475,136903694672041),(1476,1396149973036482579),(1477,1396149973036507155),(1478,9408956492909435797708),(1479,846844681832268996679970267158),(1480,89464347758918367367462917),(1481,38387896201692564689485856),(1482,1026918033095172228),(1483,105563921317904),(1484,9408965499558397796542),(1485,108202698242201285109932073),(1486,136903627350169),(1487,118761350144157),(1488,118761350144133),(1489,136354408882380),(1490,981897982156210240),(1491,11437229051169969717255),(1492,1144034165945630846),(1493,62871559003799854209179781),(1494,4746623650774252489188737853563013),(1495,53199119357155448965939336),(1496,53199119357155448965890183),(1497,25502244924),(1498,68916520251368112685056157),(1499,10921224649951181832200),(1500,136903627563189),(1501,136353871487108),(1502,1720444884831576111),(1503,1261089811427696648),(1504,1950128462002348064),(1505,14496981140),(1506,324297107731267590),(1507,106115154485405),(1508,8781474434586324025489),(1509,1148555359436914878),(1510,972878686729830548),(1511,1603340298196131876),(1512,11437445226701466550279),(1513,1396146124343336982),(1514,19647332235236435579551764),(1515,1004420927289540672),(1516,532345652432371712527073222664),(1517,13208337187768711176199),(1518,972880885954551956),(1519,3456759802610970293228846808983953707041439748),(1520,16711139435),(1521,13134568226422474448964),(1522,125908242997412),(1523,968378385771675814),(1524,210015244607582),(1525,1720444882952659003),(1526,4686022490505305563183),(1527,13208337187768912502791),(1528,14430011540),(1529,99135754491495030974652441),(1530,7010555477762455486575),(1531,14094897809210108141600),(1532,1711434935388479533),(1533,1441221704109482016),(1534,12101532530150321209352),(1535,2435204417556077133828),(1536,108312969494662),(1537,257513593465923043311625748505),(1538,127008023060630),(1539,7748194937404919147528264075296812),(1540,1391629878721429524),(1541,257506036793989633953746812936),(1542,140203236311206),(1543,14094897809208564637728),(1544,11474446838077608960055),(1545,1720480069539807326),(1546,932341890627543180),(1547,4021867644609999945772),(1548,33551602663459632861003820),(1549,1589788262325731336),(1550,14905446628855839596585),(1551,127008761110703),(1552,981902380337037398),(1554,210015244632151),(1555,1445673074249859080),(1556,103366442524835),(1557,999917328869679127),(1558,10367538587771379154952),(1559,16644579454),(1560,571992890495377446),(1561,99135754586070623149162501),(1562,11806208974138261053457),(1563,89464348038150891455676424),(1564,107598235323386769858469924),(1565,1720506457818873950),(1566,136354073288905),(1567,1076477972109123718),(1568,6493974569610130817159),(1569,2941239),(1570,38385793119740276307787798),(1571,70730573144651400432124101),(1572,3468348191421449273352),(1573,69823804974946436332699782),(1574,1824027675187732546),(1575,1783495278541398082),(1576,999919528296767638),(1577,176480139853886),(1578,16711868612),(1579,16711868437),(1580,6936846556150166631341757160431620),(1581,38387305833825161768788012),(1582,7969930301278451204229),(1583,68916557090809215412502669),(1584,7969930299079226695815),(1585,972891882211819653),(1586,7969930299079226695813),(1587,8523413684433464918150),(1588,14563328024),(1589,972888033719361671),(1590,1441187619047604249),(1591,972892981387763859),(1592,2109625634075198725154377962881032),(1593,1860056473280561214),(1594,69823657410009289765077124),(1595,210015244632158),(1596,7564011834922329342097),(1597,936844940499099788),(1598,1040432681274720431),(1599,70728949664524332602507421),(1600,7084310912915574169664),(1601,1765480330611507246),(1602,6789226074625289552007),(1603,1148547662855405744),(1604,972888033719287941),(1605,1148538315999994054),(1606,8412683654553561759844),(1607,140203236540614),(1608,136905171460322),(1609,1711434935858372661),(1610,9187383866801733804180),(1611,1585318750780071953),(1612,8006774238283755307172),(1613,756688860172288040),(1615,125907236135076),(1616,1540298698834763798),(1617,252559716987521837668862312452),(1618,7010550965915685666961),(1619,63778253305456582278062212),(1620,569517707998579934010404946054),(1621,7969822190145161461895),(1622,7969822190145161560199),(1623,68915560935102388437680260),(1624,62870636653085369849487496),(1625,14698446996),(1626,262463237744553761983627837444),(1627,125909249466541),(1628,129757876101284),(1629,2150135987850151407448138803716142),(1630,55616491367525793297211525),(1631,129757876101316),(1632,6457112614906776092808),(1633,824251100920053800),(1634,118761685827734),(1635,815243901531111464),(1636,1040457421293019271),(1637,12618036868861838041110),(1638,136905171460325),(1639,76775497444674020832575662),(1640,272378244514564324466885181462),(1641,12654934865557425012774),(1642,9187518998432739565764),(1643,8449626707038980866180),(1644,1035925232349929606),(1645,15200585535083281694728),(1646,1616862093402554430),(1647,972895730301067399),(1648,57128128270896396512624776),(1649,12617964804669589348377),(1650,1126026915805282482),(1651,1387141674270367764),(1652,262466864817246089891470041132),(1653,1261043631469543444),(1654,12655038439550546796566),(1655,8449559153044570308740),(1656,62871706577752443885592712),(1657,118760745967749),(1658,130855843766437),(1659,1071983720075485385),(1660,1148544913740783817),(1661,3911061060682451566596),(1662,131407009300676),(1663,1031443076018151572),(1664,8523368657784315347080),(1665,13134550210372281212969),(1666,2924853),(1667,972895731106570390),(1668,1000352269719158943043713048608),(1669,9187347846801680384148),(1670,1400686560898859058),(1672,828755251309977736),(1673,19647332235249081641074710),(1674,11806208975237504303121),(1675,11363649242107862130708),(1676,1720444882952658999),(1677,136904097587335),(1678,7969961829221199323271),(1679,7563957791726800871560),(1680,1400648624526098452),(1681,972895731106242695),(1682,71637304344289428509073540),(1683,8523224525002509721750),(1684,140204444541154),(1685,828761849185206425),(1686,10330505461644010897425),(1687,1720444882482896951),(1688,136902688039065),(1689,8191322758109539254407),(1690,125908175888532),(1691,972891332455989384),(1692,125908578541716),(1693,14496727187),(1694,131407009300644),(1695,127008962543780),(1696,11437553318590417354774),(1697,1387144422915194916),(1698,4685968442363652587552),(1699,828759099802173573),(1700,14647174191377277050886),(1701,810740302977540228),(1702,125909249400996),(1703,1148518522240155798),(1704,1067448230181314708),(1705,1031448574045749397),(1706,1441187619047645216),(1707,71939720383737310022566057),(1708,77077654891907956163715217),(1709,7563885732483294199953),(1710,1783483732931043394),(1711,8449433044008532385925),(1712,8707894651362471149736),(1713,71335072983966311997833381),(1714,1121496924677243037),(1715,981897982155882520),(1716,15237433991081979469849),(1717,631424986680973997978596769954),(1718,8449626711987856973988),(1719,115465033918148489312133142),(1720,13490135173),(1721,115461875736709),(1722,1855518784765788208),(1723,31133566520765789206003734),(1724,1022421581635739802),(1725,11437373172956055117849),(1726,963883583378350217),(1727,89464348029142593159110664),(1728,11437445230550093045801),(1730,38387195256937462955900969),(1731,15237433991081509568537),(1732,12617996332615760011289),(1733,846844681832268992830538719254),(1734,129207985668264),(1735,15385134050510213890067),(1736,12617996332616565317651),(1737,7969822190145161576595),(1739,4685864846377076842518),(1740,118760410620061),(1741,124826276812127629019258942),(1742,89464347903039054343864345),(1743,475425196925415174343635533977),(1744,75264303213595746382651455),(1746,15772311638),(1748,1035941177416278183)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2731185,get4 s2731185 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2731185 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xafe15f83690abd 0x17f42268bf91491 0x105450d8767100e 0x6943a08a0d0dba) (w 0x185410c848706b6 0xebc0b388c50b02 0x1524342833d057e 0x23741fa827f1282)) (q (w 0x18ac2eb85cf0ec6 0x1a3430d8687123e 0xaec429890703ca 0x257c3148c9112a6) (w 0x9fe31386bb0d6a 0x23cc34286fd1b49 0x241c31583a506ce 0x186c15d88530d76))) (q (q (w 0x189c64889530d1a 0xa3431486b512be 0x69215fc27f1296 0xebc4798da1067e) (w 0xafc46e8d8d07ea 0x9fc4a5828d041e 0x214c35d890703ca 0x257c30d86870576)) (q (w 0x1e2c3ea427f8d6a 0x258c3388922851b 0x30944078a670fa2 0x2c3c26442bb8b5a) (w 0x4a40c642bf8bb6 0x26544cb885a86cf 0x10640a28d1906d3 0x36044e2835a8bb7)))) (q (q (q (w 0x8641ad461b867e 0x189e20c8c708c4b 0x1134314ca570509 0x1d8e02d84b48c57) (w 0x1cba3c5c0751225 0x16b46c447d59226 0x216e0888cfa90a7 0xe0a439c34106b5)) (q (w 0x18fc35148c5868a 0x121c5f948dd8b5e 0x241e3628cb491e7 0xa123ecc6cb0fb1) (w 0x1b7a48fc215061e 0x1b7e2a6835302ba 0x1b3249ac02b0bbd 0x924364494180e6))) (q (q (w 0x50c368494b8e5e 0xfc434f4953827e 0x1b94397495f8d1e 0x7946aa46e58102) (w 0x271624886c8932b 0x51402580491b15 0x28b6395871693b7 0x952582c4110891)) (q (w 0x10543994b0f945a 0xdc2b24c238836 0x2666099899898e3 0x299264ec083140d) (w 0x5243644d0f8496 0x111c13b8a789b07 0xbac17885fe9b13 0xd9e0fb83669b17))))) (q (q (q (q (w 0x256a68ac1e71a29 0x50c0bb427f84fe 0x144463b495b80d2 0x1a7a6c6c5b10ade) (w 0xb9412b4d958c5e 0xa026d0c281050a 0x1a3c34f4da380a2 0x369e20c86a49b4b)) (q (w 0x88e14082230505 0x188c6d5cc931209 0x1b341a44dad8c3a 0xfcc10e83628693) (w 0x36561fb8d949b5f 0x52e54586f90295 0x1cba37cc3ef1b49 0x9ac3064d499a92))) (q (q (w 0x1a2c60983969b4b 0x10a410482c09827 0x9fc1cb8399084a 0x2e460128b909b63) (w 0x1fae31186210fd5 0xd8a6d9c7171b41 0xa126dac21107e6 0x7f437b4db78592)) (q (w 0xcfc108898c8def 0x324031498d8432 0x1a441e986a69b73 0x36ee3238b7a87a7) (w 0x122424787590401 0x21ce1f888728403 0x31a37bc0f70ded 0xed41bd40c785de)))) (q (q (q (w 0x368e0258da285df 0x15cc02680470501 0xe46a54da39b46 0x82c10483949a97) (w 0x36fe323860a9b7b 0x51c5c44dc18ba6 0xb0613f82c09713 0x2a32213c27f084d)) (q (w 0x9fc5814a8d84fe 0x42613f81089607 0x282a51ec27f1479 0x9fc2194a0b84fe) (w 0x1dc613f87708867 0x243a00ac27f0029 0x9fc00d490f84fe 0x7e13f801e8037))) (q (q (w 0x311a5d6c27f1759 0x9fc63f4c4784fe 0xcbe13f832e98ff 0xc6a504c27f1411) (w 0x9fc6ac431b84fe 0xb6e13f82da9ab3 0x2252551c27f1545 0x9fc54f489584fe)) (q (w 0x35ae13f8d6a953f 0x2b9a6abc27f1aad 0x543f7427f84fe 0x370e0b1839a95cf) (w 0x1f8a6e2c4170e65 0x1fa26e3c015003e 0x372600a801f0036 0x2e5c0f981ed102d)))))) (q (q (q (q (q (w 0x373621d83949b97 0x2b9a6e7c40310ed 0x3532573c01f0036 0x4ec0c64dd18452) (w 0x327e1148c9e9ba7 0x115a6eac047099d 0x1e626ebc4270636 0x17726ecc015003e)) (q (w 0x10f41604ddb8b9e 0xd344fa86b29bbb 0x2f6c12949f58cfa 0x378605680429bbf) (w 0xd6c38982c5088d 0xfb41f987328e27 0x82c10383769bc7 0x194e21e86529bcb))) (q (q (w 0x205e0f481ef102d 0x3aa6f3c22d1a7d 0x19c0bc4de9819a 0xc7c19582c09bd7) (w 0x1d7e116875e9bdb 0x37be21b84310581 0x1fb216dc19705b5 0x47e41b811f0262)) (q (w 0x37c61f9821d06b5 0x371a6ecc01b1bb1 0x10941604dc78036 0x349c34088469be7) (w 0x37de17582549beb 0xe526fccafb1712 0x6646eb4dfb84c2 0x37f634083949baf)))) (q (q (q (w 0xa726ebcdd70369 0xc6c14f4dff9bda 0xb6a18dc22d07f6 0x10a46f942db829e) (w 0xb6e00e82da87f7 0x15ca321c2f10c85 0xd446ff4df392a6 0x9846fa8d2709b2)) (q (w 0x37fe166835a9beb 0x38066f78acf0581 0x227a701cbbd088d 0x249a693c20b1a4e) (w 0x2dd2702c16302ba 0x1832703ca7f1386 0x270c53f4c4b9896 0x382657c88de9387))) (q (q (w 0xa723b8c8270ee1 0xb041958df51afa 0x211c34483010a3e 0xd44340839b131e) (w 0x1aec46f4df58732 0xebc1d088de9c17 0x53c0a989268743 0x100c4ff8dd69c1b)) (q (w 0x375e325860a93ff 0x246e1608ab31235 0x338a707c6b91211 0x96c14e4e1199a6) (w 0x16e44054e13863e 0x385e02a89269c2b 0x1f8a5d8c0851761 0x1aec47e4e19829e))))) (q (q (q (q (w 0x38760a7879a9c37 0x49e0938b0306f5 0x210a70fc6c91ab9 0x8941604e218d76) (w 0x388e1ba837b069a 0xca45d84e259606 0x389e35a89569763 0x1a92714c4951571)) (q (w 0x183c4aa4e2b85da 0x38be32b86b29c5b 0x237a616cc2d02f1 0x97c4934e318d6a) (w 0x18cc23a85f09c67 0x38562e08e149c6b 0x375a71bc5d31a51 0x351a71cc2c104fe))) (q (q (w 0x106c7014e3b9bda 0x38f603581769c07 0x13842728517096d 0x38fe31e860e896f) (w 0x3342720c2611be9 0x13a2668c5b1092a 0x1b743894e4392a6 0x98462547138ede)) (q (w 0x391e6f78a9e9c8b 0x1ef270cc1531c31 0x2dc2724c153029e 0x90c1c34b7199ba) (w 0x392e0e481b499bb 0x2b3a3ecc7d90c61 0x10dc1ce4acf886a 0x309e61384489c9b)))) (q (q (q (w 0x3904722c1631c89 0x66c0d94e4f875e 0x394e1138dee9ca3 0x39561038209052d) (w 0x98442384d90539 0x126424a8cfa89b3 0x38fe2438e3e9caf 0x3ca72cc0270999)) (q (w 0x105c65a4e5b819e 0xcfc6a04e5d8826 0x37162098dc49cbf 0xd44730cdd70581) (w 0x398e6f7839d0d02 0x5d2720c3af1c81 0x7ac0754e658e02 0x30ee61d8c909ccf))) (q (q (w 0x2632734ca1b0155 0x124455d498d842e 0x121c55d4e6b8492 0x39b630586090486) (w 0x2a02737c05b0965 0x2a0632a85230a4e 0x39a25b0c53116c1 0x17743e587c30e52)) (q (w 0x319a734c5cf0432 0x78c5684e71987e 0x39ce0f18a9295a3 0x183a17ec2fd0735) (w 0x26341af4e758c92 0x39de16a8238931b 0x202a73cc0d10581 0x18644a64e7b8a0e))))))) (q (q (q (q (q (q (w 0x39fe04589269cfb 0x3a0623e82370bd9 0x2862741c05d0c19 0x23d250cc8930142) (w 0x6c3d04e8587f6 0x36f2743c01f002a 0x2c341b14dbd8856 0x39d62508e749d13)) (q (w 0x2ea2314c3150c51 0x1eba745c6470c92 0x2ec4054e8d864a 0x3a3e0da81bb0336) (w 0x33da73fc0971cfd 0x18546ed4cf78c92 0x3a465098b2e9bb7 0x3a4e6b082d10bd5))) (q (q (w 0x292274ac2431c7d 0x3a5e35386a3082a 0x324274cc2431475 0x10d46ee4e9b9d16) (w 0x1b6e24786da886b 0x30ea6eec48712e9 0x172a345c6790d16 0xec45bf4c3b8a5e)) (q (w 0x3a763ac8c2296ff 0x312274fc06902f1 0x27ca750c1e500fe 0x99c7264ea38682) (w 0x3a9605985049c9b 0x2ab2753c21106b5 0x20c4934e919d22 0x39ae0a48e6a9d53)))) (q (q (q (w 0x357a060c03b0181 0x55470c4d5f8696 0x224630a88909c33 0xbfa379c5890de5) (w 0xecc18d42ff88ba 0x246e581891a8637 0x388a712cde51c49 0x37945464e239852)) (q (w 0x127622e849c9bcb 0x27fa100c4610401 0x194454049ff8766 0x395e22e8e569503) (w 0x37e2609c67d1825 0x18547344df98012 0x2ae10c80aa9cd3 0x27ba56bcbe915ad))) (q (q (w 0x7ac5d849ef8c26 0x80631082009763 0xb6a4fac20b13e9 0x7b44ff42db8232) (w 0x3aae5218cc893ff 0x18224fdc07f13f5 0x128c26f4ead8a2e 0x78403d817a9d5f)) (q (w 0x286c39280aa9d63 0x3ad60568e049d67 0x138a75bc67d0739 0x2d947004eb98116) (w 0x310c3004b659bde 0x28be51787009c03 0xd7a75dc19b03ad 0x3a442244ebd842e))))) (q (q (q (q (w 0x3afe0f288369d23 0x51470886731575 0x3b0660e827c9c23 0x3b0e0bc806509bd) (w 0x38be2e0843d1c5d 0xd2c6af8b190ee1 0x62a3b8c8ab0746 0x19446484ec5811e)) (q (w 0x38640c64ec78ba6 0x3b2e34083969d93 0x358e2e98d631971 0x18f41ce84110d51) (w 0x4ec306860f0d02 0x267c5018571090e 0x1ef2354c5ad12fa 0x36fc4574ecd82c6))) (q (q (w 0x355a6dfc209041a 0xae432583271afa 0x7c00a84689aaf 0x1e44194ecf8036) (w 0x22c430c88d69da3 0x2d4610c8b509da7 0x264c0ba4ed580fe 0x4fc604835e9327)) (q (w 0x2fdc56b4c098686 0x151409f89929daf 0x1b562a686d49327 0x124b9c97302e9) (w 0x166d78363043e 0x3a7276ccc230891 0x21c6dc4edb8a5a 0x3b7613584a902c6)))) (q (q (q (w 0x2b9476fc03d0ac9 0x8241cc4ee18906 0x4cc0dd4ee38416 0x33c0ed4ee5815a) (w 0x3ba62e98a5a9dcf 0x33c0ed851901e5 0xebc6938df49dd7 0xb02693c2610be6)) (q (w 0x18f44e94df585ea 0x1ecc307897d133e 0x16b455c85cb090e 0x3bbe259860e9ddb) (w 0x3bc62e9822f15c9 0x18f4307898f1671 0x19b44b886a30822 0x267c4be85ad0d52))) (q (q (w 0x11a423288468d53 0x3bce01485de9673 0x1aa277ac30d18d9 0xd041ae4ef784c2) (w 0x3bee2a28ca29df3 0x22a474ace9513a5 0x4843f74efd90a6 0x2d5e0908b569dff)) (q (w 0x3bea780c121124d 0x35a44548571083e 0x5141be800712fa 0xd8c162844c9df7) (w 0x267c77e43f387e6 0x3bf62d6814512fa 0x10742b885451319 0x9241be80070b5a)))))) (q (q (q (q (q (w 0x396a4c6c33f070e 0x1442ba4e5b813e 0x6c00f84629e07 0x3c16241847f09f2) (w 0x158a783c26b0735 0x54623801f08ce 0x15ba623c4f90036 0x1f82784c45d08be)) (q (w 0x15d44e988a50a22 0x3c2e02f839a8fc3 0x3c36035849112e9 0x36ca025c04b05fd) (w 0x50c74f42ff8d86 0x3a7e0a18f0c9b67 0x274c2b882f112e1 0x5146b747e18fc2))) (q (q (w 0x22a47818efa92e3 0x280a77dc97d028a 0x1192781c45d08be 0x11cc2a6854b09f2) (w 0x157c25084a908f6 0x3c362c984e309ca 0x183459b820908cd 0xdc26b867f0a9a)) (q (w 0x164c786855f0aca 0x33b43a88a249e1b 0x28962d684191cbe 0x1f864be899f0fc1) (w 0x113422484151839 0x2b7e2438ade9e1f 0x15c42b985ab0095 0xec01b80ec8097)))) (q (q (q (w 0x452789c4851e23 0x1bb60fe86bf0dda 0x83c10c8ee91099 0x36462a28d909e2b) (w 0x1bb437b85450ae1 0x107c1228a788def 0x3c6606480ec9e2f 0x3c6e27d851b0035)) (q (w 0xd8a5d3c149174d 0x1a22153c7f7054e 0xd4c1ce4f1d878a 0x27364e686249e3f) (w 0x242a790c33f0c49 0x1572791c8570786 0x2c346734f258a96 0x265c1ae4f2782ea))) (q (q (w 0x1c0c3808a0d12fa 0x19c45744f2982ea 0x16840ed4ae98a86 0x16860668eeb03a6) (w 0x24da775c14515a1 0x1a12795c83300f6 0x40c1ab4f2d8a96 0x345a797c6850ac6)) (q (w 0x1f2c39486dd1722 0x185410c8e691bb6 0x280a6edc24b067e 0x90c5bc4e698cea) (w 0x35a25bcc395072e 0x28344c1897d131a 0xc624c6c7030e02 0x3a240bd4f3185ca))))) (q (q (q (q (w 0x39964548e649d13 0x3802583cb07099d 0x2aee55d83870ce2 0x27ea66eccdd0c19) (w 0x26360a285ad131a 0x227a700c07b1069 0x2aea799c20d1a52 0xd8a708ce110cea)) (q (w 0x92c5ba4d059a0a 0x4be09789789e6b 0x186410d846d0bbd 0x3cde0a28f2692f3) (w 0x92c708c1451c21 0x92c2478e109e73 0x9a425786109e77 0x3fc09c46118caa))) (q (q (w 0x103e2078d7a8cab 0x119a79ecc5b0709 0x121c5c744f989f2 0x1c04307898312fa) (w 0x51459881790486 0x3cee30b8f3a971f 0x307279fc05b03b5 0xc242254f418eb2)) (q (w 0x329a7a2c4171e87 0x35c42af818b0a9a 0x53c2314f478b2a 0x16547a3856502a6) (w 0x4d441b4f499ae2 0x3ae62ca8eb89e97 0x3d1e0f481291e8d 0xb027a1c41b1e85)))) (q (q (q (w 0x36443764f4d864a 0x11e42ca855c9e9f 0x3d4e31685e89ea3 0x1e62614cc2910fd) (w 0x3d560f58bab16ce 0x317e5da8c5f0375 0x2cf27abcb3701e9 0x20c0c44b3d876a)) (q (w 0x3d6e03989529eb3 0x172a7aec07306c9 0xe064cf897d0702 0x25727afcbc51a2d) (w 0x254c3f34f6197d2 0x203c5338a029ec7 0x15727b2cbf70a12 0x190c3514f6799de))) (q (q (w 0x15c4027849c8c87 0x14dc6ec404f8ade 0x15b4761449d8a7a 0xc942d04f69890e) (w 0x3db604787a09ed7 0x63a7b7c02b0dd9 0x360a40dc5651036 0x27bc4a84d83828e)) (q (w 0xbb46414f718c3e 0x3dc44f78b75150e 0x132401484709907 0x1dd46ae4f73899e) (w 0x15b466e4f759ee6 0x444368456d890e 0x4d44ff4cdd8226 0x22bc485887711c2)))))))) (q (q (q (q (q (q (q (w 0xd9410f8ef293ff 0x3dde1b286cc9de7 0x1ef27bcc0c90f79 0x5747664f7b8246) (w 0x22a42fb85749d9b 0x123c57f45f792fa 0x3df6094855e95ff 0x2c227bfc1451cbd)) (q (w 0x15c26e4b098a96 0x58c1ce4f8189ca 0x1b346c18bd09f07 0x2f462098dc50e5e) (w 0x3e1629a853b0029 0x1b32619c0751865 0x12642ba4f878226 0x151453e4f898286))) (q (q (w 0x123c45685b294fb 0x270e4e186008b67 0x2d323fec7fd1245 0x9ac7c14425884a) (w 0x1bb607b86ec9247 0x16ca5a6c1451449 0x1ecc2d9c97d1436 0x29dc2e5806b00ea)) (q (w 0x1b2c39b4f8b891e 0x5146cb46cb862e 0x1bf46768ca08e6f 0x692650c5ad028a) (w 0xc3c60e8c230682 0x232420c88b29f1b 0x1b063fb86c09f1f 0xcfc1898a151be1)))) (q (q (q (w 0x1a4420e86a6942b 0x1cac1f6835a9f23 0x9546518717043e 0x2e241c281491be2) (w 0xcfc3ab86dd14f2 0x2e26252860c84ab 0x324a5f0cbe112b1 0x8645e787c91006)) (q (w 0x2daa401c6230c3a 0x36ac46d4b6b826e 0x36ae35d8904979f 0x25627c9c64916f5) (w 0x8125dcc93f1772 0x1e427cac5a902ce 0x262464989050756 0x188c30e8be9101a))) (q (q (w 0x2ee44ac8f9511b6 0x2ee6478893f17c2 0x324a4a5c2451295 0x171c68c4be18c5a) (w 0x172a7cac741133e 0x290c2594f9783ce 0x18341cc86490af6 0x244c1c34a438c16)) (q (w 0xcfc08881131296 0x107c1278b709f33 0x28461d38a1096e3 0x10fa7cdc04702f5) (w 0x8343424f9d8602 0x1841ce4f9f8416 0x28ec17282849f43 0x35827d1c21900fe))))) (q (q (q (q (w 0x306a7d2c5eb05ae 0x12ac3044c1b80fe 0x5842314fa78ca2 0x38fc2b7416982d2) (w 0x940ba4e3f98ee 0x12647084fa982f2 0xfdc3154fab84a2 0x172a315c1e5061e)) (q (w 0x1c043d9817901b6 0x13a27d6c1451ad2 0xc3439a8fad0b56 0x112422583f707de) (w 0x5e40248cfa8897 0x2e2c1c485ab1f52 0x1da44c18d69168e 0x1260a2844b0eca))) (q (q (w 0x112e40f809d11a5 0x27404b814f0fe1 0x20a40a78f6c9ad3 0x64c0c68cad1ad2) (w 0x36ec0308dc09ad3 0x3eb6782855c9edb 0x1bda753c3f91d4d 0x2d2c57246f79e9e)) (q (w 0xc343ce4f4f846e 0x191c35287bc8f3b 0x14c453b4faf8c7a 0x142c50d8c829f63) (w 0x25d40bc8b070e02 0x142e24786130be6 0x10227d9c3a50d11 0xcac6f74fb583c2)))) (q (q (q (w 0x17c27dccd471f6f 0xd74107866f17c2 0x333a7ddc3f506c6 0x103a667c4eb09f6) (w 0x18ec334440f867e 0x3efe00188bc9f7b 0x3f06104820d0c19 0x6927e1c897094a)) (q (w 0x8641fa86251f2a 0x39527cac419067e 0xac46cf4fc5866a 0x367e15e82070416) (w 0x13407b802b1945 0x13141ae827705ca 0x1d5c36e84471cbe 0x30c47d788130ede))) (q (q (w 0x4c00e8419067e 0xfd4346888d0032 0xec4513488d913e 0x64009801d0fc6) (w 0x227c446860a9f5f 0x3f1e457820d0412 0x92c43d83c50f21 0x55c7d78fc71862)) (q (w 0x743d884d30fde 0x22bc2c880190026 0x106430d4faf8d6a 0x367e1de8d9e8c37) (w 0x3f1e6c08c431e69 0x16b46cd83f51ae9 0x21ec1e28e55060e 0x3b8a6bac4191f8e)))))) (q (q (q (q (q (w 0x743f183b11c32 0x1e6270cc0190026 0x4c00e8a191f2a 0x1f4c44e4a198032) (w 0x186c3a9830f07da 0x1e6410c8d811b0a 0x746ba8a19078a 0x386420c80190026)) (q (w 0x3ebc44b87b1115e 0x4c00c8d9f0fde 0x22ba1f6c6b5003a 0x22ac3058f33111a) (w 0x386444f8209041a 0x367c3f787b107da 0x7400980191156 0x82432d860a87db))) (q (q (w 0x83430dc2070bd6 0xcfc1258a52911b 0x1ad43f18799115e 0x4c00e8d3102d6) (w 0x1e620b5c3f50032 0xf143f188af0db6 0x1e8407e87870d6a 0x64009801d02d6)) (q (w 0xfb444d888d0fd2 0x1fbc7d788970f62 0x4c00c88ab1b3e 0x312a0b5c83b003a) (w 0xfb610682090032 0x223610682070bd5 0x76c290852704f1 0x149e19c845684f3)))) (q (q (q (w 0x227e45586bb02d5 0x2866106820714b5 0x12d2529c6b50f79 0x167c3794d318a2e) (w 0x5ea379c69909e6 0x35d60ba878b8f16 0xde26cfc4890ae9 0x17f270cc87f0042)) (q (w 0x265224dc5ff0936 0x3acc3a345ff8822 0x278c6364eb38e82 0x44465a49e3870a) (w 0xddc09a840c98db 0x81c10582b11852 0x3862158c87f057a 0x6410583eb07ea))) (q (q (w 0x59c6a7420b840e 0x2a4e0f08a929853 0x344a2d2c5a90b49 0x158265ac33f07ea) (w 0x4246854e198b12 0x33451e4ee38696 0x3e562d589f29e67 0x15727d7c0210ac5)) (q (w 0xb545224fc98b26 0x3e2a2f7cd510bde 0x15a63388569028a 0x15ca522c5970ab9) (w 0x1a4c7964d518cda 0x371419e89e29e5b 0xfbc1fb8375183a 0x1c243b68d0907d6))))) (q (q (q (q (w 0x32424f1c14502f2 0x3c342af865f0cfe 0x4b42b04fcb8b26 0x3f3e08886c29f9b) (w 0x1cb62e78d8b0e59 0x3c626c5cd9911c1 0x79c2044d99810e 0xb9c2098f948813)) (q (w 0x3e5622684490b96 0x143a211c2e70845 0x30227e8c5cf0c2a 0x157a7e9c1110432) (w 0x20e44704fd58b2e 0x3f661dd86889faf 0x20d27edc13510ed 0x142c032807b1a22))) (q (q (w 0x2bd40f28e110486 0xeec42b8929028a 0x123c4a7861311c2 0x164c49c8589128a) (w 0x1d403585b29fbb 0x22bc7668e468b67 0x3f747f0c8f71fbf 0x3f8e1dd8d109fbb)) (q (w 0x3e54317800b1f5d 0x1c2c3e2876d0f7e 0x242c0bc87030e12 0x2584494895d0d76) (w 0x1782005c3eb028a 0xc5c31786c50982 0x1f144c4898317a6 0x1cf40bc87030e02)))) (q (q (q (w 0x1aec48584e90f4e 0x24a44ae800b0a5a 0x2e1f5814512c2 0x2582260c1e513fd) (w 0x90c625473d95ea 0x2c33985cd070e 0x5e4380898304ea 0x2e4a281451272)) (q (w 0x21da4ffc085143d 0x2c032832718fe 0xcdc4ff87bd0a9a 0x25841dd8835115e) (w 0x8ac107836b10ae 0x16242c9822d129e 0x3f8a005c9611fb2 0x27e43de808504c6))) (q (q (w 0xeec11588350016 0xbdc711400b92c2 0xa741dd8fdb06ea 0x1ef4340825d166e) (w 0xeec4fc83751c46 0x1db43df8f9485ef 0xc4c0bc87090e16 0xbdc1f5873d0f4e)) (q (w 0x2c298807b1fb6 0x255c7f081450982 0x162449c89451fba 0x8ac1128fd90b26) (w 0x2384494895d045a 0x2e4b08fd710ae 0x3e5217bcdcf1215 0x257417b87a7061e))))))) (q (q (q (q (q (q (w 0x1c243b683eb1252 0x5140bc870b0f7e 0x13063ac8d08864f 0xc9c29686bb1216) (w 0x5140bc87090eda 0x162449c894500fe 0x24a44ae86890b26 0x23241b683eb12c2)) (q (w 0x1c945db8394864f 0x18640bc87071bde 0xdb416a820f115e 0x4ec464807f06d6) (w 0x1b5c3de49ff90ae 0xb0408583df0406 0x33345b68ee318fe 0x27fc4a782370ba6))) (q (q (w 0x2d7c49c836b05aa 0xdb41b888af151a 0x258442b832711ee 0xbde0f282f6864f) (w 0x1a22193c857064e 0x142c4a7436b86da 0x2a3409d8ecd1e9e 0x185c2478f3911ee)) (q (w 0x162449c894500fe 0x24a4457836b0b26 0x255c42b82f71192 0x25841b68371064e) (w 0xc9e766839885ef 0xdae2d5848912e9 0x242c0a289e30eb2 0xdd41a586bb11ee)))) (q (q (q (w 0x24a44ae8fdb0d0e 0x24e403f8589128a 0xdb642b88c90b26 0x215c1b681e515e9) (w 0xdc62558f9286db 0x24e24f1c74d1289 0x3a2c66649ff8c2e 0x1c044be8a7f12ae)) (q (w 0x11fc49c807f02f2 0x159464a85430a96 0x51446482330abe 0x3240774a1f93c6) (w 0x333c2988b37106a 0x18642428c2d09f6 0x11ac4a784b900fe 0x2db603284e2951b))) (q (q (w 0x225442c85350946 0x24e47e5847312ae 0xabc16882d9151a 0x11ac02087bd047a) (w 0x159433f854d0a96 0x253c464820f0abe 0x23dc0a28a1f170a 0x21661b789e3074a)) (q (w 0x215a4f1cf3b1271 0x23847eb836d10b2 0x287e7ed8bdc90b3 0x2382546cd8b10ed) (w 0xbdc42c836d143e 0x25844708fd70016 0xedc09a8bdc90b3 0x21640f2890b10ee))))) (q (q (q (q (w 0x2c17b836d10ae 0x2e4b088e11fae 0x2d5217bc479047d 0xfc17b436d8496) (w 0x10476f42f78aba 0xbdc23c8cee90b3 0x28fa17bc859047e 0xe747da83150486)) (q (w 0x7ac0df81bd106a 0xfd443b81b90376 0x156435d890b078e 0x215c46483590d06) (w 0x6fe1fa8e88837b 0x43c57a8a1f83ca 0x1a247b381bd0abe 0xb5416b893900fe))) (q (q (w 0x216411f823905ee 0x215c4648359041e 0x3b2c2f441bd92c2 0x242a217c3ab085e) (w 0x23dc766842f143e 0xb6465f89571e76 0xf42ad823f0472 0x25141ac820f021e)) (q (w 0x164c49c807f0b12 0x17a2217c8c910ae 0x3ed250fc2d913da 0x7ac3c688350ede) (w 0x24e442b861715fe 0x32440cd8e8a947f 0x242c1fa8a3f12ae 0x11fc0dd81b910ee)))) (q (q (q (w 0xb5c50f846b0bca 0x25141ac823905aa 0x164c43b842f0b12 0x18a47da41b99192) (w 0x33c29c80ec8bcb 0x185c2f2883503d6 0x18cc00a8e9b12ae 0x158c4f6854b0bd2)) (q (w 0x120c42b893900fe 0xd401c887707ea 0x83c485842f0372 0x20d2076c8c90b26) (w 0xb541fa85e516b6 0x253c5c2823b0c32 0x83c485887701da 0x164c49c807f06b2))) (q (q (w 0x1aec21788c910ae 0x1314586817881db 0x3b40de41b9828a 0x4a443b40ed92c2) (w 0x3ac08e8f78837b 0xa02217c1ef0316 0x10bc032809d13fe 0xe1c204813b106a)) (q (w 0x28344c187250ece 0xfd426287410e8e 0x242c2cb88c90496 0x23946be442f867e) (w 0x2cdc5408c671e0a 0x61623c85d3030a 0x5f42cb81bd0315 0x33341d88597030a)))))) (q (q (q (q (q (w 0x6161fa81a482fb 0x255c65f8e4902f9 0xb4416c82d7085e 0xd64107823f0472) (w 0x3f41d888f70d76 0x10be1fa84c482fb 0x1796125848f1575 0x3b42cb885902f9)) (q (w 0xc4c6e240ed92c2 0x3b42ce896082fb 0xc9c72983948c53 0x143c3224327915e) (w 0x1d2450d87a30f76 0x378c3f284c50e82 0x2a847d5824f0d9a 0x51419f86130b9e))) (q (q (w 0x14b455c424f891e 0x28bc0bc49ff8b56 0x28fe0358251143f 0x143c3228f630a15) (w 0x184c4f785b31de6 0x23dc1d78b5f1272 0x173c50d82751252 0x93c50a86e08b67)) (q (w 0x3ea44ed811117a2 0xcfc0a281b902ea 0x9d4494895d0b66 0x93e1fa897d1306) (w 0x3ea44ed81111945 0x5140dc8175070e 0x351c76645b3867e 0x23dc1d782611c82)))) (q (q (q (w 0x251412789570b66 0x260c13a8929115e 0x1ef2127c3f512fa 0x24e22d9c15f02ca) (w 0x8144e785a9192e 0x1cac39c83170b66 0x16244ae82410586 0xf470c46e18a92)) (q (w 0x172a50ac5490082 0x16042d48a2115ba 0x1b8415782d9040a 0x104c50a82410b66) (w 0x16242a48b8711ee 0x9d41ac820f049e 0x11341738307129e 0x1eec3b383f5132a))) (q (q (w 0x1d2450687c90e12 0x215c0f287410e8e 0x2c07686290e7a 0x2e1c47b424f92c2) (w 0x157c087835f067e 0x1b8610785890a92 0xd6c12f833d064d 0x21dc39183f50f7a)) (q (w 0x23dc766820f075e 0x24e2193c20f085e 0x9844ab8b5f1c0e 0xcf433a83950486) (w 0x2a7c09d83f506b6 0x10bc47b83af1bde 0x1b844a28327044e 0x83c457894f049e))))) (q (q (q (q (w 0x258400580ed0e7a 0x324c3368a7e849f 0x1b8c61a82c90102 0x276c65186c317a2) (w 0x3ea422680818222 0x201c1c3817502f2 0x260c4be87090ece 0x1d043a48a0d0dba)) (q (w 0x25141478417098a 0x24a44ae813b0b66 0x202193c33f10ae 0xe1c0ba81791f52) (w 0x25f44c1833f028a 0x201c3a487090e82 0x112422682e70dba 0x25742628a0d0ece))) (q (q (w 0x3eb2040c8571252 0x152410285bd0b6e 0xc9c04089450b12 0x215c0f28275041e) (w 0x3f7c47b86290e7a 0x3b4127822f0452 0x1cf41fa89610016 0x148c2be400b8016)) (q (w 0x1fc61b40818c12 0x1ac026817881db 0xc9e7418c66849f 0x10be03f8b1d1475) (w 0x71e07781c701e9 0x31ba314c5cf1171 0xfc44a546c38a9a 0x50c6f583168dc3)))) (q (q (q (w 0x1ccc39586cd0e72 0x1b8e226844905ce 0xb6a391c1970365 0xf740dd42db83d2) (w 0x86431443dd8366 0x1cf62c884d28c53 0x3f324a5c5b71e09 0x92c50e49db88f6)) (q (w 0x287630a85cf1122 0x189450e846d1d65 0x151467d4a1d867e 0x16841798db89443) (w 0xd8a2d0c0c914b2 0x1392163c2c7058a 0x306c2e54a81812e 0x361c5578574953f))) (q (q (w 0x157a550c14512fa 0x11fc2b24aaf93d2 0xc9c02f87ee9577 0x3c742af867f0a9a) (w 0xfc0a8c1510b2e 0x35c42594add8b2e 0x15241938c910a3e 0x3c7448e8add0cfe)) (q (w 0x5460a880110b2e 0xd1c57d85451a19 0x2b7629f8c7a868f 0x2c7638387890995) (w 0x245a5aac0110271 0xf1a48bc7570fa2 0x337a5adc15702ce 0x245c4074bb78962))))))))) (q (q (q (q (q (q (q (q (w 0x25ba48bc6a51026 0x66c0ec436986d2 0x16b40a2836897a3 0x263c0b18c3e97a7) (w 0x2f7607383950736 0x1a1260dc5bf11c1 0x3fc081857f0b3e 0x174c2a4855f185b)) (q (w 0x30fe3198cbe986f 0x59c2c24c4b9e0a 0x1d403586c898df 0x59c0f681d698f7) (w 0x115c79981d8992b 0x36ec7b684b29a1b 0x31460ab8c509a8f 0x1226c5c0c903a9))) (q (q (w 0x1644628404983ca 0x16242a4857c98a3 0x373e31a8cbe9b73 0x2b9a703c96513e5) (w 0x329a70cc5b70b7a 0x190c3534ca7812e 0x388e0418f188c87 0x196633486b90cb1)) (q (w 0x158a729c4b10b01 0x3a0e23c854d0242 0x16b431f8a2112c5 0x2df60968b7c9d37) (w 0x2aba638c12d18e1 0x3a5a2c5c5490b16 0x1c1c4cf8725123e 0x3c62557c68d0e02)))) (q (q (q (w 0x14040b281eb1a3a 0x157409084850fde 0x217c295803f0e9a 0x152464b85cb103e) (w 0x16a470588cd03ca 0x34762c5883f11a6 0x1fc5dfcbbf0abd 0x34644658b871162)) (q (w 0x1efc3d9870b133e 0x7942a488d31a3a 0x382c466858b107e 0x15244ec4d1d8b52) (w 0x4cc77f4d1d9a3a 0x347668e8e189dbf 0x280476f803f0ca9 0x152468e8d1b040a))) (q (q (w 0x3fc2324a018b16 0x34766dc8d1b040a 0x157468e847f1c31 0x21fc500803f0e9a) (w 0x5947294a018a92 0x24aa70cc5491b73 0xfdc21041a18342 0x31dc17883d313e6)) (q (w 0x1d643b0868d0d4e 0x1d8600b8b5487a7 0x34b2495ca0111bd 0x162446f4a0183c6) (w 0x28f422b492b9256 0x34b606480f096ab 0xc844878a3d15d9 0x2bb62418bf08643))))) (q (q (q (q (w 0x1d3260dc92b1835 0x15242c4803f1a3a 0x21fc60d88df1a3b 0x3b8e20c8d149837) (w 0x157a2bcc5790d65 0x262457e4ef398d2 0x5a46024afd8f8a 0x16c474e4eff88f6)) (q (w 0x1d044cf8c770d4a 0x44c7e745b18d1a 0xe062d683809d3b 0x37d61ec82d31be9) (w 0x6641ce80d503a5 0x17cc6414f1d86a2 0x13ac28b8fbc9907 0x31fc18f81ff1aae))) (q (q (w 0x2d7c3c88c910d02 0x2fbc74d41ff8776 0x1f442ef857508da 0x203440787c514ce) (w 0xaec24785cf0b5a 0x11b472c4d578c26 0x27bc2ba804d1d36 0x123c6ab861316ea)) (q (w 0x1f445238a670b5a 0x26dc7b889ef901e 0x203c3e881fd0be6 0x11be014846e96eb) (w 0x15d42b786711bbd 0x2e626abca1b12fa 0x14125ccc4b30a3a 0x3692057c481015e)))) (q (q (q (w 0x154c52e4ddf8952 0xdd41c786d294bb 0xc041ce46d38696 0x12ca72cc267114e) (w 0x147c0b0801f0fea 0x5c306860b073a 0x153434283e30d2e 0x1b4a0b0c5d30696)) (q (w 0xf941ef81610246 0xd2c2e9854d0d0a 0x99c65b82c082c3 0x1b4e0b0801d0ba6) (w 0xe64160836f1a99 0x741a580ff1cb2 0x3fe2e986d302c2 0x8cc2f582dd06f1))) (q (q (w 0x58436980ff1cc2 0x3fe1a585d3003a 0x6a0b0ca1907d9 0x1a142a58f051552) (w 0x12cc02f839d07c6 0x32dc160834b0c0e 0x19240b085d3183e 0x17b4572846285bb)) (q (w 0x1b4c6008cfc8da7 0x174c16e860d04d6 0x1b4a16ec16101fe 0x18241358465046e) (w 0x58407f85d30c16 0xb7423c8cfc9a9b 0x182216ec5d31a9a 0x300423285e90cb6)))))) (q (q (q (q (q (w 0x174c07f86d3046e 0x369207fc5d30c36 0xb7407f861b8962 0x295c6ce40ff8ba6) (w 0x1b4e098804285bb 0x6a52bc2331ad9 0x17a267ec6511e5a 0x349469f4d4d9e0a)) (q (w 0x34962e98f051a9a 0x3f2a505c3511415 0x204c36e8363021e 0x15826b6c5ad12de) (w 0x28c0198c910cfe 0x137427085410cbe 0x11e46e740a38b26 0x369454082389b4b))) (q (q (w 0x373e2ca8ee908f2 0x3966232846309c1 0x398627584ef0b85 0x35a2796cdb30d91) (w 0x54c7ac4d69936e 0x35cc7bd85629e67 0x1fe42e54d7391c2 0xe146fb83868ff3)) (q (w 0x18c423684c89bef 0x3d6630f87590a1a 0x3d642868dd50d91 0x15d42b7854513e6) (w 0x1cbc3c087dd18ee 0x267c4be87330e6a 0x25bc1788c768a1b 0x15be17d826c85e3)))) (q (q (q (w 0x3b7a3c0c5b718a1 0xd540d04c51826a 0x28462148a108343 0x285a6eac1371e9d) (w 0x164c0064a178782 0x169e2a585a6801b 0xbda13cc5c104f1 0x12ac04042f78b26)) (q (w 0x2bfe30b8afe8103 0x306264ac42b1929 0x18fc6684c198c3e 0x2d960f58b6499a3) (w 0x27fa27fc4ff199d 0x185c07649ff8912 0x18a630a862881db 0x2292190c1f90641))) (q (q (w 0x44460448a59e12 0x333e0a28e649813 0x1792154c2a90f39 0x5b46b445e58c2e) (w 0x317e09a8c5e8f3b 0x32ea51fc141147d 0x117c2b442a98552 0xf4e5f483d288bf)) (q (w 0x6ea2b4c12113d5 0xb566a583dd05aa 0x32ee0a2833f1cd9 0x1a5c51e819f0849) (w 0x109630e8bce833f 0x396a5e7c475187d 0xfdc61a4c3f866e 0xd243f584e89ad3))))) (q (q (q (q (w 0x50c09f814512a6 0x187431182ab1926 0x182a155c95309d2 0xd2633c8ab305e6) (w 0x1f8a311c2af16d1 0x45e2328467022e 0x2ee05d86370a09 0x3e4a095c12b05dd)) (q (w 0x174c554801b095e 0x1fae05881b68a0b 0x2da62168427147a 0x3acc01480251171) (w 0x92c16784c50502 0x9610c85cf067e 0x190a45cc1211a75 0x29a64cf845b14d2))) (q (q (w 0x1a041a88dd10581 0x399623884cc9cb7 0x39b62dc81e91d75 0x35fa75dc29109c5) (w 0x2cdc5034d7f8c32 0x3b1e7638d469dbf 0x283468b81130155 0x1d4c3e987250e9e)) (q (w 0x37923a9c3870157 0x17ec4e94f4f874a 0x1d5c3b78d889eb3 0x98426c8a429b13) (w 0x1c2c3df838089b3 0x8bc14f4a438e02 0x3d9e02f8a589ec7 0x32e27b8c4b318cd)))) (q (q (q (w 0x30e27bccccd0cb6 0x1a0c5424c39842a 0x17042d04a8596fa 0x3cce0f78f3296fb) (w 0x5ea7bdc3151669 0x18ea7adc1751eb6 0xbc2281c2df0a06 0x12a46304f938b5a)) (q (w 0x3d6c3bc846e98c3 0x2f166d98bc514e2 0x176a5fec48917f9 0x1ad44708fad8b5a) (w 0x382c46588cd1f7b 0xfbc1a28d129f97 0x3f3e24085649f9b 0x3d321c2c5770709))) (q (q (w 0x26462e45778662 0x3b8a62ec0151f0a 0x2baa7a6c8130ede 0x233c6d9817b17fe) (w 0x1fc70588cd03ca 0x1a342d68a689faf 0x1ad44a988e114fe 0x3b4c2368bfd09d2)) (q (w 0x25f43c48cef11ae 0x4cc0bd87010e0e 0x159442f8543021e 0x233c46d807f0aba) (w 0x9d423588d503ca 0x29a660d8e0b119a 0x290c55780731141 0x23842d68993178a))))))) (q (q (q (q (q (q (w 0x236446b86150d6a 0x233c46d8ddf19de 0x23547e5827503ca 0x31440878fc90cfe) (w 0x217c679846b0aca 0x234c60d8e0b119a 0x3c9457348a194d2 0x138440f85170a7a)) (q (w 0x29a6032807909ca 0xbde7e482f717c9 0x2352557cfbd1195 0x2b9e5c38c1b1f96) (w 0x301a450c8a11162 0x267c7a18d951b1a 0x1ecc3b7898912fa 0x2f1634687bf0f6a))) (q (q (w 0x301c4f98bc11025 0x16b47b285ca9783 0xc3c4dd8d9497cb 0x284c7a149bb87ee) (w 0x308c5e0896f1ecb 0x236c5e28be50eb2 0x1a344dd85ad119e 0x3ef670588cd03ca)) (q (w 0x3f2e7a18a131f25 0x1d943b687bb0701 0x1b240398bbe9fbb 0x36cc7ee8bfb0e5e) (w 0x15147e58bc11486 0x16b44dd8fbd0a86 0x79446788db0d1a 0x233457388b111aa)))) (q (q (q (w 0x2efe57c8c1b1c16 0x3a6c109c2130c55 0x16b47c4861713e6 0x234c23c82f69f7b) (w 0x3f2c46788db1f7a 0x25bc20a897d03ca 0x18f466688d911ba 0x1a3446a85ad18ee)) (q (w 0x235c35a88e1133e 0x233457388b1177e 0x33327efcc1b1c16 0x6c57f88d90c92) (w 0x11fc3f7854b11a6 0x8c45c855f08f2 0x43c5ff885f0aca 0x1e0c6d9817902f6))) (q (q (w 0x7944678fdf0e02 0x22c45df88d71142 0x235470588cd15ce 0x11e453448a19836) (w 0x235c450807f11a6 0x228657388b1177e 0x62c243813b0709 0x207c2a081f509c6)) (q (w 0x299c42f89e91dc6 0x204c407876f0eae 0x23842d68d2f0832 0x23343c38e311196) (w 0x20fc60d88d51c16 0x2cdc63343859142 0x3d346974a699afa 0x23342258e0915cf))))) (q (q (q (q (w 0x306c46a8a4d1c16 0xe14450883f0772 0x228441f83b911a6 0x205c0a8818a870b) (w 0x1b6c57389e911b2 0x382c46686b511c2 0x20fc1dc8c1b11aa 0x5461c288a1149a)) (q (w 0x23c0418d3b0fdd 0x382c4668ae7103e 0x29341dc8c1b11aa 0x2be4450883f0306) (w 0x165c0a8c68902a2 0xac12b8ec0870b 0x7947ad8fcb17f6 0x6000871d1f5a))) (q (q (w 0x31ec0008e4f1161 0x13a43ac8a8b18b2 0x1eec53e85cb0a5a 0x1dbc385872914ce) (w 0x3094409880f1022 0x16b44658c910c7a 0x235469488e11f5a 0x234c46788db10fe)) (q (w 0x382c466883f03ca 0x23ea12bcc1b0be6 0x15d42368297097a 0x207c53388a5066e) (w 0x1f0c298880f1516 0x16b477b8eed12de 0x4ec470841113fe 0x98472086b51bf6)))) (q (q (q (w 0x233c46d887f075e 0x122453b444b91aa 0x22865e087c38a5a 0x1a342d68fcb1376) (w 0x23340f288cf11b6 0x3b4c57c807f1c16 0x20fc0f2844b1162 0x235446b8e0b119a)) (q (w 0x233441f88d5155e 0x17342e98c1b1c16 0xe1446982570d02 0x25bc2088b7884af) (w 0x3eb42d689ef1196 0x233c46d892b11aa 0x20fc4698e0b119a 0x235c12b88d9070a))) (q (q (w 0x320a225c1510d0e 0x171458348fb9436 0x1b4463d8e9f1257 0x112c57c4aaf92a6) (w 0x36543e38be28897 0x16b44f78e970c5e 0x2be43e3c6130d1a 0x382c46688cf11b6)) (q (w 0x306c46a88d311ae 0x36525dfc25711b2 0xaec74b8e9b152a 0x2be434685ad13de) (w 0x158c42f8c51008a 0x382c46688cf11b6 0x1a0c12b88d90c26 0x11ac60d88d50896)))))) (q (q (q (q (q (w 0x234c46b8bbf08da 0x5ec0168afe8897 0x79438087831fae 0x235e03f8e0b119a) (w 0x25f46cd84151f79 0x29dc15d852d11ae 0x22c403f86171f96 0x20fc0f288cf11b6)) (q (w 0x22c62d68e0b119a 0x97c3f786df10bd 0x396c64f83990906 0xebc43f88a31c8e) (w 0x207c19b8a6290bf 0x2ae43f78531045e 0x217c09d816302ba 0x232c45883af0b5a))) (q (q (w 0x1ad4470868d0dfa 0x20fc0f288d3111e 0x236470588cd070a 0x292212bc44b04ae) (w 0x23521c2c3ef07ee 0x26c212bc2571836 0x5460a882570972 0x1aca12bc0b11635)) (q (w 0x172a225c5850c0e 0x49476246078a5a 0x15d47d48e56824b 0xce42a08b668dfb) (w 0x284472d83968fdf 0x20fe04c8f62903f 0x2d720a8c15111bd 0x15413942df85be)))) (q (q (q (w 0x1a5c6e88e3884e7 0x50471e485f8ba6 0x1d8e290876290ff 0x250a447c69707d1) (w 0x2a1442248a38d76 0x13f428b8c20908b 0x42608481509163 0x32da465cb91001d)) (q (w 0x192c54e48cd8ba6 0xd1420e83d6919f 0x354c1bd46918d22 0xc846f448d3967e) (w 0x54c70e48d5947a 0x293c5be879a91af 0x6640cd81970582 0x7ac44d89e503b6))) (q (q (w 0x236605980b111ae 0x1e6c2a583db0219 0x3340648a4f0582 0x236e44d81d3019e) (w 0x293c2d383df0581 0x226c06781d1019a 0x1e6a0e8c0b30162 0x361a2d3c6df02c6)) (q (w 0xff448783050486 0x25f44b88901147a 0xb344f943fd9136 0xd6c3468f910d3e) (w 0x100c1718151067e 0x245444d8949147a 0xff43a087fb07d6 0x24046768d6e85c7))))) (q (q (q (q (w 0x164c24242e385c6 0x25341fec55f0ac6 0x237e53385710a86 0x238658485c1149d) (w 0x293c283852305c5 0x203c4a683fd0a96 0x235c426813b11be 0x253c2d485a711da)) (q (w 0x236c0e881d911c2 0x7ac05880ad035e 0x32320e8c0b3035a 0x744171c93b02ca) (w 0x2cc05881eb11b6 0x7460d681af015a 0x236e2de85b7149d 0x251c0418ca11099))) (q (q (w 0x293c28c861101e6 0x19fc2a5854d08ce 0x236c49d894d07fa 0x344a308c0cd1136) (w 0x79467685ad132e 0x4ec48083eb11bf 0x75446b884d05c6 0x10fc4a780cd0c22)) (q (w 0x37d41ec890111da 0x10442138def086a 0x226c0d781ad03a2 0x2b405980b103d6) (w 0x3960728528835f 0x12b417c830100c6 0x66c0b2801b03b6 0x7ac5ab81b50f36)))) (q (q (q (w 0x236c06681af015a 0x3eb447641d18166 0xad41838bf485c7 0x3a4294443f963e) (w 0x10fc4a78657060a 0x17c02e884d11da 0x6c0e488d70b4e 0x7ac0668b570f36)) (q (w 0x66c05980ad035e 0x39602b80e481d3 0x394031851701e5 0x76c17c830105ea) (w 0x1e6c0cd801b01d2 0x2cc0f58b57036a 0x24ec06681af015a 0x10fc47640e583a2))) (q (q (w 0x168446c85a7109a 0x2b40f582f505e6 0x3a64a7893b019a 0x1544268bc905c5) (w 0x3ca071c08301c6 0x24ec06680e301d2 0x148c470894f03a2 0x6bc3a58a4f0a32)) (q (w 0x38e07280b303d6 0x25347d68fd51099 0x1e6c36f854d11da 0x394470894f01c6) (w 0x2b405981d11276 0x38c58082c081c7 0x7ac0d780b11136 0x240435d894c81c7)))))))) (q (q (q (q (q (q (q (w 0xa641e640e381c6 0x9040d784570d76 0x240402e80530162 0x169c4768129144a) (w 0x4d40a888e1129e 0x236c49d81d30276 0x4843cd80c903b2 0x38c0d581eb015a)) (q (w 0x289448083390166 0x169c4a7893b11da 0x74c47088db0276 0x6ac05981eb03b2) (w 0x1e6c064813502a2 0x39605680e30242 0x1d5c54b881312e1 0x5944cd893b0eaa))) (q (q (w 0x6ac0f581d50276 0x4d40a88129109a 0x38c090879b0192 0x109c4808411015a) (w 0x37bc4768435129e 0x3a6058889b01ca 0x3a446d8b4d1275 0x10d448088ed129e)) (q (w 0x54407284271bde 0x38c0948135109a 0x38e05980b11136 0x7ac0d68ca51479) (w 0x1b746c484c481cb 0x6ae2168a3c81d3 0x2e920d7c5bb1719 0x219c0a841c99896)))) (q (q (q (w 0xd2c1d18d2a83a3 0x16b46c6804e83b3 0x157c2a58ba4809f 0x32aa171c13513d6) (w 0x17ec42942f58116 0x10fe03c83188603 0x26822d0c1331349 0x92c3a945a78d1a)) (q (w 0x296c01e8cd68b77 0x18462c9847919fe 0xb2478b83d5087d 0x2ac01282810c3a) (w 0x18546ed8d85059e 0xf56125833f0432 0x2ae19f80ab1b01 0x51445487011dd5))) (q (q (w 0x1974749443f8b5a 0x19764898c4e8caf 0x333a3a9ca491831 0xcfc2dd48678496) (w 0x16d451189fc8b77 0xac37b45b58d26 0x236625184dc91af 0x236e1388cd91bd1)) (q (w 0x23862748d5d1875 0x243e0eb852503a5 0x363a1cfc39f02a1 0x14c1cd49718686) (w 0xabc31d499b80aa 0x26865e381508c77 0x32e13280cb0609 0xd8a4d2c75d0841))))) (q (q (q (q (w 0x28f458049b1859a 0xc8e0f68323065e 0x2692095c2310255 0x156c2f449a58e56) (w 0x1a242e98c910cb6 0x28462e98dd093df 0x12c44cf8c2511d5 0xd541ad87e30e82)) (q (w 0x152c4d48685067a 0x3bc4107828910be 0x196c32485eb1a9a 0x23dc1fa8c910c7a) (w 0x238c50886b51c72 0x174c1dd83c102a2 0x29ca1aac6891106 0x28461aa868902da))) (q (q (w 0x218440b8e511a99 0xd8c3b7810f0812 0xb0c10788130b62 0x3e946b085eb184a) (w 0x1ad432d864911ee 0x21041e188e307ea 0x174c648863d1422 0x22cc34488f1000e)) (q (w 0xf0e0a888eb06aa 0xdbc2af854b1a99 0x324432d86490bd6 0xf0e34485d30786) (w 0xc9e25883271ca5 0x371c78286c31a49 0xc9c04087e3186e 0x2062e983550a92)))) (q (q (q (w 0x174c0408a1515c9 0x17c0ed40818786 0x54419e8d42864f 0x83c116885f19ca) (w 0x17ac6a686dd0aaa 0x192432d88130bd2 0x18f444188f7184a 0x162447585d31922)) (q (w 0x1ad435d88e30102 0xf0e089885a86ab 0x1b745338e6906b5 0x216e6128813101e) (w 0x17ac41081eb05a9 0xfd432d89ef0812 0x1dbc1aa88b311c6 0x18f461288611026))) (q (q (w 0x23dc0a885d31922 0x1aec04086871c6e 0x217c2c488ea90bf 0x4274485f8102) (w 0x5ec296800f0eb2 0x342c47181e50b96 0x2c0c1608045069a 0x19243258cb71ee2)) (q (w 0x1ca453387bb14fa 0x203c408876f0e16 0x23dc61285ad1026 0x23a4475807f1c6e) (w 0x164c2c481351082 0x1c2f988610b2e 0x18f404088f11106 0xd5445985d31922)))))) (q (q (q (q (q (w 0x3c3a000c85f06b2 0x1362007cf431bc6 0xebc3308e551cb6 0x3322040c5d3183e) (w 0x3004208826b1e16 0x54419e8353030a 0x1d921aac20f01fe 0x10444ca84d998e6)) (q (w 0x3aac231815d072e 0x104005868d06aa 0x196c34385e90bd6 0x174c6488d290c7a) (w 0xd5607f815103ca 0x58242fca5d003d 0xb520b0c3550b12 0x7ac2f485eb0ab6))) (q (q (w 0x102464988150c5a 0x20343b78989106e 0x215c3468c251026 0xfd42208597107a) (w 0x2040b08c6902a2 0x174c6948c910c7a 0x16c41b1416181fe 0x157c30d810f1096)) (q (w 0x353436f854b1802 0x7f44288857106e 0x83c07f815107ea 0x305a16ac5d30bd6) (w 0x2ecc34f85cb0a12 0x204422e89890f76 0x30942d6885b101a 0x43c74443558d1a)))) (q (q (q (w 0x24b42a5807f0abe 0x83c45e84791a9a 0x1a62284c1e50bd6 0x1544672857f0b3e) (w 0x186c0b48c0106a6 0x79400583550a12 0x10415982c305aa 0x17ac6b08207041e)) (q (w 0x2e1c48e865b0bd2 0x34a432483f502c2 0x18f407f81510bae 0x349a020c5d31922) (w 0x163468041619c8a 0x106020800085ab 0xb02040c081170d 0x6ec0da80b107ca))) (q (q (w 0xd567728cd70ab6 0xd541f589671ac5 0x218c64b8823172e 0x203440889890f76) (w 0x162447f8c250b5a 0x7242a588870c7a 0x242c3468c910c92 0x118a1aac5d31a52)) (q (w 0x22e44118b971eae 0x20443dd8863192e 0x14264438c250b5a 0x2d3c30d8c371801) (w 0x17ac7d284830a12 0x1a2432d865f0bd2 0x1e1c0e4884306aa 0x192460f863d11fa))))) (q (q (q (q (w 0x3fc32b8d291216 0x1042e98c910102 0x16020e4c0010d76 0x152c3084355871e) (w 0x2040e48bcf174a 0x407f86bb0c92 0x602085d31922 0x324a020c66f1925)) (q (w 0x15ec0b040818e8a 0xe541cd8681108e 0x5865c38261075e 0x44c08889c5155d) (w 0x157c08e81168393 0xeac42141178a92 0xfdc39a43ab8762 0x19b4040835c8a13))) (q (q (w 0xd722bdc3f50cea 0x58c5b140418082 0xa9a2cfc34b074a 0x2b2a153c219141a) (w 0x3f2c45044298852 0x7247ad45b18b5a 0x172c2968a8b09d2 0x7266d983651c3e)) (q (w 0x30941788bfd14d5 0x1d043a3899f0f12 0x1ed40e4461186b6 0x186403f82a70e06) (w 0x12a0e4c2191812 0x19d40b8844d13c2 0xa9c312836304f6 0x79410c8c09141a)))) (q (q (q (w 0x222a025c07307ea 0x2ff47d18d9d0ce6 0x291c54188730c4a 0x1d9c3b48a0d0f8a) (w 0x2a2a13dc07f0432 0x4440b88c7b13fe 0x172c2958f0c8caf 0x222e0738580908f)) (q (w 0x370a450c00302a1 0x19fc4e749678856 0x71c01980a6938b 0x3c3205ac0b50a7e) (w 0x4fc17f41c7821e 0x21024adc17712b6 0x273e475873d0006 0x1f144b8897919f5))) (q (q (w 0x183c1218a3b0e42 0x1a3424384890922 0x30e418c49e180fe 0x3e8c6ce8873192e) (w 0x1ca436e87c50f66 0x280c3d687a512fa 0x1c64885cd13c2 0x23b410c861911e2)) (q (w 0x173656c85ad0002 0x21cc6d18bf91a91 0x299c7d18d9d1476 0x203c39486dd1312) (w 0x86430c8813101a 0x18ac2d849e180fe 0x309431e85cd03ca 0x1c2f9807f13c2))))))) (q (q (q (q (q (w 0x23b410c861911e2 0x173656c868d0002 0x2b5c121830f1535 0x1e944068d8d1c7e) (w 0x238c1fa82a70e42 0x173442085970d8e 0x17cc56c868d0b5a 0x173600088ed0c32)) (q (w 0x394c2af812d022d 0x152435d83c716b6 0x173447587910b12 0x45e13a888306b2) (w 0x2f922e6c9cf02a1 0x26ec5e089cf978a 0x79434685ad1f96 0x27be47188f1000e))) (q (q (w 0x28464208a4d01f9 0x1aec35a88f713de 0x447681170b9a 0x26ec30c85b0822f) (w 0x284403f81e515b2 0x1c2e686bb11c6 0x19b400088ed11e2 0xfd457745b1822e)) (q (w 0x17cc56c85ad0c22 0x19d430c88f1000e 0x44768219022e 0x1e422e6c5b100fe) (w 0x5b42e688eb14e6 0x17362d8835904ea 0x1d1c09487c915d1 0x238c1fa862510c2)))) (q (q (q (w 0x8642e688410d8e 0x186408b86750b62 0x210208bc00111da 0x16c608b88b30b3a) (w 0x105400289d70ff1 0x17361fa8e910836 0x13a46118fdd1329 0x44c08886d10d9a)) (q (w 0x7942d68e9f0b9a 0x30945fb8a6a8b9b 0x1fec402899f0f76 0x17362e682a11b2a) (w 0x23c4003879111d6 0x29aa308c68d03ca 0x267c6128f930702 0x19b640287bb0ff6))) (q (q (w 0xabc363c64b03fd 0x21843e4c1351c4a 0x17cc56c861102a2 0x22cc00088ed1106) (w 0x1aec47185b1022e 0x17360f285cc8c23 0x23c400385f315b2 0x5442d8800111da)) (q (w 0x45c45986110776 0x2b6208bc6bb11c6 0x218208bc1170d1a 0x157c3f185b18242) (w 0x152401f85491b72 0x45c308c8eb0b12 0x14d429d8dc6822f 0x12842398dc693af))))) (q (q (q (q (w 0x15ba4f7c4e509c6 0x39d4294829100aa 0x2d7c2398dc70c92 0x23a44eb89ef09ba) (w 0x60c1e3456f822e 0x11920c1c0571556 0x135c2b280330b62 0x220c4f7856f00ae)) (q (w 0xce08b88e913ae 0x183a2b7c59311d1 0x23413184e30cbe 0x4a42d8c4a9078e) (w 0x22e41fe84f7026a 0x1aec44180010b42 0x152c4748b5f09de 0x15bc01985a190c2))) (q (q (w 0x164c2d04033822e 0x19a22b7c11711d2 0xa44558826d0c76 0x192473a89ef00aa) (w 0x39842b785c313ae 0x45af85930d6a 0x18442b3811711d2 0x1ec62440338066)) (q (w 0x15be62687f8822f 0x794315800f1e86 0x39c1aa45a180fe 0x168415643558066) (w 0x1efc4398fa3132a 0x1c2c50687250eda 0x18ac38187070e12 0xbfa308c61900fe)))) (q (q (q (w 0x1fc30c8a3b049e 0x1ed44068ed685ff 0x44c24b86cc8c77 0xd8c212873313e6) (w 0x18ec506898910e6 0x7947e989bb1f96 0x8642d6868d07ea 0x273a212c45d02a2)) (q (w 0x189460c867509ce 0x187c31d8a0d10e6 0x864212885b1376 0x1a341fa81e51f96) (w 0x3092212c5ad02a2 0x1d64535800f1426 0x3ddc007445d9f96 0x3f745218ea101ee))) (q (w 0x252422e852d06d6 0x7942128e9f122a 0x117603f85ad02a2 0x1e0c3948e990d51) (w 0x254c3f044978f1a 0x9ac3f387b10046 0x17cc4cf86a90c86 0x273c8f90b5a))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136904701681718),(1,1026920226614485017),(2,51177428023221085793878941840464576518),(3,1491011),(5,17047003262),(6,1121522215256924358),(7,1000352270494106844472881258528),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,12147925126),(18,314468205850280745918492221481),(24,7674638256168252850309),(25,136904701296694),(31,14497235077),(32,114859316544163674591764500),(36,262469584900340222257155743761),(37,567626879249067419542676478572880514457609),(39,945889557857558013181027827784),(64,1391679362315067445),(81,616563962446685059855477309574),(84,900812294652559497),(85,31133566376633007601950745),(87,1062963875027230853),(90,37056388771702493383175822448952221830),(93,936861435589664925),(96,108313439338637),(99,1216014784571498502),(101,71938096854073946101915783),(106,113260906021007),(113,1026907036435193956),(114,477902286114187410320435323021),(115,136904701436071),(116,130868618329269356340879401),(118,89464311009554755215458329),(125,18924920855),(126,16711614617),(127,127008962437301),(131,136901480063129),(132,869298643609600052),(133,58035486826500206619754644),(139,28412708568775945795829777),(143,815235105438089240),(146,65287897924442826694860933),(147,55617266207344130883035289),(149,7121289988699245977733),(151,869298094323679385),(165,262466864817196528852743110662),(168,1474612),(172,65288783485265699161669767),(176,9187518990185194250409),(180,7932987261437885997188),(181,12886237208),(190,122105418783589787157012497),(193,492758170901037906384802455689),(194,2398355981899552555040),(207,66195809909387146512580765),(208,118210050556051),(210,19647332235247982129479712),(212,59488125375526724659727937540952178758),(213,869299744127860893),(215,1148554259388358860),(216,6936791011218812985484),(220,215419702752330945951726510088),(222,139648245604478),(223,19647000085756717750714376),(224,1004406081533935756),(225,7674638251220450508936),(226,1004389038701052044),(227,1121523314768551957),(228,294021579339373776168657453680930828058649),(232,77078282130749906077515828),(236,100617461989529),(254,548888),(255,5050909320591844389862265844940957),(256,450414394401693767),(257,1121500773102297223),(258,136904097587350),(261,10939277373),(265,31434469589394465681899525),(272,10773348923201055662084),(273,6004316231099598000573751083728900),(284,810742502202318980),(285,1026919682631073957),(286,1026915284316102788),(287,1026919682362613892),(288,1026919682631049348),(291,2150190453584585897409895756611588),(295,10330505465492771381255),(297,7261830578286269596025549368918022),(298,4828255632155160073100154185134072239816556584),(299,7674624745370176069774),(310,819750800968704134),(311,1035927981531660455),(312,1035923583082487942),(313,1035927981531652233),(316,9408807865323961450646),(317,53337382951558713939734687847962451993),(319,1040433780048076967),(323,9187514494830830223527),(326,13245230663270069223432),(327,215421214167891416914290016281),(337,16845930644),(339,126038486156694824600117289),(340,262467771954364185479509131313),(341,68629102813472022266367755982892883972),(342,38085074311363111413989420),(344,105565465632820),(346,4685968438514355200025),(349,4685968447862754435145),(351,267426484283635819374929559620),(352,102266259734690),(355,1387137825576951828),(359,89767428043307229095829545),(362,9187518998432269762696),(365,122056328028307),(366,97020134275630486685777945),(367,130302598029444),(369,65289595223077434135126080),(375,7121289988698641997972),(376,210015244501039),(378,7969898764533436194951),(379,9187509983536097951912),(382,8818399452329718177942),(383,221519073556901781192515481894693867615553432680808452),(384,846789374361613975464884625433),(385,131401304367238),(396,32038895664264827462058000),(397,8449478080004202184840),(400,7121240438656910631052),(401,869292045734486164),(403,8191250689517230866567),(407,106115355779234),(413,140203706269883),(419,4501446954581060010003),(420,77078282337941328869294242),(426,616563963000163950958151524406),(427,837769598330101906),(434,10330415389651463372805),(435,7969862735736215904406),(436,4685896380920115945494),(437,26297051490962197321007112),(438,11437445226701668032534),(440,127008962699471),(448,15238595941777751531552),(450,4685972950910142783549),(456,226507583488060),(463,106115288719412),(464,101717107875892),(469,1121498024322269208),(476,101715093651496),(481,32039412209129885962248198),(489,115457101669573058766544950),(490,314467903544872230031234244633),(491,126035017979635242799349786),(494,58035080944075843199729804),(498,124258908332187),(499,4649056940367882600514),(502,127007955943587),(505,96725429056282854917668884),(509,869299743725289634),(510,9187505484884809515140),(516,1441187618913329169),(517,105565801316508),(519,26296424243129542303227924),(529,11732696719070832541745),(530,3894668340702421821763744459726873),(531,106115691282594),(532,8523265057949247488175),(535,250085952787394322802864758806),(537,1148522920622260386),(538,140200551743650),(543,38386604753953823802990609),(549,5172633488774476053746941877870742),(554,2941225),(556,80273342496835),(558,37886892548210804799517206871084965913),(559,17282053248819737468024166297056256023),(561,887298196832829572),(562,896305396087570564),(563,950348591616016516),(564,124804368744580),(567,178125716103177),(568,178127595151364),(578,1026932878649892996),(587,54669187016397550308893098451094806536),(589,7261909808262209505806627541467208),(590,8043721778971679006760),(591,972895731106570441),(595,1148554258851373191),(601,963883583378350214),(602,1035941177416278150),(603,69521204585161854402232454),(605,11363649242107861958661),(608,6490633540033351781751362412683296),(609,828761849185247365),(610,1387141674270367780),(617,136903694655641),(618,7748537843896668143750),(620,1445725307562475582),(627,4605418336308792567179694554319320183931928601),(628,224307486244930),(630,923326993851793540),(632,932334193106534532),(634,1031448573240713380),(635,986377388634980484),(636,65894242622850078675615876),(639,9371981930071911170222),(641,15906668685),(642,1040457422635303047),(644,15089914069593136513070),(645,20937430271891785886033951411335774216),(646,37728668508698045875800071332526925299485801562156),(647,108211847831768195333218336),(650,128452427041132916653998094),(659,7121298999747529670801),(675,224306144108562),(692,972890232944042131),(694,767592648161374726387134816306),(695,67299307009260660659972743582577950752),(699,102266460979345),(700,77078245444445487419154622),(701,486434393851076628),(709,14429659188),(711,119307279974472),(718,16711491737),(719,1121523313090666631),(720,32156604313392685876515959584575877408689666424857),(721,120411020026004),(722,193529013477408),(723,572016532612694076),(728,4685771469296113970835990668050567),(729,1144032512986611838),(730,631415616657173125778357067908),(733,31133566345106709893292054),(742,172883715272960447690134373684768751919129),(744,15369691337),(746,15436906723),(749,4685896380920317272089),(753,89464348038143194538647559),(754,31133049917338539434254358),(755,8781681617762845589669),(759,69219341984059482428383380),(763,124825465155388385798840342),(767,1441256888481521689),(770,118761685811348),(771,1585318751183118368),(776,382494994738783112232377756130147148529689),(781,1040455773166428295),(785,105565801275548),(786,11363649245956354228265),(787,2576123542324171682469133957726216),(788,31133566403653505653219348),(789,31434469589394466420236296),(792,200118431940652),(797,1030004500581674126020899602464),(801,115465919361883271307444302),(802,1648386740299874350),(809,1148555359436914863),(810,6641530511650326749316),(811,2150150841619244137999327297708041),(812,71335109796399012845584558),(814,314468810017885019315976200196),(822,115154870268725792550174752),(827,1927607717301207090),(837,14094443012725268275294),(840,15385156547615750807578),(844,139654822838458),(846,1441211808504856608),(852,15238051037014467272791),(853,1148549311787319474),(854,1144031964371345448),(855,16846110911),(859,136900472979496),(863,1751936540138848260),(864,2109620683221846651329439890481184),(865,118760410620051),(866,14021128834667986165805),(867,5050891988522866008862918914097309),(868,1787965337157812228),(869,32038674262801896899411984),(870,1823994134176776196),(871,31435539658194322865782792),(872,1842008532686258180),(873,59244043621148172366184581),(874,801727055402270867),(875,137454121574547),(876,31133308234815862091358230),(877,38387195193896964582727721),(878,3547445),(879,12282208403),(880,17613609734229285804612571495567343620),(881,239478005721006349672821270983615739864671376789094404),(882,17613731421256547063769279142847102980),(884,3350799),(885,3481873),(886,108099036849946628),(887,3252501),(889,76776050932576720271245498),(890,3350805),(891,103366625956763014963183620),(892,208914457567291),(893,25994340335139282386731012),(894,56830176156968597671091868656048717842),(895,153388986253378),(898,89464237222577360865640473),(900,3514649),(901,3547417),(902,3219739),(903,3350811),(905,589385676195812714953657517110199597547526),(906,3350821),(908,3252519),(910,3350823),(913,720662261975376012),(914,3481897),(916,3547433),(917,1769972931565568044),(918,886461786031288140784654999584),(919,1783483730447679532),(920,213862125781058),(921,1819512527466643500),(922,1842030525603495980),(923,4685864846377076842521),(926,136903627546777),(927,220459195547714),(929,8523260544995784310824),(930,3121461),(933,986391683225854100),(934,16711868564),(936,3137847),(937,38387490301265898528686124),(939,3547447),(940,222658218803266),(941,1878068121400131634),(943,1031427681043259561),(944,810733705035423879),(945,126457260597391),(951,3547457),(952,77078171616918101954863252),(954,3252549),(955,3318085),(957,108202698242201286787850313),(958,1040453574143393927),(959,3318087),(960,136903896260761),(963,16711606425),(964,3481929),(965,8052809881137044397161287738646548),(967,125907571515539),(968,16711868600),(969,1337586683192967176),(970,1477236208014221353),(971,80273342496875),(972,756685010740740136),(973,1026900988382969956),(974,6789122479188066500624),(976,900800198816596040),(977,124825649627337670324174870),(979,19647258394216945212899336),(981,188574767759422),(983,7674638264415596716168),(984,864771401797632064),(989,3514721),(990,1143994578694602878),(992,963850593599782998),(993,31435539689722819127803912),(994,3416421),(995,2576128494085657133692474425360449),(996,616563963442746181194739892381),(998,1071983720074371111),(1000,3449191),(1001,3481959),(1002,2150098843603716468584700197396484),(1004,4021867644608657604652),(1008,8376949633909195151592244694401028),(1009,819735405523927094),(1012,1035908187637710950),(1013,6936754982421794078865),(1014,684627416702812184),(1015,905329638712156295),(1016,657604719426961424),(1017,75262384463962458823303192),(1018,125909249663177),(1019,126034354072493372836585513),(1020,7139670652186166772695722598170656),(1022,115758705980227952252215369),(1023,1031443075883933832),(1025,3948071661664790290473),(1028,6494006103054195196039),(1029,136354073264332),(1035,10805780496),(1036,9187518998432538239112),(1037,534845714311224549938360811652),(1039,567034875674092082719200919702),(1043,1116993323170717828),(1052,16711590041),(1055,8449514110450958409861),(1058,534845714237437577492148854918),(1059,106394659645078099504906272),(1065,12618144951403463237657),(1068,14496866437),(1069,38387453448312346913447972),(1071,8338856175002692501651),(1075,255044061059530469761928601620),(1081,169328750534692),(1084,14496997523),(1086,1117003217700716560),(1087,10330505474288394600455),(1088,9150490364358582894632),(1090,972895730300788883),(1092,7564052382712339865754),(1093,75264155639668451044548758),(1094,15839568035),(1095,8080529691580627828890),(1096,13134545706772720951337),(1098,981897982156251301),(1100,1126026365982359730),(1102,886396201694690895436865437737),(1103,1335320),(1104,1026867997530464281),(1105,14362878038),(1106,119998505593084561550655492),(1107,1071983720276615343),(1108,15237433991081509568534),(1110,12618036865012607426579),(1112,8744738593318865789014),(1116,14496800915),(1122,1396149973305188390),(1125,6003850754158260474279089427070982),(1126,127008962420909),(1127,8523251542751781896337),(1128,19647258416744840498020384),(1129,8449586170244556562596),(1130,477901982886599319483235532936),(1131,103366625956770161990213638),(1132,7969930302377963323527),(1133,569503199117631917162293690502),(1134,1720444884832018511),(1135,314463066513419193757106118678),(1136,1010278768699997409891192143889),(1138,120411020517526),(1139,74961075566961964667256977),(1145,99139259480959275338375193),(1149,1022576557413526158466202804290),(1155,4237626167425694378096510758657176719948038148),(1159,932349587209011350),(1161,14647012062339038109700),(1163,314473646274736963220564008998),(1165,9408654724793481052317),(1166,136903694672025),(1167,89464348029149190027550728),(1168,8782540868951955669640180626825224),(1169,1040435979809603719),(1171,136349240836228),(1173,257520242853114848951291527176),(1178,107598235323386771133341701),(1184,122406174390860263425384454),(1189,1031446924644434117),(1193,15089828501747556081668),(1197,27040902536523912334797702808845123900447150637060),(1199,208914457518133),(1201,12618036868861838114889),(1202,1540287703248683087),(1203,869295895434543239),(1204,2892057),(1205,828761848849604741),(1206,6936718953624775065733),(1207,210015244501054),(1208,15385134050510213914643),(1209,28412966809682178847457300),(1210,28412966809682178847457288),(1211,108313439240333),(1212,13134536697924534214661),(1213,9408812373322977894601),(1214,3383639),(1215,2810185),(1216,1481735960290443286),(1217,3383607),(1218,136902688039093),(1219,18740379584583234373206036),(1220,3416445),(1221,7564052382712138514580),(1222,2576128489248920693439644987236372),(1223,130857387319462),(1224,1544752266052026376),(1225,3468379716618840866835),(1226,1441187619047645209),(1227,1540282755446104086),(1228,125908578181253),(1229,855785096552194183),(1230,17114521753),(1231,3383679),(1232,106115154288692),(1233,1004420928095387712),(1234,32038895686787773938122796),(1235,972892981723308165),(1236,127008962560166),(1237,101715093749800),(1238,7969862735735947444360),(1239,13208364209916567396422),(1240,11363685274753373151252),(1241,119309897105472),(1242,14563876936),(1243,14563213336),(1244,118209647976595),(1245,4501460453284643151904),(1246,6936754982421794029713),(1247,196271013724220),(1248,210562785607712),(1249,2109625644049759195789689912344598),(1250,8523418197930911801494),(1251,1148519072331514006),(1252,1148519072331612310),(1253,2892097),(1254,250083535267882063511752671273),(1256,101709120864280),(1257,115465033918161135642271766),(1258,1121499673590669445),(1260,118761350340809),(1261,972892981723078789),(1262,999917878962102407),(1263,14093884496543291547703),(1264,4270758780928011749594153060197528365336698905),(1265,628933990896997336276363714585),(1266,7010469897823791005838),(1267,828762948898160788),(1268,10268876852),(1269,118761014763668),(1270,15235317908),(1272,136349710721076),(1273,3911061060685136248876),(1274,9408839381174900383916),(1275,846777897163399315),(1276,103366442524819),(1277,84628017435285879810891796),(1278,7933005284632488460420),(1279,391856603189739542),(1280,1261048029516054545),(1281,1540300897388216390),(1282,1116998822943662096),(1283,7969700589106596216967),(1284,75264155684704446714396840),(1285,860288146155643045),(1286,3416373),(1287,972895731106521223),(1289,3137857),(1291,1121502421430075528),(1292,15369576611),(1293,3383655),(1294,255046176163273525740431646761),(1295,16624574865262901811396616),(1296,32039744327098153046163460),(1298,4685864843627626668054),(1299,101166009729078),(1300,869295894495019144),(1301,1040445324516835400),(1302,1328620168083259436),(1303,1265541735216627734),(1304,8523188488507969568903),(1305,972895730301067411),(1306,1117010917370028164),(1307,136903559987286),(1308,900799093062967305),(1309,89464237222577360865640456),(1310,869298643609600157),(1311,31132533327436932286980103),(1312,136903559659584),(1313,1265581320118591520),(1314,136903292125337),(1315,3449161),(1316,4685972950910142726188),(1317,136899399237656),(1318,1121498015665127448),(1320,1855518784765788192),(1321,1121476580557750398),(1322,257522055762161382530610438152),(1323,8449626711987857039533),(1324,76774685648313290471948430),(1325,125909249630372),(1327,972890232944361608),(1328,118761014763656),(1330,124825428261900238379884582),(1331,3449175),(1332,571996610354788228586070671497),(1333,4095654622004349780014),(1334,7121298999747529801885),(1335,1148548762098712766),(1336,84627464014936624557260806),(1337,9187311814706059346072),(1338,9187451426294507831448),(1339,31435539658194323000000520),(1340,1396149973036736550),(1341,38387896201690914952200230),(1342,1540282755445891091),(1343,12618036865013211799574),(1344,7969930299079092543621),(1345,3449129),(1347,216061149036610),(1348,210019539738718),(1349,217710416478274),(1350,1144033065762275380),(1351,19647332235249081842450464),(1352,7969961829224622252167),(1353,10330469437794794242065),(1355,3514711),(1356,2810167),(1357,89464348029142593159110694),(1359,28412708568780894067957782),(1360,124830114288837714772418585),(1361,58337607600936672474448025),(1362,1860038328989663302),(1363,1589806406750928928),(1364,125909249663172),(1365,896315842521899142),(1366,19647332235247982129446932),(1368,833265998501306502),(1369,1148555905367113890),(1370,4501491978483175751712),(1371,4501491978482571673632),(1372,3468379743010139930646),(1373,125908578574484),(1374,28412966809694825110355993),(1375,62870636653085369849487502),(1376,3514697),(1377,2695465),(1378,257515709381291302889053274120),(1379,8191210138978240086161),(1380,824256599484973119),(1382,1148536114828992690),(1383,9408839379524223475862),(1384,1261030437330010129),(1385,1017933926738911410),(1386,99135643779503741924089881),(1387,945824577910268267328631742508),(1388,136901412503606),(1389,1261090910939324436),(1390,923334141616988300),(1391,1540347084392816662),(1392,869298094457921700),(1393,846777897297813668),(1394,125909249327237),(1395,4685864843627626569745),(1397,10330505466592283009046),(1398,125908510998661),(1399,136901411995702),(1400,8449437548707872874653),(1401,1121496924677243028),(1402,139654687866944),(1403,136902083592256),(1405,1396163716931960851),(1406,15385071003414905258044),(1407,99135717629532080812924953),(1409,851279847053607069),(1410,1441256888481579040),(1411,257515709381291294091886379016),(1412,17114554525),(1413,1261083214357930004),(1414,2531609),(1415,262474118076930293647676858374),(1416,7674638254518985392264),(1417,10957834409676634619940),(1418,16644571263),(1419,7379454324941129851014),(1420,828761849185280148),(1422,10367430497531830239240),(1424,15237582613718174720038),(1425,11437445232199360462895),(1426,846776246755033139),(1427,1121499673590669476),(1428,756683907134595081),(1429,1121500773102297238),(1430,105563585519641),(1431,1720444882952634419),(1432,18740379517029239962648584),(1433,950360688592978068),(1434,257506036793998641153001570312),(1435,127008760733831),(1436,69822218352273219801628804),(1437,1148555359906676919),(1438,7969862737936849830041),(1440,65288783476248604302254213),(1441,1148555359906652350),(1442,122060220711062),(1443,3449113),(1444,2629913),(1445,1022418282630906004),(1446,4685864843627626668057),(1447,9187442420738211446838),(1448,250079908047615781915729231880),(1449,3911061060685606133806),(1450,477902285929783029324777259165),(1451,103364831715475),(1452,14497234965),(1455,16711753912),(1456,12101532526851450544145),(1457,8523224525002509566087),(1458,67102135271651103778979985),(1460,58337718182313125829886097),(1461,1031425481885761669),(1462,972891882211819529),(1463,828762948898250902),(1464,314473646274736963223181254703),(1465,8523368653936024158343),(1466,115762653687042517727109144),(1467,1950088878576943126),(1468,3854113441943198152676959230550089),(1469,130857387729094),(1471,9187451426842921345172),(1472,210015244632126),(1473,140200014946457),(1474,125355601207437),(1475,136903694672041),(1476,1040455773166575782),(1477,1396149973036507155),(1479,589329277375936477927898816520),(1480,10920940888539839766533),(1481,38387896201692564689485856),(1482,1026918033095172228),(1484,77078245336349749439611014),(1485,108202698242201285109932073),(1486,136903627350169),(1487,118761350144157),(1488,118761350144133),(1489,136354408882380),(1490,981897982156210240),(1491,11437373169107428777991),(1492,1144034165945630846),(1493,62871559003799854209179781),(1494,539803519761609985081052635269),(1495,53199119357155448965939336),(1496,779215654804922503),(1497,25502244924),(1498,68916520251368112685056157),(1499,1040450275608289415),(1500,7181353014),(1501,136353871487108),(1502,1720444884831576111),(1504,2576128491364725394752176445030432),(1505,14496981140),(1509,1148555359436914878),(1510,972878686729830548),(1512,8191340761509778399374),(1513,572004985593061401),(1514,19647332235236435579551764),(1515,1004420927289540672),(1516,532345652432371712527073222664),(1517,13208337187768711176199),(1518,616563962926309414621924491447),(1519,3456759802610970293228846808983953707041439748),(1520,1711498158716493877),(1523,968378385771675814),(1524,210015244607582),(1525,1720444882952659003),(1526,4686022490505305563183),(1527,13208337187768912502791),(1528,14430011540),(1529,99135754491495030974652441),(1532,1711434935388479533),(1533,1441221704109482016),(1534,12101532534548770398216),(1535,2435204417556077133828),(1536,108312969494662),(1537,257513593465923043311625748505),(1538,127008023060630),(1539,7748194937404919147528264075296812),(1540,3209972179399069605907),(1541,257506036793989633953746812936),(1542,140203236311206),(1543,14094897809208564637728),(1544,11474446838077608960055),(1545,115461676867485035196833886),(1546,932341890627543180),(1547,4021867644609999945772),(1550,14905446628855839596585),(1551,127008761110703),(1553,14905541226988472623148),(1554,210015244632151),(1555,19647332235236435579535368),(1556,1148536114761842854),(1557,999917328869679127),(1558,68312389455026564260602003),(1559,16644579454),(1560,571992890495377446),(1561,99135754586070623149301765),(1562,11806208974138261053457),(1565,1585318751182782481),(1566,136354073288905),(1567,7674777890298300465297),(1568,6493974569610130817159),(1569,2941239),(1570,38385793119740276307787798),(1571,8412697195593711812756),(1572,3468348191421449273352),(1573,1040457422635385037),(1574,1824027675187732546),(1575,1783495278541398082),(1577,176480139853886),(1578,16711868612),(1579,16711868437),(1580,6936846556150166631341757160431620),(1581,38387305833825161768788012),(1582,8043753306920064458885),(1583,68916151262439593802465437),(1584,8523368653936024232071),(1585,972891882211819653),(1586,7969930299079226695813),(1587,8523413684433464918150),(1588,14563328024),(1589,972888033719361671),(1590,17613609726801040847736056702350442500),(1591,999917328870719671),(1592,118757524578437),(1594,69823657410009289765077124),(1595,210015244632158),(1596,7564011834922329342097),(1597,14647043593583743614985),(1598,1040432681274720431),(1599,6789217068525882196125),(1600,7084310912915574169664),(1601,886403153092134328227299139650),(1602,6789226074625289552007),(1603,1148547662855405744),(1604,972888033719287941),(1605,1148538315999994054),(1607,140203236540614),(1608,136905171460322),(1609,1711434935858372661),(1610,8191322748762079862938),(1611,1585318750780071953),(1612,8006774238283755307172),(1613,756688860172288040),(1614,7969700589106596290695),(1615,125907236135081),(1616,4685936913316963606553),(1617,252559716987521837668862312452),(1619,7785431311701242953865),(1620,569517707998579934010404946054),(1622,7969822190145161560199),(1623,68915560935102388437680260),(1624,62870636653085369849487496),(1625,14698446996),(1626,2398355982999265476630),(1627,125909249466541),(1628,129757876101284),(1629,589329282504243935254789136409),(1630,55616491367525793297211525),(1631,129757876101316),(1632,6457112614906776092808),(1633,824251100920053800),(1634,118761685827734),(1635,815243901531111464),(1637,12618036868861838041110),(1638,136905171460325),(1640,38387232159456451411697686),(1641,12654934865557425012774),(1642,9187518998432739565764),(1645,15200585535083281694728),(1646,15089733919008555704326),(1647,972895730301067399),(1648,57128128270896396512624776),(1649,12617964804669589348377),(1650,1126026915805282482),(1651,1387141674270367764),(1652,262466864817246089891470041132),(1653,1261043631469543444),(1655,8449559153044570308740),(1656,62871706577752443885592712),(1657,118760745967749),(1658,130855843766437),(1659,127008761307337),(1660,1148544913740783817),(1661,3911061060682451566596),(1662,77077839584555615481380999),(1665,13134550210372281212969),(1666,1607818055877165076),(1667,972895731106570390),(1668,1000352269719158943043713048608),(1670,36889991858557752255602830202845216913),(1671,1022569908321486752808014635049),(1672,828755251309977736),(1673,19647332235249081641074710),(1674,1441187619047546897),(1675,11363649242107862130708),(1676,1720444882952658999),(1677,136904097587335),(1678,136904097587362),(1679,7563957791726800871560),(1680,1400648624526098452),(1681,972895731106242695),(1684,140204444541154),(1686,7674638256168252833927),(1687,1720444882482896951),(1688,1035942826683719814),(1689,8191322758109539254407),(1690,125908175888532),(1691,972891332455989384),(1692,125908578541716),(1693,14496727187),(1694,131407009300644),(1695,127008962543780),(1696,11437553318590417354774),(1698,4685968442363652587552),(1699,9408879935014238273736),(1701,98967322140813),(1702,1062975421309206734),(1703,1148518522240155798),(1704,1540298698364862486),(1706,1441187619047645216),(1707,8377363106487111451337596602859560),(1708,9408654726442077364369),(1709,7563885732483294199953),(1710,1783483732931043394),(1711,1031424932129742981),(1714,1121496924677243037),(1715,981897982155882520),(1716,1441187617906565137),(1717,77078245444448234050519202),(1718,5050891980360624081726963689365540),(1720,13490135173),(1721,9371891853127333167156),(1722,983009018693486864887852507156),(1723,31133566520765789206003734),(1724,1022421581635739802),(1725,11437373172956055117849),(1727,89464237222577361335427080),(1728,11437445230550093045801),(1729,14647106643980540108804),(1730,38387195256937462955900969),(1731,15237433991081509568537),(1733,8191075029339883053191),(1736,1540282755446136851),(1737,7969822190145161576595),(1738,1711434935388610605),(1739,4685864846377076842518),(1740,7674750846158937096327),(1741,124826276812127629019258942),(1742,89464347903039054343864345),(1743,12617996332616364138518),(1744,6004321182859828938078344638955526),(1745,846840451219166216171825692679),(1746,127008962584749),(1747,14093884496544365289527),(1748,1035941177416278183),(1749,16710983744),(1750,208920095055925),(1751,11363649248705133256724),(1752,7121271975400583823510),(1753,10330568516987066195975),(1754,11363487112520941248532),(1755,89464532510089730620424200),(1756,1040450275608510599),(1757,140203236565190),(1758,106115221610659),(1759,15503483006),(1760,140203236565158),(1762,14905446628856175190060),(1764,1035947774888738918),(1765,10805051408),(1766,1148519072331612326),(1767,69823915628389829306548377),(1769,7969822190145161560087),(1770,125906430894213),(1771,127008761045158),(1772,981897982156013608),(1773,3984960646211910934569),(1774,60147527905544420282515464),(1775,1040455772226904199),(1776,59243416400319521383055493),(1778,828762948898046100),(1779,1040457421158785193),(1781,10330320810210796642311),(1782,102266461036706),(1783,105015642783906),(1784,11363649248705133297709),(1785,1012738318503120918144163717124),(1786,105016045478050),(1787,767611684168060962188527058950),(1788,93702598165064096694992915),(1790,1022421581367271590),(1791,11363685274753373192237),(1792,9371594577064925274121),(1793,115464222261428487545389103),(1794,136351724003460),(1795,6936846558870249743485222485606444),(1798,136349710737540),(1799,17114792000),(1800,31435871731111196889497625),(1801,828758550046113927),(1802,140204377366732),(1803,1116984526607818884),(1804,127008090284167),(1805,136902620020800),(1807,32040039493011130617479172),(1808,136899398729752),(1809,7674566194725924208775),(1810,6789217066326523355284),(1811,136904633729126),(1812,31133308234819711992594454),(1813,14093884496541143916583),(1814,1117023562760503398),(1815,140204511453359),(1817,9150409312211687325828),(1818,125907840344228),(1820,8523413677835724071074),(1821,6863017550671263318149),(1824,75264155630643656852258966),(1825,32039744304573555088220164),(1828,1143998428126150782),(1829,7047503000858461921428),(1830,1040432131183337622),(1832,986376289861664908),(1835,3911173662221564788740),(1836,65289410579971019784634500),(1838,2150098845719631841347876782391300),(1839,11437553318590417379350),(1841,8523220015354763034774),(1842,812186592599971412728172576772),(1843,6493961058811382956168),(1845,26297162171439285639913479),(1846,9408825870374407446678),(1847,963883583378350223),(1848,591805162583386717836973244550),(1849,1261030437329993745),(1850,127007486189734),(1851,851279296895164548),(1852,837764099563708551),(1853,136354073247823),(1854,1117018058960478249),(1855,1117003218775326857),(1856,1031448572972146821),(1857,125907571548307),(1858,9150454360302924611638),(1859,981897982156275784),(1860,18135842811238431282331656),(1861,1076487319165960318),(1862,936844940499099784),(1863,74961001721437225607209108),(1864,314465182133603519358027694100),(1866,7748727289401961281181636551303190),(1867,945824577910272770927453806636),(1869,56827072960679546384776934316985860100),(1870,14499438108649850052614),(1871,3468379739159299039239),(1872,28412708568794088811470868),(1873,32039412209129887707283500),(1874,8707800064226497896593),(1875,1387137825644060713),(1876,9150274191577006022788),(1878,1071983720075501775),(1879,7674777890300112208007),(1880,10330505479785952739345),(1881,93393320049403090404974596),(1882,9150409305613543809165),(1883,1130507972356915350),(1884,936859236700463239),(1885,65289669010057027776749735),(1886,11363433067675876753413),(1887,85772108046369),(1889,693309293558915852772340604950),(1891,9408961000908049268936),(1892,65288783381669163501125686),(1893,1022421581367271574),(1894,1144014920800567422),(1895,124809201172684),(1896,1116971875176751113),(1898,250085952787434856848778534932),(1900,1000352270494106844473351045152),(1901,314468809501407716499498983468),(1902,1040442027123286151),(1903,69823804983929993000288391),(1904,125909249753221),(1906,846764701413154949),(1907,8191286718314249896081),(1908,127008962584740),(1909,10330568524684251570193),(1911,71939609626716073085943942),(1912,127008962322565),(1913,115458653732888),(1914,11806208975237906898961),(1915,15238051037014668599383),(1916,1387141674538803220),(1917,8376949633909195151582347344945156),(1918,15238051006222839504921),(1919,8523364146487838040226),(1920,1116979029250982020),(1921,188025011888195),(1922,125908712800453),(1923,8523251547150365147271),(1924,188022797295683),(1926,1121523314768552084),(1928,7674732831760427630725),(1929,564563529583925776382690467982),(1930,69822882358438749249249304),(1931,11437553313092724973609),(1932,7674566190327542120583),(1933,1076480171736342663),(1934,510088727061914898414886371472),(1935,855784545655636115),(1936,11363649245956488470569),(1937,9372067487464949284888),(1938,14698610884),(1939,18135916674775919785852948),(1940,232759023736076107084845989908),(1941,1117002668414541833),(1942,8052809885368284702762095066890244),(1943,75566202600099326507532468),(1944,32038895664264827327799312),(1945,828746454008995975),(1946,108202661339699891323461673),(1947,26296350433634148407255060),(1948,31435871731111196889522201),(1949,3800421132487614603289),(1950,6287861445941408527144459428003862),(1951,8191250689517230932103),(1952,32039412209136485246836777),(1953,11806488200064071442464),(1954,11806208971389616332832),(1955,905312596080664726),(1956,905312596281991316),(1957,99516004081688),(1959,1121496924677128340),(1960,125908175888537),(1961,125909249589357),(1962,515043811359164434478686937128),(1964,7748727257969004527485739950465046),(1965,1012719580152844817852717539348),(1966,10330415394599735599109),(1967,6247232243575860779855050874961926),(1968,210023767433310),(1970,14130777953351474946080),(1971,76774685648313290471882887),(1972,5679589732834564424101396689977369),(1973,628938224498873528225019076744),(1974,140203236565127),(1975,166646381761675270),(1976,571996610354788228586070671494),(1977,99143871166988698312581190),(1978,54500498020121292688243721946276610114),(1980,136904701681828),(1981,2109531543377772571254735434293256),(1982,118761349947545),(1983,93696436884977388666396697),(1984,972891882211803271),(1985,855784546461073543),(1986,119860794826885),(1987,122406174444903459155230726),(1988,12618036868861837647879),(1989,1159778962943713540300515006177826659310501913),(1990,67128589915620850930703460413957505056),(1991,9371765736939972976680),(1992,1720444882952609847),(1993,210015244443695),(1994,479170743894663596926211975929859913646112),(1995,1585318751250161681),(1996,540419908405385789073630399235132445892629),(1997,10330320810210863775751),(1998,9372022455321329352886),(1999,16778936483),(2000,7342659925882862485639),(2001,732891939054826197901163962393),(2002,8707894651362471116941),(2003,1148544913740849359),(2004,1261025489527685125),(2005,3837386685925652897799),(2006,572004985794387993),(2007,115461875736710),(2008,31435539626667473790705672),(2009,136903694672053),(2010,11806208974137992618001),(2011,860288146021359778),(2012,57732997112669319889961093),(2013,114859317089171247850758164),(2015,8412679167448890130457),(2016,15503769763),(2017,127007083225174),(2018,106115221495971),(2019,255046176679795871702692831273),(2020,136903292166340),(2021,4685864843627089698848),(2022,2398355985198422949910),(2023,118761014329477),(2024,108211847827263494918840352),(2025,30528586917451534510006291),(2028,136903694655657),(2029,139650124652670),(2030,1445725305213411360)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2731185 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ca4e7cbf90631 0xb9c1568721141a 0xd944ca844d05fe 0x9ee308862b04f6) (w 0x36844398bf91459 0x1c7c3a08fa31b3a 0x218c36f84e70ff6 0x24142f984890922)) (q (w 0x86430c807f0d1a 0x337c01f87b093af 0x275c5a785491466 0x5443438901090e) (w 0x435d8033074a 0x1924255860e93df 0x1ec4090855e9423 0x1c7c4ad4a15807e))) (q (q (w 0x125c3548c330e02 0x9ac5db810f169e 0x23e42f98a150abe 0x218c4f786870c32) (w 0x54400089010432 0x1aec03f8033074a 0x18f44f08c2492b7 0x19fc2a48c91169e)) (q (w 0x241448085f30a86 0xcc1d281510d1a 0x256e4ad80010d76 0x27861a58c7d18fd) (w 0x3e8c6ce8873139d 0x139c3fd871f0e82 0x2ff45f985310dbe 0x54410c849713ae)))) (q (q (q (w 0x1e4447f886313c2 0x1a3448288870066 0x1aec480861900fe 0x320224bc95b0002) (w 0x325c4118d1102ba 0x23fc77b85ad0f66 0x1d0c44387911c82 0x1aec24b88b5075e)) (q (w 0x11dc66a44978066 0x33dc5d2865f0f62 0x19fc2a78c910c36 0xcc2528a330d76) (w 0xd5430744778b1a 0x1ec4631865f0d12 0x129451984771522 0x11de35d80330b1a))) (q (q (w 0x78c739810f108d 0x1aa441187010f66 0x1b7c3d8826b1dba 0x218c6798b87116a) (w 0x11dc47f85ad0066 0x1aec24b88fd0b26 0x125e07e884288ef 0x1aec01984770756)) (q (w 0x1e8432f80ae8757 0x3ed41a9898f1052 0x28342088767073a 0x18dc08783631d22) (w 0x814743855f0b52 0x8640b38e6311ca 0x54445d8a2b07ea 0xe941d78355176e))))) (q (q (q (q (w 0x7942a487910b12 0x2124497892d1126 0x2be1d580330002 0x1c843c2879505fd) (w 0x16821a9c2190e06 0x1c9c39287bb0ed6 0x21cc681861105fe 0x44c1a98a0d0f8a)) (q (w 0x186410c8e890222 0xbfe1fa807f03ca 0x43c7508edb1d21 0x398c2af85a90586) (w 0x15240b383550afe 0x245444d87910b12 0xc0a883f505fe 0x2ee401980010be6))) (q (q (w 0x119223bc3ab03ca 0x157c42e86df0266 0x15245db81670b02 0xcc23b887b0b12) (w 0x205419880b488ef 0x10241028d670abe 0x1d9c0b388e51cc6 0xd545268a11054e)) (q (w 0x2edc3c885490fe6 0x2134634883d0c32 0xcc000847702d6 0x2d605783ab0d76) (w 0x212c45e82ff1141 0x42f980b51276 0x2be0578bb90756 0x58c0b08fb91671)))) (q (q (q (w 0xebc44b8e4102ba 0xebc3c8803304c2 0x1e1c05740b58066 0x22fa057c033016a) (w 0x2d634688c30b9a 0x3bdc0b087650bfd 0xbfe05783ab0066 0x117417f88b70169)) (q (w 0xeac35d80010be6 0x20f205ac0af06b2 0x1fb21aac0330f0e 0x5740b184311c76) (w 0x98472081610f0e 0x159c1f68033075e 0x1bda22ec0b5015e 0xd8c23686751b46))) (q (q (w 0x1b743fb8a670c4a 0x204c406880f0e52 0x1fe223bc2190c32 0x1ecc6ca8a9b088a) (w 0x8c3f087fb0e3e 0x90c135813b0fda 0x17cc5ee860f1d96 0x186442881fd0ace)) (q (w 0x10447c988370dbe 0x18f4648896f082a 0x1e1c4268477184a 0x11741aa80010066) (w 0xeac1fa868d016a 0x1fb2222c0af0b5a 0x11144918687007e 0x18f464886810cfe)))))) (q (q (q (q (q (w 0x11dc4b78c250822 0x1e1c42688370dbe 0x16b41fa80330002 0x11741aa83ab015e) (w 0x1e1c42440b5816a 0x22ea1aac0b50066 0x24bc1aa82ff084a 0x42f98359016a)) (q (w 0x2d605783ab0d76 0xcc1d283ed13c1 0x2bc2b3886905ff 0xca1aac0b502a2) (w 0x41e05a8151020e 0xd2c6f28b630041 0x12f449a81728043 0x172c63d867108da))) (q (q (w 0x29f42b88575114a 0x20443858a670f76 0x2a2c56b8813101e 0x1f14010813b13fe) (w 0x21c43368d950c76 0x17cc41b886510da 0xbfc75f868d0b5a 0x5441d28355020e)) (q (w 0x40578567016a 0xca010c3ab0066 0x2652057c021130a 0x41e2d680b598a6) (w 0x5ce425858f1239 0x2edc7e18eff0145 0x164c3c38567094a 0xbfe0198b5f075e)))) (q (q (q (w 0x20ac31e84d91f69 0x10442548c6b0c1e 0x9ac6ef86811246 0x21ac36f8cf30f82) (w 0x5cc45e868d07ea 0x2bc0a884b90756 0xcc5af83af0b26 0x2c2a0b9c02105fe)) (q (w 0x197c42384e3021e 0x1aa430787010f66 0x164c019826b0952 0xeac0f285ad0042) (w 0x1b7c3cc426b82e6 0x3a1aac42510ba 0x24544a488bf1282 0x11c272847b06aa))) (q (q (w 0x5ec4c9817500ca 0x211c2e5810f0a56 0x1aa43b287010f66 0x54435d80010be6) (w 0x2d7c1d78593015e 0x7942d680330042 0x11e13581730756 0x43c2958b6d02f5)) (q (w 0x1c043d988470b96 0xb8416043558b26 0x40420580bd07d2 0x168c08640bd8242) (w 0x199c331801f017a 0x2f62a685350a82 0x28c23d8d3b08c5 0x2d7c3c3826b075e))))) (q (q (q (q (w 0x11c07382090066 0xaa21f4c0210b26 0x1db4224844d082a 0x31241fa87091486) (w 0x1941f4810f02f6 0x3d8434580bd09c6 0xd544be899f1e06 0x11ec239823f08c6)) (q (w 0xe341c7838b0146 0x11c104826701ce 0x1aec00081e504d6 0x54425c83ab0d6a) (w 0xebc2c98787015e 0x16b4019802116be 0x33cc234404782e6 0x20dc6488edd0dbe))) (q (q (w 0x31dc204863d102a 0x1d04506899f0ece 0x20f40b985ad0b26 0xfd40108b5f075e) (w 0x1e1c05781510756 0x1592051c0470066 0x28c1b1810f0b26 0x20f478a83ab07ea)) (q (w 0x845af83af008e 0x2bc0a880330f0e 0x11ec69d87ec817b 0x43c19e8923017a) (w 0x104405183630c4a 0x20f478a83f51ada 0xebc0b98047109a 0x5445af87870b26)))) (q (q (q (w 0xeac0198001015e 0x2cdc3de40218042 0x1fc10c81be808f 0x157c4648151021e) (w 0x1e442a48b87074a 0x253c01982ff1272 0x8448581e50002 0x3c7a051c6bb0d6a)) (q (w 0x1ef4208813b01ce 0x31844ca817509c6 0x20d43b387030a82 0x3a2403280790096) (w 0x72449c82190be6 0x1aec48581e507ea 0x5444ae8b871192 0x25140198689074a))) (q (q (w 0x44a789290146 0x1ef2025c0210d6a 0x157c33f854d1bbe 0x72449c804b021e) (w 0x23241d2815107ea 0x253c0198b870d12 0x7944ae89290002 0x28c4a286bb1216)) (q (w 0xd4a025c6b50042 0x5e474482a701ee 0x24e403f86190c22 0x232410c887719e6) (w 0x7940258b870046 0x24a4000894f0be6 0x3ecc0a883f512ba 0x1ad4010890b0066))))))) (q (q (q (q (q (q (w 0x247442b404b8d76 0x1ad401080330096 0x12c34380fc8097 0x156c2ab8d728147) (w 0xcc1ac8af30b3e 0x12c35a80210016 0x8647e9827a815f 0x1864057815107ea)) (q (w 0x162449c894500fe 0x257449485f30b26 0x7940258001129e 0x8448580a310ae) (w 0x582000c6bb0d6a 0x2c2c982971f6e 0x98402586871b7e 0x1ad401080011192))) (q (q (w 0x197c27140018066 0xfd479186888043 0xce000833f06ba 0x301416a847b0b65) (w 0x1ef4442855e8097 0x1294025808d0132 0x74a025c5930a92 0xff445c865503f6)) (q (w 0x28e2a684ef0346 0x4045d4852303b9 0x157c45c84730caa 0xc0c051854d0aba) (w 0xa440058ee90c1e 0x104404c808d0f7a 0x27c41a81e1051e 0x12c4a283f510ae)))) (q (q (q (w 0x164c7ec81510b3a 0x45af83c11216 0x12c26b8fc88097 0x23404c87bd0a9a) (w 0x39643338a308097 0x27e27184e108f6 0x396423d8f2518b9 0x164c45784a90942)) (q (w 0x2c457809f0096 0x21da025c04b0b26 0x12e2c9804b1172 0x21e42af811d14e5) (w 0x1e9a04fc54d06fa 0x27a051c079062a 0x45af85930096 0xd3c0918378813f))) (q (q (w 0x24c04387bc815f 0x159409b83c6817b 0x12a472c81019ae2 0xf1a08ec8af09c2) (w 0x21dc2af8129026a 0x11cc29a8ba90a96 0x11ec72c84a909c6 0x2d7c02586bb023a)) (q (w 0x22bc04f800106fa 0x2cdc233411d8b26 0xdf47e481010cfe 0x136c2c98b5f0002) (w 0x12c04f811d115e 0xfac05141618d76 0xf1c0a281e106f2 0x158404b868310ae))))) (q (q (q (q (w 0x251425481830f7a 0x41be8cd509ba 0x164c5af800b115e 0x1aec485804b1192) (w 0x27c08e80bd106a 0x3f6c78640a382c2 0x11ec3de808b078e 0x1aec08e81610146)) (q (w 0xdf45af804b013e 0xf1c344404b8002 0x413a837d02da 0x22c0de88568117) (w 0x222c14c408b9fb6 0x4ec0a28307128a 0x5ec0ba844d00ca 0x1d2450687090ece))) (q (q (w 0x400583f519ce 0x215c0f28fd902a2 0x156404588c90b3a 0x22e485810f0ab6) (w 0x119c1318b370531 0x32ec3308e8b0902 0x19fc2a6854b02a2 0x22bc2af8fd90a86)) (q (w 0x22c3a689450016 0x27e000859d10ae 0xc1c19b8e010f4d 0x1941218a1e8147) (w 0x28c05ec29f052e 0x242c0f2833f07ea 0x11a08ec857028a 0xb4c13f4047806e)))) (q (q (q (w 0xd3c023829b053e 0x2d2c1bb837b069a 0x4343811d02a2 0x167402589390016) (w 0x7941fa80a282c3 0xb143714173828a 0xd6c7d4844d0222 0x2834384876519ce)) (q (w 0x1c3a787551306 0xfd4689841306fa 0x60e0f2833f028a 0x25144648161013d) (w 0xe1a04fc08b0e9a 0x6e43d3898304ee 0x5140bc83f50e02 0xcfc42b807f03ca))) (q (q (w 0xc3c4f9416182a2 0x44ae837d000e 0x121c4d4894e837f 0xe1c2b986250486) (w 0x1d9c4c1897d141a 0x104c0df844d0eca 0x24e44ff8d13082e 0xfd4000833f0096)) (q (w 0xcc7b7835a837f 0x419f8767141a 0x11c0c5403387ea 0xcc204883503de) (w 0x5b40df813b028e 0x12c49c8e6b0b2e 0xce1fa8001067e 0x62c092808308cd)))))) (q (q (q (q (q (w 0xf740678ce0808f 0x120401d8ba9037f 0x11c724817f1dca 0x77c0f38877106a) (w 0x54445780fd0066 0x152c2a6867f0a86 0x27c0b085970abe 0x24e4485874d128a)) (q (w 0xce04580010096 0x5fe2cb83bd1799 0x8fe1bc83eb0981 0xdf4003855f0d06) (w 0x1c243b6836b12ba 0x12c49c807f02f2 0x5fc42b814503ca 0x43a689450016))) (q (q (w 0x15b41f58b2484d7 0x253c3ac8ad51a12 0x25741be80071e0a 0x1c1c3c4898308d6) (w 0x1c0455087090eda 0x19240a2807f02f2 0xd3434b8ce484ef 0x13bc1fe88cd0582)) (q (w 0x39c4325801104ee 0x9d4457837d1922 0x12c49c807f06d6 0x5fc42b814503ca) (w 0x1d344a280010016 0x8fa135c26b0aaa 0xdf4003826b0d02 0x1c243b6836b12ba)))) (q (q (q (w 0x12c49c807f02f2 0x5fc42b814503ca 0x43a689450016 0x242c045809f0066) (w 0x371468940338d76 0x1fe42e28f948117 0x1c2c10e876d0f7e 0x1940bc81b90e12)) (q (w 0x105c20982430532 0xfd40b98d7b070e 0x27e0a8833f0306 0x27a0b9c03318a9) (w 0xdf400382751fb2 0xcc69f894f12ba 0x40a281e50016 0x5cc4a2804b1272))) (q (q (w 0x5841ac8a8c813f 0xcc000809f1192 0x12c49c8173128a 0x159204fcaf502da) (w 0x27c42b81bd0066 0x24e47ed8160813f 0x165c0008af51192 0x5cc4a2804b013e)) (q (w 0x584599856282ff 0x23240bf86bb1216 0xcc02589390002 0x1a1c0b989450016) (w 0x2f2019c09f0b2e 0x2f619e834d1bda 0x1ef40518263052d 0xddc26183eb0246))))) (q (q (q (q (w 0x54445780bd06e6 0x24e422081e5023a 0x514343800b0096 0x251404f859710ae) (w 0x2bd4019800102e6 0x12e6cf8c588067 0x5204fc6b50065 0xfd467340a39f9e)) (q (w 0x4762098fcc817b 0x5860a484910ae9 0x344c556802b1b05 0xcfc1be8007030a) (w 0x8b4469417387ea 0x175c3e4883682ff 0x8b469e41839076 0x21340dec5d3199a))) (q (q (w 0xb9412a41838306 0x1dbc389823f888e 0x2894409804d028e 0x210c20c8d2f1862) (w 0xcfc35a86bb0066 0x1e44425818302a2 0x41be80070be6 0x235a12ac85104ea)) (q (w 0x397c1ad835d0292 0x203c3ab86dd14ce 0x9ae2d68d2f1026 0x419f86b50066) (w 0x27441dd815107ea 0x22e43f6427784ea 0x152441b8db9007e 0xf1413b884b18d2)))) (q (q (q (w 0xfd42ce825484ef 0xac366425584ee 0xd746f88dc50292 0x29e41c38afb06b6) (w 0xdf400387570dba 0x16740c1427b867e 0x60e13b825502a2 0x60e0c1859d1c41)) (q (w 0x18c212ac1f303b5 0x1f6c1508309139a 0x1a94289875914d6 0x204c5d9869f1a32) (w 0x1c34680e9100e 0x9de1fa833f06fa 0x1b8213fc51314d5 0xa3e1be800707f2))) (q (q (w 0x28c276867f1dbd 0x218c09488b90abe 0x5ac27784eb0b2e 0x39c45348a068543) (w 0x41be8c910c92 0x19fc2af42d38306 0x165c431812905a6 0x1b740e38d1685a7)) (q (w 0x30946e788131202 0x22d4648863d0cbe 0xcfc35a803311fe 0xb4c2cc84d302a2) (w 0xff20e3c0010306 0x174c431812919e6 0x166415081c70cfe 0x268c2be41c785a6)))))))) (q (q (q (q (q (q (q (w 0xb563c08ba485a7 0xa8433f82d30956 0xb52169c1c70b22 0x71c1698c910c92) (w 0x71e71086bb0542 0x212c2a48f4b1de5 0xb4e2a5855e8543 0xcc20c85ad0b4d)) (q (w 0x40e383eb0d6a 0x3afc0c18c5e85ab 0xfac0a882e5838e 0x10642d685a704ee) (w 0x17cc25c86b50066 0x40c1883d038e 0x2e140d842ff8bae 0x318416a87ed015e))) (q (q (w 0x2d7c2c983c719e6 0x11040c1800106fa 0x2be2a085d7038e 0x79c40a82ff1092) (w 0x20da0d8c1c71d7e 0xcc5738815015e 0x71c41e88490d6a 0x1fe2057c1830002)) (q (w 0x26ec40886f90f76 0x34bc2d68fcb0cda 0x27c1be80070d1a 0x21442f981b1015e) (w 0x60c00081c7107a 0x2b9c0f58814815f 0x1ad401981b1906e 0x71c41e80af05ab)))) (q (q (q (w 0x2be42581830002 0x40e382d51079 0x2ac433442d58306 0x31846b386491cea) (w 0x2d7c2c9854113d6 0x41be82e50e96 0x2b472842e5826a 0x150429f84851ace)) (q (w 0x324433489ed0a72 0xb94581864b064a 0x11040b581350d3a 0x1dbc41b8ae7102a) (w 0x9dc0a88d2f1026 0xb542f9883d0832 0x40c181c70c5a 0x212c2eb80af013e))) (q (q (w 0x1d2c6258d66815f 0x192441e81350362 0x34a401988371606 0x5ac0c180010ba6) (w 0x333432581c70882 0xcc20c827702a2 0x2bc42685d31a52 0x42f9883d1096)) (q (w 0x388a057c1c70306 0x198407a41b183de 0x174c6668e71013a 0x2760c1800106fa) (w 0x54416ac41904ed 0x22fc35a84d30066 0x71c0c180010be6 0x6c404e82e58b2e))))) (q (q (q (q (w 0x3e9204ec0af03de 0x174c2cc84d30cb6 0x32433080f285ff 0x333417f8e71166e) (w 0x60c000837d0ba6 0x38c43642ff83de 0x276057809d05fe 0xcc3a0899f1a5d)) (q (w 0x33f419f83f506b6 0xacc119835702a2 0x174c0e3800106fa 0x38e1078017199a) (w 0x38c17fc8390471 0xbfa071c1831ef2 0x18e46a642ff8306 0x13bc27585d305fe))) (q (q (w 0xbfc27a8d3e85ff 0x41be8e7101c6 0x33342e980af0306 0xbfe59b8b7281c7) (w 0x68c2dc86b103b9 0x11d469788950066 0xb643a08cbf133e 0x83c11c814f06b6)) (q (w 0xc0c7bc84a108ca 0xcfc1fa82ff18ce 0x38c2cc84d302a2 0x5ac0c1800106fa) (w 0x174c05781c70882 0x11f454040e3999a 0x38c0088e710b32 0x41be85d3199a)))) (q (q (q (w 0x27a071c0af0306 0x38c45f882d15ce 0x40e38183013a 0x38e41c8150813b) (w 0x33320d1c2e5015d 0x27604e81a30cbe 0xca0d1c839015d 0x42f98d2905aa)) (q (w 0x24ec2e981a302a2 0x71c0c1809d117a 0xcfc10c8184813b 0x17cc13b809e8347) (w 0x71c0008183117a 0x420c809e85cb 0x134a181c1c705ff 0xc0c172815118d2))) (q (q (w 0x4a442e42e5815e 0x230c3b7823e8613 0x34bc61882771026 0x27c1fa837d000e) (w 0x71c0c180010be6 0x38c18182e5013a 0x2714504409d815e 0x2be000837d0b1a)) (q (w 0x2742b3873d0541 0x73c08c81b2847f 0x31d40d880f109da 0x3764092853f0166) (w 0x28442c8878102ae 0x90c41e881d10ba 0x5ac2f98c3104ee 0x79c0ef809d0882)))))) (q (q (q (q (q (w 0xfd422383070892 0x71c181823f02a2 0x9fa04ec0010306 0x267c4b786a505da) (w 0x9dc04e88c30eca 0x1ad4019868d1862 0x1c2f9823f02a2 0x71c000818306fa)) (q (w 0x2cdc270409d8606 0x5427c40f18952 0x1f0439b8dbe824b 0x55e24384650f62) (w 0x218a080c47b0201 0x1a241db853505c6 0x71e77e809e8307 0x43c675823f8e02))) (q (q (w 0x9de04e8001028a 0x19fc2a58f1b0c11 0xa13fc55f0aca 0x3ba442e809d04ee) (w 0x60c13f836f026a 0x27a0c1c6891fb2 0x445e8277856a 0x9dc00142a1813a)) (q (w 0x3f6404e80010542 0x8fc77542778c7a 0x9dc45a882311fe 0x14c02a80af0c1e) (w 0x60c0068c6109c6 0xedc7ec809d0002 0x11a4633400d8d12 0x40443c800d015f)))) (q (q (q (w 0xdf47ec8689076e 0x12a40ab400d8002 0x21e4080800d094a 0x41be8689076e) (w 0x360a88fd9013a 0x159c32d888d0005 0x119407383ed0c16 0x3f6404e879908d2)) (q (w 0x12cc28f8c9081cf 0x39c5d0867f0a92 0x19fc63340e790f2 0x3f64000837d1742) (w 0xdf407380af01ce 0x2be43c8fd90002 0x1c045758fad11f9 0x39e04f81451dfa))) (q (q (w 0x2cb47ec80011f7e 0x40604e8689076e 0x60e45a8fad013d 0x3efc34483b70202) (w 0x4067ec8001013a 0x4744ff8ce90091 0x230c45a88bb103a 0x8fe0a2837d000e)) (q (w 0xb4416180ef01ce 0x6ec1bc81df047a 0x2cdc13480591606 0x19fc24285010c1a) (w 0x157c2b2827f0d06 0x47df8101026a 0x4400c8fd9013a 0x386434483b7015e))))) (q (q (q (q (w 0xdbc69e40e7815e 0x9de2e986890abe 0x9fe3248f050a09 0xa862b2836f1a7d) (w 0x2dec13b854b04fd 0xa82073c0af01ce 0x8fa150c6891e0a 0xb0c07781791472)) (q (w 0x6ec11e82d103be 0x2c0a11fc14506f2 0x64080823f1bae 0x19fc030805700b6) (w 0xedc00d850109f6 0x443418559195e 0x3efc67187ad0e16 0x12c4257854b0542))) (q (q (w 0x150c0738487015e 0x8fe04e80011fb2 0x8fc2b281350201 0x12c4257854b0542) (w 0x40211fc0af01ce 0x4d405780e70962 0x182a080c23f0abe 0x8fc08085d304ee)) (q (w 0x2be05780e700c2 0x2e8409b88591665 0x34057815081cf 0x38e41ed8c98801b) (w 0x23340bf8de7045a 0x8546ce40af8ba6 0x1c0457581828203 0x2740e3800082ff)))) (q (q (q (w 0x40a286bb02fe 0x26045fe417f813a 0x4020c1c5ab0912 0x60c62d861917f2) (w 0x1fc1be80070c32 0x5142d683690d1a 0x9fc581874a8203 0x174c6668e710c96)) (q (w 0x1fec38f81011202 0xdf435a80331dfa 0x221c0ef81350002 0x12e42b388b5120a) (w 0x2740bf81e502a2 0x2bc36341018d76 0xeec71283ed055e 0x3425c8567026a))) (q (q (w 0x223a057c10102a2 0xb042a5834d07ca 0x39c4325827f1606 0x3efc2e988cd199a) (w 0x41be8589112e 0x2bc0068151013a 0x162447f40af8972 0x1b1a080c6bb001a)) (q (w 0x2bc0a882af056e 0x60e09a8e2482ff 0x2bc0a883bb02fe 0x6f60de815082ff) (w 0x542057c0af02fe 0x2c640ff417f826a 0x32440bf8681041a 0x6f60de81510776))))))) (q (q (q (q (q (q (w 0xeec0de864b0305 0x2224554418382a2 0xd341f08ad3174a 0xdc43258f9d1606) (w 0xc47f85d3199a 0x79444388b517a6 0x274208815103be 0xe019800106fa)) (q (w 0x4920dec98b1551 0x71e42f81258036 0x43c0f58b2902f5 0x71c55481bd1112) (w 0x2742e98ce50a96 0x1aec0c186b50006 0xf8c1ec8151069a 0x3efa001c0af07c2))) (q (q (w 0x1c2c00181bd8b12 0x19247ce8da71026 0x27400681510c7a 0x2bc0c1800106fa) (w 0xcc34681010d76 0x33340de40038d6a 0x27400681510006 0x1ad40198bd30306)) (q (w 0x27400080af0822 0x12fc6cb88628007 0x1c043d981790b96 0x21ac0a28efd0b5a) (w 0x435a80330b12 0x1aec0018b2d001a 0x3eb44964003813a 0x27400085930b12)))) (q (q (q (w 0x1ad40198003001a 0x3400186bb1366 0x164c2c4892c8007 0x447788f70801b) (w 0x2c3425d40af8ba6 0x406089807506ca 0x60e0a08249085d 0x260c68b816f070d)) (q (w 0x28ec390871f141a 0x328a0dec07f067e 0x69409e81130432 0x1c20c8d13155a) (w 0x25ca0d2c33f06fa 0x21ac59681450b5a 0x157c0878121038f 0x2740008487094a))) (q (q (w 0x1ad401986bb0aa6 0x1834148802083ff 0x1aec1e381ff0c12 0x2740b6800106fa) (w 0x86344800306b2 0x7a0ffc12105a5 0x152c7e440218042 0x12a40ab801508f6)) (q (w 0x435d8021094a 0x322472c4215813a 0x3f0430682630522 0x8435d83c7042a) (w 0x2740b6800106fa 0x33dc344800306b2 0x138c1488a728043 0xdf429185190c1e))))) (q (q (q (q (w 0x4001835902da 0x12942be8689013a 0x8542db8ece842b 0x85633f84a50afa) (w 0x41be86bb0b61 0xd6404e816d0d12 0x3eb4431423f8006 0x118c0ff886b0493)) (q (w 0x274000855d007e 0x3b3c11f86bb013e 0x8410a867f041a 0x39d429a8eba8043) (w 0xdf435d83c70942 0xd6404e816d0002 0x8601086890006 0x27e5c482911031))) (q (q (w 0x40c0e386ab0065 0x15342af810f0242 0x2643068157090e 0x324404e80010522) (w 0x1a2404f847301e2 0x11cc52f80210d76 0x11cc7e4409f8042 0x8604f867f0042)) (q (w 0x27e3468c111cbd 0x5b41be802114e9 0x274000800306b2 0x162401f40218b26) (w 0x36e43d840f18a92 0x3c42a4855f0242 0x3972078c8630b12 0x68c0c181110c56)))) (q (q (q (w 0x1fc30c8ed50432 0x794080837d000e 0x44463d4103867e 0x315c556418382f2) (w 0x3c40f283f505fe 0xc04e8001067e 0x284c4ca40f18d76 0x68e34684191b4e)) (q (w 0x18f40d18ec70065 0x404e8003199a 0x3c452080f10042 0xbb40a081a4838f) (w 0x68c61884191a26 0x290419f81e507ea 0xc2f986b50066 0x71c49d809d0002))) (q (q (w 0x31ec0bc40f181e2 0xe1c1758b0e8347 0x261c0ba87011306 0x2619f80090222) (w 0x1cbc7cc8a991149 0x44c0a2837d000e 0x1aec47e890513f6 0xcfc38087411d4e)) (q (w 0x3c400080210006 0x16b47d68efd013a 0x3c45e9841f083a 0x37da0d2c001013a) (w 0x1d403588a51532 0x141c777406b828a 0x13a40e3c2430c7a 0x12444088abd184a)))))) (q (q (q (q (q (w 0x22943648a97008a 0xdf400387350e5e 0x107c20e81450ace 0x44c08885ad17a6) (w 0xfe46ff869e83ff 0x7fc0358176841b 0x1c042d681450be6 0x83439587170e5e)) (q (w 0x1a3477e87fb0e82 0x2f4c20e841f067e 0x1aec7d6890511fa 0x2740008003034a) (w 0x1cba000c0f10042 0x1c7538ce71f32 0xca001c33f06fa 0x542000c6b50002))) (q (q (w 0x1a3455b40218776 0x15440af857e8067 0x27620c8cb480d7 0x3c619f84191559) (w 0x2c5c05688db0729 0x2c640b18cc31bde 0x443d8af31bca 0x5420d2c1eb0696)) (q (w 0xf7c34c41ff8806 0x8cc2008372842b 0x9de09489ea847f 0x9fe0fc833919e1) (w 0x542148c5870ad1 0x8344f942a19f5e 0xb962e08ee685c7 0x2fa176c67b0ac1)))) (q (q (q (w 0x7b43a58e51080a 0xc405342ff89de 0x15c698430381e6 0x1d8c0588abf01d6) (w 0x1d8c698830281d7 0x3b945ab87988607 0xd5629f80f486a7 0x17c07985a503b5)) (q (w 0x311a1abc0c900ae 0x2fc457684811ca2 0x11321c5c1eb015a 0xe363fc831707de) (w 0xc1c0f583570605 0xfdc224844d0822 0x22d40f2816d071a 0x217400084b90d76))) (q (q (w 0x1d6439d8531103a 0xc0e46188b70a5a 0x20f21abc48f1aad 0xfd40bf438d8612) (w 0x22fa1c7c8b510ba 0x31546ca83ab88fe 0x201c40986a31492 0x1a3400088c1116e)) (q (w 0x8142d48e91082a 0xfd407888b302ce 0x16242a4855f021e 0x22621dbc6bb116a) (w 0x36a415c8e350d32 0x83c19e839d050e 0xedc36e836306ba 0x8142d48e910822))))) (q (q (q (q (w 0x3c44598167198a 0xfd427784eb0002 0x1aec45a86b51192 0x16242a4855f021e) (w 0xa1c0f2838c850f 0x22d42c485490abe 0x4d442e42878d76 0x5442a4855f026b)) (q (w 0x542143c2870b12 0x164c4f54135826a 0x1946ac8b10871b 0x51465088c912ea) (w 0x54400088c110f6 0x217435d88b503ca 0xeee1d281a4876f 0x207405983b71166))) (q (q (w 0xe3445d848f192e 0x23042e5885d0a56 0x5b409a81510002 0x22f435d88b503ca) (w 0x5147a788b2876f 0x29f437e43d98276 0x1efc3d9870b12fa 0x4d41ec88c3076e)) (q (w 0x79400088c102a2 0xede45e86bb116a 0xa1c1db86b50d59 0xedc41c883c876f) (w 0x184c45f43b782a2 0x158c2e2847f160e 0x15d4545854318f6 0x230c45b89ff14fe)))) (q (q (q (w 0x3eea1edc8ad091e 0x87c50688bf08fe 0x44c1b28e890e06 0x13a4545895318f6) (w 0x87e1fa88c3116e 0x117c2b186130755 0x87c4b2852d0a86 0x1aec45a81e507b6)) (q (w 0x23041c688bb115a 0x31ec1b243ab8002 0xf6e2748a8b12a6 0x68a1efc5ab0c0d) (w 0x1eec1ef8a8b07b6 0xeac40388050e16 0x22ec46188b7115a 0x1aec45a81e5071a))) (q (q (w 0x5e20d1c0011182 0x87a1d5c1750cae 0x1ecc1ef83ab027e 0x1e944be870b1312) (w 0xe3445d81a30f5a 0x22d40f288c3116e 0x12747aa41a38d76 0x1b2445d806f103a)) (q (w 0x3c6210fc8b718f6 0x36c40e80b303d6 0x87c6ae85cb0a56 0x13bc46188b7060e) (w 0xeae032813f008a 0x19d401389650555 0x28344c4835d06c6 0xfd43b2876712fa))))))))) (q (q (q (q (q (q (q (q (w 0xb1c1a0872e8557 0x87c3df86dd06ba 0x113418382e70756 0x446082ab132a) (w 0xfd40f2885d09de 0x22dc46186bb116a 0x381a10fc13f008a 0x113433a834105ce)) (q (w 0x1db41ae83f3132a 0x1c043848a0d12fa 0xb1e0f283f50e06 0xb1c0ba821f02f5) (w 0x43c09981210f32 0x22dc0f2885d0346 0x22d400088c11186 0x281c3cc41a38d76))) (q (q (w 0x217409480a31172 0x20f42cb84ef09d6 0xeae032821f8346 0x1b3c3c185ab11f5) (w 0x184c3e38531099a 0x20c24788bf103a 0x1e6445d846b08fe 0x28c1c688b90aca)) (q (w 0xeac10f885d0252 0x1aec45a88c3116e 0x446084ef09d6 0x22f40d1883d0b2e) (w 0x22e464d8046843f 0x207409480a30abe 0x87c0ef81e710ba 0xedc0d1883d0b2e)))) (q (q (q (w 0x13ac35d88b510f6 0x68e14388bd09de 0x81468385b71bb1 0x2740a842058a92) (w 0x5940b38cc71166 0x22d40f282050276 0x16fc68e42058d76 0x20f410288c910f6)) (q (w 0x542102c3090346 0x69c0ed421f9656 0xb1c09a41a783ba 0x446088c3116e) (w 0x1aec08788bd116a 0xb2404083f283bb 0x1254013885a8103 0x308c4f98a490d9a))) (q (q (w 0x106c155844d0102 0x1a3409a8107082a 0x50c09f86b51192 0xe3c0ee817502f6) (w 0x230446188b7117a 0x22d40f2810f0002 0x162410241358d76 0x4d6184883d026a)) (q (w 0x1d320eec4d302a1 0x176c4594205826a 0x232464d8cc3107a 0x542143c5a9117a) (w 0x21140c94309869e 0x20f41dc8597195a 0x22d443d81df03ca 0x23221a7c1510d76))))) (q (q (q (q (w 0xe944598ca10b82 0x157c2a58dd90d12 0x446086bb116a 0xe360a880e3107a) (w 0xc0c0e581cf00c5 0x2c0c59181b506a6 0x69474688b304de 0x4460887b03d6)) (q (w 0x20f42d486bb116a 0x1a1c295885d1176 0x3e43b787570f66 0x31ec59487ad12fa) (w 0x15d44b98a8b00ca 0x123c4ff8ab912ea 0xf641c685931176 0x5441a780e3107a))) (q (q (w 0x446088c3116e 0x195c4ba40638b52 0xb1c0bd41a59e52 0x11c426541cb83ca) (w 0x73e3db8613148e 0x13a429683df0f86 0x44c35f86d10ee6 0x69409f8e9f0396)) (q (w 0x9be1fa848f03ca 0x16e44be8e9b1191 0x37643d987b90a2a 0x141c29683df018a) (w 0x11343738a8b05ce 0xaac03d8c7b132a 0x4fc137807502e2 0x123c0f28e9f034a)))) (q (q (q (w 0x164c2cb88bb107a 0x446088c3116e 0x1aec45a83f50b52 0xaac040844c818b) (w 0x13a44a981130396 0x41c20a841b13e6 0x22dc2e088c90d1a 0xfd400088c11186)) (q (w 0x1aec45a81e50a0e 0x11467987988103 0x13a40d286d11176 0x444089885d1cae) (w 0x22dc0f280811e52 0x16a400088c11186 0x141c35d88b507ea 0x1a3c2e789708103))) (q (q (w 0xd6c16289f30442 0x1bd438a81150686 0xec40ac410789d2 0x1e6426288b302b3) (w 0x22dc08380230056 0xfd400088c11186 0x41e41e86bb116a 0x8861f98ea306b9)) (q (w 0x112422682e7020e 0x1eb43d2876f0dba 0xfd446188b70ae2 0x882083c6bb116a) (w 0x886224844d05ce 0x25f44b18f471175 0x230c45b82210e82 0x22d400088c110f6)))))) (q (q (q (q (q (w 0x150c2d488bd0d76 0xec440d42ab8abe 0x22ec4598cf3194e 0x25f4506896319ce) (w 0x230443d87650ece 0x1aec45a83f50002 0xaac2af854d0a86 0x22d41fa88bd10ba)) (q (w 0x3e3a155c5a90d76 0x56445981730b82 0x1bd408a80230f32 0xaac07b84e91516) (w 0x230c45b81070276 0x1a0c35d88b50b52 0x1534040883d0a0e 0x3de45e855f0a86))) (q (q (w 0x17047888287008d 0x77c0f3885d103a 0x1464040883d01ee 0x152c2a68dd90a4a) (w 0x18c06285650abe 0x68c35d88b510f6 0x11e10288bd026a 0x832031cd9b14a1)) (q (w 0x28344c489630cea 0x2063b2876712fa 0x14e45b280311985 0xc4c40e81eb019e) (w 0xb0c040844d060e 0x22dc28387591846 0x1a3442e887b1186 0x230435d88b500c6)))) (q (q (q (w 0x4ec56340818002 0x20f413781a51652 0x3764169819b0b2e 0x18c2088f8f0102) (w 0x22dc35a88c90d5a 0x217435d88b51186 0x446088bb091e 0xeec5944081917a)) (q (w 0x1ab42ed89751166 0x123c35d88b51192 0x22f400088c11176 0xf64062c6b5107a) (w 0x2040a880e3107a 0x81445e80470346 0xe72040c85d026a 0x204c459876f160a))) (q (q (w 0x15441e8c25056a 0x138c75c863d00a6 0x1ad429a88c90a52 0x1a0c6ec80d30946) (w 0x157c16988b90f32 0x22d4040859319e6 0x22f402381a30d76 0x20642e8135040a)) (q (w 0xe944598ca10d6d 0x446085930d12 0xfd4071883d02a2 0xf6406286bb116a) (w 0xfd40a880e3107a 0x22f435d88b50102 0x20642e8135040a 0x3764638803b037d))))) (q (q (q (q (w 0x1594169879906a6 0xd642cb82db193a 0x7941a7881d107a 0x217404081df03ce) (w 0x11c0d186bb116a 0x27540a8403b826a 0x1c0c5068004808f 0x3161da81508103)) (q (w 0xcb455f81cd16d1 0x2cf40a840d3884e 0x41e203815081ef 0x54209ac23102a1) (w 0xef40a84173844a 0x6961b981508347 0x5420dfc37702a1 0xdd40a841cd92d6))) (q (q (w 0x8961d28150840b 0x542118c40102a1 0xdec0a8426f86f2 0x4e61ac8138850f) (w 0x542098c13102a1 0x48c0a8411b8236 0x4de09b81508247 0x542155c36f02a1)) (q (w 0x8ac0a842b58766 0xc0e1d181508457 0x542196c34b02a1 0xffc0a8434b869a) (w 0x8b61168150869b 0x542119c23302a1 0xd641e84237846e 0xd4e1ac83cc869f)))) (q (q (q (w 0xf2a1b7c359078d 0xd641e4437386b2 0x8e61ac823886eb 0x8ea120c3590481) (w 0x2b8c0a8423b86b2 0xde6593815086ef 0x5421bdcde502a1 0x2bcc0a8438d9606)) (q (w 0xe8e5c18150871f 0x5421d2cb1902a1 0x2dbc0a8410b8216 0xec65a581508757) (w 0x5421d9c9b902a1 0x2ed40a843b595c2 0xeee43c8150876f 0x5421dec9a702a1))) (q (q (w 0x80c0a843c798fe 0xf2657881508407 0x5421e5c35919dd 0x35940a843cd93ce) (w 0xf666ac815087a3 0x5421edc4d502a1 0x2aac0a843e19682 0xf966af815087c7)) (q (w 0x5421f4c9f502a1 0x47c0a8431b8636 0xfb648d8150823f 0x5421f9c9f702a1) (w 0x49c0a843fd8ebe 0xffe3b88150824f 0x542200ce8102a1 0xd64797412f825e))))))) (q (q (q (q (q (q (w 0x101e6ea81508807 0x542205c3590ca9 0x1cf40a842ef85de 0xf761ac83dc884b) (w 0x542217c3591ced 0x27e40a844458d86 0x11761ac8d4a888f 0x54207fc0ff02a1)) (q (w 0x295c0a8445f8da6 0x11d665b815088db 0x54223bc3590ec1 0xd6417b447d96d6) (w 0xd66599815085ef 0x5420ecc1d902a1 0x234c0a8449d9f66 0x4ae09581508943))) (q (q (w 0x542252c8cd02a1 0x3efc0a840e781ce 0x12c65cf81508957 0x133a0a8c23f02a1) (w 0xd8a11fc2830f9a 0x5743e044b38422 0x3c5c3ea44bd82c6 0x3af225fc33f070e)) (q (w 0x107425f44c18226 0x12fe10b821114f2 0x1d1c4c1872501da 0xd2c34244c38e82) (w 0xd3413744d38d2a 0xec42f644d58696 0x13661f7850889af 0x10226dccf31e01)))) (q (q (q (w 0x15d2020ca0d1312 0x267c4be88a91d2a 0x1a7c46e8c1689bb 0x28145d744e78d1a) (w 0x36da277c2b31066 0x11e417b44f58422 0x12e40068d3889f3 0x296c33f855c89f7)) (q (w 0x13ec5af82ab0a0b 0xaae23c84b9001a 0x11e425c800d0a09 0x138445885e889f7) (w 0x3f24149867f09ca 0x1a2427d82f71e4a 0x212a149c2ab08f2 0x1a2401081dd0956))) (q (q (w 0x19a42818d988557 0x126c5d5863d0f82 0x20ac3bf854103d6 0x3ed400788dd060e) (w 0x1f3c40686df089a 0xfd4153886b0ece 0x79435a89450d1a 0x23fc49f884b06de)) (q (w 0x24f430a85cf0972 0x24ec15588bd0002 0xa4e34486bb0526 0x1d9c3da8bfb0b41) (w 0x79414982a7125a 0x94475891d1096 0x244449f86150432 0x251445e8001127a))))) (q (q (q (q (w 0x1aec47f83f50d6a 0x178c5618e648527 0x185c3bb86cd0926 0x3e3416e42ab80fe) (w 0x44c08882ab001e 0xaae03f86171d12 0x1d9c4cf898909cd 0x18c464942dd8eca)) (q (w 0x20143dd856e85ef 0x2fec39a87dd05ee 0x84416e8f43001e 0xfd434681e50556) (w 0xb761258c308557 0x212c15584f91259 0x24ec16e88eb123a 0x24fc35a89450526))) (q (q (w 0x23fc000893d1222 0x178a149c8bd0d76 0x44437d8bef08aa 0x18447448aeb06ca) (w 0x185c155807f0432 0xb741fa81e5001a 0x244449f829318d2 0x250a149c943117a)) (q (w 0xa4c17bc93d0002 0xa0401488908527 0x92c20c89168053 0x11562ce894286df) (w 0x126e4a286b51285 0x126a255c3f5151d 0x1a22149c4550526 0x250c0d1816d18d2)))) (q (q (q (w 0x228c47f42938526 0xc2436a42938526 0x329c2ca87fe88ab 0x49224dc78f1432) (w 0x17a427084fd0a2e 0x152c33f859508f2 0x126c3c78a19194e 0x102c40f449b9ea2)) (q (w 0x28641d383fb107e 0xcd423c8c9f0936 0x1534770813889c3 0x11e42ae85650cfe) (w 0x34dc00d44e78936 0xf2c23387f5011a 0x266445c867f0a96 0x139c23c8a190aba))) (q (q (w 0x6c29a88d889cf 0x2864233855c89f3 0x13ee23c84e7088a 0x13e627c853b1f01) (w 0xef6200867f0779 0xef423c84f909f5 0x286c30143bd89ce 0x11e479283bc8803)) (q (w 0xd8c0878d34877b 0x15342a5812489cf 0x13c40468eae89f7 0x141632d8b4289fb) (w 0x137c02a80530739 0x17e02f8fa08a13 0x144e31a82330be1 0x3bea134c2691bad)))))) (q (q (q (q (q (w 0x5146c388531eb2 0x14564cf897d0b5a 0x142228bc5c114dd 0x14666f7850980be) (w 0x1a0423c85131432 0x10d44b0451f94b6 0x109c48445239f5a 0x144c50c85238a46)) (q (w 0x164c4a188f508f2 0x12e41de89b70b0e 0xc6e046831a8a4b 0xb7a21fc43f185d) (w 0x16c07780f303f2 0x20cc19c808709be 0xc6c463824b087e 0x250c25c89b71432))) (q (q (w 0x255423c85f10b0e 0x164c47a80111dd2 0x5fc43a42df877a 0x6a21fc4d70637) (w 0x10fc1e784fd0a0a 0xb7c4d98fad12c2 0x4428f88f50a4a 0x26dc24d8a19002e)) (q (w 0x161c2c989430972 0x11e42f88e35077a 0x11e41508a5b0cf2 0x17c43318a5b0cfe) (w 0xc6c69a401788f2 0xb7e29d853509f6 0x249a18dc3bd0b26 0x5fc69a854d0a32)))) (q (q (q (w 0x164c18d832d10ea 0xef42898017046e 0x26da18dca1908f2 0x3854359443f8a46) (w 0x34d432787f50cf6 0x21d40bf83ed13da 0x286423c8513087e 0xc6c47a8fad12c2)) (q (w 0x12e44db85871286 0x30ba21fc3bd0b26 0x13f64a184d78b5a 0x14161de85930b0e) (w 0x1eb4251870b1d85 0x1fd42b88927024a 0x27b465985430a9a 0x21d40bf81451a6a))) (q (q (w 0x10fc4848505046e 0x5c18d88f508f2 0x12e44db85871286 0x38b200bc3bd0b26) (w 0x239a092c2430496 0x78c419833916ae 0x21d40ff801703be 0x164c4db843f1212)) (q (w 0x164c16f84b9077a 0x2eb411c4017877a 0x78c4198c3f0672 0xb7e4058c3d03be) (w 0x7944ca84230899 0x44c6f9431b87ea 0x139c1b18f690a86 0x1da44be8a0d168e))))) (q (q (q (q (w 0x249423c87650ece 0x26dc0f285871286 0x26cc00b83f50b26 0x21ca211c4b9077a) (w 0xc6c60b86f90e8a 0x239c4198423186a 0x2a1c274875d0dbe 0x24942eb85ab0b5a)) (q (w 0x26dc1be83f512b2 0x250c00b84b91366 0xc6e1de85930b0e 0x172c37c852f182d) (w 0x1d2436e87bb100e 0x1132211c2a510e6 0x1eec3b385cb0552 0x264221fc749141a))) (q (q (w 0x254c368857100ce 0xd6c1b186750226 0x30241fa84e9087e 0x44c371443f83ca) (w 0x1b747da8c3506c6 0x172c3df876f0e16 0xfd4211843f0a5e 0x13ea211c1e51812)) (q (w 0x11e469a89ed0fea 0x128e09088e6887f 0x128c69a854d11cd 0xc6c21188330947) (w 0x250c4ac89250bae 0x5c2c989b70b0e 0xc6e25c83bd1366 0x1eec3648d5d0b95)))) (q (q (q (w 0x3a243a4806700de 0x20cc21f810f06c6 0x249429585410a6a 0x79460483f512b2) (w 0x250c25c89b71366 0x5c1de85870b26 0x137c4be8ade8847 0x43c03287411a6a)) (q (w 0x51479381b9098a 0x161c4a1847911ea 0xfd42c989b703ca 0x12e41de89b3002e) (w 0x3d4c34f45058846 0xd6c273866f0cfe 0x5c23c8a0d1312 0xc1c18d887486b7))) (q (q (w 0x14141ad8767089a 0x79400b83f50846 0x164c25c89b71366 0xd6e107831b877a) (w 0x9d449388811909 0x384c5aa4423874e 0x1fd405f44e7866a 0x2fe0cc81b71af2)) (q (w 0xc1432f8f6709bd 0x114c05f82c101a2 0x7b43f784e70512 0x108c47a8bd30822) (w 0x21d474189271102 0x8bc19a86b912c2 0x26dc50c8275193e 0xd6c2c389430972)))))))) (q (q (q (q (w 0x2fe1de859308f2 0x30f40f6819b036d 0x3461a984510a12 0x23d419f8d211b01) (w 0x29b20dbc4110856 0x1174741892701a2 0x17a434082d1085e 0x36944aa81b70c6a)) (q (w 0xf2c69a810f0472 0x11e424d80bf118e 0x164c00b820f06b6 0xef42c98875077a) (w 0x1c2c6048f2c81a3 0x21d43d682df1516 0x121c35c89611406 0x1fd4283853509be))) (q (q (w 0x27b421f85430a96 0xf411a80351a6a 0x2fc46380d10046 0x26dc23c820f06b6) (w 0x250c4ac89250972 0x5c1de85870b26 0x15047688c48807b 0x219c47a85090a56)) (q (w 0x150419c84a2817f 0x26dc0f1883310ea 0x3461de85930972 0x3a120dbc12110e9) (w 0x25842d680bf10ce 0x21d409989270d72 0x43c4aa8943036e 0x26dc50c80d1118e)))) (q (q (q (w 0x1a0477485870972 0x296c4f685f10c6a 0xef42c98479007a 0x25947ad84e8817f) (w 0x1042bd82c70f4a 0x2fc4d981e507ea 0x249425c89b7118e 0x5c2c3894312b2)) (q (w 0xef42c98ee912aa 0x27b408785f10c5a 0x2fe23c803d14b6 0x5d4274802712a5) (w 0xb1c3d289650396 0xc6c1fa80410af6 0x249425c89b71366 0x5c2c3894312b2))) (w 0xef42c98ee912aa 0x27b408785f10c5a 0x10623c803d14b6 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,51513832081284839145377976725453217817),(2,51177428023221085793878941840464576518),(3,1491011),(4,144296672407940112621859237044169738469395),(5,17047003262),(6,136903760986184),(7,1000352270494106844472881258528),(10,119860593524869),(11,15369576500),(13,119860593524871),(15,119860593524883),(16,136901614182452),(18,314468205850280745918492221481),(20,59156649663194098976360092661241380869),(24,7674638256168252850309),(25,4685959419219667189792),(29,16711483432),(30,15369576613),(31,14497235077),(32,125907571834912),(35,1121499673590276148),(36,262469584900340222257155743761),(37,6936846556150166608819907981393924),(39,945889557857558013181027827784),(47,896320791733747847),(49,2576121063724821755389052287680544),(53,122060287959187),(64,46691283537446994722828593012018413574),(69,8194355942810861777645007618179094),(78,4685765758938131988502),(79,4685968426419056189462),(81,981903479848206469),(84,900812294652559497),(85,31133566376633007601950745),(87,69823915655414177192132741),(90,4685896368825488023577),(93,936861435589664925),(94,1387144423049437204),(95,15369576616),(96,108313439338637),(98,106115288473652),(99,1216014784571498502),(101,71938096854073946101915783),(104,125907571843105),(105,62871263923449768979964049),(106,113260906021007),(113,16711360564),(114,477902286114187410320435323021),(115,118759604920372),(116,130868618329269356340879401),(117,569512871704852527901645709457),(118,89464311009554755215458329),(120,38385793119740276307656724),(123,7969862737935440486452),(125,18924920855),(126,16711614617),(127,127008962437172),(128,30528070408622418444886021),(129,262473816398963286642776154137),(131,103915459944500),(132,869298643609600052),(133,58035486826498555875852340),(139,28412708568775945795829777),(141,84122639949876),(142,292766415063351318),(143,684629065969598488),(145,10000425012),(146,9150657026126594252839),(147,55617007907890002828402740),(149,7121289984299857125428),(151,869298094122147892),(152,86321663090740),(154,95118829854772),(155,10000310324),(156,5756068780064155664437),(165,262466864817196528852743110662),(168,8449478081654073696308),(171,4685766516931493743840799515664409),(172,75263602088707107264299143),(176,12617996332615961337863),(180,7932987261437885997188),(181,12886237208),(185,95119098552372),(190,122105418783589787157012497),(191,10537312308),(193,8052809881137044388154088483897365),(194,2398355981899552555040),(207,66195809909387146512580765),(208,118210050556051),(209,136901614051380),(210,846777896962129972),(211,8191210138977971642510),(212,59488125375526724659727937540952178758),(213,869299744127860893),(215,1148554259388358860),(216,936832844864520327),(220,215419702752330945951726510088),(222,250085952861235343942901571609),(223,828760198978109492),(224,1004406081533935756),(225,7674638251220450508936),(226,1004389038701052044),(227,69823362190001982730264615),(228,294021579339373776168657453680930828058649),(229,2150190459931741692874066581684232),(230,828757449729155124),(231,7160492806972599740562821401870340),(232,77078282130749906077515828),(236,100616321048628),(238,136903694426164),(254,548888),(255,106115556941876),(256,450414394401693767),(257,1121500773101920308),(258,846777896961998900),(261,10939277373),(262,14020912671778255814701),(265,31434469589394465681899525),(266,139654822838461),(271,1121500773102043188),(272,53175367076021424447888946406476742676),(273,6004316231099598000573751083728900),(274,136901614297140),(277,92919806599220),(278,125905424130100),(280,106115557072948),(281,125905692565556),(283,125905155432500),(284,774711505958502453),(285,1026915284316102709),(286,1026915284316102788),(287,446499651663900788226638423720145010892808),(288,1026915284114505781),(291,2150190453584585897409895756611588),(292,7084252355671164903449),(295,10330505465492771381255),(297,7261830578286269596025549368918022),(298,8191223667918795579534),(299,7674624745370176069774),(308,127008761045127),(309,314463066513410183808938295320),(310,819750800968704134),(311,846774597487591476),(312,1035923583082487942),(313,1035927981531652233),(315,972890232944042137),(316,9408807865323961450646),(317,8782545832198088765692615363829798),(319,7674768878700193783944),(323,846777896022474804),(326,13245230663270069223432),(327,262461726476630302804435681284),(328,968386633316671635),(329,14362550358),(336,115461875351604),(337,16845930644),(339,126038486156694824600117289),(340,262467771954364185479509131313),(341,21103644623549400491213485923860029465),(342,38085074311363111413989420),(344,105565465632820),(346,106115288604724),(349,4685968447862754435145),(351,267426484283635819374929559620),(352,102266259734690),(355,5699619573047497775566296027701268),(359,89767428043307229095829545),(361,14698610836),(362,4685932397622037225513),(365,122056328028307),(366,4685936901221664596009),(369,63144577084030837675263330828719374382),(370,9408771827179080302737),(374,138003206406292),(375,7121289979352054923316),(376,210015244501039),(378,7969898764533436194951),(379,14362132566),(382,8818399452329718177942),(383,8080543185334462185604),(384,846789374361613975464884625433),(385,101717107744820),(388,12013690932),(396,32038895664264827462058000),(400,7121240438656910631052),(401,869292045734486164),(403,8191250689517230866567),(406,12282388532),(407,106115355779234),(413,140203706269883),(419,4501446954581060010003),(420,77078282337941328869294242),(421,12550823988),(422,103916399468596),(423,9150449853404493840437),(425,9150418326557834805301),(426,7563957791725995524232),(427,8377363106487111451337596804186152),(428,950360687451996212),(434,10330415389651463372805),(435,7969862735736215904406),(436,4685896380920115945494),(437,26297051490962197321007112),(438,11437445226701668032534),(439,314473646274736963220765335593),(440,127008962699471),(441,9150449853405433364533),(442,9150449853405433495605),(443,846777897297674292),(444,1121499673590530100),(445,828762946817654836),(448,15238595941777751531552),(450,4685972950910142783549),(453,64987363763650933545902213),(454,851275997957562420),(455,1121496923536261172),(456,226507583488060),(463,106115288719412),(464,101717107875892),(465,140200014716980),(466,828760199582089268),(469,828762948495392820),(472,1022418281489924148),(473,118208037281844),(474,869298094457782324),(475,68916520251368111275745332),(476,101715093651496),(477,14496718900),(478,15369699529),(481,32039412209129885962248198),(483,6789203555527171481652),(484,8449437548707335872564),(486,828762947757178932),(488,1121496923536334900),(489,115457101669573058766544950),(490,314467903544872230031234244633),(491,126035017979635242799349786),(492,9408636703796895031348),(493,7748537843895392845876),(494,58034785742125818446970933),(495,1585314902892421152),(496,65288783381669163299807284),(497,896305396288897076),(498,1031424930250530868),(499,4649056940367882600514),(500,9408839381174766108724),(502,9408623198495906701364),(505,846777895552704564),(509,869299743725289634),(510,1031427681043161140),(511,77078171616918100075774004),(512,15237506057474526461990),(513,75566202600099326507532341),(515,125906430500916),(516,1441187618913329169),(517,5756068781163868618805),(519,26296424243129542303227924),(530,136903627317300),(531,106115691282594),(532,8523265057949247488175),(537,1148522920622260386),(538,140200551743650),(546,118760410341428),(547,103366442246196),(549,5172633488774476053746941877870742),(554,707147614802567220),(556,80273342496835),(559,59243416400315122732539956),(561,887298196832829572),(562,896305396087570564),(563,950348591616016516),(564,124804368744580),(566,8449626711987856973876),(567,178125716103177),(568,178127595151364),(570,125909249400884),(571,702645114753835061),(574,1031425481684066356),(578,1026932878649892996),(587,1121501872680075288),(589,15369576601),(590,136903694671924),(591,972895731106570441),(592,8449586170244556423220),(594,127008962355252),(595,1148554258851373191),(597,2398355982999265525792),(600,118761349947444),(601,11363464594522804396052),(602,1035941177416278150),(603,69521204585161854402232454),(605,11363649242107861958661),(606,963870935705747542),(607,51510160965148391471071185977613787161),(608,11363433067675876794373),(609,420610109158903482080714641909616730226713),(610,1387141674270367780),(617,1148542163887808564),(618,842263300809064500),(619,136352394633303),(620,1842030526073380910),(621,9150557948590905532550),(622,124830113842981351662739478),(624,567037293636407265122726354997),(628,224307486244930),(630,923326993851793540),(631,614076596539639133972722679824),(632,932334193106534532),(634,89464532510094128935411720),(635,986377388634980484),(636,981903479513055367),(637,14161658060),(638,136353804722271),(639,9371981930071911170222),(641,15906668685),(645,20937430271891785886033951411335774216),(646,37728668508698045875800071332526925299485801562156),(647,108211847831768195333218336),(649,125907236134964),(650,124826276740048591350079492),(651,1148548762098589886),(659,7121298999747529670801),(675,224306144108562),(695,67299307009260660659972743582577950752),(699,102266460979345),(700,77078245444445487419154622),(709,14429659188),(729,1144032512986611838),(730,631415616657173125778357067908),(733,31133566345106709893292054),(744,15369691337),(746,15436906723),(753,89464348038143194538647559),(754,31133049917338539434254358),(755,8781681617762845589669),(759,69219341984059482428383380),(763,124825465155388385798840342),(770,118761685811348),(776,382494994738783112232377756130147148529689),(785,105565801275548),(786,11363649245956354228265),(787,2576123542324171682469133957726216),(788,31133566403653505653219348),(789,31434469589394466420236296),(801,115465919361883271307444302),(802,1648386740299874350),(809,1148555359436914863),(812,71335109796399012845584558),(814,314468810017885019315976200196),(827,1927607717301207090),(840,15385156547615750807578),(844,139654822838458),(852,15238051037014467272791),(855,16846110911),(863,1751936540138848260),(864,2109620683221846651329439890481184),(866,14021128834667986165805),(868,1787965337157812228),(869,32038674262801896899411984),(870,1823994134176776196),(872,1842008532686258180),(875,137454121574547),(876,31133308234815862091358230),(877,38387195193896964582727721),(878,3547445),(879,12282208403),(881,239478005721006349672821270983615739864671376789094404),(882,17613731421256547063769279142847102980),(884,3350799),(885,3481873),(886,108099036849946628),(887,3252501),(889,76776050932576720271245498),(890,3350805),(892,208914457567291),(893,25994340335139282386731012),(895,153388986253378),(898,89464237222577360865640473),(900,3514649),(901,3547417),(902,3219739),(903,3350811),(908,3252519),(910,3350823),(913,720662261975376012),(914,3481897),(916,3547433),(917,1769972931565568044),(918,886461786031288140784654999584),(919,1783483730447679532),(920,213862125781058),(921,1819512527466643500),(922,1842030525603495980),(927,220459195547714),(933,986391683225854100),(934,16711868564),(936,3137847),(937,38387490301265898528686124),(939,3547447),(940,222658218803266),(941,1878068121400131634),(945,126457260597391),(951,3547457),(954,3252549),(957,108202698242201286787850313),(958,1040453574143393927),(963,16711606425),(964,3481929),(965,8052809881137044397161287738646548),(968,16711868600),(969,1337586683192967176),(971,80273342496875),(973,1026900988382969956),(974,6789122479188066500624),(976,900800198816596040),(977,124825649627337670324174870),(979,19647258394216945212899336),(981,188574767759422),(983,7674638264415596716168),(984,864771401797632064),(989,3514721),(990,1143994578694602878),(992,963850593599782998),(993,31435539689722819127803912),(994,3416421),(1000,3449191),(1001,3481959),(1004,4021867644608657604652),(1008,8376949633909195151592244694401028),(1009,819735405523927094),(1012,1035908187637710950),(1013,6936754982421794078865),(1014,684627416702812184),(1015,905329638712156295),(1016,657604719426961424),(1020,7139670652186166772695722598170656),(1022,115758705980227952252215369),(1025,3948071661664790290473),(1028,6494006103054195196039),(1029,136354073264332),(1035,10805780496),(1043,1116993323170717828),(1055,8449514110450958409861),(1065,12618144951403463237657),(1069,38387453448312346913447972),(1081,169328750534692),(1086,1117003217700716560),(1087,10330505474288394600455),(1088,9150490364358582894632),(1096,13134545706772720951337),(1102,886396201694690895436865437737),(1103,1335320),(1104,1026867997530464281),(1106,119998505593084561550655492),(1107,1071983720276615343),(1108,15237433991081509568534),(1116,14496800915),(1122,1396149973305188390),(1125,6003850754158260474279089427070982),(1127,8523251542751781896337),(1128,19647258416744840498020384),(1130,477901982886599319483235532936),(1134,1720444884832018511),(1135,314463066513419193757106118678),(1136,1010278768699997409891192143889),(1138,120411020517526),(1139,74961075566961964667256977),(1145,99139259480959275338375193),(1155,4237626167425694378096510758657176719948038148),(1159,932349587209011350),(1161,14647012062339038109700),(1166,136903694672025),(1167,89464348029149190027550728),(1168,8782540868951955669640180626825224),(1169,1040435979809603719),(1171,136349240836228),(1173,257520242853114848951291527176),(1189,1031446924644434117),(1193,15089828501747556081668),(1199,208914457518133),(1201,12618036868861838114889),(1203,869295895434543239),(1204,2892057),(1206,6936718953624775065733),(1207,210015244501054),(1208,15385134050510213914643),(1209,28412966809682178847457300),(1210,28412966809682178847457288),(1211,108313439240333),(1212,13134536697924534214661),(1213,9408812373322977894601),(1214,3383639),(1215,2810185),(1217,3383607),(1219,18740379584583234373206036),(1220,3416445),(1222,2576128489248920693439644987236372),(1223,130857387319462),(1225,3468379716618840866835),(1226,1441187619047645209),(1227,1540282755446104086),(1228,125908578181253),(1229,855785096552194183),(1230,17114521753),(1231,3383679),(1232,106115154288692),(1233,1004420928095387712),(1234,32038895686787773938122796),(1237,101715093749800),(1238,7969862735735947444360),(1239,13208364209916567396422),(1240,11363685274753373151252),(1241,119309897105472),(1242,14563876936),(1243,14563213336),(1245,4501460453284643151904),(1246,6936754982421794029713),(1247,196271013724220),(1248,210562785607712),(1249,2109625644049759195789689912344598),(1251,1148519072331514006),(1252,1148519072331612310),(1253,2892097),(1256,101709120864280),(1257,115465033918161135642271766),(1260,118761350340809),(1261,972892981723078789),(1262,999917878962102407),(1263,14093884496543291547703),(1265,628933990896997336276363714585),(1266,7010469897823791005838),(1268,10268876852),(1269,118761014763668),(1270,15235317908),(1272,136349710721076),(1273,3911061060685136248876),(1278,7933005284632488460420),(1279,391856603189739542),(1280,1261048029516054545),(1281,1540300897388216390),(1285,860288146155643045),(1286,3416373),(1287,972895731106521223),(1291,1121502421430075528),(1292,15369576611),(1293,3383655),(1294,255046176163273525740431646761),(1296,32039744327098153046163460),(1298,4685864843627626668054),(1299,101166009729078),(1300,869295894495019144),(1303,1265541735216627734),(1306,1117010917370028164),(1307,136903559987286),(1310,869298643609600157),(1311,31132533327436932286980103),(1312,136903559659584),(1313,1265581320118591520),(1314,136903292125337),(1315,3449161),(1316,4685972950910142726188),(1317,136899399237656),(1318,1121498015665127448),(1321,1121476580557750398),(1322,257522055762161382530610438152),(1324,76774685648313290471948430),(1325,125909249630372),(1328,118761014763656),(1330,124825428261900238379884582),(1331,3449175),(1333,4095654622004349780014),(1335,1148548762098712766),(1336,84627464014936624557260806),(1339,31435539658194323000000520),(1340,1396149973036736550),(1341,38387896201690914952200230),(1343,12618036865013211799574),(1345,3449129),(1347,216061149036610),(1348,210019539738718),(1349,217710416478274),(1352,7969961829224622252167),(1353,10330469437794794242065),(1355,3514711),(1357,89464348029142593159110694),(1359,28412708568780894067957782),(1361,58337607600936672474448025),(1362,1860038328989663302),(1363,1589806406750928928),(1366,19647332235247982129446932),(1369,1148555905367113890),(1370,4501491978483175751712),(1372,3468379743010139930646),(1373,125908578574484),(1374,28412966809694825110355993),(1376,3514697),(1378,257515709381291302889053274120),(1380,824256599484973119),(1382,1148536114828992690),(1383,9408839379524223475862),(1384,1261030437330010129),(1385,1017933926738911410),(1388,136901412503606),(1389,1261090910939324436),(1390,923334141616988300),(1394,125909249327237),(1395,4685864843627626569745),(1397,10330505466592283009046),(1398,125908510998661),(1399,136901411995702),(1402,139654687866944),(1403,136902083592256),(1406,15385071003414905258044),(1407,99135717629532080812924953),(1411,257515709381291294091886379016),(1412,17114554525),(1414,2531609),(1415,262474118076930293647676858374),(1417,10957834409676634619940),(1418,16644571263),(1422,10367430497531830239240),(1424,15237582613718174720038),(1425,11437445232199360462895),(1431,1720444882952634419),(1432,18740379517029239962648584),(1434,257506036793998641153001570312),(1437,1148555359906676919),(1442,122060220711062),(1443,3449113),(1444,2629913),(1446,4685864843627626668057),(1448,250079908047615781915729231880),(1449,3911061060685606133806),(1451,103364831715475),(1452,14497234965),(1455,16711753912),(1456,12101532526851450544145),(1458,67102135271651103778979985),(1462,972891882211819529),(1464,314473646274736963223181254703),(1466,115762653687042517727109144),(1467,1950088878576943126),(1468,3854113441943198152676959230550089),(1471,9187451426842921345172),(1472,210015244632126),(1475,136903694672041),(1477,1396149973036507155),(1479,589329277375936477927898816520),(1480,10920940888539839766533),(1481,38387896201692564689485856),(1482,1026918033095172228),(1484,77078245336349749439611014),(1485,108202698242201285109932073),(1486,136903627350169),(1489,136354408882380),(1491,11437373169107428777991),(1493,62871559003799854209179781),(1496,779215654804922503),(1500,7181353014),(1501,136353871487108),(1502,1720444884831576111),(1504,2576128491364725394752176445030432),(1505,14496981140),(1509,1148555359436914878),(1512,8191340761509778399374),(1513,572004985593061401),(1514,19647332235236435579551764),(1515,1004420927289540672),(1516,532345652432371712527073222664),(1517,13208337187768711176199),(1519,3456759802610970293228846808983953707041439748),(1520,1711498158716493877),(1523,968378385771675814),(1524,210015244607582),(1525,1720444882952659003),(1526,4686022490505305563183),(1528,14430011540),(1529,99135754491495030974652441),(1533,1441221704109482016),(1534,12101532534548770398216),(1535,2435204417556077133828),(1536,108312969494662),(1537,257513593465923043311625748505),(1538,127008023060630),(1539,7748194937404919147528264075296812),(1540,3209972179399069605907),(1541,257506036793989633953746812936),(1542,140203236311206),(1543,14094897809208564637728),(1545,115461676867485035196833886),(1546,932341890627543180),(1547,4021867644609999945772),(1550,14905446628855839596585),(1551,127008761110703),(1553,14905541226988472623148),(1555,19647332235236435579535368),(1556,1148536114761842854),(1557,999917328869679127),(1558,68312389455026564260602003),(1559,16644579454),(1561,99135754586070623149301765),(1562,11806208974138261053457),(1565,1585318751182782481),(1566,136354073288905),(1568,6493974569610130817159),(1569,2941239),(1570,38385793119740276307787798),(1572,3468348191421449273352),(1573,1040457422635385037),(1574,1824027675187732546),(1575,1783495278541398082),(1578,16711868612),(1580,6936846556150166631341757160431620),(1581,38387305833825161768788012),(1586,7969930299079226695813),(1588,14563328024),(1589,972888033719361671),(1590,17613609726801040847736056702350442500),(1591,999917328870719671),(1595,210015244632158),(1596,7564011834922329342097),(1597,14647043593583743614985),(1601,886403153092134328227299139650),(1603,1148547662855405744),(1605,1148538315999994054),(1607,140203236540614),(1609,1711434935858372661),(1610,8191322748762079862938),(1611,1585318750780071953),(1616,4685936913316963606553),(1620,569517707998579934010404946054),(1622,7969822190145161560199),(1624,62870636653085369849487496),(1626,2398355982999265476630),(1628,129757876101284),(1630,55616491367525793297211525),(1632,6457112614906776092808),(1634,118761685827734),(1637,12618036868861838041110),(1640,38387232159456451411697686),(1641,12654934865557425012774),(1645,15200585535083281694728),(1646,15089733919008555704326),(1647,972895730301067399),(1651,1387141674270367764),(1657,118760745967749),(1658,130855843766437),(1660,1148544913740783817),(1661,3911061060682451566596),(1665,13134550210372281212969),(1666,1607818055877165076),(1667,972895731106570390),(1668,1000352269719158943043713048608),(1670,36889991858557752255602830202845216913),(1671,1022569908321486752808014635049),(1673,19647332235249081641074710),(1674,1441187619047546897),(1676,1720444882952658999),(1677,136904097587335),(1678,136904097587362),(1679,7563957791726800871560),(1681,972895731106242695),(1686,7674638256168252833927),(1688,1035942826683719814),(1689,8191322758109539254407),(1693,14496727187),(1696,11437553318590417354774),(1698,4685968442363652587552),(1699,9408879935014238273736),(1703,1148518522240155798),(1704,1540298698364862486),(1706,1441187619047645216),(1707,8377363106487111451337596602859560),(1709,7563885732483294199953),(1710,1783483732931043394),(1715,981897982155882520),(1716,1441187617906565137),(1717,77078245444448234050519202),(1722,983009018693486864887852507156),(1723,31133566520765789206003734),(1724,1022421581635739802),(1727,89464237222577361335427080),(1728,11437445230550093045801),(1729,14647106643980540108804),(1730,38387195256937462955900969),(1731,15237433991081509568537),(1733,8191075029339883053191),(1736,1540282755446136851),(1737,7969822190145161576595),(1738,1711434935388610605),(1741,124826276812127629019258942),(1749,16710983744),(1750,208920095055925),(1751,11363649248705133256724),(1752,7121271975400583823510),(1753,10330568516987066195975),(1754,11363487112520941248532),(1757,140203236565190),(1758,106115221610659),(1759,15503483006),(1760,140203236565158),(1762,14905446628856175190060),(1764,1035947774888738918),(1765,10805051408),(1766,1148519072331612326),(1769,7969822190145161560087),(1771,127008761045158),(1773,3984960646211910934569),(1774,60147527905544420282515464),(1776,59243416400319521383055493),(1781,10330320810210796642311),(1783,105015642783906),(1784,11363649248705133297709),(1786,105016045478050),(1788,93702598165064096694992915),(1790,1022421581367271590),(1793,115464222261428487545389103),(1794,136351724003460),(1798,136349710737540),(1799,17114792000),(1800,31435871731111196889497625),(1802,140204377366732),(1803,1116984526607818884),(1805,136902620020800),(1807,32040039493011130617479172),(1808,136899398729752),(1811,136904633729126),(1812,31133308234819711992594454),(1813,14093884496541143916583),(1815,140204511453359),(1817,9150409312211687325828),(1825,32039744304573555088220164),(1829,7047503000858461921428),(1830,1040432131183337622),(1832,986376289861664908),(1835,3911173662221564788740),(1841,8523220015354763034774),(1843,6493961058811382956168),(1846,9408825870374407446678),(1847,963883583378350223),(1849,1261030437329993745),(1850,127007486189734),(1852,837764099563708551),(1853,136354073247823),(1854,1117018058960478249),(1855,1117003218775326857),(1857,125907571548307),(1860,18135842811238431282331656),(1862,936844940499099784),(1863,74961001721437225607209108),(1864,314465182133603519358027694100),(1867,945824577910272770927453806636),(1870,14499438108649850052614),(1871,3468379739159299039239),(1872,28412708568794088811470868),(1874,8707800064226497896593),(1875,1387137825644060713),(1876,9150274191577006022788),(1878,1071983720075501775),(1880,10330505479785952739345),(1881,93393320049403090404974596),(1882,9150409305613543809165),(1883,1130507972356915350),(1887,85772108046369),(1892,65288783381669163501125686),(1893,1022421581367271574),(1894,1144014920800567422),(1900,1000352270494106844473351045152),(1906,846764701413154949),(1907,8191286718314249896081),(1909,10330568524684251570193),(1914,11806208975237906898961),(1916,1387141674538803220),(1918,15238051006222839504921),(1921,188025011888195),(1922,125908712800453),(1923,8523251547150365147271),(1924,188022797295683),(1929,564563529583925776382690467982),(1931,11437553313092724973609),(1934,510088727061914898414886371472),(1936,11363649245956488470569),(1938,14698610884),(1939,18135916674775919785852948),(1940,232759023736076107084845989908),(1941,1117002668414541833),(1944,32038895664264827327799312),(1945,828746454008995975),(1946,108202661339699891323461673),(1947,26296350433634148407255060),(1948,31435871731111196889522201),(1949,3800421132487614603289),(1950,6287861445941408527144459428003862),(1951,8191250689517230932103),(1952,32039412209136485246836777),(1953,11806488200064071442464),(1954,11806208971389616332832),(1956,905312596281991316),(1965,1012719580152844817852717539348),(1966,10330415394599735599109),(1967,6247232243575860779855050874961926),(1970,14130777953351474946080),(1973,628938224498873528225019076744),(1974,140203236565127),(1975,166646381761675270),(1977,99143871166988698312581190),(1978,54500498020121292688243721946276610114),(1981,2109531543377772571254735434293256),(1982,118761349947545),(1983,93696436884977388666396697),(1985,855784546461073543),(1986,119860794826885),(1987,122406174444903459155230726),(1988,12618036868861837647879),(1989,1159778962943713540300515006177826659310501913),(1992,1720444882952609847),(1993,210015244443695),(1995,1585318751250161681),(1997,10330320810210863775751),(1999,16778936483),(2001,732891939054826197901163962393),(2003,1148544913740849359),(2005,3837386685925652897799),(2006,572004985794387993),(2008,31435539626667473790705672),(2010,11806208974137992618001),(2018,106115221495971),(2019,255046176679795871702692831273),(2024,108211847827263494918840352),(2025,30528586917451534510006291),(2030,1445725305213411360)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2731185 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe5441f8e831c65 0x28641fd83a709c2 0x1a0400b83bd0b26 0x17c431a8a5b13da) (w 0x2fc19a8479007a 0x5d41218a2e836f 0x3a0c09988810532 0x23d40a2833f10ea)) (q (w 0x26dc0208335036e 0x161c4a180170972 0x27b408783bd0b26 0x9d423c803d14b6) (w 0x3444844017817e 0x164c4db801703ca 0x23d200bc4b9077a 0x36cc66e403d9392))) (q (q (w 0x1c942f140419eb6 0x2fe02086d10e0e 0x267c4be85ad13a5 0x41c09a826e81a3) (w 0x6de119826e826b 0x305211ac5311f2d 0x231a168c3d9015a 0xc0c1bd403b8076)) (q (w 0x36406d844c85bf 0x24dc665894281b3 0xc161df803a81b7 0xc6e40580011b91) (w 0x25ca1adc51b1d59 0x38ac53c43bd828a 0xefe20f8983133e 0x41e5c6bb1205)))) (q (q (q (w 0x3d74366800e87f7 0x24404289268847 0x4cc1c5442f8076 0x36542d68e968717) (w 0xff401d443f8d1a 0x4f40a086be87fb 0x243c06a89e488bb 0x1cc74440d583d2)) (q (w 0x178c21140738226 0x11e63b7870b0e52 0x128e03f879301d9 0xa1a14fc29f0075) (w 0x1a0410244df83fe 0xcd619a803a89c3 0x6fa116c22d0075 0x4aa08dc11b0612))) (q (q (w 0x310c5cd412b8462 0x139e2c582928463 0xfb2282c1ff10e9 0x142674683d91962) (w 0x15c02a860d12a9 0x2534353818916ea 0x8cc2088e0d124e 0xcbc55184570256)) (q (w 0x111c09780f70696 0xbbc0f8816d1156 0x139c2d680c509c2 0x1ae435d89610d1a) (w 0xbd2062c6bb0a0a 0x1aec4f840f783e2 0x22401d40c5818a 0x4ae1258ac48113))))) (q (q (q (q (w 0x339a097cb5906c1 0x23a2119ca0d16b2 0xea177c8ed0936 0x28a401d42f58536) (w 0x138601586ec888f 0xc0c0aa89e906f5 0x14160f2881489cf 0x2ec44048b9506f1)) (q (w 0x47c1c683c90162 0xe641d58def0262 0x5ac42a821f06f6 0x77c220832d03ca) (w 0x146627381e70a0a 0xe3401a8cc10729 0x8140df80ad1bde 0x5ac08f87ed074a))) (q (q (w 0x58c0ae81e5065a 0x11040f385050a32 0x139c75f84e703be 0x8942738854823f) (w 0x3240e9411f823e 0x47e0f2811e82bb 0x3c2273c6bb124d 0xfd42af81e5021e)) (q (w 0x1aec01087bd110e 0x2e1c3f187910d6a 0x146623185490b12 0xd8c1a18f871839) (w 0x794105812f0d82 0x1b7444385e310e6 0x8643e586bb0e52 0x146401d88a11122)))) (q (q (q (w 0x1e6c23584590f2e 0x152400087e90b12 0x4be23187c11156 0x4bc30a85190075) (w 0x118c45580010fd2 0x5aa097c7c10f36 0x118c097816b89ce 0x5ae0b58462825f)) (q (w 0x22447e984790f95 0x3284441849d0432 0x164c35a87e90f7a 0x221c0f288ab0002) (w 0x11ac22c879709ce 0x4bc0b5879b08c6 0x8946de82b08a33 0x1e1444187c51122))) (q (q (w 0x43f48aff1e76 0x4bc3cd846308d6 0x14643d0892702d6 0x146e35a88ae8a33) (w 0xebc44387e31942 0x3004032829b142e 0xec0b5812f0412 0x22ac00087e90a32)) (q (w 0x146c455429b88c6 0x1fc43dc8c968a3f 0x13fc26683370f12 0x11ac3d08485091e) (w 0x146401d816b056e 0x118c45580010fd2 0x4bc2d686a10536 0x1f8c65088868537)))))) (q (q (q (q (q (w 0x164c5c386bb056f 0xec0b5812f0536 0x22ac00087e90a32 0x118c455851b08c6) (w 0x164c5c382b68537 0x185444986bb0076 0x1e6c00087e90c26 0xa6c28f816b025e)) (q (w 0x3f12097c92708c6 0x106455a416b8782 0xa5a14dc1e50d1a 0xade44183af0cca) (w 0x17ac316829b0a35 0x227c0b588870416 0x11a4600812f08c6 0x17ac2318209056e))) (q (q (w 0x5ae6008469025e 0x1aec44382ab0a35 0x227c2eb84590f2e 0x28643d080010fd2) (w 0x5ac01d812f08c6 0x3e7c35a86f282d7 0x82600082bd0a92 0xac465082251105)) (q (w 0x1aec0b587bd110e 0x43f4889f0d6a 0x4bc50c82090f82 0x12f2097c92708c6) (w 0x79c282416b82ce 0x67e15e819e8413 0x1fba105c1f51979 0x4cc051429b83e6)))) (q (q (q (w 0xade2758c4a8147 0x276a13fc53f04fd 0x18647d142bd8b2a 0x118e30e87d88783) (w 0x30b2242c64116e1 0x185c6874105820a 0x13ae30f8a6a897b 0x237a27fc61d182d)) (q (w 0x16ac3e145058832 0x3960d580e48a33 0x92218c4311e39 0x1a3470140258c2a) (w 0x147e0f988d48a37 0x3432168c01305a1 0xf1401d452383e6 0xca6194803a878b))) (q (q (w 0xea195c32b0075 0x5cc01d4227844e 0xcce199803a82e7 0xea1d7c3af0075) (w 0xad401d43a7874e 0xcde19b803a856b 0xea18fc31f0075 0x26c01d431d863a)) (q (w 0x286050803a8137 0xea04ac0950075 0x21401d40918122 0x236046803a810b) (w 0xea115c22b0075 0xe8401d43ad875a 0x96612c803a8743 0xea12dc25b0075))))) (q (q (q (q (w 0x98c01d425d84ba 0x986130803a84c7 0xea114c2290075 0x26401d422f845e) (w 0xa26144803a8133 0xea145c28b0075 0x8401d425f84be 0xa5e14b803a8043)) (q (w 0xea14ac2950075 0xa6401d429d853a 0x9b613a826c8077 0x8f2138c27504e1) (w 0x9d411c423d84ea 0x8ee13a823a8473 0xf3a054c2750151 0x9d4053429984ea))) (q (q (w 0xd3e13a834e814f 0xdd21a9c27506a5 0x4f4004427584ea 0x4f62df8b448013) (w 0x8e21bac22d0bd9 0x8e62f485ed05b2 0x23f216cc2610c19 0xa821e7c9010936)) (q (w 0xa861038467025e 0x2a2c0878c7b0395 0x302442d863f0ac6 0x1e8424782a107ea) (w 0x1ef4150c1e516be 0x1f0435d86b50f62 0x1e5c22c82890f22 0xc6c233820f025e)))) (q (q (q (w 0x81c27684f109ee 0xa843e0431b924e 0x1fa46b387b10f7a 0x291435d86b50f22) (w 0x4bc3cb84590002 0x13dc2768467041e 0x9b2103c20709e2 0x119c522426d85f2)) (q (w 0x249c0b6889f025e 0xbe627387b08543 0x191c6df84650c11 0x1ec2232c7bd08d2) (w 0x4bc62a44e78d76 0x21cc026890689db 0x86438283c11afe 0xe9c1cd404d80fe))) (q (q (w 0x1b1479843c184c2 0x28f2142c2850502 0x289c1cd845704b2 0xdf41d381670856) (w 0x1496276892689e3 0x14a60f08d691db1 0x2fc03f851909d1 0x86403986151812)) (q (w 0x1e8205fc1e507ea 0x8e43cd80bf16be 0x11a4097879708b2 0xa843f685250f82) (w 0x152e00087e905f2 0x355c33487fb17c1 0x13a43f8871d066e 0x14ac29685310c7a))))))) (q (q (q (q (q (q (w 0x173c3098f8b0576 0x16b410385ed0f36 0x1ad43de868d1942 0x152c5af87a1091e) (w 0x11a4097879708b2 0xbe415087ed03ca 0x14943e080010fd2 0x1f8c7d68a52840f)) (q (w 0xbe415087ed075e 0x81e10385250f82 0x1d9c3818db30845 0x164c35a82a70f7a) (w 0x185405f8c090f42 0x81c11c879b0432 0x1e5c22c80010fd2 0x14943e08469025e))) (q (q (w 0xfd415087ed03ca 0x238418b40bf85f2 0x3a7436486d10e72 0xfd400281130222) (w 0x81e4ca82e703ca 0x139a05fc0bf124d 0x1fa435a87bd1942 0xbe615087ed0002)) (q (w 0xae41bc82710635 0x1abc34c8215072a 0xac423384f70d0a 0xcb411286bb0d6a) (w 0x1fb423482f90fc6 0x2fc49380010542 0x85427687c0842b 0x2ef43654215924e)))) (q (q (q (w 0x5dc013835e8543 0xe9c22340278226 0xbe612f82148563 0xebc765839b0dae) (w 0xd5619b83548637 0x4d633e81310269 0x108e4ac800112a1 0xa7a22ccdab12b1)) (q (w 0xc7c16044678656 0x9d405044698656 0x158a273c18d0316 0x13de2a484810266) (w 0x7c00d80150429 0x18cc23f85f0802b 0x7e1908d2c8037 0x852190c17f09bd))) (q (q (w 0x1064055447f8112 0xd0c1af40ab87aa 0x16d464544df8222 0x53c10a454b99e6) (w 0x17ec0d4415382a6 0x23410a41a98bf2 0x56410a454f8132 0xea2a8c6830a9a)) (q (w 0x98c3074553860e 0x27f466242638952 0x155619b829e8953 0x2b922abcca91989) (w 0x15662e9822f845e 0x18122aec1450b75 0x8c46c045618906 0x27a42a8855e8463))))) (q (q (q (q (w 0x15a61d786888aa3 0x90227ccf2509f1 0x18401d80ef05ae 0x1504635833700b6) (w 0x15242ab40118022 0x14c02b8cc48483 0x15461f2855080af 0xe6c1cc8a0b0539)) (q (w 0x15b612c82c08aaf 0x65c0cc8e790429 0x2a6a2b8c1d703b6 0x287422187d70e52) (w 0x185c1258fc71e6a 0x8b41e64443891e 0x15ee130829c879b 0x23122bec3f11df1))) (q (q (w 0x15fe1878c1d1b8a 0x31022c0c66b0d3d 0x2442aa458f810a 0x106c3208b808b23) (w 0x15a62c985688b33 0x16760648cf30429 0x26fc317821d0bb9 0xea10ec3f90c5e)) (q (w 0x12d45a2459f844e 0x23412f82b08b43 0x98e32382628b47 0x1541608173053d) (w 0x3c145f845a584b6 0x16c612e8dd68b4f 0xa5a2dac22d0be1 0x130462c45b98b4a)))) (q (q (q (w 0x32e22e6c9630cea 0x2fa114c2290c6a 0xbe22edc089012a 0x49a17cc557044e) (w 0x3ac21a455782e6 0x177668f801481d7 0x19e421a865b0d65 0x16fc1ba85b50a26)) (q (w 0xa7c04a82148b6b 0x49c26a831f0b72 0x8b41dc811b0252 0x49e06780148237) (w 0x654347834507ad 0xc5c39c870d0e56 0x4c00c8214832b 0x97c75b4013803a))) (q (q (w 0xee42ab83ec8033 0x147c0488524803b 0x115c29181ad0b1e 0x520d6c1f90666) (w 0x7be0f78e6d05ca 0xa52172c17308cd 0x30a214ac3931bea 0x176a18bc261131e)) (q (w 0x11920a7c193029e 0x3d2199c08d0132 0x3d60f580b10652 0xca62d886790ca5) (w 0xe4e18f825d0539 0xcb41d082611b99 0x10e417e8d6a87af 0xbec13842fd855e)))))) (q (q (q (q (q (w 0x271c341844a88cb 0x112e56681670cfa 0x9ba233c4d30581 0x6da098c13112da) (w 0xd2c56941b7820e 0x5c4388822289a7 0x194a111cb9108ba 0x16423241c5838a)) (q (w 0x37047b6826c80b3 0x117619f8ea684db 0x27cc23185810a1d 0x1d5c1fa800288cb) (w 0xe20b84130dba 0x7ba291c0870429 0x23c2ee41ef82aa 0x16ac61d452585a2))) (q (q (w 0x3a61fa80e88aaf 0x160603f8bfd0b99 0x2fa2e6c1651a65 0x21404881b3032e) (w 0x2fe19b8d1f0166 0x5410a80b30b1d 0x120c2da458f8716 0xee116803a8b6b)) (q (w 0x12b42c2805d00a6 0x1d8c19384b480bb 0x372c0598354864f 0x119a1aac8631046) (w 0x37042e984a504ba 0x4cc57644ad8026 0xa9427f895e896b 0xe00180e8854b)))) (q (q (q (w 0x9c2074c4df0099 0x19f403082fd0896 0x59c6378acd138e 0x11b423340618876) (w 0x33478280150ba6 0x16140ed82790ec6 0xe2a13cc0130a92 0x9e2168c1eb05a2)) (q (w 0x1df40b2858501d6 0xf640f582d1042a 0x4c58483b30a92 0x9e60fa8d1e81d7) (w 0x7ac68f812701e5 0x26c168c337024f 0x112e29c801485fb 0x119e19b8d1f024e))) (q (q (w 0x115a236c19901a9 0x2cba182c1f7060a 0x243a26fc33d1592 0x189423145dd8332) (w 0xd442b645e39d4e 0x15b61cb839b0586 0x1942f4c1eb08cd 0x3ac40bd88210bdb)) (q (w 0x28343b682208be3 0x20ca2fdc7030e12 0x17b6758817b0bda 0x16bc296863f1a89) (w 0x204c607850e8bff 0x3e6a301c7bf0fae 0xd0c3b4814d168e 0x536556844917aa))))) (q (q (q (q (w 0x14ac29882fd1065 0x21f4168883285fb 0x1bfc0a642d1987a 0x2f620a6cbb90bfe) (w 0x24dc4198f2b0a62 0x542ea81048bff 0x18164ce8854820b 0x181e05e8b0d0bd9)) (q (w 0x132434d875b0f09 0x25342e78613057e 0x141c296848b0b4e 0x2fc4545854708d6) (w 0x43c08986c90da2 0x28fc58486070222 0x25642b388f5067e 0x25540f28875124a))) (q (q (w 0x2f5215fc605126e 0x141c2d041838306 0x44437d83e7008a 0x17b45008365192e) (w 0x1e343c4870b0f72 0x14c45f8846b0996 0x69c0f588331e56 0x31bc243876303b6)) (q (w 0x2c242df843b02ce 0x152449289590ace 0xdf449b81e512c2 0x25843028875057e) (w 0x136c4f5880a834f 0x161c253897b0a96 0x12aa15fc0130a92 0x61410782970486)))) (q (q (q (w 0x5e20c2c1e5067e 0x14b4246846b163a 0x1b34151891318f6 0x37145e5872f13e6) (w 0x61420884170826 0x181c080810f0222 0x110447a8373067e 0x7940b6892512b2)) (q (w 0x8a44a683171612 0xca423482c10586 0x69c32385bf0676 0x258430282bf126e) (w 0x3df20c2c01310ea 0x159c42a81a798d2 0x44c32e43178a92 0x1064078809d016a))) (q (q (w 0x8521b9c1e507ea 0x2c540c2448d8dbe 0x154c22641858882 0x13b43b380571a46) (w 0x2f409081e5141a 0x21dc005885711ee 0x1ad408783af078a 0x16243a6803f0f22)) (q (w 0x13260c283f50a92 0x17c4022808111d9 0x16f42db84ed1e0a 0x2ee443088e90242) (w 0x79474880f10836 0x1c08785a90ace 0x2032040c791075e 0x2104078c9df0466)))))))) (q (q (q (q (q (q (q (w 0x16a41d783c50102 0x16243a6803f0f22 0xfd42a48d1d18aa 0x308a040c0130d1a) (w 0x8ce00984110ada 0x133c265861308e1 0x61404084c888e3 0x48450784ec8103)) (q (w 0x3c42a4858d10c2 0x1d3401f85690b52 0x16341fa85491a3a 0x20426480130d1a) (w 0xd441cb4081830a 0x3c60098def0582 0x18600985bf00c1 0x6161b882b71015))) (q (q (w 0x201c23282110c55 0x105c20987bf0fae 0x185c12584ab0006 0x40c4a6818512aa) (w 0xfd4584806111ea 0xd3c0f2807f0a92 0x2564492844102da 0x1c14576894c8007)) (q (w 0x1bec022824f042a 0x2bac0bd810f0222 0x159c5418b471eba 0x15ba030c07f124a) (w 0x11340078f43061e 0x1843b487b717f6 0x25841b988f50dbe 0x25641fa81e50006)))) (q (q (q (w 0xe18b8937124a 0x9447a86df0951 0xafc602896112aa 0x161c679894d1776) (w 0xfd443a8003002e 0x341444840038026 0x245411041038432 0x864506876d1292)) (q (w 0x3a2429687030e12 0x79403f8ea102f6 0x8744068e968423 0x1a3430a85cf054e) (w 0x24344988939125e 0x16dc0878f050422 0x1d342d485bf0b7a 0xfd468e8c550b12))) (q (q (w 0x2f6a108c0130002 0x44437d84790fae 0x1844744807315d6 0x84400142218b9e) (w 0x16dc00a42118102 0x347462a8473093e 0x844009858d0a92 0x213a108c0810006)) (q (w 0x21b2127c86f0252 0x252a15bc84d0252 0x40c15b82bf8b7a 0x1d34235810f049e) (w 0x41fa8d1d18aa 0x20400182110026 0x3ccc10582148007 0x2a4c5a48fb48103))))) (q (q (q (q (w 0x174423981048207 0x102c09c82411a0e 0x16243a6803f08ee 0x416000854918aa) (w 0x292209cc0850429 0x15f426f86a31d4e 0x1e343c186dd133e 0x1a3403f8617099a)) (q (w 0x8441d787908423 0x23e44218903090e 0x5a466f8a9111fa 0x315423580010d76) (w 0x13b4691874d021e 0x152401f81051172 0x78c08b41698026 0x18a41aa81178a62))) (q (q (w 0x283c4d1890111fa 0x240c471833f057e 0x15242d480011086 0x5a435d805708d6) (w 0x41445c810f09da 0x152462a874d007e 0x13201fc0030b52 0x1ca436e87c51312)) (q (w 0x1efc3da81130222 0x14c464b8c49153e 0x34742c4803e809b 0x92c261403f8026) (w 0x12fc3a888dc80af 0xcfc2be835f13e6 0x11743468bed0496 0x5a61fc89f2820b)))) (q (q (q (w 0x12ca108cce70afa 0x2f5c68e424187f2 0x124c1e142b78026 0x1aec15b43178916) (w 0x17fa01fc03f0006 0x6ac0eb42b783c6 0x7b40af819716ae 0x156410a41d78026)) (q (w 0x35d21aac5490efa 0x337410887490e12 0xd544aa8a3f17da 0x13a43468017126e) (w 0xd5619f8959124a 0x3c9c4c383f918b5 0x260c1068f3c8817 0x1c0c3808a0d1312))) (q (q (w 0x102c0888c7b02f2 0xcfc34681011226 0x33cc4ee821488cb 0x253423289370b0e) (w 0x13c40eb88f506aa 0x171c2d78c4f03da 0x256400189090b52 0x23721aac875124a)) (q (w 0x102a23bc52d1382 0x8443a487090f16 0x11dc2748a8b19ba 0xcfc3468a3f17da) (w 0x102e5dd85708423 0x6142ac84270b6e 0x8a600981ed0452 0x6b42298ee50815)))))) (q (q (q (q (q (w 0x25bc4f984110586 0x7b449289591f22 0xb8a0d6c01303ae 0x203436e8989054a) (w 0x24944ac81ad1026 0x362a0d6c33f0d1a 0x163c5dd82150336 0x75c0d685070716)) (q (w 0x5c2eb81ed066a 0x1a34114895517da 0x18cc29f8ea4835b 0x20cc0d68ba3057e) (w 0x8a44aa821103c6 0x24944ac8017126e 0x75c4fe8582835b 0x8a6009858719e6))) (q (q (w 0x2e8c148888114c1 0x161c6798bbb0452 0xb8e2328a8a8523 0x1cbc63d891302f1) (w 0xefc1068f910012 0x1c2c36e8989133e 0x172c3df87b50f66 0x40410882e30a5a)) (q (w 0x147a004c33f0d1a 0x7b477280ad0122 0x3940d941018026 0x7b4090819716ae) (w 0x2e8c5e842118026 0x13bc13f8467084e 0x84410a80c9010a 0x78c41981011776)))) (q (q (q (w 0x253414889370012 0x24944ac81ed035a 0x7b427840098026 0x20cc7958fb0835b) (w 0x7e43f5427f926e 0x6b447a41f9880a 0xcd41aa83350012 0x2643a80031212)) (q (w 0x10ac3be85cd064d 0x27cc78b88f518de 0x28344c1857d0482 0x33740bd87030e02) (w 0x24dc10a807f008a 0x13a42a48017096a 0x75c0f68959124a 0x1f1401180e8835b))) (q (q (w 0x1e1410a87290dba 0x2fcc583805b0f1a 0x59c400848703b6 0x23d40308c6f0856) (w 0x256403f861905c6 0x16e10c8549124a 0x161c6798bbb0451 0x6b44a6805b126e)) (q (w 0x171c2d781ed03ae 0xc48485a90b8a 0x1074636405b90ea 0x29ec22e81050982) (w 0x1a34125805717da 0x16dc3be4057867e 0x31ba030c549030a 0x2cc00f40e99e7e))))) (q (q (q (q (w 0x7e00981ed0a7e 0x2e8c00f82b71065 0x15c47a842b01d2 0x11403089550c2e) (w 0x7b42a4892512b2 0x12d45dd8017126e 0x75c15f8bf080af 0x12d402b82150242)) (q (w 0x2a7c6158a7680af 0x186403f82e30a5a 0x28f40d588ce80c3 0x6f441982431dca) (w 0x2ac4aa806103c6 0x7b42a4892512b2 0x4cc1918057129a 0x13dc40540618026))) (q (q (w 0x32540ed819b0a42 0x23d4215816718de 0x1860f6854900c2 0x18449b858719e5) (w 0x23d421580e880c3 0x8543be895507aa 0x7b42a480611776 0x21d402d8057129a)) (q (w 0x2a2030c0031212 0x101411d804315ba 0x28c0e08587147a 0x7b409980b90902) (w 0x10e00985b70b7a 0x1e40f186190099 0x24dc2c389d8809b 0x85400f8833009a)))) (q (q (q (w 0x25640308ba30086 0x15c4a68549124a 0x215443a800900b6 0x2601f80031212) (w 0x1a045d185010805 0x4340eb81b30cfa 0x57c36f81970342 0x24240f680090242)) (q (w 0xfc2a488750006 0x1c9443982848013 0x1c1c50687c51312 0x2461740438e06) (w 0x2601f80031212 0xfe3928789047d 0x159c43a8549034d 0x16e004805782da))) (q (q (w 0x1aec0018b9d10c5 0x852001c00900b6 0x2642cf40098422 0xfc41fc872e80b7) (w 0x2a660a880a80c3 0x52021c2190085 0x1641ce40ab91ca 0x1663b18c6f0d06)) (q (w 0x109a074c0130581 0x4c55941058026 0x486009838c821b 0x28f2084c0130211) (w 0x4c219415f8026 0x69e00983c68343 0xf620d6c013065d 0x4c1ed41bd8026))))))) (q (q (q (q (q (q (w 0x75e00983e28383 0xfb2114c0131bdd 0x4c731423f8026 0xa160098b648483) (w 0x10d2148c0131e91 0x4c6fa42b78026 0xb8e00983488583 0xc8a193c0130aed)) (q (w 0x4c07243238026 0x6ae00981aa81cb 0x1422069c01301a5 0x4c2b8432f8026) (w 0x46e009811a8693 0xa5200ec0130039 0x4c23442958026 0xe2e00985b886ab))) (q (q (w 0x16d21c6c0130b49 0x1640ed40138026 0x63408c85da878f 0x82c49341198322) (w 0x59c1e3418d9e66 0x1ae03587ec8323 0x82e14b8273053d 0x29ea02dc32b00b5)) (q (w 0x23ba118c2310cd6 0x664074427385aa 0x2a5c013804a8657 0x1d3c3aa8a0d0e12) (w 0x20cc0f1827e8097 0x13a466e8f28878f 0x5d21eace9f13fe 0x33740e543d9858e)))) (q (q (q (w 0x16ac6ae84e918f6 0x17e44b88bde87b7 0xe1c7c8820d004e 0x31dc4c4868d067e) (w 0x1084543875c87c7 0x32c19543ed8afa 0xc47028927121e 0x32e29c80cf04ae)) (q (w 0x202c70280e51ca1 0xe9c05f810108ae 0x32c2b2846b15fe 0x23d436f83ed021e) (w 0x18f4208833907c6 0x31dc4b788dd1066 0x20440f68c971f26 0x1c2c36e87890f66))) (q (q (w 0x25f454b88750eae 0x36c3d687a50f52 0x256449285ad0b36 0x255434688551212) (w 0x258449b80031286 0x325a05fc9090d72 0xe1a072ca0112d2 0x21fc1068b0f0096)) (q (w 0x13743fd87010e82 0x1a3419f85f3131a 0x2f4c20e841f0b5a 0x190c0e38c768097) (w 0x1142488811157a 0x229436487e7152e 0x1d04106872f0e6a 0x44c08887e10ff6))))) (q (q (q (q (w 0x2f4c20f841d0096 0xcfc2f9868d0b5a 0x256449288f5185e 0xc4a18855126e) (w 0x9846fe82d88097 0x3e4c53541c7874e 0x5dc380899f01a2 0x121c24481c700fe)) (q (w 0xe9c2bd41c78be6 0x1c2c0bb806500fe 0xce40e385750f5a 0x256449280e51066) (w 0x16b442a89371212 0x71e001894312c2 0x15ec4b380910429 0xb6619c83a704c2))) (q (q (w 0xcae24484910785 0x159423585c90995 0xb6403f8aeb0656 0x44c3f087010f06) (w 0x3940e38833021e 0x25842d688750dbe 0x215449b8959124a 0xc2cd89430be6)) (q (w 0x242405f804b0856 0x115a025c9090d72 0x21d405fc1ed02be 0xcd41d3839b04b2) (w 0x51447a842b0276 0x250c48488550096 0x1e242c041c78006 0x1c043838a0d12fa)))) (q (q (q (w 0x249a16cc6170e06 0x7e051880b003e 0x74c066819f01d1 0x7e00f819b03f2) (w 0xce40f986df0196 0xaec1e3863d10ea 0x185c35c89610b5a 0x24dc4aa848f038e)) (q (w 0x51447a842b0276 0x24244a188550096 0x10c2066c0030b36 0xce40d68199121e) (w 0x31220cfc1ed0856 0x32a0e3c53103c6 0x7b4215801f0c92 0x190a00fc19f0dbe))) (q (q (w 0x2aec3ef82d31cf6 0x1ecc0878e9d133e 0x13464b81c7129a 0x24944b0868d0b5a) (w 0x1fc001894312b2 0x7c41986b910aa 0x3342f983c110ea 0x50c09d89370b36)) (q (w 0x12c0a288f50856 0x2424001894310aa 0x78c0b48f36803f 0x2494279850705a2) (w 0x250c42a88f512b2 0x290c4f9404b8006 0x51479b817507f2 0x1365e9841d083e)))))) (q (q (q (q (q (w 0x20cc2a0821111cd 0x2564492804d03c6 0x250c35c8961066a 0x33647a88550006) (w 0x1b343aa8a971f11 0x1d04106873317be 0x44c08885150ff6 0x107c2d6868d067e)) (q (w 0x19620b4cbd3083a 0x15040e18e8d0a06 0x3340f1883310fa 0x10740b4804b009a) (w 0x1ae44b08bd3083e 0xc4a18959124a 0xcd44aa885511ea 0x7c43a81ed002e))) (q (q (w 0x16ec4a6404b9212 0x51400f80170096 0xc4a1885511ea 0x1504473404b92aa) (w 0x78c4198b57019b 0x2494673804d07d6 0xc4a1887512b2 0x37aa0e1c8f510aa)) (q (w 0x3a340af41c783c6 0xb4443e85410e96 0x44436681c71066 0x83439981c3021e) (w 0x1fec3808741004e 0x2f4c20f841d1dfa 0xcd435c89610d1a 0x51419f8959124a)))) (q (q (q (w 0x215447a887503da 0x149a013c0031286 0x2b44312883307d6 0x3bf420887010e82) (w 0xd4c35c896117a6 0x5c0f6894d004e 0x23d40a2833f10ea 0x12c001894310aa)) (q (w 0xac2013c01f1212 0x2fc10a82590132 0xcd421588750dbe 0x7c48485a3074e) (w 0x18fc274404b804e 0x395c4ba885b12a6 0x16b410c81e300f2 0x33606688328387))) (q (q (w 0x290c1f8830b13e5 0x78c7398e891816 0x180c1e941d380f2 0xa0438f8729133e) (w 0x44c0e183f1048e 0x78c03c8c0903a6 0x1a3410e85ad0432 0x239a0e1c5cf0c2a)) (q (w 0x70c41985410672 0x21d436f86b912c2 0x25644928017129a 0xdf400f890910aa) (w 0xc4a18955004e 0x264702404b8096 0xcd41d383c10af6 0x267c02740998856))))) (q (q (q (q (w 0x2d44380867512fa 0x13e0f180791ce6 0x19243258e8f01d1 0x30f40cc85030cd2) (w 0x5c3a581b50376 0x99c4c7842883a7 0x7e6229815f0c96 0x2564027810f03a5)) (q (w 0x253404c81ed0be6 0x258443a81f9002e 0xc4a188550d72 0x9c025801f0972) (w 0x21d436f80cd1212 0x3772027c027003e 0x182409d81e300f2 0x67c41981991af2))) (q (q (w 0x13c19c81ad0cc2 0x16b443a842b03f2 0x250c42a86b912c2 0x9c02580990006) (w 0x3d7a00fc909003e 0x25f44488f89132e 0x1c0c3808a0d0f8a 0x3447c984ea804f)) (q (w 0x12e3808a43133e 0x337403a82c706c9 0x3a7c27483d512a6 0x79434685ad08ee) (w 0x27fc274404f87ea 0x51403aca3f19ba 0x2584584833f0c0e 0x250c49b81e5009e)))) (q (q (q (w 0x7c49289590006 0x2664aa887510aa 0x62066c1e507b1 0xbb4241812f1c0a) (w 0x2aec405864d1676 0x6636f843b1612 0x4be03285e91e55 0x43c4a685a90031)) (q (w 0x2494066850b12ea 0x250c24781e512b2 0x2584584812f126e 0x21d400f80030b36) (w 0x24941ed419f90aa 0xc49b894312b2 0x17b20fcc855003e 0x250c4ac8925058e))) (q (q (w 0x21540f28003126e 0x62123c01f10ea 0x17a200ccabb1c2a 0x253430983c7085e) (w 0x7e4123810f0032 0x1b7c0cf8143027e 0x2584584809911ea 0x25644928875009e)) (q (w 0x123c42a801f0b36 0x24dc001894312aa 0x90416187f88033 0xf54354813b0f66) (w 0x106c20a88f504c2 0x24947d685ad016a 0x21540f2893712b2 0x7c001894307ea))))))))) (q (q (q (q (q (q (q (q (w 0x32d43ac8dc48133 0x256449288f5028a 0x21540f280031286 0x29bc305419f803e) (w 0xb0c0cf82610876 0x16ac194833b01d2 0x191c00189430b52 0x23d40a283d4848f)) (q (w 0x24dc4a18959124a 0xc00f83f503ca 0x19e45cc42b190aa 0x3034305898f00be) (w 0x91c15882610876 0xc04c89610c8e 0x79449540198032 0x4fc0fc409980fe))) (q (q (w 0x185c24780990286 0x215400f80031286 0x72a0fcc9370032 0x14640fc8e9f0786) (w 0x256449289550c2e 0x1fc0f280031286 0x7c42a89370032 0x51418787a683f3)) (q (w 0x21540f288f5033e 0x250c2d5801f07ea 0x33d4572419f8006 0x229c36f80e9124e) (w 0x351c19d835b033e 0x16b44b086471eda 0x25340fc85d30b52 0xfd44ac81e50392)))) (q (q (q (w 0x1fc43a89430b36 0x7c00189370032 0x8520cfc92510aa 0x10444cc8e051e0e) (w 0x215400f86df016a 0xbb624182ec858f 0x10ec4938b990266 0xb1c4b08dbb1eda)) (q (w 0xd3c0cf82b10dbe 0x7940e4894d0882 0x250c2cd83f512b2 0x24dc00c887503f2) (w 0x249442a801f0006 0x44410681948033 0x103c1748a0d1312 0x1064622809f0e9e))) (q (q (w 0xfd419f81451efe 0x984120409f8d1a 0x67e1fa85fa832b 0x72600185ad1285) (w 0xc9a0fcc06f1c3d 0x20cc0f588e7159e 0x4ec0a1813f03f2 0x1b7c0cf817b02ea)) (q (w 0x25644928f3711ea 0x16ac0f283f50b52 0x215400f8b09187a 0x250c43a81c912c2) (w 0x17f20bac0190006 0x191464988730bb2 0x1f944a98d51055a 0x13a472b830d1b8a))))) (q (q (q (q (w 0x26542268c350eb2 0x26244be8a1b0eda 0x1c0c3808709141a 0x7e62e781e507ea) (w 0x25540fc8e4302f1 0x256449282d1048e 0x258458485ab03ca 0x5c4a689430392)) (q (w 0x640018875003e 0x21540ba81110226 0x21cc7a0844c8483 0x1c0c3848a0d0eda) (w 0x104274424787ea 0x90410c82470563 0x16ac0f28959124a 0x7c00b894d1286))) (q (q (w 0x90600c88550006 0xf0a123c0670785 0x90412382d100d2 0x24942d58b0902ea) (w 0x21d442a894312b2 0x7244b080030032 0x150419b88e680d3 0xe046ca875282eb)) (q (w 0x267c3dd880718ee 0x143a087490dba 0x2d4346841b082a 0x50c4ac892512c2) (w 0xfd403481e51e52 0x5c4a680031286 0x1600c8855003e 0x31240bd852f033d)))) (q (q (q (w 0x81c22641c983ca 0x28343b687bf1b5e 0xfd438187090e16 0x395c552420783ca) (w 0x15f433a86e30eca 0x50c103813f06ba 0x81e1fa81e51e52 0x1eec3b380d90b95)) (q (w 0x255206cc749141a 0x3646d7806f040e 0xb4449289590392 0x79443a80051612) (w 0x1a41fa80031286 0x6442a8017129a 0x9846a74207803e 0x3641ae8207067a))) (q (q (w 0x256449282d10392 0x4ec79b88f50032 0x3ca443a80051612 0x7c1fa806903ca) (w 0x36642a80031286 0x20cc1a8832711cd 0x3641a781031392 0x1b7c0028b09187a)) (q (w 0x3cdc79488f50276 0x1104001894303ca 0x21d4034801910aa 0x26c2002c01f07ea) (w 0xc4c3b38033141a 0x1b24366872f0a52 0xf0a019c3f500de 0x5e44ba8a430932)))))) (q (q (q (q (q (w 0x1b343b2852880df 0x12c13081c70d52 0x7944ac892512aa 0x91a06ccfad11ea) (w 0x1bc081cab90a5e 0x256449280d91cae 0x25841fa81110226 0x7c0f280031286)) (q (w 0x1be42a800500d2 0x1b342748fdd0a51 0x20cc037814312a6 0x44c4ac892502ea) (w 0x1b7c00c81e50222 0x3eb447a887507ea 0xc4a1801f12c2 0x36ca037c855000a))) (q (q (w 0x308c4f986cd1486 0x106c20a806f1376 0x24940f2868d016a 0x44c034801f12b2) (w 0x1400b894d0222 0x250c4b0801910aa 0x323c4aa406f8006 0x11cc243849513da)) (q (w 0x141c297880b1572 0x361c13088f481b3 0x121c0288955181a 0x25d466e870103f2) (w 0x36412384e902f2 0x44c0878959124a 0x79403486a10222 0x5c4a680031286)))) (q (q (q (w 0x2c2400c82d1003e 0x21d40378855000a 0x98402d892680a3 0x21ca02dc263032a) (w 0xb9c39786f90bb2 0x355c4ca844d186a 0x1ecc3b786dd1312 0x14bc2e587bf0f6a)) (q (w 0x16c4aa84e91cae 0x3a7436486df0e2e 0x5140a1895311ea 0x249416880510276) (w 0x1a4088811312b2 0x2534001894303ca 0x7c1fa8019002e 0x21d442a80051612))) (q (q (w 0x2d24568405180de 0xc1c093405b9f6a 0xcfc0dc88d100ca 0x3c475a83dc80d3) (w 0x1b7c47383250662 0x43c0f5806911ea 0x1bc43a8b09187a 0x14410c8441069e)) (q (w 0x640028017129a 0x7941fa80031286 0xf2002c855003e 0x23440dc813b067a) (w 0x20cc18a807900b6 0x1441a78219000a 0x6400b894d0882 0xc4a183f500de))))) (q (q (q (q (w 0x1600f885503ca 0x39ba00cc10312e9 0x383200fca590a42 0x7c44d68193025a) (w 0x1460808e0c807b 0x4547b985f512e1 0xb3437a877506c2 0x316c2748a8b0c5e)) (q (w 0x1a7c4b78c7711ba 0x1b744c487891022 0x1eb43d287a9152e 0x2564492848f01b6) (w 0x16b449b800502da 0xcfc34680031286 0xa7c0af896c80d3 0x14c403489550726))) (q (q (w 0x258449b80511066 0x55447a8e0d0046 0x1ae443a81290312 0x14600281f1066a) (w 0x158c0d9840512ed 0x26c0cb854d16ae 0x4a402880698bb6 0x146002887503e2)) (q (w 0x284037c9b50079 0x144d580510972 0x113c4de40519212 0x26d41b3887481b3) (w 0x178c34f40db800a 0x13aa080c7fb0e82 0x25f406885750a22 0xda420f841d0202)))) (q (q (q (w 0x30bc081c33f0d1a 0x179426b8925025b 0x141d488f5067e 0x57e0018943126e) (w 0x40a0bac00309f9 0x55447a81038db2 0x258443a81290312 0x250c49b8005124a)) (q (w 0x140f886b90006 0x336a0c9c15f02ea 0x2554247861714ca 0x14c40d680bf04ce) (w 0x90c06a88330332 0x10ac36f839b031a 0x40c47a815501ab 0x24944b088750252))) (q (q (w 0x5d40c98065000a 0x24dc001894302be 0x5c4a641038d72 0xdb43a78a0d1e42) (w 0x40c00283a911ea 0x17cc096415f92aa 0x24941d4815f11ea 0x5d400280031286)) (q (w 0x25c70680da825b 0x4b425c800500de 0x364c493406f8206 0xf407b80971c1a) (w 0x1bc028403d83e2 0x176c0c440519212 0x4a4034818880df 0x1a600281f110ea))))))) (q (q (q (q (q (q (w 0x14409d80051356 0x92c11840f79212 0x40e19f848f0c2e 0x25bc07d86911019) (w 0x13a462d89f30e1e 0x185c25e8cda825b 0x57e298807d091e 0x1d6c3f2880d0c85)) (q (w 0x12242b582010eb2 0x1a7c7c8846282eb 0x26244cf83bf08ba 0x1e343c287830dba) (w 0x1a3419f8175099e 0x1e245fe812c8327 0x29543a383110616 0x14c403e81931e42))) (q (q (w 0x216a0c9c5ad02be 0x29ec10b841f09d6 0x192454581251b06 0xcfc4ac89250a0e) (w 0x1a3400189430b5a 0xbfc782412592aa 0x6562e980af0472 0x6540928451003d)) (q (w 0x64c30c894d02ea 0xcfc09d8959124a 0x4a406b868d03e2 0x16b40af895510ea) (w 0xea447a893712c2 0x57e0018943000a 0x1f943a0899f0c85 0x12240ba87591e42)))) (q (q (q (w 0x66c4f24175867e 0x8e410a8f050192 0x4ec00f8125015e 0x16b43468175000a) (w 0x24dc4b0892512b2 0x174c47a80031286 0x36408241b392aa 0x1a7c317850c81b3)) (q (w 0xefc3c488071f22 0x1d043a386dd133e 0x5d40d9894d1e42 0x24dc47a8959124a) (w 0x1a3400189430b5a 0x107408041b992c2 0xcfc25e810317da 0x6e20e3c68d0b5a))) (q (q (w 0x84406c81b31cfa 0x7c409d88750252 0x25840e3815f1066 0x141d488f5126e) (w 0x3dc35c80031286 0x74a06cc90900a2 0x2534012895508a6 0x21d400b81290646)) (q (w 0x140f883a911ea 0x3dc48480d9185e 0x2bc004819481b3 0x494307894d00aa) (w 0x25541be813b0c32 0x16b40e3868d02ea 0x24dc094892512b2 0x2600280031286))))) (q (q (q (q (w 0x64c41982110371 0x7c05f864b0012 0x25541be8959124a 0x4a40c48323038e) (w 0x4ec49b896110ea 0x14001894303e2 0x914283812c8013 0x6ac53d82c31d1e)) (q (w 0x4a40048411020a 0xcfc4ac892510ea 0x140f8868d0b5a 0x1ae4001894312c2) (w 0x123c30b8a768013 0x62403280d4803f 0x16b443a81f70252 0x242400488f512c2))) (q (q (w 0x4ec07b80d9126e 0xc4a1800500a2 0x2be30b8a648013 0x2648486b90011) (w 0x14409d80db1211 0x2600484b901b2 0x202c05c8e0d0691 0x316c28385c31d1e)) (q (w 0x25844ac89250822 0xb426540518376 0x85c1af84890a5a 0x1b7452389f300ee) (w 0x204c4078245051e 0xda44b78a7b028e 0x16b44ac892500a2 0xfe41f8868d067e)))) (q (q (q (w 0x1443a81290e96 0x250c4b0893707d6 0x1d4478b40518006 0x4141a440bf9f26) (w 0x1460f8805081ab 0x144d583a911ea 0x1a206cc0091212 0x115c43a81291c96)) (q (w 0x242419a800503e2 0x1a606c800907d6 0x2448480510009 0x11b40d6405180d2) (w 0x5541cd84570672 0x21d4034c1f70856 0x1406c805111ea 0x1ae400483eb1212))) (q (q (w 0x90c53d40519212 0x284182829d0822 0x1441f589ab066a 0x14484800910ea) (w 0x1a3400189430b5a 0x310c1b640d9867e 0x90c5bb40db913a 0x25543218e751026)) (q (w 0x3de283833f01b6 0x39fc0cb8451121d 0x202c07b813b0316 0x9dc01e894d0e96) (w 0x7dc2ca80170252 0xfac4848961000a 0x1a342d6887500a2 0x36405f87350fce)))))) (q (q (q (q (q (w 0xfe4001894312c2 0xf600483f112b2 0xf447a83a900d1 0x2424004887507d6) (w 0x8d2004ce0f000a 0x9aa01ec1e7154e 0x140b6833f07ea 0xc4a189610012)) (q (w 0x7a436f806e80a3 0x1a609483ad02aa 0x21d4002805111ea 0x1f4298801e80df) (w 0x8d44e58408803f 0x3de0478ea881b3 0xf741988d1f0151 0x2a600281291ca2))) (q (q (w 0x2a2092c4371ed5 0x2792054c0090882 0x8a407480c90332 0x2a405680b1124e) (w 0x55436f80f7024a 0x1406c8833102e 0x14447a89610b5a 0x1bc0018943126e)) (q (w 0x7a037c8750012 0xfd4037401f83ce 0x39fc0c5406f8012 0x12e44da86df0252) (w 0x1443a81e902aa 0x1bc02888f5025b 0x35540be844c80a3 0x29fc6fc406f87ea)))) (q (q (q (w 0xac6c181150a8a 0x25f450680bd098a 0x1bc3b287671306 0x35743ac86ef0e32) (w 0x17a2015c5ab07ea 0x5847b7406f8136 0x25f405e84c51b22 0x172c3df87b30dba)) (q (w 0xbf403788330056 0x5b44ac89251612 0x21d449b8051000a 0x24001894307ea) (w 0x1314270808a8057 0x28345d3845d017a 0x34243b287671306 0x1d62045c3f5067e))) (q (q (w 0xac04589250b56 0x140b6800911ea 0x26e4ac80031286 0x4ec05987230319) (w 0x7a428389ff1016 0x36441987590252 0x2494584808b0136 0x24dc002816d12b2)) (q (w 0x21d4015827507ea 0x23d400180511286 0x1ba015c0090882 0x144002806f9612) (w 0xac0f3883310ea 0xb6c0c6408b8012 0x2b4054409b8252 0x20cc0ef8005011e))))) (q (q (q (q (w 0x23e43a800903ce 0x26c0cb8d5b1c29 0x3ccc0478e0d124e 0x21d402880050252) (w 0xac0f3883303be 0x24220808b04ea 0x1443a80690057 0x1bac06180de80d3)) (q (w 0x10242d4876b03b6 0x1f4298831501b2 0x3dc05980a88117 0x1b7c045883303de) (w 0x140f4843b02aa 0x21d401583f5126e 0x1a6004806900a2 0x2cc0d8808f0919))) (q (q (w 0x14421d81ef0a7e 0x79c41988750056 0xae002800900d2 0x383404b847b09c9) (w 0x7a458484e7187a 0x2422088750252 0x14015859500a2 0x14096802a800b)) (q (w 0x185c247812a800b 0xae10b80728013 0x52028c2931095 0x53c08c40698a6e) (w 0x7a45bf407383d2 0x25e0b18214811f 0xcfc0a280750779 0x28fc08883da80eb)))) (q (q (q (w 0x7941fa833f1e6e 0x191420087408137 0x1b243ef8df104a2 0xcfc6ae8a8713e6) (w 0x3f4427440a98b9e 0x1c0c3da87cf0082 0x2f61e280728167 0x4427824f0b2e)) (q (w 0x2f609480bc8187 0x210206cc3c501f9 0x1e8c3fd40df85de 0x290207bc61f1b5a) (w 0x255a07ec0050006 0x78404f411993c6 0x21aa04fc145013a 0x16bc23b412b8006))) (q (q (w 0x67c56d8232825b 0xdcc1fa8759029a 0x53634681e5025a 0x14a43b48a4708e1) (w 0x39442f4414f8a62 0x7ac0aac091015a 0x1143e0814f1056 0x2a2c3b98cdd18f6)) (q (w 0xc5c3ac873109d2 0x4b409586df07ea 0x44c087868d03ca 0xebc496814d0222) (w 0x24f407e837311d6 0x244449f80050002 0xdcc47585690006 0x3f4002893f1222)))))))) (q (q (q (q (q (w 0x140018a370006 0xaac00b892c8257 0x24f449f89111276 0xc002812b0002) (w 0x1fc110414d81fa 0xfd449f8911125a 0x185410c82dd03ca 0x2eac29180f2829f)) (q (w 0xc1c2a0859d03d6 0x1d9c204844d1056 0x1b7c0a78593054e 0x23ac0a6861510d6) (w 0x4ac000893d05ba 0xc00281e507ea 0xc0028a3701fa 0x34418088a881e7))) (q (q (w 0xf8a068c5ad12fa 0x1c043a087571022 0x3443d687a5152e 0x16b45f6814510a6) (w 0xbe407840fd8d1a 0x49619b829f024a 0x494048c0910271 0x4ae0aa8214824b)) (q (w 0x208c6e5812502c6 0x49209cc8630dbe 0x4e46e58133012e 0x4e643186df1046) (w 0x104418d8ecb045d 0x267c6cd8c131202 0x29dc3d9813b0c26 0x78c2988c971572)))) (q (q (q (w 0x240c24785ad00f6 0xebc09c83af0002 0xc24780fd11c6 0x4481890511f2) (w 0x4e6079890b000a 0x8340bb84bb0dc9 0x1fec380874103c6 0x34420e804d0932)) (q (w 0x2f4c0b480fd17da 0x2404471833f028a 0x4e447e80170ad2 0x240c482890b0d1a) (w 0x435a86bb11f2 0x1d2026c0f3000a 0x2574247809b03ca 0xca03ac00712ae))) (q (q (w 0x60c6ae40339326 0x7944ca8769168e 0x73c28c409b87ea 0x1de4274852d07be) (w 0x3f60898cdd02e2 0x44a8809f11dd 0x27e00280f3009a 0x72a04ec1450139)) (q (w 0x2d420a841b0066 0x141c27d40338b5a 0x43c66e855f09d2 0x11400888210066) (w 0x22e42a7821514c2 0x23a42c9801719e6 0x274478804f10c2 0x13400280f3000e))))) (q (q (q (q (w 0x4602681e5013e 0x1e7c55c80190a65 0x395c2838a870152 0x27ac169894f002a) (w 0x4442c98017082e 0x474689810f0226 0x1d40f280cd1272 0x25741fa833f028a)) (q (w 0x1c00888f712ae 0x1435a804d0002 0x8c18d401181e6 0x8cc1cb86cd0cfa) (w 0xf5409d813f0033 0x16b405a8e9f0822 0xebc000891912a2 0x3c0c74b403387ea))) (q (q (w 0x1d04161897d133e 0xd4412c835d01d2 0x4ec1cb839b067a 0xa8203ac5ad12e6) (w 0x20442268c930592 0x2a5c07b876f1312 0x39426387ad0f4a 0x110455c857512ea)) (q (w 0x1054247868d07ea 0xa7a04ec5ad016a 0xd540748227006e 0xd4412c831b0ac6) (w 0xe5c1cd867d0d06 0x1d4087809d0276 0xebc2d680b50822 0xcc247868d07ea)))) (q (q (q (w 0x3cc002804d0022 0x42b489308067 0x113446e82a8806f 0x1eb454b876f1022) (w 0x44472b8ab90aea 0xfd434680cd0226 0x1d62d680b5082a 0x6204ec90d1266)) (q (w 0x27409d813f0286 0xebc2b48933121a 0x140088033006e 0x1342d680b50822) (w 0x8c10a401981e6 0x1340f280188047 0x253c0fc8a008033 0xc6c2c88ae5106a))) (q (w 0xebc1cb8ecb0cfa 0x44c0f289ff0016 0x44ab80cd0222 0x15a449c809b0822) (w 0x64494895d0022 0x3cc02680050d6a 0x67 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,1761333),(2,2031669),(3,1491011),(4,255041945181172799619887079432),(5,17047003262),(6,136903760986184),(7,1000352270494106844472881258528),(8,100059115225113),(9,9408870920112965058600),(10,14631420108),(11,1876169),(12,69822545461273),(13,15369609380),(14,9408623190248964653096),(15,31133308234815862762446865),(16,136901613223976),(17,9798991877),(18,38387195256940211869229097),(19,382494496278336692717694206057682636554258),(20,59156649663194098976360092661241380869),(21,2213848002167532888069),(24,7674638256168252850309),(25,5534451093217208377366),(29,8449401510561984184360),(30,3468316684368482893841),(31,70620065061555931141512658512138018824),(32,1012719580152844824450391343129),(33,5699619573350245730290220058935304),(35,1121499673590276148),(36,262469584900340222257155743761),(37,84931724760337416926265366),(38,35187929186329),(39,2576128494085140561804167282597913),(40,14362001432),(43,16644759705),(44,4665503919204469264050269549879337),(45,2398346968101550211089),(46,4645221509601186605065140856848424),(47,896320791733747847),(48,1783483730649063470),(49,2576121063724821755389052287680544),(52,981899631423725713),(53,67103352950409253484527640),(55,1148504226911100968),(57,65288783368158364618367016),(58,172881056756084502080768001897456086491158),(64,55616380669045303128768657),(66,79723788034088),(68,84121834545192),(69,3854054010843800455188264989753361),(70,110510113611816),(71,9187451426842720018580),(72,80274080735272),(74,84121834528808),(75,100615448576132),(76,257520242853114867094307151894),(80,110511187370024),(81,981903479848280197),(83,7379382251952721133609),(85,972895730838110358),(87,124825391327875845083963430),(89,69122005971279789147827247099773452313),(90,4685896368825488023577),(93,936861435589664925),(94,9187451412548799602728),(95,4685864838129934262313),(96,108313439338637),(97,9187185669927503986712),(98,12953264180),(99,1216014784571498502),(101,41210895595382668150459099492113334417),(102,2150190459931741692874066581700628),(104,124826276812123778580684822),(105,7674714834405355135121),(106,67102504206531478458384516),(108,16711360552),(109,255046175609803645685705547798),(111,819710112595099672),(113,16711360564),(114,423378498825142289),(115,118759604920372),(116,12483674284),(117,631418639230039630327430914100),(118,89464311009554755215458329),(120,828762948428464278),(121,5771796505),(122,7674624743720103247912),(125,18924920855),(126,1182079706314129696541921400034355592200101894),(127,127008962437172),(128,1020099466822522119470654537769),(129,2576121063724821755387402550419497),(130,12953575596),(131,103915459944500),(132,106115557081140),(133,58035486826498555875852340),(134,140204578291884),(139,423378498825125905),(140,628943060570866151695617171481),(141,1031410636598706216),(142,292766415063351318),(143,100609676443681),(144,103915527053364),(145,10000425012),(146,5152261933281678361702591934636072),(147,8043717261627418091656),(149,48362825728837330718998568),(150,4686022490506916339744),(151,74961444497329386017726473),(152,6936777500419930759220),(154,1130498624762978356),(155,10000310324),(158,140202162569366),(165,262466864817196528852743110662),(168,8449478081654073696308),(169,10268893316),(171,4685766516931493743840799515664409),(172,75263602088707107264299143),(174,7010483408622471749767),(181,100615448461398),(185,95118829191208),(191,10537312308),(194,1117019716550607063),(200,569519521387264314459261501481),(208,140200551833772),(209,136901614051380),(210,846777896962129972),(211,828760199649271860),(212,59488125375526724659727941389310025767),(215,1148554259388358860),(219,8449410521610939695156),(222,1148515222295814196),(223,828760198978109492),(224,945866436022157364),(225,172881056756119168935339766560417370021905),(226,631424986422453832832372605068),(229,2150190459931741692874066581684232),(230,828757449729155124),(232,77078282130749906077515828),(233,614088082368069252313752248468),(235,109411407282228),(236,100616321048628),(238,136903694426164),(254,548888),(255,106115556941876),(257,1121500773101920308),(258,846777896961998900),(260,83572547919905),(261,69520023849412203543560232),(262,14020912671778255814701),(265,31434469589394465681899525),(266,9798992004),(270,4501473983878291431469),(271,1121500773102043188),(273,402911604426740729721984663035303086448661),(274,136901614297140),(276,12819292332),(277,90718635196456),(278,125905154768936),(281,8194549097123622713822681160474664),(282,1585318750780399633),(283,125905155432500),(285,1026915284113858601),(286,1026915284114505769),(287,1148513574035103796),(292,7084252355671164903449),(295,126453837250584),(297,7261830578286269596025549368918022),(298,8191223667918795579534),(299,7674624745370176069774),(300,100617059360808),(301,96218475716648),(302,127005338427432),(303,100616522227752),(305,1148544912062472232),(308,127008761045127),(310,9408879935012694573097),(311,846774597487591476),(312,1035923583015108649),(313,69519949814697239953973289),(316,7563957790077264994440),(317,8782545832198088765692615363829798),(319,614078711089660067080042709017),(322,8191178622027387027601),(323,846777896022474804),(324,101716034101288),(325,91820295004200),(326,13245230663270069223432),(328,110511657263252),(329,14362550358),(330,472950223541218124266982146088),(331,828759099600830504),(332,9150449853405433364521),(333,110513871790215),(335,828759099466383400),(337,16845930644),(338,14019975898867379429429),(339,126038486156694824600117289),(342,38085074311363111413989420),(344,5679337158607810785283907430645785),(346,106115287646248),(347,17114325164),(349,4685968447862754435145),(350,115462211051653),(351,125909048418501),(352,12819341489),(359,89767428043307229095829545),(361,14698610836),(362,4685932397622037225513),(364,46691283542407218172422709701509455897),(366,4685936901221664596009),(367,824242854515867700),(369,9408970011955728621740),(370,828757448319205416),(374,1130529415048102021),(376,210015244501039),(378,828753601908244520),(379,14362132566),(382,74961444303672405769396264),(385,101717107744820),(388,12013690932),(396,32038895664264827462058000),(398,97318524297256),(399,11879702568),(400,869295894159401012),(401,106114751635604),(403,12483698833),(404,1148544913472086056),(406,12282388532),(407,77076695566629534834950196),(409,8523301065852458090536),(410,12953460776),(411,11879456808),(413,140203706269883),(419,4501446954581060010003),(421,12550823988),(422,103916399468596),(426,12483698728),(427,8377363106487111451337596804186152),(428,950360687451996212),(429,127008761323727),(436,4685896380920115945494),(437,26297051490962197321007112),(439,314473646274736963220765335593),(440,127008962699471),(442,1031448572635545640),(443,846777897297674292),(444,1121499673590530100),(445,828762946817654836),(450,4685972950910142783549),(453,56221839806623085169639464),(454,56221839806624734437081128),(455,1121496923536261172),(456,226507583488060),(457,1040432680737505320),(463,106115288719412),(464,101717106917416),(465,140200014716980),(466,828760199582089268),(469,828762948495392820),(471,136901614297128),(472,1022418281489924148),(473,118208037281844),(474,869298094457782324),(475,68916520251368111275745332),(476,101715093651496),(477,14496718900),(482,136901614051368),(484,8449437548707335872564),(485,136904633532480),(486,8449437548705657290792),(487,864775247806136384),(488,1121496923536334900),(490,17614177706076510740099892251730321430),(491,1148544910853832744),(493,144296839311967975279410287457618765168646),(496,65288783381669163299807284),(498,1031424930250530868),(499,4649056940367882600514),(500,9408839381174766108724),(505,846777895552704564),(509,16710942784),(510,1031427681042202664),(511,77078171616918100075774004),(515,125906430500916),(516,1441187618913329169),(529,876646),(530,136903627317300),(543,945901042652830840809549480001),(545,255046176679795873351960272937),(546,118760410341428),(547,869295894293446696),(549,119860794851473),(554,707147614802567220),(556,876608),(558,1387138925357015081),(559,59243416400315122732539956),(561,490947338857463852),(567,178125716103177),(570,125909249400884),(571,38387896242240905395380256),(572,39553304301884672546131437626621137573016617820178),(574,1031425481684066356),(575,689131016531509288),(578,38387896246749454301323311),(587,1121501872680075288),(589,15369576601),(590,136903694671924),(592,8449586170244556423220),(593,255037713018322819097787834388),(594,127008962355252),(595,1148554258851373191),(598,9408879935013968576552),(600,118761349947444),(603,69521204585161854402232454),(606,124825391327875845084078121),(608,11363433067675876794373),(610,1387141674270367780),(617,1017933926738911284),(618,842263300809064500),(620,1842030526073380910),(628,224307486244930),(634,89464532510094128935411720),(636,118760746287239),(639,490947340199804972),(641,15906668685),(642,38386604799000266578010134),(645,20937430271891785886033951411335774216),(647,108211847831768195333218336),(649,125907236134964),(651,1148548762098589886),(652,3837314623934776475656),(653,14094753694018206924847),(658,5172554243986944112202939708252212),(679,110510717607976),(680,9187509991781562523700),(682,828752501121548328),(683,1585314902892085265),(684,127008962027560),(686,31133566489222998286213145),(688,1031443076353261701),(692,136902688038952),(700,77078245444445487419154622),(703,1000349247404609903721594560550),(709,14429659188),(712,828752501121523752),(716,1720444883556638767),(718,7969898749689089630351),(723,1031444175865364628),(728,127008761045032),(729,1144032512986611838),(733,31133566345106709893292054),(746,15436906723),(750,7637807833260030664854),(754,31133049917338539434254358),(755,8781681617762845589669),(756,981871040161447976),(759,69219341984059482428383380),(763,124825465155388385798840342),(767,614083246627699107679181209625),(769,15938558894019246153760),(785,105565801275548),(786,11363649245956354228265),(787,2576123542324171682469133957726216),(802,1648386740299874350),(827,1927607717301207090),(840,15385156547615750807578),(868,1787965337157812228),(870,1823994134176776196),(875,137454121574547),(877,38387195193896964582727721),(878,3547445),(879,12282208403),(884,3350799),(885,3481873),(900,3514649),(901,3547417),(903,3350811),(910,3350823),(914,3481897),(916,3547433),(918,886461786031288140784654999584),(922,1842030525603495980),(927,220459195547714),(933,986391683225854100),(939,3547447),(940,222658218803266),(951,3547457),(954,3252549),(957,108202698242201286787850313),(958,1040453574143393927),(963,16711606425),(964,3481929),(968,16711868600),(974,6789122479188066500624),(979,19647258394216945212899336),(981,188574767759422),(983,7674638264415596716168),(989,3514721),(994,3416421),(1000,3449191),(1001,3481959),(1020,7139670652186166772695722598170656),(1022,115758705980227952252215369),(1025,3948071661664790290473),(1029,136354073264332),(1035,10805780496),(1043,1116993323170717828),(1065,12618144951403463237657),(1086,1117003217700716560),(1104,1026867997530464281),(1125,6003850754158260474279089427070982),(1134,1720444884832018511),(1139,74961075566961964667256977),(1145,99139259480959275338375193),(1166,136903694672025),(1167,89464348029149190027550728),(1168,8782540868951955669640180626825224),(1169,1040435979809603719),(1171,136349240836228),(1193,15089828501747556081668),(1203,869295895434543239),(1207,210015244501054),(1210,28412966809682178847457288),(1212,13134536697924534214661),(1214,3383639),(1215,2810185),(1217,3383607),(1220,3416445),(1229,855785096552194183),(1230,17114521753),(1231,3383679),(1232,106115154288692),(1234,32038895686787773938122796),(1239,13208364209916567396422),(1241,119309897105472),(1243,14563213336),(1245,4501460453284643151904),(1249,2109625644049759195789689912344598),(1256,101709120864280),(1268,10268876852),(1269,118761014763668),(1270,15235317908),(1272,136349710721076),(1273,3911061060685136248876),(1280,1261048029516054545),(1281,1540300897388216390),(1293,3383655),(1296,32039744327098153046163460),(1298,4685864843627626668054),(1306,1117010917370028164),(1312,136903559659584),(1316,4685972950910142726188),(1317,136899399237656),(1318,1121498015665127448),(1324,76774685648313290471948430),(1331,3449175),(1335,1148548762098712766),(1336,84627464014936624557260806),(1348,210019539738718),(1349,217710416478274),(1355,3514711),(1370,4501491978483175751712),(1372,3468379743010139930646),(1373,125908578574484),(1376,3514697),(1384,1261030437330010129),(1388,136901412503606),(1394,125909249327237),(1395,4685864843627626569745),(1397,10330505466592283009046),(1399,136901411995702),(1402,139654687866944),(1403,136902083592256),(1406,15385071003414905258044),(1407,99135717629532080812924953),(1412,17114554525),(1417,10957834409676634619940),(1418,16644571263),(1424,15237582613718174720038),(1425,11437445232199360462895),(1432,18740379517029239962648584),(1434,257506036793998641153001570312),(1437,1148555359906676919),(1446,4685864843627626668057),(1449,3911061060685606133806),(1451,103364831715475),(1455,16711753912),(1456,12101532526851450544145),(1462,972891882211819529),(1466,115762653687042517727109144),(1468,3854113441943198152676959230550089),(1477,1396149973036507155),(1479,589329277375936477927898816520),(1481,38387896201692564689485856),(1484,77078245336349749439611014),(1485,108202698242201285109932073),(1489,136354408882380),(1493,62871559003799854209179781),(1501,136353871487108),(1504,2576128491364725394752176445030432),(1505,14496981140),(1509,1148555359436914878),(1513,572004985593061401),(1517,13208337187768711176199),(1523,968378385771675814),(1524,210015244607582),(1525,1720444882952659003),(1528,14430011540),(1529,99135754491495030974652441),(1535,2435204417556077133828),(1536,108312969494662),(1537,257513593465923043311625748505),(1539,7748194937404919147528264075296812),(1540,3209972179399069605907),(1542,140203236311206),(1551,127008761110703),(1553,14905541226988472623148),(1555,19647332235236435579535368),(1556,1148536114761842854),(1559,16644579454),(1561,99135754586070623149301765),(1566,136354073288905),(1574,1824027675187732546),(1575,1783495278541398082),(1581,38387305833825161768788012),(1586,7969930299079226695813),(1588,14563328024),(1589,972888033719361671),(1591,999917328870719671),(1595,210015244632158),(1596,7564011834922329342097),(1597,14647043593583743614985),(1601,886403153092134328227299139650),(1603,1148547662855405744),(1609,1711434935858372661),(1616,4685936913316963606553),(1622,7969822190145161560199),(1634,118761685827734),(1640,38387232159456451411697686),(1641,12654934865557425012774),(1657,118760745967749),(1660,1148544913740783817),(1661,3911061060682451566596),(1665,13134550210372281212969),(1667,972895731106570390),(1674,1441187619047546897),(1676,1720444882952658999),(1677,136904097587335),(1688,1035942826683719814),(1693,14496727187),(1696,11437553318590417354774),(1699,9408879935014238273736),(1703,1148518522240155798),(1716,1441187617906565137),(1723,31133566520765789206003734),(1729,14647106643980540108804),(1730,38387195256937462955900969),(1741,124826276812127629019258942),(1749,16710983744),(1750,208920095055925),(1752,7121271975400583823510),(1753,10330568516987066195975),(1754,11363487112520941248532),(1757,140203236565190),(1769,7969822190145161560087),(1773,3984960646211910934569),(1776,59243416400319521383055493),(1798,136349710737540),(1799,17114792000),(1800,31435871731111196889497625),(1803,1116984526607818884),(1805,136902620020800),(1808,136899398729752),(1811,136904633729126),(1812,31133308234819711992594454),(1815,140204511453359),(1825,32039744304573555088220164),(1830,1040432131183337622),(1832,986376289861664908),(1843,6493961058811382956168),(1849,1261030437329993745),(1871,3468379739159299039239),(1881,93393320049403090404974596),(1892,65288783381669163501125686),(1894,1144014920800567422),(1907,8191286718314249896081),(1909,10330568524684251570193),(1914,11806208975237906898961),(1921,188025011888195),(1922,125908712800453),(1924,188022797295683),(1929,564563529583925776382690467982),(1936,11363649245956488470569),(1948,31435871731111196889522201),(1949,3800421132487614603289),(1954,11806208971389616332832),(1970,14130777953351474946080),(1974,140203236565127),(1975,166646381761675270),(1978,54500498020121292688243721946276610114),(1981,2109531543377772571254735434293256),(1985,855784546461073543),(1986,119860794826885),(1989,1159778962943713540300515006177826659310501913),(2003,1148544913740849359),(2005,3837386685925652897799),(2006,572004985794387993),(2010,11806208974137992618001),(2030,1445725305213411360)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2731185 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x253c572848313d9 0x164441a807b0a16 0x334087800b03ca 0xca01bc92912ba) (w 0x15a449c80371d9a 0xebc00c800112ae 0x1402686b50022 0x257449483d501e6)) (q (w 0x442b4893907ea 0x1ad400c804d03ca 0x20d2019c0f3000a 0x72c08b80650aaa) (w 0x3f4005895d1252 0xcc09f814307b6 0x7942b48939091e 0x64494895712ba))) (q (q (w 0x13435a8011075e 0x4607980050002 0x2fca00cc3fb0009 0x1d1c019c7890b92) (w 0x1d04260403786ba 0x1844d286c91b36 0xde01b83f107f2 0x1400c8f3b15dd)) (q (w 0x2402026c0f30022 0x238c0a285bb002e 0x13435d88fd1206 0x4407980050002) (w 0x23bc478804e809b 0x140008007169a 0x9ca04dc04d01e6 0x301a04ec0050002)))) (q (q (q (w 0x87440986030836 0x302423c868d016a 0x23b410c86150b9e 0x328447888e9002e) (w 0x3cc00381e50b5a 0x44026809b013a 0x26e0008e26809b 0x2b6204ec04d000a)) (q (w 0x134002809d1e76 0x253a04fc01101e6 0x1ad4054c939002e 0x2d42ae8ad8816b) (w 0x1404f804d01e6 0x3a026c09d0022 0x3e27486cd1fba 0xac1ea8953027e))) (q (q (w 0x7942d68e9f07ea 0x44a889190022 0x6600c80f3000a 0x33cc36680450429) (w 0x26ec43786df1846 0x16b4604802b1726 0x8641fa868d03ca 0x240c2c98017128e)) (q (w 0x254400c86bb1262 0x13400880011232 0x1200cc0f3000a 0x90c669409d8d76) (w 0x19cc33a839d1406 0x190401b409f867a 0xac40b78143027e 0xb6430b82bb0c7e))))) (q (q (q (q (w 0x1ea201bc5ad091e 0x1eaa019c5750066 0x27c50180b58822 0x4ec01b809f8cea) (w 0x16b4247861706fa 0xac4019890511f2 0x241415d82d90c7e 0x1342d6809d11f2)) (q (w 0x3cc24780110c2e 0x25fc57f40338032 0x2fa201bc45b1e06 0x33630f86210ffa) (w 0x185c2d68037009e 0x13d420a8462809f 0x2044649851b12de 0x2a5c3b787291312))) (q (q (w 0x185c2ba87ad0f4a 0x3de34683f5091e 0x3cc008804f0065 0x9c0bc40338032) (w 0x2ca013c2191812 0x70c021404f8f8a 0x194013814314e2 0x177c23584f9096e)) (q (w 0xdf40008003009e 0x8644d988f908b2 0x24042e780110c2a 0x23f42d68019002e) (w 0x1401986bb009a 0x31ac10a402781e6 0x3782021c54118ca 0x85423d80930266)))) (q (q (q (w 0x8ec0218a5902c6 0x15042ce82570452 0x77c0f188230dbe 0x26cc00b8863004e) (w 0x134008800311fa 0x1401986bb0d42 0x50c4a9800e804f 0xfd403a802b027e)) (q (w 0xcc00c801103ca 0x340a007c02701e6 0x1e9448a87c50c2a 0x9e4868f03002e) (w 0x2fa440689891b59 0x442d68027001e 0xcc35d801901e6 0x27457b400f800a))) (q (q (w 0x389a00cc00f000a 0x9e0028001001e 0x79403f809912e9 0x14641fa802b1c86) (w 0x79403f800f12ba 0x123c00886170032 0x12015c0f3004e 0x6a2015c02b0d6a)) (q (w 0x17f4300813b0b52 0x25f450d8aeb1e12 0x10ec3c687830e16 0x116c230892915fe) (w 0x9c30b848f0056 0x13400880f303ca 0x10a013c019001e 0x1b7c4d7802b890e)))))) (q (q (q (q (q (w 0x143c41a87e70c8a 0x1f3c3968fb50082 0x21dc3b387030f6a 0x18542e783f5054e) (w 0x24a449c80a90b26 0x3c013809b0022 0x7940798005009a 0x3e00286b50032)) (q (w 0x3c00080c310dd 0x4a40394011800a 0x210c2cb88630033 0x3c4e880050d76) (w 0xd747b784c4804f 0x5243a08033867e 0x10645128d9b028e 0x3c02885ad07ea))) (q (q (w 0x165c05e40418006 0x14020884110c2 0x36442b4041801e 0x9c00280410087) (w 0x8a020c00f0022 0xd8c1a1811502c6 0xb3410686f10466 0xa944f9873f0eb2)) (q (w 0x1a7c46e851b12de 0x1dbc36e89891022 0x7f43d687a5152e 0x16b400283af07ea) (w 0x1a34001800f00a2 0x77c09282088047 0x4b43ac8232809b 0x15d409d804d00c6)))) (q (q (q (w 0x13634685ad091e 0x8c4c48811087d 0x1b7c02687a5152e 0xebc4288857106e) (w 0x7f41fa80410f0e 0x1440138011000a 0x2182008c003001e 0x1e1c47b40198032)) (q (w 0x3884002402390ae 0x10745244041801e 0x1d0415d845d0206 0x165c48e88e3097a) (w 0x185c0fe80410d76 0x1457a85ad07f6 0x44001800f00a2 0x1d044cf8c068083))) (q (q (w 0x1442d681fd0c4a 0x1361fa8003001e 0x87402683411491 0x1a3400781fd0b9e) (w 0x36d2026c63f0c82 0x13fc364810101f2 0x262434f8a8b054a 0x1eb43d2897d0dba)) (q (w 0x3dc2ba806d00ee 0x1a341fa85ad03fa 0xaec026863f0c82 0xc0078051091e) (w 0x7f40a5404f8c2e 0x1fec152810080c7 0x1514031824d015e 0x1b6c2d681fd1406))))) (q (q (q (q (w 0x18fc320868d07ea 0x14424782bb009a 0x13c30b8003001e 0x4044088bea80c7) (w 0x16b4031897d152e 0xaec320868d07ea 0x185c001800f00a2 0x13c09d809f00c7)) (q (w 0x185c24786db1082 0x14000884f10a2 0x1442d680410022 0x23a036c003001e) (w 0x4139886f049e 0x165c00780410022 0x52a036c00500da 0x280c3d487d317b6))) (q (q (w 0x19cc33a83430c7e 0x33402780630576 0x1b430b848f0db6 0x16b4020801103fa) (w 0x13e001800f00a2 0x1e2425e85c51ee9 0x52401987410e8e 0xcfc22185e5028e)) (q (w 0x123c30b895d03fa 0x144002800112ae 0x13c1fa8003001e 0x13c01180410022) (w 0x1435a800f000a 0x10669d82148023 0x14400285ad0085 0x2132021c003001e)))) (q (q (q (w 0x2102027c849002e 0xca031c8490ad2 0x51c0a488130dba 0x14442b8a251a32) (w 0xce1fa8003001e 0x1401983c50d11 0x3c4db8043004e 0x1e1c00c40278022)) (q (w 0x26dc0138063078a 0x1ad40078011000a 0xb7442b4019800a 0x14000884f1086) (w 0x1c46c14027801e 0xfc4030831901b6 0x18546ed82c90502 0xb3c05f80250432))) (q (q (w 0x2bd41e7824b1b0a 0x1440fe8dab07f6 0x1aec0138003001e 0xb544ab4025800a) (w 0xa2013c0050002 0xa9c75987cb0e42 0x86430a8f2104f6 0x92c16e895d0152)) (q (w 0x14401283f5004e 0x9600789b70006 0x1aec421878711c5 0xa60268c76804f) (w 0x16b430a82a7101a 0x213c4288857009e 0xfd400180510002 0xce002800f004e))))))) (q (q (q (q (q (q (w 0x10e000878711dd 0xa2026c78701bd 0xc00780510b5a 0x203401186151006) (w 0x10c0268615054e 0x9401383f50066 0x3c00889b7000a 0xe00286b50032)) (q (w 0xa5a002c2590729 0x3e1218835066e 0x4667c86510a2d 0x3b9a00cc22917cd) (w 0x14f403440238b7a 0x9e18e87ae804b 0xce414d8bab0429 0x2c2400a402983e6))) (q (q (w 0x150401440118022 0x8a42ee80e88053 0xce067853904ae 0x10e3a58c790029) (w 0x2b4114815d0429 0x1b7c0cd8e510162 0xa144f685ee809b 0x13602685c31e0a)) (q (w 0x38a027c15b05bd 0x165c2a840618006 0xc26940698006 0xdd478280e900db) (w 0x174c25283710b62 0x15340ab40718006 0x3db46dd8559095a 0x21401d40738006)))) (q (q (q (w 0xee001831f04b6 0xbcc06080ef03f5 0x85405382710766 0x64402c805f1a62) (w 0x152424182bf18de 0xcb400c822902ce 0x8434440198006 0x1d62c480598006)) (q (w 0x144a047c1370ac1 0xdec04cc0f10ab6 0x2d7a04dc13b0756 0x103204ec0030042) (w 0xd2c001811b08ea 0xee41d88287037e 0x215204fc22d13d2 0xc2c540a9818a))) (q (q (w 0x2be0018454815b 0x2c619e820f04dd 0x10e00181ff0085 0x2a600180a91629) (w 0x27e00180c5013d 0x20c19782790895 0x14940a980af042a 0x2c240f489e9037a)) (q (w 0x162c02840838006 0xc5400440b38006 0x21d2004c53100fa 0x258400488330106) (w 0x2f600180c51212 0x2fe001823715c9 0x2bc0e881870abd 0x2fc706892703b6))))) (q (q (q (q (w 0x14742908b990cf6 0x36ec7b6826d1a8e 0xdf405e89550ba6 0x258449b80c513d2) (w 0x2cc001849b0ace 0x27e42a80a9013e 0x2ce1848123037d 0x2f600182b50641)) (q (w 0x1122047c003011d 0x267c3b6859916a6 0x1a3409687010e12 0x1a8422086bc8183) (w 0x2e8c12a80a48187 0x10b41c682fb1776 0xa5c203829f0572 0x242415a83350416))) (q (q (w 0x27c0b6837d0186 0x1c4116801b002e 0x17440540718006 0xecc0098b09124e) (w 0x21d40bf84d506aa 0x8b400d81af0a92 0x250c03889610006 0x15cc2a184b08027)) (q (w 0x4bc0bc870112fa 0x166c43a817f05a6 0x5140f2816d0ace 0x1c6247805d8006) (w 0x11042b3807312aa 0x27c0098fad12c2 0x2ca009c017126e 0x385c14b40738006)))) (q (q (q (w 0x1cc19a8407053e 0x2424001822d056a 0x9a410a40138026 0x6d4036819d01d2) (w 0x12940bf81ff0b4e 0xc1b885d3017e 0x29600188ca80db 0x260c5908c4d0afd)) (q (w 0x2cc40bd82230e3e 0x92c30b86270182 0x79403f837d000e 0x1612059c0030832) (w 0x248409d878d11e6 0x14c418a8b351806 0x185c2df80eb1066 0x4c49b807f0496))) (q (q (w 0x27c0f280170a92 0x30600180c312c2 0x9b4349857905a5 0x25540c28dbb0c8e) (w 0xdf406189610182 0x306001817f0026 0x14ac02180d30045 0x2b045b084d11066)) (q (w 0x88c5ff8727005a 0x92c03f837d000e 0x21d40f6817f0c2e 0x34e00181410276) (w 0xa0c1c182c518b5 0x9bc4c18725067a 0x5ec10787010e0e 0xdf4003812d0946)))))) (q (q (q (q (q (w 0x1a3430b824b00fe 0x95c08240db8006 0x10c06785390046 0x34c06d81e31066) (w 0x7fc0bf89590276 0x8e001887503da 0x1c941c380b101d9 0x92c38087071306)) (q (w 0x2eec06a40b18006 0x33c29c82570062 0xce463c80431746 0x8c0588a011066) (w 0x21d40ff817f03da 0x1b2011cc2f0006 0x2424011895503da 0x24dc00985d70182))) (q (q (w 0x250c00b809f10ea 0x154257860e8047 0x14e40934031814e 0x242407288330672) (w 0x1b60a28fad0b5a 0x1cc22282e30bcd 0xa641ad81571732 0x1ae47b68dbb04da)) (q (w 0x2fc018806d12c2 0x174c1be84a50c92 0x24dc0098f3b12aa 0x166c55d82d3002a) (w 0x27c0b680230ace 0x21d4001817f002e 0xc4f4804e8027 0x101c02a82148047)))) (q (q (q (w 0x266a018c29f052e 0xe8414b82f50582 0x3e0a027c00304be 0x156001832d04ca) (w 0x8b403983350061 0x2bc04040318006 0x16b400f88751066 0x3fc4aa8017126e)) (q (w 0xc0c1e683e5104e 0xffc011894312c2 0x23d4062890913d2 0x8e42a80030026) (w 0x1cc23e804f124d 0xcb411683a107fa 0x1b6001801311ea 0x9c4157801917e1))) (q (q (w 0x30a409e805f03ae 0x3fc00b81670876 0x23d4011816d065a 0x30c4b080030026) (w 0x66220894300da 0x5446d8847d1469 0x250c00c8909073e 0xc00988f5065a)) (q (w 0xcc19280ca8033 0x6dc057804d0452 0x21d409d81eb02fe 0xaec4ba827f0c7a) (w 0x185c19686a10b5a 0x2554247811f0ace 0x6400988f501fe 0x5c49b806d00fe))))) (q (q (q (q (w 0x249a019c0030046 0x202c02a8e2f05da 0x2aec16986df047e 0x10ec196817f036e) (w 0x21d4001801311ea 0x159c2cd803312c2 0x5c00c802302da 0x24244d088748033)) (q (w 0xc00988f50032 0x4c0ee88488027 0x346c03540198006 0x2e6a011c96f0b52) (w 0x4ec3398cc5090e 0x1d5c3e883890706 0x185c0118813101e 0x293442784190496))) (q (q (w 0xc0008791084a 0x6600b80188047 0xc35d84251085 0x23c01140338026) (w 0xcc00c801300ea 0x1ad421288568033 0x31a402880190006 0x152425840198026)) (q (w 0xce43480238006 0x185c059861f06dd 0x8c437404d8d1a 0x2182019c033009a) (w 0x42eb80330046 0x4c2c48075002e 0x16cc68380aa8067 0x152435a800b0036)))) (q (q (q (w 0xcc0098589011e 0xce02c80128037 0x1ad4496804d1289 0x449e85d7002e) (w 0x6c47580330026 0x19941c540558032 0xec40df85eb0696 0x313c63d8c27021e)) (q (w 0x11243b289831716 0x251434684191726 0x8540f2893f0d6a 0x4c0108073080e) (w 0x12841f58003045a 0x23ac003822d0042 0x6c0098055001a 0x4a02fc0030032))) (q (q (w 0x17c02689450d6a 0x23ac49e8055001a 0x4c00085d70036 0x8c43140198032) (w 0x6400985890d76 0x6600c80131482 0x20dc40a803b0241 0x85420c85ad007a)) (q (w 0x12841f5840700e6 0x2744248021045a 0x292c001801300c2 0xcc03080191082) (w 0x514282401b8026 0xd3418f838a8077 0x21dc01ec0030242 0x85401984a10d6a)))))))) (q (q (q (q (q (q (q (w 0x84203822d00e6 0x6401d80030026 0x8b4250801b07d6 0xc00980210066) (w 0x6c01e88608037 0x1cc2508407042a 0x4c11680210066 0x205c3ce401b8006)) (q (w 0xc36d88490346 0x7d46e983688077 0xec427882f0346 0x2b9c20c800102fe) (w 0x21a201dc0030b5a 0x401d886f0db6 0x6c00b8bd30077 0x13620c80190026))) (q (q (w 0x1564db86db109d 0x4026859717a6 0x106400d80190026 0x1ad40718856809b) (w 0x270a02fc0030026 0x92c2f286730cea 0x13402f406b891e 0x5c35a811880db)) (q (w 0x6400d804d00da 0x3b22026c0130002 0x101c2d6801f102e 0x37c4f48a4d00be) (w 0x165c00088ef0bae 0x6400180131082 0x308a036c04d0036 0x254c26c8b930426)))) (q (q (q (w 0x25d4320875909d2 0x7942d682bb025a 0x1a3430b848f00fe 0x23bc47880070103) (w 0x5c4748ad90002 0x4c026801b0032 0xc4421401b80da 0xc00980610042)) (q (w 0xa0401784cc809b 0xbe3c1871f00ee 0xaec25e863f19f6 0x185c125848f0b5a) (w 0x1ac02f81470292 0x5c70d804d0c2e 0xfec6d58019000e 0x218a026c0130036))) (q (q (w 0xcc10a84a1007a 0x840188073080e 0xc009801b045a 0x386c79d83ca8063) (w 0x4c00080170062 0x6600c804d0036 0x6c00c8aef0025 0x1b7c04b837a8033)) (q (w 0x1a441b801b82fe 0x4c112832d08fa 0x852018c0030032 0x8b41fe8073009e) (w 0x4c112832d08fa 0x5ac1bd40338006 0xf6435800302fe 0x5c43480030035))))) (q (q (q (q (w 0x64112832d08fa 0x20200dc0030026 0x185c2d68037019a 0x3b343118098806f) (w 0x2c1bc838f07a2 0xc401e801b006e 0x1ad43c8849d0066 0x894196847d0d76)) (q (w 0x6e00180130032 0x255c04d804b15d5 0xf400d89191262 0x11f4000811f0062) (w 0x1e4435a8017065a 0x4c019849d044a 0x80a00bc0030032 0x1b7c1e482150452))) (q (q (w 0x11f435d801710c6 0x4c00c8225065a 0xee442a40138006 0x7ac19740178006) (w 0xf8410a40198006 0xc09481f5195a 0x21c04982148037 0xce00181068063)) (q (w 0x6fa01bc0030349 0xc0e6403d8006 0x13600182048097 0x9ba027c003073d) (w 0xc0bf405f8006 0x1ae001812280d3 0xc22036c003026d 0xc19640778006)))) (q (q (q (w 0x23e001834a810f 0xdda049c00313e1 0xc1bc40978006 0x26e001821e8133) (w 0x293204fc00306f5 0xc09040a78006 0x2c6001838e8157 0x422023c003008d)) (q (w 0xc1d140b38006 0x30600183a4817f 0xeca061c0030215 0xc0e840cb8006) (w 0x34e00183b4819b 0xeea06ac003076d 0xc5ff40db8006 0x38e00188a081bf))) (q (q (w 0x80a075c003034d 0xc1e840ed8006 0x3c600181bc81df 0xfa2079c0030381) (w 0xc11f40f78006 0x3f600183f281f3 0xd6207fc00308bd 0xc0ec41018006)) (q (w 0x41e001849c8207 0x892084c0031341 0xc4f4410b8006 0x39e00180e68223) (w 0x1352089c00303fd 0xc01041158006 0x31600180c48043 0xad208bc0030771)))))) (q (q (q (q (q (w 0xc115411b8006 0x47e001811e8243 0x5ca091c0030741 0xc00e41258006) (w 0x4b600182e4803b 0x4d2099c0030715 0xc09841358006 0xe00183d68263)) (q (w 0x350209bc1130099 0xfbc348870f01f6 0x3ee4f984e9068a 0x3b209cc08f01d1) (w 0x66c2f4413d8822 0x594064808503aa 0x32c034812b03d6 0x1ac0368214810b))) (q (q (w 0x1b4090803c80d7 0x24604885e880db 0x38406e8067018d 0x62404a847e80cf) (w 0x7b40828456818f 0x46c22340c98226 0x494074808d04b6 0x854034804d011e)) (q (w 0x44c07e80bd0242 0x1a409b408d8236 0x12c0998214817b 0x32406582b3024a) (w 0x38c43a83350236 0x2c5406288551286 0x260c07d404b8026 0x2ad43b287670c5e)))) (q (q (q (w 0x121427484d90892 0x1d603a804a8193 0x2d7c59187f91259 0x1d5c3dd804d067a) (w 0x20441f583ef07ee 0x8468c8b931026 0x1a340f2893f1222 0xa4c425841905ee)) (q (w 0x3430980c881bb 0x1a406e85af0d12 0x79449f89110042 0x106449d82f70d1a) (w 0x12c00982931096 0x5ac114809a801b 0x11e04c8047024a 0x26e12c84370729))) (q (q (w 0x23ac04380470156 0x8403a88ff001a 0x97c035400d8096 0x21aa023c09f0732) (w 0x12a006c00d00ea 0x8a006c00d0d76 0x20da011c04b0b12 0x4c00680ad01c6)) (q (w 0x38c42540238046 0x4c011800d0526 0x8e009894c801b 0xe4c096813901d5) (w 0x1d621b80ea8097 0x165c4268b75109d 0x342d68d1900b2 0x8424b80130002))))) (q (q (q (q (w 0x288433b4059962a 0x2044619896f06fe 0x9443d48a970f12 0x123c6bb8cd110a6) (w 0x173c04e88fd0c26 0x3eb448089051206 0x342d68059028a 0x1c3468b150002)) (q (w 0x2a2202cc01306fa 0x21c0838b7916ea 0x2134427884100c6 0x4c01080010b5a) (w 0x2d41ca406381b2 0x3ac09d82590aea 0x24bc043809f091e 0x4c034894711da))) (q (q (w 0xd5c3168390815b 0x14ac31e871d0cd2 0x11dc7c582bb09d2 0x23bc47485cf0c26) (w 0x1a342d6800711e2 0xc7c1f5809b016b 0x2b403480eb009a 0xe1415d409b8b5a)) (q (w 0x23a41aa8613016a 0x21c047800711de 0x8400080ad0136 0x23e2d6809d03ca) (w 0x94a04dc01310d9 0x1c6c40780450fa2 0x30c3ac896f00d6 0x2de423b85cf0822)))) (q (q (q (w 0x21bc4388613091e 0x21c04d886510d2 0x79404e808f10c2 0x1a3401080010b5a) (w 0x390c2ba404580c6 0x203c3c18a671866 0x104431f896f1b36 0x184c2478b790576)) (q (w 0x240c043856911fa 0x240447c890511c6 0x342d68063008a 0x2c5400980210002) (w 0x3d94178404580b2 0x18e060823c80b3 0x164c08380611081 0x2bc0158b9a811f))) (q (q (w 0x20542e7861500d2 0x184426884f106e 0x4c09d85930002 0x106440783690fa2) (w 0x16b40478ae71a32 0xae58a8045001a 0x3401d859700a9 0x7c410403b8002)) (q (w 0x218447488ef0036 0x56460085648037 0x36c00d80870206 0x6e00085970222) (w 0x3045ba80e70479 0x104403480ef12de 0x21240438b79106e 0x6c426884f1082))))))) (q (q (q (q (q (q (w 0x16b4015803b014e 0x2c540008045001a 0x141c5e0401b8026 0x27ac16989bb002a) (w 0x218447688f100d2 0x1647d6868d000e 0x41c00985ad03ca 0x23ba00fc00d0b26)) (q (w 0x1c47488f10102 0x21c4040402b9f5a 0xee434886510de 0x20c441788250101) (w 0xbcc17d8e671052 0xd402d8411072a 0x8f409d8b930072 0x134060809f07d6))) (q (q (w 0xec03480ef01d6 0x7c01580870216 0x342d6801b03ca 0x1a3458a8001008a) (w 0x14d45b6401b8026 0x1c7c052801502ee 0x1a44f582d30e02 0x3447d58347090e)) (q (w 0x51479c824b0492 0x1a342c9810711c6 0x240c30a85cf11f2 0x18442189010002) (w 0x1d45bc401f8026 0x238c43180870216 0x210c00f88fd1e76 0x6c480890300c2)))) (q (q (q (w 0x4022800d0b5a 0x2f0a00dc013162a 0x1a404680bd0b36 0x34062856710ea) (w 0x1c0200fc01b0236 0x20cc4aa8eeb01a2 0x2d5c191802903a6 0x1a408981ed028a)) (q (w 0x3c4c2b2402990ea 0x10c63c80cf0a72 0x166c49b80e51066 0x7b408980690052) (w 0x159c054814510ea 0x3400d80c50b5a 0x21d2006c013003e 0x6c00688f50212))) (q (q (w 0x1aa006c01b0d76 0x21c023401b81da 0x17c16b823c803f 0x4c03481bb0262) (w 0xf2014c0d50d06 0x5a015c01300c6 0x40415e40178042 0x16540c78e0d0242)) (q (w 0xd604981170142 0x79c11a850f07cd 0x15c42a4039801a 0x1ac2af403b9286) (w 0x250c2c38549094e 0x1122021c00d12c2 0x3bd2022c3ef0826 0xa343bd4047882e))))) (q (q (q (q (w 0x256427485ff0916 0x35a40238735126e 0x24dc4ac80d70a62 0x212022c1e5008a) (w 0x114026c83303d6 0x1c58485bf025e 0x250c47a89610b9e 0x10c01189370c26)) (q (w 0x13201dc00d0076 0x286c3dd80390b7e 0x1c01d87650eda 0x173c4a1896112b2) (w 0x10c49b80230c26 0x215201cc875001a 0x2bc0634035806a 0x3da01dc1e90252))) (q (q (w 0x20cc0f38ab90b52 0x10f4157806f05fa 0x344b08b09003a 0xec09d8e0d00da) (w 0x123c00b8855126e 0x21d401c8035126e 0xd620b8b52803b 0x10e2d5852f1c51)) (q (w 0x1d9c3d3846f15f9 0x18bc6b483130eea 0x79401a89f31516 0xb2c2f04045882e) (w 0x1bac23785c500ce 0x1dac3d385f70f8a 0xc4c3ba87650ece 0x2a2c374862f1ad2)))) (q (q (q (w 0x105c2e784e913e6 0x5140f280430092 0x1240218045006a 0x3e201ac1e5028a) (w 0x7ac01280f5004e 0x2c2401a883310fa 0x8c00381e5023a 0x740a2896112b2)) (q (w 0x3425c803911ea 0x1ec285402390ea 0x24da012c00d03c2 0x23d400e802300e2) (w 0x33436b401d8072 0x10e40024023842a 0x8a002c123010e 0xa5404b402380d6))) (q (q (w 0xe5402981a1024a 0x3ac011825f0732 0x14091808700da 0x17cc2ea801d12c2) (w 0x16009800d0882 0x17a00ec0f31819 0x74144825d0156 0x98c03480770a9a)) (q (w 0xd542818c868047 0x11ec7c2811501fe 0x8c2a782150242 0x8e009806904c6) (w 0x1534039828b0039 0x3402582630666 0x1040c0803a803b 0x9e02580950112)))))) (q (q (q (q (q (w 0x7658480230039 0x1a0431b8fa70029 0x48405b805f05c2 0x85407c80ab06aa) (w 0x32c3be83290676 0x191c03485bf1612 0x15244b0800512aa 0x8e43a800d1286)) (q (w 0x21540888017004d 0x5e43a800512aa 0x144aa801d10e9 0x2f2a00ec00d12c2) (w 0x19e420880e50b52 0x2443048b8f1066 0x1745848487025e 0x191c0f2814510ea))) (q (q (w 0x258447a800512aa 0x159c2cd80db126e 0x7400b816d0046 0x14c14a4017801a) (w 0x21c0398037042a 0xc4aa401d8246 0x34002801712c2 0x3442b80610007)) (q (w 0x24e2002c0030d6a 0x5e0068003013a 0x123c7088025001d 0x25140a280170c26) (w 0x255c00380210f22 0x23dc4a780030002 0x4c006800b000a 0x6a002c0030d6a)))) (q (q (q (w 0x7c03680b1003a 0x1404380210016 0xc35a800d0006 0x1600689608007) (w 0x1600280031c1d 0xe006800315ee 0xe00186bb0009 0x3442b806112c1)) (q (w 0x1a40f48290800b 0x1dc015400f926e 0x21d40078854802f 0x62007c0050d6a) (w 0x215200dc5410062 0x36c018401d8d6a 0xc9c2a082d3024e 0x20d200fc069022a))) (q (q (w 0x138c00f80651ef6 0x79400a84870a6a 0x27ac30a824b1e72 0x164c4ab890b05a6) (w 0x1a44b080010d76 0x5140058939129e 0x34001800f01c6 0x7e00688770026)) (q (w 0x23dc4b0810b16bd 0x7e0068939003e 0x86001801301c5 0x5e441980650031) (w 0x6600181451dd6 0x11c6b4855713e5 0x1db40a281e5023a 0x8e38587bf0e12))))) (q (q (q (q (w 0x7ac4738bab002d 0x64011883301e2 0x25640348b09187a 0x21d400186b503ca) (w 0x1c0b684410532 0x3c00f80210d6a 0x1ad470740178006 0x23d400b801f0033)) (q (w 0x2ea00bc01f0d6a 0x4407c84730a76 0x4621d80871c9a 0x9f42e786151625) (w 0x86c016824312aa 0x4ec06f8d4f0022 0x21c6d98ad11ce6 0x20cc03c8925129a))) (q (q (w 0xc35a86df0036 0xbac13e40118026 0xfbc02f82ad041e 0x34542048d6907d6) (w 0x1c1c38487250eda 0x20cc03c83150022 0xdf403486df0036 0x3c07181e5010e)) (q (w 0xc00f86b512b2 0x1ad443a8013001a 0x7c00c8017003e 0x3c35a8936801f) (w 0x3d14001400f803e 0x46400089608023 0x23dc25c800501c6 0x160098003001a)))) (q (q (q (w 0x43c035813d184d 0x258404c80b107d6 0x40c42b807f023e 0x259a00bc003001a) (w 0xf4059806b04ca 0x5c485804f01a6 0x3c0058005010e 0xadc0454005801a)) (q (w 0xc0f383eb0066 0xc00980288017 0x12e4706800b002f 0xa8c0e2401b83d2) (w 0x120405c80ab0016 0x1a425c8015002e 0x29bc01f400b9612 0xcc20482b70ed6))) (q (q (w 0x2c2e0801707d6 0x244aa86470036 0x1f429883150c32 0x20cc4a688f500a2) (w 0x20c0f486b5133a 0x7400980030972 0x2435a88748013 0x72004c005001e)) (q (w 0x260028009017e 0x39c0018bc30055 0xc2cd829900d2 0x247c00889f28017) (w 0x1c2430c87250eda 0x47421189470e0e 0x51479d8aeb06d6 0xc0f280e300fe))))))))) (q (q (q (w 0x1f144bc40118026 0x2a2c64186c90f9e 0x142c28c813f0286 0x23b447786190b9e) (w 0x2c000801111e2 0x12e407181e50ace 0x1c03f816d0882 0x24009800d0006)) (q (w 0x44430400b801e 0x2c00388750002 0xba000c009001e 0x353c50d86c90486) (w 0x4fc0a18c831516 0x2554247850b0276 0x14644928959010e 0xc03f894d0c32))) (q (q (w 0x432003c013001a 0x2cec5378135183e 0x2c2402080a30b82 0x21c491864700d2) (w 0x166c00388750876 0x159c08f816d0972 0x1ad4009800301c6 0x1400780090002)) (w 0x400c80048003 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  intro h15 h28 h44 h46 h48 h58 h59 h62 h64 h79 h106 h116 h120 h122 h123 h128 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u110 := (R u46 Z2329 46)
  have u45 := (R u62 (R u48 (R u46 Z2332 46) 48) 62)
  have u38 := (R u62 (R u48 (R u46 Z2343 46) 48) 62)
  have u14 := (R u62 (R u48 (R u46 Z2345 46) 48) 62)
  have u112 := (R u48 Z2435 48)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2731185 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3876,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 (R u1 Z842 1) 21),Z1537,(R Z2618 u59 59)⟩,⟨⟨Z164,Z3985,Z164,Z164⟩,(R Z1013 u28 28),(R u106 Z1756 106),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z437 65),Z4071,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1170 85),(R u101 Z1938 101),Z3432⟩,⟨Z600,Z1358,(R Z2220 u123 123),Z3651⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3902,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z906,(R Z1574 u15 15),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z187,Z4005,Z187,Z187⟩,(R u21 Z1044 21),Z1797,Z3211⟩,⟨⟨(R u106 Z492 106),Z4093,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1216,(R u101 Z1997 101),Z3509⟩,⟨(R u79 Z656 79),Z1422,(R u101 Z2317 101),Z3706⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3924,(R u65 Z71 65),(R u65 Z71 65)⟩,Z934,Z1606,Z2824⟩,⟨⟨(R Z298 u69 69),Z4027,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 (R Z1075 u69 69) 85),Z1830,Z3318⟩,⟨⟨Z520,Z4128,Z520,Z520⟩,(R u57 Z1242 57),(R u120 Z2056 120),Z3563⟩,⟨(R u79 Z754 79),Z1438,(R u79 Z2428 79),Z3773⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3945 u14 14),(R u65 Z130 65),(R u65 Z130 65)⟩,Z971,(R u37 (R u1 Z1678 1) 37),(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨Z379,Z4049,Z379,Z379⟩,Z1128,(R Z1868 u116 116),Z3351⟩,⟨⟨Z554,(R Z4166 u60 60),Z554,Z554⟩,(R Z1313 u58 58),(R (R u106 Z2167 106) u122 122),Z3611⟩,⟨Z794,(R u85 Z1487 85),(R Z2566 u58 58),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3880,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 (R u65 Z868 65) 85),(R Z1548 u126 126),(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z175,Z3989,Z175,Z175⟩,Z1017,Z1770,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨(R u65 Z449 65),(R Z4076 u60 60),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1187,(R u37 Z1959 37),Z3437⟩,⟨Z612,(R (R Z1366 u28 28) u59 59),(R u106 Z2252 106),Z3656⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3906,(R u1 Z39 1),(R u1 Z39 1)⟩,Z922,Z1584,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z192,(R Z4011 u60 60),Z192,Z192⟩,(R u21 Z1052 21),Z1801,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u106 Z498 106),Z4101,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1220,Z2009,Z3515⟩,⟨Z699,Z1426,Z2382,Z3721⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3928,(R u1 Z91 1),(R u1 Z91 1)⟩,Z944,(R (R Z1629 u28 28) u64 64),(R u120 Z2838 120)⟩,⟨⟨(R u79 Z331 79),Z4033,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u21 Z1080 21),(R Z1839 u44 44),Z3322⟩,⟨⟨Z532,Z4142,Z532,Z532⟩,Z1256,(R u121 (R u106 Z2093 106) 121),Z3569⟩,⟨(R u79 Z762 79),Z1442,(R u48 (R u46 Z2450 46) 48),Z3780⟩⟩,⟨⟨⟨Z149,(R Z3949 u14 14),Z149,Z149⟩,Z981,(R u101 (R u65 Z1704 65) 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z395,Z4053,Z395,Z395⟩,(R u21 Z1133 21),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),Z3390⟩,⟨Z558,Z1317,Z2183,Z3616⟩,⟨(R u79 Z804 79),Z1496,(R (R Z2588 u116 116) u122 122),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R u65 Z19 65),(R u65 Z19 65)⟩,Z894,Z1553,(R Z2646 u123 123)⟩,⟨⟨Z179,Z3993,Z179,Z179⟩,Z1023,Z1774,(R u57 Z3118 57)⟩,⟨⟨Z462,Z4083,Z462,Z462⟩,Z1194,(R u37 Z1970 37),Z3488⟩,⟨Z616,Z1378,Z2259,Z3663⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3912,(R u65 Z62 65),(R u65 Z62 65)⟩,Z926,(R u79 Z1591 79),(R (R Z2776 u38 38) u56 56)⟩,⟨⟨Z287,Z4017,Z287,Z287⟩,(R u85 Z1061 85),Z1811,(R u128 Z3246 128)⟩,⟨⟨Z502,Z4107,Z502,Z502⟩,(R u120 Z1224 120),(R u48 Z2029 48),Z3522⟩,⟨Z718,Z1430,Z2399,Z3756⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3934,(R u1 Z104 1),(R u1 Z104 1)⟩,Z956,(R u128 Z1639 128),Z2849⟩,⟨⟨(R u79 Z343 79),Z4037,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1103 85),(R Z1844 u44 44),Z3327⟩,⟨⟨Z541,Z4148,Z541,Z541⟩,(R u121 Z1274 121),(R u121 Z2106 121),Z3575⟩,⟨(R u79 Z768 79),Z1446,Z2511,Z3787⟩⟩,⟨⟨⟨Z153,(R Z3955 u14 14),Z153,Z153⟩,Z985,(R (R Z1737 u38 38) u42 42),(R u57 Z2926 57)⟩,⟨⟨Z403,Z4059,Z403,Z403⟩,(R u21 Z1144 21),(R u101 Z1894 101),Z3417⟩,⟨Z567,Z1331,(R (R Z2193 u44 44) u59 59),Z3620⟩,⟨(R u79 Z809 79),(R u62 Z1507 62),(R (R Z2593 u116 116) u122 122),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3898,(R u65 Z26 65),(R u65 Z26 65)⟩,Z898,Z1560,Z2663⟩,⟨⟨Z183,Z4001,Z183,Z183⟩,(R Z1038 u116 116),Z1785,(R Z3155 u126 126)⟩,⟨⟨Z486,Z4089,Z486,Z486⟩,(R Z1206 u56 56),(R u101 Z1986 101),Z3501⟩,⟨(R u79 Z647 79),(R Z1391 u123 123),Z2269,Z3670⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3920,(R u65 Z67 65),(R u65 Z67 65)⟩,Z930,Z1597,Z2798⟩,⟨⟨Z291,Z4021,Z291,Z291⟩,(R u85 Z1066 85),Z1818,(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨Z506,Z4113,Z506,Z506⟩,(R u120 Z1228 120),(R u120 Z2047 120),Z3546⟩,⟨(R Z722 u110 110),Z1434,(R u79 Z2424 79),Z3761⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3941 u14 14),(R u65 Z126 65),(R u65 Z126 65)⟩,Z967,Z1659,Z2858⟩,⟨⟨Z371,Z4043,Z371,Z371⟩,(R u85 Z1109 85),Z1853,Z3335⟩,⟨⟨Z546,(R Z4156 u60 60),Z546,Z546⟩,Z1288,(R u106 Z2152 106),Z3589⟩,⟨(R u79 Z774 79),(R u85 Z1475 85),Z2554,Z3810⟩⟩,⟨⟨⟨Z158,Z3981,Z158,Z158⟩,Z996,(R u106 Z1752 106),(R u121 Z2939 121)⟩,⟨⟨(R u1 Z414 1),Z4065,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1166 85),(R u101 (R Z1904 u69 69) 101),Z3425⟩,⟨(R (R Z590 u28 28) u44 44),(R Z1339 u122 122),Z2201,Z3641⟩,⟨Z817,(R u62 Z1518 62),Z2607,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3877,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 (R u1 Z847 1) 21),Z1538,(R Z2620 u59 59)⟩,⟨⟨Z172,Z3986,Z172,Z172⟩,(R Z1014 u28 28),(R u106 Z1758 106),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z440 65),Z4072,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1171 85),(R u101 Z1941 101),Z3433⟩,⟨Z605,(R (R Z1363 u28 28) u59 59),(R Z2221 u123 123),Z3652⟩⟩,⟨⟨⟨Z35,Z3903,Z35,Z35⟩,Z908,(R Z1579 u15 15),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z188,Z4006,Z188,Z188⟩,(R u21 Z1045 21),Z1798,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u106 Z495 106),Z4094,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u120 Z1217 120),(R u101 Z1998 101),Z3510⟩,⟨(R u79 Z657 79),Z1423,(R u101 Z2320 101),Z3716⟩⟩,⟨⟨⟨Z87,Z3925,Z87,Z87⟩,Z936,Z1608,(R Z2829 u56 56)⟩,⟨⟨Z300,Z4028,Z300,Z300⟩,Z1076,Z1831,Z3319⟩,⟨⟨Z521,(R Z4130 u60 60),Z521,Z521⟩,(R u57 Z1245 57),Z2064,Z3564⟩,⟨(R u79 Z755 79),Z1439,(R Z2429 u112 112),Z3775⟩⟩,⟨⟨⟨Z139,(R Z3946 u14 14),Z139,Z139⟩,Z972,(R u101 (R u65 Z1692 65) 101),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨Z391,Z4050,Z391,Z391⟩,Z1129,(R Z1869 u116 116),Z3352⟩,⟨(R u79 Z555 79),(R (R Z1314 u28 28) u58 58),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3613⟩,⟨(R u48 Z795 48),(R u85 Z1488 85),(R Z2567 u58 58),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 (R u65 Z873 65) 85),(R Z1549 u126 126),(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z176,Z3990,Z176,Z176⟩,Z1018,Z1771,Z3105⟩,⟨⟨(R u65 Z450 65),Z4078,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1188,(R u37 Z1960 37),Z3439⟩,⟨Z613,Z1369,(R u106 Z2253 106),Z3658⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3908,(R u1 Z43 1),(R u1 Z43 1)⟩,Z923,(R u79 Z1585 79),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z193,(R Z4012 u60 60),Z193,Z193⟩,(R u21 Z1057 21),Z1808,(R u128 Z3239 128)⟩,⟨⟨Z499,Z4102,Z499,Z499⟩,(R u120 Z1221 120),Z2011,Z3517⟩,⟨Z702,Z1427,(R u48 Z2387 48),Z3722⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3930,(R u1 Z92 1),(R u1 Z92 1)⟩,Z945,(R (R Z1631 u28 28) u64 64),(R u120 Z2839 120)⟩,⟨⟨Z332,Z4034,Z332,Z332⟩,(R u21 Z1082 21),(R Z1840 u44 44),Z3323⟩,⟨⟨(R Z533 u15 15),Z4143,(R Z533 u15 15),(R Z533 u15 15)⟩,(R u121 Z1265 121),(R u121 (R u106 Z2096 106) 121),Z3570⟩,⟨(R u79 Z763 79),Z1443,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3783⟩⟩,⟨⟨⟨Z150,(R Z3951 u14 14),Z150,Z150⟩,Z982,Z1712,(R u57 Z2923 57)⟩,⟨⟨Z400,Z4055,Z400,Z400⟩,(R u21 Z1140 21),(R u101 Z1889 101),Z3395⟩,⟨Z562,Z1319,Z2185,Z3617⟩,⟨(R u79 Z805 79),Z1500,(R (R Z2589 u116 116) u122 122),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,Z895,Z1554,Z2650⟩,⟨⟨Z180,Z3994,Z180,Z180⟩,Z1029,Z1775,(R u121 Z3143 121)⟩,⟨⟨Z473,Z4084,Z473,Z473⟩,Z1196,(R u37 Z1972 37),Z3495⟩,⟨Z617,Z1384,(R u106 Z2263 106),Z3665⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3915 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,Z927,Z1592,(R u120 Z2791 120)⟩,⟨⟨Z288,Z4018,Z288,Z288⟩,(R u85 Z1062 85),Z1813,(R Z3263 u123 123)⟩,⟨⟨(R u106 Z503 106),Z4108,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1225,(R (R Z2034 u38 38) u56 56),Z3524⟩,⟨(R Z719 u110 110),Z1431,(R (R Z2408 u15 15) u45 45),Z3758⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3935,(R u65 Z116 65),(R u65 Z116 65)⟩,Z957,(R u128 Z1645 128),Z2850⟩,⟨⟨(R u79 Z344 79),Z4038,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1104 85),Z1845,Z3328⟩,⟨⟨(R u79 Z543 79),Z4149,(R u79 Z543 79),(R u79 Z543 79)⟩,(R u121 Z1277 121),(R u121 Z2109 121),Z3577⟩,⟨(R u79 Z771 79),(R u21 Z1449 21),(R u121 Z2516 121),Z3789⟩⟩,⟨⟨⟨Z155,(R Z3956 u14 14),Z155,Z155⟩,Z988,(R u106 Z1749 106),(R u57 Z2927 57)⟩,⟨⟨Z404,Z4060,Z404,Z404⟩,(R u85 Z1156 85),(R u101 Z1895 101),Z3418⟩,⟨(R Z587 u44 44),(R Z1336 u122 122),(R (R Z2194 u44 44) u59 59),Z3632⟩,⟨(R u79 Z811 79),Z1511,Z2594,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3899,(R u65 Z27 65),(R u65 Z27 65)⟩,Z899,Z1562,Z2700⟩,⟨⟨Z184,Z4002,Z184,Z184⟩,(R Z1039 u116 116),Z1787,(R u62 (R u46 Z3166 46) 62)⟩,⟨⟨Z488,Z4090,Z488,Z488⟩,Z1213,(R u101 Z1987 101),Z3505⟩,⟨(R u79 Z648 79),(R Z1392 u123 123),(R Z2274 u112 112),Z3684⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3921,(R u65 Z68 65),(R u65 Z68 65)⟩,Z931,(R u79 Z1598 79),(R Z2804 u126 126)⟩,⟨⟨Z293,Z4022,Z293,Z293⟩,(R u85 Z1068 85),Z1822,(R u128 (R u120 Z3308 120) 128)⟩,⟨⟨Z512,Z4125,Z512,Z512⟩,Z1229,(R u120 Z2049 120),Z3550⟩,⟨(R Z723 u110 110),Z1435,Z2425,Z3762⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3942 u14 14),(R u65 Z127 65),(R u65 Z127 65)⟩,Z968,(R u37 (R u1 Z1666 1) 37),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨Z372,Z4044,Z372,Z372⟩,(R u85 Z1110 85),Z1857,Z3337⟩,⟨⟨Z548,(R Z4157 u60 60),Z548,Z548⟩,(R (R Z1310 u28 28) u58 58),(R u106 Z2158 106),Z3591⟩,⟨(R u79 Z775 79),(R u85 Z1478 85),(R Z2562 u58 58),Z3816⟩⟩,⟨⟨⟨Z159,Z3982,Z159,Z159⟩,Z1008,(R u106 Z1753 106),(R u121 Z2940 121)⟩,⟨⟨(R u1 Z417 1),Z4066,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1167 85),(R u101 Z1932 101),Z3427⟩,⟨(R (R Z591 u28 28) u44 44),(R Z1340 u122 122),Z2205,Z3644⟩,⟨(R Z829 u112 112),Z1527,Z2613,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3878,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 (R u1 Z849 1) 21),Z1540,Z2636⟩,⟨⟨Z173,Z3987,Z173,Z173⟩,(R Z1015 u28 28),Z1761,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u65 Z441 65),Z4073,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1180,(R Z1957 u110 110),Z3434⟩,⟨Z608,(R (R Z1364 u28 28) u59 59),(R Z2222 u123 123),Z3653⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3904,(R u1 Z37 1),(R u1 Z37 1)⟩,Z920,Z1580,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z189,Z4007,Z189,Z189⟩,(R u21 Z1046 21),Z1799,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z496,(R Z4097 u60 60),Z496,Z496⟩,(R u120 Z1218 120),(R u101 Z1999 101),Z3512⟩,⟨(R Z669 u69 69),Z1424,(R u101 Z2322 101),Z3718⟩⟩,⟨⟨⟨Z88,Z3926,Z88,Z88⟩,Z941,Z1614,(R Z2830 u56 56)⟩,⟨⟨(R (R Z321 u5 5) u15 15),Z4029,(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,(R u21 Z1077 21),Z1834,Z3320⟩,⟨⟨Z522,Z4132,Z522,Z522⟩,(R u57 Z1248 57),(R u57 Z2080 57),Z3566⟩,⟨(R u79 Z757 79),Z1440,(R u48 (R u46 Z2437 46) 48),Z3776⟩⟩,⟨⟨⟨Z141,(R Z3947 u14 14),Z141,Z141⟩,Z979,(R u101 (R u65 Z1698 65) 101),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨Z392,Z4051,Z392,Z392⟩,(R u21 Z1130 21),(R Z1870 u116 116),Z3353⟩,⟨(R u79 Z556 79),Z1315,(R (R (R u106 Z2169 106) u110 110) u122 122),Z3614⟩,⟨(R u48 Z796 48),(R u85 Z1490 85),Z2577,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3882,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 (R u65 Z875 65) 85),(R Z1550 u126 126),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z177,Z3991,Z177,Z177⟩,Z1020,Z1772,(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨Z455,Z4079,Z455,Z455⟩,Z1190,(R u37 Z1961 37),Z3443⟩,⟨Z614,Z1372,Z2257,Z3660⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3910,(R u1 Z44 1),(R u1 Z44 1)⟩,Z924,(R u79 Z1587 79),Z2753⟩,⟨⟨Z284,Z4015,Z284,Z284⟩,(R u21 (R Z1059 u5 5) 21),Z1809,(R u128 Z3240 128)⟩,⟨⟨(R u106 Z500 106),Z4104,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1222,(R u48 Z2016 48),Z3519⟩,⟨Z705,Z1428,(R u48 Z2388 48),Z3724⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3932,(R u1 Z102 1),(R u1 Z102 1)⟩,Z946,(R (R Z1632 u28 28) u64 64),(R u120 Z2840 120)⟩,⟨⟨(R u79 Z334 79),Z4035,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u21 Z1083 21),(R Z1842 u44 44),Z3325⟩,⟨⟨(R Z538 u15 15),(R Z4145 u60 60),(R Z538 u15 15),(R Z538 u15 15)⟩,(R u121 Z1268 121),(R u121 (R u106 Z2100 106) 121),Z3572⟩,⟨(R u79 Z764 79),Z1444,Z2488,Z3784⟩⟩,⟨⟨⟨Z151,(R Z3953 u14 14),Z151,Z151⟩,Z983,Z1728,(R u57 Z2924 57)⟩,⟨⟨Z401,Z4057,Z401,Z401⟩,(R u21 Z1142 21),(R u101 Z1890 101),Z3412⟩,⟨Z565,Z1325,Z2188,Z3618⟩,⟨(R u79 Z806 79),Z1501,(R (R Z2591 u116 116) u122 122),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3895,(R u65 Z23 65),(R u65 Z23 65)⟩,Z896,Z1557,Z2651⟩,⟨⟨Z181,Z3997,Z181,Z181⟩,Z1036,Z1782,(R u121 Z3144 121)⟩,⟨⟨(R (R Z481 u14 14) u42 42),Z4087,(R (R Z481 u14 14) u42 42),(R (R Z481 u14 14) u42 42)⟩,Z1199,Z1983,Z3496⟩,⟨(R (R (R (R Z640 u5 5) u14 14) u15 15) u45 45),(R Z1389 u123 123),(R u106 Z2264 106),Z3666⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3917,(R u65 Z64 65),(R u65 Z64 65)⟩,Z928,(R u79 Z1595 79),(R u120 Z2792 120)⟩,⟨⟨Z289,Z4019,Z289,Z289⟩,(R u85 Z1064 85),Z1814,(R u128 (R u120 Z3295 120) 128)⟩,⟨⟨(R u106 Z504 106),Z4109,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u120 Z1226 120),(R u120 Z2043 120),Z3525⟩,⟨(R Z720 u110 110),Z1432,Z2420,Z3759⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3937 u60 60),(R u65 Z117 65),(R u65 Z117 65)⟩,Z959,(R u128 Z1648 128),Z2851⟩,⟨⟨(R Z349 u69 69),Z4040,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1107 85),Z1846,Z3331⟩,⟨⟨(R u79 Z544 79),(R Z4151 u60 60),(R u79 Z544 79),(R u79 Z544 79)⟩,(R u121 Z1280 121),(R u106 Z2145 106),Z3578⟩,⟨(R u79 Z772 79),(R u21 Z1452 21),Z2537,Z3791⟩⟩,⟨⟨⟨Z156,(R (R Z3958 u14 14) u60 60),Z156,Z156⟩,Z989,Z1750,(R u57 Z2928 57)⟩,⟨⟨Z405,(R Z4062 u60 60),Z405,Z405⟩,(R u85 Z1157 85),(R u101 Z1896 101),Z3420⟩,⟨(R (R Z588 u28 28) u44 44),(R Z1337 u122 122),(R (R Z2195 u44 44) u59 59),Z3635⟩,⟨Z814,(R u62 Z1513 62),Z2595,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3900,(R u65 Z31 65),(R u65 Z31 65)⟩,Z901,Z1566,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z185,Z4003,Z185,Z185⟩,(R Z1040 u116 116),Z1788,(R u62 (R u46 Z3178 46) 62)⟩,⟨⟨(R u106 Z489 106),Z4091,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1214,(R u101 Z1995 101),Z3506⟩,⟨Z651,(R Z1393 u123 123),(R u101 Z2313 101),Z3689⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3922,(R u65 Z69 65),(R u65 Z69 65)⟩,Z932,(R u79 Z1599 79),Z2806⟩,⟨⟨(R Z295 u69 69),Z4024,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1069 85),Z1824,(R u128 (R (R Z3313 u112 112) u126 126) 128)⟩,⟨⟨Z515,Z4126,Z515,Z515⟩,Z1235,Z2050,Z3551⟩,⟨(R u79 Z751 79),Z1436,(R u79 Z2426 79),Z3763⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3943 u14 14),(R u65 Z128 65),(R u65 Z128 65)⟩,Z969,(R u37 (R u1 Z1672 1) 37),(R u120 Z2889 120)⟩,⟨⟨Z377,Z4045,Z377,Z377⟩,(R u85 Z1111 85),(R Z1865 u116 116),Z3339⟩,⟨⟨(R u79 Z550 79),Z4160,(R u79 Z550 79),(R u79 Z550 79)⟩,(R (R Z1311 u28 28) u58 58),(R (R (R u106 Z2164 106) u110 110) u122 122),Z3608⟩,⟨(R u79 Z776 79),(R u85 Z1481 85),(R Z2563 u58 58),Z3817⟩⟩,⟨⟨⟨Z160,Z3983,Z160,Z160⟩,(R Z1010 u28 28),Z1754,(R u121 Z2941 121)⟩,⟨⟨(R u1 Z421 1),Z4067,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u85 Z1168 85),(R u101 Z1934 101),Z3428⟩,⟨Z594,Z1341,(R Z2217 u123 123),Z3645⟩,⟨Z830,Z1529,(R Z2615 u59 59),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3879,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 (R u65 Z862 65) 85),Z1543,Z2639⟩,⟨⟨Z174,Z3988,Z174,Z174⟩,Z1016,Z1765,(R u128 Z3097 128)⟩,⟨⟨(R u65 Z447 65),Z4074,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1182,Z1958,Z3436⟩,⟨Z610,(R (R Z1365 u28 28) u59 59),(R u106 Z2251 106),Z3654⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3905,(R u1 Z38 1),(R u1 Z38 1)⟩,Z921,(R u79 Z1582 79),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z191,Z4008,Z191,Z191⟩,(R u21 Z1049 21),Z1800,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z497,(R Z4098 u60 60),Z497,Z497⟩,Z1219,(R u101 Z2000 101),Z3514⟩,⟨Z698,Z1425,(R Z2325 u110 110),Z3719⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3927,(R u1 Z90 1),(R u1 Z90 1)⟩,Z943,(R (R Z1628 u28 28) u64 64),(R u120 Z2837 120)⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R Z4031 u60 60),(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u21 Z1078 21),Z1837,Z3321⟩,⟨⟨Z528,Z4141,Z528,Z528⟩,(R u57 Z1251 57),(R (R Z2086 u42 42) u45 45),Z3568⟩,⟨(R u79 Z759 79),Z1441,(R u48 (R u46 Z2439 46) 48),Z3778⟩⟩,⟨⟨⟨Z146,(R Z3948 u14 14),Z146,Z146⟩,Z980,(R u101 (R u65 Z1703 65) 101),(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨Z393,Z4052,Z393,Z393⟩,(R u21 Z1131 21),(R u37 Z1878 37),Z3385⟩,⟨(R u79 Z557 79),Z1316,Z2170,Z3615⟩,⟨(R u48 Z797 48),(R u85 Z1493 85),Z2586,Z3825⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3883,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z883,(R Z1552 u126 126),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z178,Z3992,Z178,Z178⟩,Z1021,Z1773,(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z459,Z4080,Z459,Z459⟩,Z1193,(R u37 Z1969 37),Z3449⟩,⟨Z615,Z1375,Z2258,Z3661⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3911,(R u1 Z45 1),(R u1 Z45 1)⟩,Z925,(R u79 Z1589 79),(R u62 Z2771 62)⟩,⟨⟨Z286,Z4016,Z286,Z286⟩,(R u85 Z1060 85),Z1810,(R u128 Z3241 128)⟩,⟨⟨(R u106 Z501 106),Z4106,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u120 Z1223 120),(R u48 Z2020 48),Z3521⟩,⟨Z714,Z1429,(R u48 Z2390 48),Z3752⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3933,(R u1 Z103 1),(R u1 Z103 1)⟩,Z954,Z1633,(R u120 Z2841 120)⟩,⟨⟨(R u79 Z335 79),Z4036,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u21 Z1085 21),(R Z1843 u44 44),Z3326⟩,⟨⟨(R u79 Z539 79),Z4147,(R u79 Z539 79),(R u79 Z539 79)⟩,(R u121 Z1271 121),(R u121 Z2102 121),Z3574⟩,⟨(R u79 Z765 79),Z1445,(R u57 Z2490 57),Z3786⟩⟩,⟨⟨⟨Z152,(R Z3954 u14 14),Z152,Z152⟩,Z984,(R (R Z1734 u38 38) u42 42),(R u57 Z2925 57)⟩,⟨⟨Z402,Z4058,Z402,Z402⟩,(R u21 Z1143 21),(R u101 Z1891 101),Z3415⟩,⟨Z566,Z1328,(R (R Z2191 u44 44) u59 59),Z3619⟩,⟨(R u79 Z808 79),(R u62 Z1504 62),(R Z2592 u122 122),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3896 u14 14),(R u65 Z25 65),(R u65 Z25 65)⟩,Z897,Z1558,Z2657⟩,⟨⟨Z182,Z3998,Z182,Z182⟩,(R Z1037 u116 116),Z1783,(R u121 Z3150 121)⟩,⟨⟨(R (R Z484 u14 14) u42 42),Z4088,(R (R Z484 u14 14) u42 42),(R (R Z484 u14 14) u42 42)⟩,(R Z1205 u56 56),(R u101 Z1985 101),Z3500⟩,⟨(R u79 Z645 79),(R Z1390 u123 123),(R u106 Z2265 106),Z3668⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3918 u14 14),(R u65 Z65 65),(R u65 Z65 65)⟩,Z929,(R u79 Z1596 79),(R u120 Z2795 120)⟩,⟨⟨Z290,Z4020,Z290,Z290⟩,(R u85 Z1065 85),Z1817,(R u128 Z3297 128)⟩,⟨⟨(R u106 Z505 106),(R Z4111 u60 60),(R u106 Z505 106),(R u106 Z505 106)⟩,(R u120 Z1227 120),Z2044,Z3545⟩,⟨(R Z721 u110 110),Z1433,(R u79 Z2421 79),Z3760⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3939,(R u65 Z118 65),(R u65 Z118 65)⟩,Z962,Z1653,Z2852⟩,⟨⟨Z353,Z4042,Z353,Z353⟩,(R u85 Z1108 85),Z1848,Z3333⟩,⟨⟨(R u79 Z545 79),Z4153,(R u79 Z545 79),(R u79 Z545 79)⟩,Z1282,(R u106 Z2147 106),Z3579⟩,⟨(R u79 Z773 79),Z1470,Z2541,Z3792⟩⟩,⟨⟨⟨Z157,(R Z3960 u14 14),Z157,Z157⟩,Z990,Z1751,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u1 Z408 1),Z4064,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1159 85),(R u101 Z1898 101),Z3424⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1338 u122 122),(R Z2196 u59 59),Z3639⟩,⟨Z815,(R u62 Z1515 62),Z2604,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3901,(R u65 Z32 65),(R u65 Z32 65)⟩,Z903,Z1571,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z186,Z4004,Z186,Z186⟩,(R Z1041 u116 116),Z1796,(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨⟨Z491,Z4092,Z491,Z491⟩,(R u120 Z1215 120),(R u101 Z1996 101),Z3508⟩,⟨Z654,Z1421,(R u101 Z2316 101),Z3690⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3923,(R u65 Z70 65),(R u65 Z70 65)⟩,Z933,Z1601,Z2823⟩,⟨⟨(R Z296 u69 69),Z4026,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1073 85),Z1825,Z3317⟩,⟨⟨Z516,Z4127,Z516,Z516⟩,(R u57 Z1239 57),(R u120 Z2053 120),Z3560⟩,⟨(R u79 Z753 79),Z1437,(R u79 Z2427 79),Z3764⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3944 u14 14),(R u65 Z129 65),(R u65 Z129 65)⟩,Z970,(R u37 (R u1 Z1677 1) 37),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨Z378,(R Z4047 u60 60),Z378,Z378⟩,(R u85 Z1112 85),(R Z1867 u116 116),Z3341⟩,⟨⟨(R u79 Z551 79),Z4161,(R u79 Z551 79),(R u79 Z551 79)⟩,(R (R Z1312 u28 28) u58 58),(R (R (R u106 Z2166 106) u110 110) u122 122),Z3610⟩,⟨Z777,(R u85 Z1482 85),(R Z2565 u58 58),Z3820⟩⟩,⟨⟨⟨Z161,Z3984,Z161,Z161⟩,(R Z1011 u28 28),(R u106 Z1755 106),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z434 65),Z4069,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1169 85),(R u101 Z1937 101),Z3430⟩,⟨Z599,Z1352,(R Z2219 u123 123),Z3649⟩,⟨(R u21 (R u1 Z836 1) 21),Z1532,(R Z2616 u59 59),Z3875⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
