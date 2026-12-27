import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s2743594 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117659958689846) (lf 57349) (lf 57349)) (lf 56628540203047) (lf 5436399625) (lf 1007715)) (node (node (lf 9731907717) (lf 15772467302) (lf 9731907717) (lf 9731907717)) (lf 7315365933) (lf 5839167571) (lf 3178773)) (node (lf 12147990677) (lf 32988906012692) (lf 51132995575837) (lf 3342667)) (node (lf 12819062927) (lf 69823350956087) (lf 131407143297191) (lf 10469859356))) (node (node (node (lf 1597575) (lf 1925184) (lf 1597575) (lf 1597575)) (lf 8486322024707362447522) (lf 1925325) (lf 1728691)) (node (lf 9731956871) (lf 3154436111) (lf 51132995510293) (lf 3244321)) (node (lf 14563844233) (lf 34088551759894) (lf 69825498701903) (lf 3342697)) (node (lf 1297089473536073756) (lf 35738289045536) (lf 7047258153) (lf 14227767331))) (node (node (node (lf 11074084997) (lf 1925315) (lf 11074084997) (lf 11074084997)) (lf 128104984289447) (lf 14832771277) (lf 1810621)) (node (lf 7674638247921714299016) (lf 26941189333009) (lf 51682885648454) (lf 3195179)) (node (lf 120409073885339) (lf 12819341499) (lf 53332488618016) (lf 3309947)) (node (lf 29140078370853) (lf 5704818693) (lf 1941613) (lf 1335422))) (node (node (node (lf 4765048839) (lf 14362173526) (lf 4765048839) (lf 4765048839)) (lf 1532077) (lf 13893165199) (lf 3227907)) (node (lf 46731190509587) (lf 1466419) (lf 6376087635) (lf 3326269)) (node (lf 3394471143134332141588) (lf 11658630518499585720364) (lf 1062977070778040484) (lf 15771762704)) (node (lf 125905424130181) (lf 6912925767) (lf 13503516619794991923246) (lf 12080119860)))) (node (node (node (node (lf 155655) (lf 12214689846) (lf 155655) (lf 155655)) (lf 88859811120685952352403462) (lf 57179302821896) (lf 811059)) (node (node (lf 1155085) (lf 1925240) (lf 1155085) (lf 1155085)) (lf 12684992677) (lf 5839151123) (lf 3211543)) (node (lf 14295670933) (lf 103366241173668) (lf 121510733455517) (lf 3195229)) (node (lf 104464343318670) (lf 11732417495893935570990) (lf 9076843046387410583718) (lf 11274616867))) (node (node (node (lf 1089541) (lf 14228676692) (lf 1089541) (lf 1089541)) (lf 1384489) (lf 1794243) (lf 16577650871)) (node (lf 13892706439) (lf 4058562945784431820814) (lf 50583239688212) (lf 3178789)) (node (lf 14496727176) (lf 135252212596902) (lf 12913288357932669026382) (lf 3309933)) (node (lf 1319057) (lf 581699) (lf 128108608659625) (lf 786467))) (node (node (node (lf 13221601413) (lf 1597566) (lf 13221601413) (lf 13221601413)) (lf 8560081976655523119240) (lf 13758931085) (lf 69827243663423)) (node (lf 1204243) (lf 35737416605713) (lf 122610110881991) (lf 3326251)) (node (lf 1286173) (lf 12819325107) (lf 15504023779) (lf 10939924496)) (node (lf 55528894308389) (lf 97926681115943859833552900) (lf 1941733) (lf 11274838056))) (node (node (node (lf 13355835527) (lf 15301640288) (lf 13355835527) (lf 13355835527)) (lf 1925295) (lf 8781650092566125265038) (lf 3318163)) (node (lf 46732801187861) (lf 3959873587) (lf 14967087323) (lf 3350935)) (node (lf 86322065875085) (lf 11658630518499183001628) (lf 1892455) (lf 10940022812)) (node (lf 6641602578041397330052) (lf 56630687883271) (lf 16040714415) (lf 117659824472116)))) (node (node (node (node (lf 548883) (lf 548928) (lf 548883) (lf 548883)) (lf 100616656707719) (lf 630851) (lf 2023651)) (node (lf 95118293082253) (lf 15906349229) (lf 14698602707) (lf 3326231)) (node (lf 117110136283269) (lf 103366241058964) (lf 14832803997) (lf 3211615)) (node (lf 122058542629006) (lf 105015844192430) (lf 66527500755045) (lf 12214255651))) (node (node (node (lf 4630585349) (lf 1597536) (lf 4630585349) (lf 4630585349)) (lf 26940786647049) (lf 5436448837) (lf 8255135803)) (node (lf 2951623176328392572936) (lf 11745419407) (lf 990910679573217428) (lf 3326245)) (node (lf 1270046982634954770) (lf 4094124083) (lf 122610177982670) (lf 3260783)) (node (lf 319523) (lf 1630403) (lf 893035) (lf 15435874339))) (node (node (node (lf 7231862348606289805445) (lf 126458065109076) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 385069) (lf 7449747535) (lf 69827176546366)) (node (lf 3422740499) (lf 97318524493969) (lf 1108007568621101254) (lf 3309873)) (node (lf 33537319477269) (lf 1548349) (lf 57731139018789) (lf 9664200720)) (node (lf 55528894275589) (lf 125908377182341) (lf 1941677) (lf 11275075624))) (node (node (node (lf 1140924423) (lf 983136) (lf 1140924423) (lf 1140924423)) (lf 1417261) (lf 53331750412305) (lf 3211529)) (node (lf 10182981059645083369476) (lf 12550840499) (lf 9224371956933029675162) (lf 3227975)) (node (lf 121506572181645) (lf 103915996946589) (lf 56631493189671) (lf 10469507100)) (node (lf 1368103) (lf 127007486173319) (lf 1958121) (lf 12080472116)))) (node (node (node (node (lf 1335429) (lf 786496) (lf 1335429) (lf 1335429)) (lf 127005875364007) (lf 12175328519692063703106) (lf 2056403)) (node (lf 112711552966797) (lf 3288719399) (lf 1744981) (lf 3293467)) (node (lf 1252030384766599174) (lf 34638307581975) (lf 53332690034775) (lf 3162467)) (node (lf 53330676293661) (lf 35738221944865) (lf 66527500754985) (lf 548899))) (node (node (node (lf 4630814725) (lf 15436636262) (lf 4630814725) (lf 4630814725)) (lf 468400752277356552) (lf 7315497029) (lf 16846119099)) (node (lf 97316510998665) (lf 16040452239) (lf 1761367) (lf 3260711)) (node (lf 10537361555) (lf 4228341787) (lf 53332555735073) (lf 3252619)) (node (lf 1368227) (lf 5704884293) (lf 1941739) (lf 1925283))) (node (node (node (lf 4764803079) (lf 14228111444) (lf 4764803079) (lf 4764803079)) (lf 876591) (lf 14027448519) (lf 3162371)) (node (lf 14161191059) (lf 11879686313) (lf 1794139) (lf 3195197)) (node (lf 51131384569877) (lf 35738221977645) (lf 486445941139210276) (lf 117657408552976)) (node (lf 99517413531813) (lf 1630279) (lf 69826438291535) (lf 15771959336))) (node (node (node (lf 9740061023700435124228) (lf 15772450916) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7315267629) (lf 12396644407632502292496) (lf 3326221)) (node (lf 99516339626131) (lf 12550824083) (lf 51133398294557) (lf 3195211)) (node (lf 8117414157133615939732) (lf 1564735) (lf 468430992672604198) (lf 117658213859356)) (node (lf 30239321546759) (lf 5436399685) (lf 1941681) (lf 12214337590))))) (node (node (node (node (node (lf 155653) (lf 12214599734) (lf 155653) (lf 155653)) (lf 56628540137479) (lf 5436383241) (lf 1007699)) (node (node (lf 11342520453) (lf 15436021862) (lf 11342520453) (lf 11342520453)) (lf 3984766962290204639244) (lf 6107603027) (lf 3277077)) (node (lf 14295474325) (lf 29140413874196) (lf 12839366271999406604316) (lf 3211601)) (node (lf 14966546575) (lf 69823350956079) (lf 9076870068535266394310) (lf 15771861020))) (node (node (node (lf 1335443) (lf 983104) (lf 1335443) (lf 1335443)) (lf 8486285992611741450374) (lf 1695939) (lf 1126035161941164210)) (node (lf 96216999387271) (lf 7449468967) (lf 50583239802948) (lf 3277089)) (node (lf 10738630792) (lf 104465887019174) (lf 69825364451415) (lf 3178861)) (node (lf 1297089473536073744) (lf 35738154827808) (lf 8121032745) (lf 14228414548))) (node (node (node (lf 13221568645) (lf 983107) (lf 13221568645) (lf 13221568645)) (lf 97318121808009) (lf 15906513101) (lf 15906611389)) (node (lf 7674638256168252850316) (lf 35737416622097) (lf 51682885648406) (lf 3244331)) (node (lf 12550627475) (lf 12685107379) (lf 1859683) (lf 3342715)) (node (lf 24741763391493) (lf 6778560517) (lf 1639370194860933196) (lf 98967321215016))) (node (node (node (lf 11208302727) (lf 15772336214) (lf 11208302727) (lf 11208302727)) (lf 1925293) (lf 16040845519) (lf 3252619)) (node (lf 46732801122323) (lf 3691421747) (lf 8255168603) (lf 3162431)) (node (lf 3394471143134332141580) (lf 11658630518499585720348) (lf 1044961022799544484) (lf 9664659472)) (node (lf 125906229502117) (lf 5839052807) (lf 13503584176538449985582) (lf 12080144436)))) (node (node (node (node (lf 286727) (lf 15772074038) (lf 286727) (lf 286727)) (lf 100617059377319) (lf 57179973926920) (lf 679987)) (node (node (lf 9887797121270329483268) (lf 1032299) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11611185293) (lf 14430150867) (lf 3227927)) (node (lf 99516339626117) (lf 103366241173652) (lf 14832853149) (lf 3277149)) (node (lf 122056529363086) (lf 11732696719070832541742) (lf 9076870068535266164902) (lf 11275624488))) (node (node (node (lf 872488965) (lf 14362001475) (lf 872488965) (lf 872488965)) (lf 26940786663461) (lf 1925339) (lf 2056315)) (node (lf 13892968591) (lf 11879702695) (lf 121510599237829) (lf 3195173)) (node (lf 14496825480) (lf 135252682399910) (lf 12913288357382577635406) (lf 3342701)) (node (lf 10805813393) (lf 680003) (lf 15638257833) (lf 1335392))) (node (node (node (lf 11074183301) (lf 117661971955796) (lf 11074183301) (lf 11074183301)) (lf 1044928033423917192) (lf 1695823) (lf 69827243532351)) (node (lf 1543675923) (lf 35737416572945) (lf 999917878962176198) (lf 3178801)) (node (lf 18143888236565) (lf 12819325083) (lf 8634112179769926238370) (lf 92368640737296)) (node (lf 55528088969221) (lf 125908377247941) (lf 15906676941) (lf 13087604776))) (node (node (node (lf 13356032135) (lf 15435874400) (lf 13356032135) (lf 13356032135)) (lf 1532067) (lf 1712209) (lf 3326211)) (node (lf 46732801122309) (lf 3691405331) (lf 16846151899) (lf 3227973)) (node (lf 103914386186381) (lf 103916399665309) (lf 61029942616103) (lf 92369446043676)) (node (lf 8412526040113757855906) (lf 98531217821735768159698950) (lf 131407143362735) (lf 12080382004)))) (node (node (node (node (lf 9518817198302440767492) (lf 1597504) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875314855) (lf 745549) (lf 2023635)) (node (lf 112710479126669) (lf 15906218125) (lf 14430134419) (lf 3162395)) (node (lf 7822230220957683957892) (lf 1499191) (lf 14832738461) (lf 3277151)) (node (lf 1318945) (lf 35738356260913) (lf 7047274597) (lf 12215148598))) (node (node (node (lf 4630618117) (lf 15301640259) (lf 4630618117) (lf 4630618117)) (lf 468400752277372964) (lf 6241787981) (lf 13946306040904549089338)) (node (lf 2951695233922430500872) (lf 16040452263) (lf 972894631594852500) (lf 3162407)) (node (lf 1270064574820999186) (lf 4094124059) (lf 53332690051153) (lf 3285391)) (node (lf 417827) (lf 1728707) (lf 909419) (lf 15436374118))) (node (node (node (lf 1105927) (lf 14227955796) (lf 1105927) (lf 1105927)) (lf 483373) (lf 6375989319) (lf 69827176415294)) (node (lf 5570224147) (lf 11879702697) (lf 1108007568553951430) (lf 3326257)) (node (lf 51129505521685) (lf 35738222026805) (lf 486445941139456068) (lf 9664225296)) (node (lf 88253503491431971867082756) (lf 1026937276964839618) (lf 15906676941) (lf 125355600674856))) (node (node (node (lf 2751537159) (lf 1032288) (lf 2751537159) (lf 2751537159)) (lf 3288703013) (lf 6510223437) (lf 3293449)) (node (lf 10537312403) (lf 12148170899) (lf 1810525) (lf 3260743)) (node (lf 121508719730829) (lf 12685058221) (lf 61029808136231) (lf 10469531676)) (node (lf 30239724216359) (lf 127008023044231) (lf 1958097) (lf 15772057652)))) (node (node (node (node (lf 1597573) (lf 15301640256) (lf 1597573) (lf 1597573)) (lf 127005338427527) (lf 1695949) (lf 2056371)) (node (lf 918828891648401540) (lf 4228259887) (lf 51132995625029) (lf 3326235)) (node (lf 1252047976952643590) (lf 34088551858214) (lf 69825498701915) (lf 3228003)) (node (lf 53330676293649) (lf 35738289143856) (lf 7047274537) (lf 1597475))) (node (node (node (lf 2508919334607006007301) (lf 876611) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 97318121824421) (lf 7315628109) (lf 2056381)) (node (lf 114908697043081) (lf 8781505959783715618958) (lf 52232641470487) (lf 3309863)) (node (lf 12550643867) (lf 8254906427) (lf 53332622934096) (lf 3187075)) (node (lf 1466531) (lf 6778626117) (lf 1958123) (lf 983075))) (node (node (node (lf 4764852231) (lf 14362083414) (lf 4764852231) (lf 4764852231)) (lf 876603) (lf 14966989007) (lf 3187075)) (node (lf 945853788618653843) (lf 11879686289) (lf 6376104027) (lf 3244349)) (node (lf 51131384569869) (lf 35738221977629) (lf 128108474179749) (lf 9664462864)) (node (lf 125905692598437) (lf 5839118407) (lf 69826438291503) (lf 11275272232))) (node (node (node (lf 9731907719) (lf 15301804132) (lf 9731907719) (lf 9731907719)) (lf 4094009381) (lf 14027448465) (lf 3211535)) (node (lf 117108525670547) (lf 1482805) (lf 53332555767885) (lf 3244363)) (node (lf 8117414157133615939724) (lf 35738356244535) (lf 495453140528185382) (lf 10469769244)) (node (lf 56628540153895) (lf 7047012421) (lf 1908945) (lf 12214362166))))) (node (node (node (node (node (lf 286725) (lf 125356540198966) (lf 286725) (lf 286725)) (lf 88858040197222780681601030) (lf 57179973926980) (lf 1007667)) (node (node (lf 11342585993) (lf 15436071014) (lf 11342585993) (lf 11342585993)) (lf 11879686309) (lf 5704933395) (lf 3326229)) (node (lf 12147925125) (lf 32988905898004) (lf 12839352759550854397980) (lf 3293521)) (node (lf 14966841499) (lf 69823216705591) (lf 9076870068535266394278) (lf 10469965852))) (node (node (node (lf 1597587) (lf 1032256) (lf 1597587) (lf 1597587)) (lf 8486322021408760414342) (lf 1794255) (lf 16577781975)) (node (lf 11745239183) (lf 4228243471) (lf 50583239802900) (lf 3293473)) (node (lf 118757994430600) (lf 1107989974220161190) (lf 69825364418639) (lf 3244397)) (node (lf 1319069) (lf 1597507) (lf 13282196222757368004648) (lf 14362001443))) (node (node (node (lf 10000375941) (lf 1597560) (lf 10000375941) (lf 10000375941)) (lf 792726454291169416) (lf 14832738501) (lf 137454792966332)) (node (lf 7674638256168252850312) (lf 35737416605737) (lf 47834259308566) (lf 3260715)) (node (lf 14698111123) (lf 12685107355) (lf 6913040483) (lf 85771570872336)) (node (lf 55528357437477) (lf 55531042086981) (lf 1639370194860933164) (lf 100066832859176))) (node (node (node (lf 13355786375) (lf 14362280022) (lf 13355786375) (lf 13355786375)) (lf 1433763) (lf 14966972559) (lf 3260675)) (node (lf 29139004465157) (lf 3959857203) (lf 8255135771) (lf 3211583)) (node (lf 3394471143134332092428) (lf 11658630518499585654812) (lf 1062975421309026468) (lf 9664708624)) (node (lf 125905692565637) (lf 6912794631) (lf 16040911055) (lf 13087703092)))) (node (node (node (node (lf 548871) (lf 12214796342) (lf 548871) (lf 548871)) (lf 96218610196615) (lf 57179973910536) (lf 67076786634802)) (node (node (lf 9887797121271134789636) (lf 1925246) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 15906218149) (lf 14698586323) (lf 3277079)) (node (lf 117108525670533) (lf 99517749035156) (lf 14832804045) (lf 3293533)) (node (lf 122058542678170) (lf 12819325111) (lf 9076870067985174806694) (lf 12080021539))) (node (node (node (lf 1409359877) (lf 14362894422) (lf 1409359877) (lf 1409359877)) (lf 22542605918217) (lf 1053962173398220994) (lf 8523833435)) (node (lf 927837190414786694) (lf 12819243183) (lf 119311307415701) (lf 3227941)) (node (lf 118757994430600) (lf 1107989974220161190) (lf 14967070935) (lf 3211631)) (node (lf 1335331) (lf 811075) (lf 15638241449) (lf 15301640227))) (node (node (node (lf 13221666949) (lf 14227865684) (lf 13221666949) (lf 13221666949)) (lf 1044931881915957384) (lf 5436465223) (lf 69826438225983)) (node (lf 3422724115) (lf 11215841098488869093392) (lf 1108007568621101266) (lf 3244337)) (node (lf 33537319477275) (lf 16845889723) (lf 1876069) (lf 98965710602256)) (node (lf 29140078338053) (lf 117111747289221) (lf 15906676909) (lf 116559507521576))) (node (node (node (lf 891803995215036551) (lf 876640) (lf 891803995215036551) (lf 891803995215036551)) (lf 1925307) (lf 6510223439) (lf 3350935)) (node (lf 10182836931262867980292) (lf 92484965266054652776169490) (lf 14967070875) (lf 3293509)) (node (lf 121506572230797) (lf 12685107381) (lf 57731273252903) (lf 98966515908636)) (node (lf 8412490009117514285188) (lf 127008023109831) (lf 1076488969238724782) (lf 125356405981236)))) (node (node (node (node (lf 1106053) (lf 14227767360) (lf 1106053) (lf 1106053)) (lf 127004935774343) (lf 647235) (lf 2023603)) (node (lf 112711552868493) (lf 8707709976289488437388) (lf 14698569875) (lf 3244315)) (node (lf 47832446984211) (lf 34638307680295) (lf 995415378645057692) (lf 3318163)) (node (lf 35736342732817) (lf 35738356260897) (lf 57731273498665) (lf 524323))) (node (node (node (lf 2483200005) (lf 15302418532) (lf 2483200005) (lf 2483200005)) (lf 468396903785332744) (lf 7315529805) (lf 2056411)) (node (lf 2951695242168969052172) (lf 12819226767) (lf 990909030104334484) (lf 3211559)) (node (lf 1270064576834273307) (lf 8254890043) (lf 53332690051105) (lf 3309935)) (node (lf 811043) (lf 1859779) (lf 876643) (lf 1925155))) (node (node (node (lf 1543577607) (lf 15772319828) (lf 1543577607) (lf 1543577607)) (lf 876589) (lf 7449731143) (lf 69826371108926)) (node (lf 3025491222364862709779) (lf 11879702673) (lf 14564384981) (lf 3309875)) (node (lf 51129505521677) (lf 35738222026781) (lf 486445941139456036) (lf 13087408144)) (node (lf 88255274378863047984037892) (lf 954875284410613892) (lf 15906676909) (lf 126455112319016))) (node (node (node (lf 2751537157) (lf 126459138850916) (lf 2751537157) (lf 2751537157)) (lf 4094042157) (lf 53331750395921) (lf 3326217)) (node (lf 12147925139) (lf 12550856883) (lf 53332555817045) (lf 3342663)) (node (lf 6936696433977169445004) (lf 12685058205) (lf 495453140528414790) (lf 13087506460)) (node (lf 25841275035655) (lf 963883583311200390) (lf 1941737) (lf 12080578612)))) (node (node (node (node (lf 1204359) (lf 15435874368) (lf 1204359) (lf 1204359)) (lf 127005875298439) (lf 1679555) (lf 1859795)) (node (lf 918828892453707908) (lf 7449485359) (lf 51132995624981) (lf 3178785)) (node (lf 1252047979033059334) (lf 34088551858198) (lf 53332690001999) (lf 3309923)) (node (lf 1297071879269613584) (lf 35738289143840) (lf 8121032805) (lf 1335363))) (node (node (node (lf 9463472261) (lf 1925187) (lf 9463472261) (lf 9463472261)) (lf 92919941079177) (lf 6241755149) (lf 1941725)) (node (lf 6493974569610265067656) (lf 1450033) (lf 47834326425623) (lf 3326247)) (node (lf 14698127515) (lf 8254873627) (lf 53332622934048) (lf 3219847)) (node (lf 1859747) (lf 5167947781) (lf 1925347) (lf 1335416))) (node (node (node (lf 2617434119) (lf 125358687682646) (lf 2617434119) (lf 2617434119)) (lf 10994736881380318609442) (lf 14966972615) (lf 3195139)) (node (lf 1220629) (lf 11879653521) (lf 6241869907) (lf 3277117)) (node (lf 2213753419977885646860) (lf 35738221912093) (lf 130307497435301) (lf 125353990062096)) (node (lf 99517145063557) (lf 6912860231) (lf 69826438094895) (lf 11275321384))) (node (node (node (lf 92918464454791) (lf 15301853284) (lf 92918464454791) (lf 92918464454791)) (lf 3020201997) (lf 14027432081) (lf 3244303)) (node (lf 117110136283283) (lf 33538661720085) (lf 53332555767837) (lf 3260747)) (node (lf 8117414157133615890572) (lf 69823350956091) (lf 135805726957799) (lf 125354795368476)) (node (lf 56627600613383) (lf 4765294601) (lf 1908913) (lf 13087719478))))) (node (node (node (node (node (lf 548869) (lf 126456051843126) (lf 548869) (lf 548869)) (lf 88859811084653856798556166) (lf 43985163288584) (lf 811091)) (node (node (lf 756683911430455428) (lf 983147) (lf 756683911430455428) (lf 756683911430455428)) (lf 12685025453) (lf 6107619411) (lf 3162391)) (node (lf 14295408773) (lf 103915996995749) (lf 14832853205) (lf 3178845)) (node (lf 14966841487) (lf 69823216672815) (lf 8781695141208057757862) (lf 10470015004))) (node (node (node (lf 873787397950718084) (lf 14227767363) (lf 873787397950718084) (lf 873787397950718084)) (lf 8486322024707295297670) (lf 1925327) (lf 16577781943)) (node (lf 13892722831) (lf 7449600047) (lf 46734747664404) (lf 3326241)) (node (lf 14496825492) (lf 135252682399922) (lf 12913153249393756520526) (lf 3260781)) (node (lf 10805813393) (lf 565315) (lf 15638257893) (lf 14362632278))) (node (node (node (lf 11074117765) (lf 1032259) (lf 11074117765) (lf 11074117765)) (lf 1044931881915957412) (lf 15906480325) (lf 69827243663455)) (node (lf 7674638256168252833928) (lf 26941055115281) (lf 51682885550102) (lf 3309867)) (node (lf 981886983818403986) (lf 16845873339) (lf 106993846205060452603936802) (lf 9663963152)) (node (lf 29139809902597) (lf 55531042021381) (lf 1639370194860736556) (lf 11274813480))) (node (node (node (lf 11208351879) (lf 14362329174) (lf 11208351879) (lf 11208351879)) (lf 1532079) (lf 16040714383) (lf 3293443)) (node (lf 46731190509573) (lf 3557187603) (lf 4501428942933745877018) (lf 3326271)) (node (lf 103914654638235) (lf 11658617006051033448476) (lf 1062977070777794724) (lf 10469269532)) (node (lf 125906229436549) (lf 56630687948871) (lf 16040911023) (lf 116560312827956)))) (node (node (node (node (lf 286739) (lf 12214845494) (lf 286739) (lf 286739)) (lf 127005338443943) (lf 647245) (lf 2056439)) (node (node (lf 86321394720901) (lf 1032312) (lf 86321394720901) (lf 86321394720901)) (lf 12684992653) (lf 14295916691) (lf 3293463)) (node (lf 117110136348821) (lf 846776247694688404) (lf 121510330736797) (lf 3342685)) (node (lf 122058542678158) (lf 12819292335) (lf 1908841) (lf 12080930868))) (node (node (node (lf 2483101701) (lf 786499) (lf 2483101701) (lf 2483101701)) (lf 26940786663433) (lf 1679437) (lf 8523833403)) (node (lf 44533509398537) (lf 12819226791) (lf 990910679573217476) (lf 3309861)) (node (lf 1269787) (lf 4228358203) (lf 14967038159) (lf 3244399)) (node (lf 303139) (lf 1614019) (lf 1925227) (lf 15302156388))) (node (node (node (lf 13221798021) (lf 125358553464916) (lf 13221798021) (lf 13221798021)) (lf 1044931881915941000) (lf 6376005711) (lf 69827176546398)) (node (lf 1812127763) (lf 11215908654132681342992) (lf 1108004270019068102) (lf 3260721)) (node (lf 51131384569883) (lf 9224227824150620029082) (lf 59930162520101) (lf 100065222246416)) (node (lf 55528894341157) (lf 125907840311429) (lf 1941709) (lf 117659019165736))) (node (node (node (lf 1122313) (lf 1925216) (lf 1122313) (lf 1122313)) (lf 1053944579064430754) (lf 5436465169) (lf 3178761)) (node (lf 10182981046450943836164) (lf 12282405043) (lf 16846119067) (lf 3211591)) (node (lf 103914386137229) (lf 12685107357) (lf 61029808365607) (lf 100066027552796)) (node (lf 8412526040113556504708) (lf 118211393151111) (lf 1958125) (lf 126455917625396)))) (node (node (node (node (lf 1204357) (lf 14362001472) (lf 1204357) (lf 1204357)) (lf 100617059360903) (lf 745551) (lf 2056419)) (node (lf 95118293049477) (lf 1433647) (lf 8043744303020015894674) (lf 3277083)) (node (lf 47832446984199) (lf 30239992635415) (lf 1826911) (lf 3342687)) (node (lf 53328528777233) (lf 35738356162593) (lf 8121032807) (lf 1335360))) (node (node (node (lf 4630683653) (lf 15435874371) (lf 4630683653) (lf 4630683653)) (lf 468400752277372936) (lf 6241755205) (lf 2056379)) (node (lf 2951695242168969052168) (lf 16040583343) (lf 990910679573102740) (lf 3227943)) (node (lf 1270064576834265106) (lf 4228341811) (lf 53332689952801) (lf 3342703)) (node (lf 1351843) (lf 1613893) (lf 1007723) (lf 1335403))) (node (node (node (lf 2617319431) (lf 14228062292) (lf 2617319431) (lf 2617319431)) (lf 483375) (lf 7449862223) (lf 572024230268092478)) (node (lf 12013707411) (lf 97318390276241) (lf 14564376788) (lf 3178813)) (node (lf 51131384602653) (lf 33539064504349) (lf 468429893160960036) (lf 116557896908816)) (node (lf 88255274414894044026257412) (lf 1026932878448541828) (lf 1957999) (lf 11275165736))) (node (node (node (lf 2751602697) (lf 15301697636) (lf 2751602697) (lf 2751602697)) (lf 3288702989) (lf 6510223377) (lf 3293453)) (node (lf 14295408787) (lf 12282388627) (lf 53332555816989) (lf 3162443)) (node (lf 8117288054694580748428) (lf 12684992669) (lf 495453140528414758) (lf 116558702215196)) (node (lf 56628003282983) (lf 1035941177349128326) (lf 1941713) (lf 12080627764)))) (node (node (node (node (lf 1335431) (lf 876608) (lf 1335431) (lf 1335431)) (lf 6715398561535624495238) (lf 1794253) (lf 1859763)) (node (lf 1216014783430647814) (lf 4228243495) (lf 46734814781461) (lf 3211553)) (node (lf 14563942549) (lf 30239925518358) (lf 69825498701911) (lf 3342691)) (node (lf 1297089471455658000) (lf 292768064666468384) (lf 66527500738601) (lf 1597603))) (node (node (node (lf 10000343173) (lf 1597547) (lf 10000343173) (lf 10000343173)) (lf 97318121824393) (lf 14027432133) (lf 1941693)) (node (lf 7674566190327676371080) (lf 35737416622121) (lf 52232641372183) (lf 3162411)) (node (lf 120407060603027) (lf 4501284810151336230938) (lf 53332622835744) (lf 3277179)) (node (lf 1351717) (lf 6778691653) (lf 2056427) (lf 1032227))) (node (node (node (lf 4764917767) (lf 126458199326806) (lf 4764917767) (lf 4764917767)) (lf 1433773) (lf 16040714439) (lf 3219847)) (node (lf 29139004465171) (lf 797232803100295312) (lf 8255152219) (lf 3309885)) (node (lf 3394345040695296950284) (lf 33538661785629) (lf 1062977070778040516) (lf 126453501706256)) (node (lf 125906229469349) (lf 5302181895) (lf 13503584176538450182222) (lf 100067638165556))) (node (node (node (lf 11342520455) (lf 15435915366) (lf 11342520455) (lf 11342520455)) (lf 7315234853) (lf 1728595) (lf 3293455)) (node (lf 10537312389) (lf 32988906012708) (lf 53332555702301) (lf 3293515)) (node (lf 14966841505) (lf 35738356211759) (lf 131407277777095) (lf 126454307012636)) (node (lf 30239724199943) (lf 7047094343) (lf 1071986469257216176) (lf 116560447045686))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1302319c5b70c65 0x1474260489187c2 0x1854195489387ce 0xbbc19343238646) (w 0x42c0ee83108657 0x225e24084c2912b 0x2266144828b02e9 0xc7a44dc6030ca5)) (q (w 0x131a44ec5790c12 0x7cc18d489f87c2 0x1b0c0ea825d070e 0x198432d86630d52) (w 0x1612450c0130cb2 0xc72451c6150c3e 0x182c26148a58c0a 0x22a6171831c914f))) (q (q (w 0x22ae17c82f70721 0x1342456c4810949 0x1ae2265c4cb0c26 0x17243f644d18e66) (w 0x22be2e4884e8d73 0x1302458c1090961 0x1cf437c48b38902 0x27c20c867b116b)) (q (w 0x1c9a33dc0070002 0x181c2ab47278e66 0x22e62e4855e916f 0xcf6272833d026d) (w 0x1304272c6030c9d 0x77c43c826e9177 0x194a45ec1b703b2 0x164443448bf8702)))) (q (q (q (w 0x230e34481189183 0x1dda462c1a50311 0x46a463c76d0212 0x40409148c98d12) (w 0x23360d281229197 0xa8615282a10635 0xc0a467c1a50315 0x170432248d185c6)) (q (w 0x193c1c548d389e6 0x1f0a1c5c60505ca 0x1ffa46ac7cd0212 0x215a46bc7df0212) (w 0x1a3a46cc7f50212 0x42442c46698cd2 0x1c5437f468f8fee 0x236e12e84190d8e))) (q (q (w 0xc2a46ec2110651 0x238607e88df85e6 0x57a471c379064d 0x19b436448e589fa) (w 0x122c25846c984ba 0x23a644d84c091cf 0xc9a475c2110645 0x18242ab48ed85ee)) (q (w 0x23c60d2812491df 0x1f9a345c7390d15 0x231e46381010206 0xc2a479c5110961) (w 0x19b434848f585de 0x9ba47bc1190d23 0x211401348f9850a 0x147c29f48458f7a))))) (q (q (q (q (w 0x23f61ba830a91f7 0x82c19148ff821e 0x6dc0dc824a9203 0x241624084a69207) (w 0xca2483c62d0ca5 0xca2484c6130c42 0x182c253490b85c2 0x1b1e363825c921b)) (q (w 0x243e24a813f09e1 0xca2488c89b0985 0x6ec3c989138c52 0xbbc47e49158372) (w 0x245e1ad830091fb 0x724182491985c6 0x247617183009237 0xe8248fc1930745))) (q (q (w 0xe0418d49218702 0x249606e81289247 0x14c2493c0ff0259 0x62422e84ed89da) (w 0x18e43114929831e 0x24b606e83049257 0x1302497c60b0601 0x22d439649318a3e)) (q (w 0x24d62f089338832 0x248c49bc605117d 0xe8a49dc51f1273 0x66c29f493d86b6) (w 0x250639c8660927f 0x9ba4a1c0130d86 0x190425a494586e6 0x251e18683110c42)))) (q (q (q (w 0x1bea4a2c36d1289 0x250620c80131282 0x4c32e865f1185 0x252617182fe8cbf) (w 0x128a4a5c2ef0619 0x1204498494d877e 0x4f428584f0929f 0x19141a8839e92a3)) (q (w 0x25562e9856092a7 0x9ba4abc2e30635 0x155a1b7c36f06ee 0xd2c1c849598392) (w 0x19aa4adc18f0316 0xbcc06d466b8cda 0x128c30385528cdb 0xe34144826e92bb))) (q (q (w 0xbbc195830d0616 0x237e07c88de92bf 0x9ba4b0c1c90465 0xe044ab496385ea) (w 0x13f407484a492cb 0x25a6302831a92cf 0xe8a4b5c1bf0605 0x16842ab496d857a)) (q (w 0xefc40d496f8392 0x25ce2e5855e92e3 0x8d24bac52d0999 0x198400949778b42) (w 0x182c25246618cc6 0x25e61df84a88cc7 0x632331c6630605 0xefc204497b8276)))))) (q (q (q (q (q (w 0x24ae248892a92fb 0x1cda4bfc3bf0fd9 0xefc40249818d92 0x194414e83a09307) (w 0x261e15e83a0930b 0x6e410c8963064d 0x2626177830892c7 0x19424c5c20f04dd)) (q (w 0x250c12e498d86f2 0x263e23b85409287 0x26460df83b70ac5 0x9724c9c6050601) (w 0x182418d46c38d86 0x265e3008552932b 0x9ba37dc6fb0831 0x13c21b8c37106d6))) (q (q (w 0x17242b04999827a 0x267648683029337 0x5f24cfc2890615 0xb8418749a1811e) (w 0x26962ea85609347 0x128a4d3c6050ca5 0x196400949a989f6 0x13f425246598cb6)) (q (w 0x26ae27e88ac8cb7 0x1dba4d6c4fd0a79 0xdf44c049af89fa 0x193c32982a70bc2) (w 0x26c6171831e9303 0x158a4bbc1c912ed 0x4e40bc49b387a2 0x26de04880c2936b)))) (q (q (q (w 0x1a4a4dcc2e10601 0xb8419346938e76 0x26f616d80c29377 0x24fa4dfc4770a7d) (w 0x147c3ee493f88ee 0x4e406d49c18f9e 0x123c17b80fb1387 0x26ae07489aa938b)) (q (w 0x3124e3c081017d 0x4f40bc49c9810a 0x273609c81889397 0xc024e7c1a90255) (w 0x122c26649d181d2 0x275616583a293a7 0x22d620c88b50e21 0x23c4e3452b8a56))) (q (q (w 0x276615880ac93af 0x3124edc1990a79 0xb744e449dd8352 0x277e0d487649393) (w 0x12ca4f0c3b7096d 0x18242aa49e38916 0x195a4f3c30313cb 0x15d24f4c5750c02)) (q (w 0x3124f5c4c50c0e 0x124c26749ed814a 0x129a4f8c62913df 0x12ba4f9c3bf116e) (w 0xedc2b249f58796 0x27e64b884a693ef 0x5f24fdc06b0651 0x176c46d49fd8516))))) (q (q (q (q (w 0x181c2bc49ff8bb2 0x280e2a485849403 0x128a502c5d70af5 0x7c41944a0787f2) (w 0x4ac01f81269413 0x282e08384b0807f 0xc42506c4f3096d 0x29415d4a0f8202)) (q (w 0x284e30d830a9423 0x131250ac2190649 0x4ec1a74a179402 0x28661db8556869f) (w 0x131250dc13b02f1 0xab447c4a1d87c2 0x287e032858891f3 0xc22510c1090965))) (q (q (w 0xedc2064a238c3e 0x289e30f830c944b 0x2882514c6250b19 0x19ac0094a218916) (w 0x169c31285888cd7 0x1dc2064a2b8a92 0x28be052818e945b 0xca2518c1e70619)) (q (w 0x28ce177832b055e 0x28d6307863704de 0xcaa51bc5450aed 0x267c1864a398c4e) (w 0x28ee2e48564933f 0x188a51ec3790645 0xac40c74a3f868e 0x5f2158c38f0646)))) (q (q (q (w 0x15142bc4a41808e 0x1912522c3e11487 0x28cc4af4a478c56 0x18c03380bc92bf) (w 0x292e18989149493 0x160a526c3b700a1 0x175c2c64a4f8a92 0x294e02184b294a3)) (q (w 0x7b252ac6170ac9 0x276252bc0470516 0x6dc52b49d980ce 0x8960dc822494af) (w 0x17b2110c1b90441 0xec41fb45ed8b76 0x152e1da854a87ef 0xf4a1fac3b107e9))) (q (q (w 0xecc24b43d3875e 0xf561d783d4892f 0x87a1ebc3af07ad 0x6e4113421f8372) (w 0x88e0dc8222844f 0x7a20f6c1b703d9 0x6dc0f741e9836e 0x7ae0db81ea83df)) (q (w 0x23e2510c4d51441 0x16c42e148f9836e 0x171e2d885c68b87 0x8122e2c5b10b89) (w 0x6c410442058362 0x81e0d882068413 0xf22176c1b305d9 0xea41f543c9874e))))))) (q (q (q (q (q (q (w 0x74e0d781d287d7 0x177a2f1c5b30bc5 0x16cc2f045df8b66 0x151e2da85468bc3) (w 0x75a0eac1af03a9 0x6ac4eb41d7835e 0x29162c98a4493af 0x27fa4b1c62712c5)) (q (w 0xb8c1c549ff8b66 0x22860d788a08717 0x4a333c6670025 0x1994009465d8cba) (w 0x199635f825c8027 0x97235fc6c104b9 0x1b54176425d8d8a 0x1b0637b841885db))) (q (q (w 0x1062362c6f90831 0x1bfc20c46d58dfa 0x106638084188def 0x151a37cc71b0a8d) (w 0x1c742a346fd8e3e 0x151e38c85468dff 0x18ca380c73f0c65 0x1d0431947198e86)) (q (w 0x1b8e39d86e28c67 0x1aca343c73b0d0d 0x1cec33246b38e76 0x1b0639d86c08ccb) (w 0x1aaa2a3c73b0a8d 0x1cf436c46ab8e7a 0x1c2639e87088db3 0x1afa32ec73d0cb9)))) (q (q (q (w 0x1cf436246bf8e7a 0x1ab639c86ac8d8b 0x1baa35bc7390d6d 0x1ce437846eb8e72) (w 0x1be639c86f88de3 0x1b3a38dc7330e61 0x1ccc37946cf8e66 0x4e39980128de7)) (q (w 0x1b5212ec73304b9 0x1c5433946d58e66 0x19de38a86768ce7 0x1a6233fc7150cfd) (w 0x1c5435246998e2a 0x1bb638a86ec8d4b 0x1c32382c7150e09 0x1c54333470d8e2a))) (q (q (w 0x1bde38a86f68ccf 0x1ac2373c6e90dcd 0x1ba434d46b18dd2 0x1af637486bc8d37) (w 0x1a1233ac6e90ce9 0x1ba437046858dd2 0x19e637486788dc3 0x1b4a353c6e90d4d)) (q (w 0x210401346d38dd2 0x108e21180268dd3 0x9a1d9c3b3004d 0x1e6c01343af875e) (w 0x1c7641f80268e2b 0x9a1d2c3a5004d 0xed401343b18762 0x107620e8026876b))))) (q (q (q (q (w 0x9a214c429004d 0x20d4013471f8f96 0x1cce41480268e63 0x9a39cc813004d) (w 0x20b4013473b9092 0x1cfe3fe80268e7b 0x9a3a0c839004d 0x1f9401347439062)) (q (w 0x1d563aa80268f37 0x10b2013c775004d 0x1e7c2164025804a 0x6e00d842c8eeb) (w 0x1dd2010c0210859 0x1ee4374442d8f72 0x152e0de854a8dd3 0x1c7238ac1ad0e29))) (q (q (w 0x1e741d2471d8f6e 0xed60de83b4874b 0x1bfa37ec1b50df9 0x6d42a346ff836a) (w 0x1be60da86f88a8f 0x1cc238fc78b0e3d 0x1e8c39947318f5e 0x1ce63cb87388e67)) (q (w 0x1cf239dc7c10e75 0x1e4c39f473d8f4e 0x1d063d987408e7f 0x1e6a3a1c7ab0e85) (w 0x1d243aa47758f1e 0x9e3b480268e93 0xc0a3aac9630645 0x7244f3479b8c12)))) (q (q (q (w 0x1ee60e485588f3f 0x7243e5c8ef05fd 0xb9c17289428fcb 0xc1418081c70ffb) (w 0x267c02081ec9027 0x944224829861a 0x20b6444801b0042 0x84c418c6270b11)) (q (w 0x77c179830c906b 0x20fe07484a69073 0x1982420c3e10fdd 0x130c263848907c6) (w 0x258e1df887c9093 0x21f24f3c1dd0619 0x16744024a598b3a 0x29762ce884e94b7))) (q (q (w 0x297e48482110765 0x1612530c59d0fd9 0xedc25a4a638426 0x18a4524832894cb) (w 0x16342eb86509493 0x2f2533c6170c56 0xc22534c2ad056a 0x120c4a04a6b8096)) (q (w 0x6fc2ab4941890a 0x128c06e86070622 0x24341804a6d8952 0x7dc0fe894294df) (w 0x241e28d890694e3 0x133a067c0cf0265 0x7ec51b4a738c32 0x6c40d7823294eb)))))) (q (q (q (q (q (w 0x14b4248895094ef 0x124c06d49518c6a 0x4e453dc2f314f3 0x13d420c4a7d81f2) (w 0x2a06175831c94ff 0x128a541c0dd094d 0x146c29e4a8589ea 0x14f2544c4f5150f)) (q (w 0x182c18e4a8b89e6 0xd9c12e86dc951b 0x2a1e27b8a86951f 0x15e2548c4490139) (w 0x14b44164a9383f6 0x9439c4a958a5e 0xc7a54bc01b0042 0x8439d4a9983f2))) (q (q (w 0x12c254dc88d0036 0x1241eb4a9d81ba 0x5f425a8449153f 0xba43064aa1821e) (w 0x2a9629784ca9547 0x2a9e14d829d0ca1 0x2aa61d583a70945 0x2aae14d829d0ca9)) (q (w 0x16cc3284aad859e 0x18a42674aaf8b6e 0x1b0439185c69563 0x16c413c84351567) (w 0x2ace2d88ab2956b 0x25a45534ab784f2 0x193a4b4c29b0532 0x19943654ab98bc2)))) (q (q (q (w 0x2af601b85589577 0x171a55fc22b0635 0xe3c5084ac184f2 0x268e0df89a29423) (w 0x1942561c5b50aa9 0x15e2562c62f0bc2 0x6bc11a4ac78c12 0x17c2bc4ac98362)) (q (w 0xa7414c8a369597 0x2b3e2a28554959b 0x129425483c51281 0x115c2ba4ad19552) (w 0x1745654ad388a6 0x2b5601b85569597 0x2af256bc5450aa5 0x25141874abd8396))) (q (q (w 0x2b6e23686fa95b3 0x2b7621b843b0ab1 0x1caa56fc6290659 0x2b862d88ac10d92) (w 0x2b8e2db85b30c9d 0xdf4572c62f0ca5 0x2ba621d855295cf 0xe72575c5451595)) (q (w 0x11443274aed86a2 0x2b0a577c5210a7e 0x11b42054ac38b62 0x2bce02783ae95e3) (w 0x8d257ac4770819 0x843984af7806a 0x194a57cc01b004a 0x6dc5794afb86f2))))) (q (q (q (q (w 0x2bf628b84ca95e7 0x257254bc821152d 0x2bf257fc431086a 0x1cbc2f04b0187b2) (w 0x2c161d088109607 0x2c1e2d885b50aa5 0x58a584c62f0ca1 0x5b40614b0b826e)) (q (w 0x29c23d80c2961b 0x2c462eb898c961f 0x11ec2f283ed08d1 0x1d12589c52f014e) (w 0x7c41964b158a22 0x2c6639b85e0962f 0x2c6e15f82c50d8d 0x161258ec3830741))) (q (q (w 0x1cf258fc5e70432 0x218c012801b0042 0x2c8e23985409643 0x1332592c37f0741) (w 0xd541ce4b278c52 0x2cae23f84a29653 0x20b2596cae711b5 0x1912597c5130a16)) (q (w 0x2a542654b318c6e 0x24de49b831c952b 0x226a599c5450aad 0x11141eb4b3586f2) (w 0x102259bc4b10966 0x2bca59cc4b3076e 0x6c1eb4b3b8042 0x12c42598445167b)))) (q (q (q (w 0x148428d86f6967f 0x2c9615f8b249683 0x2d0e290851b0df5 0x14fa5a2c6051245) (w 0x175c32a4b4788da 0x11dc27985409693 0x2a162418a849697 0x2c8a5a6c2e90635)) (q (w 0x9454d4b2389f6 0x14bc54b4a9b911a 0x11d42a04b4f8a5a 0x6dc184447589f6) (w 0xf642694b518376 0x134c30e858896a7 0x24de1c0893696ab 0x2d5e0d881b31245))) (q (q (w 0xc2a2a5c5bd0a95 0x7ec1194a6b94d6 0x2d6e289817c96b3 0x5f25aec4930765) (w 0x2940614b5f8126 0xe3c50a4b6185aa 0x2d8e05080bc942b 0x2d9652b8621061d)) (q (w 0x14fa5b3c2f3061d 0x2da6236840508a6 0x81a5b5caa9104d 0x111c1eb4b6d8d6e) (w 0x2dc61ee840496df 0xb325b9cad30a7d 0x80418d4abb9576 0x80c18f4b7586fe)))))))) (q (q (q (q (q (q (q (w 0x1144226857496ef 0x1ce25b9cb7316f3 0x31406380a1011e 0x2df639685e296f7) (w 0x2dfe1d483a70809 0x2e06062803d0185 0x15fe2bf845f07ed 0x2725c1c117040d)) (q (w 0x2e1606180c5007a 0x194a5c3c1991359 0xf843ea4b898a2e 0x2e3603283f69717) (w 0x159a50fc063143d 0x294432a4b8f8b96 0x2e462e0855294a3 0x1c7a096c0810259))) (q (q (w 0x24242674b9380f6 0x133422e83f6972b 0x2e6624984cf172f 0x1f525cdc07b139d) (w 0x156c0f64b9d8b2e 0x289c2b14b9f809e 0x2e8e4cf81ec9743 0x12d25d2c5d50c89)) (q (w 0x28044484ba7891a 0xde419181f11753 0x17340f185609757 0x3cc07f871e975b) (w 0x2ec62a48560975f 0x48a5d9c4811121 0x133a5dac0ff0102 0x7c45224bb78916)))) (q (q (q (w 0x2eee0f883229773 0x1bea5dec27f1565 0xefc2ab4bbf8d5a 0x2f0e15582229783) (w 0x138626d84e10949 0x211a5e2c5490c45 0x7ec18f4bc78702 0x249e04189269793)) (q (w 0xc4418582f315e5 0x147c5c34bcb896a 0xd445e3839c979b 0x16742a94bc78c8a) (w 0x2ae055818e979f 0xc425e8c59f0aad 0xea44984bd383be 0x1b0a5eac8470756))) (q (q (w 0x22a41a9811b0d16 0x44006883b0f32 0x2a8e19a8aa297af 0x18325ecc3ad0756) (w 0xeb41d58bdb85c6 0xeac1d484c497bb 0x9400d83a497bf 0x2f8e074891697c3)) (q (w 0x168c2044be585c6 0x133a5f3c3a70752 0x7245e84be98c4a 0x2daa5e8c3ad074e) (w 0x2a4a5f5c77309fa 0x20da5f6c3ad0752 0x14443224bef9486 0x2fce315860c97e3))))) (q (q (q (q (w 0x2a3a5fac3ad0756 0xe744b48bd904ea 0x1bc2044bf78742 0x2fee1c0839a97f3) (w 0x2ff6266845d099d 0x48a5ffc4fd1551 0x300e0d48c01810a 0x12ca602c3810739)) (q (w 0x17fa603c4b1088a 0x166c5f64c098bce 0x303616583a09817 0x158a607c3ef0995) (w 0x7ec49d4c1187aa 0xb7405089dc9827 0x1fc23584770ea6 0x305606e830093bb))) (q (q (w 0x13be31b84ef028d 0x9d427e8bd7151d 0xe74554896917b2 0xe0441d87990742) (w 0x305e08188f297af 0x15040af84770115 0x1f8c07888b109e6 0x1b1c341867706b6)) (q (w 0x25a45ec827504ba 0x20ec3cc83a1073a 0x4bc2088011000e 0x209c26a848b0702) (w 0x122c26a8c170ee6 0x22e4158bd7104e 0x3c624584d5182d 0x1c6c151856b0bc1)))) (q (q (q (w 0x1814346831b16fe 0x24dc32986550236 0x209c55485350a72 0x22c0cc877301e2) (w 0x4400684150702 0x492045c8471056 0x57e1d383ab1506 0x1fec5ea808b1021)) (q (w 0x13cc0c9853c8117 0x1a0e235853a8ad7 0x2fda045c08b105d 0x22c61c0883b0f32) (w 0xc3248cc0dd1231 0x302c3e44a8383be 0x2aa62d385ad106e 0x2f8253dc0f514f5))) (q (q (w 0x158a5ebc83d0042 0xea42044bd98a92 0xe0418e4be1874e 0x41c07b83a497ef) (w 0x11f404980c69817 0x20ec3cc8aba9833 0x20ee0df85668f33 0x1f8c06e88d11552)) (q (w 0x13543fd8a210966 0x276c4084abb8916 0x276e41784cb0a2e 0x24f2554caa90ff5) (w 0xaf440887e30332 0x11641d285ff14f6 0x2aa44ed83ef08be 0x22c2e48abb07a2)))))) (q (q (q (q (q (w 0x14443b984f3105e 0x14342838bd709aa 0x2fb4589883693b7 0x1d4c395867500f2) (w 0x2dfc13f84770b8e 0x16742a98be10aae 0xeb41d3800d000e 0x1fec421882f0822)) (q (w 0x141c5eb89db1066 0x2f5441744118a1a 0x276e0cc839c8ceb 0x1044554c6751055) (w 0x1fc04183a48823 0x104425188269577 0x10461d383ab09e6 0x2f3a5f6c21f0b09))) (q (q (w 0x170442183ad074e 0x10445fa8644979f 0x2f3e5e787fb05c6 0x66c3ccc2730f31) (w 0xe741cd82ff17a2 0x1dcc317836f052e 0x20f43ce89d117ba 0x211c1c082e3105e)) (q (w 0x2f3c1a887fb1086 0x122c60a84b093a3 0xd444e8882709aa 0x19d44158411179e) (w 0x274640887fb05c6 0x22c60c988b1108d 0x5241ba810102f2 0x27443f184110116)))) (q (q (q (w 0x2ffc4174bcf8ff6 0x42426a88e697ff 0x2fac5e78810982b 0x27443f18c15104e) (w 0x20ac208882f1066 0x22c440849d18cea 0x1dcc06e837502f2 0x30544138bff094e)) (q (w 0x22c1d383ab05f6 0x1fec33a882b0822 0xa6411587988117 0xe044b2819b0736) (w 0xd4440882ff178e 0x2fd442386450c5e 0x22c3f182e317ba 0x172420887fb105e))) (q (q (w 0x12444ba408b93a2 0x19d61bc832c8823 0x1e6604586290821 0x2f5c22c845b0995) (w 0x275c3b947998f32 0x2f9c03b883f0ea6 0x7840f387c90fc6 0x11842b18827074a)) (q (w 0x1874245849307de 0xe9c1d584cd0996 0x1fee04586291086 0x1174267861d1171) (w 0x1fee04586290ff6 0x11dc3b981ab0ea5 0xe9c1d48405135a 0xbd447c483f8326))))) (q (q (q (q (w 0x92c12683290646 0x168c41b87c90426 0x22c6045883d0b2e 0x209a0afc83f02bd) (w 0x13a4417815f095e 0x2f5c24884cd0a2e 0x210c45887990ff6 0x12ba0afc08b0c52)) (q (w 0x129a3ccc48b0a1a 0x209c1d383ab124a 0xca20afc15f0f32 0x84c55d879985ee) (w 0x165c2d188370f92 0x1bc5f087fb8116 0x22c314884302be 0x249606e896a82bf))) (q (q (w 0x20bc0af8bd51055 0x25d6313883682bf 0x1dc09581a90ea5 0x16b43e48be100de) (w 0xe8a0afc15f0b1e 0x17342b347538336 0x169c2a488b893a3 0x2f3e06e8122978f)) (q (w 0x2c123fdc7fb1161 0x48c191819306f2 0x19cc35d48b18116 0x8bc057820500f2) (w 0x22c189800d000e 0x3740f882a31162 0x129c2bc857516fe 0xeac1d48be100de)))) (q (q (q (w 0x1e2cb83ad074e 0x15d4057c2a30bc5 0x464346871b0af2 0xeac20a83a9098a) (w 0xc4c1d68011001a 0x20ac49885970116 0x1c41384d5105e 0x157a003c3ab0752)) (q (w 0x1c0af400d8bde 0x1e4218bc7106e 0x278a008c21317dd 0x57e5ea882b09aa) (w 0x194095856b095d 0x133c28b815f1816 0x18a426a848b099a 0x57e5ea882b0116))) (q (q (w 0x3743f188fd0ee5 0x2dac2538bd109fa 0x209c04583a70756 0x105400887c8882b) (w 0x7c42ce808b0752 0x91415e88b08023 0x129c2ab80dd037e 0x1f2419482f71576)) (q (w 0xe9c1d584150022 0x1674413808b075a 0x20ac045862902be 0x210c003883317aa) (w 0x84c1944007905e 0x57e084830c8023 0x1056021804d0251 0x18a403180651729))))))) (q (q (q (q (q (q (w 0x19ce31489d28ad7 0x1fea41bc9b9064d 0x22c2c7859712ea 0x22c626a8aa88ff7) (w 0x302c5e889dd0f91 0xf2c603853f1066 0x14bc3b98bd70332 0x1334078852d0a2e)) (q (w 0x24c441586290916 0x22c1d583a9108e 0x1e458882f000e 0x257c49886291055) (w 0x1c3f18109108e 0x20f43ce83a9105e 0x210c408808b0756 0x14cc41f8122800f))) (q (q (w 0x129c2518b7f01ba 0xe9c1d58be100de 0x210c3fd8007104e 0x1dce2798644800f) (w 0xc32003c007105d 0x8223fdc1df01ea 0xa2c0f4483f8d6e 0x11e438286ba9163)) (q (w 0x25d60ef894a8e0b 0x8400d80250e65 0x41439949b990aa 0xfcc5ae49d381ea) (w 0x277631284cb099a 0x2aa607980ff0e65 0xc260ef82f10611 0x2aee10782d30499)))) (q (q (q (w 0xfd2582c6270649 0x2dae2c285870c4a 0x2dfe21d84db0831 0x2e561c2838711b5) (w 0x1dc25e8c04f03d1 0xa8c1024bd586ea 0x20d25ebc5750af2 0xdbc5984bdd8a92)) (q (w 0x3ac3354be184de 0x2e941374be781c6 0x2e961c7838d128a 0xc025f5c34104dd) (w 0x135c09347fd8ffa 0x2fd61fc853a97df 0xe432f4bff8982 0xc0418282e305ce))) (q (q (w 0x16a45ee465f8942 0x45c54c81d497bb 0x1b1c36186670d5a 0xc7c03084c49817) (w 0x6a40914c1b822e 0x1d1c0428788983b 0x1e244ba87ac983f 0x28c2610c5990b22)) (q (w 0xf842bc4a31820a 0x279a611c1b50362 0x6bc5e049e78222 0x28843d24c25836a) (w 0x155c61187a1076e 0x16ac3d687b1184a 0x163c0da81af0b5a 0x12a427e8766984f))))) (q (q (q (q (w 0x18a44af80dd0202 0x15e461183fd0f4a 0x1ed40d685a70f62 0x6bc0d88235036a) (w 0x30a661387890b1e 0x163c6148c250f59 0x12d4309895e9853 0x1e9428f853d09e6)) (q (w 0x267c0cc8b9f1442 0x4240af87670f2a 0x6b461487a111fe 0x1efc61382ef0f6a) (w 0xe3447c48ff8f52 0x1fc191824d0496 0x3d408287150422 0x1e9247fc8ff0f6a))) (q (q (w 0x1ec461086291846 0x23fe3dd88ff0c4e 0x23fc3da81ad12bd 0x3d40828714835b) (w 0xca410881ad0f6b 0xc8a0d6c2ef11fe 0x280a47fc20b071e 0x189c50a4c218432)) (q (w 0x309e3b984a2942b 0x1eec0d685a30f11 0x13f41fe84a89853 0x1d9c3d885790f52) (w 0x424080821d0f42 0x8d40da80dd0f6a 0x1e2461481af0362 0x1ed61778329035a)))) (q (q (q (w 0x1e541ce83510615 0xde43da81230326 0x8d403782ef0656 0x1e2461481af0362) (w 0x308c3d841ad835a 0x6b431486270f4a 0x139426141ad9852 0x308e2b5812a8f6b)) (q (w 0x6b60d68b570f21 0x19125abc6210619 0x13cc29d4c2986a2 0x1e540d687be9857) (w 0x30b622383d4835b 0xfd2617c9330bc5 0x48a618c58508be 0xbdc38a4c3380fe))) (q (q (w 0x30cc09183290106 0x8d261ac6270426 0x16746124c378b46 0x30e61ad82fe984b) (w 0x30ee24c84b917dd 0x6bc0d8806f186d 0xc0a61bc7890246 0x6b43c681af0366)) (q (w 0x69461d80dd187b 0x12043d489670ece 0x24b261dc1ad0f1a 0x186425a492d86a2) (w 0x278606e89e0987f 0x123c620c14301b5 0x311616889ec9887 0x25943df4c47810a)))))) (q (q (q (q (q (w 0x6b43c681b10f2a 0x312e316860c9893 0x31360da81b3090e 0x313e1ca81191221) (w 0x147c007800b0a7e 0x314e219850498a3 0x31446298c4f0a79 0x1c3c3df851f189a)) (q (w 0x3bc34086850d0e 0x30f417f879506b6 0x140d98c490f52 0x30ec0d7800f0016) (w 0x24c2002c1ad0f1a 0x2e577844d0c06 0xd3a007c6271841 0x84c1fb4c2185ea))) (q (q (w 0x168c3dd4c3b88ba 0x313602783d49893 0x1912627c06f0819 0x6cc279849d17e6) (w 0x300c61b41b5836a 0x150423b8747034a 0x29dc60f449d8f76 0x64c1cc819b0246)) (q (w 0x1d9c06e87a9093a 0xbfc1a881b501d2 0x1eb42e481b3035e 0x1e343ca8c3d184a) (w 0x13543d087bb035a 0x12723a3c0050f4a 0x1ec43c48c350326 0x6d43a385970b46)))) (q (q (q (w 0x248c17f879106a2 0x3a43d687670b92 0x1e5461e8c2501ba 0x6bc0d981b10f7e) (w 0x1e840d6878d0f76 0x143d287a909aa 0x133461d8328836b 0x1c5424989f105ee)) (q (w 0x18a4094856b0106 0x6cc0d889230f22 0x1e540da80050f4a 0x163df8c3d01ba) (w 0x6c60028c490f11 0x2b2403781b50251 0x143c4830301ba 0x6bc0d6878d0366))) (q (q (w 0xeb437f40058362 0x6be1d686f8835b 0x151a0d8c3ad0df9 0x4244e941b3875a) (w 0xeb62c88a42836b 0x237224ec629176d 0x16ac55d45478c52 0x16c62d88b7e8df3)) (q (w 0x299a37ec591159d 0x165453a46ff8c1e 0x1d1e31484d28e2b 0x162a3b3c1a716f5) (w 0x1fea2c3c5870c22 0x10cc57f458b85e6 0x1e360e488d08f13 0x25045f38a7f0945))))) (q (q (q (q (w 0x1024239846d00e6 0x1e4600280eb080a 0x1e5627a84fb0831 0x2cea3d0c54512b1) (w 0x168c5ce47a5804a 0x32c56589428f53 0xc0c17f829b065e 0xb8c4ab831f0466)) (q (w 0xbfa3d6c00503f6 0xb8c3d6823304ea 0xb418147ad83f6 0xc4c04582e30f5a) (w 0x15140fd8595046a 0x1c5638a85b30392 0xc0a3d6c1b10c19 0x152c31147b183a2))) (q (q (w 0x1eee0fd8a448a97 0x1e523dfc4451899 0x144a684a717ce 0xcbc198831a8ff7) (w 0xa6c4ca857691bb 0x156c1eb4943853a 0xf842ba455b809e 0x29924cac54512b3)) (q (w 0x274e260840508fe 0x12924f8c87915f1 0x15c1024a438c0e 0x1fc108824a94cb) (w 0x1b14388852894cf 0x29de423888b14eb 0x63c0c881a5028d 0x2aee175831e94ff)))) (q (q (q (w 0x1a040764ac9822a 0x75a57cc0050cb2 0x4140964aff84e6 0x4245d1815e9677) (w 0x154c13f85c696f7 0x2be25bfc6070aae 0x2faa5cec115022e 0x5dc0bc82b5051e)) (q (w 0x46a5d1c18d119e 0x2fae18e831b00ba 0x132a5f9c06b0995 0x148c3274c1f80ca) (w 0x22943284c258c5a 0x148c29288da986b 0x16742024c37800a 0x30f630e84b49877))) (q (q (w 0x312629f84330a79 0x27fa4c0c0051301 0x1440949ff800a 0x29c60028a709027) (w 0x4a32cc0050cb1 0x1432e4013800a 0x250600289408cbb 0x1982335c0050cd5)) (q (w 0x143334661800a 0x1b1e00286c68ccf 0x1b0a364c0050d91 0x1433246c3800a) (w 0x1afe00286be8ccb 0x212212ec00504b9 0x145684849800a 0x2cb60028b2c95a3))))))))) (q (q (q (q (q (q (q (q (w 0x2c6a46dc00511b5 0x145474b1b800a 0x2b860028ae0951f 0x197a5cac0051729) (w 0x143fe465f800a 0x2f9e0028be68ffb 0x2192002c0051815 0x3cc4224c0b89aa)) (q (w 0x1fc108824c98a3 0x199c35d820698ab 0x316636a870a98af 0x199c3634c5b98a6) (w 0x317e1f2857898bb 0xf8c2f086610e5d 0x3186448893108aa 0xf5a631c2c911b5))) (q (q (w 0x228c1944c658b92 0x84c2d4858498cf 0x17b42ff4c698a92 0xa3414285fe98d7) (w 0x75433386ae851b 0x1b0c35b820498db 0x31c628f865498df 0x9400d80210e85)) (q (w 0x19ac20c4c7390de 0xe8c1bd8b1a98eb 0xf6c2024c77873a 0x18242bb4c7988da) (w 0x7241814c7b863e 0xa4c148817c98fb 0x262e0dc898a8527 0x307c0924c7f8b0e)))) (q (q (q (w 0xc0401a8c6c9903 0xbf42ac4c6d85fe 0x320e1df859d094e 0x321629283db0981) (w 0xf841f18be70361 0x230e32e88c2990f 0x1622644c1cf05fd 0x322e312821507e6)) (q (w 0x2502646c0cb15f1 0xf042a084a508da 0x146437d4c8f8772 0xa742f04c918a3a) (w 0x32561dc8c749927 0x12d2008c6270021 0x18244b74c978222 0x84c2c64c998606))) (q (q (w 0x157c62685609937 0x32762de85b90842 0xfd2634c62718d1 0x159c43c4c9f80ca) (w 0x298e3138a629943 0x8b409180dd11a1 0x160a651c06f12ae 0x16ec652c58500d6)) (q (w 0x27ec2c64ca78b7a 0x32a62de85bb043a 0xc6a655c3bf094d 0x7ec11b4cad83f6) (w 0x32b61718cac995f 0x27da658c11718e9 0x16e411c840d037e 0xc8c40549f78b7a))))) (q (q (q (q (w 0x32d6192880a9967 0x16fc24586290c45 0x32e61778cb78b7a 0x2c6265dc3d90b0d) (w 0x2fc43c14cbd8d92 0x330602683d4997f 0x330e2b08bd10abd 0x33162de85b904c6)) (q (w 0x1832663c0e310a9 0x3fc0914cc9835e 0x23b647686e89997 0x1ba2666c1150985) (w 0x29fa667c0f5020a 0x29fa668c01d00d2 0x51a669c01d00ce 0x21e266ac10101ea))) (q (q (w 0x3dc0944cd7877e 0x336e034895a99b3 0x16e41db83bf1941 0x3744a587f29943) (w 0x250433584a701c6 0x11cc542846d0832 0x135442a8ca1080a 0x8cc0398075037e)) (q (w 0x20f42d785a3046e 0x109c1fa4ca187b2 0x1f6415e8ca119bb 0x87c0f8888910de) (w 0x16f42c28269194e 0x334466e4ca18b76 0x189c31283910a62 0x10ac213826d1942)))) (q (q (q (w 0x69c0a34ca184d2 0x19c0c78ca78322 0xe4410f8531003a 0x160c2c386270c4a) (w 0x10ac213826d0b76 0x9a413182df0b7a 0x1a46538cda99bb 0x9b41c8842b003a)) (q (w 0x7c400ecb6b04d2 0x16ec25c893b0a62 0x21bc2de842b084e 0x3374410826305be) (w 0x24ee134880b111a 0x218c31283f317d9 0x16f413485bb1276 0x1bc4e7493b99ba))) (q (q (w 0x1f6415e85a3046e 0x9a413182df1112 0x16140f88cdd1942 0x16ec2de893b0c4e) (w 0x24ee1ba878285bf 0xb7a4e7c2ef16f5 0x2dee2d582df8bfa 0x161410989211015)) (q (w 0xaf428f88630c4a 0x20842de85bb05be 0xb743b04921911a 0x20844908bed8336) (w 0x21bc16f85ab05be 0x21e445e85609243 0x16f42dc826d04d2 0x16f42dd8a62917b)))))) (q (q (q (q (q (w 0x109c00e858694c7 0xe041d0819b0ec2 0x2dec4468a631016 0x21bc15e85bd0b76) (w 0xc6a00ec2df1042 0x740f88ca1934e 0x202c490888d0702 0x20845bd82df14c6)) (q (w 0x24860808782803b 0x298a653c3811119 0x23a266dc80b0b56 0x298c405888d0702) (w 0x20841f9886316f6 0xf6400e851705be 0x1ad413d86be99bb 0x24e649c888c99bf))) (q (q (w 0x7c400e85171042 0x18942dd85bd0b0a 0x33741fa8cdb16f6 0x326a66dc2df084e) (w 0x326e2de85bb0c4e 0x2dee2dd8b7b0b0d 0x202c5bd81f11271 0x145c16f88211936)) (q (w 0x21ba00eccdb003a 0xe8416fc82117da 0x24e641082bd0702 0xb7c28f87730a79) (w 0x16e42df835110de 0xaf41cd862910c6 0x28f449c880b1042 0x12d216fc9391016)))) (q (q (q (w 0xb7c44649399432 0xd441ad8cbe85bf 0x32d250cc5b90b7e 0x6fc17f82e105c6) (w 0x16e41cd83790ac2 0x2dee41082bd0b7a 0xb7c5bd8a191939 0x20f45594b7b9042)) (q (w 0xf745bc8c3a97db 0x22042a2859117da 0x12a4241843b003a 0x155c2a982fd094e) (w 0x7444085450b22 0x208450c885506b2 0x286442a83bf17db 0x2dee5bd88791042))) (q (q (w 0xde41918ca71015 0x208415e8b7b0736 0x32d607587b096f7 0xca265fc4bf0641) (w 0xd40e94cdb85de 0x338624384c099bb 0x338e13d82810aa9 0x654672c8cb0f05)) (q (w 0xe840c982dd0ec2 0x1fcc41082bd194e 0x339c66d880a99cf 0x339e5bd87f305be) (w 0x1e0c0ca80850ec1 0xe841a883110202 0x336c4058ca70736 0x2dec3f98ce70486))))) (q (q (q (q (w 0x90e41082bd05be 0xb7e1a983590d91 0x22225bdc89b1121 0x13cc34142438486) (w 0x32ce1bc8cb28d07 0x339e0fd8ac71245 0x2154674c3bf0f41 0x1fcc6628a1910f2)) (q (w 0xde456f8ceb85de 0x166415e83a30742 0x208444482430fb2 0x21e2676c01d1102) (w 0x1fcc66282ff0392 0xe5456f82e105de 0x2082677c7d906f2 0x1f6400e888119d6))) (q (q (w 0x33b4677839b0652 0x1f642cc82bd0c52 0x220441088890486 0x19744644ceb803a) (w 0x1cc03a82eb1193 0xe0465783211246 0x12e4675880b03f6 0x22043ec8599107a)) (q (w 0x20844448243003a 0x71c11c4ceb857a 0x339c659889a99db 0x218c28f83e11122) (w 0x22242cc886f19d6 0x1f6400e88811042 0xf845d442438486 0xfa408b8a169753)))) (q (q (q (w 0x90e121888c942f 0x1ba2490c1991241 0x3cc6014cb381e6 0x33be35686c299d7) (w 0x2b1e0fd8ac70635 0x24c2678ca3d1135 0x64c1d04cf39136 0x133c5c6812499eb)) (q (w 0x33de07188c2971b 0xe046738cbf1941 0x17f41214cbf83f6 0x18c11f82228487) (w 0x884035849c847f 0x1ac2674cf98446 0x90411d856099f7 0x8ee12185bd0b72))) (q (q (w 0x28640df89890fe5 0x8841cd823306a2 0x130411d864d0fb2 0x15e42bd88790c0e) (w 0xaf413483e1148a 0x2084446824303e2 0x88600e88810b2e 0x14fc279864d12a5)) (q (w 0x1d8423b819b0a82 0x8ec43c8a3705ba 0x7c415e85b90b7e 0x165c410886f0486) (w 0x8ee446801d1102 0x218c11d84d519f1 0x90c00e82690442 0x254e36487368443))))))) (q (q (q (q (q (q (w 0x159267cc06b07ed 0x8cc00a81bf07aa 0x9a412087d90446 0xaf42de85b90842) (w 0x22042cb824303e2 0x88464e8221003a 0x9045f688788483 0x19c40cd807897db)) (q (w 0x11cc32e83a3081a 0x7444a0848517da 0xefc1f285570ff6 0xaf441e85af0452) (w 0x11542a2822110aa 0x21bc2c883ad146e 0x220412088791042 0x1f6412181f1003a))) (q (q (w 0x90c0f882bd12c2 0x220412088790b22 0x66449d4671803a 0x64c0cc8ce49277) (w 0x74121823f1042 0x193429e423f84d2 0x1b2439b87950bc6 0xe8c1d082a7065e)) (q (w 0x1f6411981c5047e 0x16bc33887f30476 0x88442a82bd107a 0x16441d68a3708aa) (w 0x90443c882110de 0x90c0f8801d1102 0xe0432a401d9112 0x8ee0e482fe8443)))) (q (q (q (w 0x283211fc3510735 0x1a41fb4241876e 0x19c60df85648487 0x193a45ec8bd0fb1) (w 0x1302506c5210bb2 0x28de1f084870a46 0x2c6a5f6c6650e45 0xb1411c4ce58cce)) (q (w 0x113c3274cfd838a 0xf1c2ab4cff88a2 0xfa41d64d018396 0x10dc2a043e983fa) (w 0x1502681c473081a 0x341623983bb15d2 0x202c1708cb710c5 0x22fc30688551122))) (q (q (w 0x14f426f8a8909ba 0x341e1be8b08996f 0x342636181f90cc1 0x326e44083d91935) (w 0x62a685c2130645 0x343e05e8d0d82da 0x34462de85b90ac9 0x1ad219cc3390269)) (q (w 0x18944404d138d7e 0x344e68982069a2b 0x345e1c1837d0d8d 0x27646678c030445) (w 0xc8c0c7862719a6 0x109c13682690656 0x24cc64949d98856 0x45c01786609267))))) (q (q (q (q (w 0xc845648233046e 0x1cb42f08c930546 0x20f42d786fb0d8a 0x48c03f80ac9a33) (w 0x335421382691806 0xe44215895b031a 0x102266ac26904da 0x19aa68dc5a719ae)) (q (w 0x246c43c4d1d8782 0x1343c18d1106b6 0x12e06e80ff0096 0xe6c11c81c11a2d) (w 0x12da48dc2cb00ee 0x115420c4d1f8086 0x348e03d88f09a43 0x22242d1859d1179))) (q (q (w 0x168c44448bd8b1e 0x349e13982fe9a4b 0x333c694c8290245 0x189c2c18ca90b4e) (w 0x24c444883d91102 0x16ec4ec83791136 0x10ac21385310b7a 0x21bc446851f0972)) (q (w 0x11dc3b04ca985de 0x64c0d48d2b8a7e 0x223428f8ca91a5b 0x4e43744ca990de) (w 0x1e0c3b080290142 0x66c32e895b031a 0x312439681930332 0x24c422a8d190bc2)))) (q (q (q (w 0x226c32a890703e6 0xe0408b81151942 0x202c1c88cbf126e 0x20f413682691952) (w 0x12e421584270a62 0x1f64437888d0a3e 0xde45bd4ca99042 0xbbc008888113b2)) (q (w 0x109c298851f1952 0x21bc44684b90856 0x21bc446851f1a5a 0xe84631876093b3) (w 0x64c0d484551892 0x241c66a82a31262 0xe04650889b0caa 0x16bc57389d91016))) (q (q (w 0x10ac2138531107a 0x21bc446851f0972 0x1f924ecc8211952 0x331443c81eb149a) (w 0x20404780c70bf6 0x4e405086e90096 0x66c1ca87830ec2 0x21bc00e82630332)) (q (w 0x236a025c7d90fe6 0x28641ac88551512 0x2936437883d0b5e 0x18b424388911301) (w 0x29341d182c511b6 0x12c29f8c4908da 0xde41c1818f031a 0x109c298883d0b5e)))))) (q (q (q (q (q (w 0x147c57384b90856 0x27643f987d910de 0xff42ab404b911a 0x7c443c89770392) (w 0x189c2c1858d0b4e 0x224430083d91102 0x16ec44d86531262 0x25de437851f0b7a)) (q (w 0x25da526c3bf0fc9 0x27643f9888d0096 0xb2c49e404b8fb2 0x6940d487830ec2) (w 0xef420649778326 0x115468c8c6108e6 0x19544838ca31262 0xe0408a81f31136))) (q (q (w 0x202c65f893712ca 0x20f43ec89770096 0x1fcc437888d0a3e 0x18042bb404b93b2) (w 0x7c45d4888098c3 0x326a631c3231a16 0xde444d89311122 0x318e437851f18c6)) (q (w 0x19741ac81cd05fd 0x15cc10386b50d7e 0x226c32a89310546 0x25941c08115022e) (w 0x20f42d782e3126e 0x736437851f15ce 0x8a40e68c631015 0x27643f9888d0096)))) (q (q (q (w 0x276603b840a8097 0x332a025c04b1041 0x135c0954c638106 0x328e1018a169937) (w 0x32a614f82a70aed 0x20466aca7d0dd1 0x48c3c1876100c6 0x64c0cc819b1242)) (q (w 0xde41ce8d1990de 0x18a4177832b0652 0x2c5a696c04b10c6 0x2c5e17f823305c2) (w 0x188442a84d51719 0x7c45388adf01c6 0x18a441e85af084e 0x331a538c0dd1102))) (q (q (w 0x1cc092866109aa 0x331e06e883d00de 0x1e0c24584d511e5 0x10643ca84f710aa) (w 0x14f429f8c4908da 0x29c46638237072e 0x12c431883d01ba 0x1b0c364897706f2)) (q (w 0x34b43f9886f15ce 0x317a479c5af0706 0xc04409860903fa 0x33142d3888111e6) (w 0x71c0e481c110f2 0x34b43f9883d0b5e 0x208444683830fb2 0x260465b841891e7))))) (q (q (q (q (w 0xb145778c490d92 0x2c5c3028609072e 0x2b9c1c188f305fe 0x18a441e85af111a) (w 0x21bc1bc804b10c6 0x1f644108d2d0fe6 0x151455a855291e7 0x21e423683bf09ea)) (q (w 0xe8c29e853f10aa 0x93c0c984d50b5a 0x6fc04181230252 0xbfc374888101ba) (w 0xbdc10882130602 0x23cc193832305c2 0x18a4437801d107a 0x34b43f9804b10c6))) (q (q (w 0x3312479c82106f2 0x11cc5124a718b4e 0x241c2ec8b2d1a22 0x21bc41e85af0caa) (w 0x8c443c8a711102 0x269c17f81bf0392 0xe6c15f82c5111a 0x1f6469687f311e6)) (q (w 0xb842a342319042 0x37407f83010dd2 0x1e0c3b08c0319d6 0x21bc1ce81990336) (w 0x8c4538c04b10c6 0x208469687f311e6 0xf645788c928463 0x8bc364858d0e6e)))) (q (q (q (w 0x3284573865503e2 0x16ec2b48625111a 0x218c65385bd0b5e 0xafc162886f0096) (w 0x7ec650888c91e7 0xe6c65388f31102 0x2084118880b194e 0x2bc611582fe91e7)) (q (w 0x317e171839b12ae 0x32de5f580130d19 0xbfc02e80cb006a 0xb8c48e88a912ae) (w 0x1d8404288cb0fe6 0x64c0cc819b0f06 0x329c437883d073a 0x23cc3ec88cb8096))) (q (q (w 0x8c641082311016 0x14f43c184fd10a9 0x16141ec8d1a91e7 0x7ec44086250b1a) (w 0x218c2de85bb03e2 0x335c2064ceb8096 0x1d8437484770b16 0x1bc041808500fe)) (q (w 0x40447e4cd790de 0x34644d6878311fb 0x32e417788550652 0x23ca65cc86f0c52) (w 0x21bc08481011242 0x9d415f8a8e91e7 0x21bc2d783a1135a 0x1a0c0634d1b8fb2)))))))) (q (q (q (q (q (q (q (w 0x1a0e374808f02fa 0x64c0cc878314fa 0x16341d0876107e6 0x1bc11780770c4a) (w 0x7c40fd8ceb1102 0xd4400e85bd0b76 0x329c3ec886f0462 0x12c4318cb91016)) (q (w 0x1d44644d2d91e6 0x346c1cc823700e6 0xc8418d88dd05d6 0x1f64118883d1a5a) (w 0x1fcc65c880b194e 0x335265cc04b10c6 0x1e0c3b0804300f6 0x64c0cc819b024a))) (q (q (w 0x288460a84f30a7a 0x218c65c885509aa 0x1fcc479886f0096 0xefc3b98a6c9973) (w 0x16fc1eb8a2110aa 0x12c43185b90842 0x2f4c18881dd10f2 0x32e4118835111e6)) (q (w 0xefc64c47738fe6 0xafc57048f38392 0xf642c681f10466 0x1e6c251879109f6) (w 0x25bc2ac88810c0e 0x16ec0e483bf19d2 0x21bc41e85bd0b5e 0x195448389fe8f37)))) (q (q (q (w 0x11cc2d3888d1102 0x13cc29e853b072a 0x16e42df8cc50c8a 0x16fe4378351107a) (w 0x21e46748d150f35 0xbec02588630b7e 0x286442a835306b2 0x20843ec87730462)) (q (w 0x1e6e170896a8b7f 0x741088547048a 0x1c942e3454780fe 0x181c24285530cc2) (w 0x25e43d884a709f6 0x6fc6888879077e 0x151c40582e311a2 0x3cc374805307aa))) (q (q (w 0x20f421080dd01fe 0x1e0c1ac804b10c6 0x21bc50c885506b6 0xbdc4e1496b9042) (w 0x1ba464cc49312df 0x9142d681ee9973 0x32e403f821118aa 0x32e617d801d04c6)) (q (w 0x21bc0c981ab1a55 0x32e4041812299ab 0xf042544cb999aa 0x5e432e84f301d6) (w 0x20f408d81390d12 0x13244ad4d118192 0x66c3b080a100da 0x1326410886f04d2))))) (q (q (q (q (w 0x13d4236829911b5 0x14f429f8c490742 0x3456437883d0b5e 0x21409284c90d05) (w 0x34540cd8d110ec2 0x255c45481f100ba 0x335465c880b194e 0x12c431801d12d6)) (q (w 0x1e0c1a9835906a2 0x8c450c885506b6 0x16fc410877310de 0x2fcc08f8a488463) (w 0x4140808ccf013a 0x218c00e842104c6 0xbbc11885170096 0xd4416587610616))) (q (q (w 0xde468c839d0742 0x18a4177832b0652 0x2763ec804b10c6 0x25342dfc3bf116d) (w 0xd4449d839c8d07 0x1dce65387f310de 0x1bc1178cf50245 0x339245bcca719d6)) (q (w 0xba4175807300ea 0x22dc18d82350466 0x20f42d78311037e 0x323c254493b994e) (w 0x24843c1805309fa 0x24ec06e8101199e 0x1fcc04e880b0ee6 0x20843ec883d0b5e)))) (q (q (q (w 0x331c537409d90de 0x21e436183b713ee 0x6fc0e481c100a2 0xe543b9c397162e) (w 0x31c279846b0a82 0x20407f808f02fa 0x9a437480ad0052 0xdf400e85af084e)) (q (w 0x63c0c681390706 0x145c1bc888d12ee 0x8c402588630c52 0x1884269492190de) (w 0x9b46698cd115be 0x218c31485170856 0x236a49dc2310096 0x14d427d83a3058a))) (q (q (w 0x21bc118883d0b5e 0x27dc3b9854093ef 0x23c1a880c708d6 0x2484014808101fe) (w 0x4e449d86e9015a 0xe0c4bb818d031e 0x223428d852106fa 0x16bc213826906f2)) (q (w 0x20841188517003a 0x12c431862910de 0x248607f8cb28ee7 0x33140f583d300a1) (w 0x23c04080c70bf6 0x69400e842104c6 0x218c4908c990dd2 0x66c60641eb8096)))))) (q (q (q (q (q (w 0x2f40b4812287a7 0x7ac03d80a10316 0x12641188517003a 0xf4c3b081a505f6) (w 0x1f64410809d0ee6 0x182c4b3401d90de 0xfcc2c641eb97c6 0x22dc44089210c4a)) (q (w 0x329c4ab8cad03e2 0x7ac3c1801d1016 0x16f42dd8821013a 0x21bc3ec804b10c6) (w 0x202c6738820803b 0x218c26a85170ce6 0x223444083d90096 0x132c26686250462))) (q (q (w 0x7442a848b09aa 0x145c02588630fb2 0x335c466401d8462 0x248204ec01d0202) (w 0x2d2a2a3c0dd0a8e 0x26c3b0817d0336 0x98c0918083010a 0x23b2131c86f0842)) (q (w 0xd4453883791866 0x69409182630106 0x12c43186290a8e 0x7842b04263803a) (w 0x10862de85b90b5a 0x25e430382fd0aad 0x21e41df8547929a 0x23c0be84f30842)))) (q (q (q (w 0x2b44ad442186a2 0x109c13486e90842 0xd4468882310a2e 0x22a40d2895700ba) (w 0x202c465896b194e 0x1fcc00e882104c6 0x752056c04b013a 0x38c25388d1077e)) (q (w 0x1aa45f5800301a6 0xa6435f86650d12 0x1fc47884c90742 0x255c0f881a5015a) (w 0xd641a9896b1152 0x202c4658ca705c6 0x16bc04e87f304c6 0x74114804b10c6))) (q (q (w 0x14c647409d9042 0x16bc06e8ccf0952 0x1d82056c86f107a 0x150405684771806) (w 0x13f44108199003a 0x76437809d0f06 0x1e0c00e81eb0fe5 0x764378821013a)) (q (w 0x334204ec42707ed 0x1334312809d0722 0x122c26a86730996 0x9b4134801d10aa) (w 0x145c02588630856 0x3ac330401d8462 0x276692801c8097 0x163c2ce8c9d10f1))))) (q (q (q (q (w 0x2b64448499003a 0x22f43f981cd1119 0x2743ec8a631016 0x742c785971102) (w 0x736410888910c6 0x1584579823d19b1 0x2dac2ce88790abe 0x1f640e68c8b09aa)) (q (w 0x21542cb8881013a 0x222400e858f015a 0x16ec21385b90b7a 0xe8c1ae8d16803b) (w 0x130402f8c8c813b 0x2b60038481112e 0x73601681cb0471 0xe6a118c0390471))) (q (q (w 0x19aa11ec3a102a2 0x2ba42514263822e 0x137c3064269878a 0x1b54385850284db) (w 0x109e20b85028843 0x1494215cc931611 0x16be36184c99a2e 0x10ae397842b0d85)) (q (w 0x128a2dcc7890a81 0x1e5420c85bb878a 0xcdc17645bd8cd6 0x8e414c8208866f) (w 0x18411a46e9846a 0x75c12982ec8e5f 0x1914315864e8ec3 0x8dc12882088ee7)))) (q (q (q (w 0x1e0e3748aff03ae 0x1f6620c86bd0dd1 0x19423f9c56f0c19 0x1942405c62f0ae6) (w 0x18cc30648218702 0x1ad43578782907b 0x106242ac65d0cce 0x30d42d988638772)) (q (w 0x114c5ef85230702 0x8da437c481098a 0x8e243cc23515fe 0x189c442488184f6) (w 0x2741d048898652 0xc12446cb1b013b 0x22f60e488b786b6 0x1b761b2825d0db9))) (q (q (w 0xa042e348cb84ea 0xbb2476c305119b 0x73c18249218cce 0x137c690493b86b2) (w 0x199c68b86530caa 0x295c5b3873892d7 0x27de2408caa92ef 0x1bec35486b70f05)) (q (w 0xc5c43c4a198d82 0x1af43c14a638c1a 0x29c60d981b10d52 0x2862574cb490b0d) (w 0x344538860d09be 0x137c5314a1990aa 0x1064531c1b10d5e 0x286408a866b0cce))))))) (q (q (q (q (q (q (w 0x12041ed83fd07c2 0x29c602f8437000e 0x1aec58bc6690231 0x225c1e08a709693) (w 0x31d2538c4810982 0x129a5a5c3c107b6 0x27dc24084a514e2 0xf041ed8a1893ef)) (q (w 0xff402f84370902 0x225c24084c11766 0x19ac3338a629433 0xff424083c11696) (w 0x10dc02f811507c2 0x21b44fb4a199432 0x25ae335896a93ef 0x298e3b888fd0ff1))) (q (q (w 0xf9e1f381f711b5 0x203a41fc83f0d85 0x1832538c78711fa 0xc41184b67866a) (w 0x2dae53187e08463 0x130400383bf1431 0x8d250cc8970902 0xc3c18b81bf07fa)) (q (w 0x4041ba82e11012 0x1fc43c0860d11fa 0x13f450c85b70b6a 0x129425384c113ee) (w 0x28d24fbc481112e 0x8742c44a19803a 0x18ac57d8326946b 0x140463a4afb8c1e)))) (q (q (q (w 0x2bda5d9c0e709f2 0x39c4614af7805a 0xb401a823897bf 0xb144a98c9297e7) (w 0xa8c5d980ad17e6 0xe0432a8ca108aa 0x17c0658007197e 0x2b8c44b84810982)) (q (w 0x2c5c58d495395ce 0x17c0658bf3162f 0x2b8c57389531186 0x27dc06580071032) (w 0x225c24084c100be 0x28403d806c92a7 0x1c5ef8a70981b 0x1204260805f0196))) (q (q (w 0x16d43064c33912e 0x254c4394c8f8b6e 0x230a64ec2fb12a7 0x32ce2608ca780be) (w 0xff42514cb9800e 0x2d2a662c4810982 0x6c41dc860d0c5a 0x2bfc11a81fb062e)) (q (w 0x1abc33584a3077e 0x1204260805f0cce 0x2bfe662881f112e 0x105c31685e10cad) (w 0x128c0658b4a998f 0x130402f8007193a 0xbec4fb88970902 0xc6466383b9103e))))) (q (q (q (q (w 0x2bfc11b8caf03e6 0x32e43358737198a 0xdc00384c100be 0x225c0658c9d0946) (w 0x2bfe24082fb13ee 0x2b9c1c08b1b0479 0x199c65c8aff15c6 0x128c01b8c8d0196)) (q (w 0x130402f8007193a 0xbec4fb88970902 0x225c2408cb295ff 0xb043614c9d800e) (w 0x7cc18c8cc68583 0xee41f088791696 0x1abc3358737077e 0x1204260805f0cce))) (q (q (w 0xd641824cb3912e 0xe4c4d34cb98382 0xe418183050472 0x3ac67b4cc58062) (w 0x25aa668c007199f 0x129c65c8437198a 0x2c6c1ac8bfa92d7 0x331633086670d86)) (q (w 0xc1257fcaff0fd5 0x1062669c1c104ea 0x195432984550c5a 0x335e00388c299ab) (w 0x1b2466a4cd980be 0x1082672c2bf0726 0x194c32a862d08aa 0xf84104823699d7)))) (q (q (q (w 0xe0c36186b707fa 0x33965f18ce519d6 0x2d2c12b8385198d 0x70439b83e11142) (w 0x454468866b0392 0x225c260805f05c6 0x120425284a7086e 0xb9c6728300998f)) (q (w 0x20645738cb912d6 0x130402f8007198e 0x129c21b8ae3112e 0x2062672c481094a) (w 0x1294672800312d6 0x1204260805f000e 0x312a672cae3112e 0xefc1dc8b4b190e))) (q (q (w 0x331267ac0e30902 0x2064573896503e6 0x1204260805f000e 0x38c0758ae3112e) (w 0x2bfc6728cd115fe 0x225c24084c100be 0xdc1df885495ff 0x331622a85e090ab)) (q (w 0x18bc18d865703f6 0x195e12b838505d2 0x120426083fd1965 0x724476879e9967) (w 0x23440e38cc691db 0xb8c0e088a0998f 0x33962ea85649143 0x492450c1c91141)))))) (q (q (q (q (q (w 0xd9267bc06f09ae 0x1b5c37483e709f2 0x334c36186650d6e 0x8d411c82e50532) (w 0x71c0188303060a 0x10dc44b84c100be 0xf9e24084a5094e 0x2f7a669c0a100d9)) (q (w 0x1ba25efc0cb000e 0x1a3436284d11126 0x2a1427d81190d12 0xb401b80350946) (w 0x2b8c0038bdf015a 0x32c24084c100be 0x32cc2514bdf912e 0x2b8c0038c8d09fa))) (q (q (w 0x32c24084c100be 0x24ca659cbdf112e 0x7ec27d865508aa 0x8d42518a850632) (w 0xb401b803517e6 0x1c4fb8bdf1966 0x2b8c24084c1112e 0xcbc329493395fe)) (q (w 0xa8c32a432f8c5e 0x2aac1b282371a2e 0x1bdc46d86e107fa 0x13ec27a8ae30f2a) (w 0xb9c18083db065e 0x1c0e381c1193a 0x129425389670982 0xf9c64e4bdf8902)))) (q (q (q (w 0x2f7c18182e712d6 0x17c5718007094a 0x333c44b84810982 0x1204260805f000e) (w 0x9d411943e7912e 0x25ae1c0831906ca 0x255c32a81f31989 0x228417f896b195a)) (q (w 0x198439b86db0cae 0x45466380eb17ce 0x24cc4b383e705c6 0x130402f8ae3000e) (w 0xf9e57f88970902 0x195e00381c71185 0x2c5c11c493380be 0xc0c1728cd90062))) (q (q (w 0x129c412805f1266 0x24ce44b84810982 0x150c1db8a3b10d1 0x6fc24084df0c1a) (w 0xf6c360496b8392 0x28ee21b85030e0e 0x25ae0038be312d6 0xd9436b83e10365)) (q (w 0x6ce24084df0c1a 0xf8436bc6f70359 0xb3c11b4aff87b6 0x27c0d082090162) (w 0x1a9436686bd011a 0x6bc0d886770cfe 0xf841fe83f9035a 0x137c0d9860d04ae))))) (q (q (q (w 0x1c2408a3b082e 0x1bdc41e41b3886e 0xd5c33bc3db15fe 0x7044b581b309f2) (w 0xb9c18183010392 0x10dc00389330006 0x130402f84a5094e 0x27dc43688970902)) (q (w 0x23343f241b387ce 0xb0616382c08cff 0xb1e1f083fd10a9 0xb3a213c40f084d) (w 0x33440d946a58162 0x225c24084c100be 0xb2c2198704907b 0xd45f9840d0dd2))) (w 0x1fc45d980ad005a 0xf8416384a31866 0x1c16003848107b6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(3,67),(5,4685909891720273322016),(6,1076487869660152004),(7,8781695141208258961583),(8,127005875388585),(9,1805979735667294212),(13,1053962173398220933),(14,235),(16,1053962173398220935),(18,1053962173398220947),(19,702641815212294172),(31,14496825477),(37,119989023840511190087385094),(69,1491011),(78,122106193731489566722097181),(85,999912929481842848),(86,28412966877247168575610884),(87,1648386740299874343),(103,1270064574820999191),(120,14430150813),(150,972865490375549061),(175,117110136520868),(214,222108194734179),(215,218259904036963),(216,224307217989731),(217,257520545859409594037056118804),(218,99515802632276),(230,3837377657284981858309),(233,10773132750418941878276),(234,10773348923201055662084),(235,10773348927599370608644),(244,810742502202318980),(245,436895897461628957),(246,1026915284316102788),(247,1026919682631049348),(258,10846928735012546469894),(259,10847144907794660253702),(260,10847144912193109417990),(271,819750800968704134),(272,572017632124346423),(273,1035923583082487942),(274,1035927981128999046),(275,1035927981531652230),(280,468412297619251205),(285,454896551270432809),(286,292768063861006357),(287,103908211408944),(288,972894627433259077),(289,126457663250575),(302,1806001728584532012),(305,123615875086332472095555588),(308,3837377684775725842509),(310,441403896880578610),(326,1071984268623061157),(329,8744747577974843482260),(336,30239925592079),(344,122058073039008),(352,14610298719827592028177),(355,1159757182711768567097407712632840324082974726),(367,15089914069593136472110),(374,14905230450026009223186),(388,1031427681311695017),(401,12752183462),(405,135252682399925),(407,69825297096763),(411,14905252968024146075666),(412,1270064577169817627),(414,155039394127890),(423,9224227824150620029085),(439,1053946228331790493),(440,8633927506343123763357),(453,96113661366432238636785710),(466,80273342496835),(470,544992186539229222),(471,887298196832829572),(472,896305396087570564),(473,950348591616016516),(474,124804368744580),(484,11953940565911115702276),(489,436884902143926289),(490,116561924366468),(491,125358017388676),(499,4685941420766358315049),(500,4464575992130506661895),(501,12027736550504854511622),(506,117661570228358),(507,126457663250566),(520,135254628827351),(522,14497128581),(524,15053020595190753755202),(526,923326993851793540),(528,262472305979671133941301526556),(529,932334193106534532),(531,1567305453124837404),(532,986377388634980484),(533,8032148671856337681366504849129516),(534,119860593524899),(570,436895898266763281),(587,981902380739747986),(590,972895731307823287),(612,549957119701172210641203032638279221911596),(613,122060287959238),(616,3285287),(624,52232909922324),(626,69826371108947),(630,122609909481627),(631,137999179538578),(661,311992929939422362203222278210),(675,31435797966661147397955637),(677,9224480048822248685746),(685,128106796458149),(693,972895729294057607),(703,131407277514886),(707,1071984270166769830),(709,125906229469331),(727,4505289598187145576770025466120169486176075820),(728,15053034108739421585474),(732,31435797989182994966487072),(733,454914145604223053),(734,144296507045541279525348927843585333706756),(735,468429892288667684),(737,200118431940684),(738,200118431940652),(739,200118431744044),(751,1648386740300070990),(752,1648378493358686254),(753,1648386740299874350),(758,131407076245678),(793,1819523526945357882),(811,16322454104337234301960198),(812,1751936540138848260),(813,436895898602283028),(814,1769950938648330244),(815,230282539526695494737429979142),(816,1787965337157812228),(817,414377898519330836),(818,1751958533056086060),(819,1823994134176776196),(820,3318039),(821,1842008532686258180),(822,945855437886095507),(824,1062975421309026341),(825,999917878962200759),(826,1107986125593821247),(827,171519927227560951590257373392248553029682),(828,3350797),(829,32039854985043496312889349),(831,901253295665719011451530027049),(833,468429892758446116),(834,3350805),(835,3186967),(837,3252503),(839,81922072674356),(840,3350807),(841,3186971),(844,3318043),(845,3350811),(850,50512286591066231371096169223242743816),(851,3350817),(853,3219749),(854,3252517),(856,3350821),(857,3186983),(859,3252519),(860,130304208306228),(862,3350823),(863,1769972931565568044),(864,14352044320389790793794),(865,1783483730447679532),(866,14499618272979467206722),(867,1819512527466643500),(868,1842030525603495980),(871,3285297),(873,3350833),(874,14794766178158820032578),(875,262474119626695511910847709250),(876,3219773),(878,32038895677780574146494492),(880,3350845),(881,3187007),(883,3350847),(884,727940178934492589958258294790),(885,3252549),(886,3318085),(888,3252551),(889,3285319),(891,14942340130748496445506),(892,127005338443912),(893,14610298737421724516418),(894,544994935452770340),(895,9261305965378909757502),(896,1801509128435875898),(898,94293894458697590084635258319985337333430720233881606),(900,3219805),(902,3318109),(906,463926290647785513),(908,1837537925454839866),(909,3285359),(910,80273342496875),(911,756685010740740136),(915,3285357),(919,3837242545447534395399),(920,1026900988382969956),(921,954843394345042004),(924,80273342496832),(925,80273342496894),(926,963850593599782998),(927,819735405523927094),(928,1035908187637710950),(929,80273342496864),(931,999917328870719671),(932,657604719426961424),(937,436884902009765905),(938,1053969319149887660),(944,8194816467083355486296141260275716),(947,62870636581020078424784960),(953,8707854098071546609758),(954,810728206269186100),(961,400220582430492951235215441899464352120836),(964,468429892288651341),(966,454893802491289620),(968,17614380554934974967580569644680159253),(970,123314344747336099095494722),(972,135252212498579),(973,98417364082708),(975,3984965149811403989012),(976,3837386693623106936873),(978,8634058124478226407589),(980,126455112474729),(982,15053092659383337893938),(984,454892702778163205),(986,572017632124526614),(988,3984965149812410720297),(989,463926292795285545),(991,121510263562405),(997,3837377668281373466660),(1004,1182081069936244693165818016454185537109032966),(1010,3837377668281373466665),(1017,4501505510174120886311),(1021,17614319707706164455336192668613386246),(1022,2150098844208105591415719610859524),(1029,4685936904520669290535),(1033,2150098844208105591415721020260358),(1040,572024230267854903),(1044,8412530547011919970441),(1046,119860593524856),(1048,8560329705973257527462),(1050,8560329705973257527465),(1051,9076653868803640696852),(1052,1031423831812767891),(1053,1062977070777794597),(1054,257520545859409594037056217129),(1055,262474118076966323544475885574),(1056,1035926876180766772),(1058,80273342496888),(1060,14647138180723541983236),(1073,123314344715806503187554370),(1079,8275537583775058351720477103677462),(1084,722988418703555085364703068164),(1088,3837197513300155637768),(1092,824256599484776550),(1094,1000293939048362536085582250013),(1096,56631157776466),(1097,463924093772251215),(1098,846776247090651269),(1099,51682885672982),(1100,6383316631413488566420),(1101,69825297276990),(1102,3837386676579804168214),(1103,56631157776406),(1104,172881056005563541084963187352185109266436),(1105,1071984270166614182),(1106,67624126308374),(1107,51682885394454),(1108,34088551882774),(1109,105015374364819),(1110,50583374045204),(1111,130306355789908),(1112,810740302977540228),(1113,51682885673030),(1114,12950091770787864870978),(1115,292763115253374996),(1116,127558718603460),(1117,572017632124526662),(1118,3726535066004918345748),(1119,572024229194113079),(1120,1026887242541228128),(1121,2435213424755130548228),(1122,104464141992078),(1123,81919253839900),(1124,3173137230899041058820),(1125,32038895677780574347837468),(1126,200118431744061),(1127,122056328036494),(1128,30240126828564),(1129,137451570831453),(1130,756686656652083240),(1131,819737051435286580),(1132,81921670021172),(1133,262470492037476332793191841836),(1134,33539064520742),(1135,103366241001619),(1136,117110606307475),(1137,135252212596799),(1138,29319587216278420849852428),(1139,990910679707459732),(1140,572008835561603134),(1141,104465886945415),(1142,110016086962603933848379412),(1143,468429891147554852),(1144,118757793104008),(1145,454910295165706260),(1146,103366375415956),(1147,1842001935952134150),(1148,1053947328648847525),(1149,572010484829126688),(1150,12282405021),(1151,12282355881),(1152,104465886994601),(1153,127554691555464),(1154,47834460618772),(1155,69825498669118),(1156,14161469606),(1157,135252212498483),(1158,46733808001044),(1159,9224371956933029240979),(1160,572008835561537558),(1161,118209782366374),(1162,14429741110),(1163,292763116192899092),(1164,671072082297528349),(1165,8194407948685624773186483298574353),(1166,32989040254996),(1167,88515048603696),(1168,163425616602537183589726994436),(1169,571992890495352870),(1170,90719708946482),(1171,972870438983278725),(1172,963879734416244878),(1173,9076816018191838306482),(1174,103913848479780),(1175,45633759518740),(1176,572010484829143110),(1178,274854729019115366590001463342),(1179,572008834085085206),(1180,544758000333760900843413717028),(1181,454899300049461268),(1182,292763116058705949),(1183,53332622712849),(1184,262468981064678267941168398340),(1185,3837386668333064380454),(1186,1053946228801650850),(1187,959374484917485716),(1188,32989040255012),(1189,100617461989524),(1190,55531511914578),(1191,572010484829167686),(1192,14698602653),(1193,257520545859436616736412434473),(1194,1044961022799618212),(1195,34088551882790),(1196,495453140528414807),(1197,999899184512630926),(1198,3984965149814021595204),(1199,9076852027195366064276),(1200,3837377660034230853670),(1201,125352781979717),(1202,571992890495377446),(1203,436895898602479645),(1204,69822679752751),(1206,97311141625888),(1207,945856537599049875),(1208,125350030385216),(1209,1044961022799618244),(1210,1031424932129874068),(1211,4624854909797444269824341342978112),(1212,55531511914516),(1213,999903583431557277),(1214,468429892288561160),(1215,1026919676791791668),(1216,314473646127153998484904353836),(1217,1026920776303419446),(1218,4686022469615054348320),(1219,97311141642272),(1220,103366375415972),(1221,8634116660276118233255),(1222,105011884277870),(1223,53332488224785),(1224,1044961022798503973),(1225,67623992074260),(1226,495453140528439383),(1227,554002134774620228),(1228,9224371956933029675165),(1229,127558718603428),(1230,382843355278901268),(1231,99517749108884),(1232,66497856775238581375606917),(1233,846776245680496677),(1234,1044961022799356068),(1235,69825297104947),(1236,436895898602676292),(1237,436896998315434013),(1238,436900846605959197),(1239,6715317457704702353462),(1240,30240126844950),(1241,8560320698775009263749),(1242,8117414157133615890579),(1243,62870636653085369849487502),(1244,981901280825409620),(1245,135252682399795),(1246,7674624745369370738828),(1247,53332622442513),(1248,963862685744357416),(1249,945853788819980435),(1250,117110270566547),(1251,7674566190327676371077),(1252,936841641964216462),(1253,8117553784115428565140),(1254,855771900667912334),(1255,8412674664949647474820),(1256,1044961020786090148),(1257,544757998046166471821327204422),(1258,292766963879641105),(1259,936835043887792261),(1260,468418346409598993),(1261,436884902144081949),(1262,8523395679932774629508),(1263,10805559312),(1264,990910679572062229),(1265,972895731307806868),(1266,486445941139071012),(1267,959366238378991749),(1268,38387453524891684802445374),(1269,4058752127208035762198),(1270,7674638264415596716168),(1271,1108004270018969747),(1272,1026940575633997924),(1273,468429892288282644),(1274,8449599696438547857613),(1275,31435539689726116253474836),(1276,1026867449788104724),(1277,1107994922022486151),(1278,66497856833789775383339156),(1279,314470321470415540720478142508),(1280,468430991665971238),(1281,9076870068535266418854),(1282,1076417492458979366),(1283,414377900465856583),(1284,135252212596775),(1285,990910679573217413),(1286,572024229798355023),(1287,103366241058973),(1288,8781474434586324025489),(1289,138001327235220),(1290,127005875388591),(1291,3837386685925653004295),(1292,1130504123932049570),(1293,8117414171977224265876),(1294,56630687973398),(1295,9076843046387410083975),(1296,118211795779765),(1297,124807187701924),(1298,108308875313160),(1299,124806717800596),(1300,8781690634858913120422),(1301,1040457422433992870),(1302,468418346275381265),(1303,999903582626250897),(1304,125906229543045),(1305,135252212621487),(1306,74357498236005667501957255),(1307,69825901322327),(1308,127006345191605),(1309,2150173130585465969776790174449692),(1310,12282282047),(1311,9076816013242291151026),(1312,66497856797758229383905413),(1313,54432000286740),(1314,56631627538470),(1315,129757137567867),(1316,532369531816794499237045960839),(1317,14429905059),(1318,3837377677627222302761),(1319,9076870068535266418886),(1320,609136323133309965396133789758),(1321,7969952822021810364549),(1322,1130533264211607716),(1323,125355601207437),(1324,125352782274665),(1325,1026920778719633462),(1326,1026937271394050132),(1327,7785350250756844961924),(1328,1026919679208005684),(1329,99510097723420),(1330,10846928735012546469897),(1331,1044935730206638215),(1332,7047444454062500708488),(1333,103366241173637),(1334,56826191711672146827321412),(1335,382843355748802580),(1336,99514258472988),(1337,1130538760897487046),(1338,311992929976338370547801489474),(1339,4649011904371877331020),(1340,968371786755506323),(1341,118209647952019),(1342,118209647976595),(1343,8191336257911895769230),(1344,34088551628819),(1345,1031423832416919700),(1346,53332421550148),(1347,572010485097168925),(1348,572010485097603104),(1349,121502545199136),(1350,45633893752854),(1351,32038784983802034472189980),(1352,887303695062114436),(1353,3837386691973973729321),(1354,972895730703843448),(1355,119860593524800),(1356,247725470047715335),(1357,119860593524862),(1358,990910679573217301),(1359,125358017388685),(1360,564567156693471044646867304605),(1361,441397847553171511),(1362,118761685901510),(1363,69827176046639),(1364,954849442665644116),(1365,69825296998447),(1366,91883048187080092137390096),(1367,8523702334),(1368,972895731106496695),(1369,4021795574921199894572),(1370,4021795576570601553969),(1371,4021795574921199894577),(1372,110621398517228527652814894),(1373,30239120080915),(1374,3984965149810598518789),(1375,2287643990610569142309),(1376,200118431744049),(1377,58830852235300),(1378,110621398427143338818232366),(1379,3837386676580274069545),(1380,47832447107091),(1381,468430992672219143),(1382,468430992873758767),(1383,486445941273698340),(1384,262473817100029646078455365636),(1385,468430992672809039),(1386,3837377684772437008389),(1387,486445941273698372),(1388,70728838970546891768742036),(1389,119687567288490562035482690),(1390,468429892825489444),(1391,968378385771675814),(1392,4021732513529488326700),(1393,8523702366),(1394,69825297104955),(1395,69825297129531),(1396,70126220825214540153864254),(1397,468430992873545735),(1398,103908211408928),(1399,572024229395554336),(1400,2213848007116476194855),(1401,108312969494662),(1402,468427692124020744),(1403,468396903785209861),(1404,19949194611137382822494212),(1405,1130504123730354270),(1406,118761685827679),(1407,262473515126851682402793218114),(1408,118761684983879),(1409,1783486482179801134),(1410,1040435979809603750),(1411,58830852235332),(1412,69826370846779),(1413,5719867316400044381368080398434316),(1414,547232368000732618430704918670),(1415,932341890627543180),(1416,131404458352762),(1417,127008023109777),(1418,995412625301143568),(1420,1837529677708247086),(1421,14905446628855839596585),(1422,571992890025566240),(1423,9076843046387410460847),(1424,981902380337037398),(1425,53332018831392),(1426,292764215503298592),(1427,999917878962176183),(1428,292768064599228445),(1429,116004651442244),(1430,21103644601263457654040081686669410348),(1431,121509860581496),(1432,129757137567931),(1433,468430992873914404),(1434,105011884048467),(1435,8412688192243149996164),(1436,65289853518002668291276808),(1437,972877036052947077),(1438,8634103167071704154309),(1439,579424855201029313284707827860),(1440,122408425186410819356295234),(1441,119688342092277903713206338),(1442,572024777003687974),(1443,53332622827552),(1444,1328591578431897606),(1445,17614096576441723279861470218716069894),(1446,34088820334630),(1447,122609976574016),(1448,12617949347),(1449,1108007568553951303),(1450,74357498236003469619675302),(1451,116010624778388),(1452,3837386668332997222436),(1453,7564011834922329342092),(1454,968389929234120836),(1455,66498484090639526938181777),(1456,936844940499099788),(1457,6493974569610130817159),(1458,68916557090809215412502669),(1459,441397847553171506),(1460,468427692862636064),(1461,35187996393500),(1462,14647174186978827886598),(1463,130307430326404),(1464,468430991464718404),(1465,3837386691975785865248),(1466,463906499438460975),(1467,463901001544548359),(1468,468430992672694351),(1469,572013783833829438),(1470,1765480330611507246),(1471,13429698115552707969092),(1472,7674638256168252850309),(1473,727939573918184966781059522583),(1474,515044718053547161499015979150),(1475,436900846606229533),(1476,122604070322238),(1477,1035920279111000104),(1478,609136020532996765652872331412),(1479,1044961021390258340),(1480,1067410293070250052),(1481,6198763614035793444904),(1482,2576128490155799620174094440783916),(1483,74357424381469331744678022),(1484,9076834030941080019078),(1485,14496702599),(1486,215421516141055859897210675204),(1487,1049447026616762533),(1488,8560320682280187363476),(1489,579423041885843644115290636436),(1490,619040750252737275948921430178),(1491,990912328840544404),(1492,468430992404308006),(1493,55312193634059060834254911),(1494,1044961022799421613),(1495,756691059061342248),(1496,1062977070912282788),(1497,2150165700526935801809428260470790),(1498,87971467501701),(1499,1108004270019092678),(1500,91816133959767),(1501,12752183335),(1502,4021795574921199894565),(1503,10810269458237556883522),(1504,468429893161099300),(1505,1035925232349929606),(1506,9224480049372071608498),(1507,15504023748),(1508,463901001544704022),(1509,66498779337639292866560134),(1510,4685909891720541642781),(1511,10738532373),(1512,887308094182588581),(1513,1031427680908943508),(1514,103915996053532),(1515,727940178971584252433408524294),(1516,1044962122512498852),(1517,549493036112338997),(1518,1040457421293019305),(1520,71335257424377204454998173),(1521,382841706011574301),(1522,382841706145816605),(1523,15089819494550180372486),(1524,1040450275608510662),(1525,10256777048639016419346),(1526,1643872141999194156),(1527,117661972562068),(1528,1126029663510429853),(1529,468400752277233669),(1530,436900847076040773),(1531,571992890495352854),(1532,75323526398020),(1533,571992890830938160),(1534,1108004270019068111),(1535,3579091739247999860805),(1536,92919471177873),(1537,11342610577),(1538,571992890830938144),(1539,972894631594926228),(1540,8707908164912011411631),(1541,119311306784854),(1542,108862792409223),(1543,999917878962151559),(1544,70126147164364328817426564),(1545,38387195238940657437827113),(1546,120960709206197),(1547,118761551708317),(1548,7563957791726800871560),(1549,391858251249369095),(1550,9933299848),(1551,999917878961578119),(1552,9224227824150620070045),(1553,972895729294246023),(1554,69826371084375),(1555,9224434989726633181252),(1556,137454792966205),(1557,121502545199184),(1558,130306356584580),(1559,311994441502525245713119985710),(1560,609136625549358436973200851078),(1562,572017629976780822),(1563,2576128491667288936085707345477676),(1564,292763116192956445),(1565,544991085618315332),(1566,1022438075987951764),(1567,1130524467044843668),(1568,945858738031591571),(1569,959369536913703059),(1570,7674633757517434462344),(1571,936844941103202449),(1572,53332622811168),(1573,572011034853392434),(1574,116561924366501),(1575,75323526479940),(1576,707147064107106424),(1577,12839352759550854438940),(1578,1044935730676441223),(1579,252559716987521837668862312452),(1580,12876304794493026664514),(1581,2150165702038314504837535380291612),(1582,262463237744553761983627837444),(1583,2398355985748178935849),(1584,554003234286264358),(1585,92919471251589),(1586,130305819713668),(1587,9076870068535266042022),(1588,1071983720276615337),(1589,71335183682455599869984942),(1590,2028404386586195586886435954900998),(1591,262460819745340580137078677510),(1592,572017632325853246),(1593,119860593524832),(1594,262470492037476332790507159556),(1595,122105418783588137889505312),(1596,468427693399597124),(1597,4058752127205888016406),(1598,454892702778335252),(1599,589330189420618157237992784041),(1600,8191327264454791561351),(1601,36573990994972750910038069),(1602,69824827506767),(1603,247617931981227830882779701269),(1604,454896551270432813),(1605,8560329705974398263431),(1606,19949194611138482535448580),(1607,7181320242),(1608,119687567288493311217205314),(1609,1648378493358686257),(1610,2150158272886700103058918511525892),(1611,8117526774614708363397),(1612,968374535735902355),(1613,117661972562056),(1615,117661570228361),(1616,572008833883758630),(1617,468430991934283783),(1618,9076870068535266394247),(1619,2619734925730520383492),(1620,468430992672546863),(1621,55531042127892),(1622,463904850171043881),(1623,3837386668332997222408),(1624,17614096576439607659654618920056406020),(1626,454910295165779973),(1627,212945636320753039272520499204),(1628,292763115857453076),(1629,1071984270166507591),(1630,33551602663459632861003820),(1631,38387232159450402621153321),(1632,116561924366485),(1633,71335183677961894102401192),(1636,14647264289761727758386),(1637,87971467427973),(1638,423386199232012307),(1640,3136189716049103593478),(1641,891803995416363143),(1642,1010197459362776192571587182654),(1643,243207025469734916),(1644,319785261900906500),(1645,135252212621478),(1646,10773132750418941878293),(1647,10884056418588134064165),(1648,51683154124870),(1649,468429893160902701),(1650,1031448572636536996),(1651,38387232159441056772317225),(1652,3837386693624247787561),(1653,21103644606216427290403542375573471260),(1654,3837161484502867968005),(1655,1319612968828518444),(1656,824249999797502035),(1657,4685909895568966598718),(1658,172881056431560996360063363657586268348422),(1659,963886879228461065),(1660,126457663250599),(1661,9076770979996205637767),(1662,3837377666631099293704),(1663,69827176308815),(1664,3837377684775725506565),(1665,468427692728123400),(1666,3837377684776531107872),(1667,69826370871355),(1668,17613609726801645310645872814238875652),(1669,127006345191593),(1670,8191349752216157274253),(1671,549712177088217126524649848968),(1673,262474118076930293647676858374),(1675,14905541226988472623148),(1678,15089819496200320204806),(1679,8117540287059636330629),(1681,972863841108107399),(1683,270245118056210477),(1684,8412530547011920068756)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743594,get4 s2743594 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743594 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17c42ac0cb19ad 0x225c24089338982 0x32c1f3870492d7 0x1204260805f0366) (w 0x822382c83d112e 0xf6c1f084190d7a 0x25ac0738b6a962f 0x6ce382883d0366)) (q (w 0x10dc5a581ad04d9 0x234425284a70392 0xf8424082e3191e 0x20f6116840c8e0b) (w 0xdec219896b92ae 0x183426f87190a06 0xb8c24081c9190e 0x1b0a5efc4a10e1e))) (q (q (w 0xaa2619c23303e6 0x2c6c1bf81f30542 0xee45a58631000a 0x2f7c64384a30c1a) (w 0xf6c1f085df0e0a 0x1cdc3338481191e 0x7241718be30cd6 0xcd438c45df8382)) (q (w 0x234264ec4df17bf 0x1c12659c0eb038e 0x177a662ccb30cce 0x177e08a81171966) (w 0xd641a98b1b1865 0x323c2ef82e305fe 0x199c330848105c6 0x177e08a81171966)))) (q (q (q (w 0x1c64219833b12d5 0x1c3c25084df0a06 0xa6c11b496b81d2 0x18c400281f312ae) (w 0x128c1fe83b90832 0xb8c24081c112d6 0xff411c496b87b6 0x32741b284a304ea)) (q (w 0x12044b582ff066a 0x128a4b5c0e905c6 0x25ac3064c3390c6 0x12041718c8f190e) (w 0x2b7446646db8db6 0xefc4a68a4d0f72 0x12042ef86db0392 0x32cc330866b0e56))) (q (q (w 0x177e08a8117198a 0x177a36dc2a5013d 0x323c5d945df800e 0x8cc1fe83170946) (w 0x2c1c5d948cd8472 0x58a4b5c3bf129a 0xe6c30681a3067a 0x21e40598319062e)) (q (w 0x2ecc25183fd07f2 0x9f41288255013e 0x19f446681d704f6 0x1abc33086a10d2a) (w 0x2d2a04fc0070cce 0x323c3068b1b0c62 0xff41dc8879062e 0x27c35789530946))))) (q (q (q (q (w 0x1c33383e1035a 0x177c4fb80ad07b6 0x45408b84c107ce 0x2ce24081b3112e) (w 0x9d413b81a302c5 0xcf431886c30582 0x21e40f983170c1a 0x128c1fe83b91696)) (q (w 0x27c059886d1766 0x2b41ed83e1035a 0x120426085df13ee 0x1984350869507ce) (w 0x1c08a86670d5e 0x27e0d98897022e 0x27c24083db12d5 0x45c08a8007015a))) (q (q (w 0x120426085df13ee 0x27e1f381b3112e 0x27c01b89530945 0x225c26085df13ee) (w 0x27e24081b307ce 0xc02059cbf50945 0x2d2c173867716ce 0x129c0d1c48115fe)) (q (w 0x13d427d879517ce 0x222c05983db0902 0x225c260805f000e 0x2ce04f83e70902) (w 0x14e4306833518ed 0x103433b8aff0dee 0x29c418b8c8f07b6 0xd411a84c10fee)))) (q (q (q (w 0x120444b80ad005a 0x13ec27a83e7000e 0x27dc250809f09fa 0x2ce1f388250166) (w 0x6ce2408bff0945 0x23b2059c0b3013e 0xf1c173866b0e56 0x1294253830309f6)) (q (w 0x1ee20ebc1c9000e 0x1cac27d84a10cfe 0x17c0eb800717ce 0x253424084c1112e) (w 0x75e0598481013e 0xcfc1b483990a7d 0x1b841048319019e 0x1c8c39586930d66))) (q (q (w 0x2adc5608ae1089a 0x151413c829900be 0x2af411a86090c02 0xb401a81cd1a02) (w 0x13d427d84fd015a 0x27dc059809f000e 0x1204260889703ae 0x1f843cb8ad8813f)) (q (w 0x27c4a640ad803a 0x2c6a04fc4810166 0xf8c0d140b385ca 0xc0c30b8670819f) (w 0x4641a882e70c8a 0xedc27980070cbe 0x75e02a840a8347 0x13120d1c4bf0346)))))) (q (q (q (q (q (w 0x324434581a3019e 0x21f42e488730a66 0x129c27084371116 0x68e0038481094a) (w 0xb061dc83e31695 0x1e545f383e30f21 0x169c44243358946 0x6fc2f185670af6)) (q (w 0x15411b8235057e 0x1314330873500ba 0xee41608c910dee 0x146428e888b0902) (w 0xcd443e8007076e 0x21f42e488730a3a 0x68c07580e31116 0x68e04f80070902))) (q (q (w 0x1ca428e870d084d 0x2b742e38ab306b6 0x1e7c2708cb9060a 0xcd60e48481094a) (w 0x8d219ec0590e5d 0xcf4262805d00aa 0x147428c85bd067b 0xcd407580e310e6)) (q (w 0x12040d181c91586 0xe6a0d1c09f000e 0x140c1ad8be30166 0x1bdc36a8d170e16) (w 0x129c65c843710da 0x246c23c4335894a 0x1cc19e840b05fa 0x1b145f387030582)))) (q (q (q (w 0x38c24084190dee 0x10321b4c0070772 0x12643bd81a519ee 0x128c21084330972) (w 0x3a406e886d06d2 0x147c2918525066a 0x120400381a3013e 0xcd628f88188347)) (q (w 0x68e04f81a3104a 0x102a1b4c0471161 0x30a418043e780e6 0x7041af83048b7b) (w 0x18c6173866a8bbf 0x1c1c26281150cb1 0x19c621b85031476 0x6b233fc11501a9))) (q (q (w 0x7cc30684570af6 0x1438087050832 0x4c333866b1142 0x32cc1ab814f0cfe) (w 0xc042708c1b191e 0x1294253843705c6 0x53e46881c10902 0x198406781150989)) (q (w 0x53c338851f1922 0x129425384e1086e 0xb8c60d8c8f1966 0xa9c2f140cf8902) (w 0x6b40fd8cad0af6 0x105c271860d190e 0x53e39b848105c6 0x6c4306833b0e31))))) (q (q (q (q (w 0xcee17189570af6 0x6c417f8bdf0c19 0x102c19d81fb045a 0x14a4229844f08ae) (w 0x53c19dc71705c6 0x1204071866717ce 0x32b4326857a829f 0x149443144e383f6)) (q (w 0xb8c647814f0a46 0x53e0038be70902 0xcee5f384810675 0xc740fd864b0f59) (w 0x12fc2024671863e 0x140c219833b0ce2 0x3a40a784a309b6 0x27c0678be70e1e))) (q (q (w 0x12041718c1b1966 0x128a0a7c0070346 0x147464887950772 0x38c5f38661029e) (w 0x32cc04f8007019e 0x12041718c1b191e 0x136c28140cf8346 0x724240894d15ba)) (q (w 0x1c5f3870f01d2 0x32443ca85ba829f 0x2f9c330814f0a3a 0x33c0e488d101c6) (w 0xb8c6598c8f1836 0x27c00384810346 0x113c0eb84c4819f 0x464262414f88a6)))) (q (q (q (w 0x4c20c868d08a6 0x3ac003848117ce 0x1cc20441a381c6 0x7ec2bd41d787c6) (w 0x114c22784048677 0x28741fe87828a07 0x19ac06885bb898a 0x14a440584c48d27)) (q (w 0x1b1438886890232 0x1c37b86bb0dd2 0xe743524529846a 0x14a429985350cf6) (w 0x8e412982570662 0xc401982ed066e 0x1b4434980030072 0x1bdc20c86af0d76))) (q (q (w 0x129c21b84e1000e 0x1ba2019c481094a 0x1a3401c803109a2 0x15d406881191186) (w 0xcc2298457098a 0x12042538609000e 0xbb635787608067 0x1bdc229844f07cd)) (q (w 0x24000833d05da 0x129c27084370066 0x27c0038481094a 0x13f44364033819e) (w 0x23f43c08481094a 0xcc06787f11012 0xb2c0ca809c8067 0x15cc68b8b08813b))))))) (q (q (q (q (q (q (w 0x8d426282c51636 0xc408c86e90472 0xbb635d80030072 0x6a459d8b9b0e85) (w 0x12643f584d70eb6 0x108404e80cf0972 0x1a24176866b0192 0x106424086f70d8a)) (q (w 0x10dc003809f0a4a 0x13840198c8f10e6 0x120425284a7013e 0x21e402e84c485db) (w 0x1bdc35783e300e6 0xc9a0a7c001029e 0xbb440c43318c1e 0x13842528437029e))) (q (q (w 0x33c0198c8f094e 0xce2408007013e 0xbb627e8a710fed 0xcc28f8481094a) (w 0x16ea019c0cf013e 0xcde06586af0d76 0x120446182c70989 0x1bdc19b8037000e)) (q (w 0x120401b83b9029e 0x6fc19e42c7800e 0x323c06689211296 0x96e06e800704b6) (w 0xb1a19bc6170abd 0x148c12dc48104b6 0xb1a1f3c0370a4a 0x148c1f382c79012)))) (q (q (q (w 0x3845d943e78a4a 0x1dec0df833d09a3 0x120417788fd061a 0x200c43680dd000e) (w 0x149424083e70946 0x33c04f87eb10e6 0x147c3fb43e78066 0x146428e825a8a53)) (q (w 0x146428e82c7006e 0x128c27e8a7084b7 0x14a428f848104b6 0x33c04f803307ce) (w 0x96e325860c8067 0x2212163c5a70abd 0x115c19d887d178e 0x14a653b83e788a6))) (q (q (w 0x2c6a2ddc1151501 0xc411c82c50992 0x106439a866b0072 0x2abc292814f0dee) (w 0x14a41c08cbf0b76 0xf9c53a44c9876e 0x16ea1f3c007103e 0x347412dc2eb04b6)) (q (w 0x8d2294c481035a 0x2b2433580390062 0x19ec0fd85288cf7 0x12040a786f70832) (w 0xf9c4368525000e 0x10dc1db84e10992 0x1c24084a5094e 0x1326016840c87cf))))) (q (q (q (q (w 0x7e4262805910f1 0x14a6355865d022e 0x19aa349c5d503d1 0x16ec437832103f2) (w 0x16dc32846a58702 0xafc1628c930b5e 0x2e743308667047a 0x14a439686a5022e)) (q (w 0x14940038481006e 0x14a665f83810b76 0x1cb45f982c50d7d 0x16cc26885e115f2) (w 0x30d417481f903e6 0xe04003831d0642 0x5640a9839c8b5f 0x1a8c0cf839c8d57))) (q (q (w 0x1834317825d151e 0xc5c647842b035e 0x8d415f82c50596 0x2e74016803517e6) (w 0x14a425185af0d56 0x14941c085bb197e 0x6be1f380070902 0x21ca215c5a70ac5)) (q (w 0x27c0678033035e 0xb1e2a482c6835f 0x14a63f687ef0d72 0x1d52137c01d04dd) (w 0x744af46b3803a 0xdbe00e836e8e03 0x23e21b8c01d06e1 0x744a24705803a)))) (q (q (q (w 0x6e00e801a8e23 0x92010c01d0041 0x7459f4025803a 0x1c6600e8b3c8e2f) (w 0x2f82397c01d1749 0x745d14755803a 0x1e0e00e87a48ec3 0x262a3c8c01d18fd)) (q (w 0xee437b401d803a 0x21b4160825b035a 0x149429180070902 0x6bc412425b904a) (w 0x132621984c88f3f 0x10843d2c4330809 0x32c08b886d1766 0x33c1f38007098a))) (q (q (w 0x27c3cf85250a46 0x1eb624080330946 0x134421084c915f1 0x1494291800703ae) (w 0x21b424084a30f3e 0x27c067803307ce 0x8bc11682828993 0x1b843648363081a)) (q (w 0xe1421e843b0866 0x16ec210867103e6 0x132407080cd1592 0xf9c0d7800710da) (w 0x1e7c2928523019e 0x12fc24080330946 0x218a141c09f0f5a 0x32c33584c990da)))))) (q (q (q (q (q (w 0x131408b8007006e 0xf9c240828304b6 0x148c0d780cf0066 0x6be04f879f0a4a) (w 0x1e7c29285230991 0x7ec0038a170cf6 0x96e019809f035e 0x2bdc57c886d09a1)) (q (w 0x2b2450b825b0946 0x1e7c29281af03f6 0x33c04f848107ce 0x32520d7c033000e) (w 0x27c0d785190a3a 0x131212dc007006e 0x120412d81170582 0x6bc28c8033000e))) (q (q (w 0xf8419d425b813e 0x2bdc07642838b66 0x147c412433b9592 0x132604f81af07cf) (w 0x13141bd83b90ced 0x96c08a80cd0b76 0x147c01980070902 0x132404f81af0a32)) (q (w 0xe8418a860c819b 0x96e5518b1b0c66 0x1a140d68c770676 0x14d427d87950dee) (w 0x120406684a309fa 0x146428e8007019e 0x6bc28f84c91116 0x19ea066c09f0066)))) (q (q (q (w 0x53c0d68c7704b6 0x14d427d87950dee 0x222c06684a5094e 0xcc00380cf0902) (w 0x27c28c851f0a3a 0x21e2066c1af0992 0x1aa425185410806 0x2be432c84fd0332)) (q (w 0x10620a7c00715ee 0x129c27d867b0506 0x2b2450b814f094a 0x146426480cd03f6) (w 0x120401981af0a3a 0xce00380cf013e 0x1dd2066cbbb0469 0x23d4401414f8036))) (q (q (w 0x6be66486c2835b 0xca12dc37f0d8d 0xca141c481129a 0xefc5834315877e) (w 0x18ce1f3809e8993 0x206233bc4d1094d 0xbb414146338c66 0xbb604f851f019e)) (q (w 0x7360e68ac11579 0xdec2ac828106cd 0x3b420685bb045a 0xc54253833b039a) (w 0x1a14370872918ee 0x14d427d87950dee 0xbb414184fd0a66 0x27c240851d0a32))))) (q (q (q (q (w 0x18cc0198007019e 0x6c012873e839b 0xb542f38a1085db 0x6a43ad43158432) (w 0x1dec414809d0246 0x8a440182ef11fa 0xd9e0e688728677 0x191233dcc4f0245)) (q (w 0x1c4413786858ba2 0x62c1c7838d09de 0x1d0c0d480a1031e 0x27407a81050eb6) (w 0x1dec28086f70676 0x13cc40187ab11fa 0xcee1778d28813b 0x153428b80070139))) (q (q (w 0xa0c26d81cd0066 0x18cc1b3809f0a4a 0x2760e680cf0fd6 0xf1c1e28cb10d49) (w 0x14942918033000e 0xd9c1c085bb013e 0x2b72141c09d0c66 0x1aac2108b9d006a)) (q (w 0xa0c25184a70b5e 0x14941c08cbf0b76 0x73404e83670a46 0x33c04f84810c66) (w 0xcc2648033000e 0x2761718c1a8067 0x16b45d0409f97ce 0x840a740cf83be)))) (q (q (q (w 0x76c4d2414f804a 0xc32141c5ad039b 0x27421b3c1bb036e 0x93a1e2c5ad03b6) (w 0x1c7a264c3d50106 0x27a277c01b004a 0x2b2c5eb409f8902 0x14604780508b5f)) (q (w 0xe6a319c5a917b1 0x1a9617f8c6d04e6 0x15ea2b8c571040d 0xd64363479f8bc6) (w 0x17242b347ad86a6 0xcc3ee480b8b5a 0x128c2a689629053 0x33c43e48638902))) (q (q (w 0x128c1db80dd1052 0x20a62408863094a 0x218e01180190e7d 0x4e413780970e7d) (w 0x218c0be81790276 0x21be0f5876a90c7 0x1d1243cc1a50ef5 0x2fba458c1a50352)) (q (w 0x3a43c388cd834a 0x20a43fb84a501ba 0x20a624084b90932 0x233247cc1a50ed5) (w 0x77c319491b8202 0x251605280bc8c67 0x254e1ec8bdd1081 0x257e07980ff0e85)))))))) (q (q (q (q (q (q (q (w 0x25ae16982d904dd 0x19842dd83390cfd 0x27c18184a70072 0x1a6c240809d05c6) (w 0x1e4c1b788628673 0x24409d826e8cff 0x218e1b7817d02f2 0x20724c5c6a903a9)) (q (w 0x15c430649d197ba 0x27de0ef89888ae3 0x285e1c7838d04dd 0x3cc39d807f1935) (w 0x1e1c46681a501fe 0x1f7425c849909fa 0x20a643988290066 0x2fba466c1df1015))) (q (q (w 0x142c54b4a4d8326 0x29d648d877094e3 0x1f143b588fd0f85 0x2a06149864494ef) (w 0x6c0128021004d 0x130402f8cd09547 0x1fac4ba8868955f 0x1d8609c876092eb)) (q (w 0x260a1cfcacd073d 0x19da55bc3b7019e 0x13e424083db0582 0x2af61ac8c888cef) (w 0x13ba560c35b0cbd 0x8417644ef8042 0x2b3627e878685db 0x4430f85ab1069)))) (q (q (q (w 0xdbc50d826e906b 0x2b6614f82069437 0x1c4257fc2131609 0x15c247ac8f511fe) (w 0xc7418f864b070e 0x2c1650b89008ae3 0x384268866b1865 0xcd44144b3d81ce)) (q (w 0x83403f8244866b 0x6cc27e8a74967f 0xcd425c84991032 0xa8c10343358fc2) (w 0x20a428f87d094eb 0x1af458c4b4b8066 0xa8c0308b19840e 0x131461a83210ae6))) (q (q (w 0x20a41c085250902 0xb42044b678066 0x32525d0c3c1094e 0x189c5c54ba38782) (w 0x2e2e3c587c50e02 0x11542b982a31631 0xcc1c086551942 0x225c24084c100be)) (q (w 0x1cbc51c4ba59052 0xf841df87d50fa6 0x22b425384f30f16 0x2e2c17780dd15f6) (w 0x2d2c2608ba50f8a 0x20a419a80330902 0x2e2e13983a29697 0x19ea3b0c0230ec1))))) (q (q (q (q (w 0x21e42108bb38866 0x1542044bd7800e 0x13445ecc3e3098a 0x147c24084a117ae) (w 0x1c41485250a46 0xefc4ba8ab689a3 0x128c5a5851f156f 0x1346240882909a2)) (q (w 0x129a5efca170645 0x147c24084d1156e 0x285a268cb4b1052 0x23ac55bc98903b2) (w 0x3d43d787310e22 0x2f8647f88cd020a 0xefc5f088cd1305 0x120406e84a7076e))) (q (q (w 0x2ade3888ab6919b 0x13465a588cd09a1 0x2e842538b3d1739 0xe042dd84811746) (w 0x12fc08b83351052 0x1c2688b3d96ce 0x20a419a85230a4a 0x2d9e15385e089a3)) (q (w 0x1c6c2098c2519aa 0x1a3434884a317ae 0x230c08c83c101ce 0x13041f0805f0752) (w 0x120464288970196 0x1e52073c4d11052 0x32c07381b311ee 0x225c260805f0752)))) (q (q (q (w 0x20a42408c8509a2 0x6ce4ba880281cf 0xfe40d98a4d0a7d 0x126407384a7077e) (w 0x134424084c10972 0x39e5a588cd1696 0x39a0d9c1b11895 0x39e19a84d1174a)) (q (w 0x39c414851f0fd5 0xde430086528827 0x1fb401a83230aae 0x21044a98c8d0426) (w 0x1f7c3e187e30cee 0x128c260805f01ce 0x225c24084a70196 0x134601988290826))) (q (q (w 0x1204260895312fd 0x134401987c30fbe 0x2cf2209c0e70826 0x104c5d285230a4a) (w 0x20a419a80e70fc6 0x68c43c8bb281cf 0x2f6425380dd01d2 0x148c28f80e70902)) (q (w 0x85433f41a39052 0x68c2514335841e 0x21e409141a38902 0x9ba209c0dd01d2) (w 0x102a268ca1712f6 0x57402a819508f2 0xb0409b827d098a 0xb9c17281d51746)))))) (q (q (q (q (q (w 0x12041ad8be3060a 0x128428f80e70066 0x1b5434b86c50e06 0x148c21b84190d62) (w 0xf041d388290a4a 0x20a428f8819077e 0x149429184370842 0x576414851f074e)) (q (w 0x374074887917dd 0x12e424c815d115a 0x68c414851f01ce 0x285c1b78a8082bb) (w 0x185c30f832d071e 0x38c0758ca68347 0x1c44b84a70982 0x9f60ae80e70902))) (q (q (w 0x230c1ac82e7035d 0x28ec1c1862d0cbe 0x10dc1d3848119d6 0xefc1e08ae700be) (w 0xe9c56041af87c2 0x130441481af00be 0x39c0ae88970902 0xb064e889f8835f)) (q (w 0xd6417381d50605 0x1e5432f88c30d62 0xe9c0738033035e 0xf0444b805f0942) (w 0x13044148c85077e 0xb040d7c15d0902 0xf6413e84a107c2 0xb060ae84810982)))) (q (q (q (w 0x299c62a838d0e09 0x6bc3fc465f91d6 0x225a13ec2c104fa 0x1204252815d155e) (w 0x129a13ec0e704fa 0x17c07381af19a2 0x57444b84810982 0x6be019827d0f8e)) (q (w 0x39c0d78cd10949 0x225c24084c100be 0x320c644415d82ba 0x1afc2d8860d0362) (w 0x1af414f864b070a 0x15c418f831d0d6a 0xb8c24084bf07c2 0x6be29283130116))) (q (q (w 0x19ac5d187a50831 0x6bc2628ba1022a 0x22c240809d0066 0x148c073815d0626) (w 0x17820d7c8290a4a 0x108466a8c25070e 0x9f639b83130116 0xb064ab8a750ca9)) (q (w 0x1b0c05a82751a4d 0xb041c383850db6 0x10cc21e840d00f2 0x19bc35a81a104fa) (w 0x196432e867d0d42 0x129c075809f0cc2 0x32145d282e30066 0x22cc33b882907c2))))) (q (q (q (q (w 0x225c08a8481013a 0x574189808b01ce 0x2e8c33581b280f3 0xf8403c83c1077e) (w 0x2741718829190a 0x22cc189808b0902 0x5740738897022a 0x13d419c86fa80f3)) (q (w 0x19dc03c879509f6 0x22c240809d190a 0x45445988290626 0x6bc0ae80e7112e) (w 0x148c2928ba280f3 0x22c04e84a31052 0x1e425280e30626 0x2d6073815d0902))) (q (q (w 0x129405a8cf51165 0x27417180790946 0x20a4189808b0902 0x2bfa03cc15d01ce) (w 0x2564328887f06f2 0x2d62da85b30b6e 0x7c4109857710fd 0x21da073c5b50b66)) (q (w 0x256443f83bf0c66 0x1e43eb85b50b66 0x2a0a0aec3b70066 0x2c1c253887701ba) (w 0x16dc30682e102ba 0x120401987d70b6a 0x22220aec0790fe2 0xb842d980b512b2)))) (q (q (q (w 0x1834171880901ce 0x5742da84810b6e 0xce03c80330fae 0x220a03ccc310b11) (w 0x210426040b59122 0x57621b842081cf 0x16120d0cc9f0499 0x66c4c741af8bce)) (q (w 0xb4c106824c8367 0xb06019887084fb 0x13f429e851f111d 0x126425c891b0f0a) (w 0x12e448d87850332 0x211219cc0330932 0xce4160443380fe 0x93a19cc0331046))) (q (q (w 0x16b42b0443d8b5a 0xdd450744c58b92 0x16c6156818e8ae3 0xc2451189a504dd) (w 0x92c12782ab0e22 0x4041b883108613 0x19442eb858486e3 0x77c48183088c67)) (q (w 0x15840268c2c8613 0x1854186866f8ac6 0xa5c13746778c22 0xbc40ec826e8cfb) (w 0x1fd233fc30b0622 0xf5219cc0330672 0x1fc1da46db83c2 0x16b418484c50106))))))) (q (q (q (q (q (q (w 0x1312184c1df0b16 0x13a428a471b8a92 0x9bc00e81ae9053 0x230e1718bf69167) (w 0x228c22f896b0341 0x84c008883505ea 0x20d62eb85868343 0xec2466c03914dd)) (q (w 0x15c2bc48f793f6 0x69463149538812 0x89e155822692eb 0x1e124bdc51f1121) (w 0x6e412349a592ce 0x80c62e49d1836e 0x20d61ec8834941f 0x4ac5f7807f18a1))) (q (q (w 0x259c3c281a5124e 0x12e424c82c109ae 0xb0601983390902 0x2f7c0ed82d70489) (w 0x197c4224339810a 0x6945f78c6301e6 0x249e30b81cc8cbf 0x21451dc93f0ec5)) (q (w 0xc0c1ac81d494cf 0x33bc0ea4a758602 0x129c0ae84a49503 0x2abe16183a09507) (w 0x96a560c46b0809 0xd440be425b86f6 0xbd40d7826e95ff 0x189c50b832d0c3e)))) (q (q (q (w 0x1b7613d86dc967b 0x29c24f4c9ff13d1 0x6dc2624a718a26 0x2e7666f82069697) (w 0x1302450c1c71141 0x1a41fa44e389c6 0x28b623b8a2c9743 0x204a5d1c3a71745)) (q (w 0xa240f44ba58bbe 0x2f5e27e87849767 0x1a4e2af86930ac5 0x2f663e8859f10d1) (w 0x1e2c2cf899b0f5d 0x2f862c781b7037a 0x1c6a0f7c5c903dd 0x2474406471b83be))) (q (q (w 0x2ffe074891c97eb 0x241260dc59b19d1 0xca2a8c8d10aa2 0x30b64118c298b3a) (w 0x1612618c5971039 0x2a5c137801d0bd6 0x1e5c30786350c6e 0x30ce2d180328bd7)) (q (w 0xb4c2ff4c4b9046 0x10fc3aa85e718a3 0x157c0f083d5088a 0x1dc42a481cd098a) (w 0x1f1c2cb89ab103a 0x126440c85c91896 0x208c019858f0f2e 0x30b6616881b0fc2))))) (q (q (q (q (w 0xca407a821d0e71 0x315631382ef0616 0x165c40d871b1039 0x208c0198c5d8b3a) (w 0x30b662587c7185a 0x27b2625c5e51535 0x189c63349ed85aa 0x3086610826e98c7)) (q (w 0x32b2567c595159d 0x285c5dd4c678702 0x330c14485609777 0x330c142856098ff) (w 0x18d42858644850b 0x321e0f888349907 0x9ba644c1f10b0d 0x185c31b8c95963e))) (q (q (w 0x327e14b836e9937 0x1fea653ca17031d 0x16842408c7903ae 0x21c44218887077e) (w 0x17fc2eb87728ff7 0xf5421f85131963 0x15841428377009e 0x169c2a48cc30abe)) (q (w 0x2d428f85c90932 0x223c28f8bcd0f0a 0x21ec616848110e2 0x2d63fa87db0ff6) (w 0x1aca3fdc5a71761 0x11c429f4bb1942e 0x331633387ac88e3 0x331e225829711b5)))) (q (q (q (w 0x19142ea8a171841 0x332645082fe9843 0x236a667c60515dd 0xf543494cdf85ca) (w 0x33a60d581228d27 0x8da4d0c0ff1341 0x1ec4224ceb80e6 0x2a460248a9099df)) (q (w 0x279a554c1031551 0x135433949e785de 0x28c61778a308ce7 0x2d2a3d0c5950f41) (w 0x189c58f4b4b837a 0x25061d58940963f 0x2be2570c27915c1 0x16646574af9800e))) (q (q (w 0x2d563128b54995f 0x19fa646c0071919 0xd9c380467f96a2 0x33de2cf823299eb) (w 0x250a0aec3a702b9 0x186c57d43a78402 0x2bee1c28b089287 0x17aa0d0c5ab0341)) (q (w 0xf8c58b45eb8c2e 0x2c5e1d48cd49613 0x260219ac2130669 0x18440d1498195c6) (w 0x33561ba88de8347 0x15745e5801516dd 0x186c3228621096a 0x43c18885110616)))))) (q (q (q (q (q (w 0x164c4ca4b6f86ea 0x1d860798760932b 0x2c5a584c3a91611 0xdbc6104b1795c6) (w 0x68e0de81a29797 0x160a610c1f11751 0x7341374d1188b2 0x34565e586170c6e)) (q (w 0x3466307861b0659 0x1264438865f1349 0x163c3fa84810972 0x1fd232fc0b50582) (w 0xb0432f880d0aa2 0x185c3224551816a 0x172426284f3134b 0xc0c1a881bf115a))) (q (q (w 0x154443d82e30602 0x197c40680b50fea 0xedc19b86448aa3 0x2f343c2433789e6) (w 0x1342456c8fd0cbf 0x1e12517ca17145e 0x12e44388bcd1236 0x9f4422491b8932)) (q (w 0xdd444a88df0cfe 0x223c48d855084fb 0xccc09a4551985a 0x246e133875491bf) (w 0x30b268dc1991809 0x17d432248ad915a 0x185430d861f143e 0x295c09c830f108a)))) (q (q (q (w 0x2534279817d02f2 0xdd40d28029024a 0x220c5e68785191a 0x126425c84d71826) (w 0xbec2a880dd0902 0x203428f8897022e 0x1f6c44780b5115a 0x287e43d8871185a)) (q (w 0xf54289844902f9 0x220c2d385490abe 0x37424c85c91826 0xa43c281a506ea) (w 0x45c17d8bcd191a 0x147c40688970aa2 0x2d450f8c2d115a 0x2d63ed8871111e))) (q (q (w 0x335a2d8c5b112b5 0x225e4f5857b00ba 0x49233fc7110cfd 0x694447851f14ce) (w 0x21c405a8c2d01ba 0x1e1424c84b909ae 0x10ca456c55101d2 0xdd413e8cd5112a)) (q (w 0x30b42a880dd0cbe 0x21c405a82c10b1e 0x2d644788ad0fea 0x129213ecc5712c9) (w 0x163c2408905066e 0x21aa160c0b50066 0x1f4a19bc7d10b32 0x264a219c5a30b3a))))) (q (q (q (q (w 0x321c32a4551872a 0x197e28f89311942 0x2d401985a30fb9 0x1dcc22a8980912b) (w 0x30b4240851f1262 0x309a456c6450c56 0x10fc1ea49938b92 0x24144c8830493d7)) (q (w 0xcc2c780e906b6 0x287e1c0865e9323 0x299e05a84330065 0x2eb43888c9b1325) (w 0x189c2e4855f076e 0x1f425e6c549163e 0xa244568c278b46 0x13cc3fd856904e2))) (q (q (w 0x15242af83b70946 0xcc2c78a670b92 0x22b605a88950902 0x2f3450f85a30f89) (w 0x163c6168be114ce 0x309c24080b50066 0x163c2a488ad1986 0x299c2e480b50066)) (q (w 0x187c1934895912a 0x22543d446118c22 0x330a44ac0b50066 0x22b62a487fb0512) (w 0x299e05a8a590065 0xcc2c782131679 0x309e61480b4979b 0x309c643c59710e9)))) (q (q (q (w 0x2306460886a984f 0x175c19683790ca9 0xf642c485870c3e 0x326e28f86271262) (w 0x12041098c2910d2 0x1faa68ec0330b1e 0x2012690c7df143e 0x12046148869143e)) (q (w 0x225468e80330b1e 0x309c05a8c2d14ce 0x309e05a8a678066 0xbfc0d88c9d17b5) (w 0x203c171809f0946 0x12044238905179a 0x33642614c298ad2 0x327628f8a1f1262))) (q (q (w 0x1d5404e829704f9 0x13cc64e877b1006 0x2f3407180eb0946 0x30a44828991000e) (w 0x15341148c2d0902 0x1fec0df81cd0ad2 0x2d2c2e4855f076e 0xcc2c788950a92)) (q (w 0x2f34690427d816a 0x30b4240827d0fee 0x22542a481cd1696 0x2d4019858f184e) (w 0x1e1c5828d1484fb 0x157c1db84a309e6 0xcc2c78481039a 0x26ac44a8b4b0b92))))))))) (q (q (q (q (q (q (q (q (w 0xedc4c94991816a 0xe3c3c383c506de 0x264430b8611142e 0x22545a584811356) (w 0x1e524c8cc2710e6 0x22144078893013e 0x120448284a31116 0x331204fc08b04fa)) (q (w 0x2dd417f80e301d6 0x203c17188d1013a 0x22c240888b110a 0x27c1db880b037e) (w 0x30b413e8c27112a 0x27e3fb899110e6 0x17c66883fb094d 0x120428f89310986))) (q (q (w 0x202a1fdc0b50066 0xd441db8305037e 0x225424082c1094e 0x165c43542c18b92) (w 0x2d4019831307f6 0x15b41518c569017 0x17c1c089650caa 0x147c49883fb126e)) (q (w 0x225411480330902 0xfee05a8c2d000e 0x2741008cc50d49 0x200c1c0896505c6) (w 0x202c1fd886b10da 0x1c16080e301d6 0x153444a82290902 0x30b404f827d184e)))) (q (q (q (w 0x27e2cb87ee813b 0x27405a803304fa 0x2d62cb8806813b 0x309a13ec59d10d1) (w 0x27604e88950612 0x1eba160c59d190d 0x6c1da43fb8b3a 0x31b2240c021004a)) (q (w 0x26022b6c25306a6 0x123c4e1480b99fa 0xc140e887fc9127 0x15c10448959276) (w 0x141c28684ee920b 0x2ec41b786849323 0x264e1ad881a8d0b 0xe7418083791375))) (q (q (w 0x26ee19e8cd69357 0x63a582c2bf1639 0x116c0624b1d814e 0x2f2a5d8c0a7031e) (w 0x86415d4bcd852e 0x141c286882c984f 0x30b6156826e9853 0x1eb409d80970cf9)) (q (w 0x434333817902fa 0x143455140298052 0x2a8e288867d8a0e 0x18ac68c8b110b09) (w 0x2cf42e886450c2e 0x7844d94b118c4e 0x228c19641e18a92 0x226c32783790bae))))) (q (q (q (q (w 0x189c28f8c9b0c06 0x2cf63d688949147 0x22561c183951129 0x31b61aa835d0d8d) (w 0x148c243862d09cd 0xd5c1af86c6990f 0x1ec41e188ee9937 0xb9c06a4cd183a2)) (q (w 0x84c2d588a299b3 0x347617283009a2b 0xc1207dc0fb1369 0x287a4dac3591716) (w 0xe0428f889b0b56 0x147c44d865e9717 0xc7c03084c68cbf 0x2e0c4b24d21822e))) (q (q (w 0x1d43304d259186 0x185c31586329a53 0x841fa46338c1e 0xf2c2c4858508be) (w 0x18dc31a84b5003a 0x16a42a4860f0c32 0xf642eb88ba803b 0x8e245dcbdd18d2)) (q (w 0x941d74bdd8596 0xf441e5842d0042 0x941d984b498d3 0x10b4010801b0e32) (w 0x34ae10988a28e33 0xea61d483ab0981 0x1ed442484551605 0x188450a43ab898e)))) (q (q (q (w 0x130c153889a9093 0x2662581c3ab0f6a 0x26662888635091a 0x160e481c10009) (w 0x34b63b78d2b0ef5 0xe8c1ce837d1635 0x22c17180049a5f 0x14340a740058626)) (q (w 0x10c05f4d318a0e 0x1b0a699c3d70092 0x349269ac2ff0382 0x2c0a692c6c30d6e) (w 0x1c29184871266 0x25a411582069267 0x3bc1ad823d05fe 0x196432e86810d6a))) (q (q (w 0x25941c082e3000e 0x196434080ee8457 0xd417f4d37800e 0x33362448ccc9a73) (w 0x2b6a69dc1a710c5 0x2b6e624853f150e 0x130a69ec60b05fd 0x34fe69b88550912)) (q (w 0x19540f888351261 0xe0428f89231136 0x35060398234906b 0x350e1c381f312ad) (w 0x199a6a2c4ff11b5 0x41c3a14d4781be 0x28405f4d4981ee 0x269c31585bc9a97)))))) (q (q (q (q (q (w 0x199c64d45bd8ca6 0x24741ad877a9a9b 0x1b226a7c0dd0206 0x16ec6668671053e) (w 0x228424481151592 0x247413d82e30f1a 0x45c54c411591a2 0x45617181150ce3)) (q (w 0x21e254cc48f0969 0x21241374ac986b6 0x21260248097096a 0x186463984490969) (w 0x17c42c68bf107e2 0x87458881a30bea 0x4ec09e88490e86 0x40c4e2817d02f2))) (q (q (w 0x1eac1a8835b0ef6 0x87448541a38c4e 0x189c06e8d490602 0x321419e8c7487e3) (w 0xb9c01b83bb1266 0x8ec3f283050c16 0x16362d180070392 0x2bdc3bd8d471635)) (q (w 0x2c440f8817d0466 0xb9445687ab10da 0xedc18282ff03ae 0x330c2af81bf0516) (w 0x15242e487fb0b4e 0x68c1f8858d10d2 0xc4c43680070ad2 0x1eac0d087d10b46)))) (q (q (q (w 0x2f1c43443f18972 0x12ac3bd835b0b1a 0x21b42b483f10a22 0x1eac0d087d10626) (w 0x278418243f18972 0x21a45ec81c90fca 0x186454e45f18fa2 0x22b40df8645060a)) (q (w 0x17c42e485a70ff6 0x163443441a38346 0x17fa2f8c7d110da 0x17242d382851a22) (w 0xd6c2f285f10a92 0x141c286877b18e6 0x6841f881a30a22 0xc4c3d585690972))) (q (q (w 0x342c3e841a38c4e 0xde40d4875b0596 0x64c564839d0746 0x7ba0d1c8190346) (w 0x18cc1248bf10516 0x7be2d5896b00fe 0x1d6c2d182cb17e5 0x454091822b00f6)) (q (w 0x4ec3a181ef0fa2 0x5e407d817d0052 0xd6c1a9877b0a22 0x1c2b4809d06a2) (w 0x16ec6a787ab10da 0x7c446181170702 0x21c40d1880312ca 0xbfc01a822a83df))))) (q (q (q (q (w 0x7ba115c2e3123a 0x16ec08b822b1592 0x15a404e83811186 0x68e43881a31006) (w 0x7be06f80e50ccd 0x20621f8c5c90ff5 0x21343f588730346 0x7bc64d41a3813a)) (q (w 0x17c6111832283df 0x2126283848d095d 0x242e2e485a71159 0x24e2499c4770ebd) (w 0x63a49cc47f0c0e 0x2945d8818909da 0x7242d0823889db 0x276623b89d893c3))) (q (q (w 0x2a763fc835b0edd 0x7ba192cbb90649 0xb8c6a188d10ce2 0x2c4623d875a9593) (w 0x31ca504ca091489 0x5da5d8c5070a1a 0x2aca54fc4b5153e 0x8ec37e83bb19c6)) (q (w 0x15142ce81c90f42 0x168c50084e29773 0x199a271c1fb07c2 0xb9c01b8b1b067a) (w 0x1f94182860b05ca 0x167c0e48ac30476 0x224418c889a9403 0x1062561cba9113e)))) (q (q (q (w 0x321c29d847308da 0x198456d814b02a6 0x247417f80350cd6 0xb8c6908ccd000e) (w 0x34dc4658bf2978f 0x2b241978ccd1197 0x19c4003851f1a86 0x17645dc4ac985c6)) (q (w 0x22444ca860b090e 0x10643188bb898eb 0x2af463746318a46 0x22442ed8aeb0c16) (w 0x16445228995113e 0x24f25dccae715c6 0x28060cc835b1402 0x19a40e387ad05fd))) (q (q (w 0x182c244811919ae 0x227c44881f703fa 0x10cc43b84e31752 0xea271c7d30a3e) (w 0xee0e583c300ea 0xf6c1f186fb0cc2 0x13fc0aa815309ee 0x2e120aac53b13a6)) (q (w 0x7b2637c25f05aa 0xbc40568a57138e 0x1d42056c79704de 0xa8c5b649c788ee) (w 0x19546508adb1122 0xe040cc81171136 0x1f744e0876b126e 0x31da5b6c4b90fae))))))) (q (q (q (q (q (q (w 0x13fc2a04d0b98da 0x2c946854d1188e6 0x2a1c37b888c964b 0x18b44488980911b) (w 0x1ec3ba4d0b890e 0x4240d4833a9a8f 0x35463b787450677 0x223629f800b1119)) (q (w 0x197435f807519f9 0x321415185e10e5a 0x45c44d86551942 0x1eec49b8381199a) (w 0x1dc5ee4d5395ce 0x57c3ad81bf17bb 0x355617787d10676 0x20bc6a9880317b2))) (q (q (w 0x2f665ec87d110da 0x7cc49189a319ed 0x2c6c5fd835118da 0x103455a82389347) (w 0x199c0e580750ab2 0x2ad637b83bb03ae 0x1cd44d182571589 0xe042dd8109156a)) (q (w 0x1494436882f0f76 0xdf459449a38a46 0x2b165f98d3e956b 0x19c466683851991) (w 0x2b944504b2985c6 0x333459482ff0ce2 0x9ba572cae305c6 0xcb44014b2985aa)))) (q (q (q (w 0x26ea5f9c3790702 0xb8c17388a701ca 0x72411d83050c16 0x332640d87e10ee2) (w 0xb9c45380371375 0x72411d83050c16 0x1f824ddcae50fca 0x22845644bd597aa)) (q (w 0x3484666832f022a 0x45628f8ae505c6 0x31ea450cb510f1d 0x342c37b4ac983f6) (w 0x14fc6248d170016 0x147c1d182c5073a 0x2d4608484b495cb 0x6b2380c1090e01))) (q (q (w 0x279455e41ad8212 0xa6c5708d17039e 0x27961ad893d073a 0x1c0263dc7c916d9) (w 0x57c02784b50c26 0x235467bc2ef139e 0x23563e2878b0f86 0x31ec46a859d13c9)) (q (w 0x312429f800b0dee 0x1f7428f8a8715ce 0x1f4c3eb87c9013a 0x23563e381990292) (w 0x235427989c10a79 0x23563e381990972 0x26040e788ef1579 0x29dc5dc88ef87f2))))) (q (q (q (q (w 0x121c3168931117e 0x14f429f800b18b6 0x1f5c3e4809d1892 0x2ee625c89c10fba) (w 0x13b45c9c0811725 0xe6c3e28379138a 0x31263dc7dd17f6 0x24c03d802108f6)) (q (w 0x5f407d813d0e3e 0x342e08181791342 0x32c0e8805f1a6d 0x226c2de82ff1262) (w 0x1f0c1cb89a71222 0xd4431f837518f6 0x34ec05282d51a16 0x2740c9819b0e96))) (q (q (w 0x27043ee85110f16 0x7463b581030972 0x1f4c0e8859d1771 0x16320e8c8d50f8e) (w 0x163628f8bc718ea 0x2d8452b8a91128d 0x6a408483730e22 0xfd410f858691ab)) (q (w 0x2e1405380a50142 0x17d42fc85cf0ba2 0xe1c32945f98bde 0x19143b9862b0bc2) (w 0x1eec40e88d50bf2 0x1f840d4833b0ff2 0x12e423b87510b1a 0x13cc0a4879703a2)))) (q (q (q (w 0x1bdc39a846b0a7a 0x3124408853f0016 0x209440d8a870a3e 0x180455c458d903e) (w 0x7141408ce30dfa 0x564476836104a2 0x1ca439a858d065e 0x14fc00586f70dbe)) (q (w 0x20445438c490a7a 0x167c412851f103e 0x552128c81b03a2 0x284c32241559856) (w 0x163608488d506c3 0x30c5c0807b12ed 0x31bc05682db018a 0x14343208a97014e))) (q (q (w 0x11ac2fc858d0a0e 0x12e43dd881d02aa 0x207c3cb881b1022 0x333408481930292) (w 0x65c3a8833b0ff2 0x26ec056c8250a3e 0x209428f88111992 0x52440d81d10b3e)) (q (w 0x2b43f0415584a2 0x11b437b872911da 0x207c40d881108e6 0x5440a6853b190e) (w 0x147c128815502ae 0x206c0e8859f104a 0x2a845b2817c815b 0x5565ea87e1029b)))))) (q (q (q (q (q (w 0xfe43a887e50356 0x40c288881b08ee 0x45437442518ee2 0x1afc35e8363039e) (w 0x178439687370db2 0x17c2cf88910802 0x147c19784c31262 0x309449882a704a2)) (q (w 0x2c62d8487120e 0x274624853d0a7e 0x209428f881f1022 0x2b440d81d10b3e) (w 0x40c288815484a3 0x316428241558ee2 0xe2437387368677 0x241c61282a70bc2))) (q (q (w 0x163656e833a86c7 0x14ec23984010fb1 0x224464283630b1a 0x24e419e832f1262) (w 0x5540e481151376 0x144408182510326 0x204404e80ad0ee2 0x167c412851f103e)) (q (w 0xc12056c81b03a2 0x48a08ac15702a6 0x3334131415580f6 0x229c69042518752) (w 0x33341d4866b04a2 0x2e005853e84a3 0x2be4ca80af1489 0x9440ac815b0075)))) (q (q (q (w 0xee0cc853d18ee 0xec407862719e9 0x222c0038a010fee 0x106439680af110a) (w 0x13dc62486c50dee 0x222c00381990a7a 0x1c500868f08da 0x223201dc1990a7e)) (q (w 0x3124571815995ce 0x27401d415b8332 0x744056800702b6 0x12d4247873a8077) (w 0x23c0628d3300f6 0xb545b080a50126 0x1d94288810310c6 0x2b120adc7870f82))) (q (q (w 0x23b44b0823900ae 0x23c6a342638392 0xb545b089c509da 0x1f7c2888863071e) (w 0xd8e3b6874d0f1e 0xea61ba85110299 0x98c46383631aa2 0x56c5738d531636)) (q (w 0x1c8c0c9819b08d6 0x1b0437b853d0a76 0x2b404e84b90676 0xec00381d10b3e) (w 0x11f423d871886c7 0x66c2c6c76502b6 0x40c288853f0326 0x6ac0ad45f98f0e))))) (q (q (q (q (w 0x11ac3c384770eca 0x241236cc4d90bf2 0x33f439b82330d7a 0x22fc4c085e1038a) (w 0x3440e589208dd3 0x15142b9860d0466 0xe5c1ca89bb0dd2 0x22fc26184c100be)) (q (w 0x100440546e98706 0x3094374853f1122 0x1b64573862d120e 0x2b41b184870982) (w 0xec00381d10b3e 0x1b66571888a86c7 0x320c3dc83750fed 0x17dc29d85f90876))) (q (q (w 0x1e1c0ad84730776 0x17de624819b0326 0x71430085451301 0x2b7421b85530dd3) (w 0x1ba42ac47198876 0x14ec21a84310aa6 0x2b41b185f70e32 0x1b6401d81d10b3e)) (q (w 0x123409e8a9e86c7 0x14fc2fc8193083e 0x107e3c381030a22 0x98c46345f788da) (w 0x167c1ed8d5313a6 0x1c9c58d840f000e 0x13cc282870b0e1a 0x1b640e8809d0a76)))) (q (q (q (w 0x17dc5738417081e 0x98e05683630076 0x113422884e51261 0x2b41b185f704c6) (w 0x33dc407403b8076 0x13cc27f86f7164a 0x1f044458199000e 0xd8e313870084c7)) (q (w 0x2c94057880f110a 0x66436286f70e5a 0x28043fb87c11116 0x98c2a08473000e) (w 0x147c04e868f0fee 0x66401d85190a3a 0x2b40e880071402 0x40c288858c815f))) (q (q (w 0xcec4c742638f0e 0x98c0cd80771a06 0x1e1c44581a51332 0x147c28b8007013a) (w 0xec05785190a3a 0xee0e8859f015a 0x3022057c0a518dd 0x147c0ac426385aa)) (q (w 0x2b40e881598332 0xec43e883310ee 0xd642718980889b 0x201447e87ed15ca) (w 0x14f419d84df117e 0x2b40e8809d0016 0x21f428f883310ee 0x138e01d844d0efa)))))))) (q (q (q (q (q (q (w 0xde42eb8c271009 0x241c61288bf10ea 0x274c19d84df07c2 0x147c41988770a76) (w 0xf5c54c873089cb 0x275c062809300f6 0x29416a810316c2 0x274c1ed84e48b1b)) (q (w 0xb54052858d08d6 0x64c0cd875d10c6 0x1ebc056809d09c6 0x40c288887d0a3e) (w 0x168c01d844d0efa 0x147c00541d183a2 0xd7416283a2889b 0x147c0cc8c4889c7))) (q (q (w 0x5dc04783d689cb 0x27c4246813d096a 0x40c431858d08f6 0x1ebc0c9819b0eba) (w 0x13943be8c490a22 0x21f428f81d1085e 0x2e9201dc03b015a 0x122464d86611a72)) (q (w 0x227c0fb805d0c16 0x32c2056cba91122 0x169c2a4890b050a 0x2b440e41d18b92) (w 0x204401d87e103a2 0x2b6412851f103e 0x7ec44d8a3d0ff1 0x147c5d4889103e2)))) (q (q (q (w 0xc643da44e5904a 0xe1c03a85e1046a 0x163628f865f04a2 0x1fe462a8b1f0e21) (w 0x1fec0df81e70b1a 0x139440e85a70a92 0x106437b872d015a 0x1f1c54386c50df6)) (q (w 0x1e5c408803b0b92 0x14f4279800b103e 0x209428f853f08d6 0xa3416a8754815b) (w 0x20742d387fb0bfe 0x175c23b88910ea2 0x1dc462d8487184a 0xec2e4809d015a))) (q (q (w 0x2c40f87971022 0x14fc235853d09e6 0x193a056c8250a3e 0x180c44d858d96ce) (w 0x2b41f38c488bef 0x17da056c7c70b46 0xf6c2fcc6f70e6a 0x1f8408484e513a6)) (q (w 0x55c0a984ff0602 0x207c003853b09e6 0x1ba6243860b104a 0x1bdc39a84e50bed) (w 0x121c374847308da 0x1396412881f000e 0x1bc3f081090245 0x64c29d840d022a))))) (q (q (q (q (w 0x1fe418c865e822b 0x100411a81f11146 0x157c0df83b7022a 0x20742d385490ff6) (w 0x139426088910986 0x12f41d54115904a 0x10344e9807507c2 0x226c301864f054e)) (q (w 0xeae23f84b5076e 0x11cc360869d0339 0xedc63c8a2d0756 0x1c23f8487096a) (w 0x67433086a08757 0x160a272c007199a 0x298c31381d10be6 0x15242d388250ff2))) (q (q (w 0x139403a82348dd3 0x28b4374865f0632 0x1fec2af81bf076e 0xf8c40e85a70a92) (w 0x130444884c307b2 0x1dc428881030756 0xec41285c9022a 0xf9c40f87c7015a)) (q (w 0x2b42d187c6815b 0x15d40fb85e2815b 0x22441f08ba90c0e 0xc660df87fa822b) (w 0xf8430385af098d 0xd8c0e843ab9122 0x1f743e283ab0faa 0xd8e003878b16da)))) (q (q (q (w 0xa3432286351895 0x1c045e883cb115a 0x152431387fb0abe 0x1f0440788850b4e) (w 0xd8c0ac8b25022a 0x172437b86bb0e6a 0x13dc235846d0db2 0x2b401d853d0a7e)) (q (w 0x4566888149000e 0x178c1728af10af5 0xd6c49e82bf1636 0x7c43cf41598e6a) (w 0x1cbc3888323052e 0x1c04177860f0616 0xf840ac868f0fee 0x1cd43e0888b013a))) (q (q (w 0x2ce05982fe82b3 0x6fc3fb835b127a 0x221431387fb0e02 0x1bdc592880f02b2) (w 0x270444587c10b92 0x45428f851d0a32 0x1c056803b0972 0xafc63641159a22)) (q (w 0x63c1bc839d0742 0x1d9437b80a70352 0x14644e0888b1536 0x11dc23685170a3e) (w 0x141c28685410a7a 0x12e4688811509e6 0x14f208ac007015a 0x1a3a0acc51909ee)))))) (q (q (q (w 0xbec53b4363916e 0x1f743ea88bf03a2 0x34ec2d3826283a3 0x1f043b288850206) (w 0xe8a131c5c90f0e 0x98c4c082c51102 0x1304448840103a2 0x11b462d848709be)) (q (w 0x1c01d809d08ee 0x13cc36c8c49022a 0x14fc23580ad0a7a 0x31403d873a83a3) (w 0x34ec16a80a51702 0x1f0423584770eca 0x11ec13143e3834a 0x1dc202876507c2))) (q (q (w 0x10bc68184371536 0x1d841f185410676 0x6944cc85110206 0x14644e087871116) (w 0x74428b851f0a3a 0x1c01d809d0972 0x2dec3ea4115822a 0xdd463d890b072e)) (q (w 0xb543ee8d0b06a2 0x2940c9803b0972 0x1e2c28881031a76 0x66c3a581990ed6) (w 0x19620e8c0ad022a 0x102c018848900e6 0xf6c63c87070982 0x272c33b0a0a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,17614035657403322253988199937570127876),(3,67),(5,4685909895568966672416),(6,1076487869660152004),(7,8781695141208258961583),(8,127005875388585),(9,1805979735667294212),(13,119860593524869),(14,5091456808033839826315145712574612),(16,119860593524871),(18,119860593524883),(19,702641815212294172),(20,164643002765990450574949572870359628952932143062990854),(25,66527433515093),(29,8412674656699283152983),(31,14496825477),(37,119989023840511190087385094),(40,59243416400319521383055493),(60,74357498236005668575559814),(69,1491011),(78,712789),(79,1035926878462746676),(85,999912929481842848),(86,7859069646664630984768),(87,7674764365205163180177),(89,1000287590675154024491852832804),(90,1035927977974374454),(102,7010586963918794817544),(103,1031432078955454612),(115,8486312973522206081076),(120,14430150813),(125,8117526762517664342163),(138,64381498545480505989193760),(150,972865490375549061),(166,4624934147632103109475549521879188),(167,981897982156111924),(170,87970863521927),(172,436899197472735261),(173,68916630967845955106471952),(174,32040076413534073967386652),(175,117110136520868),(208,1040449173949063330),(209,127005673390167),(214,959370086870417462),(215,9076843046387410395302),(216,224307217989731),(217,53332488495121),(218,99515802632276),(230,1044961022799356073),(232,527413236084576305063945494568),(233,10773132750418941878276),(234,10773348923201055662084),(235,468422194566078471),(240,8560329707623531487365),(244,810742502202318980),(245,436895897461628957),(246,1026915284316102788),(247,262463237855265752723526688774),(258,10846928735012546469894),(259,10847144907794660253702),(260,10847144912193109417990),(271,819750800968704134),(272,572017632124346423),(273,1035923583082487942),(274,1035927981128999046),(275,1035927981732978822),(277,2576118584821616920300393014116358),(280,468412297619251205),(285,454896551270432809),(286,292768063861006357),(287,103908211408944),(288,972894627433259077),(289,126457663250575),(296,1842023930479960068),(301,14905446628856175190060),(302,1806001728584532012),(305,567043036772032763907247669264),(308,3837377684775725842509),(310,441403896880578610),(311,102266259734690),(318,125352446599264),(321,125909249401001),(322,71335183677961894102442152),(326,1071984268623061157),(329,8744747577974843482260),(336,30239925592079),(344,122058073039008),(352,126459139006569),(355,129757876101316),(367,15089914069593136472110),(374,981897982156128310),(388,15369412777),(394,127005875363985),(396,129757876101157),(401,12752183462),(402,74355948493304299130757207),(405,135252682399925),(407,69825297096763),(408,138001461469362),(410,571994795305676177631071076406),(411,1035920281392980064),(412,8449433037410657386641),(413,262471399174598936929398964252),(414,3837314625581896466439),(423,9224227824150620029085),(432,1062970470956441748),(433,45037135738489616807993364),(435,12148039828),(436,98967322140813),(439,103915527094429),(440,815247201072857245),(453,96113661366432238636785710),(463,257522661737749244834262409248),(466,80273342496835),(467,468430989786751023),(468,68916630846253165496737940),(469,88859885128365020432220200),(470,544992186539229222),(471,887298196832829572),(472,896305396087570564),(473,950348591616016516),(474,124804368744580),(482,125907236135081),(484,11953940565911115702276),(489,436884902143926289),(490,116561924366468),(491,125358017388676),(497,66496713023056767064219729),(499,53332690001984),(500,4464575992130506661895),(501,12027736550504854511622),(504,15504023716),(506,117661570228358),(507,126457663250566),(509,125355265302633),(520,135254628827351),(521,612542331585208341),(522,14497128581),(524,15053020595190753755202),(526,923326993851793540),(527,564565037863044291778631442460),(528,262472305979671133941301526556),(529,932334193106534532),(531,1567305453124837404),(532,986377388634980484),(533,1040457423172173988),(534,119860593524899),(537,125355600846953),(542,1031421083033829512),(550,572010484829118496),(568,436900846203306001),(570,436895898266763281),(576,124809201172684),(587,981902380739747986),(590,972895731307823287),(610,125909249368228),(612,70125519875978382674305188),(613,122060287959238),(616,67102135280663800927486109),(624,52232909922324),(625,292758717542432797),(626,9683608118112734106264317103304227965403251679260),(630,64684541904860422899638408),(631,981897982156013608),(641,57180980633668),(660,882804489857040436),(661,311992929939422362203222278210),(675,31435797966661147397955637),(677,9224480048822248685746),(680,4538191810746502094868),(685,128106796458149),(693,972895729294057607),(694,2028404388097574235847704354897926),(696,12148048029),(703,131407277514886),(707,1071984270166769830),(709,125906229469331),(710,110621398517228527652814911),(728,999899184713957518),(732,31435797989182994966487072),(733,47832917008403),(734,71334740496664387394117652),(735,468429892288667684),(737,200118431940684),(738,200118431940652),(739,200118431744044),(751,238715522013962260),(752,1648378493358686254),(753,1648386740299874350),(757,75868655510511857597489216),(758,131407076245678),(760,8486358058452586397830),(763,13503588675189469765710),(764,2576128493783167437888082309382210),(776,15235268791),(792,95043736254016654947320262199484480190926699318263812),(793,9261310487120478986302),(811,16322454104337234301960198),(812,1751936540138848260),(813,436895898602283028),(814,1769950938648330244),(815,70126220505421030774784055),(816,1787965337157812228),(817,414377898519330836),(818,1751958533056086060),(819,1823994134176776196),(820,3318039),(821,1842008532686258180),(822,945855437886095507),(823,8560320698774942154901),(824,391843407506776071),(825,122060220833975),(826,1107986125593821247),(827,9113736533434378395812),(828,3350797),(829,720657311219712068),(830,995412629462941724),(831,815247201408401556),(833,468429892758446116),(834,75566387112568912245702813),(835,3186967),(837,3252503),(839,81922072674356),(840,3350807),(841,574473397570472581673432449156),(844,3318043),(845,3350811),(850,16616688747296235092697038377055305734),(851,3350817),(853,418870503634346005),(854,3252517),(856,3350821),(857,127006345191596),(859,3252519),(860,130304208306228),(862,3350823),(863,1769972931565568044),(864,14352044320389790793794),(865,1783483730447679532),(866,14499618272979467206722),(867,1819512527466643500),(868,1842030525603495980),(871,3285297),(873,3350833),(874,14794766178158820032578),(875,262474119626695511910847709250),(876,876638),(877,8449563661043385049253),(878,32038895677780574146437148),(880,3350845),(881,3187007),(883,3350847),(885,3252549),(886,3318085),(888,3252551),(889,3285319),(891,14942340130748496445506),(892,127005338443912),(893,14610298737421724516418),(894,544994935452770340),(895,9261305965378909757502),(896,1108002618603905186),(898,105015844151461),(900,3219805),(902,3318109),(904,103915996954786),(906,463926290647785513),(907,68916815471344631917691028),(909,127008962420905),(910,80273342496875),(911,756685010740740136),(920,1026900988382969956),(921,954843394345042004),(924,80273342496832),(925,80273342496894),(926,963850593599782998),(927,819735405523927094),(928,1035908187637710950),(929,80273342496864),(931,999917328870719671),(932,657604719426961424),(937,436884902009765905),(938,8707854090377985540253),(944,999920074294010003),(947,62870636581020078424784960),(953,8707854098071546609758),(954,810728206269186100),(961,981897982156251301),(964,468429892288651341),(966,454893802491289620),(968,71939646596761015184359593),(970,123314344747336099095494722),(972,135252212498579),(973,98417364082708),(976,463926291520200745),(978,468425493705179204),(980,126455112474729),(982,14905446628856040955950),(984,454892702778163205),(988,3984965149812410720297),(991,121510263562405),(997,3837377668281373466660),(1010,3837377668281373466665),(1017,4501505510174120886311),(1021,129757876101284),(1022,2150098844208105591415719610859524),(1033,2150098844208105591415721020260358),(1040,572024230267854903),(1044,1004424227167240348),(1046,119860593524856),(1048,8560329705973257527462),(1050,574473998380409084107232305202),(1051,9076653868803640696852),(1052,1031423831812767891),(1053,1062977070777794597),(1054,3837283092687923503141),(1055,262474118076966323544475885574),(1056,1035926876180766772),(1058,80273342496888),(1060,120411020501188),(1066,243207025671061508),(1073,66497340275413366634348689),(1079,50780640244861320179392552),(1084,10805313564),(1092,824256599484776550),(1096,56631157776466),(1097,959364587702091923),(1098,21103644618587364169443817899631476742),(1099,272378244514514771674629554180),(1100,6383316631413488566420),(1101,69825297276990),(1102,3837386676579804168214),(1103,56631157776406),(1104,12617801780),(1105,70126220757660545743331415),(1106,67624126308374),(1108,34088551882774),(1109,105015374364819),(1110,71335183686970743228629160),(1111,130306355789908),(1112,10804756496),(1113,609136625549358421578226147490),(1114,12950091770787864870978),(1115,292763115253374996),(1116,127558718603460),(1117,69823915515782242878865495),(1118,3726535066004918345748),(1119,572024229194113079),(1120,1035953266741813344),(1121,571992890495377430),(1122,104464141992078),(1123,81919253839900),(1124,3173137230899041058820),(1125,1182081066944954317904660119170084953718407174),(1126,3136216737647807332357),(1127,122056328036494),(1128,30240126828564),(1129,137451570831453),(1131,819737051435286580),(1132,81921670021172),(1133,262470492037476332793191841836),(1134,33539064520742),(1135,1270064577035599899),(1136,117110606307475),(1137,135252212596799),(1138,29319587216278420849852428),(1139,990910679707459732),(1140,572008835561603134),(1141,104465886945415),(1143,172883715232395628483089323289300674551861),(1144,118757793104008),(1145,454910295165706260),(1146,824258248953839764),(1147,74356280534697629862477956),(1148,92369781587996),(1149,572010484829126688),(1150,12282405021),(1151,12282355881),(1152,104465886994601),(1153,127554691555464),(1155,69825498669118),(1156,14161469606),(1157,1040457420689014952),(1158,46733808001044),(1159,9224371956933029240979),(1161,118209782366374),(1162,14429741110),(1163,292763116192899092),(1164,671072082297528349),(1165,8707854097524811120797),(1166,32989040254996),(1167,88515048603696),(1169,571992890495352870),(1170,90719708946482),(1171,1130531065188163753),(1172,963879734416244878),(1173,9076816018191838306482),(1174,103913848479780),(1175,45633759518740),(1176,572010484829143110),(1177,1035907085978312785),(1178,274854729019115366590001463342),(1179,572008834085085206),(1180,66498779058369931111981092),(1181,454899300049461268),(1182,292763116058705949),(1183,53332622712849),(1184,32039670540121858879045636),(1185,138000991248478),(1186,6494042131851214160008),(1188,32989040255012),(1189,100617461989524),(1190,55531511914578),(1191,572010484829167686),(1192,14698602653),(1193,3837386691973973835783),(1194,1044961022799618212),(1195,34088551882790),(1196,495453140528414807),(1197,999899184512630926),(1198,3984965149814021595204),(1199,86321663098976),(1200,3837377660034230853670),(1201,125352781979717),(1202,571992890495377446),(1203,436895898602479645),(1204,69822679752751),(1205,102266461036706),(1206,97311141625888),(1207,945856537599049875),(1208,125350030385216),(1209,1044961022799618244),(1210,11342684293),(1212,55531511914516),(1213,572013784035156050),(1214,468429892288561160),(1215,1026919676791791668),(1216,38387896237737305700835372),(1217,1026920776303419446),(1218,4686022469615054348320),(1219,97311141642272),(1220,103366375415972),(1221,14315123785353289572356),(1222,105011884277870),(1223,53332488224785),(1224,995412629463040040),(1225,1026875694715936797),(1226,60480052568151),(1227,554002134774620228),(1228,122060489269405),(1229,127558718603428),(1230,382843355278901268),(1231,99517749108884),(1232,8117414157133615865989),(1233,19458258937291661198874541295445477913065049890845),(1234,129757607592124),(1235,69825297104947),(1236,436895898602676292),(1237,74355689707397636625268756),(1238,436900846605959197),(1239,6715317457704702353462),(1240,30240126844950),(1241,8560320698775009263749),(1242,292763115857379348),(1243,62870636653085369849487502),(1244,981901280825409620),(1246,7674624745369370738828),(1247,53332622442513),(1248,963862685744357416),(1249,945853788819980435),(1250,117110270566547),(1251,79171347423296),(1252,936841641964216462),(1253,8117553784115428565140),(1254,855771900667912334),(1255,8412674664949647474820),(1256,127555161366691),(1257,544757998046166471821327204422),(1258,292766963879641105),(1259,936835043887792261),(1260,468427692258435089),(1261,436884902144081949),(1262,8523395679932774629508),(1263,10805559312),(1264,454892702644117512),(1265,972895731307806868),(1266,549917408588862582539725280716862720835613),(1267,959367338091946117),(1268,172880724449102892452884916941992057323564),(1269,116562259910788),(1270,936844940499099784),(1271,1108004270018969747),(1272,1026940575633997924),(1273,468429892288282644),(1274,8449599696438547857613),(1275,1031427681043259561),(1276,1026867449788104724),(1277,1107994922022486151),(1278,66497856833789775383339156),(1279,314470321470415540720478142508),(1281,9076870068535266418854),(1282,1076417492458979366),(1283,414377900465856583),(1284,9076622340860356108375),(1285,990910679573217413),(1286,572024229798355023),(1287,17614360195764928077432756408097587204),(1288,8781474434586324025489),(1290,127005875388591),(1291,105015642783906),(1292,1130504123932049570),(1293,66497340320450462621081748),(1294,56630687973398),(1295,574473998380409084108373237815),(1296,118211795779765),(1297,124807187701924),(1298,108308875313160),(1299,124806717800596),(1300,8781690634858913120422),(1301,1040457422433992870),(1302,468427692124217361),(1303,67102135271651103980363921),(1304,125906363785349),(1305,135252212621487),(1306,74357498236005667501957255),(1307,69825901322327),(1308,127006345191605),(1309,648584323549347905),(1311,9076816013242291151026),(1312,66497856797758229383905413),(1313,54432000286740),(1314,56631627538470),(1315,129757137567867),(1316,532369531816794499237045960839),(1317,14429905059),(1318,117661972463649),(1319,9076870068535266418886),(1320,609136323133309965396133789758),(1321,7969952822021810364549),(1322,1130533264211607716),(1324,125352782274665),(1325,1026920778719633462),(1326,1026937271394050132),(1327,7785350250756844961924),(1328,1026919679208005684),(1330,10846928735012546469897),(1331,125352446451797),(1332,7047444454062500708488),(1333,103366241173637),(1334,56826191711672146827321412),(1335,382843355748802580),(1336,121509860581440),(1337,1130538760897487046),(1338,722987208486467894123423760388),(1340,968371786755506323),(1341,118209647952019),(1342,118209647976595),(1343,8191336257911895769230),(1344,262473513614020486333089488900),(1345,2150173129678587115110931150110740),(1346,53332421550148),(1347,572010485097168925),(1348,572010485097603104),(1349,121502545199136),(1350,45633893752854),(1351,32038784983802034472189980),(1352,108313439338637),(1353,3837386691973973729321),(1354,972895730703843448),(1357,119860593524862),(1358,819740898182479925),(1360,564567156693471044646867304605),(1361,121510330744860),(1362,118761685901510),(1363,69827176046639),(1364,86321663098964),(1365,69825296998447),(1366,91883048187080092137390096),(1367,292768063793922065),(1368,972895731106496695),(1369,4021795574921199894572),(1370,571992890763640861),(1371,7047480494406338158754),(1373,30239120080915),(1374,454899300049502253),(1375,2287643990610569142309),(1376,114905944997956),(1377,4685941425714630418487),(1378,17281870707133605875101973154994757638),(1379,3837386676580274069545),(1380,4058752127205888040982),(1381,468430992672219143),(1382,702630817612669013),(1383,486445391383175204),(1384,262473817100029646078455365636),(1385,468430992672809039),(1386,3837377684772437008389),(1387,486445941273698372),(1388,10847144917140509089798),(1389,980486898419940586668159139869),(1390,468429892825489444),(1391,968378385771675814),(1392,490934144717955118),(1393,8523702366),(1395,69825297129531),(1396,70126220825214540153864254),(1397,468430992873545735),(1398,103908211408928),(1399,572024229395554336),(1401,108312969494662),(1402,468427692124020744),(1403,468396903785209861),(1404,1918587496001439842308),(1405,69826370822199),(1406,118761685827679),(1407,8117288054694178029629),(1408,118761684983879),(1409,38387158331941711203450884),(1410,571992889958408224),(1411,58830852235332),(1412,262470492369517728868474404903),(1413,5719867316400044381368080398434316),(1414,547232368000732618430704918670),(1415,932341890627543180),(1416,114912857423888),(1417,127008023109777),(1418,995412625301143568),(1419,15053115172981817532478),(1420,33551454981403058733637638),(1421,14905446628855839596585),(1422,999912929481719953),(1423,1044962122311065775),(1424,981902380337037398),(1425,53332018831392),(1426,122105418783585388170838045),(1427,999917878962176183),(1428,837766849014022289),(1429,116004651442244),(1430,21103644601263457654040081686669410348),(1431,121509860581496),(1432,129757137567931),(1433,468430992873914404),(1434,105011884048467),(1435,8412688192243149996164),(1436,65289853518002668291276808),(1437,972877036052947077),(1438,8194355953691415560143200380420102),(1439,792729753027379335),(1440,122408425186410819356295234),(1441,119688342092277903713206338),(1442,572024777003687974),(1443,53332622827552),(1444,1328591578431897606),(1445,15369314467),(1446,34088820334630),(1447,122609976574016),(1448,990909030104334517),(1449,1108007568553951303),(1450,8560329703775375245478),(1451,116010624778388),(1452,3837386668332997222436),(1453,7564011834922329342092),(1454,968389929234120836),(1455,66498484090639526938181777),(1456,936844940499099788),(1457,6493974569610130817159),(1460,468427692862636064),(1461,35187996393500),(1463,14295670941),(1464,468430991464718404),(1465,3837386691975785865248),(1466,463906499438460975),(1467,463901001544548359),(1468,468430992672694351),(1469,572013783833829438),(1470,1765480330611507246),(1471,13429698115552707969092),(1473,727939573918184966781059522583),(1475,436900846606229533),(1476,122604070322238),(1477,69821701654252233496731703),(1478,609136020532996765652872331412),(1479,1044961021390258340),(1480,1067410293070250052),(1481,756685011478978600),(1482,2576128490155799620174094440783916),(1483,74357424381469331744678022),(1484,9076834030941080019078),(1485,14496702599),(1486,2150187976193350061137708989063174),(1487,1049447026616762533),(1488,117661570228367),(1489,32039855016569794759639046),(1490,2150098844208105591414070947512326),(1491,990912328840544404),(1492,468430992404308006),(1493,55312193634059060834254911),(1494,1044961022799421613),(1495,756691059061342248),(1496,121510330744928),(1497,851279296895164548),(1498,87971467501701),(1499,1108004270019092678),(1501,100616857993255),(1502,4021795574921199894565),(1503,10810269458237556883522),(1504,468429893161099300),(1505,1035925232349929606),(1506,9224480049372071608498),(1507,2576128492272010149846351031476253),(1508,463901001544704022),(1509,75566313325592617407496349),(1510,75566313325592616602148911),(1511,10738532373),(1512,887308094182588581),(1513,1031427680908943508),(1514,103908144218140),(1515,702627519077785685),(1516,310372912998815776565725280094230401441857),(1517,549493036112338997),(1518,468410098126192657),(1519,100616858026146),(1520,92369916469353),(1521,382841706011574301),(1522,382841706145816605),(1523,15089819494550180372486),(1524,1040450275608510662),(1525,10256777048639016419346),(1526,1643872141999194156),(1527,117661972562068),(1528,1126029663510429853),(1529,74355505694857298419654719),(1530,819721106906062868),(1531,571992890495352854),(1532,75323526398020),(1533,571992890830938160),(1534,1108004270019068111),(1535,382838957366747165),(1536,92919471177873),(1537,11342610577),(1538,571992890830938144),(1539,972894631594926228),(1540,8707908164912011411631),(1541,119311306784854),(1542,108862792409223),(1543,999917878962151559),(1544,70126147164364328817426564),(1545,38387195238940657437827113),(1546,120960709206197),(1547,118761551708317),(1548,7563957791726800871560),(1549,463926292661051433),(1550,9933299848),(1551,999917878961578119),(1552,752158319288500311),(1553,972895729294246023),(1554,69826371084375),(1556,121510330744952),(1558,860289795288826018),(1559,311994441502525245713119985710),(1560,126451958227008),(1561,66526292647977),(1562,572017629976780822),(1563,2576128491667288936085707345477676),(1564,292763116192956445),(1565,544991085618315332),(1566,1022438075987951764),(1567,1130524467044843668),(1568,945858738031591571),(1569,959369536913703059),(1570,7674633757517434462344),(1571,936844941103202449),(1572,53332622811168),(1573,1076487319165960318),(1574,116561924366501),(1575,75323526479940),(1576,8781713156155114905769),(1577,12839352759550854438940),(1579,252559716987521837668862312452),(1581,2150165702038314504837535380291612),(1582,815244449407639616),(1583,2398355985748178935849),(1584,554003234286264358),(1585,1071984270166646950),(1586,130305819713668),(1587,4685936901221664596009),(1588,1031444175731146949),(1589,71335183682455599869984942),(1590,14905446628856040898589),(1591,62871669679760696772010126),(1592,572017632325853246),(1593,119860593524832),(1594,2576165632286835726633615237750825),(1596,468427693399597124),(1598,454892702778335252),(1599,71335183677961894706446504),(1600,8191327264454791561351),(1601,129757070459037),(1602,69824827506767),(1604,1071984270166769703),(1605,8560329705974398263431),(1606,1918587497101152796676),(1607,7181320242),(1608,119687567288493311217205314),(1609,1648378493358686257),(1610,609136625549358421578964369570),(1611,8117526774614708363397),(1612,968374535735902355),(1613,14905446626656480772125),(1614,4706090994732311217015793563877380),(1615,103914721746991),(1616,572008833883758630),(1617,468430991934283783),(1618,9076870068535266394247),(1619,8191178622027722653838),(1620,468430992672546863),(1621,55531042127892),(1622,463904850171043881),(1623,4464575966839121977352),(1625,382836208453361669),(1626,454910295165779973),(1627,212945636320753039272520499204),(1628,292763115857453076),(1629,1071984270166507591),(1630,33551602663459632861003820),(1631,38387232159450402621153321),(1632,116561924366485),(1633,71335183677961894102401192),(1634,2150098845719558045365482201071620),(1635,512560070679870683213390626860),(1637,87971467427973),(1638,51682885427219),(1639,572010484292018208),(1640,468429890140667909),(1641,891803995416363143),(1642,12147990675),(1643,243207025469734916),(1644,3025504733163744821267),(1645,135252212621478),(1646,10773132750418941878293),(1647,2150158270771006118239079124811820),(1648,51683154124870),(1650,1031448572636536996),(1651,38387232159441056772317225),(1652,86321596080264),(1653,468400752277372935),(1654,3837161484502867968005),(1655,657605269384102008),(1656,824249999797502035),(1657,4685909895568966598718),(1658,135252212621460),(1660,126457663250599),(1661,9076770979996205637767),(1662,3837377666631099293704),(1663,69827176308815),(1664,3837377684775725506565),(1665,468427692728123400),(1666,3837377684776531107872),(1667,69826370871355),(1668,17613609726801645310645872814238875652),(1669,36558090502849418016847692996174528552),(1670,8191349752216157274253),(1671,549712177088217126524649848968),(1672,53331481591837),(1673,262474118076930293647676858374),(1674,8523220013702877814871),(1675,14905541226988472623148),(1676,138001461469350),(1677,4685909879624235933725),(1678,32989308690452),(1679,8117540287059636330629),(1680,423386197420032007),(1681,972863841108107399),(1682,172881056735802090361200954206733092618280),(1683,270245118056210477),(1684,14647012054641986838534),(1685,70126220757662195010773079),(1686,574473999930201320668558442524),(1687,122106193731489567527477280),(1688,995412629463138356),(1690,980480549862111492157183737897),(1691,3099179116718851145732),(1693,8117351107838344331409),(1694,45633759518756),(1696,468396903785332743),(1697,571987392802971689),(1698,17614238568165740544017971682778382365),(1700,117107988676704),(1701,7674566190327542120583),(1702,2150098844510337046311130433110020),(1703,7858984064525667852341),(1706,564565039966351459233760542785)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743594 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x324451821d004d 0x157c64e876f07a2 0x169c2a484bd143e 0x1c3c3877f1606) (w 0xb5427644bd87c2 0x12f408181228a0b 0x1014206806f00ea 0x27429d84e5086e)) (q (w 0x45400381990326 0xec2e481d1015a 0xc6411c44e58db2 0xc661f084010efe) (w 0x17dc45f8acb0231 0x131c30186070912 0x2b9c58d83190982 0xc6639a86d90f0e))) (q (q (w 0xa5c2f082211611 0x1fec3d989331a76 0x2c6c11b8239037e 0xf84200826315ce) (w 0x11b423586d90b92 0x886081873508e6 0xedc0eb8d290811 0x130423f8489096a)) (q (w 0x1a3418c81030442 0x11cc37b86d50df6 0x66c0cc84e508da 0x7440568115000e) (w 0x88636c803b0b92 0x1d41cb81c30471 0x1e1c25e86531302 0x224426084170332)))) (q (q (q (w 0x11ec54d41c3890e 0x98e131876508fa 0x1fec40388fd1081 0x1af41048233037e) (w 0x2b142f08cb90e6e 0x22fc4c08383072e 0x2740e186530c9e 0x224420b85c90332)) (q (w 0x121c26084c300be 0x224413181c38c5a 0xec11084d9090e 0x2b408a819b0332) (w 0x1a3418c420983a2 0x11cc0e186f70daa 0x19f429d87870896 0x66410484f30a22))) (q (q (w 0x7440568115000e 0x70e36c803b0b92 0x31461e85fb0abd 0x102c202806f076e) (w 0x34ec1f080a505aa 0x2664288810304c6 0x17243c387c10eca 0x64c01d851f0a2e)) (q (w 0x14dc056819b0332 0x1f1208ac1150386 0xc1c3888a15180a 0x17243fd8351115a) (w 0x31bc146826e8387 0x31a4053847b0bca 0x70c32286370c6a 0x157c1e587fb0352))))) (q (q (q (q (w 0x11dc3a585c90a92 0x1ea429e853f09e6 0xec08a8be10b1e 0x2b43b581990fba) (w 0x33820e1c1150b46 0x14fc6248c5b07fe 0x2740e8c44d0a7a 0x8263ee87d7000e)) (q (w 0xb5466183751a15 0x1d2c69d825f014a 0x2b447c82090336 0x1ea42a4814917c2) (w 0x17240e185110206 0x168c01d81150b1e 0x168c4e0403b822a 0xee25c81150076))) (q (q (w 0x121c4ac85b3185d 0x2ea444882010c0e 0x55c0a9891c815b 0x54e0728cd0822b) (w 0x55e4028d1510e9 0x96440f82cd1279 0x198420c86cd04aa 0x11b46248ccd04a2)) (q (w 0xb8c690853f08ee 0x24720e1c53d09ee 0x70c07281531326 0x1fdc347867e8387) (w 0x6a4622815b0386 0x27423b8765010a 0x11ac003803b0452 0x2722104c7c10a7e)))) (q (q (q (w 0x11ac0ad4221814e 0x20940cc819b083e 0x826104815b8326 0x1d440818c4710c5) (w 0x18b445f87970ee2 0x1c04e88b10676 0x424601425589e6 0xa363f0875104b3)) (q (w 0x328432a82a318d9 0x1bdc1468381073a 0x11dc12a8a870386 0x2b8c003803b0452) (w 0x11ac624853d0016 0x2f1a0e1c2090a7e 0x2b8c66681531a9a 0x34920a9c2e31a42))) (q (q (w 0xe041ac86550546 0x2b8c573822b12ca 0x3ec04b87388457 0x83c1b78a1b02fa) (w 0x25e2888797042a 0x11ac2f98cbb13a5 0x179c1b787728633 0x17e220bc5d70bde)) (q (w 0x11cc236841f890e 0x161c1ec89d30982 0x14440818097082e 0x197c1c381530ee2) (w 0x1e5c40d881d0b56 0xb8c5618d210456 0x1c01d8229013a 0x64c1048ae3199a)))))) (q (q (q (q (q (w 0x65c14641538386 0xec3f08b6f0ee2 0x22446428b18851b 0x195444d81170546) (w 0xa341c089371942 0x82401d822902a6 0x12245a441538386 0x22441d5889f00ba)) (q (w 0x1c2462941c39752 0x22441d584870d6a 0x41c07b873a8413 0x6a44e48c030142) (w 0x14fc23584770eca 0x33c20adc15b0076 0x20745d4889103e2 0x55a146c7f91a2a))) (q (q (w 0x1bdc35b89e50756 0x2b8c1148a8715b6 0x12f6624800b15ce 0x18b40ab88ef0981) (w 0x12f462d8209090e 0x2c29f853d1892 0x1bea25ecae30452 0x180c24386b7141a)) (q (w 0x139657188910756 0x73c3048ad510a9 0x260402f8abd1276 0x121c31684c30982) (w 0x194c5598996890f 0x46406588951276 0x130c260805f07f2 0x1a3429d872d0bee)))) (q (q (q (w 0x121c36a833b0d8a 0x4660cc8ae3000e 0xf0c244805519ad 0x31e464284c70816) (w 0x55c08c846d07b6 0x1c25e822909ca 0x73c30089808233 0xf840ab8add0aa6)) (q (w 0x14ec21d8437080a 0xa3408c840f08e6 0x1d3c46b8c028233 0x1fbc12c875e82af) (w 0x11dc27281571a2a 0x8a4003853f1892 0x55c68a875e84b3 0x66c46381c31806))) (q (q (w 0x46414682590332 0xec114809d02b6 0x300c3a2411982a6 0x16f41c38c9a82a7) (w 0x20943f08bc701ca 0x1b6437b841904a2 0x312400385c90612 0x13dc279853f08da)) (q (w 0x46401d81578a7a 0xd6c072891c82b7 0x311405385ec8387 0x17fc0d480851392) (w 0x1fdc16e8b8b04b3 0x106412881c30e9a 0x16b42e483090db2 0x11dc27b815b000e))))) (q (q (q (q (w 0x14f4624846b08da 0x56e08c803b0a7e 0x1954612835f1729 0x17fc41285d7178e) (w 0x14ec235847308da 0x1d443f082dd022a 0x16b42e48309103e 0x66408c80070076)) (q (w 0x98a0adc15b032e 0x316c12a84d9015a 0x1c01d809d0db2 0x11ac08c8c4902b6) (w 0x13cc29f847708da 0x314450d40ad8a7a 0x25c0e684170632 0x2094561881d0a92))) (q (q (w 0x64c3b885110206 0xec5a585c90b5a 0x25e08c815b015a 0x34846668ac30455) (w 0x1e4444241c385c6 0x274c1ec83e10be6 0x97c1338c4508d6 0x1d9408180851a76)) (q (w 0x9465a585ad0f0e 0x94612885110f0d 0x70c32f889b01cd 0x25c0cd82510702) (w 0x8a404e85ad0612 0x64c0ad81190076 0x22ec40e4097815a 0x1fba056c7f9104a)))) (q (q (q (w 0x349a073c7df0342 0xa6c64982cd0716 0x39c1ad893d073a 0x1b4c39683ab015a) (w 0x106436286e70d7a 0x11b423b84f70db2 0x12e429f853d1892 0x2d2c18480070452)) (q (w 0x56e1468824815b 0x46401d80ad0332 0x68444240ad812e 0x25b42ff41c3901e) (w 0x30944c085d706b2 0xcec26f815b0386 0x11b410480e70db2 0x14fc29e8c4908d6))) (q (q (w 0x1c114809d0972 0x2d2c18485c90b5a 0xec04b815a81cf 0xce4610877e82b7) (w 0x8263b787451a5a 0xf84272847313a5 0x83c18c8c4484c7 0x1d3c40380851a76)) (q (w 0x1d7a146c1030a22 0xa340d083199806 0x824288810304c6 0x16b400382290972) (w 0x56c0cd82511696 0x46401d80e70326 0x300a04bc0ad012e 0xadc27640ad8206))))))) (q (q (q (q (q (q (w 0x21469d858705a2 0x201c3a785a9066a 0x962073c1030f26 0xf9c04b411985ba) (w 0x1bdc12d839c82b7 0xc7a104cd1106b6 0x12fc2d58c4b1912 0x1514202888507b2)) (q (w 0xcec2178d050776 0x222c28c851d0a82 0x1d844cc83e30a3e 0x8243c38103034a) (w 0x274445887d157a 0x147428f85170076 0x25c0ad82e30a32 0x265443f4251800e))) (q (q (w 0x22c411042638b66 0x8862888b150cfa 0xdec139888b11b5 0xd6c1ce82ff06fe) (w 0x11cc23b8221127a 0x944279854108d6 0x147428f80070076 0xb8c0ad80970a32)) (q (w 0x1b141518b7c8443 0x9461318995148a 0xb2437c80850ec9 0xe744ca825b110a) (w 0x1cb463685e30746 0xa5c68886c50dee 0x1f045b7867f0f0e 0x222c3fb868f10fa)))) (q (q (q (w 0x147c003803b013a 0x56c04b85190a3a 0x349c10442218442 0x826171893d06b6) (w 0x22140f88c4b0b0d 0xf6425f83e1063e 0xcec2178437080a 0x222c28c851d0a82)) (q (w 0x1d841f142638a3e 0x6944cc82630a22 0x222c10487870206 0xec04e85ad07ce) (w 0x147428f8517000e 0xb8c11080970a32 0x101401883c88413 0xdec35f40318816))) (q (q (w 0x82418487f684c7 0x25c28f803b0442 0x1dbc08188628413 0x8863c9874f0352) (w 0x70c12885451a09 0x1f0400384b90342 0x147c01d887d101e 0x82404b85190a3a)) (q (w 0xc43758c9084a3 0xc62a08405086e 0x11ac23b81190ec9 0x6840e183e10062) (w 0x1c04e85ad0b92 0x203c3e0888b0a9a 0x82412884b90a3e 0x1d92018c0970076))))) (q (q (q (q (w 0x6640cd8787015a 0x25c28f803b02b6 0x3744d540318062 0x2b61ec857a812f) (w 0xc208cc8490041 0x167440d415b8b2e 0x206c0ab82548413 0xc401d859d08ee)) (q (w 0x312429e800b103e 0x209428f853f08d6 0x10fc2af400b8ff2 0x20d452c41578886) (w 0xc42c7825185c6 0x2c01882c114b6 0x14fc1ff88e884ab 0x201c442851f0702))) (q (q (w 0x144400e8bf0851b 0x3741a8835b0f0e 0xb8c468883505fe 0x163c2a481cd0972) (w 0x130200ec03b0062 0x14fc62483ff083e 0x2024407851f089a 0xa343fd81bf003a)) (q (w 0x22c01882550b92 0x197a12ac15b0016 0x1fdc3f783358702 0xc42c782550fbe) (w 0x296212ac15b0016 0x1c6c018858f066a 0x954018803b051a 0x296a005c00b02b6)))) (q (q (q (w 0xc401d800b0612 0xb04018400b84aa 0x56e0ad881c84ab 0x1dc2146c2090061) (w 0xbfc1a8815117e2 0x1f842f582e311a2 0x7342af81bf0796 0xa342e485490ff6)) (q (w 0xc40058c5d0b1e 0x5463fc815b0076 0x147c6908ccd0455 0x2743f782e3110a) (w 0xc42cb803b0452 0xb0405a830902a2 0x2982115c0310076 0x946018858f04a2))) (q (q (w 0x6fc00e83350fed 0x163c12885c90ff6 0xf64679401d8062 0x13b4073851f06f2) (w 0xb741108a5b0386 0x1dbc3a78511010a 0xec25c801d0f26 0x66c0cc81930062)) (q (w 0x8ac2b4800b02a2 0x39e2ce877c803b 0x8ac00e871b16de 0xc401d81510332) (w 0x2d2c0d0400b8016 0x12e40ad828d003b 0x22120a8c00b0076 0x964499415b8b2e)))))) (q (q (q (q (q (w 0xe8c15e853f08d6 0x66428f87ef06b6 0x6860ad858f0b2e 0xc620e1c51f03a1) (w 0x1dfc08181c30336 0xc404e859710fe 0x684003803b02a2 0x54412a815b0b92)) (q (w 0x19120a8c0310076 0x68630b8c3d125a 0x1c444b5820b048d 0x5440ef89f706da) (w 0x163c01d82551696 0x29620a8c00b0062 0x544018858f1a56 0x54400e803b0016))) (q (q (w 0x2e005803b0972 0x157c2b381bf0341 0xc60058818803b 0x20641f08ce710e5) (w 0x21ac3e883371006 0x1494318403b8016 0x21b44178c750786 0x724567843907d2)) (q (w 0x335a0a8c00b0f42 0x686448889f0912 0x225c05080c90e85 0x145c1bc864d031e) (w 0x8bc50285fe8387 0x6840e1839b057a 0x11ac03a80770eb6 0xf440eb84050812)))) (q (q (q (w 0x172400e83e1076e 0x76005815110d2 0x285c13783450319 0x31c062828f014a) (w 0x6843ad85170387 0x1024037807500ee 0xf843d5831303ae 0x2b2c32b82fe8343)) (q (w 0x227c30586070912 0xb2c67641d19122 0x1c0c37584790792 0x102c21886c50df6) (w 0x1dc0e1875a8443 0x17ec0d0822100de 0x20bc04e801d0bfa 0xf840a887ab10da))) (q (q (w 0x74429185250a2e 0x21cc189881906a2 0xb2c3ad41a18016 0x6840c981a90746) (w 0x686005881906a2 0x29c137809518e5 0x1d6c06380c5014a 0x2563d5806f00ee)) (q (w 0x2520e1c2210811 0x6a400e85fd0bf6 0x148c0e180770eb6 0x20bc04e81d10a4a) (w 0x21cc1f0815110da 0xa1200ec00b1032 0x102423580950bfa 0x40c25a83b7080a))))) (q (q (q (q (w 0x741ad877b10f2 0x185c30c86370c6a 0x172418981a10c8a 0xf843e8815110d2) (w 0x2c40c87eb10e6 0x63c16d8a16803b 0x6a423d80a7018a 0x70c03780770eb6)) (q (w 0xd6c0e885170a46 0x14445d8877b0896 0x20bc189809d003a 0x1f440a887ab10da) (w 0x206443987eb07c2 0x2b042ff401d8016 0xaac15983b7173e 0x19043888323096a))) (q (q (w 0xc2c2e48613142e 0x57c6aa8701133e 0x206417787ab0212 0x7600e83e10016) (w 0x7204ac66718d9 0xec005886b066e 0x191c25d860c803b 0xee2a2899516f6)) (q (w 0xea0a8ca8d1439 0xe045228151062e 0x2aca01dc00b10e6 0x54656b8405086a) (w 0xcfc004814b0265 0xb941808205073a 0x27fc35d87ad0d36 0x5441dd86f70832)))) (q (q (q (w 0x9c45bd85230c8e 0x7c41918bdf06f2 0x265452282a30bb2 0x1eac436822907c2) (w 0x21a4439803b1006 0x42447a41518016 0xec40181510fd6 0x230400588690f56)) (q (w 0x1c018801d0016 0x240407e867e8077 0x1eac4f388eb0e86 0x5441c78ab682a3) (w 0x2c43941518f56 0x2bcc17a8c428343 0x13140e6855f04de 0x23ac30889011a92))) (q (q (w 0xde41c088030387 0x17242d6800b0f56 0x11ac4e4809a83a3 0x1d0c20280a9039a) (w 0x10bc1de8c730c2e 0x26645f8802902fa 0x30dc33385110ec2 0xd643d6877b10f2)) (q (w 0x1a942b6835106b6 0x2dd46a78ca30b76 0x21b42a6822905c6 0x17242d683e10f56) (w 0x2c0e88b7b0a2e 0x16b43d581c28053 0x2fe4127409b8b92 0x25ac1e281db076e)))))))) (q (q (q (q (q (q (q (w 0x200c04d838d142e 0xf843d585ad0052 0x1c01d801d0016 0x1faa014c0310342) (w 0xec2cb80290612 0x200a00ec00b003a 0x2c435402982a2 0x2c0d1801d803a)) (q (w 0x21a44d18bd88077 0xc40d0803b0fa2 0x21e41d4409b8016 0xec04d81090ef6) (w 0x1c0401d409b8016 0x7404d88030c4e 0x1c4204dc00b0f56 0xc720a8c63f1812))) (q (q (w 0xb8435b89231706 0xd4413a830b0d86 0xe0455a839d0742 0x654601875a8347) (w 0x42433f82970346 0x1eac436801d0ad2 0x68401482290016 0xec005809b0062)) (q (w 0xa45b7877a8053 0x2c13e800b0076 0x26e1c1839a8053 0x34da0d0c63f18fd) (w 0x313c05e41a38196 0x1c440a880a508d6 0xb2c3ad81a906c2 0x5463e887ab057a)))) (q (q (q (w 0x2560f980750129 0x54411982390736 0x6fc1db8a9103ae 0x2eb42b0855f0b76) (w 0x21cc2d385c90702 0x20bc00e80290a92 0x1f442d1803b10da 0x54601881490016)) (q (w 0x6b43138a330e21 0x1d0a0d6c7ab1006 0x79c31980fb0436 0x15845f888791436) (w 0x169c2e48381175a 0x6b43d5854910e6 0x1dec1ba801d0052 0x6b401881510016))) (q (q (w 0x546005801d0076 0x2fec11980950471 0x2c442ff40958b46 0x75c04a82bd0596) (w 0x157c0df85bb076e 0x169c2f287fb0702 0x21b4417854910e6 0x2ec431e877b0b46)) (q (w 0xa40d681510a22 0x1f44018803b003a 0x2e01d81090016 0xa4005871b0075) (w 0xf442b2400b803a 0x2c411401d83ce 0xd6c69e897a8053 0x24e449840318392))))) (q (q (q (q (w 0xc43c285110206 0x7242ca83e1111e 0x21ec3ed88830fea 0xa6014800b10e2) (w 0x1b2a018c38116f5 0x282201dc2cd0cca 0x13c32084b50c26 0x4244e7815f0616)) (q (w 0x2034177800b10f6 0x21c43ed888f1826 0x220c00588230052 0x65c29f40298016) (w 0xc5469d409588ee 0x14440d6c10302a3 0x70e3de81990f0a 0x14f427987bd0359))) (q (q (w 0x147c49f87630386 0x2cc1d141ad8016 0x1e141ad8a870dee 0x23ec2368473035a) (w 0x1d8c44388430386 0x21ec28f81c9127e 0x24c1eb40b38016 0x123c09c84b502ee)) (q (w 0x48c040807b108a 0x30e43c285110206 0x2cc40682e30352 0xa40e4893f0ec6) (w 0x147c00587db10f6 0x5340d38a3a8053 0x2c288810f06ea 0x31b41ce40b38a3e)))) (q (q (q (w 0x2a1c37b8d17160a 0x66447d846d08e6 0x1e14087c19909c6 0x1f6c44388430166) (w 0xa43fa800b111e 0x2c4388823111e 0x6640cd87448053 0x1f741c087c48167)) (q (w 0x18bc1c28652829b 0x70e67c8322835b 0x8400d80250e39 0x75e2cc857483a3) (w 0x254434285130035 0xfb440f81eb0f02 0xcac3f887b70432 0xc8c035871d0c36))) (q (q (w 0x816314832705ee 0x33e4212846114fd 0x134c429886d040a 0x188419185170ce6) (w 0x18a419382f505ee 0x16cc2db898d0db2 0x86e0cd89d4840b 0x15da102c2051011)) (q (w 0x8862da85b30b32 0x1292115c5e5149d 0x8144454251925e 0xbc119425590c2) (w 0x9660f98d08805f 0xa16267852f07ed 0x16142c1806b043d 0xefc2c98ad6843f)))))) (q (q (q (q (q (w 0x20540058816851b 0xace15b8390851f 0xc260dd81bd0c45 0x1fa218ac06b0659) (w 0x1cca18bc7e7013a 0x2b5a18cc00b013a 0x31843284335877e 0x7d45538236866f)) (q (w 0xd861af81d48673 0x26e21c5ca4b0f4d 0xfda1d4cb21013a 0x29ca1d5c4590042) (w 0x2e2426643bd8c1e 0xf8e30786190c56 0x1cea1f3c621180d 0x1ffa1f4c5d70ca2))) (q (q (w 0x205a1ffc801013a 0x147c5bd44178066 0x1acc15b8c62883f 0x31aa21ac25f0432) (w 0x2132221c41b087e 0x162223cc09d0016 0xc5a243c1b9037a 0x28a218bc7e90016)) (q (w 0x25f2244c1bd0372 0x248c3d18bc1045a 0xc2430286010916 0x8c1c0863307d2) (w 0xf642c2801f0032 0x6f40dc86250b12 0x1f0438f8be1122a 0xc6439e83f10e62)))) (q (q (q (w 0x7c00c8023036e 0x654078876887d3 0x25f43a483a10e66 0x27440378085057a) (w 0x6418c873d1206 0xc2225dc023003e 0xe0425d43098916 0xfa41fd8a4b0e7e)) (q (w 0x6dc3e083f10e62 0x1cf4312858907b2 0x7c01180190632 0x1e21f4c1b9037a) (w 0x1e60de81b9003e 0x643d983e90e71 0x1e921f4c023003e 0xc643d343fb886e))) (q (q (w 0x8c00f80190977 0x13541f18308897b 0x7c01180190e66 0x7c01180190e76) (w 0x130e1c0873a897f 0x13161bc832d0e7e 0x1ce40dc81bb097e 0x12fe00f80190046)) (q (w 0x1ce40dc81bb0989 0x6425e87b30c4a 0x1cea262c023003e 0x131e00c8023003e) (w 0xe8458282751659 0x253429c8533073a 0x16ac394871f16fe 0x101423687890dee))))) (q (q (q (q (w 0x241c2d38731077e 0x1e7400f80190046 0x1eac26fc58f0f6e 0x22d429344e587b2) (w 0x1ce427284c68a33 0x1ecc3128489097e 0x7c00c83e9097a 0x1cfa244c4c50046)) (q (w 0x12f61bc8381065a 0x1b1225fc3811869 0xfac21686ef085e 0x229453f805f08ce) (w 0x9ac132873f0722 0x6401187b70f3a 0x134c2488a4b003e 0xc2429087a309be))) (q (q (w 0x1bfc3288655120e 0x1f043d584b90372 0xfa42bf87b30afa 0x8c39c84890bae) (w 0x12f2132c01f0032 0x7c00c81bb0046 0x145c132426b8372 0x175c3e0826b0caa)) (q (w 0xfa43d9857d0e72 0x8c00f80190912 0x7c00c80230976 0x9ae0af878e84cb) (w 0x7c00c80230631 0xa1433943098f7a 0xa1626a848b0c52 0x1f021f4cb7916e1)))) (q (q (q (w 0x9c1ad87ab1a36 0x1ccc142873f01e2 0x15a400f80230032 0x8c39c873d04ca) (w 0x1ccc135801f0032 0x6401181b70376 0x166467341bb803e 0x664261839c84d7)) (q (w 0x1cfc39c80270f56 0xd44011801f0032 0xd9e1b3878e88cf 0xe041358b011941) (w 0x119c450426b83f6 0x292c1b3878f0202 0x8c00c83090e7a 0x3ac65b4367803e))) (q (q (w 0x27a2233c2e301c6 0xe045a08b17120e 0x1edc3ce87c10f56 0xd643d686c9085e) (w 0x2dd43db891d06a6 0x6439f82e30b2e 0x119a244c023003e 0xe044b284bb8406)) (q (w 0x1ce413284890f3a 0xd9c1c5873f0376 0x7c00c87bd0612 0x12ec4ab44898046) (w 0x64244873a8977 0x130a244c023003e 0x12f600f80190046 0x6ec3ce84bb1239))))))) (q (q (q (q (q (q (w 0xd9c1c5873f097a 0x1ce43de82650612 0x12ee00f80190046 0x12a261c48517d5) (w 0x2544216404b81c6 0xd9c25d835b0ed2 0x1ce4184873d0912 0x10b600f80190046)) (q (w 0x119c0018ad114e9 0x32b44ab820317d6 0x1b0c35687ad0cd2 0x1edc364879d0f2a) (w 0xb8c5ba842d0896 0xe2c3d582650e7e 0xd9c25d835306b2 0x1ce43de83090376))) (q (q (w 0x12f400f80190046 0x1ce4184838b0e7e 0x7e00f80190046 0x6ee10183e50af5) (w 0x38c132c4850949 0x51e0a3818a8613 0x25521b3c45907ed 0x134a0dec1bd036e)) (q (w 0x27f21c5c3b30762 0xa4e14985650512 0xbfc18080eb03a9 0x1cf2216c35305ca) (w 0xc2a244c0f5020a 0x1ec39e44bb8212 0x20c39e44bd8102 0x3a448644c580fe)))) (q (q (q (w 0x32a41cf44c797c6 0x156c259439f8a8a 0x18ec18544df980e 0x16fc25144e58c36) (w 0x8ae1f6822a8a47 0x40c3c388b71049 0x2164292c0dd0d1e 0x11dc4ef455b837e)) (q (w 0x13cc09281930a82 0x156c24584d50962 0x1e0a2b6c87310b2 0x17fc265846309d2) (w 0x102415e846b07b2 0x6fc3ee8239081a 0xedc26f8c070962 0x122c26a84b30aba))) (q (q (w 0x15b403788590ab6 0x21457a87648abb 0x135425983b70aba 0x21cc42c855b0916) (w 0x31a22aec56d00de 0x277426784e908ba 0x15740ad86250adb 0x135425984b1009e)) (q (w 0x2164245888f0f82 0x122c2b6455b8ab6 0x118c265455d8c4a 0x186c06d445f88be) (w 0x143c284801a8adb 0x13c2458b368a1f 0x6fc292457789aa 0x149642c855b0aee))))) (q (q (q (q (w 0x14443c383631049 0x6fc25984af01ba 0x135442c85250916 0x9e41d1436390b2) (w 0x6943b045258502 0x15de00588668ab7 0xd8e42c888f06c6 0xb1a218c4310791)) (q (w 0x31a22bec3f10db6 0x305c3c3457f8a5a 0xaac669459586b6 0x16be050892909da) (w 0x24c2dac47d16c1 0x16f617589228b77 0x53a24ec3f30939 0x13ac31145bf88fa))) (q (q (w 0x12ca06bc0d7099a 0x122c06b84b10aba 0x8aa06bc5490c4a 0x172c163422b8c4a) (w 0x53c275cc690967 0x7843ba80d70456 0x168c2a487c31916 0x29842c7878f013e)) (q (w 0x5142b684f08abb 0x12b42558c690a5a 0x165c2ce85290916 0x322c0f087750456) (w 0x15242d187c30b1e 0x7862ae8a61013e 0x133a00bc01701ad 0x35e312877507e6)))) (q (q (q (w 0x1fac322819915d9 0x3c469886350eda 0x66c23d874c8957 0x13cc23585410fc2) (w 0x6643f044ad8fd6 0x1db4279846b0a82 0x1fac220814f0a16 0x15f43e14441895a)) (q (w 0x27c53085a30b92 0x15760fd8ca0895b 0x2acc2e385dd17d9 0x15b62a9855704fe) (w 0x19122becacb16ed 0x14bc0a745e18bde 0x66c1d045e38a5a 0x17b62f184ca8bd7))) (q (q (w 0x9bc1c682f50659 0x18a43c782d505b6 0x17ce5bf84a68bdf 0x8aa2fcc3b91351) (w 0xe0c364422b8b4e 0x1954327862f0fc2 0x11b4395840508aa 0x1f8c55985c70a42)) (q (w 0x46c5e446318fe2 0x1a243ef83eb03a6 0x19743a386f50d5e 0x1641ec866b0cce) (w 0x103420280350a2e 0x11fc24284a90a76 0x9a427d87890c16 0x154c13f8631081e)))))) (q (q (q (q (q (w 0xc5c25c87e31782 0x9a63fa859d150a 0x14cc207c58d0ca5 0x3b400483eb080a) (w 0x1b1434086f10e5a 0x10122c6c6c10df6 0x1484236864f08aa 0xb41f584088c63)) (q (w 0x1bec2c686f10002 0x253465584fd0c62 0x180430385450bf2 0x1f8c4bf8a8504d2) (w 0x167418b84b90fe2 0x352a134c7f50fda 0x65c3a6858d80f6 0x9fc5598a870326))) (q (q (w 0x151456b83e90aae 0x10bc21f84490fde 0xedc1eb80d70eea 0x12bc50580f7118e) (w 0x122c26a8d310962 0x16743f182690fce 0x1fac3fa83170fda 0x148c5428bbc81af)) (q (w 0x1504227847312ba 0x35c3fb443f8a7a 0x103402c83ea81af 0x69c5174523880a) (w 0x1484236853a8c67 0x18f618b87f48c77 0x1e6231fc3f317d1 0x41c52946578c52)))) (q (q (q (w 0x19fe0838d1e8cfb 0xf643ba80f71671 0x19f429785ed183e 0x1bc2458d310a1a) (w 0x2520f0c4d503c2 0x2e6c032874d15fa 0x239c46380f70eea 0x12643f581e10cfe)) (q (w 0x35a0f0c7f509aa 0x14bc2f6c50d13ea 0x19f626a848b0bc6 0x13cc3f5898f0e99) (w 0x49425881930352 0x53c2e484aa8cff 0x1dd460785ed01ae 0xe0433f810701ee))) (q (q (w 0x1fdc3ef81e10fc2 0x35e26a848b0cfa 0x135424585ed0bc5 0x1354245862917fa) (w 0x133206bc0d70ce6 0x50c53c414f8c4a 0x78613d85588287 0x12ae68b8aab0741)) (q (w 0x352a2f6c2750741 0xe041e9467d88fa 0x1a1660584b08cff 0x7362a485a90399) (w 0x1a96024844907a9 0xa1e1a082871859 0x28e417783410615 0xd3451c40d981b2))))) (q (q (q (q (w 0x152431380d90c46 0x2eb413740d985de 0x36401185490432 0xc3a011c62719b6) (w 0x3660f185610522 0xc3c1378497147d 0xfd433785cd084a 0x5600a81e70ac2)) (q (w 0xec2148c1b707e1 0x3c0dc821d002a 0x152431385850b06 0x362007c02305de) (w 0xbbc2a481e30cde 0x8744fd8830802b 0x36617785490c4e 0x152406c83af0019))) (q (q (w 0xa44518800f0046 0x31a44b98020801b 0xcb41a68623091a 0x9bc177858107ea) (w 0x1e42a48b1f175a 0x3e2f28627001a 0x3662b189b3075d 0x87406c8af31171)) (q (w 0x8c2a4800f0b12 0x3e313800d00f2 0x8741d881e701b1 0x8c2a485850b06) (w 0x3c313800d00f2 0x3645798a20801b 0xa442a4800d0046 0x189c1f98a34801f)))) (q (q (q (w 0xf3c2f2801a80f3 0x145c1c540d9875e 0x312c315864f0373 0x79c20e83b30c46) (w 0x9bc49580d90ac6 0x121c10c85d7002a 0xbbc31385890b06 0x3403c800f0046)) (q (w 0x24ac64a40d98a92 0x79c2b183cf0036 0xbbc31380150762 0x152403c800f0046) (w 0x5600680d907da 0x640db81bd1821 0x3403c800f002a 0x1912006c5a70a92))) (q (q (w 0x2743e7400f8a1a 0x339200cc7cd002b 0xcc3f4402383c6 0x219206cc7e70fea) (w 0x25720dbc857013a 0xbd438241bd877e 0xb1c3df83f08433 0x344446d42918b92)) (q (w 0x2b6418f432d956a 0xbe40a1438b863a 0xfd60d589a08287 0x32f2212c59d12f9) (w 0x111c22144878b66 0x125e5fe8b8c8887 0x205a233c00708cd 0x158e433880117f6))))))))) (q (q (q (q (q (q (q (q (w 0x13260ed84c90789 0x17fc2c282ab043d 0xaae2cb877e843f 0x18322c0c0e911a1) (w 0x1f0a2c1cc8f0dae 0x16162d187c5001a 0xec41d98ab10e7d 0x179604e884e8b13)) (q (w 0x27ac10f46b390ba 0x152431281e703be 0x87e2d382c70ff6 0x1b3604e800b10a1) (w 0x187c17a828304dd 0x1b6e00587cc8daf 0x1b9e14f82a70af5 0x10c620584310811))) (q (q (w 0x2272374c4f315fd 0x2dea37cc59903f6 0x1bfe1f0851f1756 0xbbc08280f511ed) (w 0x10f615e843c8e03 0x2e8a381c1a902a9 0x12a42528483090a 0x1c1e22a840a8e0b)) (q (w 0xcb2384c2ef1225 0x6642908b0509c6 0x164456b432d970e 0x32ac21d89408e17) (w 0x154a38cc3bf0952 0x1a445f5471b9566 0x120c2428419172a 0xeb43f647278c16)))) (q (q (q (w 0xf361e684b6875b 0x5d225bc2db1651 0x86c3a6417586a2 0x14745a3472b8c66) (w 0x1bdc39a840e8a3b 0x1cbe04889bc8e5b 0x191239bcd0711b5 0x66454347619216)) (q (w 0x24d439b432d865a 0xedc5e88b6904e2 0x2c8c544852907e2 0x15a43f187f1160a) (w 0x1cde2a687e70452 0x13c03c80f30ee9 0xfc414885a702a2 0xc5c2b4878f0a52))) (q (q (w 0x1d342a4854d0fea 0xcb43b687370336 0x1f8c3f882690b0a 0x1fdc3f382290626) (w 0x1da63f087f50fd6 0x1da43c1c0d7062d 0x10d436b47698fea 0x1fdc3c785ab04d2)) (q (w 0xc5c00880d70fce 0x1fac3b487c30fea 0x10d613487ea8023 0x16b41e284430991) (w 0xe3450b896b086a 0x4447f84990f1e 0x7c436b83ac878b 0xf641e283270646))))) (q (q (q (q (w 0x443f787f50f1e 0x23fc24c80d90c52 0x13f44bf84a2875b 0x25d450b876d0506) (w 0x18742498a5f064e 0xeb43a3862108fe 0x126406c86290f1e 0xd4439542838fd6)) (q (w 0x1ae45e5864504be 0xeb62a6878f09e6 0x26dc0f280a10ee9 0xa4c2e684410aca) (w 0xedc06e863305b6 0x6cc25184a50e9a 0x18742498269075a 0x1fdc3c7861908fe))) (q (q (w 0x1a405e43ad834a 0xb6c58783f700f6 0x1a60d286330122 0xf6403489d90e99) (w 0xcb43b683ad09a6 0x1e3c3f582830f86 0x18a400887e30fe2 0x1a624c80d90fee)) (q (w 0x17ba141c0ff0259 0xeb600882dd1786 0x31c0c380850be1 0x2d842c683ad0186) (w 0x24fc3a6847d0126 0x1fac5c3876d034a 0x36403485170bc6 0x1fd404f84990022)))) (q (q (q (w 0x1e0c3f340118022 0x18f2008c0110fea 0xa742bd406981ae 0x443f0409f8532) (w 0x1fd42d180d88023 0x2d4c2bc40c38f86 0x199206cc47f0c0e 0x169c501418786fe)) (q (w 0x7ec2eb87ef0c4a 0x180c491882103e2 0xeb600887df0c16 0x14a407681fb0b79) (w 0x1b041db83c10d02 0xeb42fc84a50946 0x1f9c19682690a9a 0xe0448387f10fc6))) (q (q (w 0xeb600887df0c76 0x1fbc54781fb11b9 0xe841ce8737058a 0x168c1968381160a) (w 0x1fd43f380110fbe 0x1fba196c7f10fc6 0x22fc2ae862b0ec2 0x1724279832d0a6a)) (q (w 0x1f9c1c08269075a 0x1f0c06180110fbe 0x30e3f587e10fee 0x30a196c60b0985) (w 0x1a1c196406980d2 0x1f82061c5c50e46 0x30c13c828117f6 0x1f7c134854d0972)))))) (q (q (q (q (q (w 0x1fac06b87e70022 0x1b0439185c28187 0x9a42a680c30bf2 0x18ec3f387e30fe2) (w 0x30e3f580d7120e 0x9e60658acb1745 0xc7410182eb1745 0x165c2a182790642)) (q (w 0xedc2d685290abe 0x129425187ed0d72 0x443ef87f1129a 0x9e63fa87e700d2) (w 0x1024239802d1281 0x28ac3f743ad880a 0xf160f883d90ae6 0x12b42cb842f1269))) (q (q (w 0xfde3fa87e30fe2 0x6f41d683c50fd9 0x1745d1870507ee 0xc6c18e86510546) (w 0x9e43058603090a 0x241c31d87e70fe2 0x443ef87eb01ae 0xe043f040c38186)) (q (w 0x30e06180110fbe 0x15240e6891b1165 0x59c0c741cd8c4a 0x145c31581910c8a) (w 0xacc15c86550ca2 0x1f7c3f083810bae 0x16fa0b3c2670022 0x1c9c3f9419188f6)))) (q (q (q (w 0x18bc57d82e911ba 0xe742908b410d8e 0x66c49f85eb0592 0x17fc4a881910e9a) (w 0x1fc414b82d302ce 0xe0427d84b90fc6 0x1fbc00887df0fc2 0x1fac27e876d039a)) (q (w 0x30c27980d70fce 0x1912008c78f00d2 0x441b78755124e 0x1db427980690f1e) (w 0x35c3f380c309fa 0x1fac3f382690fd6 0x1724134401181ae 0x442d682688187))) (q (q (w 0x1fac03487e70186 0x1fdc3fa831701ae 0x1a623082428023 0x2e6c5f780f50e79) (w 0x65c3ac84d71676 0x13f424c853d0326 0x1942061c85b0ef2 0x35e1c081fb168a)) (q (w 0x59e2a485a71759 0x18bc1748385067d 0x65e3098cf48323 0x49a0e6c00b0bc9) (w 0xd0c06d424389aa 0x27c41378731091a 0x62405380a50142 0xd1c13742698f5e))))) (q (q (q (q (w 0xae61eb84b484f3 0x244047816f04d1 0x9a6049816b034e 0xc5e297852d13e1) (w 0x27c422d807b0189 0xae4246848f0766 0x2940c580a50f5e 0x285c14383410722)) (q (w 0x5bc0b5817304d2 0x24c04881a70f5e 0x2ec234416f811e 0xabc15b806d0177) (w 0x4f4010818f07de 0x69c07d81790e62 0xc5c052816f011e 0x69c18b8d0d0126))) (q (q (w 0x2ea134c0a50126 0x116406240bb80ca 0x1b615680bb00da 0x840c782af056e) (w 0x3ec0bc8731027a 0x23c04981a70a22 0x272a05dc0a502de 0x18c15d42878a12)) (q (w 0x2940c285af0172 0xade28881788173 0x27c423182690172 0x24c0d3816f050e) (w 0x144407d40b98176 0x23c0d380b90e62 0x4ec15b40b982de 0x2443d780b904de)))) (q (q (q (w 0x179408181a702de 0x2e6049831710ba 0x243c17c8173069d 0x27c413787310c72) (w 0x1ebc05380a50142 0x2e404780930122 0x2ee05c81a7031e 0x9bc15982af00d9)) (q (w 0x256a036c7af142e 0x1ebc50b806d04ce 0x27c409e818a80db 0x2e404981a700da) (w 0x62a036c0910176 0x69c03687310272 0x13c2036c0b9011e 0xd341a480db02e2))) (q (q (w 0x27c41378731092a 0x29c05280a10302 0x23c05c80bb00da 0x1b63d780910126) (w 0x57a05cc13b096d 0xe9c15440bb85de 0xe1c15085db0402 0x8044b482a881b7)) (q (w 0x4f61c382a10bb6 0x22a418f829f141d 0x11940c4415f85c6 0xedc41d416f831a) (w 0x5ce031832282e3 0x217a0c0c6e50711 0x11e442d42018d9a 0x7360e6885c84d3))))))) (q (q (q (q (q (q (w 0x34ba0c0c6bf0301 0x6a143cb050f5a 0x7a42e582f51256 0x6a14fccc304de) (w 0x27442d42a1879e 0x1ddc04e87788553 0x142c28989b8856f 0xa1e37b82868573)) (q (w 0x494141807b0765 0x6c28783cc85f3 0xcfe02e8466862f 0xe0446189650606) (w 0xcfc18d434185c6 0x2d5219fc2e3063a 0x21321a1c96503e2 0x29b400842a98552))) (q (q (w 0xd260e48682868f 0x6a42c6434d8b42 0x2f141838644869f 0xc1e31a8507091a) (w 0x1f321d6c67f0ead 0x136c19d43c5877e 0x241c46d43cd8a7e 0xfde1aa88da879f)) (q (w 0x10d641084570a31 0x110640a809d102d 0x31ca22dc5dd0ca9 0xee45ca44638a5a) (w 0x61e1bd818688cb 0x27fa24ac1a71769 0x40c12144ad9892 0x130e53580108487)))) (q (q (q (w 0x13263d4822b0865 0x276c1d0809f18d9 0x11b4299872c813f 0x142623e80c689e3) (w 0x1bdc295864d013d 0x31a4163450f9a22 0x40400845198b92 0x4b60d4812c8203)) (q (w 0x13a4294c52f09dd 0xbce179801089d3 0xa6c4da8cdf0601 0x214a2aec39d0746) (w 0x15cc498458d8016 0x422d7cc711136 0xc3400841d983b2 0xcae1958010861b))) (q (q (w 0x42185c30b0021 0xc3c00841098212 0xc461888010861f 0x44a085c10b0021) (w 0x3e4008411385f6 0x3d607a801081f3 0x4207ec0fd0021 0x4440084105820a)) (q (w 0x7760ee80108223 0x42177c2ef0021 0xdac00842f185e2 0xdb61b6801086d7) (w 0x420efc1df0021 0x79c00841e383c6 0x7a617d81e883cf 0x421bac3750021))))) (q (q (q (q (w 0x2624008437386e6 0x16fe67a80108b7b 0x422e1ca210021 0x1c4400845c5933e) (w 0x178e51980108b97 0x422f2ca230021 0x29f400845eb944e 0x17c641c80108bdf)) (q (w 0x4231ccaa10021 0x29ec008463d97a6 0x6d60da80108d73 0x42336c66d0021) (w 0x305400846d79296 0x162e2c580108dcb 0x42388cc970021 0x23f4008472b9432))) (q (q (w 0x33e06780108e5b 0x421b8c3710021 0x15c400846778cee 0x1cde5b780108ae3) (w 0x423a6ccd50021 0xbec0d044bb8976 0x7600e80108343 0x2eca3b0cb510021)) (q (w 0x1394008476985f6 0x1db6470801089cb 0x421b4c2fb06d1 0x8c008400d801a) (w 0x87e10f80108047 0x42384c7090021 0x1c04008477596ae 0x2ee05d80108e03)))) (q (q (q (w 0x42061c0c30021 0xbec14f44898912 0x65e0cb8010853f 0x4217dc2fb0d25) (w 0xc1c008416782ce 0xf1c48687b08023 0xf1e346811a860f 0x1a4e07588cd0609)) (q (w 0x217a028c0ff00a1 0xc3a3c1c857013a 0x199a1b5c2f106d6 0x345a12cc25919d6) (w 0x66437b89db09c6 0x1e466248b2c8f1f 0x213a3cbc01f0b11 0xe0c40c47999666))) (q (q (w 0x1e7e30a830c8f3b 0x121418f857d1191 0x3cc25e457d8c16 0x1a0a3d1c1270256) (w 0x3cc20e47a58b42 0x61c4c547ab81fe 0x1ec61a88d1a8f5f 0x1d623d9c1bf0619)) (q (w 0x1ed615e82cb017a 0x1ede1ba81010615 0x1eee15182a712ad 0x42439e82f31125) (w 0x1d642d18bdc8f7b 0x6fc0f3873d0e06 0x205c08483110eda 0x17a429847bf90ca)))))) (q (q (q (q (q (w 0x9bc05282bb031e 0x51415e81f106f2 0x8e411a89db068a 0x1bc3bc848f0cda) (w 0x55409187bd0e7a 0x168c10d87590352 0x6fc14481e710b6 0x219440b81090f4e)) (q (w 0x216a0a2c7bf06a2 0xd1616582898ea6 0x123e39e87030eb2 0xf4400e86430e21) (w 0x1dd418682f3091e 0x1efc1a881450bd6 0x33a00ec8170212 0x2cfc2e540cf87a2))) (q (q (w 0x300c3ac8289057a 0x162c1a880cf0e7a 0x743e781df0c7a 0x7640b81090f4e) (w 0x1cf43818bdd0eb1 0xc2c0df81e705e6 0x21942d183510622 0x51626b8b9a819f)) (q (w 0x8e403b82898eb2 0x122443285a3037e 0x32bc1f8885e891f 0x20040a2875900ee) (w 0x741a8848f0b7a 0x516067848910ca 0x12240a282cb0511 0x19ba067c01d019e)))) (q (q (q (w 0x77c31e85e50b5a 0x741a880cf0f9e 0x5160cc885a819f 0x4043bc843d0746) (w 0x162c26281df019e 0x162c262843c8513 0x247c091443d83be 0x13140678289087a)) (q (w 0xbcc3d942898b16 0x48c03784bd046a 0xe741c08866887b 0x5143bc448f819e) (w 0x29320a2c7030202 0x51424444c5803a 0x158a0a2c48f098a 0x33c0a287590596))) (q (q (w 0x51618982890f9e 0x1d6408081ab17dd 0x33c14487cf068a 0x2eec21e448f803a) (w 0x1e9c03d84890b8a 0x16641a2875905de 0x514400800d10be 0x219406782890f9e)) (q (w 0x59404487b4828b 0x216c0cc84fd0746 0x48c06e84890142 0xd143ac884b028a) (w 0x7406782890f9e 0x1d640d4848f0ef2 0x33c14487cf068a 0xbac08d401d902e))))) (q (q (q (q (w 0x2b1c491832100be 0x121c34581fb0b32 0x351202fc3810d86 0x18cc3a5408989ee) (w 0x51604e86da819f 0x10cc26484eb09dd 0x16433541658f52 0xd163dd86508513)) (q (w 0x1f3a21ec52d0a51 0x1f3a0b2c14502ca 0x1f52247c14501e2 0x18941ec814d013e) (w 0x2ff455286f70ce6 0x11144c88b69087a 0x122c2e186e5076e 0x6645438d1109aa))) (q (q (w 0x1f443eb848f0ed6 0x27e0a287cf0f92 0x2a1c48b8ccf0ab9 0x10f2262c35b0332) (w 0x131459380dd180e 0x27c1ad839d029a 0x135424587c90fae 0x66468881450f9e)) (q (w 0x1f743e8848f0ed6 0x19140d08010813f 0xfc42a485070c6a 0x1ea40b285c90c4a) (w 0x5143e7858f0866 0x4404f87c68023 0xd4c68e40118fb6 0x1dcc54484ac813f)))) (q (q (q (w 0x5161a88359072a 0x1d2c1f28bf913d9 0x163c250804b0eaa 0x157437d82710592) (w 0x175c22889ff0bfe 0x1f343e4878b0fae 0x59615e846b0022 0x181417f82731501)) (q (w 0x31241d181650c9e 0x1f5c544853d0a7e 0x1f345c3876b15ce 0x16ec21e41658022) (w 0x1e2c1bb836f0c66 0x443e6809d0f9e 0x10f64a186448343 0x5940cd874b0342))) (q (q (w 0x53439681450d26 0x23e43b58ae70706 0x1f2400887cd170e 0x1d2c0d087c4828b) (w 0xe74180819b067e 0x18ac322835106ea 0x23e40a28653134e 0x1f3404e8b870ed6)) (q (w 0x15342e487d10022 0x34ea0a2c7dd0f8e 0x55c1a78b61175e 0x1dac352804f07aa) (w 0x2e1c163874b1162 0x1f1c2e483f1127e 0x1f342a4878b0fa2 0x5143ea85a70022)))))))) (q (q (q (q (q (q (w 0x55e1398948828b 0xfac269805316b9 0x18942b484b907b2 0x156c437858482cb) (w 0x14c02a8af3097e 0x1f343ed81450a2e 0x66447240558022 0x19843b5802b005a)) (q (w 0x1f24064855b026e 0x46a015c0110f9a 0x11fc25f84a70196 0xfcc03c84d30f8a) (w 0x101c02a802b0e3e 0x18942b484b90a46 0x1bec1db87c71a0e 0x59436a86970d12))) (q (q (w 0xf5421786c50dde 0x17242af83f1009e 0x1f343eb87c90a36 0x145c29085490022) (w 0xa7a015c78b028a 0x53468b800d04e2 0x14cc25186030ca2 0xf542178b410056)) (q (w 0xfc42af804f076e 0x1f5c11585e70b92 0x18940a287c90f16 0x175c3e380110f9a) (w 0x87a015c7dd0a92 0x12a40748055801a 0x2bcc2ad876b09fa 0x145c2af8561076e)))) (q (q (q (w 0xac0a28549194a 0x172400887cd0c4a 0x1bbc291402b8fa2 0xae2d3802a82cb) (w 0x8fa14fcd070f8d 0x31842e486450532 0x1f1c1c186510c56 0x8fe01587d50bb6)) (q (w 0x9cc3b582ff06e9 0xd4446d839b13b6 0x18ac30186450bf2 0x1f243eb86510c0a) (w 0x58a203c0110f9a 0x6343b5812f09fa 0xb243a581a90c66 0x2c8c46d827104ee))) (q (q (w 0x1f243c587d7072e 0x4be1bc80110f9a 0x6643a581a10ed5 0x4bc1d181930336) (w 0x7c4056412f86a2 0x191430c8d190e8e 0x101c1bc814d025e 0x1f543ed8597053e)) (q (w 0x4be30d8330815b 0x5361dc84730809 0x4bc50b827113fe 0x18642cb874707b2) (w 0x64c28788f8825f 0xe820b1c7c90fae 0xe7214fc19b0592 0xeac4f643318bda))))) (q (q (q (q (w 0x63c1c882ad1832 0x664205876b00de 0xa7c3a583310a6e 0x1a40a688db02c6) (w 0x1f243eb84d307b2 0x1f542cb84b90a2e 0x148428d80110f9a 0x1f243c5812f0c9a)) (q (w 0x183c28d80110f9a 0x145c3ea87db0c32 0xcb43f9892280d3 0x1c042df412f85d2) (w 0x94c216812f0f8a 0x2d0c357868b00d2 0x134c1ec814d1682 0x183c30c86350c6e))) (q (q (w 0x145c3e4878b0fae 0x1f543ed85970972 0x193432380110f9a 0x94419f87c480d3) (w 0x1dac3a583750342 0x276c0c985350336 0x1a43228351073a 0x12e428b80ad0c9a)) (q (w 0x148428d80110f9a 0x2b6074825080d3 0x5142a680690f8d 0x1f543ed8597047e) (w 0xae3e885c90056 0x1a6553829918c1 0x1f3400a802b0fb9 0x124c26940158022)))) (q (q (q (w 0xee45df402b8c52 0x4be01c81d50906 0x5161c381ff12ad 0x58e4ab805d1151) (w 0x686074835b04a1 0x102c0f28071019d 0x14c1f287c50766 0xedc025833f0aca)) (q (w 0x11fc24984a3094a 0x17243e4878b09a6 0x1f3c264822b0faa 0x142c28984ef013a) (w 0x54279853b0a2e 0x1f4400887cd0fb6 0x198c038804a819f 0x159405f81bf0e96))) (q (q (w 0x233c1db806f02da 0x116423084050816 0x17243e480cf07b2 0x13bc2a081930992) (w 0x2743e7850b0a26 0x54279853b0a2e 0x1f4400887cd0fb6 0x29941968bda80e3)) (q (w 0x134c1ec840b0af2 0x1f54038861d0a86 0x2743e784c90456 0x145c285851309de) (w 0x2d0c3458b410d76 0x54279853b0fae 0x1f2400887cd0fb6 0x1c12038c7d10fba)))))) (q (q (w 0x18a403840bf8096 0x2d0c05f81630f8a 0x13bc22587c90fae 0x2743e7850b0a26) (w 0x1f3400a84f30a76 0x1c63ee87d10022 0x15cc3a389570f89 0x17e40a6847f07b2)) (q (w 0x145c326864700e2 0x1f6c26484f30a76 0x1f543ee85db0fa2 0x142c28984ef0456) (w 0x1f3404e87cf002a 0x718022 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,17614035657403322253988199937570127876),(3,67),(5,14295179351),(6,127008962437172),(7,1126029663510569148),(8,14295564328),(9,1805979735667294212),(10,125908846706728),(11,571997517233665424539738456211),(12,117661972627496),(13,119860593524869),(14,125908443381812),(15,163),(16,119860593524871),(17,1031448572636536884),(18,119860593524883),(19,702641815212294172),(20,125358621130839),(21,999917328065290387),(23,3837138962656239099909),(24,4685936917166730780727),(25,66527433515093),(29,32038674262801896899411984),(31,14496825477),(37,14647097636781151133702),(40,7231862353554427674757),(42,71939794170730649237487668),(47,1416262035217472893586792406134290453312667689),(52,4685968447862754123823),(54,1026907036435193956),(56,69217201986072456422924328),(60,8560329705974398378119),(68,2150175606465101724096830399414301),(69,1491011),(74,53332622417937),(75,74355690085702754573393952),(77,571992890830880815),(78,712789),(79,35738087759892),(85,999912929481842848),(86,414377898989232157),(87,7674764365205163180177),(89,702640713217089569),(90,1035927977974374454),(92,797226205023789201),(93,117110270623796),(95,982956431121395484359301439494),(97,7895909076772376453172),(102,7010586963918794817544),(107,4685968447310448222249),(108,74357129228999522687541286),(109,4685941425712012869679),(115,1026906485068472348),(120,14430150813),(122,10000425012),(124,86321663205428),(125,8117526762517664342163),(126,117107988783156),(128,10537312308),(130,10000310324),(132,14295408692),(133,86321663090740),(135,314468810091766577252987641885),(136,117107988668468),(137,7822122130718134927413),(138,418865005472260125),(140,7969952819826545688711),(150,118757189099653),(151,17614299395585395250292348721884889125),(158,572013781216280623),(161,118210050556051),(162,571987392802971655),(163,67103426606785558652010638),(166,468427693265363014),(167,1040453574210543826),(168,69823583474385069829947537),(169,761194108864921616),(170,87970863521927),(171,270246217769164845),(172,436899197472735261),(173,126452293902441),(174,32040076413534073967386652),(175,17614360195764928077464281604348329988),(177,34088551882759),(178,118478567704415437069074500),(179,127008962355252),(183,113812205469850),(184,1062977070776754213),(185,104465886683271),(186,5903665253400882282557),(192,32038895686787773938122796),(195,14352044306644888641580),(200,571990141984759834),(203,116010758864948),(208,414377899324776477),(209,3099179117818564100100),(214,69825297080375),(215,9076843046387410395302),(216,224307217989731),(217,53332488495121),(218,81922609545268),(219,14363033720),(220,74356870735914802328141919),(221,495453140528062471),(222,486445941139406933),(225,1035941177349095607),(230,125358687854692),(232,119860593524843),(233,10773132750418941878276),(234,10773348923201055662084),(235,4464607518428148318249),(236,95119098552372),(238,92919806599220),(239,125905424130100),(240,3984965149812410785837),(241,125905692565556),(243,125905155432500),(244,774711505958502453),(245,436895897461628957),(246,1026915284316102788),(247,262463237855265752723526688774),(256,126458199482470),(258,118206023688246),(259,10847144907794660253702),(260,125352446599232),(268,860288146155643045),(269,436884902009708561),(271,589330793846625478553500041268),(272,544994385696464934),(273,1035923583082487942),(274,1035927981128999046),(275,1035927981732978822),(277,127008962699471),(280,468412297619251205),(285,454896551270432809),(286,292768063861006357),(288,972894627433259077),(289,118211795484829),(296,414377898989232148),(298,7181353014),(300,551275048792398485342395976227019240390660),(301,14905446628856175190060),(302,1806001728584532012),(305,118780872779649556926545964),(306,50583239294995),(308,14362288224),(309,534855081420106551980911419433),(310,441403896880578610),(311,102266259734690),(316,1130507421997170850),(318,125352446599264),(321,972865490979528837),(322,1035946126090887302),(323,21103644591356310488466182758279225376),(324,15089756444153048276996),(326,59380540940373),(327,117655865032768),(328,127008962748628),(329,567044850418962585529831628948),(336,1031444175261311109),(340,14363033696),(341,1035913684323213340),(344,122058073039008),(345,131404458836150),(347,117661972529180),(348,995412079707136084),(352,126459139006569),(355,129757876101316),(367,15089914069593136472110),(374,981897982156128310),(375,12282388532),(376,12550823988),(377,12013690932),(380,534853873785734692589257506961),(381,574473397570472581672626847797),(387,454910295165534213),(388,50583239565331),(389,103366039601204),(390,97867541938228),(391,846774597487591476),(392,103365100077108),(394,9076694405056833142919),(395,65894427121817113412665477),(396,657599221734514775),(401,12752183462),(402,74355948493304299130757207),(405,135252682399796),(407,69825297096763),(408,35738289020960),(410,486445941273698389),(411,4685968447862754230310),(412,38387896246718663948828679),(413,262471399174598936929398964252),(414,3837314625581896466439),(415,3173222820734921252885),(416,38386567995586860485615652),(417,4706091023448653364388929567383605),(418,4686022467965317193775),(419,56823350899569048402034740),(420,3837377681477190721577),(422,454914145603985449),(423,114358941220999),(432,722987208338893936035987955716),(433,11073994836),(435,126457864577158),(436,92370050850869),(437,842263300809064500),(438,12685107252),(439,103915527094429),(440,783716505988866100),(441,12684992564),(442,12684861492),(453,88859811125191751070040070),(463,31435871794158843229233184),(466,80273342496835),(467,468430989786751023),(468,981902380739707084),(470,524930102672417253277450035241),(471,887298196832829572),(472,896305396087570564),(473,950348591616016516),(474,124804368744580),(478,138003206561990),(482,954855486757838888),(483,1801487131491844102),(484,11953940565911115702276),(486,17614238568163927229129579126329704476),(487,21103644608687471038461504957935108140),(489,436884902143926289),(490,116561924366468),(491,125358017388676),(497,1130522268155240510),(499,972894631259168916),(500,468430992672677956),(501,12027736550504854511622),(504,15504023716),(506,990895282651799685),(507,17614096554156082120668584883545014301),(509,57180846399558),(511,117661972742198),(519,13503588686185123004494),(520,135254628827351),(521,612542331585208341),(522,14497128581),(523,963836847690784832),(524,15053020595190753755202),(526,923326993851793540),(527,572013784035156030),(528,262472305979671133941301526556),(529,932334193106534532),(530,544991085953859592),(531,1567305453124837404),(532,986377388634980484),(533,1040457423172173988),(536,97926828761958441661038596),(537,125355600846953),(538,172883715272945590596384958716261238841399),(542,8707854098075304845406),(543,257522057127387094764858392608),(544,14363033664),(545,8560325190828690899118),(550,572010484829118496),(557,572008835024666671),(559,131406136795343),(561,1004420928229703776),(562,21103644591358426182450996003482296364),(563,25995041347460474903633926),(568,436900846203306001),(570,436895898266763281),(572,8120959063),(576,124809201172684),(579,4095636594410358423596),(580,963852242866847796),(586,10537279621),(587,74357424381469331744358548),(590,8523368657785120546951),(597,1000293939048493144323469443104),(601,127008962617540),(603,102266460979345),(605,117110606282804),(606,963850594338021462),(609,103366039478324),(611,382843356084346909),(612,968387730613411945),(613,122060287959238),(616,67102135280663800927486109),(623,8597155632980245651604),(624,52232909922324),(625,292758717542432797),(626,16845537332),(628,8228243270603300470824),(629,8523427206229543993549),(630,64684541904860422899638408),(631,981897982156013608),(632,21103969149531304502127684517634867266),(641,57180980633668),(642,7896062243694894522504),(644,7563957791725995524232),(652,1040457422635442382),(654,53332153065504),(657,98531291680774055686422596),(658,59927746158624),(661,311992929939422362203222278210),(675,31435797966661147397955637),(677,9224480048822248685746),(680,4538191810746502094868),(685,122060555919507),(686,17614096554156082120668584334258864148),(693,972895729294057607),(694,172881887584471195191372177407473497948218),(696,11007139892),(699,117662039392377),(702,17282053276055325211179734345282011140),(703,8449613206687674122437),(704,382836208453320733),(705,2474706541639984282934696663859250),(707,1071984270166769830),(708,65289927088805083517845558),(710,66527634841684),(714,65289853517990571046051893),(727,38387195238944507204976679),(728,999899184713957518),(730,923334141616988300),(732,31435797989182994966487072),(734,103366375276596),(735,135252212351028),(737,118211795779636),(738,97868145918004),(739,200118431744044),(741,103915527094324),(751,238715522013962260),(752,137454994292924),(753,135252212572212),(754,124807187562548),(757,124805576818740),(759,118208037281844),(760,1031417233333706804),(761,110016086962608883194429460),(763,13503588675189469765710),(764,53332018872397),(776,15235268791),(792,4686022491057880162372),(793,8191178622027722629265),(796,564567156693471044645457993780),(797,69825498677327),(799,1040450275608510599),(811,118209782268051),(812,1751936540138848260),(813,436895898602283028),(814,1769950938648330244),(815,70126220505421030774784055),(816,1787965337157812228),(817,414377898519330836),(818,1751958533056086060),(819,1823994134176776196),(820,3318039),(821,1842008532686258180),(823,8560320698774942154901),(824,391843407506776071),(825,122060220833975),(826,1107986125593821247),(827,9113736533434378256436),(828,3350797),(829,720657311219712068),(830,7563885725885284810887),(831,4685909879623900274705),(833,468429892758446116),(834,8117526774611486638166),(835,3186967),(837,3252503),(839,81922072674356),(840,3350807),(841,46733271146501),(844,3318043),(845,3350811),(850,14228693133),(851,3350817),(853,418870503634346005),(854,3252517),(856,3350821),(857,125358688600164),(859,3252519),(860,118207835955252),(862,3350823),(863,1769972931565568044),(864,14352044320389790793794),(865,1783483730447679532),(866,14499618272979467206722),(867,1819512527466643500),(868,1842030525603495980),(870,126451958202455),(871,3285297),(873,3350833),(874,14794766178158820032578),(875,100616321007668),(876,876638),(878,32038895677780574146437148),(880,3350845),(881,3187007),(882,120960709206068),(883,468430990793498671),(884,5903665250101810143293),(885,3252549),(886,3318085),(888,3252551),(889,3285319),(891,14942340130748496445506),(892,4464575975085928947734),(893,14610298737421724516418),(894,544994935452770340),(895,6752080345311889596503),(896,9076694401207132921908),(897,9933299847),(898,3911124121526621863942),(899,499956738612125704),(900,118209782267956),(901,544994935452770372),(902,3318109),(906,463926290647785513),(907,68916815471344631917691028),(908,269902968825057839341090422788),(909,2109620692289712716720283197128748),(910,80273342496875),(911,756685010740740136),(915,21103644581454906052675932435790618668),(917,1130504123327987764),(918,12282208308),(919,7674624745370176069774),(920,1026900988382969956),(921,954843394345042004),(923,14295474228),(924,80273342496832),(925,80273342496894),(926,963850593599782998),(927,819735405523927094),(928,1035908187637710950),(929,80273342496864),(931,999917328870719671),(932,657604719426961424),(934,10537295924),(938,8707854090377985540253),(944,990909030104334388),(947,62870636581020078424784960),(948,851272699623800885),(950,117110606028852),(961,1035945576267448422),(964,468429892288651341),(966,454893802491289620),(967,172881056634397473912851360449038502928413),(968,172881056634407381060016889311419118747680),(970,123314344747336099095494722),(971,7969961794035753451574),(972,68916593605952107541200932),(973,98417364082708),(974,69825431330863),(975,135800693096500),(976,463926291520200745),(977,7969957298134251085910),(978,454914145603887140),(981,923326994590113926),(982,14905446628856040955950),(983,2150183025642303247206571399487492),(984,6973441270345563037725),(987,11946663988),(988,3984965149812410720297),(989,61026586763311),(997,3837377668281373466660),(1010,3837377668281373466665),(1021,129757876101284),(1022,2150098844208105591415719610859524),(1033,2150098844208105591415721020260358),(1040,572024230267854903),(1044,1004424227167240348),(1046,119860593524856),(1051,9076653868803640696852),(1054,3837283092687923503141),(1055,262474118076966323544475885574),(1058,80273342496888),(1060,120411020501188),(1092,824256599484776550),(1096,56631157776466),(1100,6383316631413488566420),(1101,69825297276990),(1108,34088551882774),(1109,105015374364819),(1111,130306355789908),(1112,10804756496),(1115,292763115253374996),(1116,127558718603460),(1118,3726535066004918345748),(1119,572024229194113079),(1121,571992890495377430),(1122,104464141992078),(1123,81919253839900),(1125,1182081066944954317904660119170084953718407174),(1127,122056328036494),(1128,30240126828564),(1129,137451570831453),(1132,81921670021172),(1133,262470492037476332793191841836),(1134,33539064520742),(1135,1270064577035599899),(1137,135252212596799),(1144,118757793104008),(1145,454910295165706260),(1148,92369781587996),(1155,69825498669118),(1156,14161469606),(1161,118209782366374),(1163,292763116192899092),(1164,671072082297528349),(1166,32989040254996),(1169,571992890495352870),(1170,90719708946482),(1172,963879734416244878),(1176,572010484829143110),(1178,274854729019115366590001463342),(1179,572008834085085206),(1182,292763116058705949),(1183,53332622712849),(1184,32039670540121858879045636),(1185,138000991248478),(1186,6494042131851214160008),(1188,32989040255012),(1190,55531511914578),(1191,572010484829167686),(1192,14698602653),(1193,3837386691973973835783),(1194,1044961022799618212),(1197,999899184512630926),(1198,3984965149814021595204),(1199,86321663098976),(1200,3837377660034230853670),(1201,125352781979717),(1202,571992890495377446),(1203,436895898602479645),(1204,69822679752751),(1207,945856537599049875),(1208,125350030385216),(1212,55531511914516),(1216,38387896237737305700835372),(1217,1026920776303419446),(1218,4686022469615054348320),(1219,97311141642272),(1226,60480052568151),(1229,127558718603428),(1230,382843355278901268),(1234,129757607592124),(1235,69825297104947),(1238,436900846605959197),(1239,6715317457704702353462),(1240,30240126844950),(1242,292763115857379348),(1244,981901280825409620),(1247,53332622442513),(1249,945853788819980435),(1250,117110270566547),(1251,79171347423296),(1254,855771900667912334),(1259,936835043887792261),(1261,436884902144081949),(1264,454892702644117512),(1265,972895731307806868),(1270,936844940499099784),(1271,1108004270018969747),(1273,468429892288282644),(1276,1026867449788104724),(1279,314470321470415540720478142508),(1283,414377900465856583),(1285,990910679573217413),(1286,572024229798355023),(1288,8781474434586324025489),(1290,127005875388591),(1291,105015642783906),(1293,66497340320450462621081748),(1298,108308875313160),(1302,468427692124217361),(1307,69825901322327),(1309,648584323549347905),(1312,66497856797758229383905413),(1313,54432000286740),(1314,56631627538470),(1315,129757137567867),(1316,532369531816794499237045960839),(1320,609136323133309965396133789758),(1322,1130533264211607716),(1324,125352782274665),(1325,1026920778719633462),(1326,1026937271394050132),(1331,125352446451797),(1332,7047444454062500708488),(1335,382843355748802580),(1336,121509860581440),(1338,722987208486467894123423760388),(1345,2150173129678587115110931150110740),(1346,53332421550148),(1347,572010485097168925),(1348,572010485097603104),(1349,121502545199136),(1351,32038784983802034472189980),(1353,3837386691973973729321),(1354,972895730703843448),(1358,819740898182479925),(1361,121510330744860),(1363,69827176046639),(1364,86321663098964),(1365,69825296998447),(1366,91883048187080092137390096),(1367,292768063793922065),(1369,4021795574921199894572),(1373,30239120080915),(1374,454899300049502253),(1375,2287643990610569142309),(1377,4685941425714630418487),(1380,4058752127205888040982),(1382,702630817612669013),(1385,468430992672809039),(1390,468429892825489444),(1391,968378385771675814),(1392,490934144717955118),(1395,69825297129531),(1396,70126220825214540153864254),(1397,468430992873545735),(1398,103908211408928),(1399,572024229395554336),(1401,108312969494662),(1402,468427692124020744),(1403,468396903785209861),(1404,1918587496001439842308),(1405,69826370822199),(1410,571992889958408224),(1411,58830852235332),(1413,5719867316400044381368080398434316),(1414,547232368000732618430704918670),(1415,932341890627543180),(1417,127008023109777),(1419,15053115172981817532478),(1421,14905446628855839596585),(1422,999912929481719953),(1423,1044962122311065775),(1425,53332018831392),(1426,122105418783585388170838045),(1427,999917878962176183),(1429,116004651442244),(1430,21103644601263457654040081686669410348),(1431,121509860581496),(1432,129757137567931),(1433,468430992873914404),(1434,105011884048467),(1435,8412688192243149996164),(1438,8194355953691415560143200380420102),(1440,122408425186410819356295234),(1441,119688342092277903713206338),(1443,53332622827552),(1446,34088820334630),(1447,122609976574016),(1452,3837386668332997222436),(1453,7564011834922329342092),(1455,66498484090639526938181777),(1457,6493974569610130817159),(1460,468427692862636064),(1461,35187996393500),(1465,3837386691975785865248),(1466,463906499438460975),(1468,468430992672694351),(1469,572013783833829438),(1471,13429698115552707969092),(1475,436900846606229533),(1479,1044961021390258340),(1480,1067410293070250052),(1481,756685011478978600),(1482,2576128490155799620174094440783916),(1483,74357424381469331744678022),(1484,9076834030941080019078),(1485,14496702599),(1486,2150187976193350061137708989063174),(1488,117661570228367),(1489,32039855016569794759639046),(1490,2150098844208105591414070947512326),(1491,990912328840544404),(1492,468430992404308006),(1498,87971467501701),(1499,1108004270019092678),(1502,4021795574921199894565),(1504,468429893161099300),(1509,75566313325592617407496349),(1510,75566313325592616602148911),(1511,10738532373),(1514,103908144218140),(1515,702627519077785685),(1518,468410098126192657),(1521,382841706011574301),(1522,382841706145816605),(1523,15089819494550180372486),(1525,10256777048639016419346),(1528,1126029663510429853),(1529,74355505694857298419654719),(1530,819721106906062868),(1531,571992890495352854),(1533,571992890830938160),(1534,1108004270019068111),(1535,382838957366747165),(1536,92919471177873),(1537,11342610577),(1538,571992890830938144),(1539,972894631594926228),(1541,119311306784854),(1542,108862792409223),(1543,999917878962151559),(1545,38387195238940657437827113),(1548,7563957791726800871560),(1549,463926292661051433),(1550,9933299848),(1552,752158319288500311),(1553,972895729294246023),(1556,121510330744952),(1560,126451958227008),(1561,66526292647977),(1565,544991085618315332),(1567,1130524467044843668),(1568,945858738031591571),(1574,116561924366501),(1575,75323526479940),(1579,252559716987521837668862312452),(1583,2398355985748178935849),(1584,554003234286264358),(1586,130305819713668),(1587,4685936901221664596009),(1588,1031444175731146949),(1590,14905446628856040898589),(1592,572017632325853246),(1593,119860593524832),(1598,454892702778335252),(1600,8191327264454791561351),(1601,129757070459037),(1605,8560329705974398263431),(1606,1918587497101152796676),(1612,968374535735902355),(1615,103914721746991),(1616,572008833883758630),(1618,9076870068535266394247),(1619,8191178622027722653838),(1621,55531042127892),(1622,463904850171043881),(1623,4464575966839121977352),(1625,382836208453361669),(1626,454910295165779973),(1627,212945636320753039272520499204),(1628,292763115857453076),(1631,38387232159450402621153321),(1632,116561924366485),(1634,2150098845719558045365482201071620),(1635,512560070679870683213390626860),(1637,87971467427973),(1638,51682885427219),(1641,891803995416363143),(1644,3025504733163744821267),(1646,10773132750418941878293),(1651,38387232159441056772317225),(1652,86321596080264),(1653,468400752277372935),(1655,657605269384102008),(1660,126457663250599),(1661,9076770979996205637767),(1662,3837377666631099293704),(1663,69827176308815),(1664,3837377684775725506565),(1665,468427692728123400),(1671,549712177088217126524649848968),(1672,53331481591837),(1673,262474118076930293647676858374),(1675,14905541226988472623148),(1677,4685909879624235933725),(1681,972863841108107399),(1690,980480549862111492157183737897),(1691,3099179116718851145732),(1693,8117351107838344331409),(1696,468396903785332743),(1697,571987392802971689),(1700,117107988676704)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743594 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x275c38f8139119d 0x2fc0538053019f 0x1f243eb85171686 0x11ac22580110f9a) (w 0x79623b874b08e6 0x29c23483ef019d 0x11ac23b874b0a5e 0x2743e785d700e2)) (q (w 0x54285851309de 0x1c600887cd0fa2 0x18043018a070ae9 0x443e681e50c9e) (w 0x38c5d1867a819f 0x1f5c1f2870501ba 0x142c28984ef0896 0x14ec28d85410326))) (q (q (w 0x79600887cd09e6 0x15ec5a18057017d 0x14ec0f2814d0816 0x1f6c2648071019e) (w 0x1f4427987c90fae 0x13bc11587d50896 0x1f3c00a850b0a26 0x1f7400887cd013a)) (q (w 0x12a431d812e80e3 0x198c128827b12ce 0x1f5c038876b01d2 0x54279854d0f92) (w 0x1f7400887cd0fa2 0x345c4c28c6c80e3 0x33e3eb87c70332 0x180c067835d0f8d)))) (q (q (q (w 0x120c25483b90dee 0x13cc31d87d70cb6 0x443e687d1002a 0x1f1a067c7c90fba) (w 0x4dc0b0812f8332 0x345c4ed413784a6 0x33c09b87c702c3 0xee436a86f70d2e)) (q (w 0x196c25484850906 0x13cc31d87c90fae 0x1f343ee87d1002a 0x18a42df40cf8022) (w 0x2c8a0f2c7c5026f 0x1f343e8876b025e 0x25a4636412f8022 0x346c5a081ff8742))) (q (q (w 0x1f1c0cc8b870702 0x33c06e81e5025e 0x1f3c3e487d70ed6 0x1f743e88071013a) (w 0x29a2067c0110f9a 0x233c4ad816d1726 0x17bc27480a7031e 0x13cc0d988f90e96)) (q (w 0x2743e787c70292 0x443e687d100e2 0x33c285851309de 0x1c4067872d002a) (w 0x1c63628164802b 0x1962067c0eb060d 0x534354840d00b2 0x121455981d30f12))))) (q (q (q (q (w 0x2534140812f806a 0x2a144ae863b0d06 0x1ac466e855882cb 0x5b627d87951566) (w 0x18ac3008b910c89 0x78614081e0831f 0x1b040b687230be5 0x13cc27d818f0c62)) (q (w 0x5b60f08351150a 0x5960b681650951 0x2acc0b6c6010c61 0x1c6a0f2c5590aae) (w 0x129c30186070c62 0x151c27d81e505fa 0x59654281e102ca 0x1bbc30084f10a45))) (q (q (w 0x2acc36283350aa6 0x12c39241e589f6 0x10142a983df0b8e 0x794318846d0c02) (w 0x6440af423f89f6 0x4cc291811b0f8a 0x1a5437a86890e8e 0x145c0258be70cba)) (q (w 0x103429d83d900b2 0x2acc23f8789029a 0x8fc4ae863b129a 0x29bc07187cb039e) (w 0x12e43e487d7019e 0x1f3400a87d3150a 0x4bc4a641338022 0x2a144ae863b0952)))) (q (q (q (w 0x7940c78630825f 0x73e542812f09e6 0x1c631884f100e1 0x154c0de860109f6) (w 0x73a0f2ca85066a 0x180403841cf84fe 0x155c599868315ba 0x4cc1ba81e5039e)) (q (w 0x1f5c2198a8502ca 0xf1425c81490f92 0x443e680150fa6 0x1f6a038c7db0fba) (w 0x1f42099c0150866 0x66008801900e2 0x1f241e28133087d 0x1f3427e80150fa6))) (q (q (w 0x643b581990022 0x33aa008c7c70fa2 0x11bc4a040158b46 0x22c12c86c68033) (w 0x18421240718626 0xdfc131413380ae 0x32c1c588a90d6a 0xa20e7c2e30012)) (q (w 0x322c0084029810a 0xd1212cc58f0b42 0x2d1c20c4263870e 0x1b245438d111682) (w 0xe3c56f42818d8e 0xb4144429f842e 0x2be2144c40d080a 0x1034202802d00b2)))))) (q (q (q (q (q (w 0xab64d787fe805b 0x219a183cbd710ad 0x2e3a196c859013a 0x1d62150c01b0542) (w 0x79219ac757013a 0x6a458e4345877e 0x93e12780108717 0x21a21c8c8d30ab1)) (q (w 0x168c2ce80110be2 0xf1630f830a8757 0xc320efc1df0021 0x14f2179c0f505e6) (w 0xc2a203cb230a56 0x56c019442d8c36 0x1fc0084433911e 0x92e125801080ff))) (q (q (w 0x10fe28685070041 0x118a228c8f30021 0xb1436444598a5e 0xb7c1ce83a306fa) (w 0xd40d14463960a 0x11a645481630347 0x9a237c1ab1801 0x332247c7430332)) (q (w 0x1b5c2e281bf142e 0x12b62d180cd85de 0xbbc0b985c5142d 0x1d6c0ca877a82e7) (w 0x1e7c2f183710166 0x41409180810082 0x1d0a1b8c01f0326 0x48c0cb817312de)))) (q (q (q (w 0x3320cbc01f0202 0x5cc3a1806f0756 0x300c4388011003e 0x1dec0ca875b0246) (w 0x3360c98371032e 0xb6c0b9c28b1491 0xcac50b85cb0b7a 0xaa416dc629053e)) (q (w 0x33408480f5091e 0x65c3bd81950eb6 0xdc400f819305de 0xbbc16d82b6819b) (w 0x42407a80b3091e 0xdc400f81930202 0x12b43c241958332 0x66400f81530022))) (q (q (w 0x64c091806f0336 0x33639680cd032a 0x3e609c80f902f1 0xffa0a9c1f115bd) (w 0x2f20cac8010016 0x233c0b4813b096e 0x1cfc03d80a102aa 0x1e4c2ad81ab176a)) (q (w 0x65e52a864482d3 0x1ec04981ab0cf9 0x254429782ed0553 0x125409c873e85b7) (w 0x1e4c16d87ab02ee 0x14bc17680930356 0x20320b4c16912a2 0xbb20b4c169032a))))) (q (q (q (q (w 0x5de0b485130a16 0x1cec39c838107c5 0x23cc39885c90c8a 0x484554809d0e7a) (w 0x5f406e810101e6 0x214008808100f6 0xcfc0b1870485b7 0xb14174866485db)) (q (w 0x8dc4918681057e 0x40fc807301da 0x2bdc64640098012 0x6e452840ed8642) (w 0x7c40fd87410c4a 0xec4176800901da 0x8400d8481004a 0xe0400f83a903a2))) (q (q (w 0x2604e863b0b46 0x2aa205cc0b9018d 0x144415c40ed8142 0x9bc2e88c8283a3) (w 0x50425b80bd0146 0x28c33e80208147 0x28e00f817b00f6 0x23cc39885fb05f5)) (q (w 0x44081810101ba 0x3cc1fa83b51552 0xb6c0908796817b 0x2e40be80f307ea) (w 0x1eac21483a9017a 0x3cc0bd83f50146 0x28e0be801f0206 0x2e6314818309a5)))) (q (q (q (w 0x8fa05ec5ad1171 0x1a0c3f28a8503c2 0xe940e48451077e 0x506008859f0e3a) (w 0x19d20bdc01f075d 0x1c6414641838c52 0x278c48c80268573 0x5ec26a80f10b12)) (q (w 0x20b216dc739003e 0x108c16d873d0016 0xb6e00f841d0852 0x170c39e800b1089) (w 0x1cc216dc17b05b6 0x168c2ce8011017a 0x1cba17dc17b076a 0x37423588990172))) (q (q (w 0x13cc0dc86630a76 0x1cfc3a480a30c52 0xd045ee80271162 0x7a439d873903d6) (w 0x440df876906d2 0xed405e85c90aca 0xea41d983b102f6 0xbec16d8733013a)) (q (w 0x7c211841d0852 0x2740a0873a8147 0x28c39882db0e66 0x6cc23787488173) (w 0x9c13f80dd047e 0x7ac0f287cb14de 0x1c740b28a85013a 0x8a40518731077e))))))) (q (q (q (q (q (q (w 0xb6c39983a50172 0x1d0c39d873905f6 0x108c20e8429105a 0x2742c640a3803e) (w 0x2f62978c0e8173 0xa0a0a0c2010f05 0x43418b41658356 0x79620d84ea821b)) (q (w 0x6f2028c08100a1 0x16cc49a41bd8b3a 0x1a614e80688507 0xbe214ec1ab0f45) (w 0x22ac4e142f98356 0x160e38004862f 0x186c2e282790859 0xb5e16b801084f3))) (q (q (w 0x4216cc2d90021 0x16b400841d983b2 0xdc62d4801086d3 0x421d5c5ab0021) (w 0xb4c00842dd85ba 0xb46168801085a7 0x42042c0850021 0x1f400840838106)) (q (w 0x7760ee801080fb 0x42105c20b0021 0x83c008420d841a 0x85610a8010841f) (w 0x42109c2130021 0x84400841db83b6 0x91e12380108423 0x42122c2450021)))) (q (q (q (w 0x924008424d849a 0x89611482248023 0x7b2111c2290445 0x8a40f441ed8452) (w 0x21e114808683d3 0x4ba114cb070ad9 0x2e1c013412f877e 0xea4314872d0372)) (q (w 0x7c20e84230852 0xb6c39980a30e72 0x18042fc8228804f 0x22fc44d8ae70caa) (w 0x4ba114c381077e 0x14544bc81490012 0x123a004cc7309e6 0x2acc3228b2306ea))) (q (q (w 0x1d04599827f0012 0x140c0dc860f0c4a 0x1cfc1a285c10452 0x31cc39d8a85004e) (w 0x1c7439c83bf05f6 0xea404e80a3074a 0x7c20e84230852 0x211416d87330e62)) (q (w 0x114c174805e8013 0x35c1c089231942 0xb141d3873b19ce 0x27438e81fb0466) (w 0xda439c8565037e 0xb6c39982c70e82 0x17242af858f108a 0x4be00483b502f6))))) (q (q (q (q (w 0x18dc13786290bc5 0x1cfc31482ef0c46 0xed40048023025e 0xea41d980a302f6) (w 0x107416d84230852 0xbbc25d4009803e 0xee553803a8047 0x28e04186570011)) (q (w 0x1e52097c2dd0a11 0x5ee2a0853f0a42 0x9ba0dcc2d9049d 0x1f92124c2d905a6) (w 0x7241df87a50dd2 0x9404982db8b42 0x2acc0bc844b027e 0x13cc27d835106b2))) (q (q (w 0x1e943f28a850f72 0x1c040807b0012 0x16840e483bf10e2 0x3a43c281ab01ba) (w 0x4fe605885711e6 0x21c45168ce90ec5 0x1e1406e85a1077e 0x20fa17dc8f301d2)) (q (w 0x1d8a1a2c0730546 0x168417d813f145a 0x21c46058857077e 0x1aa400181d4827f) (w 0xd6433486650236 0xc0418187ad06a6 0xc6c19f831d0406 0x6c004420385c6)))) (q (q (q (w 0x7a200dc0250042 0x11c0f440258516 0xe9603f800885f7 0x308c1d3c0f30011) (w 0x844191403f807e 0x2edc5fe81c28753 0x1d520e1c6290916 0xebe2e9895503b6)) (q (w 0x278a1d8cb97176d 0x14bc1c543b587a2 0x93417a82488717 0xd040ef43ff9226) (w 0xf442e1441b837e 0x4140ee831087a3 0xec624583b0883b 0x28a211c065176d))) (q (q (w 0x89c12544298426 0x8641264227849e 0x21c210cc3230652 0xeac126445188f2) (w 0xdc468446f8426 0x96c5a640378072 0x2d8a01cc2c51636 0x864125425b80fa)) (q (w 0x2ccc1f48bbc8433 0x93a125c545051a 0x834031826f03b2 0x11dc51289e2841b) (w 0xeac10781ae851b 0x1dc1658cae8903 0x1562e48054891f 0x12b61b481df0acd)))))) (q (q (q (q (q (w 0x1582106c20d048d 0x22123c5d503b6 0xbdc25fc07f0106 0x13260ec85bc898b) (w 0x1c22274c0f50b7d 0xdcc26444eb8422 0x105e20b881486e7 0x2002264c45110b5)) (q (w 0xae2277c7ff0066 0x15141df80cf07d2 0xcfc1718b750406 0x38c25082888573) (w 0x1dbc0bb874e87d3 0xe961d2812282ef 0x3262136c4dd04d9 0x6a090c4bf0242))) (q (q (w 0x7640dc44dd814e 0x5660cc81588373 0x1e6429284391565 0x86221cc8270dfa) (w 0x152403c82130852 0xbc418644f186e2 0x77c240866f04de 0xeac00f854902ce)) (q (w 0x24416b80c68a13 0x83c1264091834e 0x334a107c3ab05a6 0x1f61f9821500fa) (w 0x3bc23481870d01 0x7f400a40ef806a 0xc0c0b884a8842b 0x9360d58b5e82e3)))) (q (q (q (w 0x20f216bc04b0ff9 0x23ca234c2ff0942 0x2aea16dc2db01ba 0xc3a287caf9191a) (w 0x1832085c10b1482 0x8da28ac2eb090a 0x8c44ce402f805e 0x13ba118c1c701d6)) (q (w 0x32c18f45258b46 0x1cc5d142eb85d6 0x14a622588da863f 0x111c48e8351001d) (w 0x143460384af01ba 0x70e26a81c2801f 0x1502223c5070035 0x140c29543cd879a))) (q (q (w 0x4be049812e8a07 0xc8a298c1070011 0x30622a3c1c30426 0x42460345538356) (w 0x1dea2abc48b09aa 0x1e1a2acc35b01e2 0x1586412885903d6 0x134a2b1cacd10b1)) (q (w 0x18a41f782111212 0x3cc07f873a87df 0x102c1ec802a8adb 0xb7a2b9c06f097e) (w 0x345c1ce83a100d2 0x15bc28a4575936a 0xffc32b84be8adf 0x2b4a1ffc3ab0426))))) (q (q (q (q (w 0x12cc2af88850a86 0xedc4b185cf06d2 0x25442258b690036 0x12e42a084db0a56) (w 0x6a259cb231116 0x31420380a709b2 0x2140d582dd0aa6 0x11dc23685330eca)) (q (w 0x222c25c84b308d6 0x29c4a8801a8967 0x6ac16e8553018a 0x11ac23b8765010a) (w 0x1c42c84b30a7e 0x29d4302803a8967 0xf041df83a10586 0x148c68b83530f5a))) (q (q (w 0xfa42ba89b50aba 0x15045918a890832 0xb0e07f80088077 0x81a26cc12307de) (w 0x2bec5f581630ade 0x2e5412b862f11ba 0x234448e827b06ca 0x1fe22b7c00705c6)) (q (w 0x156c00d856f09b2 0x145c0a484b912a2 0x1adc34584f30a42 0x1c5a086df1686) (w 0x27cc40d44d9834a 0x26414a81bf03b6 0xac41b784d105b2 0x145c26c87f90b9e)))) (q (q (q (w 0x2d0436f856f034a 0x1c5a1868b0d6e 0x7c25c81490a42 0xec2b787f90ae6) (w 0x1adc37886df07d2 0x2d0420c868b0d5a 0x1c0a484b91686 0x148428b8b231512)) (q (w 0x208440f42958a82 0x16dc2d982050563 0x198a14ac295040b 0x7564bc89b503aa) (w 0x48a268c38105d9 0x32643a744d99162 0x134426c8085097e 0x52425c81d501ba))) (q (q (w 0x2fc00086ad08ee 0x14cc2908b231686 0x50a26cc007052a 0x1d9c4f6826f01e6) (w 0x1d4404282dd0122 0x24600f81491162 0xa5423b846b09b2 0x2cb20a1c4b3040a)) (q (w 0x254a102c6f70956 0x1814304840f07ca 0x2f9c250827305fe 0x8141ac89b50746) (w 0x1bdc39a84190a7a 0x2c8c544853f08da 0x234436e891c852b 0x14fc23580908957)))))))) (q (q (q (q (q (q (q (w 0x1b6429f8477052a 0x50e25980070286 0xfbe09183ef1551 0x136633080cb14e9) (w 0x1c2c26c80030235 0x1b0c68986a90d1a 0x25a41a9866504ba 0xe041d08331073a)) (q (w 0x1ffc1718bf712ca 0x10ec00d805907de 0x10bc21b83fb1a06 0x13cc2ad84bf0676) (w 0x214c00381490972 0x69428d85210a2e 0x1374062405992a2 0x21416e825d8aa6))) (q (q (w 0x15040d9846b0eae 0x20540d2895100b2 0x3b44f68d3a80b3 0xb7404281ab018a) (w 0x11dc2798757003e 0x16429f853d08d6 0x97202cc4b30286 0x21416e80ed834e)) (q (w 0x97627e87708287 0x1bdc35785410076 0x2d0c378851b0a42 0x48a01dcb23000e) (w 0x1d1445880dd010a 0x1bdc35781eb03aa 0x2d0c05f80010a36 0x75600385211646)))) (q (q (q (w 0x25e4331836104a1 0x40ea877101d2 0xec23b8533017e 0x12e437b8b430d5e) (w 0x146c2908b23000e 0x952000c0590ac2 0x42db85b30562 0x602c85610972)) (q (w 0x1b644d682950ee1 0x16400385610002 0x153421c88508003 0x9cc1e4857308de) (w 0x37c0728289055a 0x157468d82bd1a2e 0x145c1ad893d073a 0x10645a186eb1682))) (q (q (w 0x2a1c42988270a42 0x21642a087771a22 0x37c13b8b0a8077 0x1574299837d1a2e) (w 0xd6c49e803b073a 0x148436a8697102a 0x344441388531682 0xee3bb8859150e)) (q (w 0x8144da81a9179d 0x1ddc543882710a6 0x1d5c40a808510b2 0xec29f847708da) (w 0x16400087771a22 0xee23d801a8003 0x16616e8c1901da 0x1d94076c08512a2))))) (q (q (q (q (w 0x75641281930336 0x48a0b4c1690e9d 0x8160428495074e 0xae43dd8b9d1239) (w 0xe0402e8655067e 0xb8c5fb834112ca 0x332c004427795ce 0xea419382f7097e)) (q (w 0x8143af42b18c52 0x912102c2130422 0x195c25f8123124a 0x92413889ff040a) (w 0xe3450b89a70caa 0x9dc0b482b106f2 0x13d427d86d915ce 0x64c25c84f30a6a))) (q (q (w 0xae600f819b000e 0x21405385b11a1d 0x5243a7817702d2 0x1c1402980088677) (w 0x37407980ff06c3 0x5dc297833a81ff 0x484093433b8292 0x134407f833b0246)) (q (w 0xe360cd81930972 0x16dc2d9882104a9 0xae431d838c874f 0x40ea84b9074e) (w 0xb0e07982c28573 0x2474468827b06c9 0x19521c6c6e107d2 0x27e21c3c3870f76)))) (q (q (q (w 0xde41c78bcb1136 0x7c3fc82b11286 0xde458b84048753 0xea415883e90942) (w 0x75400381930ff2 0x14d429c84f30572 0x26c21d4c4fb0002 0xf7c62b8013078e)) (q (w 0x3ac250840507ba 0x1e541c384ab01c6 0x1b641d481ad071a 0x52425c85390a6a) (w 0xae400081d5000e 0x3ae2b981228027 0x64c28b85370ff2 0x11ac23b8090871b))) (q (q (w 0x3fc1c680918a76 0x75431d84b904aa 0xefc24f8582871b 0x2f9c14481bb0772) (w 0x12fc09141bb85c6 0xde40c681390753 0x64c25c851705da 0x754048863b01fe)) (q (w 0x4009881f071a 0xdc32e40138572 0x2fac19f86890952 0xc24171800702c6) (w 0x6b41c384aa806f 0x3b43ab40918a6a 0x440a81930336 0x66441240138026)))))) (q (q (q (q (q (w 0x27fc3bf418d8f0e 0x180c1dc84f10ca2 0x1df41ca827b06a6 0x94425284a90cc6) (w 0x1c29a851b12f2 0x48c06e86290332 0x7560c980b3010a 0xae632785510ca9)) (q (w 0x9c41ac8a17106d 0xb742374387803e 0x13d427d89ff0efe 0x2cc0428199000e) (w 0x226a1c6c2b915ce 0xe3412884a5072a 0x48c06e81d5070e 0x2cc3b780850c52))) (q (q (w 0x7560c681930332 0x18a44b884f11039 0xf6420580570af2 0x12a4382847f0e8e) (w 0x3ac06e8a43094a 0x1fe429085170326 0x6340ea85350a6e 0x4c25c82550002)) (q (w 0x226c17b88e280af 0x37402284a50226 0x18a40428123018e 0x11dc235875105ba) (w 0x1fe40c9825d0a76 0x4c0c681d500ae 0x14d401b40578002 0x15843c0838104ee)))) (q (q (q (w 0x4c00084b90332 0x4543b840eb80ae 0x4009805701d6 0x120c1af84648227) (w 0x259c5ff82ed0952 0x1dc440f863b01d2 0x1c9a08ac3130116 0x44c08a418d8772)) (q (w 0x4c02b80eb0ac2 0x66440a40578972 0x400980570eee 0x4e31284f08003) (w 0x15e0ad880f14b2 0x254424083af0035 0x2d4312822b0a92 0x7c279858f14b6))) (q (q (w 0x48c10882c281d7 0xc5a089c6290432 0x1fc25f82c30926 0x1fe1588113071e) (w 0x42c781a501d6 0x48c02980a281d7 0x2d0c19d8205017e 0x165c59181b301fe)) (q (w 0x14840d284b904aa 0x15c00380eb0a7a 0x13c461840578002 0x28e3fc86290412) (w 0xcea02bc0570002 0x64c2c7819b00fe 0x15e02b80010146 0x172412384810ea9))))) (q (q (q (q (w 0x91c3aa407f8522 0x1dba07fc5c901d7 0x7ac07382ab0026 0x15e00080570146) (w 0x2964312854900fd 0x7c000858f02b6 0x17244d2899a80ff 0xae2051c58f0582)) (q (w 0x25a415183a10a6a 0xd4c05185691a26 0x24740df827b06a2 0xdc19f834109e6) (w 0xe9c1c0896502c6 0x15c00084b900fe 0x7c53880fe80ff 0x152431284810456))) (q (q (w 0x1fc2c782091862 0x28e2b0807f8002 0x39c155841b07e1 0x17240b840ff97ca) (w 0xb0415584fd01d2 0x16043b841138b1e 0x44c10483f1037e 0x12e405180ff05c6)) (q (w 0x15e000805700fe 0x1524457829101d5 0x18942a48481003e 0xd6c40a407f90a2) (w 0x1ddc1f881bf1292 0x214400987ff00fe 0x15c52e85970b3a 0x269a000c0010b1e)))) (q (q (q (w 0x32e2009c2e10306 0xa9446d405787d2 0xd6420584e108a6 0x2c8c05b82fd06a6) (w 0x2f7403b8477127e 0x66c165821b07a6 0x5ac2da801a80ff 0x29431981890a5e)) (q (w 0x69c1b78377071e 0x329a051c01f12a2 0x11ec053872f0a5e 0x15b205bc01f034e) (w 0x24c23e824d069e 0x2544051801b0a26 0x95403f8765016e 0x1c412880f0972))) (q (q (w 0x16c458640ff8002 0x14bc23d80a70316 0x22c43a7816902ee 0x52425c825500fe) (w 0x44e00080070ff2 0xe3c111806b0e8d 0x250c19383290a2e 0x1ae31486190c36)) (q (w 0x148429a84630f29 0x27fc02b8794822b 0x15e27d84f50bb2 0xe54302846918c1) (w 0x15c32a864f0572 0x45414a8ae70a72 0x1c141cc821480af 0xf945d1416984a2))))))) (q (q (q (q (q (q (w 0x48c037840d0816 0xc242a0816901ba 0x11cc29b828682d3 0xbec0cb416b8a36) (w 0x5f430b86a50526 0xc7c20541718c8a 0x2e8c5954177880a 0x146c0b581688307)) (q (w 0x85405f41698c76 0x62637b86fb1636 0x4c410a80bf0d29 0x18b448384e7072e) (w 0x14ec23981890906 0x18ec0b4829515ce 0x1fc45880570612 0x5a61a787aa8263))) (q (q (w 0x626049847d049a 0x28c4a8801b0a26 0x62e00f875f016e 0x1d7446d862b1799) (w 0x1cd44798cb9081e 0x13cc3ca86f707d2 0x75600f84fb09ea 0x1a941b787ab02f9)) (q (w 0x169c1638b1f00f2 0x1e600f85cf0a92 0x7241df816d1781 0x112c00d80790eba) (w 0xa54573853903aa 0x62c45884f3022a 0x254408981490262 0x1c25c825500fe)))) (q (q (q (w 0x6a0b6c0ff0002 0x756148822b00f2 0x5b40ea83490eb9 0x4c40c588b112a2) (w 0x1c07f807f0292 0x44c00084b904aa 0x1e462682c682db 0xd3a03cc3f10b92)) (q (w 0xaa43d541d588fa 0x2dc4a881510036 0x352102c01f09e6 0x545d18223823a) (w 0x148c46d82a30c0a 0x32e415c840f0bee 0x1cd458d86ef026a 0x1b1434d869107d2))) (q (q (w 0x13ec27a87950dee 0x45414a853915ce 0x4d466c425d84aa 0x19a434c8661023a) (w 0x1b0c1e0849b00e6 0x1774202840b0d8e 0x95465c82b908aa 0xe540258d34826b)) (q (w 0x2c5c1ef86050706 0x12841f484050c62 0x2b9c29c825d026a 0x13d427d8115052a) (w 0x6fc028413584aa 0x14c03083b3046a 0x128c1db8ba307fa 0xf64269802b08fe))))) (q (q (q (q (w 0x145c28d816b02ee 0x1e2015c01f0c52 0x70459640518522 0x5403981f50472) (w 0x1bdc37d8b1b017e 0x70411c407995ce 0x2a144c083970806 0x11cc03c862d120e)) (q (w 0x18ec01582950a76 0x4c40b681350612 0x12e412a8001000e 0xae08980ff0292) (w 0x7040cb8c9f11b5 0x7a203cc01f037e 0xd941fa819704e2 0x52403c830506a2))) (q (q (w 0x5b60e0836480f3 0x1e41db899d14de 0x5243ca86e107d2 0x1e627d84f509e6) (w 0x17641ee860103ad 0x172403c41d7941a 0x1cc0fe823480f3 0x35446f830083eb)) (q (w 0xf94335811d05ce 0x28b420583c10936 0x1a4434d84f500ee 0x250411140d587d2) (w 0x8c410a83330cd6 0x95c17282cf0602 0x1b4c348825504a6 0xfa406a875100f2)))) (q (q (q (w 0x1e5427d81490a66 0x306c40d84b904aa 0x35623b80d480f3 0xb3c349821505ad) (w 0x4761298257065e 0x6c0b8809302d1 0x172405b80a312a2 0x14fc235801f034a)) (q (w 0x1e406a8751033a 0x13cc3ca86a71036 0x52425c8255000e 0x75c60d802b0226) (w 0x134a03cc00101fe 0x24e1ec83e50306 0x7d41398069059d 0x11dc36880bf042a))) (q (q (w 0x5340bb8b411686 0x75c28b851b0126 0x1b9c1c440938612 0x2fc483811d07ca) (w 0x1a8436286e30d9e 0x67434f869d0d46 0x14ec29e847708e6 0x1c0eb80790126)) (q (w 0x52425c82550002 0xac089862901fe 0x2c40e0808c80f3 0xfac030805b046a) (w 0x62a02dc0770816 0xf0402d8751040a 0x52429985350a46 0x1b1437787950cf2)))))) (q (q (q (q (q (w 0x12e412a84f509f6 0xc040b6830280b7 0x8dc0e08aac811b 0x10240308a2d046a) (w 0x2342508be700e6 0x16c20786050c5e 0x1bdc37086d30e6a 0x52425c82550f2a)) (q (w 0x207202dc4fb09ea 0x7843f2406180a2 0x13d41df88f3047e 0x186030881a811b) (w 0x11b429f8193011a 0x4003805b0a42 0x44c07f84b904aa 0x18202dc0790056))) (q (q (w 0x1e40158113034a 0xae000805b0692 0x2dc05181890035 0x6a02dc01f12a2) (w 0x254405b805b0a26 0x95402b813480b7 0x158c27e877109fa 0xac25c8001000e)) (q (w 0x1e1c0f5882480c3 0x10640b5828880f3 0x180c138842f1302 0x12a425181e907aa) (w 0xfc41db804f150a 0x1724098877f058e 0x95400381eb0efa 0x18ec1a483090972)))) (q (q (q (w 0x4030802b00f2 0x1cc19c88da8127 0x1c1430183b906ae 0x177c4b384a904a2) (w 0x2c628d877101d2 0xd5c32782a70301 0x259c12886031136 0x2c43b880e90bbe)) (q (w 0x24c25c82550c76 0xac03c800700c2 0x1a940ea402b8002 0x191452a856d1982) (w 0x23441a881bf02e2 0x1cea030c5c9123a 0x5541bc80a5139a 0x12e406e833f1a76))) (q (q (w 0x21f2049c01f092a 0x1d9404988f300c2 0x1c445807f1162 0x401584f30292) (w 0xa0c29c870680c3 0x15c32a822d052a 0xe044b281150682 0x12e40308d43074e)) (q (w 0x13d40158001000e 0x25042c1405789f6 0xe145778cad02c6 0xb8c25580910c5e) (w 0x350c27d84f51966 0x2944e6800880c3 0x1d440aa8d3b092a 0x350203fc01f034a))))) (q (q (q (q (w 0x1e540e0866b03f2 0x24627d84f5172a 0x674039804b0d41 0x2442368b69081a) (w 0x38c19f84a1145a 0x186659808d00c2 0x12e402b8825103e 0x5240158001000e)) (q (w 0x32e41c9807080af 0x1c61bd837f123a 0x24c289838b0035 0xdc1bc895100e2) (w 0x12e444587651162 0x6cc18481491966 0xe9c31d84d080e3 0x2372038c4b900e2))) (q (q (w 0x2474255870503f2 0x192c0dd8418811b 0x18ec29d851b0c9a 0x1d445a78b1c8123) (w 0x144c285801b0127 0x24203fc1a500fe 0x1fc51684770772 0x23406e833f06f2)) (q (w 0x350c31d83090972 0x1c440f8149104a 0xac000800700ae 0x317c0b18cc480af) (w 0x5ba038cd430702 0xfc43be407f8276 0x32b411481bf0efe 0x12e41c081150682)))) (q (q (q (w 0x13f43c084f5000e 0x158c27e878100c2 0x401580070972 0xe9c038406180ae) (w 0x259c0c684a880e3 0x1dc431d80e90bbe 0x207c659830900e2 0x184184807900e2)) (q (w 0xac65980070972 0x1d5a015c0570002 0xedc516805780b6 0x6fc42788af032e) (w 0xc041818c7d06a2 0xf32030c02b0002 0x1dc23b8aef1a06 0x52402d87570336))) (q (q (w 0x181403bc85310b2 0x1c01584f300c2 0x24fc3ab40618002 0x216403b805b0c96) (w 0x1de0158001000e 0x2dc0518b5f0035 0x1dc1e98757034e 0x374015800112a2)) (q (w 0x1ffc40a84f300c2 0x69c02c40618056 0xe04290845a80ef 0x236c236817a80f3) (w 0x24741ac809f05be 0x2465578762811b 0x46c06484bf00b2 0x15240754059834a))))))))) (q (q (q (q (q (q (q (q (w 0x28e00f83ab0b92 0x12e40a2895100b1 0xe04171831d0702 0x23403c87950d22) (w 0x13d427d8843110e 0x301417e834080b3 0x1d8a02cc4b900b2 0x1e60c9819b01da)) (q (w 0x166406888f00b2 0x2361bc81a50561 0x246046805b0121 0xe72058c01f07fd) (w 0x195205bc88705be 0x2da05fc5210bb2 0x220c05f87950122 0x164447808d0162))) (q (q (w 0x191202cc843110e 0x1e402c408d8c36 0x11dc0a1876280b3 0x26fc3b1409188d6) (w 0x1640788856816f 0x151c0bf812a80b3 0x2fd205fc91d101a 0x3dc25f80bf164e)) (q (w 0x2fe06e848b06b6 0x1e1424584d50962 0x18fc00440d590ae 0x352071c48b01ee) (w 0x164279878509fa 0x9bc17a832680b3 0x20b206ac01f142e 0x1df2075c22b03ca)))) (q (q (q (w 0x14bc2bf40ed8206 0x44e3d0887a81ff 0x2c9c08ecc671019 0x21ec245888f01fe) (w 0x38c44183b70f42 0x302c3428a0b095e 0x13cc25c88570916 0x1254004413180b2)) (q (w 0x4fc09341358e06 0x4fe0d280dd0972 0x5c4027837703d1 0x21ec1f885c9058e) (w 0x37424c81a5027e 0x13f43c2805909e6 0xedc4ce413f8262 0xfc42e482c7037e))) (q (q (w 0x4c402c88f310f6 0x24fa09fc883027e 0x221c02d8763022a 0x223c27e87851086) (w 0x4fc08e80590262 0x35202cc059111e 0x184419182470416 0x476042812e822b)) (q (w 0x251202cc05910e1 0x164411412f85a2 0x4c600f826e80b3 0x172a09fc01f06dd) (w 0x7c3aa4143803e 0x53600f872a828b 0x2f2a0b4c01f142d 0x7c50d416b803e))))) (q (q (q (q (w 0x5be00f8d3a82db 0x5a0a8c01f02a1 0x7c25b4017803e 0x5ee00f870082ef) (w 0x9e20c1c01f05f1 0x7c1244189803e 0x7e00f820c8317 0x38a00bc0170011)) (q (w 0x12fa071c7171416 0x41c1da418d81ee 0x122c61480e2833b 0x5a071c4b91816) (w 0x302c31f80eb033a 0x32da00bc48b0972 0x39617180df01ca 0x1e141ad8d1b111d))) (q (q (w 0x44a075c8711046 0x12bc1db80bf01fe 0x1e14411843f0d0a 0x2ff425c8c0b0916) (w 0x18a424584b91816 0x3ac40682850ce6 0x110c1ea40bf9106 0x76c12785670106)) (q (w 0x4541c7816905b2 0x215a089c5c906d2 0x2fc41180590342 0x117407140bf8f0a) (w 0x19cc00b8bb70822 0x1640d0885709aa 0x2fc31287851046 0x301200bc0eb101a)))) (q (q (q (w 0x12fa05fc19906b6 0x38e095812701e6 0x3ae24b84930305 0x1e44a880910a81) (w 0x1e600b882300b2 0x2032048cc67111d 0x1d8c00b809100b6 0x208c03c80590366)) (q (w 0x21c2048c8711106 0xd04447407980f2 0x1441f8880d037e 0x69404884b910f6) (w 0x5c07888571046 0x1e402c834c8123 0x5c07888570122 0x7dc0348236802f))) (q (q (w 0x1a62a18a9280b3 0x1e649484611741 0x5ba048c59b1751 0x169420240f389da) (w 0x259410386bd0e42 0xc4441858707b2 0xedc1eb854d06d2 0x23c235848d096a)) (q (w 0x27b403b82b3055e 0x3cc1338297025e 0xb740b7811d010a 0xc4c28f893f0ec6) (w 0x40c28888c3022e 0x2fc3c281a5036e 0x223c411801710ca 0x97c0f483f0811f)))))) (q (q (q (q (q (w 0x14440b784950052 0x28ec0d281030246 0x1e140478c131106 0x208c432851f017e) (w 0x23e00b81b7111e 0x84c19484c50431 0x14c2079c6270756 0x107c447411781ee)) (q (w 0x2bcc07b8c40823b 0x266c2af86150262 0x21ec2e48115048e 0x2244522858f08fe) (w 0x8440f886111752 0x4741bc83230416 0x27442b80f31106 0x5c432888f0a3e))) (q (q (w 0xea208ac08f101a 0x47608181a5138a 0x3444543851d0f1d 0x334a097c35b0332) (w 0x210c0974183843a 0x5c432888f110e 0x130208ac823022a 0x1e61ec8079166a)) (q (w 0x542040c08119dd 0x1d8c3c281030a22 0x45449f808f101a 0x219444788230a3e) (w 0x27442b412f802e 0x4bc00b81b6833b 0x6861c78504825f 0x6840d3c51102dd)))) (q (q (q (w 0x215c08189c50102 0x4bc44183e1129e 0x147c49f87631162 0x2194047880d111e) (w 0x4543c28823002e 0x634095401790e2 0xbfc0f78302811f 0x4be23e801a822b)) (q (w 0x344a0c6c1f11421 0xac3bb41b782c6 0xac42c41bb802e 0xa2437a41d5802e) (w 0x2c3bc41db8a46 0x7963018caa83c3 0x5c42680011095 0x21cc015886683d3))) (q (q (w 0x21420f7c01710b2 0x1bda0fec0170056 0x34445438b41168e 0x584103c199040b) (w 0x55c5fd416186b6 0x8ac28c415786b2 0x8662868446841b 0x87617283570601)) (q (w 0x6de1c081b712c9 0x1eb446d8b4108e1 0x7c428b8ae88447 0x8a61c089650686) (w 0xfc2115c16915bd 0xd440464231837e 0x2e605c88608473 0x176c0fb879d066d))))) (q (q (q (q (w 0x3184327423f8b32 0x21aa0fbc5db03ee 0x9f400b424981e6 0x1564148864484a7) (w 0x6fc31b894906a2 0x91c1f881311032 0x189440184810b92 0x9242c785490992)) (q (w 0x245a123c86b04a6 0x58c171800701ca 0x643ad40e58702 0xcfc4a88077094e) (w 0x1bc3c4816310da 0xefc2048c3b019e 0x1dec1ec80f103d2 0xeac1c080e50452))) (q (q (w 0x2c4401824710e6 0x21a440c801710d6 0xa4405140198992 0x1dec0f880f1035e) (w 0x15241b880e512ca 0x1894278880310e6 0x206400c84c910d6 0x1de25c81948033)) (q (w 0x62047c08f024d 0x3cc40040a388a2 0x33e21481288163 0x1d3c0d7c1a9024d) (w 0x133428b893f0453 0x122c31f8117019e 0x28c058862509aa 0x3cc00b80770ad2)))) (q (q (q (w 0x2c6005801680ef 0x33e171823105fd 0xd6c3c380f110cd 0x2c403b80cf048f) (w 0x1354245814e819f 0x24fc4338517029f 0xa6c0c386cb059a 0x3bc0cc893d13b6)) (q (w 0x2af417f8301039e 0x1dc44580a305c6 0x21f412385690932 0xc02067c0b1019e) (w 0x69a077c2ff0346 0x5c0f087590206 0x66c28b814f030f 0xa6415183a10caa))) (q (q (w 0x3bc1a981b7052e 0x55c4918163074e 0x15a405188a9017e 0x1dc1c082e30932) (w 0xeac32f41a3819e 0x33c1c081a3034f 0x1de03b85690146 0x45c2588bfd0431)) (q (w 0x135424586250c7e 0x1de0588077102e 0xfc413181e510b9 0xd0404f81bf036e) (w 0x197c0b181e908ce 0x1104196838102ae 0x15a405183ab0172 0x1dc000801700ee))))))) (q (q (q (q (q (q (w 0x33e00b85690146 0x5c06780f30329 0x15a405180770002 0x2c44334077802e) (w 0x33e28f8ac28147 0x2fc40c585f50021 0x15140df860d0c56 0x12fc26c88d10276)) (q (w 0xc06580d302f2 0x1c08d81a501f6 0x230c171807710be 0x25940f8838102c6) (w 0x2c428881030146 0x1eb436186690d5a 0x784077835106a6 0x3940ab88c302c6))) (q (q (w 0x218424c88170702 0x217c05182e3027a 0x4600b80770162 0x3743ac80851839) (w 0x58449e89b50592 0x1c08e87790332 0x440ca88610146 0x205c26480170162)) (q (w 0x10cc42c40118162 0x11e42cb80ce8147 0x28c00b8201032a 0x3282058c0770022) (w 0x4405140cb8b5e 0x165c37f40a380ee 0x80405180b1019f 0x5c134801700ee)))) (q (q (q (w 0x69426b80e28147 0x28c42581eb056e 0x4422084c90022 0x1ebc57586668023) (w 0xdec13986c702be 0x6644ed80df0746 0x222c00380f10f0e 0xd444282e316ea)) (q (w 0x20942ca8949123a 0x203c03b848b09aa 0x1d42051c8730022 0x12fc04280f7051a) (w 0x2c600884d500de 0xedc0d489c70809 0x34e26a89e3024a 0x8644248c650c89))) (q (q (w 0x2474607802106a2 0x34c06e8107022e 0x132c30783d9001e 0x34e24584d5099a) (w 0xb740d4844904b5 0x301c3a884af022e 0x14bc5a780950432 0x135405880d30a2e)) (q (w 0x4407887710916 0x6cc45840b18ff2 0x34e258812509e6 0x45c1eb80bd0231) (w 0x122c26a80d3020e 0xc25f84d90a9a 0x19a43568beb0192 0x1dfc09e87ad0d86))))) (q (q (q (q (w 0xf8c1a980f1001e 0x55c461816301de 0x1264171838101ca 0xe9c003848b09aa) (w 0x12e405180770162 0x37411440038022 0xe8c0b089b50592 0x3c43b78a9d0332)) (q (w 0x1c05883a70006 0x28c00884d50972 0x58c2ac80ee8007 0xb8c1c080e51186) (w 0x200c00884b90932 0xe05180031032 0xc00b80010021 0xdc2138a828147))) (q (q (w 0x1c3424285150c5a 0x151465a8b3d0cce 0x58c426833f0406 0xb8c1c080e501b6) (w 0x28c00c8003000e 0x200c00884b9074e 0x21cc05188190146 0x165c00b40038146)) (q (w 0x1dfc0788000806f 0x4403b80bf006e 0x6201bc003002e 0x12e400b80370b2e) (w 0x5c05a80030022 0x1dc618800300ee 0xc0ad8003002e 0x19ca001c01700ee)))) (q (q (q (w 0x135404781c302fe 0xc00b80770002 0x1e6c12240018022 0x104c4af82111226) (w 0x694121884d0246 0x4200cc0110006 0x6201bc0030242 0x38c0b4803705b2)) (q (w 0x400181a50562 0x64c04b40198022 0xc314812b0252 0x2e6425f40378022) (w 0x1dec1ad80370ad6 0xc31480771032 0xde00c80010022 0x29bc1df811310d1))) (q (q (w 0x1dec426835b01d2 0x6401b84d51032 0xc31480770002 0x319c3bf40018022) (w 0xe000876f0ee2 0x463ff83ad1029 0x1ddc3ff80bf1029 0x2c141ad8ba48033)) (q (w 0xde0008007074e 0x207c3fc8d430501 0xc2ef821d006e 0x37408b810300a6) (w 0x1c09581290326 0x319c40a40378002 0x40fe802b0ffe 0x138c0b04077802e)))))) (q (q (q (q (q (w 0x3c4001808f8332 0x425c8007074e 0x3c5a7400380ee 0x10c41ec84cb077a) (w 0x7040e386c70dda 0x32b438a8235070a 0x207c3fc805903f6 0xdc0378003103a)) (q (w 0x12e403b84990916 0x90420440038002 0xf6403781930a7a 0x2edc09481270a2e) (w 0x18fc08b8625029e 0x2aa2001c0030916 0x640d581271736 0x4001802b0022))) (q (q (w 0x6bc3b24003802e 0x165448e821b01ba 0x203c41281ef0916 0xe00084b90006) (w 0x129c213826d02b9 0x1e3424282650362 0x1c3c659804b00e2 0x156416f86c3109a)) (q (w 0x3940fc8c5f06a6 0x25946a18c670702 0x206443682e302ae 0x12e4003880310e6) (w 0xfcc606400f8002 0x19a45f580c90012 0x12540f88c5f0f5a 0xb8c4b28d430702)))) (q (q (q (w 0x205442980110032 0xac0ea80770ffe 0x4007800309aa 0x23c2001c0170972) (w 0x5fc18a400f8206 0x2edc339849707ce 0x2ff4208801b0762 0x12ba00cc6290916)) (q (w 0x245c07680ff1546 0x4c00c80dd18fa 0x2ff45db800119f2 0x19cc28b86290916) (w 0x27140868796806f 0x301c00d40598626 0x127408b841100e3 0x18a42458bfd006e))) (q (q (w 0x6041e740378006 0x3743b885df043a 0x2d3c00c800f085e 0x207421181f703ae) (w 0xc4c12a80070762 0x18a400b80010972 0xdc00186730a2e 0x45c6038b4e801f)) (q (w 0x19cc01b800f093a 0x88a007c0030916 0x1c047401986b2 0x6cc02b40378002) (w 0x15e01b81bb00c2 0x954007802b102a 0x5c25c80030626 0x1c142258020801f))))) (q (q (q (q (w 0x191427985130043 0x204c2e483511906 0x23cc43483e3047e 0x40038cb900a6) (w 0x2ff402c4061802e 0x18a4208848b0846 0x6140ba839a80b3 0x8ac56f8bf30132)) (q (w 0x1d6c26782cb0c42 0x320403280630036 0x104400080bd1a46 0x1960d281250c52) (w 0x15940f885cd0455 0xb2c0218041046e 0x18743ad808710d2 0x125c0758c1b0c42))) (q (q (w 0x1bc000862910d6 0xa8203bc1a5024a 0x109402088690b4e 0x133c4b783d90f2e) (w 0x1044189801717fa 0x694092806f0c52 0xb6c2158868810f 0x1e5c021803d0082)) (q (w 0x1dc043861d0926 0x49402c884d00ca 0x40018313034a 0x116201ec00f1032) (w 0x10e2458673180e 0x19600082bf0135 0x1cc1ef8cff0815 0x13e40328ba511b6)))) (q (q (q (w 0x27c65c83b90c0a 0x3a42638be304a2 0x1dec1ad8043109a 0xc4c12a8007007a) (w 0x206400084b90006 0x8e45f9403d801e 0x21ac00980610602 0x2c9c31f8cfb0a2e)) (q (w 0x144c47988690ba6 0x425c831304aa 0x18a420880bd0036 0x188414f816a8027) (w 0x21a428980130c32 0x213405e88f30036 0x18a4208810312be 0x21aa009c00101ba))) (q (q (w 0xf7c20583f116f2 0xee427c88db0087 0x352442684c704a2 0x6fc5d2805300e6) (w 0x22dc032860910d2 0x1dec1ad8917117a 0x37404f8cb90026 0x1c0078819007a)) (q (w 0xc18982550002 0x158c056400f8972 0x158c128401390b2 0x1640f7403d90b2) (w 0x3c25c81a5024a 0x2ff403840598006 0xd6c00986290916 0x104443980590f0e)))))))) (q (q (q (q (q (w 0xc314800f104a 0xfe0d2803e8027 0xe741d1829b1749 0x4003811700a6) (w 0x37425c831304aa 0x6641ad803d06b6 0x4c06e803f0f0e 0xc007882510e6)) (q (w 0x95402b81ee801f 0x205425c80030626 0x5c00784d50056 0x5a4055816c8027) (w 0x174c2ea84590036 0xae4a8800102e2 0x6c1dc84830a51 0x13cc28984a9094a))) (q (q (w 0x1c1a889510056 0x21a425c831304aa 0xae000884d11e6 0xb2c01ec05b0eb5) (w 0xac02bc3a3007f 0x27c25c81ef160a 0x21aa02cc0011972 0xac11f806180a2)) (q (w 0x442688f310d2 0xde40a9402b802e 0x67c165839b002a 0x204c35f82e10d3e) (w 0x16401580650602 0x954003809f1972 0x425c81ef0626 0x560d28149002e)))) (q (q (q (w 0xc17e8bdd0079 0xae00988190002 0x21a201ec0570001 0xb2c4f0821500c2) (w 0x12c34f8073033e 0x400386c30d7e 0x12e41898255002e 0x12e0d28149109a)) (q (w 0x12c1be803f0735 0x7bc01e800100ca 0x7c4115403d8972 0xb1417f823305c2) (w 0xac01e82710382 0x426a8003002a 0x5600780131032 0x21a446d80730085))) (q (q (w 0xee45d281bf09f2 0x18241728cb9117a 0x131c032830504a2 0x1c1ad8be301d2) (w 0x142c010402b8002 0x8602984f30a26 0xc8c30d821702d5 0x144035403d864e)) (q (w 0x8401e838f02d6 0x47c4af88f310d2 0xac3bd801501ba 0x7bc0098819109a) (w 0x18a412a800f09aa 0x12e400080030626 0xe00080170b46 0x3e001828f002d))))) (q (q (q (q (w 0x14443ac80fb0979 0x4e00180170016 0x22c408183510246 0x19fc0f081f901de) (w 0x405f89651186 0xc00b82e30932 0x65424c800f0aee 0xc26480170006)) (q (w 0x234408a88ca802b 0x6b466680051292 0x2e400386710a3e 0x350c17180170006) (w 0xcf469b40058002 0xc1430582e70786 0x40e4823b0fca 0xd0411881408043))) (q (q (w 0x212c196800118ce 0xae00184410006 0x7340e483410881 0x13bc000884b0056) (w 0x540018017065a 0x121c22a89308057 0xe040d686551136 0x1428f815718ce)) (q (w 0xcb46a1802b0066 0x5426484ef0002 0x312002c0170006 0x17ec2fe87590026) (w 0x266c0138a2d0152 0x185c02483b718d2 0x2fc4641817d032e 0x144408185c90002)))) (q (q (w 0x69400289c50006 0x1d6425e81a0802b 0x41a8813f0436 0x9e0d280030992) (w 0x5461f80490049 0x6940138bf102fa 0x40c288800f138a 0x212c2e48001000a)) (w 0x7c0030992 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,434216),(1,1761333),(2,12214665269),(3,67),(4,9798992004),(5,14295179351),(6,127008962437172),(7,8449315908080848502837),(8,64079783703006348376178729),(9,64382236590912979580919824),(11,983093),(12,11601851317854077758171511490121417513545970745361),(13,14631420108),(14,125908443381812),(15,70124560519167615516966952),(16,31435797944142598968352796),(17,117110606323764),(19,57128497192267617818648629),(20,1026937822760738903),(22,31435023095305515913355282),(23,468400752277372933),(24,4685936917166730780727),(25,66527433515093),(27,4685950429613403840541),(28,122105418783585388707782694),(29,119860794851473),(42,8781690636508180676660),(45,118209782194321),(47,1416262035217472893586792406134290453312667689),(50,571992890830921775),(52,8375290240454929866793),(54,1026907036435193956),(60,7896102767842988638295),(62,1040449721154461736),(63,932349589020999837),(64,80274080735352),(65,9195003944),(66,9731907624),(68,2150175606465101724096830399414301),(69,1491011),(70,129757137567923),(72,463922444504473638),(73,64987400675171622220988432),(74,53332622417937),(78,712789),(87,7674764365205163180177),(89,702640713217089569),(91,648584323549347872),(93,117110270623796),(94,118761685901447),(97,7895909076772376453172),(101,38387195238944507204976695),(102,100609676443681),(103,6752080354657738432599),(106,135252212564140),(107,4685968447310448222249),(108,74357129228999522687541286),(115,1026906485068472348),(120,14430150813),(122,10000425012),(124,8117414157133615882292),(126,117107988783156),(127,1031446924644491461),(128,10537312308),(130,10000310324),(132,14295408692),(133,66497856856305024539598900),(135,314468810091766577252987641885),(136,117107988668468),(150,118757189099653),(151,119860794867857),(152,12483674284),(153,544991085953605639),(154,86321596088465),(155,118209782120500),(159,12685000861),(160,126458200227942),(161,12685000756),(162,1062970470016843933),(163,67103426606785558652010638),(166,138000991617076),(168,8523386654587685601425),(170,87970863521927),(172,436899197473005597),(178,118757793079429),(179,127008962355252),(180,12819292332),(183,990887586070429841),(185,4361171204643180596307672125546631),(187,12483698833),(189,1107994922022248500),(193,8523287575395078045831),(195,64685390446031678835228688),(196,138000387440692),(198,8781474434586323853351),(199,8117414136789093621828),(200,571990141984759834),(202,117659958976566),(206,14228062295),(208,7896030718497502929032),(211,69820151992636553837338664),(217,53332488495121),(218,81922609545268),(220,1044930230432989224),(222,544994935318478933),(230,125358687854692),(232,121509860581460),(233,10773132750418941878276),(235,4686017986908496977961),(236,95118829191208),(237,2109623164542644893751073099128850),(238,90718635196456),(239,125905154768936),(240,963887428715618332),(241,125905692565556),(243,125905155432500),(245,436895897461628957),(246,1026915284114505769),(250,468430988847120391),(255,8194407948684185913638484961394717),(256,126458199482470),(258,122408425186410817409777693),(259,122408425186410817410048029),(260,125352446599232),(261,100617059360808),(262,1040457422635458773),(263,127005338173480),(264,100616522227752),(265,127005875298344),(268,14832804046),(269,436884902009708561),(271,589330793846625478553500041268),(272,544994385696464934),(274,1035927981061619753),(275,70126183859667699789512744),(286,292768063861006357),(293,257522661737861847470404304962),(294,8117490733720443977873),(295,1044931881580167208),(298,7181353014),(300,8523413693776159121509),(306,50583239294995),(309,534855081420106551980911419433),(321,33551455035463848864268334),(328,127008962748628),(334,972895177793478742),(342,7822239228153448603702),(347,117661972529180),(355,129757876101316),(361,11879702568),(366,11879456808),(373,30239120072723),(375,12282388532),(376,12550823988),(377,11007057972),(387,954848890963370077),(389,103366039601204),(390,97867541938228),(391,846774597487591476),(392,103365100077108),(396,657599221734514775),(401,12752183462),(402,74355948493304299130757207),(405,135252682399796),(406,14363033726),(408,35738289020960),(410,117661972430864),(418,2251609940123412383380589655678985),(419,56823350899569048402034740),(432,44130662833801567939444756),(433,11073994836),(435,126457864577158),(436,15638241320),(437,842263300809064500),(438,12685107252),(441,100616924201000),(442,12684861492),(456,75564800170115931035959332),(463,31435871794158843229233184),(466,720657314038710312),(467,69826169716801),(469,15638257704),(482,124807187431476),(488,1031442526463107124),(489,436884902143926289),(504,15504023716),(507,17614096554156082120668584883545014301),(515,20937491109218588311316098979652452384),(522,14497128581),(523,963886876610854976),(526,103363018915880),(528,262472305979671133941301526556),(534,138001326964788),(538,172883715272945590596384958716261238841399),(542,8707854098075304845406),(544,14363033664),(550,572010484829118496),(552,786519),(559,131406136795343),(570,436895898266763281),(579,4095636594410358423596),(580,963852242866847796),(583,4464575972337149878289),(598,1062975419294580776),(605,117110606282804),(609,103366039478324),(612,1753184),(613,122060287959238),(623,8597155632980245651604),(625,292758717542432797),(626,16845537332),(628,135252212342836),(629,968374534258720808),(641,2555846084784015570761246197710914),(644,9076838541687330865192),(647,16624648652236997357780996),(657,98531291680774055686422596),(658,7896161326732369379369),(661,311992929939422362203222278210),(677,9224480048822248685746),(683,118211795853364),(689,954848891366023261),(696,11007139892),(699,117662039392377),(702,17282053276055325211179734345282011140),(732,31435797989182994966487072),(734,103366375276596),(735,135252212351028),(737,118211795779636),(738,97868145918004),(752,137454994292924),(753,135252212572212),(754,124807187562548),(757,124805576818740),(759,118208037281844),(796,564567156693471044645457993780),(797,69825498677327),(799,1040450275608510599),(811,118209782268051),(814,1769950938648330244),(815,70126220505421030774784055),(818,1751958533056086060),(819,1823994134176776196),(827,9113736533434378256436),(831,4685909879623900274705),(833,468429892758446116),(835,3186967),(839,81922072674356),(850,14228693133),(853,418870503634346005),(857,125358688600164),(860,118207835955252),(870,126451958202455),(882,120960709206068),(889,3285319),(891,14942340130748496445506),(892,4464575975085928947734),(898,3911124121526621863942),(900,118209782267956),(915,21103644581454906052675932435790618668),(918,12282208308),(919,7674624745370176069774),(923,14295474228),(934,10537295924),(944,990909030104334388),(950,117110606028852),(964,468429892288651341),(967,172881056634397473912851360449038502928413),(968,172881056634407381060016889311419118747680),(975,135800693096500),(978,454914145603887140),(984,6973441270345563037725),(987,11946663988),(1021,129757876101284),(1040,572024230267854903),(1044,1004424227167240348),(1046,119860593524856),(1092,824256599484776550),(1101,69825297276990),(1112,10804756496),(1119,572024229194113079),(1122,104464141992078),(1123,81919253839900),(1132,81921670021172),(1155,69825498669118),(1161,118209782366374),(1169,571992890495352870),(1179,572008834085085206),(1183,53332622712849),(1190,55531511914578),(1192,14698602653),(1197,999899184512630926),(1198,3984965149814021595204),(1200,3837377660034230853670),(1201,125352781979717),(1204,69822679752751),(1208,125350030385216),(1212,55531511914516),(1217,1026920776303419446),(1219,97311141642272),(1226,60480052568151),(1229,127558718603428),(1238,436900846605959197),(1244,981901280825409620),(1247,53332622442513),(1250,117110270566547),(1261,436884902144081949),(1264,454892702644117512),(1270,936844940499099784),(1271,1108004270018969747),(1279,314470321470415540720478142508),(1290,127005875388591),(1302,468427692124217361),(1307,69825901322327),(1315,129757137567867),(1324,125352782274665),(1325,1026920778719633462),(1331,125352446451797),(1336,121509860581440),(1346,53332421550148),(1347,572010485097168925),(1348,572010485097603104),(1349,121502545199136),(1351,32038784983802034472189980),(1354,972895730703843448),(1364,86321663098964),(1365,69825296998447),(1369,4021795574921199894572),(1375,2287643990610569142309),(1380,4058752127205888040982),(1390,468429892825489444),(1392,490934144717955118),(1395,69825297129531),(1398,103908211408928),(1401,108312969494662),(1402,468427692124020744),(1405,69826370822199),(1410,571992889958408224),(1415,932341890627543180),(1417,127008023109777),(1425,53332018831392),(1426,122105418783585388170838045),(1431,121509860581496),(1432,129757137567931),(1433,468430992873914404),(1435,8412688192243149996164),(1440,122408425186410819356295234),(1452,3837386668332997222436),(1453,7564011834922329342092),(1460,468427692862636064),(1461,35187996393500),(1465,3837386691975785865248),(1469,572013783833829438),(1471,13429698115552707969092),(1475,436900846606229533),(1491,990912328840544404),(1514,103908144218140),(1518,468410098126192657),(1525,10256777048639016419346),(1528,1126029663510429853),(1531,571992890495352854),(1533,571992890830938160),(1534,1108004270019068111),(1545,38387195238940657437827113),(1552,752158319288500311),(1561,66526292647977),(1575,75323526479940),(1584,554003234286264358),(1590,14905446628856040898589),(1592,572017632325853246),(1601,129757070459037),(1606,1918587497101152796676),(1616,572008833883758630),(1618,9076870068535266394247),(1621,55531042127892),(1631,38387232159450402621153321),(1635,512560070679870683213390626860),(1646,10773132750418941878293),(1651,38387232159441056772317225),(1652,86321596080264),(1662,3837377666631099293704),(1664,3837377684775725506565),(1672,53331481591837),(1677,4685909879624235933725)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743594 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x3c3bc8037102d 0x3e00184c910c2 0x1d640c380130341 0x27140d2802717ba) (w 0xc0f08001000a 0x4e0018817002e 0x205c0018861006d 0x3c0e681c90026)) (q (w 0x132442580170002 0x3e00188670006 0x2c141a984750031 0x1c0cd821b1512) (w 0x4e00184c90002 0x4c19a84d70539 0xc24c832d10c2 0x126415b8017082e))) (q (q (w 0x1102009c003001e 0x1264264801303d6 0x4c2007c003001e 0x11ec397816900fe) (w 0x2c0074013814e 0x22429e4015802e 0x66403284e3089a 0x2b9c429800706b6)) (q (w 0x400184c90a3e 0x3c019801510b2 0x10f442c4019802e 0x5c0078033002a) (w 0xc62012c5c9000a 0x684462807b0272 0xddc09f8169014a 0x1400b800f0006)))) (q (q (q (w 0xb540c64027834a 0x214400985e90122 0x9c012829103a2 0x135c49f833502ca) (w 0xadc0d280050a3e 0x216426480010032 0x3c01980150006 0x28dc4ff4013802e)) (q (w 0x1ec0c14025932a 0x940a081511552 0xc00384f315ba 0x3c019801510b2) (w 0x40e48005002e 0x31c45bd8344804b 0xe641ca89e112c2 0xcd41ac80250a7a))) (q (q (w 0x213c49f802100f2 0x6415b81a50026 0xc264851f15ce 0x216400080050626) (w 0x3c019801510a6 0xc20b4005802e 0x168c00b8015000a 0x266a000c001002e)) (q (w 0x40ef83690bd6 0x1dbc135877e8007 0x3e636878e800b 0x2c141d38a87040e) (w 0x140cc854108e6 0x3c426a84b9000e 0x1b9410c844b09e6 0x190418740058002))))) (q (q (q (q (w 0x141b18bfd0c2a 0x122c26a81090932 0x1600086e50432 0x6a405380af12b5) (w 0x28b43a8847b01fe 0x83400185a3000a 0x141c07885570212 0x170c1db86e50432)) (q (w 0x1e7c5fe40058002 0x122c26a810903be 0x9ac43540138002 0x1440c880310e6) (w 0x4c28384d5041a 0x1600086e50432 0x18fc1f689ef0011 0x4dc00240138c4a))) (q (q (w 0x17fa002c0010212 0xd4418784df130e 0xd9c68d80010702 0x122c0cc8a95017a) (w 0x2ff422f86151046 0x17243c2888f101a 0x4c07885570212 0x122c1e886e50432)) (q (w 0x18a4438800109aa 0x1b9410c800517fa 0x1600084d50916 0x1a24162802f0cb9) (w 0xba4068811b00be 0x176c491832107ca 0x35c2ec81fb19ce 0x4e1c085a3000e)))) (q (q (q (w 0x4002800b0039 0x41ba8bf0802b 0x40848002802f 0x179c6528af28007) (w 0x5140d280f90c1e 0x400b851106ea 0x860cc8a8a8033 0x13dc1ae8355198d)) (q (w 0xe74416813109fe 0x191431a86370a7a 0x1e140cc80210f62 0xfc416383cb0032) (w 0x220c2d3854902ce 0xe042e4851f000e 0x40018c13110e 0xde461083228033))) (q (q (w 0x34441859b13b6 0x1e141a880010a3e 0x64406872d0046 0x219444780010006) (w 0x1400a88230992 0x16000801c8007 0x431481090b7d 0x56169801e801b)) (q (w 0xb4c00f80f50011 0x17ac0a1836d009a 0x17244cd84ad0bca 0x66000836903be) (w 0x760048083044d 0x214200fc59916b1 0x9642c88530026 0xc3a013c3a70025)))))) (q (q (q (q (q (w 0xae0808375011a 0xbe0cc82071649 0x5bc126803b13d9 0x41ba81010352) (w 0x13cc0158562806f 0x6a015c0010006 0x159428986a5161e 0xc3c0bb861f011a)) (q (w 0xdd464181ab06d6 0x42e480030202 0xfe403485648077 0x113c2038a85076e) (w 0x1e1c0cc8b870a82 0x222c2e4802b0076 0xae24787650b46 0x3a01dcb310261))) (q (q (w 0x81c6888a87160a 0x9c015403d8332 0xc2e487fb004a 0x2214017877e8057) (w 0x1fec2b8802b10fe 0x1d92015c0010b92 0x1edc170892319d2 0x99201fc0010202)) (q (w 0x7d403a866705d6 0x1bc01f80270ac6 0x88411a82cb0072 0x168c01281fb003e) (w 0x17bc0808134803f 0x19fc017875f0efe 0x400f887f110a 0x179c0a1803a803f)))) (q (q (q (w 0x78c00f829100aa 0x22c2e4802b037e 0xf200fc0010006 0x15c4403876f03ae) (w 0x1724404808b0ff6 0x1d3409a40258002 0xf2015c0010202 0xac3b782ad0c76)) (q (w 0x940df8bdd0e9e 0x7c404880f0b46 0x55200fc08b0006 0x13cc0d987630356) (w 0x1d340f3808d0012 0x4042b883750f6e 0xba012c0010b92 0x943c2888f110e))) (q (q (w 0x64045801f101a 0xb1c352817c803f 0x4042e4829106ea 0x4c017885f0ef2) (w 0x219c33f87590352 0x7c432880110c2 0x400c808b0006 0xdb400a801c803f)) (q (w 0x266c2f282f30286 0x77c00186770a12 0x139200ac00106d2 0x2f543b886450202) (w 0x20542e484f309fa 0x24a00ec0010006 0xde41db81a5145a 0xc6c2b28a710a26))))) (q (q (q (q (w 0xb8430f808d03f6 0x17243fd830f103a 0x43b8810117aa 0x1c1403a850e804b) (w 0x40fd81f5046a 0xa4421685e08057 0x6fc015881d043e 0x2f543b88101004a)) (q (w 0x207c00188150b92 0x9600087f9003a 0x181463086490635 0x41407a83608057) (w 0x128a01cc00101ba 0x20a401dc3b701b2 0x187c0468565088a 0x4001830f0c2a))) (q (q (w 0xaec03d8224807b 0x1d440bb80a513da 0xde40c985d708d6 0x26b4327853b012a) (w 0x20740fd802b1942 0xec2b2402b8b46 0x145c00085eb0f3e 0xf40a1836d0056)) (q (w 0x17243fd881d03f6 0x7431d80390292 0xc40a881f0b46 0x100429d402b8002) (w 0x2b2419086f90c9a 0xbac32e86890236 0x7d411a870500ea 0xee31d85a303f6)))) (q (q (q (w 0x179c0a181890bc1 0xec40e821f0522 0x9401c802b037e 0x207c2d1801d0c76) (w 0x543fc85c9102a 0x40458003104a 0x12a407081da803b 0x7c00e8816804b)) (q (w 0x1b3200ec01f1046 0x169c1c08cbf0cbe 0x149460985a30d9a 0x216200fc4b90006) (w 0xc00a801f1866 0xc0ce401f803a 0x205200fc01f003a 0x74015c003013a))) (q (q (w 0xc426801d803e 0xe6000830c803f 0xc4201dc0010615 0x407a403d8002) (w 0x10e00080fc807f 0x442024c0010209 0x40e9404b8002 0x14600082ee809b)) (q (w 0x78a029c00105e1 0x41ba40578002 0x17e00088c680b3 0x16f2030c00111b1) (w 0x42df40658002 0x1ae00085c280d3 0x50a038c0010b89 0x42f740738002))))))) (q (q (q (q (q (q (w 0x1de000834680eb 0x2a3a03cc0010c71 0x4261407b8002 0x20e00086b880ff) (w 0x178a043c0010dc9 0x464640898002 0x23e000814c811b 0x2daa048c0010e59)) (q (w 0x42b840938002 0x25e000874c812b 0x12ea04cc0010d1d 0x43b0409b8002) (w 0x28e000876c813f 0x5ea052c0010e11 0x405d40a98002 0x2b600080c28157))) (q (q (w 0x1cda057c0010911 0x40da40b18002 0x2e60008100816b 0xb205dc0010211) (w 0x41e2402d8002 0x2fe000842c817b 0x332061c00103b9 0x40ec40c98002)) (q (w 0x1560008054819b 0x1072011c0010045 0x427440d18002 0x35e000837281a7) (w 0x337206cc0010371 0x418740db8002 0x38600084ea81bf 0xcaa071c0010215)))) (q (q (q (w 0x4c43840018002 0x7400f809d10da 0x5600e8819002a 0x5600a801d10e5) (w 0x179c3288073148d 0x172402a82910bae 0x206443983810006 0x5400e886b0992)) (q (w 0x18b426d8652802b 0x5400e8802803f 0x7601f8008802b 0x1cc032805701a9) (w 0x5402ac6290112 0x30423d812e80af 0x15e02b80048183 0x147c22681590f21))) (q (q (w 0x1ddc58284e3109a 0x214c02b80c90122 0x216400a80030032 0x15c04e80070006) (w 0x15400240038056 0x276a001c0150006 0x2cda002c20703fe 0x2ec03584d5082a)) (q (w 0x26e2003c0030916 0x1644a881d1049a 0x2c4c017877700be 0x22c01388510022) (w 0xe92008c7ff10a6 0x1d405c81a50186 0x6640024015812a 0x543bb40058702))))) (q (q (q (q (w 0x214c3ff8011000a 0x215a008c08b000e 0x1de2008c011000e 0x212c43080050162) (w 0x4604580111002 0x4440a8007102d 0x16428880788023 0x1c42d40198006)) (q (w 0x22008c011109a 0x2d2015c0a300fe 0x144034806502e6 0xaf43ab81a90c52) (w 0xe741a883a107a6 0x41bc816901ae 0xbe00686290192 0xe602580c30071))) (q (q (w 0x2b82017c02f0021 0xdf459985550776 0x15141ce839f0746 0x1a4313885f0b22) (w 0x6fc05d885d0192 0xc01183510156 0x844039802a8097 0x35c0b483230416)) (q (w 0x12c432402b80a2 0xbe008802f1096 0xe4004804300d1 0xe6314805101c2) (w 0xbc426800d10b5 0x3440b402f8022 0x36008802f102a 0x1ec008c28315f5)))) (q (q (q (w 0x14d40c78652805f 0x14dc016404389e6 0x25344bc84851136 0xc002877c805b) (w 0x25a4125802e8097 0xe741988b2316d2 0x141c089070742 0x14d444d402f877e)) (q (w 0x48c06e89791956 0xbc0c980b3010a 0xe9c1c080150096 0x128a025c00d0116) (w 0x1bdc394898316fe 0x2e1c2a085210f12 0xab43b78199150e 0x12640258805002a))) (q (q (w 0xc006808b074e 0x2c4c5ad801a8097 0x2e402c895100da 0x22c43be875d10ea) (w 0x8bc5fd401b8006 0x10c650840d06a2 0xb41c085350a72 0xe0400d83bf005e)) (q (w 0x9c04580050cfe 0x6e025800d074e 0x14bc05389ed12b5 0x4d43a7402d88f6) (w 0x1d405c8983145a 0x1e3a017c0030ede 0x1504290878907ee 0x2a1c2718b87160a)))))) (q (q (q (q (q (w 0x201401784fd0332 0xe9c045804b0036 0x39a00dc003001a 0x6c0028003002a) (w 0x6c2d1808b074e 0x6e001801b14b6 0x1dc05f81bf0721 0xbe05c8059012a)) (q (w 0x32ac30184351135 0xe04280801f0d56 0x2fac34386a88087 0x182c242827f01b6) (w 0x128c254895d0d06 0x543bd404b877e 0x21a42ce804b0086 0x12e001838110da))) (q (q (w 0x1c4c3c486f30a45 0x208422b85270842 0x13cc00f818f117e 0x23200fc3bf0702) (w 0x72c5fb831b0266 0x128c25487a50c16 0x167c3bd8059003e 0x21a44368381077e)) (q (w 0x2afc11e401f8006 0x128c25487a50c16 0x4c1df801f0086 0x200c43683810096) (w 0x34045801b10d2 0x13ec2dc40138006 0x7e13a807a8037 0x48c3b1806f15e9)))) (q (q (q (w 0x1d405c81a5026a 0x10e001887b077e 0x48c05080450039 0x6a404280c5018e) (w 0x6cc235876305ba 0x10c3c284fd0a82 0x1d405c81348087 0x6640cd87850ec6)) (q (w 0x2cbc01b40438086 0xb403a808112a2 0x6a4016c0750102 0xde406867f0ec6) (w 0x25740e28d111565 0x148427e83bf0f4a 0xdc3c284fd0a7a 0x20341c0808b120e))) (q (q (w 0xde001804310f6 0x64c0cc802d0f09 0x10c33f8763006e 0x964004402d901a) (w 0x16404b80d1017a 0x164c44180b90b42 0x7201bc00310f6 0x6a412781230186)) (q (w 0x1d8c16e808500fa 0x220c01b83070366 0xb42c785a10b26 0x34001887b0932) (w 0xba009c01310e2 0xc40d820912e2 0x76009800d1046 0x1994102814b0321))))) (q (q (q (q (w 0x13414b86a90d5e 0xd413f835100e6 0x1a0c4ae807712f2 0x207c40d820912e2) (w 0xc40c877109fa 0x94116857c805b 0x153c3938789081a 0x253431d827f0396)) (q (w 0x167c4b881bd0f4a 0x743b884fd005a 0x207c3fc881b0116 0x3400988231032) (w 0x2aac00f40138006 0xe841ce8ae7170e 0x18a4028832706f2 0x334098401d8192))) (q (q (w 0xfc041803d0696 0x22403980d10012 0x7e31480e10002 0x98408f8491028d) (w 0x7b426584d300ce 0x12405480650012 0x294069806900e6 0x9600186290112)) (q (w 0x24400e802d8a2e 0x341898255003e 0x14b4060401d8026 0x7b403180670516) (w 0x34c03f80650012 0xd443ad805b004a 0xe841ce82bd0596 0x40528379003e)))) (q (q (q (w 0xc064862900a2 0x24a00ec013003a 0x226c4a640258292 0xb400184fd1036) (w 0xde400f80250ee2 0x206431483130002 0x6009800d003a 0x16404b80d10749)) (q (w 0x1de2009c1a50172 0x20ac0098005800a 0x32aa009c85b10c2 0x180402e8d01011a) (w 0x194c44d89371942 0x4c42e859f0702 0x524432800d102e 0x4200ec0030002))) (q (q (w 0xcc400d807b004e 0x2184415839d160a 0x21742cf8381120e 0xefc62740118006) (w 0x4429b84d7024a 0x21742cf801d0a42 0x4c33f87590352 0x3442d88170932)) (q (w 0x405c814910ca 0x218441580050006 0x16000885b102e 0x84403980af0075) (w 0x35c0b483230416 0x2d04007401180a2 0x2443bc80ad0a42 0x442cf8b050036)))))))) (q (q (q (q (q (w 0x2a24430885d1056 0x2004001885b0192 0x440b8865000a 0xc44114001801a) (w 0x16000851f0016 0x12e422083810195 0x14006c0010a3e 0x4c4029809a800b)) (q (w 0xeac10780d900e6 0x3c01480b6801f 0x1e1441188830332 0x1428f80b10016) (w 0x69a007c0030002 0x12e422088510702 0x274002800f0002 0x33c0ca40058002))) (q (q (w 0x189c194400f8972 0x14400782010426 0x2032007c4b9032a 0x27400788570056) (w 0x7b2002c0050002 0x5c06f80e30ba2 0x144400c86190c42 0x37a007c00300b2)) (q (w 0x27c2aa8621037e 0x63c32283b70b82 0x3a008c62b0c02 0x2bb4008400f834a) (w 0x22fc0cc85a10702 0x147c00787850042 0x2c04e806110f6 0xc92007c0030002)))) (q (q (q (w 0x2e9c30980c1056a 0x190416a8051013e 0x1cc43d89bf0ec6 0x46001800b0046) (w 0x1040088a151105 0x1cc0f6804f008e 0x32401180ab00e2 0x184007880d00a2)) (q (w 0x1428f800b1046 0x3e0018001013a 0x494243806f19f9 0x7cc26084d707b6) (w 0xe046508c711136 0x2440d28195001a 0x12e43598ae70b3e 0x3c40a8857000a))) (q (q (w 0xc000851f013a 0x209c08782b700be 0x1404e881510a6 0x1600084b9001e) (w 0x600284510001 0x195c04782130a95 0x35c03f80090926 0xc028862901c2)) (q (w 0x261058072800b 0x36000800310f9 0x3e000800710cd 0x2c008c001111d) (w 0x258c542400f801e 0x2e1c00d8b730a56 0x5443987870332 0x1514045888b0b22))))) (q (q (q (q (w 0x3442c809d065a 0x223c0018001001e 0xe4433400d8002 0x24489400f8002) (w 0x144007832d000a 0x2c19640058002 0x3400080050972 0x2162002c001111e)) (q (w 0x1e0008867000e 0x158c0cc8b69080d 0x12644458873150a 0x258c01780010f0e) (w 0x22c43e800714b2 0x2162003c0030002 0x299a004c0010016 0x4400380090006))) (q (q (w 0x260008884800f 0x14400482131111 0x209400380050002 0x4b43b240058002) (w 0x21c59b84f30366 0xc000848b09aa 0x223c00088730aee 0x441280010132)) (q (w 0xba003c00110b2 0x443e859f12c6 0x260018005000e 0x2e1c0cc8d110a05) (w 0x211c44580090f0e 0xcc4128963150a 0x1c000887d0b3e 0x223c4398003000a)))) (w 0x2 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h15 h28 h36 h44 h58 h59 h62 h64 h75 h76 h79 h92 h100 h120 h122 h126 h128 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u126 (R u120 Z3292 120) 126) 128)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u112 := (R u128 (R u126 (R u120 Z3304 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2743594 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4055,(R u1 Z3 1),(R u1 Z3 1)⟩,Z954,(R u36 Z1825 36),(R u57 Z2923 57)⟩,⟨⟨(R u76 Z178 76),Z4149,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 Z1085 21),(R u57 Z2067 57),Z3412⟩,⟨(R u76 Z497 76),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2347,Z3670⟩,⟨(R u79 Z764 79),Z1560,Z2639,Z3955⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4074 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,Z984,(R u101 Z1892 101),(R u121 Z2944 121)⟩,⟨(R u79 Z331 79),(R u21 Z1141 21),Z2135,Z3471⟩,⟨(R u76 Z606 76),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2390,Z3800⟩,⟨(R (R Z800 u12 12) u15 15),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u36 Z2663 36),Z3995⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4094,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1022,(R u101 Z1933 101),(R u128 (R u126 Z3200 126) 128)⟩,⟨Z402,Z1188,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3519⟩,⟨Z654,(R u85 Z1475 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3871⟩,⟨Z894,(R u36 Z1727 36),Z2753,(R Z4016 u127 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4127,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1062 85),(R u101 Z1997 101),Z3321⟩,⟨Z466,Z1235,(R u37 Z2287 37),Z3604⟩,⟨(R Z694 u142 142),(R Z1522 u62 62),(R Z2589 u122 122),Z3913⟩,⟨Z925,(R u36 Z1773 36),(R Z2829 u56 56),(R Z4035 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4059,(R u1 Z9 1),(R u1 Z9 1)⟩,Z962,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u57 Z2927 57)⟩,⟨⟨Z247,(R Z4157 u124 124),Z247,Z247⟩,(R u85 Z1107 85),(R u57 Z2080 57),Z3424⟩,⟨(R u76 Z501 76),(R (R Z1336 u92 92) u122 122),Z2362,Z3743⟩,⟨(R u79 (R Z771 u75 75) 79),(R Z1574 u15 15),Z2644,Z3981⟩⟩,⟨⟨⟨Z35,Z4082,Z35,Z35⟩,Z989,(R u101 Z1898 101),(R u121 Z3041 121)⟩,⟨(R u79 Z344 79),(R Z1154 u151 151),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3488⟩,⟨(R (R u76 (R Z615 u75 75) 76) u92 92),(R (R Z1391 u75 75) u92 92),(R Z2406 u15 15),Z3816⟩,⟨(R u79 (R u76 Z808 76) 79),(R u37 (R u1 Z1672 1) 37),Z2677,(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4102 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1038,(R u101 Z1938 101),Z3226⟩,⟨Z406,Z1196,Z2201,Z3525⟩,⟨Z671,(R u85 Z1484 85),(R u121 Z2516 121),Z3899⟩,⟨Z898,Z1737,(R u126 (R u120 Z2790 120) 126),Z4020⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4133 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1068 85),Z2009,Z3326⟩,⟨Z478,(R u57 Z1248 57),(R u101 Z2304 101),Z3613⟩,⟨Z702,(R Z1526 u62 62),Z2594,Z3942⟩,⟨Z930,Z1785,(R u120 Z2842 120),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4065 u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,Z970,(R u37 Z1874 37),(R u121 Z2936 121)⟩,⟨Z287,(R u85 Z1111 85),(R u121 Z2102 121),Z3430⟩,⟨Z505,(R (R Z1340 u92 92) u122 122),(R u126 Z2374 126),Z3752⟩,⟨(R u79 (R Z776 u75 75) 79),(R (R Z1601 u96 96) u127 127),Z2649,Z3985⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4086 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1001,(R u37 Z1906 37),(R u57 Z3124 57)⟩,⟨(R Z375 u136 136),(R u85 Z1167 85),(R Z2166 u122 122),Z3496⟩,⟨(R (R Z639 u5 5) u15 15),(R u21 Z1452 21),(R (R Z2429 u112 112) u127 127),Z3822⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2710 21) 37),Z4003⟩⟩,⟨⟨⟨Z87,Z4117,Z87,Z87⟩,(R u21 Z1044 21),(R u37 Z1961 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z420 1),Z1214,(R Z2221 u75 75),Z3550⟩,⟨Z683,Z1500,Z2557,(R Z3903 u96 96)⟩,⟨Z903,Z1758,(R u126 (R u120 Z2794 120) 126),(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u36 Z148 36),(R (R Z4138 u112 112) u124 124),(R u36 Z148 36),(R u36 Z148 36)⟩,Z1076,Z2020,Z3352⟩,⟨(R Z483 u12 12),(R u121 Z1268 121),Z2325,Z3645⟩,⟨Z715,Z1543,Z2610,(R Z3946 u96 96)⟩,⟨Z936,Z1810,(R u128 (R u120 Z2890 120) 128),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4070 u96 96) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,Z980,(R u37 (R Z1888 u5 5) 37),(R u121 Z2940 121)⟩,⟨Z293,(R u21 Z1130 21),Z2117,Z3447⟩,⟨(R (R Z533 u12 12) u15 15),Z1358,Z2383,Z3765⟩,⟨Z793,Z1620,Z2656,Z3989⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4090,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1015 u28 28) u148 148),(R u37 Z1911 37),(R u121 Z3150 121)⟩,⟨Z391,(R u85 Z1171 85),Z2170,Z3503⟩,⟨(R u79 Z645 79),(R u21 Z1461 21),Z2450,Z3854⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1723 36),(R u101 (R u85 Z2736 85) 101),Z4008⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4123 u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1052 21),(R u101 Z1985 101),Z3317⟩,⟨(R u65 Z441 65),(R u120 Z1221 120),Z2276,Z3599⟩,⟨Z690,Z1511,(R (R Z2567 u58 58) u178 178),Z3908⟩,⟨Z920,Z1765,Z2823,Z4029⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4143,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u21 Z1080 21),(R Z2035 u56 56),Z3380⟩,⟨Z491,(R u121 Z1280 121),Z2336,Z3663⟩,⟨Z720,Z1553,(R (R Z2618 u59 59) u179 179),Z3951⟩,⟨Z944,(R u36 Z1819 36),(R u128 (R u120 Z2900 120) 128),(R Z4050 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4056 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,Z956,(R u36 Z1831 36),(R u57 Z2924 57)⟩,⟨⟨(R u76 Z181 76),(R Z4151 u124 124),(R u76 Z181 76),(R u76 Z181 76)⟩,(R Z1102 u150 150),(R u57 Z2070 57),Z3417⟩,⟨(R u76 Z498 76),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2353 u62 62),Z3690⟩,⟨(R u79 Z765 79),Z1562,Z2641,Z3956⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4076 u96 96) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,Z985,(R u101 Z1894 101),(R (R u121 Z2945 121) u122 122)⟩,⟨Z332,(R u21 Z1142 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3472⟩,⟨(R (R u76 (R Z612 u75 75) 76) u92 92),(R (R Z1388 u75 75) u92 92),Z2394,Z3810⟩,⟨(R (R Z802 u12 12) u15 15),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u36 Z2667 36),Z3996⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4097 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1027,(R u101 Z1934 101),(R u126 Z3204 126)⟩,⟨Z403,Z1190,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3521⟩,⟨(R u79 Z656 79),(R u85 Z1478 85),Z2488,Z3872⟩,⟨Z895,(R u36 Z1728 36),(R (R Z2774 u56 56) u62 62),Z4017⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4128,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1064 85),(R u101 Z1998 101),Z3322⟩,⟨Z469,(R u57 Z1239 57),(R u37 Z2290 37),Z3606⟩,⟨(R Z695 u142 142),(R Z1523 u62 62),(R Z2591 u122 122),(R Z3915 u124 124)⟩,⟨Z927,(R u36 Z1774 36),(R Z2830 u56 56),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4060,(R u1 Z10 1),(R u1 Z10 1)⟩,Z967,(R (R (R u36 Z1843 36) u44 44) u164 164),(R u57 Z2928 57)⟩,⟨⟨(R Z270 u5 5),(R Z4160 u127 127),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1108 85),(R u121 Z2093 121),Z3425⟩,⟨Z502,(R (R Z1337 u92 92) u122 122),(R u126 Z2365 126),Z3746⟩,⟨(R u79 (R Z772 u75 75) 79),(R Z1579 u15 15),Z2645,Z3982⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4083,(R u1 Z36 1),(R u1 Z36 1)⟩,Z990,(R u101 Z1901 101),Z3105⟩,⟨(R u79 Z346 79),(R u85 Z1156 85),Z2154,Z3489⟩,⟨(R (R u76 (R Z616 u75 75) 76) u92 92),(R (R Z1392 u75 75) u92 92),(R Z2408 u15 15),Z3817⟩,⟨(R u76 Z814 76),(R u37 (R u1 Z1677 1) 37),(R u120 Z2680 120),(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4114,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1039 u92 92),Z1958,Z3227⟩,⟨(R u1 Z408 1),Z1199,(R Z2218 u75 75),Z3545⟩,⟨Z672,(R u85 Z1487 85),Z2537,Z3900⟩,⟨Z899,Z1755,(R u120 Z2791 120),Z4021⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4134 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1069 85),Z2011,Z3327⟩,⟨Z479,(R u57 Z1251 57),(R u101 Z2316 101),Z3635⟩,⟨Z705,Z1532,Z2601,Z3943⟩,⟨Z931,Z1791,Z2851,(R Z4041 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4066 u96 96),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z971,(R u37 Z1875 37),(R u121 Z2937 121)⟩,⟨Z288,(R u85 Z1112 85),(R u121 Z2106 121),Z3441⟩,⟨Z510,Z1341,(R u126 Z2375 126),Z3754⟩,⟨Z777,Z1608,(R u36 Z2650 36),Z3986⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4087,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1011 u28 28) u148 148),(R u37 Z1907 37),(R Z3129 u62 62)⟩,⟨(R Z376 u136 136),(R u85 Z1168 85),(R Z2167 u122 122),Z3498⟩,⟨(R (R Z640 u5 5) u15 15),(R u21 Z1455 21),Z2437,Z3823⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2716 21) 37),Z4004⟩⟩,⟨⟨⟨Z88,Z4118,Z88,Z88⟩,(R u21 Z1046 21),(R u37 Z1969 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z421 1),(R u120 Z1215 120),(R Z2222 u75 75),Z3551⟩,⟨Z684,Z1501,(R (R Z2562 u58 58) u178 178),Z3904⟩,⟨Z904,(R Z1759 u100 100),(R u126 Z2796 126),Z4026⟩⟩,⟨⟨⟨(R u36 Z151 36),(R (R Z4140 u112 112) u127 127),(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1077 21),(R u36 Z2022 36),Z3357⟩,⟨(R u76 Z486 76),(R u121 Z1271 121),Z2329,Z3647⟩,⟨Z717,(R u126 Z1544 126),Z2613,Z3947⟩,⟨Z941,Z1811,(R u128 (R u120 Z2893 120) 128),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4071 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,Z981,(R u101 Z1889 101),(R u121 Z2941 121)⟩,⟨(R Z296 u69 69),(R u21 Z1131 21),Z2122,Z3449⟩,⟨(R (R Z534 u12 12) u15 15),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2385,Z3769⟩,⟨Z797,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u36 Z2657 36),Z3990⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4091,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1016,(R u37 Z1913 37),(R u128 (R u126 Z3188 126) 128)⟩,⟨Z392,Z1180,Z2183,Z3505⟩,⟨(R u79 Z647 79),(R u21 Z1462 21),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3866⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1724 36),(R u101 (R u85 Z2742 85) 101),(R Z4011 u124 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4124 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1057 21),(R u101 Z1986 101),Z3318⟩,⟨(R Z455 u75 75),(R u120 Z1224 120),(R u37 Z2278 37),Z3601⟩,⟨Z691,Z1512,Z2583,(R Z3909 u112 112)⟩,⟨Z922,(R u36 Z1770 36),Z2824,(R Z4031 u124 124)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4145 u124 124),(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1081 21),(R u120 Z2047 120),Z3384⟩,⟨Z492,Z1288,Z2340,Z3665⟩,⟨Z721,Z1554,(R (R Z2619 u59 59) u179 179),(R Z3952 u112 112)⟩,⟨Z945,(R u36 Z1821 36),(R u128 (R u120 Z2902 120) 128),Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4057,(R u1 Z6 1),(R u1 Z6 1)⟩,Z957,(R (R (R u36 Z1839 36) u44 44) u164 164),(R u57 Z2925 57)⟩,⟨⟨(R u76 Z184 76),(R Z4153 u127 127),(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1103 85),(R u57 Z2074 57),Z3420⟩,⟨(R u76 Z499 76),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2354 u62 62),Z3694⟩,⟨(R u79 Z766 79),Z1566,Z2642,(R Z3958 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4078 u96 96) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,Z986,(R u101 Z1895 101),(R u121 Z3039 121)⟩,⟨(R u79 Z334 79),(R u21 Z1143 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3473⟩,⟨(R u76 (R Z613 u75 75) 76),(R Z1389 u92 92),Z2399,Z3813⟩,⟨(R u79 (R u76 Z804 76) 79),Z1659,(R Z2669 u56 56),Z3997⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4098 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1036 u92 92),(R u101 Z1936 101),(R u126 (R Z3209 u122 122) 126)⟩,⟨Z404,Z1193,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3522⟩,⟨(R u79 Z657 79),(R u85 Z1481 85),(R u57 Z2490 57),Z3896⟩,⟨Z896,Z1729,(R (R Z2775 u56 56) u62 62),Z4018⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4130 u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1065 85),(R u101 Z1999 101),Z3323⟩,⟨Z476,(R u57 Z1242 57),(R u37 Z2296 37),Z3608⟩,⟨(R Z697 u142 142),(R Z1524 u62 62),(R Z2592 u122 122),(R Z3917 u127 127)⟩,⟨Z928,(R u36 Z1775 36),(R u120 Z2838 120),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4062 u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,Z968,(R (R (R u36 Z1844 36) u44 44) u164 164),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R Z272 u5 5),(R Z4161 u127 127),(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1109 85),(R u121 Z2096 121),Z3427⟩,⟨Z503,(R (R Z1338 u92 92) u122 122),(R u126 Z2372 126),Z3747⟩,⟨(R u79 (R Z773 u75 75) 79),(R u79 Z1591 79),Z2646,Z3983⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4084,(R u1 Z37 1),(R u1 Z37 1)⟩,Z992,(R u101 (R Z1904 u69 69) 101),(R u57 Z3117 57)⟩,⟨(R Z349 u69 69),(R u85 Z1157 85),Z2158,Z3491⟩,⟨(R (R u76 Z617 76) u92 92),(R Z1393 u75 75),(R u79 Z2421 79),Z3820⟩,⟨Z830,(R u37 (R u1 Z1678 1) 37),(R u120 Z2686 120),Z4001⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4115 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1040 u92 92),(R u37 Z1959 37),Z3231⟩,⟨(R u1 Z414 1),(R Z1205 u56 56),(R Z2219 u75 75),Z3547⟩,⟨Z674,(R u85 Z1488 85),Z2541,Z3901⟩,⟨Z900,Z1756,(R u120 Z2792 120),Z4023⟩⟩,⟨⟨⟨(R Z139 u75 75),(R Z4135 u112 112),(R Z139 u75 75),(R Z139 u75 75)⟩,(R u85 Z1073 85),(R u36 Z2016 36),Z3328⟩,⟨(R Z480 u12 12),Z1256,(R u101 Z2317 101),Z3639⟩,⟨Z706,(R u126 Z1533 126),Z2604,Z3944⟩,⟨Z932,Z1808,(R Z2858 u127 127),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4068 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,Z972,(R u37 Z1878 37),(R u121 Z2938 121)⟩,⟨Z289,Z1128,(R u121 Z2109 121),Z3445⟩,⟨Z528,Z1352,(R Z2377 u112 112),Z3756⟩,⟨Z791,Z1609,Z2651,(R Z3987 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4088,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1013 u28 28) u148 148),(R u37 Z1908 37),(R u126 (R u121 Z3137 121) 126)⟩,⟨(R Z377 u136 136),(R u85 Z1169 85),(R Z2168 u122 122),Z3500⟩,⟨(R (R Z642 u5 5) u15 15),(R u21 Z1456 21),Z2439,Z3824⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2719 21) 37),Z4006⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4119,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1048 21),(R u37 Z1970 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z429 u137 137),(R u120 Z1218 120),(R u76 Z2253 76),Z3560⟩,⟨Z686,Z1503,(R (R Z2563 u58 58) u178 178),Z3905⟩,⟨Z906,(R Z1760 u100 100),(R u126 Z2797 126),Z4027⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4141,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u21 Z1078 21),Z2026,Z3359⟩,⟨(R u76 Z488 76),(R u121 Z1274 121),Z2330,Z3651⟩,⟨Z718,(R u126 Z1545 126),(R (R Z2615 u59 59) u179 179),Z3948⟩,⟨Z942,(R Z1813 u100 100),(R u128 (R u120 Z2896 120) 128),(R Z4047 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4072 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,Z982,(R u101 Z1890 101),(R u121 Z2942 121)⟩,⟨(R Z298 u69 69),(R u21 Z1133 21),Z2124,Z3469⟩,⟨(R (R Z537 u12 12) u15 15),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2387,Z3773⟩,⟨(R (R Z798 u12 12) u15 15),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u36 Z2661 36),Z3991⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4092,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1018,(R u37 Z1914 37),(R u128 (R u126 Z3198 126) 128)⟩,⟨Z400,Z1182,Z2185,Z3506⟩,⟨(R u79 Z648 79),(R u21 Z1467 21),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3868⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1725 36),(R u101 (R u85 Z2745 85) 101),(R Z4012 u124 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4125,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1995 101),Z3319⟩,⟨Z459,(R u120 Z1227 120),(R u37 Z2281 37),Z3602⟩,⟨(R Z692 u142 142),Z1514,Z2586,Z3910⟩,⟨Z923,(R u36 Z1771 36),Z2826,(R Z4033 u127 127)⟩⟩,⟨⟨⟨Z173,(R Z4147 u127 127),Z173,Z173⟩,(R u21 Z1082 21),(R u120 Z2053 120),Z3385⟩,⟨Z495,Z1305,Z2342,Z3666⟩,⟨Z723,Z1557,Z2625,Z3953⟩,⟨Z946,(R u36 Z1822 36),(R u128 (R u120 Z2903 120) 128),Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4058,(R u1 Z7 1),(R u1 Z7 1)⟩,Z959,(R (R (R u36 Z1840 36) u44 44) u164 164),(R u57 Z2926 57)⟩,⟨⟨(R Z190 u100 100),(R Z4156 u124 124),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1104 85),(R u57 Z2076 57),Z3422⟩,⟨(R u76 Z500 76),Z1319,(R u126 Z2361 126),Z3742⟩,⟨(R u79 Z770 79),Z1571,Z2643,(R Z3960 u127 127)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4081,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z988,(R u101 Z1896 101),(R u121 Z3040 121)⟩,⟨(R u79 Z335 79),(R u21 Z1144 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3475⟩,⟨(R (R u76 (R Z614 u75 75) 76) u92 92),(R (R Z1390 u75 75) u92 92),(R Z2404 u15 15),Z3814⟩,⟨(R u79 Z805 79),(R u37 (R u1 Z1666 1) 37),(R u120 Z2674 120),Z3998⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4101 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1037 u92 92),(R u101 Z1937 101),Z3225⟩,⟨Z405,Z1194,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3524⟩,⟨(R Z669 u69 69),(R u85 Z1482 85),Z2511,Z3898⟩,⟨Z897,Z1732,(R (R Z2777 u56 56) u62 62),(R Z4019 u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4132 u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1066 85),(R u101 Z2000 101),Z3325⟩,⟨Z477,(R u57 Z1245 57),(R Z2299 u173 173),Z3612⟩,⟨Z700,(R Z1525 u62 62),(R Z2593 u122 122),Z3941⟩,⟨Z929,Z1782,(R u120 Z2839 120),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4064 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,Z969,(R u37 Z1873 37),(R u121 Z2935 121)⟩,⟨⟨Z284,(R (R Z4166 u124 124) u127 127),Z284,Z284⟩,(R u85 Z1110 85),(R u121 Z2100 121),Z3428⟩,⟨Z504,(R Z1339 u122 122),Z2373,Z3749⟩,⟨(R u79 (R Z775 u75 75) 79),(R u79 Z1596 79),Z2647,Z3984⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4085 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,Z995,Z1905,(R u57 Z3118 57)⟩,⟨Z372,(R u85 Z1166 85),(R Z2164 u122 122),Z3495⟩,⟨Z618,(R u21 Z1449 21),(R u79 Z2426 79),Z3821⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1692 65) 101),Z2700,Z4002⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4116,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1041 u92 92),(R u37 Z1960 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z417 1),(R Z1206 u56 56),(R Z2220 u75 75),Z3548⟩,⟨Z681,Z1496,Z2548,Z3902⟩,⟨Z901,Z1757,(R u126 (R u120 Z2793 120) 126),Z4024⟩⟩,⟨⟨⟨Z141,(R Z4136 u112 112),Z141,Z141⟩,(R u85 (R Z1075 u69 69) 85),(R u36 Z2018 36),Z3351⟩,⟨(R Z481 u12 12),(R u121 Z1265 121),(R u101 Z2322 101),Z3644⟩,⟨Z714,(R u126 Z1536 126),Z2607,Z3945⟩,⟨Z934,Z1809,(R u128 (R u120 Z2887 120) 128),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4069 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,Z979,(R u37 Z1879 37),(R u121 Z2939 121)⟩,⟨Z290,Z1129,Z2112,Z3446⟩,⟨Z532,Z1355,Z2382,Z3757⟩,⟨Z792,Z1614,(R u36 Z2655 36),(R Z3988 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4089,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1014 u28 28) u148 148),(R u37 Z1910 37),(R u126 (R u121 Z3138 121) 126)⟩,⟨(R Z378 u136 136),(R u85 Z1170 85),(R Z2169 u122 122),Z3501⟩,⟨(R (R Z644 u5 5) u15 15),(R u21 Z1458 21),Z2444,Z3825⟩,⟨(R u85 (R u65 Z862 65) 85),Z1712,(R u37 (R u21 Z2720 21) 37),Z4007⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4121 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1050 21),(R u37 Z1972 37),(R (R Z3237 u59 59) u191 191)⟩,⟨(R u65 Z440 65),Z1220,(R (R (R Z2270 u100 100) u112 112) u124 124),Z3598⟩,⟨Z687,Z1506,(R (R Z2565 u58 58) u178 178),Z3907⟩,⟨Z908,(R Z1761 u100 100),Z2806,Z4028⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4142,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u21 Z1079 21),(R u36 Z2029 36),Z3378⟩,⟨(R u76 Z489 76),(R u121 Z1277 121),Z2333,Z3661⟩,⟨Z719,(R u126 Z1546 126),(R (R Z2616 u59 59) u179 179),Z3950⟩,⟨Z943,(R Z1814 u100 100),(R u128 (R u120 Z2899 120) 128),(R Z4049 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4073 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,Z983,(R u101 Z1891 101),(R u121 Z2943 121)⟩,⟨(R (R Z326 u5 5) u15 15),(R u21 Z1140 21),Z2126,Z3470⟩,⟨(R u76 Z604 76),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2388,Z3774⟩,⟨(R (R Z799 u12 12) u15 15),(R (R Z1630 u64 64) u160 160),Z2662,Z3992⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4093,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1021,(R u101 Z1932 101),(R u128 (R u126 Z3199 126) 128)⟩,⟨Z401,Z1187,Z2188,Z3517⟩,⟨Z651,(R Z1470 u157 157),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3870⟩,⟨Z883,(R u36 Z1726 36),(R u101 (R u85 Z2746 85) 101),(R Z4015 u127 127)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4126,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1060 85),(R u101 Z1996 101),Z3320⟩,⟨Z465,(R Z1229 u96 96),(R u37 Z2284 37),Z3603⟩,⟨(R Z693 u142 142),Z1517,(R Z2588 u122 122),Z3911⟩,⟨Z924,(R u36 Z1772 36),(R Z2827 u56 56),Z4034⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4148,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u21 Z1083 21),Z2064,Z3388⟩,⟨(R u76 Z496 76),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2344,Z3668⟩,⟨(R u79 Z760 79),Z1558,Z2626,Z3954⟩,⟨Z953,(R u36 Z1824 36),(R u120 Z2908 120),Z4054⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
