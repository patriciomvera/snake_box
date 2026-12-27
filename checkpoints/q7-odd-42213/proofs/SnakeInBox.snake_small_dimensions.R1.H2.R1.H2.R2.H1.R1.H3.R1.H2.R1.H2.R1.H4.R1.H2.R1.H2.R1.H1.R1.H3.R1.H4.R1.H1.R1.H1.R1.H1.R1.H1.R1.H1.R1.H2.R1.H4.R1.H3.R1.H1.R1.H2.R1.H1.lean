import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s2749552 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178833) (lf 57349) (lf 57349)) (lf 30239724199943) (lf 125907840344261) (lf 59930162520101)) (node (node (lf 9731907717) (lf 1597596) (lf 9731907717) (lf 9731907717)) (lf 11879686285) (lf 1695939) (lf 1941709)) (node (node (lf 14295474325) (lf 123157382692916) (lf 14295474325) (lf 14295474325)) (lf 12550856883) (lf 123709085524113) (lf 17114800375)) (node (node (lf 14966841499) (lf 15436775508) (lf 14966841499) (lf 14966841499)) (lf 12685107357) (lf 1794139) (lf 3244303))) (node (node (node (lf 1335443) (lf 3228003) (lf 1335443) (lf 1335443)) (lf 22542605918217) (lf 47833655336967) (lf 131407277777095)) (node (node (lf 918828891648401540) (lf 12215148598) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228243471) (lf 15906513101) (lf 140203773452495)) (node (node (lf 1237127) (lf 12214689846) (lf 1237127) (lf 1237127)) (lf 34638307680295) (lf 8043744303020015894674) (lf 8255135803)) (node (node (lf 1319057) (lf 136354475212896) (lf 1319057) (lf 1319057)) (lf 69823216705591) (lf 69825498701915) (lf 3211553))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (lf 11879653513) (lf 44535120453701) (lf 1621361843598065704)) (node (node (lf 97316510998665) (lf 15302156388) (lf 97316510998665) (lf 97316510998665)) (lf 26941189333009) (lf 16040730831) (lf 1007715)) (node (node (lf 1220745) (lf 13422362691) (lf 1220745) (lf 1220745)) (lf 1482921) (lf 52232641372183) (lf 69827243532351)) (node (lf 417827) (lf 9371810785588751548590) (lf 15101321423) (lf 3244331))) (node (node (node (lf 13355901063) (lf 116557896908816) (lf 13355901063) (lf 13355901063)) (lf 1925295) (lf 7969930299079227113608) (lf 15638012073)) (node (node (lf 10403094675) (lf 116559507521576) (lf 10403094675) (lf 10403094675)) (lf 12953460909) (lf 12396644407632502292552) (lf 2056419)) (node (node (lf 86322065875085) (lf 16643981379) (lf 86322065875085) (lf 86322065875085)) (lf 12819325083) (lf 14564384981) (lf 3219847)) (node (lf 88255274378863047984037892) (lf 811075) (lf 436900847076114464) (lf 3227973)))) (node (node (node (node (lf 155655) (lf 3342673) (lf 155655) (lf 155655)) (lf 127005338443943) (lf 125907571875973) (lf 486445941139456036)) (node (node (lf 11342585993) (lf 15033663584) (lf 11342585993) (lf 11342585993)) (lf 15906218149) (lf 1925339) (lf 15906676909)) (node (node (lf 117108525670533) (lf 15772057652) (lf 117108525670533) (lf 117108525670533)) (lf 1482805) (lf 1728595) (lf 17114783975)) (node (node (lf 999903581619568782) (lf 139652204838996) (lf 999903581619568782) (lf 999903581619568782)) (lf 12953559197) (lf 6241869851) (lf 3162391))) (node (node (node (lf 1409359877) (lf 3342697) (lf 1409359877) (lf 1409359877)) (lf 57727649128485) (lf 127007486189767) (lf 9076870068535266394310)) (node (node (lf 11745239183) (lf 1597475) (lf 11745239183) (lf 11745239183)) (lf 12819243183) (lf 1695823) (lf 9372022478413690945710)) (node (node (lf 14429642887) (lf 12885450816) (lf 14429642887) (lf 14429642887)) (lf 34088551858198) (lf 51132995510293) (lf 2056379)) (node (node (lf 15100813457) (lf 15772450916) (lf 15100813457) (lf 15100813457)) (lf 12953575607) (lf 69825364451415) (lf 3195173))) (node (node (node (lf 2617319431) (lf 3309947) (lf 2617319431) (lf 2617319431)) (lf 368675) (lf 468418346611163204) (lf 128108608659625)) (node (node (lf 7674566190327676371080) (lf 1335403) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416605713) (lf 13893165199) (lf 811059)) (node (node (lf 972865490509791368) (lf 14362001475) (lf 972865490509791368) (lf 972865490509791368)) (lf 2039977) (lf 51682885550102) (lf 572024230268092478)) (node (lf 1466531) (lf 35738356162593) (lf 17114587355) (lf 3178801))) (node (node (node (lf 22541129293831) (lf 15436218384) (lf 22541129293831) (lf 22541129293831)) (lf 1417261) (lf 8560262142083443753096) (lf 909419)) (node (node (lf 7748434236364146507923) (lf 15436415016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953460881) (lf 14027448521) (lf 1859763)) (node (node (lf 6936696433977169445004) (lf 116561655005256) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9224227824150620029082) (lf 136903762043081) (lf 3293443)) (node (lf 125906229469349) (lf 1859779) (lf 123710025113761) (lf 3162439)))) (node (node (node (node (lf 548883) (lf 3293533) (lf 548883) (lf 548883)) (lf 127005875364007) (lf 125908377182341) (lf 130307497435301)) (node (node (lf 1207006484530044932) (lf 1925276) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 8707709976289488437388) (lf 6241787981) (lf 1648386740300103758)) (node (node (lf 47832446984211) (lf 12214362166) (lf 47832446984211) (lf 47832446984211)) (lf 33538661720085) (lf 6107619411) (lf 16577781943)) (node (node (lf 53330676293649) (lf 14362173526) (lf 53330676293649) (lf 53330676293649)) (lf 12684992669) (lf 14698569883) (lf 3293463))) (node (node (node (lf 4630683653) (lf 3309933) (lf 4630683653) (lf 4630683653)) (lf 468400752277372936) (lf 127008023109831) (lf 9076870068535266164902)) (node (node (lf 13892968591) (lf 13423108168) (lf 13892968591) (lf 13892968591)) (lf 11745419407) (lf 6375989319) (lf 15906709681)) (node (node (lf 118209782145171) (lf 117660629778496) (lf 118209782145171) (lf 118209782145171)) (lf 12819292327) (lf 50583239688212) (lf 16443613373)) (node (node (lf 15100813469) (lf 1925350) (lf 15100813469) (lf 15100813469)) (lf 17114341567) (lf 12913288357382577635406) (lf 3162407))) (node (node (node (lf 4764917767) (lf 10939924496) (lf 4764917767) (lf 4764917767)) (lf 483363) (lf 468418346611146760) (lf 136904835915977)) (node (node (lf 7674638256168252833928) (lf 17046683683) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318524493969) (lf 8781650092566125265038) (lf 2056437)) (node (node (lf 12550643867) (lf 15301640259) (lf 12550643867) (lf 12550643867)) (lf 8254890043) (lf 8191327264458147414166) (lf 1148555360443678910)) (node (lf 55528357437477) (lf 35738289045536) (lf 17114587343) (lf 3309875))) (node (node (node (lf 9740061023700435124228) (lf 139647641436176) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 4094009381) (lf 745551) (lf 1958123)) (node (node (lf 1243022085866012676) (lf 139649252048936) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 3959857203) (lf 14027448465) (lf 16712114405)) (node (node (lf 846763051944411276) (lf 15436677192) (lf 846763051944411276) (lf 846763051944411276)) (lf 1423172670715281460) (lf 15101272277) (lf 3178761)) (node (lf 6641602578041397330052) (lf 55531042054213) (lf 123709957996704) (lf 3293511)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (lf 8486285992611741450374) (lf 8412670172895966150788) (lf 9003056068993060733092)) (node (node (lf 112711552868493) (lf 11275624488) (lf 112711552868493) (lf 112711552868493)) (lf 7449485359) (lf 5167947789) (lf 16040911023)) (node (node (lf 1252047979033059334) (lf 117659958689846) (lf 1252047979033059334) (lf 1252047979033059334)) (lf 32988905898004) (lf 14295916691) (lf 1121531563521933528)) (node (node (lf 1319069) (lf 125359358771296) (lf 1319069) (lf 1319069)) (lf 69823350956091) (lf 1567305453124927564) (lf 3277083))) (node (node (node (lf 13221568645) (lf 3285391) (lf 13221568645) (lf 13221568645)) (lf 128104984289447) (lf 7896134315035445444742) (lf 66527500738601)) (node (node (lf 2951623176328392572936) (lf 14362632278) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 16040452239) (lf 6375989263) (lf 1071986469257216176)) (node (node (lf 1237141) (lf 12885778496) (lf 1237141) (lf 1237141)) (lf 1581239) (lf 9002984002601856041108) (lf 16779149500)) (node (node (lf 15101075617) (lf 16644923512) (lf 15101075617) (lf 15101075617)) (lf 12819292335) (lf 123710025162959) (lf 3309863))) (node (node (node (lf 13355786375) (lf 105562780467216) (lf 13355786375) (lf 13355786375)) (lf 1532077) (lf 110514274869385) (lf 15638241449)) (node (node (lf 1812127763) (lf 105564391079976) (lf 1812127763) (lf 1812127763)) (lf 11879702673) (lf 53331750412305) (lf 2056439)) (node (node (lf 12550627475) (lf 876611) (lf 12550627475) (lf 12550627475)) (lf 12819341499) (lf 9076798001593970114710) (lf 9408965512754617893054)) (node (lf 29140078338053) (lf 1597507) (lf 53332690051105) (lf 3309885))) (node (node (node (lf 92918464454791) (lf 12080873524) (lf 92918464454791) (lf 92918464454791)) (lf 7315365933) (lf 1695949) (lf 1639370194860736556)) (node (node (lf 99516339626131) (lf 13087703092) (lf 99516339626131) (lf 99516339626131)) (lf 92484965266054652776169490) (lf 15101206733) (lf 2007221)) (node (node (lf 14966841505) (lf 139651399532616) (lf 14966841505) (lf 14966841505)) (lf 106115557187741) (lf 15101272265) (lf 3178765)) (node (lf 1368103) (lf 55531042021381) (lf 13060772240729089523746) (lf 3244363))))) (node (node (node (node (node (lf 155653) (lf 3211601) (lf 155653) (lf 155653)) (lf 10846892702916925472774) (lf 112713432342661) (lf 55531981545509)) (node (node (lf 110510650499205) (lf 13423050824) (lf 110510650499205) (lf 110510650499205)) (lf 15906250925) (lf 1794255) (lf 1941677)) (node (node (lf 14295408773) (lf 125356405981236) (lf 14295408773) (lf 14295408773)) (lf 12282388627) (lf 14027399313) (lf 16712130791)) (node (node (lf 855771900466610318) (lf 14227955796) (lf 855771900466610318) (lf 855771900466610318)) (lf 12953559221) (lf 6376104027) (lf 3178773))) (node (node (node (lf 1597587) (lf 3309923) (lf 1597587) (lf 1597587)) (lf 57727112241189) (lf 12027628456416746422278) (lf 128108608413863)) (node (node (lf 1216014783430647814) (lf 12885426211) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 7449600047) (lf 15906480325) (lf 140203773452463)) (node (node (lf 1499287) (lf 15772074038) (lf 1499287) (lf 1499287)) (lf 30239992635415) (lf 1744981) (lf 13946306040904549089338)) (node (node (lf 1581217) (lf 139653010145376) (lf 1581217) (lf 1581217)) (lf 69823216672815) (lf 53332690001999) (lf 3244321))) (node (node (node (lf 7231862348606289805445) (lf 3195259) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15637749897) (lf 40136939708425) (lf 15638257893)) (node (node (lf 114908697043081) (lf 1884195) (lf 114908697043081) (lf 114908697043081)) (lf 35737416622097) (lf 14027448463) (lf 1007699)) (node (node (lf 1777813) (lf 13423370312) (lf 1777813) (lf 1777813)) (lf 2039989) (lf 51682885648454) (lf 69827176546398)) (node (lf 811043) (lf 1581121) (lf 17114603743) (lf 3260715))) (node (node (node (lf 13356032135) (lf 117657408552976) (lf 13356032135) (lf 13356032135)) (lf 1532067) (lf 8560226109437932765320) (lf 9150634525732254580904)) (node (node (lf 10403111059) (lf 117659019165736) (lf 10403111059) (lf 10403111059)) (lf 11879686289) (lf 12396576851988690042896) (lf 2056403)) (node (node (lf 103914386186381) (lf 16644595832) (lf 103914386186381) (lf 103914386186381)) (lf 16845889723) (lf 123709622509769) (lf 3227907)) (node (lf 88255274414894044026257412) (lf 1614019) (lf 53332622934048) (lf 3260741)))) (node (node (node (node (lf 286727) (lf 3178845) (lf 286727) (lf 286727)) (lf 127005875314855) (lf 125908377247941) (lf 468429893160960036)) (node (node (lf 13490069641) (lf 15302099044) (lf 13490069641) (lf 13490069641)) (lf 12684992653) (lf 1053962173398220994) (lf 15906480301)) (node (node (lf 117110136348821) (lf 136351522422836) (lf 117110136348821) (lf 117110136348821)) (lf 33538661834789) (lf 5839167571) (lf 17114783959)) (node (node (lf 999903581619536014) (lf 123159664394326) (lf 999903581619536014) (lf 999903581619536014)) (lf 103915996946589) (lf 6376087635) (lf 3211543))) (node (node (node (lf 2483101701) (lf 3178861) (lf 2483101701) (lf 2483101701)) (lf 216195324652584968) (lf 127008023060679) (lf 9076870068535266394278)) (node (node (lf 13892722831) (lf 1335363) (lf 13892722831) (lf 13892722831)) (lf 11879702671) (lf 5436465223) (lf 16040960209)) (node (node (lf 14429905047) (lf 13087801408) (lf 14429905047) (lf 14429905047)) (lf 30239925518358) (lf 50583239802948) (lf 17114816731)) (node (node (lf 15101075617) (lf 136354743648356) (lf 15101075617) (lf 15101075617)) (lf 140200686117047) (lf 69825364418639) (lf 3227941))) (node (node (node (lf 4764803079) (lf 3342715) (lf 4764803079) (lf 4764803079)) (lf 483373) (lf 360328107062231048) (lf 16712016103)) (node (node (lf 7674638247921714299016) (lf 1925283) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416572945) (lf 16040845519) (lf 679987)) (node (node (lf 155037179535378) (lf 14362894422) (lf 155037179535378) (lf 155037179535378)) (lf 1116998272919437480) (lf 122610110881991) (lf 69826371108926)) (node (lf 1859747) (lf 35738221944865) (lf 140202699579599) (lf 3211569))) (node (node (node (lf 40134925950983) (lf 9664552976) (lf 40134925950983) (lf 40134925950983)) (lf 3288703013) (lf 647245) (lf 876643)) (node (node (lf 1220629) (lf 11275165736) (lf 1220629) (lf 1220629)) (lf 7084346957107568115856) (lf 114912858284177) (lf 1728691)) (node (node (lf 720662262378037388) (lf 117661166649416) (lf 720662262378037388) (lf 720662262378037388)) (lf 1548349) (lf 14564384969) (lf 3318163)) (node (lf 125905424130181) (lf 1613893) (lf 123709958062288) (lf 3211591)))) (node (node (node (node (lf 9518817198302440767492) (lf 3342685) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005338427527) (lf 7822338331541218279556) (lf 9003074085041039229124)) (node (node (lf 86321394720901) (lf 16644276344) (lf 86321394720901) (lf 86321394720901)) (lf 1433647) (lf 7315529805) (lf 1648378493627121710)) (node (node (lf 47832446984199) (lf 13087719478) (lf 47832446984199) (lf 47832446984199)) (lf 32988906012708) (lf 5839151123) (lf 16577650871)) (node (node (lf 158333969637392) (lf 15772336214) (lf 158333969637392) (lf 158333969637392)) (lf 7084401006900703232156) (lf 1126021967331868826) (lf 3326231))) (node (node (node (lf 4630814725) (lf 3342701) (lf 4630814725) (lf 4630814725)) (lf 468400752277356552) (lf 118211393151111) (lf 9076870067985174806694)) (node (node (lf 927837190414786694) (lf 14227767331) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040452263) (lf 7449731143) (lf 15906513073)) (node (node (lf 14429642887) (lf 123158187999296) (lf 14429642887) (lf 14429642887)) (lf 105015642742935) (lf 1098997070630109380) (lf 16779215084)) (node (node (lf 106113677893777) (lf 16644882552) (lf 106113677893777) (lf 106113677893777)) (lf 12819325111) (lf 123710025195735) (lf 3211559))) (node (node (node (lf 4765048839) (lf 92368640737296) (lf 4765048839) (lf 4765048839)) (lf 10994736881380318609442) (lf 114912455614661) (lf 128108608430249)) (node (node (lf 1204243) (lf 17046986878) (lf 1204243) (lf 1204243)) (lf 11879702697) (lf 1712209) (lf 2007267)) (node (node (lf 14698127515) (lf 15302418532) (lf 14698127515) (lf 14698127515)) (lf 4228341787) (lf 9076798002144061571222) (lf 1148555360443547838)) (node (lf 29139809902597) (lf 35738154827808) (lf 9371954918371161194702) (lf 3178813))) (node (node (node (lf 9740205138888510980100) (lf 1277987) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 3020201997) (lf 876623) (lf 1925347)) (node (node (lf 1243039678052057092) (lf 100067638165556) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 3557187603) (lf 123709085556937) (lf 16712114389)) (node (node (lf 846764701413179532) (lf 13422649416) (lf 846764701413179532) (lf 846764701413179532)) (lf 1423172670715281452) (lf 136903762026697) (lf 3211529)) (node (lf 8412490009117514285188) (lf 46734143692805) (lf 1013431976446263456) (lf 3342663)))) (node (node (node (node (lf 1204359) (lf 3342687) (lf 1204359) (lf 1204359)) (lf 8486322024707295297670) (lf 1630279) (lf 9003074083391570215076)) (node (node (lf 95118293049477) (lf 12080021539) (lf 95118293049477) (lf 95118293049477)) (lf 4228243495) (lf 7315628109) (lf 17114718415)) (node (node (lf 1237139) (lf 123157516910646) (lf 1237139) (lf 1237139)) (lf 12685058213) (lf 14698602707) (lf 2056315)) (node (node (lf 10805813393) (lf 15436873824) (lf 10805813393) (lf 10805813393)) (lf 35738356211759) (lf 1567303803656110156) (lf 3293467))) (node (node (node (lf 11074117765) (lf 3309935) (lf 11074117765) (lf 11074117765)) (lf 11342766217) (lf 8486430125394151096454) (lf 57731139051561)) (node (node (lf 2951695233922430500872) (lf 15033172003) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 8781505959783715618958) (lf 7449731087) (lf 130857723101360)) (node (node (lf 1319063) (lf 15772155968) (lf 1319063) (lf 1319063)) (lf 1499305) (lf 1098995421161226388) (lf 137455329968316)) (node (node (lf 1335331) (lf 17046683755) (lf 1335331) (lf 1335331)) (lf 140200551833775) (lf 140202833862871) (lf 3326247))) (node (node (node (lf 11208351879) (lf 9664225296) (lf 11208351879) (lf 11208351879)) (lf 1925293) (lf 119311039013063) (lf 128108474212521)) (node (node (lf 3422740499) (lf 11274838056) (lf 3422740499) (lf 3422740499)) (lf 97318390276241) (lf 53331750395977) (lf 2023651)) (node (node (lf 14698373275) (lf 1925187) (lf 14698373275) (lf 14698373275)) (lf 12685107379) (lf 123709622509781) (lf 3162371)) (node (lf 55528894341157) (lf 565315) (lf 53332689952801) (lf 3326269))) (node (node (node (lf 110510650499207) (lf 12215091254) (lf 110510650499207) (lf 110510650499207)) (lf 3984766962290204639244) (lf 1679555) (lf 1941733)) (node (node (lf 117108525670547) (lf 109963242962996) (lf 117108525670547) (lf 117108525670547)) (lf 12282405043) (lf 123709085556881) (lf 16443547861)) (node (node (lf 10403111055) (lf 117661971955796) (lf 10403111055) (lf 10403111055)) (lf 12953559227) (lf 16711950553) (lf 3244301)) (node (lf 30239724216359) (lf 97926090784102505085681668) (lf 15504023779) (lf 3260747))))) (node (node (node (node (node (lf 286725) (lf 3260753) (lf 286725) (lf 286725)) (lf 10846928735012479320070) (lf 125908377215173) (lf 57731139018789)) (node (node (lf 11342520453) (lf 14228357204) (lf 11342520453) (lf 11342520453)) (lf 12684992677) (lf 1925327) (lf 15906480301)) (node (node (lf 14295670933) (lf 15436513332) (lf 14295670933) (lf 14295670933)) (lf 12550824083) (lf 15101206673) (lf 16712130775)) (node (node (lf 999887088542466190) (lf 15772319828) (lf 999887088542466190) (lf 999887088542466190)) (lf 106115557073053) (lf 6241869907) (lf 3227925))) (node (node (node (lf 873787397950718084) (lf 3342691) (lf 873787397950718084) (lf 873787397950718084)) (lf 26940786663433) (lf 12027664488512300269574) (lf 131407143526599)) (node (node (lf 9731956871) (lf 12886237248) (lf 9731956871) (lf 9731956871)) (lf 4058562945784431820814) (lf 13758931085) (lf 131407143362735)) (node (node (lf 1761431) (lf 136351656640566) (lf 1761431) (lf 1761431)) (lf 34638307581975) (lf 51132995625029) (lf 2089211)) (node (node (lf 1843361) (lf 15436906596) (lf 1843361) (lf 1843361)) (lf 12953575611) (lf 69825498701911) (lf 3277089))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (lf 8560081976655523119240) (lf 57729796874311) (lf 136904835916005)) (node (node (lf 114910844559501) (lf 1884323) (lf 114910844559501) (lf 114910844559501)) (lf 35737416605737) (lf 14966972615) (lf 1007667)) (node (node (lf 1777825) (lf 14227767363) (lf 1777825) (lf 1777825)) (lf 1581225) (lf 51682885648406) (lf 69827176546366)) (node (lf 1351843) (lf 35738356260913) (lf 140202699612375) (lf 3309867))) (node (node (node (lf 7305658333200028598407) (lf 123154966773776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1925307) (lf 8560262138234951729288) (lf 1925227)) (node (node (lf 12013756563) (lf 123156577386536) (lf 12013756563) (lf 12013756563)) (lf 12953460905) (lf 12396644407632502292496) (lf 2056371)) (node (node (lf 88521223348365) (lf 17046683715) (lf 88521223348365) (lf 88521223348365)) (lf 12550824091) (lf 136904298930391) (lf 3252619)) (node (lf 95119098552453) (lf 1630403) (lf 53332622835744) (lf 3293509)))) (node (node (node (node (lf 548871) (lf 3244381) (lf 548871) (lf 548871)) (lf 127004935774343) (lf 117111747289221) (lf 486444291670442020)) (node (node (lf 110512261177481) (lf 1884316) (lf 110512261177481) (lf 110512261177481)) (lf 15906349229) (lf 1679437) (lf 1957999)) (node (node (lf 7822230220957683957892) (lf 139650057355316) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 33538661834773) (lf 6107603027) (lf 17114783927)) (node (node (lf 999903581216882830) (lf 125358687682646) (lf 999903581216882830) (lf 999903581216882830)) (lf 12685058221) (lf 8255168603) (lf 3227927))) (node (node (node (lf 4630585349) (lf 3195245) (lf 4630585349) (lf 4630585349)) (lf 468400752277372964) (lf 118210990497927) (lf 8781695141208057757862)) (node (node (lf 11745222791) (lf 1597603) (lf 11745222791) (lf 11745222791)) (lf 16040468655) (lf 6376005711) (lf 16040960177)) (node (node (lf 12282159251) (lf 109964048269376) (lf 12282159251) (lf 12282159251)) (lf 34088551759894) (lf 50583239802900) (lf 17114816699)) (node (node (lf 10805813393) (lf 139653278580836) (lf 10805813393) (lf 10805813393)) (lf 12953575599) (lf 12913153249393756520526) (lf 3309861))) (node (node (node (lf 4764852231) (lf 10470162448) (lf 4764852231) (lf 4764852231)) (lf 483375) (lf 468414498119122952) (lf 15638257865)) (node (node (lf 7674638256168252850316) (lf 16643981347) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11215841098488869093392) (lf 14966972559) (lf 67076786634802)) (node (node (lf 155037179789339) (lf 15033172035) (lf 155037179789339) (lf 155037179789339)) (lf 4228358203) (lf 135804250415303) (lf 572024230268092478)) (node (lf 1351717) (lf 35738289143856) (lf 14967038159) (lf 3244337))) (node (node (node (lf 40134925950981) (lf 15771762704) (lf 40134925950981) (lf 40134925950981)) (lf 4094042157) (lf 630851) (lf 1007723)) (node (node (lf 46732801122323) (lf 15771959336) (lf 46732801122323) (lf 46732801122323)) (lf 1466419) (lf 15101206735) (lf 9224480056518695862450)) (node (node (lf 846764701413228692) (lf 123158724870216) (lf 846764701413228692) (lf 846764701413228692)) (lf 35738222026805) (lf 16711885015) (lf 3326211)) (node (lf 125906229502117) (lf 46734412161093) (lf 1013431976446263456) (lf 3227975)))) (node (node (node (node (lf 1106053) (lf 3211615) (lf 1106053) (lf 1106053)) (lf 127005875298439) (lf 8412634141899923931268) (lf 9003074085041039229092)) (node (node (lf 95118293082253) (lf 17046929534) (lf 95118293082253) (lf 95118293082253)) (lf 3288719399) (lf 6241755205) (lf 17114718439)) (node (node (lf 1252030384766599174) (lf 109963377180726) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 32988906012692) (lf 14430150867) (lf 2039929)) (node (node (lf 158336117121040) (lf 136353804124246) (lf 158336117121040) (lf 158336117121040)) (lf 1564735) (lf 53332555817045) (lf 3162395))) (node (node (node (lf 9463472261) (lf 3211631) (lf 9463472261) (lf 9463472261)) (lf 97318121824421) (lf 127007486173319) (lf 1908841)) (node (node (lf 1187857) (lf 14228414548) (lf 1187857) (lf 1187857)) (lf 12819226767) (lf 5302181903) (lf 130857723298000)) (node (node (lf 14429905047) (lf 125357211287616) (lf 14429905047) (lf 14429905047)) (lf 9076653868811560468630) (lf 972894631594852500) (lf 137455329968316)) (node (node (lf 12953329809) (lf 17047535742) (lf 12953329809) (lf 12953329809)) (lf 140200551866551) (lf 140202833862875) (lf 3227943))) (node (node (node (lf 10134560903) (lf 98965710602256) (lf 10134560903) (lf 10134560903)) (lf 1433773) (lf 119310502125765) (lf 16712016101)) (node (node (lf 1543675923) (lf 98967321215016) (lf 1543675923) (lf 1543675923)) (lf 106114751783057) (lf 53331750412361) (lf 2007251)) (node (node (lf 120407060603027) (lf 1884227) (lf 120407060603027) (lf 120407060603027)) (lf 8254906427) (lf 9076770979996205891734) (lf 1148555359906676926)) (node (lf 55528894308389) (lf 12953559217) (lf 1843297) (lf 3244349))) (node (node (node (lf 9740205152082650513412) (lf 1335452) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 7315234853) (lf 745539) (lf 2056427)) (node (node (lf 10537312403) (lf 105565196386356) (lf 10537312403) (lf 10537312403)) (lf 3959873587) (lf 14027432137) (lf 2007269)) (node (node (lf 12819112091) (lf 15772221512) (lf 12819112091) (lf 12819112091)) (lf 1423171021246464044) (lf 14564368585) (lf 3293449)) (node (lf 8412526037914533249156) (lf 55530236715013) (lf 123709555343520) (lf 3162443)))) (node (node (node (node (lf 1335431) (lf 3162467) (lf 1335431) (lf 1335431)) (lf 1384489) (lf 47834058006599) (lf 9003074085041038983332)) (node (node (lf 112710479093893) (lf 12080930868) (lf 112710479093893) (lf 112710479093893)) (lf 3154436111) (lf 6241755149) (lf 17114718383)) (node (node (lf 12282159251) (lf 125356540198966) (lf 12282159251) (lf 12282159251)) (lf 9002857884217955877012) (lf 14430134419) (lf 8523833435)) (node (node (lf 12953329821) (lf 15033262176) (lf 12953329821) (lf 12953329821)) (lf 69823350956087) (lf 1826911) (lf 3326235))) (node (node (node (lf 13221601413) (lf 3342703) (lf 13221601413) (lf 13221601413)) (lf 11879653541) (lf 8486466157489704943750) (lf 66527500509225)) (node (node (lf 2951695242168969052172) (lf 15033720928) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 1450033) (lf 14027448519) (lf 130857454665904)) (node (node (lf 1777815) (lf 136352327729216) (lf 1777815) (lf 1777815)) (lf 2039991) (lf 1098997070629994644) (lf 16376496316)) (node (node (lf 303139) (lf 17047576702) (lf 303139) (lf 303139)) (lf 17114325175) (lf 15101321431) (lf 3162411))) (node (node (node (lf 13355835527) (lf 13087408144) (lf 13355835527) (lf 13355835527)) (lf 1433763) (lf 119311039013061) (lf 16712016073)) (node (node (lf 5570224147) (lf 13087604776) (lf 5570224147) (lf 5570224147)) (lf 11879686313) (lf 53331750395921) (lf 2023635)) (node (node (lf 981886983818403986) (lf 1597547) (lf 981886983818403986) (lf 981886983818403986)) (lf 12685107355) (lf 119311441764553) (lf 3187075)) (node (lf 55528894275589) (lf 581699) (lf 53332555735073) (lf 3350935))) (node (node (node (lf 11342520455) (lf 12886179904) (lf 11342520455) (lf 11342520455)) (lf 11879686309) (lf 1794253) (lf 15906676941)) (node (node (lf 10537312389) (lf 116560312827956) (lf 10537312389) (lf 10537312389)) (lf 12550840499) (lf 14027432081) (lf 16443547829)) (node (node (lf 14966546583) (lf 123159530176596) (lf 14966546583) (lf 14966546583)) (lf 103916399665309) (lf 16711885001) (lf 3326221)) (node (lf 25841275035655) (lf 97926681079912863791333380) (lf 8634112179769926238370) (lf 3293515))))) (node (node (node (node (node (lf 548869) (lf 3293521) (lf 548869) (lf 548869)) (lf 96218610196615) (lf 117111478853765) (lf 486445941139456068)) (node (node (lf 13490004101) (lf 14362574934) (lf 13490004101) (lf 13490004101)) (lf 11611185293) (lf 1794243) (lf 15906676941)) (node (node (lf 99516339626117) (lf 12080472116) (lf 99516339626117) (lf 99516339626117)) (lf 6863008549520194945170) (lf 8265082710607389065360) (lf 16712130743)) (node (node (lf 999903581619568790) (lf 136353669906516) (lf 999903581619568790) (lf 999903581619568790)) (lf 12953559213) (lf 8255152219) (lf 3326229))) (node (node (node (lf 1089541) (lf 3211625) (lf 1089541) (lf 1089541)) (lf 57727649128487) (lf 118211393167559) (lf 131407143297191)) (node (node (lf 96216999387271) (lf 548899) (lf 96216999387271) (lf 96216999387271)) (lf 11879702695) (lf 1062963875027648652) (lf 140203773255855)) (node (node (lf 12282159239) (lf 139650191573046) (lf 12282159239) (lf 12282159239)) (lf 34088551858214) (lf 46734814781461) (lf 2056411)) (node (node (lf 12953329809) (lf 15301697636) (lf 12953329809) (lf 12953329809)) (lf 140200686117051) (lf 69825498701903) (lf 3178789))) (node (node (node (lf 1543577607) (lf 3277179) (lf 1543577607) (lf 1543577607)) (lf 385069) (lf 44535120437257) (lf 128108608659657)) (node (node (lf 6493974569610265067656) (lf 1925155) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 26941055115281) (lf 16040714439) (lf 811091)) (node (node (lf 1777801) (lf 14228676692) (lf 1777801) (lf 1777801)) (lf 2040001) (lf 47834259308566) (lf 69827176415294)) (node (lf 1368227) (lf 35738356260897) (lf 14967070935) (lf 3326251))) (node (node (node (lf 1122313) (lf 125353990062096) (lf 1122313) (lf 1122313)) (lf 1053944579064430754) (lf 8560262142083443769480) (lf 893035)) (node (node (lf 14161240211) (lf 125355600674856) (lf 14161240211) (lf 14161240211)) (lf 11879653521) (lf 123709085573321) (lf 1859795)) (node (node (lf 103914386137229) (lf 17047249022) (lf 103914386137229) (lf 103914386137229)) (lf 16845856923) (lf 15101272279) (lf 3260675)) (node (lf 125905692598437) (lf 1728707) (lf 53332488618016) (lf 3342661)))) (node (node (node (node (lf 286739) (lf 3277149) (lf 286739) (lf 286739)) (lf 100617059360903) (lf 125907840311429) (lf 486445941139210276)) (node (node (lf 13490266249) (lf 1278059) (lf 13490266249) (lf 13490266249)) (lf 15906218125) (lf 5436448837) (lf 69826438094895)) (node (node (lf 1237015) (lf 105565330604086) (lf 1237015) (lf 1237015)) (lf 29140480991253) (lf 5704933395) (lf 16577781975)) (node (node (lf 1318945) (lf 15436791894) (lf 1318945) (lf 1318945)) (lf 12685058205) (lf 14967070875) (lf 3277079))) (node (node (node (lf 2483200005) (lf 3244397) (lf 2483200005) (lf 2483200005)) (lf 468396903785332744) (lf 127007083520135) (lf 9076843046387410583718)) (node (node (lf 13892706439) (lf 13422362659) (lf 13892706439) (lf 13892706439)) (lf 12819226791) (lf 7449747535) (lf 15906709713)) (node (node (lf 14429642899) (lf 116561118134336) (lf 14429642899) (lf 14429642899)) (lf 12282388647) (lf 46734747664404) (lf 16846119099)) (node (node (lf 12953329821) (lf 1884267) (lf 12953329821) (lf 12953329821)) (lf 140200686117039) (lf 12913288357932669026382) (lf 3326245))) (node (node (node (lf 2617434119) (lf 9663963152) (lf 2617434119) (lf 2617434119)) (lf 876591) (lf 468418346611163144) (lf 15638257833)) (node (node (lf 7674638256168252850312) (lf 16644333688) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11215908654132681342992) (lf 16040714383) (lf 2023669)) (node (node (lf 10537361555) (lf 15033983072) (lf 10537361555) (lf 10537361555)) (lf 4094124083) (lf 9076798002144061571270) (lf 1148555360443678942)) (node (lf 29140078370853) (lf 35738289143840) (lf 17114587351) (lf 3326257))) (node (node (node (lf 40134926016521) (lf 136349106503696) (lf 40134926016521) (lf 40134926016521)) (lf 7315267629) (lf 745549) (lf 1941739)) (node (node (lf 46732801122309) (lf 136350717116456) (lf 46732801122309) (lf 46732801122309)) (lf 3691421747) (lf 123709085573265) (lf 2040053)) (node (node (lf 846764701413228684) (lf 125357748158536) (lf 846764701413228684) (lf 846764701413228684)) (lf 35738221977645) (lf 136904298930389) (lf 3350935)) (node (lf 125906229436549) (lf 55530505183301) (lf 123709958062240) (lf 3260743)))) (node (node (node (node (lf 1335429) (lf 3277151) (lf 1335429) (lf 1335429)) (lf 6715398561535624495238) (lf 8412670170696942895236) (lf 8707908163813707907236)) (node (node (lf 112710479126669) (lf 11274616867) (lf 112710479126669) (lf 112710479126669)) (lf 4228259887) (lf 7315497029) (lf 16040911055)) (node (node (lf 1252047976952643590) (lf 116560447045686) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 29140413874196) (lf 14698586323) (lf 16712130777)) (node (node (lf 158336117375009) (lf 139652339056726) (lf 158336117375009) (lf 158336117375009)) (lf 35738356244535) (lf 53332555767885) (lf 3244315))) (node (node (node (lf 11074084997) (lf 3244399) (lf 11074084997) (lf 11074084997)) (lf 11879653543) (lf 127008023044231) (lf 66527500738633)) (node (node (lf 26940249612297) (lf 14362001443) (lf 26940249612297) (lf 26940249612297)) (lf 16040583343) (lf 7449862223) (lf 130857723297968)) (node (node (lf 118209782145159) (lf 15436611648) (lf 118209782145159) (lf 118209782145159)) (lf 1499317) (lf 1098997070630109332) (lf 16779215036)) (node (node (lf 15100813457) (lf 16643981419) (lf 15100813457) (lf 15100813457)) (lf 17114325179) (lf 15101321435) (lf 3260711))) (node (node (node (lf 11208302727) (lf 100065222246416) (lf 11208302727) (lf 11208302727)) (lf 1417379) (lf 128106595147973) (lf 15638241481)) (node (node (lf 3422724115) (lf 100066832859176) (lf 3422724115) (lf 3422724115)) (lf 12953460911) (lf 44535523123217) (lf 2007219)) (node (node (lf 120409073885339) (lf 1884355) (lf 120409073885339) (lf 120409073885339)) (lf 4501284810151336230938) (lf 9076798002144061472918) (lf 1148553160883421374)) (node (lf 55528088969221) (lf 869299194305052832) (lf 53332690051153) (lf 3277117))) (node (node (node (lf 9731907719) (lf 11275567144) (lf 9731907719) (lf 9731907719)) (lf 4094009357) (lf 12175328519692063703106) (lf 1941613)) (node (node (lf 14295408787) (lf 12080144436) (lf 14295408787) (lf 14295408787)) (lf 3691405331) (lf 114912724066449) (lf 2007253)) (node (node (lf 14966595739) (lf 136352864600136) (lf 14966595739) (lf 14966595739)) (lf 1423172670715232300) (lf 16711885013) (lf 3326217)) (node (lf 8412526040113556504708) (lf 55531042086981) (lf 1859683) (lf 3195211)))) (node (node (node (node (lf 1597575) (lf 3195235) (lf 1597575) (lf 1597575)) (lf 26940786663461) (lf 43435608825863) (lf 135805726957799)) (node (node (lf 112711552966797) (lf 12214255651) (lf 112711552966797) (lf 112711552966797)) (lf 7449468967) (lf 14027432133) (lf 16040714415)) (node (node (lf 14429642899) (lf 15436529718) (lf 14429642899) (lf 14429642899)) (lf 1499191) (lf 14698569875) (lf 8523833403)) (node (node (lf 15100813469) (lf 15772418144) (lf 15100813469) (lf 15100813469)) (lf 69823350956079) (lf 53332690034775) (lf 3178785))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (lf 15637749925) (lf 1646665) (lf 1621361843598295080)) (node (node (lf 2951695242168969052168) (lf 15301640227) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 35737416622121) (lf 14966989007) (lf 129757943038128)) (node (node (lf 1319061) (lf 139650862661696) (lf 1319061) (lf 1319061)) (lf 1581237) (lf 1761367) (lf 2089087)) (node (node (lf 319523) (lf 139654620758136) (lf 319523) (lf 319523)) (lf 17114325167) (lf 140202833862863) (lf 3195179))) (node (node (node (lf 11208417415) (lf 109960827043856) (lf 11208417415) (lf 11208417415)) (lf 1532079) (lf 8560262142083443769540) (lf 16712016041)) (node (node (lf 3025491222364862709779) (lf 109962437656616) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 106114751766673) (lf 53331750363153) (lf 2023603)) (node (node (lf 103914654638235) (lf 1925315) (lf 103914654638235) (lf 103914654638235)) (lf 16845873339) (lf 136903762043093) (lf 3195139)) (node (lf 88253503491431971867082756) (lf 680003) (lf 53332622934096) (lf 3178821))) (node (node (node (lf 13490004103) (lf 1278019) (lf 13490004103) (lf 13490004103)) (lf 12685025453) (lf 1925325) (lf 15906676909)) (node (node (lf 12147990677) (lf 117659824472116) (lf 12147990677) (lf 12147990677)) (lf 12148170899) (lf 15101206729) (lf 16443416757)) (node (node (lf 12819062927) (lf 125358553464916) (lf 12819062927) (lf 12819062927)) (lf 12685107381) (lf 9150593986187843240136) (lf 3211535)) (node (lf 30239321546759) (lf 117111747322053) (lf 1876069) (lf 3342667))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1512391c66d0e45 0xa1c0b449c18a16 0xebc13349c3850a 0x1b0c3a343a7874e) (w 0x62c03084d0875f 0x271615482ad0b82 0x1ce24e3c4a50141 0xcd239cc73d0da2)) (q (w 0x99c1dd87510566 0x1cf639c83810722 0x185e30b86d30c39 0x94c1d181fb064d) (w 0x1d943d387c103c2 0x4c3ad87630eba 0x272615c80b28c3b 0x272e36f86e90c55))) (q (q (w 0x14dc33d803f0829 0x1bdc39387330a66 0x1b1419449cd8a2e 0x27463658544939f) (w 0x14d629e86d50a69 0x1bdc39986e30a6d 0x274e17783288a7b 0x275637b87250e65)) (q (w 0x154a4ebc50b0a59 0x276e09289d98e16 0x277608d81210049 0x15462a886dd0aad) (w 0x1eda2abc5b9084e 0xd2446c47b79072 0x19ec48149df927a 0x278e33d897e93c3)))) (q (q (q (w 0x23624f2c6d90e65 0x99a4f3c341067e 0x23f24f4c3a5075a 0x27ae48588fb0ae6) (w 0x27b62bb857d12d1 0x27b44bb8575130d 0x15f42bd896c93db 0x26842bc897693df)) (q (w 0x1c9439b49ef93de 0x27ce082853693e3 0x277a4fac50b0a85 0x19ec4ea49f7868e) (w 0x27e6497893f126a 0x23ba4fdc8450fed 0x277e4ef89f7068a 0xe0c4fbc6f913e1))) (q (q (w 0x27fe379871893fb 0x28061a0834311dd 0x99a501c1a50291 0x15d44be4a05877e) (w 0x15c44b44a0792da 0x262a503ca070af2 0x25aa504c96d0ad6 0x282650485670af2)) (q (w 0x182a505c42d00c9 0x19ec3094a0d8d8e 0x24b42ba892e941f 0x284e32d86129423) (w 0x236450ac33b121d 0xce41a288d6942f 0x10ac2aa4a17942e 0x286e2de85529433))))) (q (q (q (q (w 0x150c50ec6c30e85 0x28861ff8532943f 0x288e49685791265 0x28964bc85791345) (w 0x280446a83491215 0x28a63928734944f 0x15424f9c6ff13e5 0x15d448b4a2b885a)) (q (w 0xe743a34a2d922a 0x28c61068064945f 0x60a519c78b0229 0x4144424a358332) (w 0x1e2c08b4a3790f2 0x23ec2be890a9473 0x21f41a288769477 0xa8414e8326947b))) (q (q (w 0x28fe0cc8184853b 0xc5a520c4ff0be9 0x4144c34a4385de 0x19ec39c4a459216) (w 0x1dae3b58790948f 0x1e4637786f7130d 0x279c47a834511a9 0x1be437b88fc9493)) (q (w 0x1f1440c87fc9497 0x99a526c25308ee 0xe1c3388a4f8d3a 0x1bbc4854a5186f6) (w 0x12ec50f4a538df2 0x10b401244bb896a 0x295634e86b6943f 0x1cda52bc6f70e6d)))) (q (q (q (w 0x1f1a52cc6f90706 0x14da3e3c2530ede 0xebc2a14a5b8a2a 0x297e1d8818a94bb) (w 0x1cda530c6c90c15 0x276a531c38f0df2 0x6640a449db8b9e 0x1e3641f878c94cb)) (q (w 0x28dc07f810111f9 0x299e37b8536946f 0x29a646a833b11e5 0x29a41a0833711ad) (w 0x29ae19d887a94d3 0x127c2334a6d90ee 0x1dbc3c94a6f88ca 0x92538c1150f27))) (q (q (w 0x24824b1c8cf12c6 0x2492539c8eb0676 0x1cda53ac33b0692 0x1a0439c4a778daa) (w 0x15ac2be899494f3 0x25dc2b6896a94f7 0x10b42aa4a7b94f6 0xed61da826694fb)) (q (w 0x29fe48081b911e9 0x24ba50fc3e5143d 0x24ca540c97d0372 0x1ce2541c1b1035e) (w 0x142c2974a858cee 0x2a262de8550950f 0x1ad2545c71d0e8d 0x1c9c2c94a8d8cf6)))))) (q (q (q (q (q (w 0x2a4633d86b6951f 0x94a549c6cb0a5d 0x1b5c39947c58f8a 0x164a39ec73d152b) (w 0x297a54bc51f02aa 0x151252fc1ab0b86 0x252c4ee4a99875e 0xc524eec1251172)) (q (w 0x22c0a44a9b85de 0x2a7e0c783d2953b 0xd0c47e4aa1857a 0xcf41a188f29547) (w 0x2a9e2ce8a2e954b 0x174a554c39d064d 0x60c2628aab8b1e 0x101430c4aad8316))) (q (q (w 0x2ac639786ec955f 0x150a559c4f508d1 0x27ec41a4ab58b4a 0x2ae63498ab788ee) (w 0x2aa455dc6c5145d 0x179255fc5a5157b 0x1c943a74ac18322 0x2b1641f87629587)) (q (w 0x99a563c0130f82 0x1fe2564c37f071a 0x2b1623b8013158a 0x28ca565c4950bbd) (w 0x1d86009875f0ec2 0x1fe2566c2ef0625 0xfc42954acf907e 0x2b4e2858ab495a3)))) (q (q (q (w 0x184a56ac1530b25 0x1a1c30a4ad78d0e 0x2b6e177832695b3 0x2b761c0839104cd) (w 0xd841e04adf82e6 0x1db2570c18b030a 0x19c225476d8ede 0x14ac36386068edf)) (q (w 0x2b9618086ec95c7 0x2b6a573c1d50459 0x1c9c3764ae9873a 0x2bb60ce83d695d7) (w 0xc9a577c41b1569 0x18ec3054af18d8a 0x173c3a74af383aa 0x24d41f8892c95eb))) (q (q (w 0x12f4342848a95ef 0x2be61f286bd0d6e 0xa0e35e82830d69 0x1c6257dc3bd0ea1) (w 0x85a57ec6f30abe 0x99a57fc2a7046e 0x12f435e4b018e5a 0x2c161b583129607)) (q (w 0x8ba583c5c70aa5 0x1d8c0094b098c76 0x1bc430947638eca 0x2c2e1f885308ecb) (w 0x1132586c151030d 0xfc44814b0f87e2 0x1f1c41e4b1191f6 0x24741f889149627))))) (q (q (q (q (w 0x2c5e1048266962b 0x94a58cc15102dd 0x137c2f34ac7958e 0x2c7636283149637) (w 0x181a3e0c7c104a5 0x1fe423b4b1f8d82 0xe2c1be82668ff3 0x85c3948ae486fb)) (q (w 0xa0c153823704ce 0x2b521c5c1c70d7a 0x1852572c72b0b92 0x2a4c18b4b218cf6) (w 0x39607283069647 0x1852183c09302e5 0xfac2974b258d12 0x2ca63628746964f))) (q (q (w 0x4a595c5970a55 0x15223adc75d0eb6 0xef43ac475d821e 0x2c02597c59d165b) (w 0xc041b44b018cea 0x2cce39287509663 0x151a57fc1c715fd 0x15cc21c4b358a16)) (q (w 0x1a4c1cc8b12966f 0x2c4e3a187470546 0x2c2259cc2ef0655 0x16942a44b0983aa) (w 0x2cf620886189677 0x1e5259fc14f02d9 0xb8c06647959082 0x2b0626f8ac09683)))) (q (q (q (w 0x3ec5a1c14f01d1 0x2d1e28c8303168b 0x2cda5a4c3b70eb1 0x1bcc1f2871915fa) (w 0x10e457f8b02966f 0x1c642b6857d067a 0x188c03183e50e06 0x33a311c6ef0c4e)) (q (w 0x54c0b64b038112 0x2d360a781829697 0x154a5a7c10f0655 0xb2c1e94b518a2a) (w 0x11dc4fd881496a7 0x1cb45a445b18b62 0x2d2615880b293f7 0x33a5aac10f0a8d))) (q (q (w 0xb9c5814b578342 0x27fe2bb89fe9607 0x17b25acc1cd0631 0xfac29a4b5b8b7a) (w 0x2d7e25e85ec96bb 0x18225b0c5150a71 0x2d9618b8b638d92 0x2d9e35e84a10d6d)) (q (w 0x99a5b4c0a9019d 0x14742aa4b6b8d46 0x14ca5b6c7130262 0xe141334b6f8816) (w 0x170c3a9437986f2 0x2dc61f5861a870b 0x11a25b9c28702e5 0x17ec3154b7589fe))))))) (q (q (q (q (q (q (w 0x2de627985f496ef 0x10fc2858b110a5d 0x13b42dc85f296f7 0x2dfe081853696fb) (w 0xda25c0c0a90575 0xfac3054b8382a2 0x2e1e0a8816c970b 0x85a5c4c63d12e1)) (q (w 0xcce157833300be 0x18ba5c5c67b0e69 0x1b843a84b8d80b2 0x2e4634a874e971f) (w 0x17d25c9c70f0c65 0x1db40094b958942 0x2e5e384862a8edb 0x17ec321870f0c5d))) (q (q (w 0x2e6e03784509733 0x33a5cec0a90315 0xeec1da4b9f814a 0xeee2178466876b) (w 0x5ca5d0c67b0c35 0x1c6c39d4ba38076 0x2e9e5808750974b 0x2ea627f864d08cd)) (q (w 0x2eae02b805b018d 0x2eb61c3837b04cd 0x18ca5d7c5fb0c51 0x10bc5d44bb18d1a) (w 0x1d4c34e8b009753 0x2b3c3f04bb38eae 0x2eca567c3fd08ee 0x1c2434a89fb140a)))) (q (q (q (w 0x2ede370861a976b 0xedc3a94bb98e66 0x1d5a5ddcb0104ce 0x7ca3aac7550db2) (w 0x27223abc03b050e 0xf44e349c9899e 0x2d2602d8b48938f 0x1d5a199c1c70665)) (q (w 0x19c43544757838a 0x10f61f2843c8d53 0x17f221dc3e50875 0xf9421c45fd87d2) (w 0x14861f385208873 0x104a20cc3e30831 0xf8c20a441387c6 0x105e1f18416882b))) (q (q (w 0x85a2abc5630aad 0x71c10d4217838e 0x8660e382188437 0x7c20f9c1c503e5) (w 0x7140fa41f1838a 0x7de0e281f683eb 0x39257ec70515f9 0x199c33c40e586ca)) (q (w 0x8160df820486cb 0xbe2101c1bf0405 0xf6c1fe42f98382 0x10961ee842487fb) (w 0x77a211c3dd0845 0xf6c1fd41df837a 0x19e6334869087f7 0x17e2348c6690d25))))) (q (q (q (q (w 0x6f40f045f98cd6 0x78e0de81e283c3 0x2aba349c6f515b1 0x1bd45924aaf8df6) (w 0x2c9637d8b3c95b3 0x2be259ec6f51771 0x121c4e64af984b6 0x12ee2d584ba939b)) (q (w 0x1cf2155c2ab1389 0x6f430e473d8e4a 0x1da63b480128c3b 0x4a3afc75f0025) (w 0x1ef412940138ece 0x1ef63df82528ecf 0xbe2129c7c304a5 0x1fd423b42f98fa2))) (q (q (w 0x1f0e3fb84768f7f 0x11da3e8c7fb08ed 0x1ffc23b47f58ffa 0x1fde41085f888ef) (w 0x17e23fdc8250bf1 0x208c2fc47fd903e 0x17e640e85f88fff 0x1c8a40ec8470e45)) (q (w 0x210c391481f9096 0x1c8e42487229043 0x1ec23c4c8410f11 0x21043f447b19082) (w 0x1d9e42087668fd3 0x17e23dfc8410f7d 0x21143d445f99082 0x208e422882c8f53)))) (q (q (q (w 0x1ef23afc8450ebd 0x21143e147bd908a 0x1ff642287fc8f87 0x1e12410c8451041) (w 0x20fc3d54785907e 0x1ed641f87b48f57 0x1fb23f0c83f0fc1 0x20fc3fb47ed907e)) (q (w 0x1f8e41c87e28fef 0x20123f7c8390fdd 0x20e400948059072 0x94e41c82528027) (w 0x1dd23e8c8390fa1 0x20643cd47759032 0x1f9640c87e48f37 0x201a3f8c8190fe1))) (q (q (w 0x206440848079032 0x1da640c87689023 0x1eba3fac8190fe9 0x1f743ce47af8fba) (w 0x1eee3ee87ba8f3b 0x1e1a3bbc7dd0eed 0x1f743ed47878fba 0x1df63ee877c8fb7)) (q (w 0x923e7c7dd0f9d 0x120401247dd92be 0xf9e1f380248903 0x921f1c3e30049) (w 0x257401248199152 0xf661ec8024904b 0x921f2c3e50049 0x11ec01243e987d2)))))) (q (q (q (q (q (w 0x121e243802488f7 0x92416c8dd0049 0x250c012483992a6 0x21064a38024907f) (w 0x92421c92b0049 0x252c012484592ce 0x21264898024908f 0x92425c9570049)) (q (w 0x23e401248a9929e 0x217642e802491bb 0x122a012c8810049 0x22b424540238046) (w 0x6600c848a9103 0x220200fc01f0915 0x232c3ee448b9196 0x17f60e585fc8fbb))) (q (q (w 0x2062072c1c901c9 0x232441241bb8376 0xf6645583d89033 0x1fea1f4c1cb07d1) (w 0x70c3ff47fb8386 0x17e60e185f88fff 0x1fda3fec1c30ff9 0x226441647f78386)) (q (w 0x20b64608838904b 0x210241cc8b1107d 0x2294421483f916a 0x210e46988449083) (w 0x2122422c8b9108d 0x231442548479142 0x212e45e88a89093 0x2172440c89d11b9)))) (q (q (q (w 0x21d4012485190a2 0x217623e89cc804b 0xc5a39ec70d0e79 0x7545b248a98d92) (w 0x23760ea860e915b 0x75447cca610625 0x24ae03f8ba89227 0x250e31e863912dd)) (q (w 0x251e17982f1158d 0x252e18c831503a6 0x253e32b840508d1 0x6400f802312c5) (w 0x102423449539372 0xf8a4abc65709fe 0x18ba4aec127023a 0xe4a4afc20b0e22))) (q (q (w 0x1ccc35f872905ba 0x196437a867b0e72 0x19f427c86b492cf 0x27361468736938b) (w 0x1ada563c66108cd 0x1d8a5b2c64f0d2a 0x15142a485130842 0x26b41f889789753)) (q (w 0x25e431b89ac9773 0x247431b8914977b 0x25fc31b8968977f 0x16fc27685ea9783) (w 0x23ec31b89029787 0x2f1e105862a978b 0xfac29d4bc98d2a 0x18cc34687449797))))) (q (q (q (q (w 0xf4a5e6c6e10e36 0xad40634bcf86d6 0x14345624bd18552 0x2a4c18a4ac58a1e) (w 0x2f56392875297a7 0xb7e16f82d504cd 0x52a545c5a11515 0x1b8c2aa40d981b2)) (q (w 0xbf617e8b8297af 0x2f660df81bd0459 0x1c9c2e3851b15a9 0x147409780e897b7) (w 0x3e40a782ff17bb 0x2f862ca847697bf 0x18ca0d3c1a710cd 0xbdc1944be38856))) (q (q (w 0x2f9e075852e97cb 0x178a5f4c5950a55 0x2f525f5c5950b42 0x2f525f6c70b0b9e) (w 0xec44934bef8e16 0x1ca439b43a98752 0xdd412987d697e3 0x173c1d88bee97e7)) (q (w 0x17342e3895297eb 0x7c011884097ef 0x7fc1954bf98032 0x6400f884297f7) (w 0x20c0684bfd937a 0x1ec5cf4bff8126 0x30061d883d6973f 0x300e0528095018d)))) (q (q (q (w 0x6f40e18609117d 0x28ae0998a2a980b 0x1052603c0eb0a6d 0x14ec2528c09807a) (w 0x302e37f810b02e6 0x29f2606c55d0a6d 0xbd43664a7d8266 0x30462e68550981f)) (q (w 0x304e14b82990e89 0x30561ef83db0a55 0x305e14b82990e95 0x19a43a24c19859e) (w 0x6746004c1b8cda 0x1c4c09a8554983b 0x1efc4158364983f 0x199c13784931843))) (q (q (w 0x30963fa88309847 0x9bc610c6671841 0xa545788c12984f 0x1d9c3e44af1852e) (w 0x183a615c2cf1853 0x1efc4004c2d8062 0x10ac2a7480189c6 0x9bc1b24c2f8e1e)) (q (w 0xfec3b687e69863 0x154a1fdc3db0062 0x2e02619c5150aba 0x1a545614b818772) (w 0x30de1de8bd4986b 0xcb261cc66b0c11 0xc9a61dc297052a 0x6f41174c3d852e)))))))) (q (q (q (q (q (q (q (w 0xfdc5624c3f837e 0x310660a852d0a62 0xef438585cf0ea5 0x182a621c90f0e4a) (w 0x1a5435e4c458062 0x30b60eb8c2c988f 0x11be238846f09c5 0x312624a849b0c1d)) (q (w 0x1c4c625c1350669 0x303628a8c0c989b 0x313e18e86e50e6d 0x199c61887c71065) (w 0x19b4334874298a3 0x315638f874698a7 0x14a41fd4c578732 0x316e24d860698b3))) (q (q (w 0x18a2627c6f9189d 0x1a543268c5d8856 0x3186281846298bf 0x1d0a631c6770e65) (w 0x12be2d385e5095e 0x113a61cc6671871 0x1041f14c6589aa 0x31a6017822e98cf)) (q (w 0x64011801f1059 0x31b634a875898d7 0x31be28a855d1431 0x31c6281864d08c5) (w 0x31ce38586950c61 0x1d1a63ac0eb02d9 0x7146334c77872a 0x2fe649d8bf898cf)))) (q (q (q (w 0x2b8a63cc1cd0c1d 0x1a42249c48f0926 0x19ac3034c7b906e 0x1c7c3a24c7d8cce) (w 0x320634d8ac298ff 0xe34641c6831451 0x10c42684c858df2 0x173405584f10d2e)) (q (w 0x32260a58356990f 0xf92645c1f90669 0x20f43484c8d8046 0xa463418290991f) (w 0x2e7c4164c91812a 0x2e7e0cd850317fe 0x324e32686950c55 0x325615f82c50f89))) (q (q (w 0x18aa64bc39f07a1 0x27da64cc6990422 0x7c4224c9b871e 0x32764c980230032) (w 0x1a542ac86e70c51 0x179a64fc64d0856 0x1b843ac4ca189b6 0x31cc64f86290666)) (q (w 0xcce215870f0d2a 0x1c4c21681370aa9 0x327e62b8a4c98e7 0x1cea3a4c71f0e91) (w 0x2aec1944ca38e52 0x32961d38bb29577 0xb8416b83a7174d 0x329e41d8690974f))))) (q (q (q (q (w 0x254a199c64d0665 0x1a545b34ca98e4e 0x9bc3044cab8c9a 0x18a41598266995b) (w 0x1a0c37087290c5e 0xeba657c7390e6e 0x10ac2334cb1872a 0x254a65ac64d1967)) (q (w 0x2eea65bc4e909ea 0x32145f78ac3056e 0x32ee34c86309973 0x99c56486830e69) (w 0x32fe00f8c66997b 0x18a2660c0190829 0x2eca661c74f0dc2 0x16843fa4cc5877e))) (q (q (w 0x16843fc4cc78b4e 0x1a343a54cc98b4e 0x2fa62868be89997 0x313a650c5971941) (w 0x8c5fe4ccd871e 0x157c29b4bfd937a 0x173c4b24ccf8a2a 0x165c26e85e699a3)) (q (w 0xb8416b826699a7 0x19d43a789bc99ab 0x1b9c3174cd78ce2 0x10b46464cd98ab2) (w 0x10ac2a84c8d884e 0x29bc20c846499b7 0x2aee1ce8aba99bb 0x18bc31482b3042d)))) (q (q (q (w 0x338633985fc99bf 0x338e233803908bd 0x1182672c41908bd 0x20e041840309ee) (w 0x100e21681370aa1 0x2c0413383b70ea1 0x5ca673c2e305b2 0x1a044ea4ce9812e)) (q (w 0xb6405480cc99d7 0x1a741df875099db 0x33c605280c699df 0x1c62673cce70d79) (w 0xbfc18e4cf38e02 0x112425885e485ff 0x30544a24cf589aa 0x33e62e7875899ef))) (q (q (w 0xb3267dc4a30829 0x24c4204c299852 0x33f606780d1014a 0xf741ed84491281) (w 0x33c01a80cc99ff 0x340616483d2819b 0x317a681c5c50a9d 0x193c5e44c5f8e16)) (q (w 0x18a4311862a9793 0x10ea682c7010c47 0x80a310c621098e 0x139c2f94d078226) (w 0x10f2685c5c11a13 0x1c345994d0d8992 0x34462ce87469a1f 0x1cca689c59d0a85)))))) (q (q (q (q (q (w 0x345e37a8d158cf6 0x2e9a68cc6af0e65 0x10ea5d3c7090d2a 0x49450d4d1b80b2) (w 0x15c5c64a1b8ace 0x347633e8616971b 0x20925d8cbb10e95 0x19dc3034d1f823e)) (q (w 0x348e34187389a43 0x18c15986270431 0x189e03f83e68433 0x34962a984c50875) (w 0x1c1428e8d278aaa 0x34ae2ce8a2a9a53 0x34b63ad87df07f9 0x2092697c4b30845))) (q (q (w 0x1d4a698c0f501fa 0x17ec30a4d33877e 0x34de28a85549a6b 0x1c0c32285fb0c45) (w 0x34e61f8860a8c8b 0x17ca69dc1371a6d 0x34fe2b18d3d89fe 0x162e2c1858b0a59)) (q (w 0x35060df81c1064d 0x21fa6a1c6f316fd 0x4942a94d4582a6 0x112e269844a9a8f) (w 0x25526a4c0e107b1 0x34cc4b24d4b8c96 0x34ce1ef83dd156a 0x25926a6c1a50bdd)))) (q (q (q (w 0x15ec6a64d4f956a 0x354e55a894c9aa3 0x62a6aac69d0ea9 0x35226abc7550572) (w 0xe2443f4d498206 0x13fc2b185ea9ab3 0x357620289409ab7 0x94c40e4d5f92a2)) (q (w 0x254431b86069ac3 0xf841ed86770cf6 0x359628285f09ac7 0x255a6b3c6371281) (w 0x359c67f4957810e 0x31b63848c6c9acf 0x216a6b4c96512aa 0x2a456f4d6b8116))) (q (q (w 0x2b7e4ad88ab0126 0x2d540c54d6d9392 0x53c1ec87551ada 0xe541ef83dd0332) (w 0x35b61ce89651a92 0x21fa6b7c4290c51 0xf626b6c9451ada 0x216c0a7838f060e)) (q (w 0x35b26b8c19110fe 0x344e1ef83dd1a26 0x1c944fa859d1ad1 0xe541ce89651a26) (w 0x2c40c54d1387ba 0x99c00c83bf1ad3 0xf640b9809b013a 0x5440cc814f06d6))))) (q (q (q (q (w 0x1674087887f079e 0x27d42a385d912ca 0x2a1c0758cf7156a 0x256c45583dd128a) (w 0x35b668983db07be 0x182a6b9c72514ad 0xdac6b94d758c72 0x2e426bbc3cf1ae7)) (q (w 0xf7455a4b918e12 0x35dc6b64d7987be 0x344e6898d7912ca 0x5cc1a582d115b9) (w 0x20456f8093018e 0x21fc42d814f07b2 0x344c0c781911ae2 0x352438a895b1156))) (q (q (w 0x24446a289291ada 0x1b3414a8d609a27 0x23dc1778adb06da 0x229c1ef873f13ee) (w 0xdac23a83e112b2 0x35861e883cf04da 0xdb408b878d0f81 0x344ac88a713a6)) (q (w 0x229c5f94d6d8022 0x9b45788d6d12b2 0x303a6b6c3cf07a2 0xf841ef8c0f86a2) (w 0x35b61e78d6d1ae3 0x276e28a856113b5 0x35866b68d6112c9 0x2b7c56e82d9018d)))) (q (q (q (w 0x3f4049808102e6 0x21fc42d814f07b2 0x256c455818f0322 0x25946688bee95bf) (w 0x2b7c6b08395073a 0x2b7e4a48929129a 0xf7c668c2ef0d99 0x344c56f4d6187c2)) (q (w 0x286a56fc911129a 0x14546a485370d9e 0x358c3994d138ace 0x2d7e2dc8b5e9adb) (w 0x5242f680670895 0xf740d281250b7a 0x2f9c4a0856707b6 0x344c4a283db07be))) (q (q (w 0x17b427980188897 0x159c09285bd0aae 0x34262dc8d088aaf 0x155e4ad855707b1) (w 0x2d6a689c70f18b9 0x34242ab802309e6 0x694225856712b6 0xf7c1ee85468897)) (q (w 0x2d6e54389448aaf 0x2a1c075876f0291 0x236a3b7c3db07ba 0x2142268d098c7a) (w 0x35de1ed83dd00ce 0x13e46bdc4ed0031 0x150c2ce895b0be2 0x25240d283df07ba))))))) (q (q (q (q (q (q (w 0x112e6a28adf0896 0xf6456fc14f10fd 0x16fc3aa444b8896 0x641ec4d7d8d36) (w 0x36062768d7f8046 0x360e2f984c30315 0x25025c5c6f51715 0x68c0a480871aee)) (q (w 0x18f42264d7787b2 0x15526c2c3db07ba 0x7546ba4d878e1e 0x7c26bac3e107b6) (w 0x36146ae4d898512 0x52407380670a72 0x43c37d81a31aee 0xf746ba854712a2))) (q (q (w 0xcfc47b8d4907be 0x1d5434a89549abb 0x16744b283b11b17 0x25344a48543156a) (w 0x363e1c487389b1b 0x36326c8c87f1ac6 0x36444a085790ad6 0x236a6c6c3df07ba)) (q (w 0x35766ae8d91868a 0x1bec4a88d751b21 0x35744a485150a6e 0x363419f88f71a92) (w 0x35760d7887e9a93 0x43c09285471291 0x35da6c8c3df07ba 0x1c3c50c4d7795be)))) (q (q (q (w 0x364e1c487369433 0x36446bb4d958dea 0x25145f3844b1b1a 0x112c1ed83df1a92) (w 0x352627c8d808897 0x14e2308c6110a75 0x17443aa4d77880a 0x1bdc39d4d818d36)) (q (w 0x365e6b189409b23 0x1cd2672cce319c9 0x1c6c3664d99870e 0x2fca6cdc3e107be) (w 0xf3c5788d7104da 0x2d540a44d7187a2 0xe40cc83df07ba 0x1bbc66785351292))) (q (q (w 0xf6443f85770206 0x5cc01a814896ab 0x366c39b4d9d81fa 0x112c4b082ef0dde) (w 0x11344a04d9f9222 0x52431a8067010e 0x1c142b681250e32 0x368607e83db07ba)) (q (w 0x626d1c72519dd 0x1a8c35385fd0d0e 0xefc39986ed1666 0x2b4c4b287010e4a) (w 0xf746d089490a42 0x14864a286ef12b6 0x14822fec39d0799 0x23dc6cf8add02be))))) (q (q (q (q (w 0x256c455887f0686 0x112c4b08b5507b2 0x128400c45219a8a 0x15ec6a885f50b82) (w 0x170427c801896ab 0x67c2bd8d510bea 0x35464ad835d02ba 0x256c39c819f16a9)) (q (w 0xd9c39b4b559aa2 0x25346a88b5502ba 0x25843778d450a42 0x3921b3c3d90896) (w 0x112c4b083670686 0x154c262855481cb 0x112e377873686cf 0x2592290c1a11539))) (q (q (w 0x1c0c38c4b559af2 0x35461ce83ce9a8b 0x1ae2072cadf01c9 0xb2c1e84adf8d32) (w 0x35264ad8d489b3f 0x16f46d0c5431291 0x36961ef83dd0b3a 0x369e381864b0e31)) (q (w 0x36a62a780610aa5 0x36ae09984330aa1 0x1bbc382856d0e31 0x1bbc38287189b5b) (w 0x36c66a58dac9b5f 0x104a6d9c4bf003d 0x13e42fa4db594f2 0x192c37787189b6f)))) (q (q (q (w 0xf745694db98e06 0x25326ddc9451292 0x354a6ddcdbb0af6 0xf7c1ee8dbb0ade) (w 0x1a546824d539292 0xf841ed8af29a0b 0x254434a86449b77 0x25041a488db1b76)) (q (w 0xd0c47b86458afa 0x36e46d88d5312ca 0x36c618d86149aa7 0x163c25f84f9003d) (w 0x184a6dec5ef0bea 0x1c045aa4dbf880a 0x2d5a5aac6ef0e32 0x137c42d82e7014a))) (q (q (w 0x25525abc07d09a6 0x3ac18a4d539aa6 0xa041b08a049b83 0x294064818b019e) (w 0x137c033885b0342 0xf7467f844d09a6 0x25041ed895b1156 0x1a541068b768503)) (q (w 0x236c4aa89510e12 0xa0431a863d0c6e 0x155c2a1810f0b3a 0x353c4a083df07ba) (w 0x35da502c3df07ba 0x173400f4b778df6 0x157437b8a209aef 0x40429b4a218a2a)))))) (q (q (q (q (q (w 0x158443f8dc38dee 0x15846e14dc58a2a 0x2f9c0a44dc78a2a 0x35da6e4c3db07be) (w 0x10b451085510b1e 0x10b45374d778252 0x35dc6b689409b97 0x23dc6b0871b0dee)) (q (w 0x35de4ad8561067e 0xe2403f8d970e71 0x3ac6c6887f0292 0x35dc4a2852f1aba) (w 0x357609483db07be 0x57c6e4807d0695 0x57e6a980e5071e 0x1b3c2aa843712a9))) (q (q (w 0x36a455389649aef 0x1cdc36c871b0e4a 0x1b8c53b4aa79aee 0x394094815f154e) (w 0x33fa0afc9111252 0x35d431b88db16ae 0x366c39986f512a2 0x1ce41c788f705de)) (q (w 0x57c2b589411ac6 0x35746e2894510fe 0x24446a9896101ca 0x2b741ca8d5482bf) (w 0x16742ec887f079e 0x35e44b28c150a86 0xf7c4ad88ab07ba 0x36344944a7786d6)))) (q (q (q (w 0xa3c1334a7794ee 0x6640a88d3302e6 0x150c367859d10fe 0x259407587250e6e) (w 0x29dc39c8d79150e 0xf7c4ad88ab07ba 0x29de4b0894907b6 0x37243b7807f1281)) (q (w 0x43c2eb887f0332 0x29dc60a85570a86 0x1dbe4a483df07ba 0x1f44a08d090501) (w 0x295a140c12100fe 0xc5438d8a5786d6 0x41447b82ef1ac2 0x29de090814901d6))) (q (q (w 0x251453b81751b15 0x167455a89650502 0x5d61ef83dd0a86 0x1d5451486ad07ad) (w 0x29de2c885368503 0x25140ba85751409 0x3940af89490ede 0x57e4888d5312c2)) (q (w 0x359a0bac4d30bbd 0x17c42f784d30af2 0x1bd44a885430b3a 0x21fc0d883df07ba) (w 0x354c4b0815f129a 0xbbc6cd8d6c8edf 0x1e1c2bc80f11282 0x16642ce88130bde))))) (q (q (q (q (w 0xf745438cf70a86 0xf6c008800707be 0x148c4a6847508da 0x253443f81b10ede) (w 0x24446a9896102be 0x17bc2518db2800f 0x14d437187330bea 0x15c40808a770a6e)) (q (w 0x6c400389450dee 0x253443f80e512b6 0x229c6b8400782be 0x1ce23b7c39d12b2) (w 0x6946de4a05972a 0x17ba53bc56712b6 0x29dc4a44aa78372 0x57c4a680e5000e))) (q (q (w 0x3962dd8d3e800f 0x1afa0afc5c30be1 0x6942f84a7785ca 0x27d467f859d09a6) (w 0x15e42b3894907ba 0x1cca5abc571128a 0x1bd433d8b959b36 0x2d5c31b895105de)) (q (w 0x305648885791282 0x236c60a834111ed 0x15e44a08b570c7a 0x305600f8d4896af) (w 0x17d439384f909da 0x33de4ad867b0e66 0x101429a4d098dfa 0x6946844d33820a)))) (q (q (q (w 0x6942fa4d0996ae 0x17d42698cfe9a7f 0x16ec2f54d49834a 0x357627f8d3e9aa7) (w 0x35726b1c5190a6d 0x23c2344d6796ae 0x250431b8d489adb 0x2d5c68489511ace)) (q (w 0x352600f8d7e9a13 0x30526b3c67b1945 0x352260ac4ed12b6 0x14645bb4d4992b6) (w 0x35c62d98a8e96ef 0x2f9a6bbc0670291 0x2f9e4a283db07be 0x25446bfc67b0c2d))) (q (q (w 0x28431b86350076 0x14144a08cff138e 0x5b414584d309fe 0x6c40b58db70bea) (w 0x2d5c5f3800710fe 0x16742d98da0938f 0xf746b0871b0b26 0x305428b800707be)) (q (w 0x23dc0cf8db70bea 0x271c4888b571a12 0x12fc2608754938f 0x2f9e2db8d4896af) (w 0x1cca4e3c9c710fd 0x127c25085330dc6 0xe741944d098dee 0x363628d8da89b17))))))))) (q (q (q (q (q (q (q (q (w 0x1c6460a87271a31 0x271c4b086ef1a7e 0x1c2c98c149a33 0x34fc68c86d90dba) (w 0x305425f8be6982b 0x15ec69f84f91a7e 0x28624e3c9c712c2 0x19746d74be78a3a)) (q (w 0x2d544a645698ad2 0x15a44a4865d138e 0x36ec4a84b558afa 0xd0c47b87190de2) (w 0x25046a5834911b6 0x1c0c4aa4b5596aa 0x19144aa4b5596aa 0xf7c1ee8ab512ca))) (q (q (w 0x271c4a6856d1292 0x19161a188f716aa 0x2d5627e809701a1 0x2e2a60ac38f148d) (w 0x1af268cc725071e 0x1c2c6d14d3f89d2 0x25644538c289a97 0x25660758a9a914f)) (q (w 0x5b2614c07f0291 0x34ca6cbc1af01fe 0x85c3154d338aea 0x3ac0808b5a9b53) (w 0x61c1df8add02da 0xf6c4ad88ab0332 0x43c55a8965000e 0xf742a1859d0aae)))) (q (q (q (w 0x21fc1ef89c7129a 0x1714554896496b7 0x7e41a285931252 0x1aac6a486310a36) (w 0x15ac2158cb509d2 0x1c3c4a08681011e 0x236c4aa86350c6e 0x1b346ba86070e36)) (q (w 0x1c1f083db07be 0x24441778b5b1292 0x36ce33b864512c2 0x1ce443f8d4b15b9) (w 0x2d6c4a4895b1156 0x14bc0cc8c7496b7 0x1c1ed83df10fe 0x1bdc6cd873a98eb))) (q (q (w 0x25126a5c91105de 0x31d66d98d4b18ea 0x35d40c8826b114d 0xa4c1e783cd0626) (w 0x358443f871f15ba 0x271c4a6895b1156 0x2d6c4b2839d05de 0x244432289611b66)) (q (w 0x1ce2322cc7506d6 0x36cc32289291ab2 0x27dc3b789648c8b 0xe3c07f816d031e) (w 0x244432288f7000e 0x4142b08a5a8edf 0x1dbc6cb8928914f 0x191447b8007071e))))) (q (q (q (q (w 0x21fa003c95110fe 0x2e52322c007182a 0x244432288f705de 0x1e003867b0dea) (w 0xcd2322c51b160d 0x146c2a9476f872a 0x21fc0d6885a9223 0xf6c1ee844909be)) (q (w 0x296e19d88da938f 0x184a4e3c9c71b91 0x1b5437386191b12 0x2d6e19b8006960f) (w 0x271a5bbc0f716ed 0x271e4a08d8500ce 0x185a5cac3950799 0x1bd45074c758cfe))) (q (q (w 0x356632185fb1a97 0xcd26b0c33d12c1 0x1c9468a4d858e26 0x35644aa4d158dea) (w 0x318e63186069ab3 0x23dc4b08d7511b5 0x1c19b833d0676 0x35666ac89511b13)) (q (w 0x14ca52dcd7514b5 0x6c42f84d758dee 0x2d463898b509b2f 0x259461bc70d186d) (w 0xf742a18ab50b3a 0x25344a4800707be 0x25426cdc5710ac2 0x134c67f840514b6)))) (q (q (q (w 0x356400381a50bda 0x2d6c47b8da51b36 0x35242e28da094b7 0x1ccc2ce84cb0946) (w 0xf7c1ee8bd50ea2 0x1c94003870d1ab2 0x2d6e00383bd0dee 0x259455a8dc51291)) (q (w 0x25341ef83dd16b6 0x296e0038d6114b6 0x236c31c863d1abd 0x296c19e833b12c2) (w 0x320252dcd59000e 0x4542ab4b5b8b7e 0x3467b85671292 0x21fc0d8831f0022))) (q (q (w 0x36244a886f5000e 0x11b42cc880b0f12 0xf6c4a6852b08ea 0x3652d894507be) (w 0x466c48d1512a1 0x63c0c88d6b0291 0x14bc07583391252 0xcec46d89c707b6)) (q (w 0x259455a89490256 0xf7419e89610022 0x2514006800707be 0x6646bb446d94b6) (w 0x11b41e983110466 0xcec46d83391252 0x21fc1ed852f01d6 0xcdc47b8a5b128a)))))) (q (q (q (q (q (w 0x259455a89490256 0x341ef83dd0022 0xa1c0f8446d800e 0x18540b9804108eb) (w 0xf4c2fd864306d6 0x33fc2ee867b12aa 0x356423681450ad6 0x3ac19d83391252)) (q (w 0x21fc1ed852b0a5e 0x296c4a286f5066e 0x444b28ab51292 0xf7c1ee8d8912a2) (w 0x18520a2c007001a 0x190c04a803d03e2 0x134c4aa80d10bf6 0x35640a3856b19fe))) (q (q (w 0x259455a89490dea 0x19ec15e83dd0022 0x514165885b035a 0xcec46d83391252) (w 0x346c4895110fe 0x11b61ef8007066e 0x6b42368a9d138d 0x4ac0a282cb10b6)) (q (w 0x444b28ab51292 0x3429780eb10fe 0x24a41ed83df07ba 0x236c19e89610672) (w 0x296c4a280070676 0x147c0aa80e8801b 0x116431486971a92 0x8541ec80f50292)))) (q (q (q (w 0x1c442008635065e 0x10244ae89550bf6 0x18e44a8863d1282 0x258419d88db001a) (w 0x35644558007067a 0x18bc22c8dc88023 0x1c4431a8a5b128a 0x10244ae89550bf6)) (q (w 0x18e44a8863d1282 0x258419d88db001a 0x35644558007067a 0x4643f81990022) (w 0x252431486951a9d 0x15e42b58455129a 0x255438885fb0022 0x18f431c894112a2))) (q (q (w 0x258446d800d0c6a 0xf746ac833d0676 0x1ee2006c00707be 0xcd2008c4e5100e) (w 0xcaa0a2c70d077a 0x8c41f415593a2 0xcbe4c2801f0032 0x2c041be83b705f9)) (q (w 0xbf617182d904ce 0xdf621b80a51461 0x116607a80fd107d 0x2b7434c82d30d6d) (w 0x1c24314446d8e72 0x18b438784388f13 0x160c23b485b8c56 0x1c3c637487f8936))))) (q (q (q (q (w 0x1a54384863092ab 0xe841d18a4c92bb 0x28c602081f0938f 0x1b8430a8765050a) (w 0x296e33d8a470e66 0x257a637c38f10f9 0x2b746514c818bf6 0x3bc3b64cf784ce)) (q (w 0x146c6b84cff81da 0x1b8c36e83849a93 0x139c279801e9a9f 0x13ce1da8d0e89cf) (w 0xa34687c35904cd 0xc526acc7370e66 0x146c6814947928e 0x4845324d038e16))) (q (q (w 0xbcc01987609abf 0x14a418a831905de 0x4ac2b385508ec3 0x32063248c809ac3) (w 0x1b846b5c3890e69 0x2fec0f04d718da6 0x1f043b487ab0226 0x14c2a34d898f8a)) (q (w 0x108a6cdc1130656 0x169454c4da18956 0x16944e04a99873a 0x33c0b280ca9b4b) (w 0x70c0de8d388197 0xd94411877282cb 0x182c0b2849700e6 0x2c00288bf180a)))) (q (q (q (w 0x1612481c3037a 0x2e62124c6771809 0x22bc45f84978856 0x8a411c63d0c72) (w 0x319c200851d15d6 0x1a5c33d86150c26 0x208c21582150c52 0x22fc2fd8711118e)) (q (w 0x18f445788c30c72 0x287650e85449047 0x230a575c5fb18bd 0x1c3c66f4c058856) (w 0x36ee0338c3e9b67 0x6400f80230375 0x7b60f68ad89b7b 0x2cca6e2c39517d9))) (q (q (w 0x373634a8dc98e12 0x230a6e7c77700e5 0xe544688dd19b9a 0x228c6a08aa91ba7) (w 0x227c0e081bf067e 0x6444274dd5866e 0x375e26985030bca 0xdf26ecc36b0e75)) (q (w 0x17ec62e437d80f2 0x171c2e68dbc98bb 0x49450c4dbd918e 0x3776265801e9bb7) (w 0x216a65dc2091975 0x177a6efc62d097a 0xd1444b4de18882 0x379615e8bd89bc7))))))) (q (q (q (q (q (q (w 0x22fa69fc69b1a7d 0x29026f3c6391a2e 0x18dc0b24a418af2 0x37ae0d888729bd3) (w 0x290445f8de9115d 0x2a126f5cdeb1a2e 0x1c6c6f54ded86d6 0x142c0e181c10d9a)) (q (w 0x20843f584229bd7 0x27042d284b10b3e 0x142c128800b0a8e 0x167c538881e9bdf) (w 0x944007800b0b4a 0x12945c584188017 0x3e2918173007a 0x30fc5ec82cb0009))) (q (q (w 0x106c23186350cae 0x37bc00585431bae 0x14fc0a4857f087e 0x1645d850b0a46) (w 0xb2c457808b109d 0x19c117822b0c7a 0x228c091800f000a 0x1c6c0df831f0672)) (q (w 0xc4c1b581c30d9a 0x375444d8873037a 0x7044668deb0a16 0x379c6f283d6800b) (w 0x227c1a58d41072a 0x1b3438d8897000a 0x6f4189836b0386 0x23342858dd51136)))) (q (q (q (w 0x2ba46e940058382 0xd1444f88a31a82 0x226c0df80050676 0x70418b40059baa) (w 0x2e6ea889b037a 0x21cc0cc800501d6 0xff43f187d6800b 0xd1c002422b86e6)) (q (w 0xe546e688d084a3 0x226c0df8d4115d2 0x94445188c31baa 0x94419e889e84a3) (w 0xdac39b4005800a 0x213e371853a84a3 0x17ba45dc0eb16b9 0x2eb2538c1a50b86))) (q (q (w 0xb445b44b5d8d3a 0x5226e9c08917b3 0x183445f4dd7811e 0x1ce452383eb0cee) (w 0x6f452b86e30a76 0x22cc37b836b0386 0xc4c18b80eb000a 0x375444d81bd0382)) (q (w 0x70e25f85f4800b 0x166a6f2c71d0d99 0x1b0c55a4de78922 0x2e0a6f5c4af0956) (w 0x134c2f24def8602 0x34163258d049be3 0x22fc457863b02c9 0x15b438c86550cba))))) (q (q (q (q (w 0x1bbc00288b70e0a 0xc5a6f9c349112e 0x226c0de81c1180e 0x157c28a86ef1baa) (w 0x1445b8df31166 0x37d620d84649be7 0x227c0e081bf169d 0x22bc50c88c2969f)) (q (w 0x36f42a94df78c6e 0x2d3e00288b7169e 0x19c44b8639187d 0x37cc46681490676) (w 0x30fe00288b70256 0x22dc0b28c05115d 0x4ac2aa8df7000a 0x1445b8a79169e))) (q (q (w 0x1bd445f86d50d9e 0x37cc466831306d6 0x1bdc45981bd0382 0x23320b2cdd51136) (w 0x11925a7cdf31bd2 0x2f9a602c409010e 0x146c6ee4be7823e 0x2e3450c855114de)) (q (w 0x30145f381bb0252 0x1c3c2fd842b0c52 0x6ee00288b7118e 0x43c095832b113d) (w 0x1445b81c1037e 0x22fc0dd88ae980b 0x37cc46686390c7a 0x68c6dd81488377)))) (q (q (q (w 0x36ec07583169b77 0x226c0de81c10376 0x6ee4618de31baa 0x2e2c11786e51045) (w 0x19c19d88bf112e 0x22dc0df8149187e 0x2c0758165000a 0x23340de831306d6)) (q (w 0x7046ea889b1be6 0x2e44f88730332 0x2c1439a41bf9a82 0x375444d81bd0382) (w 0x9fc17548238d02 0x13f4153873910e7 0x18c10c838b16ce 0x1b942aa83350676))) (q (q (w 0x1a0441186e10dc6 0xe7444f8dbd0e26 0x22dc4638dd111a2 0x6fc1ca8165000a) (w 0x2a10cc1bb1146 0xe545f788d1073a 0x8640df81bb1146 0x2e6028005116e)) (q (w 0x1ce20ddc0410825 0x19ec18981bf86d6 0x22cc4578de9117e 0x70400585610ad6) (w 0x233400288b7037a 0x2e6ea889b1be6 0x866341869509e5 0xe2e34084f90d7d)))))) (q (q (q (q (q (w 0x1cd2411c56b1431 0xdac3718b8b0492 0x301418981650aa6 0x1445b81bd0382) (w 0x2c31a8dd51136 0x59438788c282cb 0x230a0b2c005116e 0x2c5a788bf0c86)) (q (w 0x1584459856b115e 0x2e0b28005116e 0x5960db85050be5 0x1445b8a791b79) (w 0x6f4189836b0016 0x160e08dd51136 0x1142005c38914f1 0xf843ff41bd80ce))) (q (q (w 0x9261f087f68383 0x17e22f9c3e10ff5 0xf843fe45f987c2 0x1fde3778a2887c3) (w 0x2dda3fdc6f3199d 0x1bfc45347fd8aea 0x225e2b58be68fff 0x188a44dc5791255)) (q (w 0x1c245e446238e06 0x228e37a8d66913f 0x255a453c7131a75 0x4cc1be48af8af2) (w 0x21fe333887e86fb 0x34a2459c64f1975 0x1bc452d48b78036 0x230e36c8bcc917f)))) (q (q (q (w 0x33f2463c6f91979 0x193c23648cd8336 0x18b436d863088db 0x124e24884928c5b) (w 0x32e2318c655117d 0xfc66e48bf8e16 0x18e44d248d188ca 0x255e0ea8a429257)) (q (w 0x2b1467f8be10a55 0x113426d84d500d6 0x296e00280ef0892 0x2c162ca859708ed) (w 0x1ce462786e30c21 0x1846085838f0e6e 0x1a7c5a7c023197d 0x8fc11e845d0d7a))) (q (q (w 0x10425181f3082a 0xa2429b853b04ce 0x1b8c3948727038a 0x298c62787390cea) (w 0x42e37b810b071e 0x237211ecb8911d1 0x18dc11fc9131bda 0x2dde2f986cc88bb)) (q (w 0x34b25e4c1dd062d 0x67c0b94bcd800a 0x1a5c3114be18eae 0x298a602cbf917cf) (w 0x128c39c4c3f8e4e 0x14bc67f8b049973 0xc9a65dc00515a2 0x31b21a7c34d069e))))) (q (q (q (q (w 0x26a46354c6d8e4a 0x1c9438686ec98d7 0x1a0c1c68738997b 0x32fe3268464871b) (w 0x16ba667c63911e1 0x57240ac7c3102a 0x33f60c5818d0332 0x34a608882f70655)) (q (w 0x143ad878301e1 0x34ee13581e29a5b 0x2daa6a0c6a30eb1 0x2dae38486330ce2) (w 0x182c303827506c9 0x8c4284d678d8e 0x36ee436801f0032 0x34b20e1c1c30bdd))) (q (q (w 0x17c26dec1110226 0xa2c6874dd189f2 0x28fc0b5816d056a 0x13c08b428b830e) (w 0x154215ac329064e 0x1542687c05f00c6 0x1d0a6eac05500b2 0x1d126eec71d0b52)) (q (w 0x1fcc2114de3939e 0x16a42d58a4c9bd3 0x18dc2244df3800a 0x179424885e29bef) (w 0x2c4e0028b129bf3 0x1d6a4a5c0051295 0x14009475b800a 0x1d7e002875e8027)))) (q (q (q (w 0x1db2562c0051589 0x143b1476d800a 0x1da600287688ec7 0x1f1a3e2c0050f89) (w 0x143e047c7800a 0x1d9e00287668f83 0x94a3dec0050f79 0x145d44253800a)) (q (w 0x31060028c409753 0x293264fc005193d 0x1464a4a4d800a 0x30ae0028c2a992b) (w 0x31625f9c00517e5 0x141fd4c59800a 0x31460028c5087f7 0x1d824e3c005138d))) (q (q (w 0x144a34761800a 0x33fe0028cfe928f 0x2652002c0051b11 0x25ea6c4c5770ac2) (w 0x43c2a24dfb8ada 0x1da43dc82029bfb 0xcec04789149bff 0x380e3e8880e9c03)) (q (w 0x191c62e4de79bce 0x381632b8aae98bb 0x10843488763106d 0x2932703cab50966) (w 0x37ea164c8010592 0x238a6fdc7151b12 0x1ae2704c98d03aa 0x1dc2144c28904fa)))))))) (q (q (q (q (q (q (q (w 0x1da43d64e0b8eb6 0x16ac3a54e0d83c2 0x38462d2874a9c1f 0x212a40ec6cd103a) (w 0x267c0118019003e 0x1a0427a86b49c27 0x385e3b684769c2b 0xf3c1e983971929)) (q (w 0x135420e84489c33 0x1c4c09885529c37 0x19ec35f4e1d8a3a 0x5c40bb81729c3f) (w 0x38860ea831682ef 0x2a525aecb5d1665 0x159c2fa4a958dca 0xa340b94e238372))) (q (q (w 0x71c58b428f851e 0x39c2c8815c962f 0x4a46ea814881cf 0x343c6ea8a0a8b23) (w 0x4ac5a84a0b8252 0xc540178e0c96a3 0xc443074d0f8626 0x37561f886370a5e)) (q (w 0x38362d5841d0a85 0x38962108cff0be5 0xe4a519c75f1465 0xc4a713c25504be) (w 0x15ac54e4e2983b6 0x38ae06a8d2c953b 0x38b62d1859f0ff1 0x17b214cc2990d21)))) (q (q (q (w 0x1c2c66b4e2f8942 0x385a718c01917fa 0x15d429a4e3387da 0xda271ac4070206) (w 0x2bca71bc6e10dd2 0x18ca71cc3170d92 0xb944764e3b8416 0x1ad271fc6391c7b)) (q (w 0x3906337867109fe 0x390e30981bb0c29 0x1ce271ec63d1c79 0x191c6df4e458cde) (w 0x36fe339866f0df6 0x391e33786751b21 0x26a2724c0590871 0x7340ea8e4b8c2e))) (q (q (w 0x18a40fc8455045a 0x19cc33786710c56 0x2f1e3888bc688ab 0x18aa726c0eb1485) (w 0x39464d48e4f8c86 0x18a2729c1d50465 0x19c472ac62b00c6 0x1fb42114e578ce6)) (q (w 0x1be439a4e598ff2 0x385a72dc66f0cea 0x1bec3094e5d8226 0x397e339866f080a) (w 0x8cc22881cd16e1 0x248a5b8c6730cde 0xcfc4844e618672 0x398e15e822d03aa))))) (q (q (q (q (w 0x397a732c0f70fb9 0x1c243a84e5f8cb6 0x37a63b68de89ccf 0x1d72734c7c7191d) (w 0x104a3aec3350836 0x7544844e6b807e 0x31ac0378e529cdb 0x18d4326864312ea)) (q (w 0x39be244848508fe 0x18ac4d486cf0c29 0x8cc0fc81cd03aa 0x38f40378e718462) (w 0xba46dd866f057a 0xd1c4dc82e511da 0x121424486731362 0x39c271ec67108fe))) (q (q (w 0x39c6339866f0ce2 0x39ce30a8a310c25 0x39d6339866f04b6 0x19bc33884530d69) (w 0x14e456989849cef 0x1ad4720845b1c26 0x88452180eb1cee 0x122417288ed0cde)) (q (w 0x344c4c9847f090a 0x19c43398e3d12ea 0x31ac731841b1362 0x1c2449189bd1cea) (w 0x18b436786dd0e22 0x19cc73883090c56 0x19c423f84850912 0xaf44d882e511da)))) (q (q (q (w 0x395c19c821688b7 0x26a430a86cf1c7b 0x7e411681cd03aa 0x19bc13082bd08b6) (w 0x19cc4d882e511da 0x1b3c71e862a88b7 0x116c71f89a91cea 0x26e4184826105ca)) (q (w 0x19c433989b1068e 0x38f6076898488b7 0x36ea71fc2490d99 0x11fc15e82e91cde) (w 0x23b44d88489090a 0x4442a2445b88b6 0xb96172845a9c83 0x6c030805d19f9))) (q (q (w 0x17c02d8cfc88b7 0xb944844e638036 0xfc44d442e5867e 0x19cc33886229ce3) (w 0x1bb437f89849cef 0x19cc33a85090a16 0x19bc28286b49cf3 0x96c17282eb0ce2)) (q (w 0x1745704e7b84c2 0xfc47254e7d80c2 0x2422725c66f07d6 0x14bc0768e7f866e) (w 0x135423b8ac50eda 0x392c22484db17d2 0x1b40e68561130a 0x18f4118822d00d6)))))) (q (q (q (q (q (w 0x256c332842b12ea 0x15d44c24e4b8836 0x12144c9843915a6 0x26f47258ad38836) (w 0x39ec4cf88ed057a 0x85c0fc8e771372 0x19cc31582611cae 0x152c5964e4b8ce2)) (q (w 0x121433886750872 0x19c433a8b2e965b 0x242417d8e78965f 0x26a431c845505f7) (w 0x150c28589851b7e 0x19c43398d131326 0x85c7258b2d165e 0x19cc338862b1cae))) (q (q (w 0x39dc4dc88ed057a 0x2b4a22ac41b04c2 0x26f41e085d308b6 0x115438487110e1e) (w 0x984244848504ca 0x115673d899f05ca 0x6360c6819b02b9 0x6c02f805b0316)) (q (w 0x1c3c1e082170ba6 0x18a431687890e22 0x122424282650ce2 0x96c1758e7b0ce6) (w 0x39f2569c2e504c2 0x6c030805d031a 0x98413283c10912 0xfc07083e4831b)))) (q (q (q (w 0x43c0c38521165b 0x68404584691676 0x7e40c6885b0a06 0x19c429f8abf0ba6) (w 0x19cc24484851196 0x96c1758e7b133e 0x2b4c22a841b1276 0x9941e08923137a)) (q (w 0x36a20c6c2e504c2 0x6344c9870f086e 0x2b4c33982610ce2 0x185c37d8e6a831b) (w 0x24240ea89a91cea 0x4ac0d08149066e 0x8c41168067039a 0x11fc21589750c7a))) (q (q (w 0x26e447682bd0cde 0x98412d82eb1cee 0x7e4569845505ca 0x19cc0c687110c56) (w 0xcc40c3485b8ce2 0x6842348521165a 0x140c465808b0246 0x984172825b05d6)) (q (w 0x395c42d85d30872 0x19c40c687110c56 0x39ec3398489090a 0xbea0c6cad308aa) (w 0x26a431c822d03aa 0x150c28589851b7e 0x121429f8b2f0872 0x395c20d8e771372))))) (q (q (q (q (w 0x19cc384862b03f2 0x3d41f242fb8ce2 0x216e0d6814901fa 0x8c4033812b1122) (w 0x264c21589750c7a 0x395c0fc821705f6 0x11540c687090c56 0x19c473b89b915a6)) (q (w 0x23b415e86731196 0x984172825b05d6 0xcdc7298908831b 0x224442d806705f7) (w 0x23b415e88cb0256 0x190c4d4863505d6 0x634172826104b6 0xe3c4484455886e))) (q (q (w 0x32ec55fce451212 0x1b426d84d5158a 0xfc4226844900d6 0x159c4cf8561130a) (w 0x256c332841b08aa 0x19344ba863511da 0x11560c686431352 0x2b4e11681d51cfd)) (q (w 0x18cc0fc89a9057a 0x1c44339867108aa 0x23b40c686350c86 0x26a417d88ec88ab) (w 0x2cb61b58e4685f7 0x1b2c1798a330a8d 0xcdc4848b2d0626 0x385a597c31f12b6)))) (q (q (q (w 0x3542488583095a 0x14ac2a185470892 0x199428583f10a5e 0x39b45974b3b92b6) (w 0x1b459d8985066e 0x106c21c804505f6 0x25d447682bd090a 0x2b4a17dc9931352)) (q (w 0x115417d863303f2 0xaf433986710e22 0x26a4326863511da 0x224217dc18d0c86) (w 0x2afa22ac67514c6 0x19344ba83f108ba 0x190c4d4864b1372 0xc4a4dcc8ed031a))) (q (q (w 0x2b4e17781d5165a 0x17f44de8b951ccd 0x24ec15e86710cea 0x2cbe17282fb1246) (w 0x2424597836b1cb5 0x248c4dc898515a6 0x63432189a905f6 0xbee327818d91da)) (q (w 0x1cca4dcc36b1b21 0x19bc33a8ad38dee 0x19cc3388bc6965f 0x2e5659483269677) (w 0x3fc4484bc783f2 0x8de11b818c9a27 0x1cea6d4c3410319 0x7e43158e478d9e))))))) (q (q (q (q (q (q (w 0x19d41e68adb06d6 0xaf4339866f0ce2 0x1d62725c2e51276 0xe541ce89bd0e12) (w 0x2422729c6710cea 0x24ec7298da91c96 0x36a60c6864f05ca 0x392e491864f1675)) (q (w 0x29726d4c18d1b52 0x394e38489bd073a 0xbec59d862b1246 0x19c403184371326) (w 0x634172893b0ce6 0x396e20d8da90b3a 0x39ae3d982710f79 0x26f2736c5cf1b51))) (q (q (w 0x24ec7368abd957a 0x7e46d4859d05ca 0x1c3c33886730c56 0x396c21c8e4b05f6) (w 0x38ea725c18d090a 0x38ee33986710e22 0xbee33882fb0c59 0x7e411c87891579)) (q (w 0x19c471d892305f6 0x634172893b0ce6 0x399211ccda90b3a 0x394c31542fb8206) (w 0x2cec4c98923046e 0x106c725864d0856 0x6346d4859d0472 0xb9449d86730ce2)))) (q (q (q (w 0x8de19d8922831b 0x26c211ccb850a75 0x1bd439d418d831a 0xb96337867506d6) (w 0x2af61ce8cf91379 0x150a59dc02f03bd 0xe5455e4b858a22 0x182255ec6710cea)) (q (w 0x26f26d4c27104f2 0x2af655e839d0e16 0x38ee1b6836f0f8d 0x1852725c08b08cd) (w 0x15ac7254e538df6 0x28e63af8a389c97 0x1ca72dc1d30465 0x3d43ee4e0b9c16))) (q (q (w 0x39b61d78ab49ccb 0xf4273bc1250aa1 0x346c0a44e79831e 0x3b45194d1b8aaa) (w 0x39fe3e3883c9cf7 0x26c2740c0630875 0x3a0e33986710c46 0x2612742c1d50625)) (q (w 0xfd43054e878ffe 0x192c4d84e8983ae 0x17421d4e839d06 0x3a361f8852e9d17) (w 0x8ca747c7671055 0x2d12748c1d1058a 0x2d1628c8303025a 0x3a4e0eb83f90c15))))) (q (q (q (q (w 0x136c22884950bcd 0x303637b8c0c9d2b 0x31fa3e5c75f0f95 0x7fc3b14e978732) (w 0x19d457d4e998f82 0x322257dc70d0ce2 0x29343cc871f05e2 0x32264ad86650fa2)) (q (w 0x19cc33786f50c35 0xd4e1a9814c9d37 0x26c274ec7bd0f65 0x3a741014e9f8e1e) (w 0xe7c1cc87c49d3b 0x2ade55b82989d43 0x8c4089802b0ec5 0xa7c1968d29045a))) (q (q (w 0x1f0c41a86910532 0xae4ad86650ff2 0x39c63218e710899 0x21b41658e6f1361) (w 0x19c435b86bb0a0a 0x26c2737c18d0cde 0x39bc35b88ed0c9e 0x24240c6866f0ce2)) (q (w 0x11564cf893b08aa 0x5ca4acc36b12b1 0x73c750499f8142 0xb2c03783cd0466) (w 0x3a8e01c85349cdf 0x2242752c4b308ed 0x357a753c66f1b1e 0x3a9c22a4ea980ee)))) (q (q (q (w 0x3a9e135831288ab 0x140c2f2819110d9 0x21b2755c45509a6 0x1f72756c5e509be) (w 0x21b401380a5029e 0x1d7c57081871122 0x37e441a818f0322 0x2ad4259802b0d22)) (q (w 0xebc3a58a8b03f6 0x43c0898111172a 0x248c1e08abb073a 0x99413083c3066e) (w 0x12142ea85d312b6 0x26f42d2853f0912 0x24ea2e9c8ed08aa 0x1ae22e9c5d3067e))) (q (q (w 0xd042e94eaf9d56 0x1ae432689b08ba7 0x63433786711d56 0x182a755c4550b4a) (w 0x26a458481d50886 0x18a4319864303f2 0x1b0420d89b10e22 0x19c41d78747156a)) (q (w 0x3ac622a85a50ce6 0x2614759c3f11225 0xf1c68b8b2f1352 0x3ac435d84d30bca) (w 0x19c433a8eab12ea 0x26f42d2818d0cde 0x23b42e9890908aa 0x3aae0cc8890965f)))))) (q (q (q (q (q (w 0x174c7418b2f0695 0x19847574b2f8786 0x3abe0c6866f0ce2 0x1d7c1b781d90625) (w 0xa7c10187b30f7a 0xe7408881130e96 0x19941778abb15d2 0x11542d28c5712b6)) (q (w 0x26f4597821d046e 0x38f20ecc5d31212 0x73c4d480051b7e 0x2a6c189802f03aa) (w 0x26c4177895b0cca 0x1f040888ba8846f 0x7540e78975000a 0x2a6c1898237005e))) (q (q (w 0x11542d2895b0cca 0x8de1d183a105de 0xe5411b836b07ad 0x174c48489bd031a) (w 0x8de0ec893b0346 0x74c4d48c490bbd 0xac703864309b6 0x12cc316864d12ea)) (q (w 0x2ad44d881110836 0x2a2c19481f903f6 0x8dc56d83af0e96 0x19c419c892305de) (w 0x11544de85a512b6 0x76449d85d31212 0x76449d834511da 0x76637a8e748057)))) (q (q (q (w 0x8de3148e570871 0xd2a2e9cafb0055 0x3a0c55f8afb8612 0x399c4d84b2f8ba6) (w 0xac33886750762 0x395e10f8ada9b7f 0x391e1b58e470e9d 0x8da597cdbf165d)) (q (w 0x1214338864f0e12 0x14fc75789b10ce6 0x24ea11bcb2f0056 0x8de5978237068a) (w 0x167433883950ea9 0x4443e582cc9b7f 0xa5413581910226 0xf341e78adb0652))) (q (q (w 0xc54189802f1b7e 0x248c177802b12b6 0x2cbc10e8abf0ba6 0x391c22a893b046e) (w 0xac33786710cea 0x1d522e9c2370b3a 0x8dc2ce85d30762 0x322a015c6710056)) (q (w 0x8de189822d05da 0x5243b185611c79 0x3ac4ad806700d6 0x76432189b08ba7) (w 0x24243e5c1d51352 0x2c4a597c8ed066e 0x1b141e482c5095e 0x26f45978313046e))))) (q (q (q (q (w 0x264c389812b0cca 0x242422a83950056 0x33e4476893b066e 0x264c38986710cea) (w 0x2cbe19d83950056 0x322e338867519f1 0x26f459487cb0625 0x264c3898c8b0f97)) (q (w 0xcdc4848b2f0056 0xef43e54cf991da 0x2cbc19b890919f2 0xa623e5c33b11da) (w 0x18cc41e841b18ca 0x1d2c0fc82250f8e 0x322c4de8b9518ae 0x19cc33286710e1e))) (q (q (w 0x11540158993157a 0x2cbe4d882bf058a 0x1cfc38585cf19ad 0x2a744ba8b2f0782) (w 0x344c43683cd024a 0x9841e7818f0322 0x264c55e845504ca 0x24ec3e589230056)) (q (w 0x2b6c10f8312965f 0x335e17783cd18cb 0x264c55e8b2f1212 0x24ec3e589230056) (w 0xad4009878e965f 0x13c06a802f19f3 0x2a6c4e98adb0626 0x256c1a0890905de)))) (q (q (q (w 0x36fe0158993157a 0x1f2c4918b2f11da 0x2cbe19c87cb9276 0x2cc3ee8b4d1121) (w 0x2a740a4807f010e 0x63c24282610ad6 0xe841d187bc9c7b 0x322c0c989bd0f42)) (q (w 0xac4c983950cca 0x322e01589931d3e 0x14a430d86fb1309 0x1bc2ef845107d6) (w 0x38f44ba8c8b09be 0x264c22a86730cde 0x3ac47683950056 0x19bc33886ba9917))) (q (q (w 0x322c2f284d3031a 0x73c4d483c308aa 0x49418981cd03aa 0xcfc48482ef1536) (w 0x264c3e58b2f1246 0x1f2c1a288ed0056 0x18ac20d8e70965f 0x7e44d8870f0c66)) (q (w 0xac4c986730ce2 0x38f619f87ca9917 0x3942723c1af1121 0x7e44d881d50e1e) (w 0x19c41778adb0626 0x398401589930ce6 0x24244768b2f0f96 0x1f2e3e583451c7a)))))))))) (q (q (q (w 0x7e44d8870f17c5 0x2fca597c6730ce2 0x19941e8826d057e 0x2a744364be391da) (w 0x2a7622a818f0322 0x2af4597834f17c6 0x242468983371246 0x394618387dc9c7b)) (q (w 0x10dc0c7889117be 0x1c3c31983d110da 0x322c4d8822500de 0xdac339867103f2) (w 0x248c55e88ed0f96 0x344c0158993066e 0x1ac0368a389a27 0xbdc5f183cb0462))) (q (w 0x344c1968327069e 0x2af447687cb12b6 0x264c48483371246 0x38f44ba8e870056) (w 0x24243e5802b1326 0xd040158993024a 0xa399212 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(3,1491011),(5,13758898333),(6,67),(7,75565132589844066395652181),(8,10884011393588319059984),(9,1805979735667294212),(12,1053962173398220933),(15,1053962173398220935),(17,1053962173398220947),(18,85771705958532),(21,15771435095),(65,7969916788280344584325),(101,62870636581021727692275848),(102,7674638256168252850309),(108,155037179535383),(114,1148541614467653792),(115,116010960257179),(133,125358621237405),(162,1148518522240155798),(170,423386197419933718),(175,140202833739936),(178,123709958062225),(186,114905475432540),(187,1004406081533935756),(198,1925297),(211,1026926828717899792),(221,954875284611965093),(222,617050328923709508),(223,1933373),(224,27112800355),(225,123709555335328),(236,1058473471150293160),(239,10773132750418941878276),(240,10773348923201055662084),(241,10773348927599370608644),(246,1044961022799421613),(248,810742502202318980),(249,1026915284316102788),(250,1026919682362613892),(251,1026919682631049348),(257,1324083581899038726),(258,1324087980348203014),(267,819750800968704134),(268,9408906959361922228386),(269,1035927981531652230),(277,2028429149014349112205922007351300),(283,40877614981342249843050358738004549668),(284,604179122219459154038571679780),(286,1035937876733272169),(287,468429891147571241),(292,26643038307),(296,16779214909),(297,1806001728584532012),(320,77078024011445813049262240),(321,130857454665901),(324,1071984268623061157),(325,579423039746012322716259106964),(327,1067448230181314708),(328,846773498580074636),(332,201218077605937),(334,30239925592079),(341,68009752131199995640807559),(346,10256777048639016419346),(356,144294679032498808326202026140991415001134),(367,8633945523490613641361),(370,15772459069),(380,14905230450026009223186),(381,129206911672454),(382,77077654891907956163715217),(383,9002857884217016221843),(387,6936696433976766767237),(407,981901280825409620),(409,9408879931166014644392),(423,33539064520742),(425,155037179830299),(434,200118431744044),(435,9076770979996205965462),(444,8633945525139679756445),(446,1040449722765156487),(450,1148555360443572414),(453,127558449995952),(454,1482925),(467,9408893426020367302818),(468,106115690905654),(471,69825297276990),(474,9408893424920318804130),(477,70126220906302428157116551),(492,80273342496835),(496,26374602851),(497,887298196832829572),(498,896305396087570564),(499,950348591616016516),(500,124804368744580),(509,25390246441303524251942918),(510,11953940561512800755716),(513,8191327264457543311495),(521,954875284611965060),(522,1026932878649892996),(523,1026937276696404100),(524,1026937276964839556),(529,1468216364308684806),(530,1468220762757849094),(540,963883583378350214),(541,1035941177416278150),(542,1035945575865442438),(549,16779255996),(554,1925216),(556,954849442665644116),(557,8191336262859966857351),(558,4464566969536814161961),(566,8707917172108648792221),(567,1513259508011958288),(570,810740302977540228),(571,15053020595190753755202),(573,923326993851793540),(576,932334193106534532),(579,986377388634980484),(581,119860593524899),(585,468429892288651341),(587,1040457422434017446),(599,572024229395554336),(605,69824827482127),(627,8634089656273023344775),(633,9408911462958328283298),(656,972888030498160785),(666,118761551593620),(670,129756869337236),(680,999917878962077846),(683,5839020054),(692,16711868617),(709,52232909922324),(712,8191327264454791561351),(728,311992929939422362203222278210),(745,540407449103940712818697587667347695542276),(761,27381235811),(764,26106167395),(766,571992890830938160),(776,1099004217455452317),(779,1062977070777794724),(782,1416241616446957777358985134688689933623803908),(784,1076488417469587590),(785,1121527164670107874),(787,7785431311700773118084),(790,1071984270166769830),(792,136904567062696),(802,1108005919353659542),(828,201219084509262),(840,201218077605934),(841,1044961022799618212),(852,1144045712428351662),(913,1819523526945357882),(924,1933500),(926,77077728917578329787441302),(932,572017632124321851),(938,140203706269886),(939,125355601207437),(941,1751936540138848260),(942,609126650398519927660924878935),(943,1769950938648330244),(944,230282539526695494737429979142),(945,1787965337157812228),(946,9187541525778134745284),(947,1751958533056086060),(948,1823994134176776196),(949,3318039),(950,1842008532686258180),(951,9076622340864584368191),(954,3318025),(955,3350793),(958,3350797),(962,3252501),(963,3350805),(964,9408911461862038323398),(966,3252503),(968,16442654804),(969,3350807),(970,3186971),(973,3318043),(974,3350811),(980,3219749),(981,3252517),(983,3350821),(984,3186983),(986,3252519),(987,3285287),(989,3350823),(990,1769972931565568044),(991,14352044320389790793794),(992,1783483730447679532),(993,14499618272979467206722),(994,1819512527466643500),(995,1842030525603495980),(997,129199596355644),(999,3350833),(1000,14794766178158820032578),(1005,3350845),(1006,129202415255684),(1008,3252549),(1009,3285317),(1010,3318085),(1012,3187015),(1014,3252551),(1015,3285319),(1016,3318087),(1018,14942340130748496445506),(1019,140204444582076),(1020,14610298737421724516418),(1021,136903627808916),(1022,125908377215123),(1023,14430150837),(1024,262470492148165809933201719312),(1026,3285329),(1027,3318097),(1032,3318109),(1034,311992929976338370547801489474),(1036,80273342496875),(1038,66463631096967762800802967368812150834),(1039,1837537925454839866),(1040,1769983931044282426),(1041,1040449725517078678),(1042,756685010740740136),(1046,1026900988382969956),(1052,900800198816596040),(1055,954843394345042004),(1056,864771401797632064),(1057,1143994578694602878),(1058,963850593599782998),(1059,819735405523927094),(1060,126453636186244),(1061,1008886589873487968),(1063,1130537661184376980),(1064,657604719426961424),(1069,534850247008262334054359171206),(1070,120411020501192),(1081,7084401001952498221200),(1087,15053034108739421585474),(1088,810728206269186100),(1099,127008023060627),(1101,127008694149255),(1103,1148544913740587177),(1105,15369470139),(1107,7969961830873688367239),(1108,54429382639636),(1110,3984965149811403989012),(1111,125909182521477),(1113,1108012515215138985),(1115,75264118746180302954217619),(1117,118761550553109),(1119,9408893441964896592034),(1121,9261305965378909757502),(1123,9224425981434310017186),(1126,515041091276020755919761637440),(1128,574473094970082794893888102536),(1134,3984965149812410720297),(1148,3837377668281373466660),(1160,9076798003793396162710),(1161,3837377668281373466665),(1173,1035953266741813289),(1185,1026930674324283433),(1187,2150098844208105591415719610859524),(1189,2150098844208105591415721020260358),(1191,8449581680390435315848),(1193,1117012568181407864),(1194,1040449725718405270),(1195,454893802491289620),(1196,103913848496181),(1198,1148545463832068262),(1199,8560329705973257527465),(1201,1116972980930379896),(1203,8449545640046664949916),(1231,505136361888357663348114980996),(1244,137454792908861),(1248,51682885672982),(1249,6383316631413488566420),(1250,1071984270032773325),(1251,2576128490155799620174094440783916),(1252,131401304367238),(1253,1071984270166614182),(1254,137455329976493),(1255,67624126308374),(1256,51682885394454),(1257,34088551882774),(1258,17114693845),(1259,50583374045204),(1260,9408839395470833500310),(1261,17114521813),(1262,10134519894),(1263,8053588008),(1264,130304208306228),(1265,130306355789908),(1266,16577888492),(1267,12147228712),(1268,1053948428495978658),(1269,8006697641899207491636),(1270,119305065365576),(1271,119305065463880),(1272,17114759356),(1273,118761551708341),(1274,51682885673030),(1275,17114300597),(1276,864760404399259712),(1277,1148553160883421371),(1278,17114341557),(1279,136905708339413),(1280,12147687464),(1281,1013428673481703560),(1282,1013428677173018784),(1283,119303454752840),(1284,119303454769224),(1285,8191327264457542975623),(1286,468429892154327076),(1287,1099005867797004484),(1288,977386677893398592),(1289,73753182891143743537709225),(1290,105564458188854),(1291,4295409704),(1292,8523368657784919367830),(1293,135255031472338),(1294,572017632124526614),(1295,7933005284632488460420),(1296,118211795853513),(1297,977386678698704960),(1298,1144033610820223048),(1299,8053489704),(1300,140204109037756),(1301,999917878962102407),(1302,977381180335259702),(1303,572024229194113079),(1304,887308094182588581),(1305,2435213424755130548228),(1306,855770251199168654),(1307,9999908916),(1308,1058403093345476660),(1309,977380083239551028),(1310,10469507112),(1311,999885439275024526),(1312,15101141152),(1313,30240126828564),(1314,1116974629257904180),(1315,1876156),(1316,4295393320),(1317,16442359860),(1318,262470492037476332793191841836),(1319,9408915966558156980386),(1320,1148549309572554914),(1321,16442654772),(1322,1148547662922252463),(1323,16778960957),(1324,16778797237),(1325,144297005506027315841188187230833469628437),(1326,572008835561603134),(1327,1148541612990840974),(1328,468429891147554852),(1329,16778698909),(1330,972863841242349704),(1331,118761551708308),(1332,3624304680),(1333,11342676022),(1334,10469425192),(1335,8560262140434176327816),(1336,17114603736),(1337,7181090856),(1338,11342381110),(1339,1062977069368484009),(1340,1679548),(1341,119305065381960),(1342,9076770979996205916295),(1343,810736450055700532),(1344,954851638131720256),(1345,88521222914112),(1346,1540205),(1347,47834460618772),(1348,1013428677844189334),(1349,69825498669118),(1350,130857454837968),(1351,122060489244826),(1352,130857454837936),(1353,46733808001044),(1354,1933491),(1355,1126021967331434643),(1356,4685909891719199383574),(1357,32989040254996),(1358,71032324907617157527380001),(1359,88515048603696),(1360,97317584117820),(1361,136903425425460),(1362,16710549556),(1363,123709958062273),(1364,571992890495352870),(1365,9371954918370892693659),(1366,628941247698974383220416757902),(1367,8560320698775009566884),(1368,74357940935341590908985522),(1369,8560262140434176311432),(1370,572010484829143110),(1371,33551602609416438540681265),(1372,33551602609416438540681262),(1373,572008834085085206),(1374,1058464114294644791),(1375,1925172),(1376,436900845800923153),(1377,140204243271902),(1378,262468981064678267941168398340),(1379,7969930299079226892424),(1380,1053946228801650850),(1381,436900846270783557),(1382,32989040255012),(1383,2150183033198643116711202311913476),(1384,454914145604223049),(1385,16779149525),(1386,1126021967331868829),(1387,9003056068993060806852),(1388,1044961022799356068),(1389,34088551882790),(1390,1053946228331790493),(1391,8707908164912011411631),(1392,628940642424331266672850813070),(1393,3984965149814021595204),(1394,140202431103133),(1395,3837377660034230853670),(1396,571992890495377446),(1397,1148544913942175945),(1398,869299194305052829),(1399,896286151345365074),(1400,69822679752751),(1401,3726683695789549985833),(1402,1148555360443678935),(1403,8412616123095850721344),(1404,8781695134059420057773),(1405,1116998272919339061),(1406,136904768676053),(1407,100067437764742),(1408,1148555905367113890),(1409,936841641964216462),(1410,123314344747336099095494722),(1411,70126147096801536703266948),(1412,3726571094801937383432),(1413,454914145604149268),(1414,8191210155471317213334),(1415,3837377677628094857224),(1416,8412616116498780954676),(1417,38387896255751704210317356),(1418,8412616117598292582454),(1419,8634116660276118233255),(1420,846779545021554828),(1421,436899746289025041),(1422,67623992074260),(1423,554002134774620228),(1424,1099005867797004452),(1425,382843355278901268),(1426,8560320698775009263749),(1427,108307600261140),(1428,69825297104947),(1429,436895898602676292),(1430,15772327997),(1431,129207046316071),(1432,9224227824150620070042),(1433,140204243271870),(1434,47834460635158),(1435,75264709114047156589224070),(1436,30240126844950),(1437,10773132750418941878293),(1438,129757741613220),(1439,846764701413179539),(1440,7674624745369370738828),(1441,7748434238013413949587),(1442,117110270566547),(1443,959367336481177747),(1444,113260906021007),(1445,986391683225854100),(1446,7010483410271739207822),(1447,8634058124478226407589),(1448,999917878962200759),(1449,292766963879641105),(1450,7563957791726800871560),(1451,140201759989950),(1452,90713736257556),(1453,140204243165391),(1454,77078097852465303415922850),(1455,8302007728900203405472),(1456,9002984003701568995476),(1457,486445941139071012),(1458,1148547662855143593),(1459,130857454641328),(1460,7674638264415596716168),(1461,631419243840446821342454792354),(1462,972895730301067411),(1463,9003042551046480740557),(1464,4949489844324312168205289326452744),(1465,6936754985170774499476),(1466,8560302678878136598664),(1467,1837535724888014898),(1468,1013428677173125280),(1469,68915412937760300121620500),(1470,1013428677844263072),(1471,1098997070630109317),(1472,8781474434586324025489),(1473,9224227824150620029085),(1474,51683154124870),(1475,846779545021554836),(1476,1035937873579024425),(1477,16779092156),(1478,9076843046387410083975),(1479,1148553160883462334),(1480,140204511650014),(1481,8781690634858913120422),(1482,572008833883758630),(1483,9408911461862038323366),(1484,1040457422433992870),(1485,3837283095438514528273),(1486,8191210148874247389329),(1487,68916188101871350077071460),(1488,1099004218327990436),(1489,6936718953624775065733),(1490,134156257820795),(1491,9408893446911222489250),(1492,119989355976491107170304004),(1493,6494006103054195196039),(1494,1053948428361777314),(1495,9076870068535266418886),(1496,609136323133309965396133789758),(1497,9408947485158747242658),(1498,9408893446913168605346),(1499,9261364533069014925476),(1500,9371972920119111884869),(1501,77078097852481245260644514),(1502,9371972920119112179817),(1503,8412616117600708796470),(1504,8412670170691841892436),(1505,140202833805519),(1506,8412616116501197168692),(1507,752170963067977783),(1508,454892702778163205),(1509,1098995421160833093),(1510,247610980104290664207699984388),(1511,103908211294240),(1512,7047444454062500708488),(1513,382843355748802580),(1514,140204243140798),(1515,9261373529272213880982),(1516,7674633757517434462344),(1517,14698602653),(1518,968371786755506323),(1519,118209647976595),(1520,68917073599636132253114516),(1522,34088551628819),(1523,1121523866068074703),(1524,53332421550148),(1525,572010485097603104),(1526,17114521790),(1527,140202632470718),(1528,16376103099),(1529,3910984495093021786156),(1530,17114521793),(1531,1117015317564457080),(1532,981897982156210240),(1533,247725470047715335),(1534,1144034165945630846),(1535,62871559003799854209179781),(1536,1148524020469465248),(1537,53199119357155448965890183),(1538,616564265785070720821954609216),(1539,1098997070630109205),(1540,1026932878649893005),(1541,564565040962561218607280554141),(1542,118211795820692),(1543,441397847553171511),(1544,972895730905170070),(1545,69827176046639),(1546,15369412765),(1547,69825296998447),(1548,91883048187080092137390096),(1549,8523702334),(1550,1148524020469465245),(1551,972895731106496695),(1552,4021795574921199894572),(1553,4021795576570601553969),(1554,13466600604851732316226),(1555,4021795574921199894577),(1556,7969898751338625532039),(1557,32038895664264827462058000),(1558,3984965149810598518789),(1559,8523395679932775022793),(1560,200118431744049),(1561,9076798001594171465878),(1562,140204243214558),(1563,17114579127),(1564,58830852235300),(1565,30239858483222),(1566,247725470584791078),(1567,14698324125),(1568,262473817100029646078455365636),(1569,1148536115364888630),(1570,3837377684772437008389),(1571,1148545463832150192),(1572,468429892825489444),(1573,9076766462650871070886),(1574,968378385771675814),(1575,103366241058964),(1576,4021732513529488326700),(1577,8523702366),(1578,69825297104955),(1579,69825297129531),(1580,28110329535436439895031814),(1581,3837377684776262672452),(1582,9076870067985376272585),(1583,1148544913740849353),(1584,8560194582591139094664),(1585,9224470972345237651524),(1586,18740564061042717273497641),(1587,108312969494662),(1588,3837107435808439205893),(1589,1026940575633997924),(1590,140203236507838),(1591,105565801324608),(1592,8523301094443719991432),(1593,7969961829224622252167),(1594,1044961020786090148),(1595,105011884277854),(1596,743153319124181060),(1597,217710752022574),(1598,58830852235332),(1599,69826370846779),(1600,1040457421293019305),(1601,140204108644525),(1602,17114243245),(1603,127008023109777),(1604,319886528225725247141711575589293039910930),(1605,8670438135738879238152),(1606,579421832775745762476176982148),(1607,224307821789230),(1608,6936768500367971557521),(1609,9408947490108965724326),(1610,14905446628855839596585),(1611,571992890025566240),(1612,9076843046387410460847),(1613,17114243229),(1614,981902380337037398),(1615,21103644601263457654040081686669410348),(1616,436895898267099168),(1617,134156257820859),(1618,77078097852481246535712930),(1619,222108798533678),(1620,1130539859737935992),(1621,1148544912331448496),(1622,3837377684773309620260),(1623,609140252437524776246528409762),(1624,105011884048467),(1625,70126220906306276918108296),(1626,8523368657784785150088),(1627,1117012568382709880),(1628,13758931132),(1629,144296507045528899218114112860379381407750),(1630,9408938480159858024626),(1631,8523368650087532626056),(1632,70730573144651400432124101),(1633,77078097870501145153880262),(1634,9408947485157740609698),(1635,122408425186410819356295234),(1636,119688342092277903713206338),(1637,131400163115070),(1638,99516809453716),(1639,9371702663459204046949),(1640,549493036112338997),(1641,436895898266763281),(1642,1053948428160475298),(1643,2398355985748178935849),(1644,609136625549340423124380074134),(1645,8523395679932774949014),(1646,574473094970082794893887996036),(1647,609136625549358428175966994566),(1648,15436906723),(1649,8560262142083443769477),(1650,574473094970082798742581878982),(1651,631423777755154388848657842321),(1652,7564011834922329342097),(1653,17114505421),(1654,936844940499099788),(1655,140204511772847),(1656,6493974569610130817159),(1657,1148554810553598168),(1658,3837359659931050475552),(1659,73753182913633152425803933),(1660,212945636320753039272520499204),(1661,1067478469435760772),(1662,67103426624814250410000526),(1663,15089819494550180372486),(1664,292766964148076561),(1665,1148538315999994054),(1666,140204444541154),(1667,88859257722867340760375319),(1668,118761551700173),(1669,1013428677307343008),(1670,1035945575395221638),(1671,2028404386586195586886435954900998),(1672,122604070322238),(1674,2089189),(1675,2048229),(1676,140203101954205),(1677,40878426359450087458638502489129926804),(1678,1044961021390258340),(1679,7932856639454627004456),(1680,1067410293070250052),(1681,1540269),(1682,4990042280206309504225034221305990),(1683,609136020532996765652469596294),(1684,47832447107091),(1685,972895730502000735),(1686,2435204416456364179460),(1687,1468234506250543110),(1688,756691059061342248),(1689,125908377215157),(1690,9003074085041173471396),(1691,9076770979996407218326),(1692,3837377684775725768740),(1693,10773348927599706152964),(1694,1013431976446206112),(1695,1148545462221480112),(1696,77078245480481981489201327),(1697,1121515068766961797),(1698,1121530463204991192),(1699,1108007568621101266),(1700,123709756727450),(1701,127558718603460),(1702,15101313240),(1703,140202833764542),(1704,571992890830938144),(1705,1148541614534877392),(1706,140202632265903),(1707,9408839381174497575062),(1708,9224471043819533877410),(1709,123709958054089),(1710,15101264073),(1711,972863841108033671),(1712,1013431976379072695),(1713,1098997070629601427),(1714,123709957603473),(1715,13429698115552707969092),(1716,8191286718315256610966),(1717,1126034063100485789),(1718,8560262142083443753129),(1719,74357719601440902302261449),(1720,129757607370909),(1721,17114505277),(1722,118761551708356),(1723,972865490509791241),(1724,69825498636355),(1725,8634089656273023369349),(1726,140202833731774),(1727,127558718357668),(1728,17114456254),(1729,68010268680582949835636886),(1730,7932955736241568268438),(1731,8523368657784919343254),(1732,119311306784854),(1733,571992890495352854),(1734,9076798003793396162695),(1735,15839273117),(1736,137454792908988),(1737,137455329616029),(1738,137454322983069),(1739,123709957996701),(1740,1126034063100485805),(1741,391858251249369095),(1742,7969840204543939494021),(1743,292768063391268881),(1744,1468218013576126470),(1745,17114775727),(1746,572010484829167638),(1747,136905574113496),(1748,468429893160902701),(1749,999917878962151559),(1750,16712007895),(1751,136904768684247),(1752,73753182904656193364926645),(1753,574474002033395896488501248134),(1754,954873085387309188),(1755,123709555318944),(1756,16711999704),(1757,981897982155816976),(1758,26296571794562482562048004),(1759,8670730880159482085431),(1760,81917643235378),(1761,118761551708317),(1762,17114521663),(1763,14430150813),(1764,140203706343614),(1765,70125667499474967975755911),(1766,17114652862),(1767,15089760920264280948740),(1768,123709957972128),(1769,936844941103202449),(1770,299614134230816775455837233205),(1771,7969898756287098962068),(1772,137455329968189),(1773,1040450275608510665),(1774,69826371084375),(1775,589329584920792349826102902918),(1776,3579091739247060246597),(1777,572017629976780822),(1778,572011034853392434),(1779,262471399174598938578800705602),(1780,23576710133423741717233668),(1781,4685909891720273322016),(1782,892989),(1783,9224227824150620070045),(1784,114905475432480),(1785,2576128491667288936085707345477676),(1786,8560262138234817019975),(1787,4464566973385440542788),(1788,53332622811168),(1789,136903760986196),(1790,83019436843090),(1791,19948973304261589440970756),(1792,92917927051318),(1793,12876304794493026664514),(1794,1031448573777617060),(1795,21103746020738209601300213889958559748),(1796,8412679160296561352741),(1797,21763099804354644795244548),(1798,572004986935435337),(1799,572017631654699070),(1800,572017632325853246),(1801,1008926177124515936),(1802,130857454641353),(1803,262470492037476332790507159556),(1804,122105418783588137889505312),(1805,3837359664329499680836),(1806,999917878961954963),(1807,127558718455984),(1808,454892702778335252),(1809,123709488234689),(1810,2028486098790218399601680219283477),(1811,864795044384989340),(1812,454896551270432813),(1813,2435204417556077133828),(1814,119687567288493311217205314),(1815,8744770122914773704864),(1816,67103426737415239834312830),(1817,17614096571487847391846150224063021060),(1818,14295834757),(1819,1022421581635739802),(1820,30528070476178062726955028),(1821,15089914069593136472110),(1823,1787996128986939442),(1824,423386199232012307),(1825,604186074354943536047022768328),(1826,1925308),(1827,15772164257),(1828,963883583378350217),(1829,8560257638483816398993),(1830,81917307691044),(1831,9076870067985376362662),(1832,581888643881315866876012798086),(1833,8707908163813708046500),(1834,9076870068535266394247),(1835,2287643992259836583973),(1836,262470492037476336092599304198),(1837,3837161484502867968005),(1838,17614096576439607659654618920056406020),(1839,1058471820809281705),(1841,8191336257911895941255),(1842,1058432234095165572),(1843,1148555359906750654),(1844,4095654608808867905580),(1845,10884056418588134064165),(1846,4685909895568966598718),(1847,67128589915632638437114098208506978321),(1849,604186074354943536044875022504),(1851,122060287959238),(1852,88515048620080),(1853,210469755947025351500909035524),(1854,628940642682630724100044357767),(1855,1652879341253935148),(1856,1035941177416278183),(1857,2040043),(1858,454896551270432809),(1860,3837377684774920200197),(1861,1035941177416278159),(1862,454910297112125460),(1863,1643872141999194156),(1864,3837377666631099293704),(1865,3837377684775725506565),(1866,3837359658831538552840),(1867,69826370871355),(1868,17613609726801645310645872814238875652),(1869,129207985799332),(1870,32038674249289998237229062),(1871,16577814743),(1872,14905541226988472623148),(1873,972894627433619589),(1874,123314529255307582965866562),(1875,270245118056210477),(1876,972863841108107399),(1877,1925281),(1878,8670618286322453389344),(1881,31435797935129352399659049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749552,get4 s2749552 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749552 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19bc33a86d50e75 0x344e41189b097c7 0x38e60ea83f11c71 0x19d439d86d51a25) (w 0xdac01589930cde 0xafc6284d138f96 0x106c31981f9045a 0x22a42958a5b0b2e)) (q (w 0x2bcc30789b10d8e 0x199433881d507e2 0x3a7c22a895b0ce6 0xac4c982e51352) (w 0x2cb44c2836d06de 0xb964768a390f96 0x4941728d1312e9 0xb9649d802b1326))) (q (q (w 0x7e40e686610489 0x248c55e8adb1486 0x24ec0c6856b18e6 0x20bc1b248a980fa) (w 0x1b1c28786070ec6 0x2c2c5e4852f0b2e 0x73474d89a907e2 0xcec49182ef1486)) (q (w 0x11445489750826 0x3f407a8be30fba 0x264c4ad847f01d6 0x22441b7836b0056) (w 0x24ec22a8b2d130a 0x15ac0478a649153 0xc0e1818b4294cb 0x6b47564af38a3a)))) (q (q (q (w 0x2b825f1c455031e 0x1942a6854b0e9e 0x19d40c8886d014a 0x24ec22a82610ce2) (w 0x135414a8a4c8a97 0x17946fc83d10b2a 0x11544ad86650bc6 0x5242a58e508a9b)) (q (w 0x64459f886d0112 0x2af456d81f90a9a 0x25d45f1833b1246 0xac4c988a914ca) (w 0x22441b6836f06d6 0x11543e58b2d130a 0xb96172893b1472 0x4ac4918abd13a5))) (q (q (w 0x24ec51c82e5021e 0xcfc172c02b1326 0x28e619c82e48a9b 0x2b6c532c39507ad) (w 0xac4c9818d165e 0x248c72387cb06d6 0xb942a689091472 0xdac0c68a64965f)) (q (w 0x29961728e470f96 0x296c29484470bbd 0x1c3c3198a430836 0x7e464589b10442) (w 0x2cbc4ba8a6515b6 0x256c33986650ce2 0x28e4491802b1326 0x15362a6890908aa))))) (q (q (q (q (w 0x15344c28b2d0f95 0xb96172834511da 0x15ac2a8842b1361 0xb942ce802b1326) (w 0x2b441f88a0c8a9b 0x2cc07e85208ce7 0x9842b58a2b0fba 0x16740158993090a)) (q (w 0x174c5e947cb85ca 0x1f041f586f516e2 0x7540e780431352 0x174e1e48237039a) (w 0x2cc4d8c0fd060d 0x283624282610fba 0x3aac0c58187029e 0x28e6172859d072a))) (q (q (w 0x116c6c286eb0ab1 0x167424482651cc6 0xb9401589930e26 0xf4c1628a4c94cb) (w 0x256c33285d90b2e 0x179a596c45505ca 0x3442698b2d0ba6 0x20407e809306d6)) (q (w 0x1f740598a39004e 0x53c3e5897514ca 0xe7c75581870316 0x26f42d085a70732) (w 0x19c433a83950eb2 0x634332848504c2 0x115449d82e50b3a 0x174e01589930e26)))) (q (q (q (w 0x216c54e8d9f10d9 0x15443ee808701fa 0x232c2b58e1d0806 0xb942ce802b1326) (w 0x1f2e07e8e648807 0x3222436c1911b3d 0x14ac29683ed01da 0x15642d085a70a12)) (q (w 0x2bcc3ee843b1c62 0x1224242847f0f96 0x1c4c22a82e50b3a 0x1f2e4ba802b1326) (w 0x540f884131d35 0x26a40ec86430f96 0x176416282bf1d66 0x39141b583cf079a))) (q (q (w 0x96c2e9840312ea 0x148c47682e508fe 0x2afc18484551276 0x2afc18488910696) (w 0x100e19f81d99d06 0x5ca22ac1af1419 0x29405085510286 0x53c22a801508b6)) (q (w 0x99412d81870316 0xac4c9848908fe 0x7640d782e50b3a 0xc5c0768cf888ab) (w 0x7fc645806d0442 0xe542a68adb12ea 0x11fe177802b12b6 0x23b423f838908a9)))))) (q (q (q (q (q (w 0xce449184031212 0x154a0ecc89103b2 0x261428a85611d3e 0xac4c9859d03b2) (w 0x100e1a081d985ca 0x375a22ac33b03b1 0x1bd430a447f8ad6 0x1b1c188860a8a9b)) (q (w 0xc1a2e9cad11616 0x1c2c3a7430786d6 0x1f7418380b315c2 0x121413086710cea) (w 0xdac59f82e50b3a 0x36fc45489930332 0x76449d84551246 0xc1e01584031212))) (q (q (w 0x14bc52183f103c1 0xad400180dd01da 0x1ef43b3878b0f4e 0x357c2a583d1052a) (w 0x11fc4ba830700fa 0x274c56d81f90332 0xbbc1b7836d1152 0x11544918dbf157a)) (q (w 0x264c33284031212 0x24ec0ec821d0056 0x7e456d40dd9122 0xd1406e4307872a) (w 0x7dc12240dd83b2 0x397c20384570682 0x10ec10d8539011e 0x1214130825b05f6)))) (q (q (q (w 0x86e2b08515031a 0x86c22d83450781 0x154c4ec86cf0e1e 0x14542b08b510aa2) (w 0x9840ec80dd130a 0xac4c9848904ca 0x264c09282e50b3a 0x3bc3b1402b8056)) (q (w 0x19bc33886b681bb 0xae0158635031a 0x108c02580530461 0x150c0288e2a831b) (w 0x766006850b1382 0x86e01481d70465 0x30da12dc3b306d1 0xcc11942618b86))) (q (q (w 0xb965e6852a84cb 0x2b3c3f28ea11c1d 0x14aa17dc3db07fa 0x1b321b4c3f718b6) (w 0x203c2cc44038b0e 0x29421e44558fa2 0x10f623180cf0992 0x1a5422bc7091585)) (q (w 0x1216238859888b7 0x3592244cda10a85 0xef46e6454b8b86 0x19be14c8c7e8ccb) (w 0x1f02338cea10b56 0x1fe2337c8370cde 0x37e42f184ab0b2a 0x19d628585e50a86))))) (q (q (q (q (w 0x14aa3e5c4930bcd 0x2c1423b87dd87ee 0xe0c63748378eda 0x22a64fb893e9123) (w 0x54c28084e71391 0x297c0c385f10eaa 0x140601581ab0b86 0x8bc11982950409)) (q (w 0x23b6029822e9197 0xbe2484c3b118d9 0x26b217cc1e30496 0x34644934923982a) (w 0x81249dc91d10f6 0x34ec0f18231048e 0x1b6431741e39196 0x11dc3dd88ca92b7))) (q (q (w 0x26161ce874492eb 0x345c1c787251129 0x1c8c3664993948e 0x1ecc3d681e29353) (w 0x37a24dec75f0ed2 0x19a40ff847707da 0x16a41ce8de3065a 0x142c2a384b10aae)) (q (w 0x272649188948aaf 0x27661178d3b0461 0x6741d886f90501 0xa061c1888b135a) (w 0x283601684431799 0xf5a51cc1510305 0x19ec59e4a5f85d2 0x2404130890c94cb)))) (q (q (q (w 0x94c3eb4a9d91e6 0x2af613687d786e6 0xc6455fc27906c9 0xdbc0ed8318965b) (w 0x1d2c2c38ea4965f 0x1da45b8cea10e8e 0x1d5c17f884097c7 0x36740a4817300fe)) (q (w 0x6c407f86f91122 0x24cc496887d1446 0x108c3f88ca685ff 0x1d1c6ee839f18b7) (w 0x31be238854300a2 0x161c63782ff11e9 0x17fc4e0810f0a16 0xcdc48742ff87e2))) (q (q (w 0x8b2644c11118df 0xe8c3e281d1195a 0x383c360871f064a 0x11dc2598c6f0e86) (w 0x3464487690eda 0xfe4285854300a2 0x329e00684549917 0x814656c1d10459)) (q (w 0x315c3dc8b71192a 0x344e0d28a4096e3 0x34ee2ff8337162a 0x34ec6cfc3371235) (w 0x329c2598e0f073a 0x142c2a184951916 0x344c5884c8b9382 0x14b417f8c8b1202))))))) (q (q (q (q (q (q (w 0xbfe285852f0bfe 0x1c2435183bf1665 0x245413089789917 0x36fe0068e589a77) (w 0x117a70ec337124d 0x21ea22fc64d09fe 0x1c945318e31866e 0x29c449f4e3d9c3a)) (q (w 0x344c5dc4a239446 0x1a542e18ac294e3 0x344c4b88e458e12 0xfc42ff8a711c8f) (w 0x394628582ff0a5e 0x1c244fb8cef1591 0x22f44d1899b0e4a 0xbfe01582ff1ca2))) (q (q (w 0x15e420d845f1209 0xfac17f89011622 0x142c29785ff0a86 0x394619b891485ff) (w 0x24045888a7f1481 0x397e1e185ff067e 0xbfa280c3b10a01 0xbfe285852f1cbe)) (q (w 0x19ac36680db1bd1 0xfc417f866d08e6 0x144297800d07f2 0xbfe4e0850b0a86) (w 0x20342cc84710845 0xff43ef87e10fd2 0x11ce2a18051092a 0x1fe43d387b503c5)))) (q (q (q (w 0x195c35f47e18f7e 0x4440f147e98cf6 0x11dc3d787bb0eda 0x398620e84431cbf) (w 0x2762644cc891799 0x1eb4731c6cd0646 0x4443b687690be6 0x142c2c38337121e)) (q (w 0x10742218e5f11ea 0x14424a88f51912 0x1e9c3dd81e29913 0x1b3472fc5f90be6) (w 0x28cc23980db0886 0x150c028800d145e 0x161c73084729ccb 0x14424a800d1cca))) (q (q (w 0x27040068c890a86 0x18b2239c50b0a86 0x24dc3238c899996 0x24b419b890f064a) (w 0x150c20d88f5126a 0x812665c1f90a16 0x1d2a730c7bd0f66 0x1fc4730839d1a5e)) (q (w 0x332c62b82c5192a 0xcc119822f052a 0x14423983f3005a 0x11ce4e0850b0a86) (w 0x444665ce3d1539 0x12540068051179a 0x1b342c387e09a5f 0x1f864de80db1cbe))))) (q (q (q (q (w 0x17cc3d685871cc5 0x1db43b484771cbf 0x107422187e10222 0x1254006850b1a5e) (w 0x34544814d2f80a2 0x1dac08a4e63921a 0x39c646587b91ccb 0x108c36687f10381)) (q (w 0x117a73ac4710b0e 0x391c4da8979144a 0x266c323895c88bf 0x28964cc896d1346) (w 0xcc11781f908be 0x270469783f3005a 0x142c2a1841b07d6 0x31bc47a445f88e6))) (q (q (w 0xfcc20e8e1688e7 0x391e2bc85209a5f 0x142c296845f0a5d 0x1ebc0f1445f85fe) (w 0xff43ef87e70f62 0x3a1e19c88f29d07 0x12cc7074e9b867e 0xc941918e751cb2)) (q (w 0x28345e68033045e 0x39d624a80510222 0x34bc3b687691cbd 0x444506850b07e6) (w 0x39d472fc49500a2 0x270428585431d36 0x15e42e18aa69ceb 0xcfc48088fb121a)))) (q (q (q (w 0x3473a8e9b1cbe 0x39d64e0850b0a86 0x243443c850111f5 0x117a280c33f1202) (w 0x142c296852f1cea 0x34544dd445f85fe 0xbfc22f89a718a6 0x117e3b68be285ff)) (q (w 0x12cc2f283c91c1d 0x315c15f8a4d0956 0x383c1cf8e6097c7 0x2f8c1188e590966) (w 0x39d66378c571d22 0xc943e281d1045d 0x12cc70783a30742 0x4443b68769160a))) (q (q (w 0x142c2a180511cea 0x2f8a73ac5951382 0x1dd45b84be3858a 0x6441cf80730eee) (w 0x12ac25985e51c1e 0x150c0288c6f1cb2 0x39d42ca89c10a16 0x32b43e04775801a)) (q (w 0x2dc1d183a1064a 0x12ac25985e51c1e 0x382c3b68763160a 0x3473a87750222) (w 0x2704285854300a2 0xe543748334816f 0x1c443268e0f0c5e 0x396448288f30966)))))) (q (q (q (q (q (w 0x8c422f81f90222 0x106c24a810f1d22 0x21523bac54300a2 0x12ac2f2819118e2) (w 0x1dd40338e59120a 0x2dc47a8b1117c6 0x106c24a83eb001a 0x2704285854300a2)) (q (w 0xfc41fc85ff0b2a 0x1dd644888a8816f 0xc9c360821f0c11 0xf241e582f506ae) (w 0xd443664777992a 0x180c3e283cd1153 0x8cc0fd83250646 0x3a441b287770462))) (q (q (w 0x19d40c88e0b0eef 0x20cc3cb80d90eea 0x4443b687630ed2 0x14424a800d1c7a) (w 0x16544e0850b0a86 0x2dc605b83f107f2 0x243447986651209 0x644039877698df)) (q (w 0x1e5c33a877301b2 0x1d8c3af87691066 0x23d463781110eda 0xfe41f880b716e2) (w 0x150c0288495001a 0x1ce2ca89c10a16 0x2b3c3c980030229 0x397c3f040b7960a)))) (q (q (q (w 0x142c1f9841d0886 0x383a3bbc051092a 0xcc259822f064a 0x4445068bcd1cb2) (w 0x3405b479780a2 0x1f9a05bc595092a 0x1f861fe8e831b9e 0x6443f0802d04c9)) (q (w 0x2f8c05b84ab0bca 0x16543bb879700a2 0x27042858543092a 0x12543cb8473001a) (w 0x142c2a187770b2a 0x24fa132c00d1382 0x23d449a887d1a32 0x24ee19b893a8fc3))) (q (q (w 0x22c281864708c5 0x26b44bc8871136a 0x3454531888a96e3 0xb2c5b88be38e4a) (w 0x28345e680330466 0xfac006893b0222 0x24ee028841b092a 0x17ec32389e10c25)) (q (w 0x23ec48186f5120a 0x1ddc13287e11276 0x150c1f5800d00e6 0x8b2039c9c10a16) (w 0xc943e081d1058e 0x383c0c983a10746 0x1e8c25584b30bca 0x4443b68763160a))))) (q (q (q (q (w 0x144006833f1d0e 0xf0c4e0850b0a86 0x1f863568b3284cb 0x1cdc36783b1183a) (w 0x21e43928d8f0712 0x99419f890d1277 0x3a6a132c07307f2 0x1e5e2a1800d0f2e)) (q (w 0x21e4637c7251b29 0x1e5c19f890d1206 0x3403982650eee 0x125428585431382) (w 0x283411740738b2a 0xc7419181cd1872 0xe3c17680db1242 0x1b3437c833701fe))) (q (q (w 0x19b43358907111e 0x125402882ff00e6 0x2704296852f0a86 0x18ba039c00d0a16) (w 0x19dc63c4265842a 0x3ac17fc739189e 0x1dde44880730a52 0x1ddc49a8c1510f9)) (q (w 0x1e5e0148c688eef 0xbfc634c38f10f5 0x1cc29480eb066e 0x182c0e8845e98e3) (w 0x28bc36083691d26 0x354294800d18e2 0x2704285854300a2 0x31c63bb807318a6)))) (q (q (q (w 0x31e6014802f0465 0xcdc6348a471239 0xa62638cc7118d3 0x76463c82c51cfe) (w 0x1d2c5ca84b3053e 0x314c2858543073a 0x1cc3bb8c7118ae 0x1dde7328c948533)) (q (w 0x28cc02880d518f2 0x1be444889f098e3 0x248c1c782fe995b 0x6942a542ff912a) (w 0x326c444884d0a97 0x19ac366492385fe 0x19344ae4d958cda 0x31e416589229b9f))) (q (q (w 0x248e29480eb03b2 0xa6603982990eea 0x24d40a885fb16d5 0x664616816d051e) (w 0x224439d89370cee 0x24fc43e87250df2 0x150c20d80eb114a 0xa625b5c1f90a16)) (q (w 0x28ca72fc309067e 0x39d62a18e6580a2 0x3a0e2ff8a4115ed 0x11c438e86910e99) (w 0x14ac0188e2a88e3 0x150c028800d1cbe 0xc2403989c10a16 0x27042858e749cbf)))))))) (q (q (q (q (q (q (q (w 0xb043e04e75801a 0x73c1b783188583 0x8cc1e28b289d0f 0xb401983170632) (w 0x39ee0778e7a9d3f 0x3a7c22f4ea5801a 0x117e2978e87092a 0x354028800d18e1)) (q (w 0xc7c1a54c7198ae 0x241c47a8c711d3f 0x150c72f871500e6 0xc62638c9c10a16) (w 0x11da755c1cf04da 0x1d2c3a384b30e3a 0x3abe0068a329d5b 0x291c49a4eb180a2))) (q (q (w 0xf143e38eac9d6b 0x12cc22a4eb7857e 0x3ae63a3874b0e3a 0xff422182050461) (w 0x3a843e087e50f6a 0x315c75b8eb9073e 0x7540e7836b1d6a 0x39d41798317062a)) (q (w 0x27042a18051001a 0x14b4297849518a6 0xe842384eb58a16 0x2f3430e8d2f049a) (w 0x1db40ea81cf107a 0x14417781111486 0x14bc24a89c10a86 0x3ad4238c50b0a5a)))) (q (q (q (w 0x291a75acc53001a 0x117c18c893506d6 0x3ad400181d307f2 0x144006852d0a5e) (w 0x314c4e0850b0a86 0x34bc7128de488bf 0x3b428583f107da 0x3ade38a8e9e9d6b)) (q (w 0x31c422f8ea51cbe 0x2704285854300a2 0xc41f889bc88bf 0x31c62598690937b) (w 0x9341d0871f0e9a 0x3aee2358de88e9b 0x2202715c00d1c55 0x5b44f4814f003a))) (q (q (w 0x363c1c483d7051e 0x9c63c8879057a 0x1cc53f80eb03b2 0xac22f83c31cbe) (w 0x75459688ac9cbf 0x11c60e98470965b 0xce44904ebd9486 0x3b0619c891c9d7f)) (q (w 0x3b161b58ec3948e 0xbcc18b831503aa 0x3b1418c4ec79cea 0x14bc76381d307f2) (w 0x36542384ec58a16 0x142c76282ef1486 0x15e458a4471801a 0x3b160dc81490672))))) (q (q (q (q (w 0x17fc76280671195 0x21ea762c1d5047e 0x3b0c1c48ec78672 0x1d7c3d98ec51d87) (w 0x14407580ed01de 0x2704087850b0a86 0x3b2622188ca9d8b 0x3b160068ec508e1)) (q (w 0x3b2e11980bd1c15 0x3b36006826d04ee 0x3b341b983a10e91 0x36846f484b3096a) (w 0x1d2600687630faa 0x1d2422ec3f108b9 0x3b3e17781d50626 0x3b4617781cf0c39))) (q (q (w 0x230443389e914bd 0x1bc38d87370dea 0x8cc2f987490d9a 0xdac1b9826904da) (w 0x3b3c3a68ed10626 0x3b1417781971b2a 0x1fcc41e87a30faa 0x3bc0768cff0ec6)) (q (w 0x14400681b908e2 0xf0c4e0850b0a86 0x11c60158e5f08be 0xfe418b82f31ce9) (w 0x297e285852f03aa 0x3af4762c3391235 0x3b42767c99d001a 0x10fc2bf4ed183aa)))) (q (q (q (w 0x8cc03381490e92 0x3b44189837304da 0x3b14177874d032e 0x20f454187a30faa) (w 0x33fc44487630fe6 0x3b3c07580ef01da 0xf0c72f8471133a 0x14fc291871508be)) (q (w 0x150c028810f001a 0x232a22fc9c10a16 0x3aac238c7c10f6a 0x8cc1788749852a) (w 0x74c0168317045e 0x14bc4e0854300a2 0x2940324e5f8a16 0x1ede3db88ca9d8b))) (q (q (w 0x764014802f1ce1 0x354285854300a2 0x12cc55b4e719382 0x2fa419285970e96) (w 0xbc63c822f0a56 0x39c40ec80290062 0x150c4e0800d00e6 0x2ade22f8c530a16)) (q (w 0x39c638f834d0e8d 0x8c4750829f0e95 0x1f6c2218c1706e6 0x2c1472c87f5149a) (w 0x39c42cb859518a6 0x107417d822a9d9f 0xc547388ecf0966 0x74c0e78e7505e6)))))) (q (q (q (q (q (w 0x27042a18051001a 0x297c2cb85950a5e 0x8ae629850b0a5a 0xc5c1798e5f1ce9) (w 0x3473d8c530456 0x2704285854300a2 0xdcc136822c8457 0x31c217dc39d064a)) (q (w 0xbec56d874b03f6 0x1f543a68ed10626 0x3bc67f8763107a 0x8ac17781111d7a) (w 0x144629800d156e 0x117c4e0850b0a86 0x249c68a8b148457 0x269410c873c85f7))) (q (q (w 0xac4d688c11116 0x8661f582fb14ca 0x190c34a85fb0f11 0x266413089ac88bf) (w 0x74c519474d923a 0x8ca52fc051001a 0xbc4758802d0eee 0x1dde0288a5f062e)) (q (w 0x7545e6843f0431 0x125400681cd03a6 0x22b46d483648433 0x20cc3d98ec9179a) (w 0x14bc24a876d0ebe 0x142c2a180510a5a 0xc5c36483191382 0x8bc3a4823294bf)))) (q (q (q (w 0xc5c1788a5f005a 0x14bc087800d0432 0x142c2a180510a5a 0x1bd45d042199382) (w 0x17dc1f5874d0e93 0x73428585870d9a 0x10741fe4a5f83aa 0x202c40787bf0fc6)) (q (w 0x297c407c4950b32 0x70252fc1d5001a 0x2ade20e8a658fea 0x26a25d0c339124d) (w 0x26a620e8ab70fea 0xc1798a5f062d 0x150c296852f0432 0x34544d342198a16))) (q (q (w 0x199c4dd88ad14bf 0x86611580730432 0x6c44cc8a4112dd 0x2902333c9991116) (w 0x2afc4894c718362 0x397e38683349b53 0xb025d0cba1127d 0xce449c42c1858e)) (q (w 0x195c30b42c79242 0xce449a4e758cf6 0x382c1174e7b923a 0x1d8c3e082c1052a) (w 0xa647314ebd801a 0x110c4de42998456 0x11ce74d8472937b 0x121274dc77511e9))))) (q (q (q (q (w 0x2e4167448588d6 0x37a2764c4e1059f 0x33fc40980ef090a 0x14475282189d9f) (w 0x3b4e4e0850b0a86 0x232c16584910021 0xa40178c7908a2 0x10744de852b03b2)) (q (w 0x3aba008c00d0a16 0x150c0288ed581aa 0x3b664e0850b1daf 0x240447d8e4710a9) (w 0x3b6463c82cb1c7a 0x43c075822b0022 0x150c028821901aa 0x4676989c10a16))) (q (q (w 0x107423b87bb0409 0x4476984728433 0x34bc0e084028023 0x14b429781d5092a) (w 0x142c1778d951486 0x2b6c11084508807 0x16641cb84911da7 0x38943668587103e)) (q (w 0x204c177850b03aa 0x7ec3e04ed98a52 0xa741524edb845a 0x1464a839b03f6) (w 0x1b341f68d2f0e42 0x100c76c8e250a56 0x142c6ca841d0cf2 0xbbc3b6883d0ed2)))) (q (q (q (w 0x2f32152c1cf03aa 0x19e6296852f092a 0xb96235848505c9 0x161c76cc351103d) (w 0x288e51189329dbb 0x3b7e07781d31485 0x142c4ab84030cf1 0xa92201cedf0ed2)) (q (w 0xa9608881131dbe 0xdbc1b68c951db5 0xa9476dc2ef0626 0x1d8c28582ef1b2a) (w 0x4440898edf0ed2 0x3b861108ada854b 0x207c24883551da5 0x204c29485870b32))) (q (q (w 0x2b6c14b82309da7 0x11dc390800503f6 0x3b4c295844307da 0x1074177850b039e) (w 0x9b422182328e43 0xd4476e83730a56 0xbbc28587210626 0xbbc6ca8e250d9a)) (q (w 0x2afa390c7d50a16 0x2b4475988dd1892 0xa9439081d507e2 0x1d8c3b688330a16) (w 0x44408984031dbe 0x1db440982e4854b 0x1c860488ec885cb 0x3af255fc2a10145))))))) (q (q (q (q (q (q (w 0x37a2712c26d069e 0x3af6285800d05ca 0xb3a764c00d1d95 0xd3c167cec9044a) (w 0x3b340488373049a 0x36840cb83f7096a 0xc4c76d852b1bd2 0x365475e81d51d9e)) (q (w 0x1fcc3b4850b05de 0x1f343d1877b0eda 0xa9400687630faa 0x4440068edf0806) (w 0x170c5da42a58226 0xac4d688c1134a 0x1f5619f89388f9b 0xa6275dcebb1799))) (q (q (w 0x27f448042998786 0xd543664ebd9346 0xcfc4804ecb864e 0x3aea769c9331d9f) (w 0x7640394ebb801a 0x142c2a1822b054a 0x14aa771c0111382 0x1cc77180310532)) (q (w 0x8ac4e08543054a 0x243214cc50b0022 0x3b4c0d1833f02be 0x150c15282991d36) (w 0x142c008822b1382 0xa4018845109a6 0x150c15280731dc6 0x142c00889c10456)))) (q (q (q (w 0x28942a5890c82bf 0x106c165892310aa 0x3a6a14cc50b0a86 0x57c14c85018a02) (w 0x8bc0fc8c79021e 0xc4295802f0052 0x150c15280731dc6 0x142c008822b1382)) (q (w 0x1394165837682bf 0x16243ed880706ae 0x314461188331062 0x1074228826f06ca) (w 0x240214cc50b0a56 0x248c42a890d0a96 0x1b0414c85010596 0x57c7498c2d1892))) (q (q (w 0x14ac0fd83250646 0xc40178c79045e 0xa940398ee30052 0x444e0810f0a86) (w 0x46115800d0a16 0xc2c1b68d951351 0x8cc2ef85950ec2 0x34221844107da)) (q (w 0x57e285854300a2 0x2c1414cca5f1375 0x14ac152c52f19fe 0x2704028800d02be) (w 0x57e2858543083a 0x864179824d1351 0xb1c1f6850b1a5e 0x36546974219801a))))) (q (q (q (q (w 0x142c10c82ef0222 0x8661f68051001a 0x177a163cd151269 0x110411882190b2a) (w 0x142c4e085430886 0x31bc4d3421982be 0xc2e4dd888f1272 0x14ac2978cff160a)) (q (w 0x144006815f0432 0x142c2a1841d1382 0x17941e5876082bf 0xa94028800d0882) (w 0x1074028800d0a16 0xa966f0852a8433 0xc5210cc50b0432 0x34bc17989a91152))) (q (q (w 0x3afa280c50b156e 0x152e6ca893905de 0x2c1467f85010a5d 0x107428585950b2e) (w 0x8642a582a50b13 0x150c028800d02be 0x20720afc50b1382 0x1f8c1b683c70bf2)) (q (w 0xff418a85e50fbe 0xc17984ab0966 0x150c0288777016e 0x165c2ca89c10a16) (w 0x44420140b78a52 0xa6405b421980a2 0x150c4e0800d0432 0x2de294815f0a16)))) (q (q (q (w 0x8665e68a0d1cb5 0xd44152c1c10d99 0x1f940e787db06e6 0xff418a83170fce) (w 0x397a001c00305e6 0x26ec49c89210756 0xbc40fc829508e2 0x3aac18b822f05da)) (q (w 0x283410c81d31dbe 0x14a405b8003179a 0x150c028810f001a 0x165c0af89c10a16) (w 0xc4419283cc8007 0x28cc7058edb0462 0x1da43b186750322 0x14400680d501de))) (q (q (w 0x2de4e0850b0a86 0x2dc6ca82ef1465 0x142c2a18051001a 0x2de07789c101aa) (w 0xf241898e571465 0x325433a82f106da 0x35407787690ec6 0x142c2a18051001a)) (q (w 0x57c4e080b70532 0x2de28580030a5e 0x88405d81930bc9 0x92c1898adb0122) (w 0x1b3440f8edd06aa 0x12d40e08ed505de 0x1e8c3bd87690956 0x150c02880d50ec6)))))) (q (q (q (q (q (w 0xd546324219801a 0xbbc366881f1dba 0x2c1410c81c11daa 0x33fc3b480b70616) (w 0xc29780d501de 0x14400685950b2e 0xe4e0850b0a86 0x220a05bce751259)) (q (w 0x86673a8b8b0712 0xe241eb8b8719a9 0xac460888b126a 0x2f3424785de8497) (w 0x14b429580d501de 0x150c028800d0006 0x440af89c10a16 0xd4470c40038456))) (q (q (w 0x2adc3fa85dd0d9a 0x365420e84511352 0x17ec4ad800e82bf 0x26d45b8838f0c8e) (w 0x2f8c44a89ad12f2 0x396425585e5031e 0x38f41918d9502be 0xb2c0fc841b1cc6)) (q (w 0xbc119822f0a86 0x27040ec80010052 0x3ac115800d0a16 0x14a400885970b2a) (w 0x2daa0afc00300e6 0xbc1178e63067e 0xc03981d90052 0x7620afc22b02be)))) (q (q (q (w 0xa66285852b0062 0x398c52c82c7127d 0x1446f08eba858f 0x35429585430062) (w 0x1cc008850b1382 0x2cb2001c15f0006 0xfe4179876d1066 0x14bc18b859702bf)) (q (w 0xc2e0ea800d0a5a 0x1da43b18edb1465 0x2704285854300a2 0x36a446e4403801a) (w 0x33fc41985970a52 0x2704028830b001a 0x282238c50b0a86 0x28d40b480b3002a))) (q (q (w 0xb5c462826702a2 0xec460e800b05c2 0x2860158dcf111a 0x25c4059c3b11b99) (w 0x8b41a782c085c3 0x28605082e0896b 0x22540058b4b17f9 0xd2c25a81f90142)) (q (w 0x17840c78193016a 0x37a46d0836b0952 0x3ac418f82ef0626 0x43c184822b0e2a) (w 0x33fc3f980eb0836 0x100c00687630f46 0x14418580ef01da 0x75461c85431382))))) (q (q (q (q (w 0x142c008847115a2 0xf2c2f240a18006 0xc9406c835706ee 0x1e543d887db040a) (w 0x3144255882b1066 0xa540288c271862 0x8bc36486c104de 0xbc10d8e93185a)) (q (w 0x16542cb81d90052 0x1cc0018011001a 0x142c2a189c10142 0x3666d085de816b) (w 0x34028876d0fe6 0x2d4568852b07f2 0x28403980d50a86 0x270428580110006))) (q (q (w 0x4621085008007 0x1ce68a8c371239 0x1ca050c57f1aed 0x2d6459e40b58b3a) (w 0x76633d8a4706d6 0x14bc1f580b5135a 0x108469742058a16 0xd64527422b87da)) (q (w 0xa1436d8bb31586 0x195c73a8613038a 0x1c945c5867b0dea 0x133c3ac42e18056) (w 0x15e469e430b8316 0x100e2108a5a86ef 0x2ff2238c0b50005 0x17c439984ed0e4e)))) (q (q (q (w 0x26d225ac1b11ba2 0x8bc0e686170c86 0x151c3b1804f008e 0x142c1f6822b1c5a) (w 0x14061f5859f1376 0x152e30985fb1369 0xfac28089790cae 0x152a280c9ad001a)) (q (w 0x210c4bc86570812 0x33fc0a780450806 0x14042958b050516 0x268c2d181230332) (w 0x225437a867b096a 0x26ec4698927135a 0x3ac07780ed08e2 0x1674006850b040a))) (q (q (w 0x1212102c02b0006 0x308441885a31022 0x162c7438c4906ca 0x754285852d115a) (w 0x11c661b891a8807 0x23b2280c1a506ed 0x116c48f454b8096 0x17e62ce8c370bc3)) (q (w 0xa3bbc047045d 0x31c45dc477b8bf2 0x1dda11fc5ff047e 0x152e2a58547009e) (w 0x268c2d1859f106e 0x3b43bd8895047e 0x75461c840301de 0xc006850b040a))))))))) (q (q (q (q (q (q (q (q (w 0x11540ec89a6840b 0x14b429783eb092a 0xc4473784e4847f 0x8ac035854b089e) (w 0x1f0c5678cff1006 0x3bc28584770fea 0xb2c0ca44e581da 0xc4475083cd079e)) (q (w 0x640f84777839e 0x17c41c8872709da 0x19ec5238b3d1a2e 0xac1bb896f1106) (w 0xee46b4477b834a 0x1cec0a98add1c26 0x66409188bd0516 0x184c37087958056))) (q (q (w 0x25b437a867b0cae 0x1dec48d89991112 0xfac24683ed0f63 0x1b6416582368fc7) (w 0x359468b839510d6 0xc3c1868123034a 0x36544d389210e8a 0x8de3368669133a)) (q (w 0xc2400687e309c9 0x1c9c6dd430d81d6 0x17c443384ed1a2e 0x104a272c1a51aca) (w 0x63c1bb85f11af6 0x345c1b5872707a6 0x2e6c3d88667148e 0x167429184e50596)))) (q (q (q (w 0x1f8e01583090006 0x28621f80a108a1 0x7c43f3c39116e5 0x25b432b84090c2a) (w 0x1e5437080a10f62 0x48c37a867b0332 0x1f8c48d89991112 0x167429f85230e2a)) (q (w 0x123424883090006 0x8dc186852b08aa 0x16ac11f80eb0b3a 0x81400185a50b52) (w 0x1f72050c50b001a 0x1db411bc4771892 0x30e42a580ef01da 0x16ac05081d50806))) (q (q (w 0x3428582050b52 0x2d45d040a18006 0x1c9c7618bf8816b 0x17c468b84f909da) (w 0x363a102c1a51cf6 0x24cc444823f8cf6 0x2d42d282051332 0x31240af40b58b3a)) (q (w 0x754296852f062e 0x2842fc8ba082bf 0x16ac11b42058006 0x57c67f82050b52) (w 0x2d40ea8c390a96 0xc006850b0142 0x2d623889a28143 0x113a0afc03b08e9))))) (q (q (q (q (w 0x4443ad420580d6 0x1664407880b0a8e 0x44406f4237892a 0x440888546861b) (w 0x16947168acf0ec6 0x162c24a82370b46 0x365476f852d0a5e 0x4628582ef1b36)) (q (w 0xb941cb8ee1089d 0x16bc40f84b1095a 0x1b343bb858d1036 0x33fc6ca8edb0be6) (w 0x1d6c3cf87630ed2 0xbbc6cd801101da 0x8de76f800d0a16 0x142c177858d0549))) (q (q (w 0x1b341aa881e854b 0x100e1778adb0be6 0x17cc1898ed90d99 0xb9422784030442) (w 0xbbc2d784b1095a 0x1bd430c42e59036 0x33fc15282e488e3 0xa9628580ed0ed2)) (q (w 0x18741d0871f06ad 0xd5e17781cf0622 0xdcc12380a31d99 0x91e2f986cd06a2) (w 0xfb424783570626 0x16a42d5814b08ee 0xbbc6ca8197054a 0x1f4c3cf8cff0a16)))) (q (q (q (w 0x1dfc00987990eb6 0xa9600680ed0ebe 0x3b467f850b05c9 0xca43a08b7685cb) (w 0x1504224824688eb 0x52c1ab831308ea 0x121424882e5032e 0xa9429585830b32)) (q (w 0x33fc4098d95046e 0x1e643ad87d30f3e 0x3b43af877f0026 0x366c76f80030022) (w 0x34050850b05de 0xc9410f83cc8297 0xc4421185470806 0x16943f987691db6))) (q (q (w 0x2c1429583ed0b3e 0x36547168cff0b46 0x3b7c00880ed0ec6 0x8de28582ef1b36) (w 0x92a05bc0b71269 0x8644d681a70762 0x1a5473340b7816e 0x87c05d80b6834f)) (q (w 0xc4c56d81cd0442 0x9341a883550146 0x17cc366871b103e 0x123c24c823705de) (w 0x2c1429583eb07da 0x168c2d2859f1c5a 0x1d7c3b1877f0296 0x4407580ed19fe)))))) (q (q (q (q (q (w 0x365476f8003001a 0x28428582ef1b36 0x3b2411287208023 0x1de42708ecd0122) (w 0x28c006875b0f92 0x1d7c3bf81d503f6 0x1e7c0cb83f107ee 0x2b9a051c00d0eb6)) (q (w 0x28a05bc1d51c4a 0x36541f880b71012 0xb3a051c50b05de 0x12b425c8ecd0122) (w 0x65c05b81fb0146 0xbbc6ca83f107ee 0x1de467f81d50a16 0x3b43ad87c90f3e))) (q (q (w 0x160c2cc40a3801a 0x28c29540b79892 0x204c0ea850b016e 0x1f72051c00d19fe) (w 0x28c2d18e2d160a 0x33fc3b487631db6 0x754521831301da 0x3b7c6ca8d9b0022)) (q (w 0x3428580a105de 0x1a5472740118006 0x151a050c7090bf6 0x11dc3c784b1022a) (w 0x342858cff0026 0x1132051c0ed01de 0x78a05bc42100d6 0x36c0a5c5470886)))) (q (q (q (w 0x25d20f1c3fd0eda 0x78c019802d001a 0x11dc3d687b90fbe 0x162c00687f50f7e) (w 0x142c296852f092a 0xcc01687b683c7 0x36c08a8a330f1e 0x340f184b10a8e)) (q (w 0xbe206dc50b0a5e 0x12b410241e38f5a 0x1f943fa83fd0962 0x24000854b03c6) (w 0x14bc2c5849501b6 0x36e006850b0a5a 0xa093c1271095 0x248206dc01101b6))) (q (q (w 0x36c0088907066e 0x1d3468a8e1c81b7 0x125422a41e3953a 0xc2d5800d040b) (w 0x36c6ca801103c6 0x14b429780030b16 0x1f943d640db8a16 0x13c22789d907fa)) (q (w 0x12c42568547008e 0x13c2a342198002 0x1eb4210806b13b2 0x410c87f5159e) (w 0x87e19c88f48433 0x167473180731c39 0xc06d80738b4a 0x1ee40a540db8022))))) (q (q (q (q (w 0x151a0a5c0d50f5a 0x342858a33137a 0x8643fa814b0062 0x34285803107da) (w 0x8de5cd88548297 0x52c2f88d6509a6 0x241c2ce837711f6 0x16ac2d48901034a)) (q (w 0x1404441414b83c6 0x91e370861283c7 0x440018c690295 0x30dc47940db81b6) (w 0x1cc06d414b921a 0x1152039c0110006 0x241c73180db8b56 0x14b429784950b16))) (q (q (w 0x1d04366424b8a16 0x92e006824a854b 0xb3e38486a31585 0x345c3e642e59592) (w 0x1c9439b8733051a 0x345c4cc428d8df2 0x184a146c725051a 0x17ec33d82f98c86)) (q (w 0x1be414689ad136a 0x6946e884e4864b 0xd560888be486a3 0x8cc16286711929) (w 0x20ec3b68033005a 0x16ac10c87f508ee 0xc941ce83551836 0xb9449b435787d6)))) (q (q (q (w 0x1be44fe89f1114a 0xa941aa42e58056 0x19ec49a42a585ee 0x100e37c8a590e66) (w 0x8bc21183230a8d 0x1db401983f3005a 0x142c0e082a50d9a 0xb411744b98b56)) (q (w 0xb6694876d0066 0x1fac25c871b0805 0x8643fa87c308ee 0x1f542d5800d0a16) (w 0x162c1258357064a 0x14b4297849507d6 0x37a2125c00d0a16 0x1142192c0310456))) (q (q (w 0xcfc49f43578052 0x138602589d88973 0x13842a344e583fe 0x1ea43af811303fe) (w 0x166638a834a89c3 0x18761e18eb700e5 0x2722338c3ed0845 0x1db2146c61d051a)) (q (w 0xd542ab832d03fe 0xb143de4557873a 0x1a44696883518f2 0xbd40ff81fb0cd2) (w 0x34194832d1bc6 0x6541e7461d873a 0x1c7c1298bf30f4a 0x365433782490d9a))))))) (q (q (q (q (q (q (w 0xafc16282cb0646 0xa40178c79045e 0xe741aa861d1b7a 0x92c006850b0b56) (w 0x94e32186188493 0x4403982490519 0x12e448642498006 0xb9449d88f4851b)) (q (w 0xbe2191c28d0b3a 0x278437a82f98bf6 0xe9a25cc903120a 0xac13343a78056) (w 0x19be015873c84cf 0x2b72390c02b13d1 0xac1bc473d8056 0x1d360158bb486f3))) (q (q (w 0x2eb21dac02b0769 0xac56447778056 0x1dfe0158bba8ef3 0xb7a00cc02b0031) (w 0xac00f42df8056 0x8e0158022803f 0x32ba3cac02b117d 0xac46347998056)) (q (w 0x1e960158ca48f3f 0x33523d4c02b1981 0xac67347b18056 0x1f360158ba68f6f) (w 0x35623e9c02b1919 0xac27947dd8056 0x11b6015846c89e7 0x139a17ec02b05f9)))) (q (q (q (w 0xac67b44e78056 0xa2e015828a8fbf 0x2c5a3f1c02b169d 0xac5ae48038056) (w 0xb041358c2a8057 0x63417a87ab1876 0x8ac6cd854b09ca 0x142c27087eb064a)) (q (w 0x19c43fa42c18062 0x2415281c10fe2 0x142c25c87d50582 0x16ac2d483eb001a) (w 0xb0612583230a82 0x9241468725058d 0xd5a146c21d0022 0x36f447d82c78922))) (q (q (w 0x23d4553857908aa 0xc8e0068901120e 0x12442248a470ccd 0xc8c3ea84551122) (w 0x9242ce800d0a8e 0x16ac2d480110496 0x1cc2958003051a 0x34b2191c50b043a)) (q (w 0x3405b8455058e 0x1b341908de2816f 0xf8441d871b0d22 0x30ec3f587f10806) (w 0xbc63c8423045e 0x1f02163c0010052 0xbd43d58c3b04d6 0x366c2a584e5031a))))) (q (q (q (q (w 0xb1c2708de90fd6 0x16ac2d4800d016e 0x1504285852b051a 0x92c12487d50646) (w 0x874001801100e6 0x894110827a858f 0x1fc41b8842308a2 0x126c24887db0f8e)) (q (w 0x7ec1d081c1093a 0xd54152845508ea 0xb1c00480d71a52 0x92c124800d0faa) (w 0xa342d585a90022 0x150428580730a56 0x9ee10e80030646 0x134c47d8b9b06a1))) (q (q (w 0x29fc55385f10af2 0x167413d890111ea 0x87400182490022 0xb046de854684f7) (w 0x34285827b0062 0x92400880730496 0x3b2a124c21d0006 0x2424482424b85ea)) (q (w 0xa0213dc8f5121a 0x3c2140c7751326 0x9ea146cd290f2e 0x16942ce80110502) (w 0xa0610e80030492 0xc4152c00d1a59 0x179c1e4818c8583 0x151c196848f07da)))) (q (q (q (w 0xb0408981ff0432 0x4428584e10fd6 0x167c2d18073001a 0x924140821d0006) (w 0x1b32160c0310a52 0x26a2163c3e11042 0xb1c3f5842307da 0x35c1aa8547072e)) (q (w 0x142c16080090222 0x16942d18073001a 0x87400182490b3e 0x116c4d742c18502) (w 0xc8436642c79376 0x303c64a872307a2 0x70470c828d0643 0x165c58287f50f0e))) (q (q (w 0x142c160852b0bb2 0x167c2d1800d0022 0x9242d28281058e 0x874001859d00e6) (w 0x3864190802c8583 0x2c143fa82190382 0x14b429785d90b2e 0x4428582c70582)) (q (w 0x168c039859d001a 0x874001859f0b4a 0x49a016c2490502 0x108c2a34073823a) (w 0x49e6b28854823b 0x70610e801108e5 0x220210ccd9f1201 0x38fc3e042498032)))))) (q (q (q (q (q (w 0xb061cd87c48503 0x4014802f1195 0x29fc093432181e2 0x1e143da8320824f) (w 0x24088811c8643 0x63414b87c4823b 0x151c17a832d03a2 0x44c6cd81ff0a96)) (q (w 0x1fd43f6811d0ec6 0x4762d1859f1c5a 0x636511833f04f5 0x151c2588e590b52) (w 0x3428580090222 0x16740c643238b3a 0xfdc00683f9023a 0xb42858ad10a56))) (q (q (w 0x87400180110382 0x7441d18df2831b 0x7fc2a582f5065a 0x1fe43b181131b36) (w 0xc8c0c685a90b56 0x14ac1fc83f7023a 0xc28581c115a2 0xb410e800d0022)) (q (w 0xbd675e8932831b 0x169413d833f0ee9 0x874001859d0022 0x2c445cd812684f7) (w 0x17c42bc84d311f6 0x16740dc833f154e 0xbd401685ff0006 0x49e10e801104f6)))) (q (q (q (w 0x49c47a82e5127d 0x874001859d0022 0x11541108c48824f 0x11445bd80b71a52) (w 0x15e426988fb1622 0xcfc4808aa70be2 0x167400680110346 0x7040c685830bfe)) (q (w 0x49c2d5827b005a 0xb205bc21d0006 0x2dc49981a51d06 0x160c65341c184f6) (w 0x49c2d5827b031a 0x3332093c21d0006 0x49c624887d039a 0x23d40e0852f01d6))) (q (q (w 0x44285818d016e 0x52a05bc02d043a 0x16942ce80111c7a 0x472093c21d0006) (w 0x2b4429583f907ee 0xb400680030a16 0x4720a5c127043a 0xc28583f907e2)) (q (w 0x49c016821d001a 0x30b20c6c14b0b2e 0xdd20e0c21b1862 0x8841cb860f04f2) (w 0x474078845106aa 0x634297828d0382 0x1e1c3ed88311c32 0x17642cb8b050fea))))) (q (q (q (q (w 0x167c093814b0bae 0x44001850b0b46 0x87405b802d001a 0x640118846823b) (w 0x8642808d3a824f 0x474001859d0022 0xb4285821d15a2 0xb6434c8b808297)) (q (w 0x344c48a418d8422 0xcdc016850b15a2 0xc820e0c11d1b3e 0x1fc043888101a6) (w 0x48c0d285790292 0x70448088f311f6 0x52c2d485ab0ff2 0x2b4429580eb07ee))) (q (q (w 0x44001850b0a5a 0x47410e802d001a 0x4740088cca8297 0x333443d41c1843a) (w 0x73429780eb066e 0x142c22a8c4907ee 0x160c08e802d001a 0x87400185ab0296)) (q (w 0x8dc47d42198382 0xfdc2498c711aca 0x694480845510f2 0x7042d582191202) (w 0x34008814b0b06 0x87401680030b3a 0x32143a6414b823a 0x8c00f88488383)))) (q (q (q (w 0x14044bc42198032 0x22f42ce81c08437 0x706480899b1346 0x1c241df88c50ef1) (w 0x17c43558ac30eaa 0x1be439989f1034a 0x29c417f42378e4a 0x70411b889501fe)) (q (w 0xb42ff8011023a 0x70610e80030b3a 0x243411bc45b1209 0xc2ce80110382) (w 0x39742ab41c1843a 0xb400683f907ee 0xd5400185ab0b52 0x87405b81c1073a))) (q (q (w 0xbc624427b8296 0x14bc30e84551b7a 0xe741aa827b0a56 0x52c0e085a90b56) (w 0xc28580b7023a 0xb410e800d0022 0xc2ce82c6805b 0x2482001c02d043a)) (q (w 0x19b43ea8337130a 0xb448380030cd2 0x366a001c21d0022 0x12b4224401185de) (w 0x4467f402d8962 0x4761a288f0816f 0x2dd20a5c93f0006 0x9220e0c08f0cc2)))))))) (q (q (q (q (q (w 0x31d2124c023003e 0x23a213dc65903ce 0xc1d88bd50e12 0x2092146c3450b3a) (w 0x472163c0190046 0x1dfa08ec003051a 0xefc6aa428d99de 0x99a17ac77905cb)) (q (w 0xb8449642ff877e 0x11dc1fb83ed126a 0x14b42958cff07d6 0x167c5248a170022) (w 0x1674001850b0b46 0xc8608e893f1252 0x1ce436786ab1585 0xc8e2f887250e6e))) (q (q (w 0x1b3c5fc84a10e65 0x353c5ea8b5715ca 0xc8c39e8725077e 0x24cc43e8a830be2) (w 0x474452893f0642 0x142c05b411d8b3a 0x2243308c60816f 0xc861f58857162a)) (q (w 0x151a021c0930085 0xc96076850b064a 0xd4635e86950879 0x375a1abc66108c5) (w 0x9ac1e643718af2 0x80a1bac3131a1e 0x1504194832b0736 0xdb41b787c487c3)))) (q (q (q (w 0x11ce32c8d7e8807 0x2406b83e10a8d 0x35e00680f11b7a 0xc4184800311ae) (w 0x38b43da878513ae 0x142c08e852b07ee 0x21da256c341001a 0xc47388f11a32)) (q (w 0x1396210854689c3 0x12b61a084ad09c1 0xc472850111bd 0xfc41a084ad0b3a) (w 0x7062bc81c0895b 0x12b628584ad0a55 0x2e2a270c3bf1aad 0x23c4473872505ea))) (q (q (w 0xd042ce80031132 0x151a256c337095a 0x155e087813d1bea 0x187638483bf1a81) (w 0x199e0108017108d 0x53c133809b108d 0x199c0b9816d02a2 0x1874333c6670e7a)) (q (w 0xfdc0518045123e 0x167c39280eb0b3a 0x99a338c87b0332 0x1b6c1464775838a) (w 0x196413d8613038a 0x247437a867b08e6 0xc46b88f30ce2 0x14ac1f5852d0b3a))))) (q (q (q (q (w 0x35a146c7250a16 0x11dc3c287b5016e 0x167c2d1850b1c5a 0xb9c330835081af) (w 0x64404788670a06 0x239c2f3896f0332 0x35c1fb848f07da 0xfac00380030a7e)) (q (w 0x142c296852b0062 0xd4608e84ad051a 0x1c00183f701ad 0x142c296852b0062) (w 0xa341a8888b023a 0xf0c2cc4351895a 0x151c20d8c608b33 0x36f442a808f0cb6))) (q (q (w 0xe043ba467191f6 0x2e2c239827b09c2 0x44192810f0e4a 0x63c0c885990ce2) (w 0x35c24783ed0bce 0xfac003859d0006 0x142c296852b0062 0x12b4146859f0b46)) (q (w 0x220a13dc351023a 0x9ec06b83ed05c2 0x1674001828d06a2 0x14ac01883eb000e) (w 0x142c08e84ad0a5a 0x17bc2bc82fa84f7 0x167448d887b0362 0xa3613d850b0a56)))) (q (q (w 0x2c44170c1b106ed 0xb8446f42fb9202 0x116c4cd42e191ca 0xf842a3810f06e2) (w 0x80c12543258b3a 0x1b342c68723049a 0xc8c4b6424b8f72 0x180c189836b064a)) (q (w 0xc56882e10496 0x1da43dc80eb0b3a 0x1c29580310022 0x664285852d01da) (w 0x9ec08e828d05de 0x497 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,544992735355641897),(2,1182075622925584638699248678375628351238979588),(3,1491011),(5,13758898333),(6,67),(7,75565132589844066395652181),(8,391858251249393671),(9,1805979735667294212),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,85771705958532),(21,9408947469215828779170),(22,468426593351049284),(33,59243416400319521383055493),(57,1008906931979452512),(65,7969916788280344584325),(80,140203236565158),(81,17614197995917986568899581996653780998),(89,17114652865),(90,1008928370778177590),(91,123615875171906914477318165),(101,62870636581021727692275848),(102,7674638256168252850309),(107,1182071540866835580679389248207945569438703620),(108,98531033390331524731691014),(109,2576128491969815615468933743214658),(110,119989023840511190087385094),(114,1148541614467653792),(115,116010960257179),(133,125358621237405),(142,2555883223589989105891431940792384),(147,8043708269823003770934),(162,1148518522240155798),(165,76771438670028262756491328),(170,423386197419933718),(175,98967322140813),(178,123709958062225),(186,114905475432540),(187,1004406081533935756),(198,127005875363985),(211,140204511649982),(221,954875284611965093),(222,617050328923709508),(223,1933373),(224,123708548612265),(225,123709555335328),(236,125907235151892),(239,10773132750418941878276),(240,10773348923201055662084),(241,123709957570632),(246,1044961022799421613),(248,810742502202318980),(249,1026915284316102788),(250,1026919682362613892),(251,1026919682631049348),(257,1324083581899038726),(258,32040076413534073967386690),(267,819750800968704134),(268,126458468614348),(269,1144038015309430856),(271,100617394061364),(277,2150158273491421285300415744196626),(283,140202632183860),(284,604179122219459154038571679780),(286,1035937876733272169),(287,15369511069),(291,9261364533069216522436),(292,981897982156111924),(293,23294711926492595767294111017754662146705187315765),(296,16779214909),(297,9003051565393433362596),(301,9224218816401341038746),(304,17114603703),(306,74357498236005667501957255),(307,102266259734690),(317,347118256752144563158739776091305752059989),(320,302089409809570716549063753772),(321,130857454665901),(324,1071984268623061157),(325,67101360454354063468970132),(327,1067448230181314708),(328,846773498580074636),(332,3468402264857574277141),(334,30239925592079),(338,234198726703366148),(341,68009752131199995640807559),(346,10256777048639016419346),(352,122105418783589787358388268),(355,8043708269822064246824),(356,144294679032498808326202026140991415001134),(359,140203236507823),(367,869296994543485073),(370,17114579119),(378,1148539963455217826),(380,1099008066954502340),(381,564567759938657001732395540532),(382,9408654726442077364369),(383,1148522920823586978),(385,7748456756011550802067),(387,105014568083509),(389,631424986976067851716553605270),(390,26297162090371741957390355),(400,564560506457580327399326138384),(401,1148541614937309344),(407,981901280825409620),(409,9408879931166014644392),(423,33539064520742),(425,155037179830299),(426,47832917008403),(427,7674750867053080813704),(434,200118431744044),(435,9076770979996205965462),(436,3837377684775725842509),(440,8301940149613870891156),(442,16616688747296235092697038377055305734),(443,123709957939360),(444,869298643609600157),(446,1040449722765156487),(450,1148555360443572414),(453,127558449995952),(454,1482925),(467,1148524020670759074),(468,106115690905654),(471,69825297276990),(474,1148522920622260386),(477,70126220906302428157116551),(492,80273342496835),(497,887298196832829572),(498,896305396087570564),(499,950348591616016516),(500,124804368744580),(509,25390246441303524251942918),(510,11953940561512800755716),(513,14905446628856040955950),(521,954875284611965060),(522,1026932878649892996),(523,1026937276696404100),(524,1026937276964839556),(529,1468216364308684806),(530,1468220762757849094),(540,963883583378350214),(541,1035941177416278150),(542,38552277361872608571644550915801882760),(549,16779255996),(554,32040076413534073967444034),(555,140203706343646),(556,954849442665644116),(558,4464566976134219472937),(559,140203236565190),(566,1062976516995170461),(567,1513259508011958288),(568,1044961022799544484),(569,125907236102308),(570,1010197459141419770584160944150),(571,15053020595190753755202),(573,923326993851793540),(575,7933005268139679858836),(576,932334193106534532),(578,191321466445903),(579,986377388634980484),(580,98530922678336388128636934),(581,119860593524899),(585,468429892288651341),(587,1040457422434017446),(598,3671428135724769484076480245456981),(599,572024229395554336),(602,76775792619610144872046718),(604,107764219936820),(605,69824827482127),(624,1148539962515521686),(626,391858252457099271),(627,1013429776953188487),(633,1148548759145513122),(640,15101313225),(656,972888030498160785),(666,118761551593620),(670,129756869337236),(677,3837314625581896466439),(678,1062977070778040484),(680,999917878962077846),(683,70125114011554672592740434),(692,16711868617),(708,1405091243848321307151405925271752637778665478),(709,52232909922324),(712,8191327264454791561351),(728,311992929939422362203222278210),(745,257522056942888122233301475381),(752,140202632200246),(761,27381235811),(764,17113538614),(766,571992890830938160),(776,1099004217455452317),(779,1062977070777794724),(782,1148555359436914863),(784,1076488417469587590),(785,1121527164670107874),(787,7785431311700773118084),(790,1071984270166769830),(792,136904567062696),(802,1108005919353659542),(818,17114652855),(819,55012544980065540348362806),(823,9408902427720117624982),(825,3837377681477190885412),(826,980480551227332701892322541600),(828,2028451434957481487536541967368196),(840,201218077605934),(841,1044961022799618212),(852,1144045712428351662),(912,106115691282594),(924,1933500),(926,103915527094429),(932,125909249589412),(934,1148544913472061602),(938,140203706269886),(939,125355601207437),(941,1751936540138848260),(942,609126650398519927660924878935),(943,1769950938648330244),(944,230282539526695494737429979142),(945,1787965337157812228),(946,9187541525778134745284),(947,1751958533056086060),(948,1823994134176776196),(949,3318039),(950,1842008532686258180),(951,9076622340864584368191),(955,106115557081250),(956,103915996954786),(957,557140120588564122191585378376),(958,3350797),(959,9408947485157673500834),(964,9408911461862038323398),(966,3252503),(968,16442654804),(969,3350807),(970,1148539965200048290),(972,74357940962369784937676962),(973,3318043),(974,3350811),(975,1126002173572137122),(978,9408947485158948569250),(980,8412697195593711812805),(981,3252517),(983,3350821),(984,106115355779234),(986,3252519),(987,77078097870501143609884817),(989,3350823),(990,1769972931565568044),(991,14352044320389790793794),(992,1783483730447679532),(993,14499618272979467206722),(994,1819512527466643500),(995,1842030525603495980),(997,31435797989182994966487072),(998,1148544911525945506),(999,3350833),(1000,14794766178158820032578),(1001,65894390187793823386845316),(1003,3910998007541573992492),(1005,3350845),(1006,1126034060080431266),(1007,9003074053151376294045),(1008,1148553160816050353),(1009,981897982156251301),(1010,3318085),(1011,779213455983091860),(1012,125908041670832),(1014,3252551),(1015,3285319),(1016,3318087),(1018,14942340130748496445506),(1019,140204444582076),(1020,14610298737421724516418),(1021,136903627808916),(1022,125908377215123),(1023,14430150837),(1024,262470492148165809933201719312),(1025,1040433780048076967),(1026,3285329),(1031,17614299422823098871922676655381299204),(1034,311992929976338370547801489474),(1036,80273342496875),(1041,1040449725517078678),(1042,756685010740740136),(1046,1026900988382969956),(1052,900800198816596040),(1055,954843394345042004),(1056,864771401797632064),(1057,1143994578694602878),(1058,963850593599782998),(1059,819735405523927094),(1060,126453636186244),(1061,1008886589873487968),(1063,1130537661184376980),(1064,657604719426961424),(1069,534850247008262334054359171206),(1070,120411020501192),(1078,436884902143926289),(1081,7084401001952498221200),(1087,15053034108739421585474),(1088,810728206269186100),(1096,12685058112),(1099,127008023060627),(1101,127008694149255),(1103,1148544913740587177),(1105,15369470139),(1107,7969961830873688367239),(1110,3984965149811403989012),(1111,125909182521477),(1113,1108012515215138985),(1115,75264118746180302954217619),(1117,118761550553109),(1121,9261305965378909757502),(1126,515041091276020755919761637440),(1128,574473094970082794893888102536),(1134,3984965149812410720297),(1148,3837377668281373466660),(1160,9076798003793396162710),(1161,3837377668281373466665),(1173,1035953266741813289),(1185,1026930674324283433),(1187,2150098844208105591415719610859524),(1189,2150098844208105591415721020260358),(1191,8449581680390435315848),(1193,1117012568181407864),(1194,1040449725718405270),(1195,454893802491289620),(1196,103913848496181),(1198,1148545463832068262),(1199,8560329705973257527465),(1201,1116972980930379896),(1203,8449545640046664949916),(1218,572024230267854903),(1225,15369412734),(1231,505136361888357663348114980996),(1240,846764701413154949),(1244,137454792908861),(1248,51682885672982),(1249,6383316631413488566420),(1250,1071984270032773325),(1251,2576128490155799620174094440783916),(1253,1071984270166614182),(1254,137455329976493),(1255,67624126308374),(1256,51682885394454),(1257,34088551882774),(1258,17114693845),(1259,50583374045204),(1261,17114521813),(1262,10134519894),(1263,8053588008),(1265,130306355789908),(1266,16577888492),(1267,12147228712),(1269,8006697641899207491636),(1270,119305065365576),(1271,119305065463880),(1272,17114759356),(1273,118761551708341),(1274,51682885673030),(1275,17114300597),(1276,864760404399259712),(1277,1148553160883421371),(1278,17114341557),(1279,136905708339413),(1280,12147687464),(1281,1013428673481703560),(1282,1013428677173018784),(1283,119303454752840),(1284,119303454769224),(1285,8191327264457542975623),(1287,1099005867797004484),(1288,977386677893398592),(1289,73753182891143743537709225),(1290,105564458188854),(1291,4295409704),(1292,8523368657784919367830),(1293,135255031472338),(1294,572017632124526614),(1295,7933005284632488460420),(1296,118211795853513),(1299,8053489704),(1300,140204109037756),(1301,999917878962102407),(1302,977381180335259702),(1303,572024229194113079),(1304,887308094182588581),(1305,2435213424755130548228),(1306,855770251199168654),(1307,9999908916),(1308,7010605009111415439502),(1309,977380083239551028),(1310,10469507112),(1311,999885439275024526),(1312,15101141152),(1313,30240126828564),(1314,1116974629257904180),(1315,1876156),(1316,4295393320),(1317,16442359860),(1318,262470492037476332793191841836),(1320,1148549309572554914),(1321,16442654772),(1322,1148547662922252463),(1323,16778960957),(1326,572008835561603134),(1328,468429891147554852),(1329,16778698909),(1330,32040224014508261408079938),(1331,118761551708308),(1332,3624304680),(1333,11342676022),(1334,10469425192),(1335,8560262140434176327816),(1337,7181090856),(1338,11342381110),(1339,1062977069368484009),(1340,1679548),(1341,119305065381960),(1342,9076770979996205916295),(1344,954851638131720256),(1346,1540205),(1347,47834460618772),(1348,1013428677844189334),(1349,69825498669118),(1350,130857454837968),(1351,122060489244826),(1352,130857454837936),(1353,46733808001044),(1354,1933491),(1355,1126021967331434643),(1356,4685909891719199383574),(1357,32989040254996),(1359,88515048603696),(1360,97317584117820),(1361,136903425425460),(1362,16710549556),(1363,123709958062273),(1364,571992890495352870),(1365,9371954918370892693659),(1366,628941247698974383220416757902),(1367,8560320698775009566884),(1368,74357940935341590908985522),(1369,8560262140434176311432),(1370,572010484829143110),(1372,33551602609416438540681262),(1373,572008834085085206),(1374,3910998007541574017070),(1375,1216014784571498502),(1376,436900845800923153),(1377,140204243271902),(1378,262468981064678267941168398340),(1379,7969930299079226892424),(1381,436900846270783557),(1382,32989040255012),(1384,454914145604223049),(1385,16779149525),(1386,1126021967331868829),(1387,9003056068993060806852),(1388,1044961022799356068),(1389,34088551882790),(1391,8707908164912011411631),(1392,628940642424331266672850813070),(1393,3984965149814021595204),(1394,140202431103133),(1395,3837377660034230853670),(1396,571992890495377446),(1397,1148544913942175945),(1398,869299194305052829),(1399,896286151345365074),(1400,69822679752751),(1401,7932924196748646318227),(1402,1148555360443678935),(1403,8412616123095850721344),(1404,8781695134059420057773),(1405,1116998272919339061),(1406,136904768676053),(1407,100067437764742),(1408,1148555905367113890),(1409,936841641964216462),(1410,123314344747336099095494722),(1411,70126147096801536703266948),(1412,3726571094801937383432),(1413,454914145604149268),(1414,8191210155471317213334),(1415,3837377677628094857224),(1416,8412616116498780954676),(1417,38387896255751704210317356),(1418,8412616117598292582454),(1420,846779545021554828),(1421,436899746289025041),(1422,67623992074260),(1423,554002134774620228),(1424,1099005867797004452),(1425,382843355278901268),(1426,8560320698775009263749),(1427,108307600261140),(1428,69825297104947),(1429,436895898602676292),(1431,454899300049461268),(1432,9224227824150620070042),(1433,140204243271870),(1434,47834460635158),(1435,75264709114047156589224070),(1436,30240126844950),(1437,10773132750418941878293),(1438,129757741613220),(1439,846764701413179539),(1440,7674624745369370738828),(1441,7748434238013413949587),(1442,117110270566547),(1443,959367336481177747),(1444,113260906021007),(1445,986391683225854100),(1446,7010483410271739207822),(1448,999917878962200759),(1449,292766963879641105),(1450,7563957791726800871560),(1453,140204243165391),(1455,8302007728900203405472),(1456,9002984003701568995476),(1457,486445941139071012),(1458,1148547662855143593),(1459,130857454641328),(1460,7674638264415596716168),(1462,972895730301067411),(1463,9003042551046480740557),(1467,1837535724888014898),(1468,1013428677173125280),(1470,1013428677844263072),(1471,1098997070630109317),(1472,8781474434586324025489),(1473,9224227824150620029085),(1474,51683154124870),(1475,846779545021554836),(1476,1035937873579024425),(1477,16779092156),(1478,9076843046387410083975),(1479,1148553160883462334),(1480,140204511650014),(1481,8781690634858913120422),(1482,572008833883758630),(1483,9408911461862038323366),(1484,1040457422433992870),(1485,3837283095438514528273),(1486,8191210148874247389329),(1487,68916188101871350077071460),(1488,139646432968758),(1489,6936718953624775065733),(1490,134156257820795),(1492,119989355976491107170304004),(1493,6494006103054195196039),(1495,9076870068535266418886),(1496,609136323133309965396133789758),(1499,9261364533069014925476),(1500,9371972920119111884869),(1502,9371972920119112179817),(1503,8412616117600708796470),(1504,8412670170691841892436),(1505,140202833805519),(1506,8412616116501197168692),(1507,752170963067977783),(1508,454892702778163205),(1509,1098995421160833093),(1511,103908211294240),(1512,7047444454062500708488),(1513,382843355748802580),(1514,140204243140798),(1515,9261373529272213880982),(1516,7674633757517434462344),(1517,14698602653),(1518,968371786755506323),(1519,118209647976595),(1520,68917073599636132253114516),(1523,1121523866068074703),(1524,53332421550148),(1525,572010485097603104),(1526,17114521790),(1527,140202632470718),(1528,16376103099),(1529,3910984495093021786156),(1530,17114521793),(1531,1117015317564457080),(1532,981897982156210240),(1533,247725470047715335),(1534,1144034165945630846),(1535,62871559003799854209179781),(1536,1148524020469465248),(1537,53199119357155448965890183),(1538,616564265785070720821954609216),(1539,1098997070630109205),(1540,1026932878649893005),(1541,564565040962561218607280554141),(1542,118211795820692),(1544,972895730905170070),(1545,69827176046639),(1546,15369412765),(1547,69825296998447),(1548,91883048187080092137390096),(1551,972895731106496695),(1552,4021795574921199894572),(1554,13466600604851732316226),(1556,7969898751338625532039),(1559,8523395679932775022793),(1561,9076798001594171465878),(1562,140204243214558),(1563,17114579127),(1564,58830852235300),(1566,247725470584791078),(1567,14698324125),(1568,262473817100029646078455365636),(1569,1148536115364888630),(1570,3837377684772437008389),(1571,1148545463832150192),(1572,468429892825489444),(1573,9076766462650871070886),(1574,968378385771675814),(1575,103366241058964),(1576,4021732513529488326700),(1577,8523702366),(1578,69825297104955),(1579,69825297129531),(1580,28110329535436439895031814),(1581,4095528504721639063558),(1582,9076870067985376272585),(1583,1148544913740849353),(1585,9224470972345237651524),(1587,108312969494662),(1589,1026940575633997924),(1590,140203236507838),(1592,15101141149),(1593,7969961829224622252167),(1595,105011884277854),(1596,468400752277233669),(1597,217710752022574),(1598,58830852235332),(1599,69826370846779),(1600,1040457421293019305),(1601,140204108644525),(1602,17114243245),(1603,127008023109777),(1604,70126220825214540153864254),(1605,17114652847),(1607,224307821789230),(1608,6936768500367971557521),(1609,9408947490108965724326),(1610,14905446628855839596585),(1611,571992890025566240),(1612,9076843046387410460847),(1613,17114243229),(1614,981902380337037398),(1615,21103644601263457654040081686669410348),(1616,436895898267099168),(1617,134156257820859),(1620,1130539859737935992),(1621,1148544912331448496),(1622,17114243136),(1624,105011884048467),(1625,70126220906306276918108296),(1626,8523368657784785150088),(1627,1117012568382709880),(1628,13758931132),(1629,144296507045528899218114112860379381407750),(1630,9408938480159858024626),(1631,8523368650087532626056),(1633,77078097870501145153880262),(1634,9408947485157740609698),(1635,122408425186410819356295234),(1636,119688342092277903713206338),(1639,9371702663459204046949),(1640,549493036112338997),(1641,436895898266763281),(1643,2398355985748178935849),(1644,609136625549340423124380074134),(1645,8523395679932774949014),(1646,574473094970082794893887996036),(1647,609136625549358428175966994566),(1648,15436906723),(1649,8560262142083443769477),(1650,574473094970082798742581878982),(1652,7564011834922329342097),(1653,17114505421),(1654,936844940499099788),(1655,140204511772847),(1656,6493974569610130817159),(1657,1148554810553598168),(1658,3837359659931050475552),(1660,212945636320753039272520499204),(1661,1067478469435760772),(1662,67103426624814250410000526),(1663,15089819494550180372486),(1664,292766964148076561),(1665,1148538315999994054),(1666,140204444541154),(1667,88859257722867340760375319),(1668,118761551700173),(1669,1013428677307343008),(1670,1035945575395221638),(1671,2028404386586195586886435954900998),(1672,122604070322238),(1673,1843401),(1674,2089189),(1675,2048229),(1677,40878426359450087458638502489129926804),(1678,1044961021390258340),(1679,7932856639454627004456),(1680,1067410293070250052),(1681,1540269),(1682,4990042280206309504225034221305990),(1683,609136020532996765652469596294),(1684,47832447107091),(1685,972895730502000735),(1686,2435204416456364179460),(1688,756691059061342248),(1689,125908377215157),(1690,9003074085041173471396),(1691,9076770979996407218326),(1692,3837377684775725768740),(1694,1013431976446206112),(1695,1148545462221480112),(1697,1121515068766961797),(1698,1121530463204991192),(1699,1108007568621101266),(1700,123709756727450),(1701,127558718603460),(1702,15101313240),(1704,571992890830938144),(1705,1148541614534877392),(1709,123709958054089),(1710,15101264073),(1711,972863841108033671),(1712,1013431976379072695),(1713,1098997070629601427),(1715,13429698115552707969092),(1716,8191286718315256610966),(1717,1126034063100485789),(1718,8560262142083443753129),(1719,74357719601440902302261449),(1720,129757607370909),(1721,17114505277),(1722,118761551708356),(1724,69825498636355),(1726,140202833731774),(1728,17114456254),(1729,68010268680582949835636886),(1730,7932955736241568268438),(1731,8523368657784919343254),(1732,119311306784854),(1733,571992890495352854),(1734,9076798003793396162695),(1735,15839273117),(1736,137454792908988),(1737,137455329616029),(1738,7181320242),(1739,123709957996701),(1740,1126034063100485805),(1742,7969840204543939494021),(1743,123157449801782),(1744,1468218013576126470),(1745,17114775727),(1746,572010484829167638),(1747,136905574113496),(1749,999917878962151559),(1750,16712007895),(1751,136904768684247),(1752,73753182904656193364926645),(1753,574474002033395896488501248134),(1754,954873085387309188),(1755,123709555318944),(1756,16711999704),(1757,981897982155816976),(1758,26296571794562482562048004),(1759,32039854985043498058178566),(1760,81917643235378),(1761,118761551708317),(1762,17114521663),(1763,14430150813),(1764,140203706343614),(1765,70125667499474967975755911),(1766,17114652862),(1767,1148544912062988454),(1768,123709957972128),(1769,936844941103202449),(1770,299614134230816775455837233205),(1772,137455329968189),(1773,1040450275608510665),(1774,69826371084375),(1775,589329584920792349826102902918),(1777,572017629976780822),(1778,572011034853392434),(1779,262471399174598938578800705602),(1780,23576710133423741717233668),(1781,4685909891720273322016),(1782,892989),(1783,9224227824150620070045),(1784,114905475432480),(1787,4464566973385440542788),(1788,53332622811168),(1789,136903760986196),(1790,83019436843090),(1791,19948973304261589440970756),(1792,92917927051318),(1793,12876304794493026664514),(1794,1031448573777617060),(1795,21103746020738209601300213889958559748),(1796,8412679160296561352741),(1798,572004986935435337),(1799,572017631654699070),(1800,572017632325853246),(1801,1008926177124515936),(1802,130857454641353),(1803,262470492037476332790507159556),(1805,3837359664329499680836),(1807,127558718455984),(1808,454892702778335252),(1809,123709488234689),(1811,864795044384989340),(1812,454896551270432813),(1813,234199826416320516),(1814,119687567288493311217205314),(1815,8744770122914773704864),(1816,12147982390),(1817,17614096571487847391846150224063021060),(1818,14295834757),(1819,1022421581635739802),(1820,3726625148993387438100),(1821,15089914069593136472110),(1824,423386199232012307),(1825,604186074354943536047022768328),(1826,17114652897),(1827,1013420427144495249),(1828,963883583378350217),(1829,8560257638483816398993),(1830,81917307691044),(1832,109963310071862),(1833,8707908163813708046500),(1834,9076870068535266394247),(1836,262470492037476336092599304198),(1840,32038674285319895036256262),(1841,98964503035956),(1842,2619734925730520383492),(1843,1148555359906750654),(1844,4095654608808867905580),(1845,10884056418588134064165),(1846,4685909895568966598718),(1848,69825297096763),(1849,604186074354943536044875022504),(1851,122060287959238),(1852,88515048620080),(1853,125351036977206),(1854,628940642682630724100044357767),(1855,1652879341253935148),(1856,1035941177416278183),(1858,454896551270432809),(1859,292763115857453076),(1860,3837377684774920200197),(1861,1035941177416278159),(1862,454910297112125460),(1863,1643872141999194156),(1864,3837377666631099293704),(1865,3837377684775725506565),(1866,3837359658831538552840),(1867,69826370871355),(1868,17613609726801645310645872814238875652),(1870,32038674249289998237229062),(1871,1116998272785121335),(1872,14905541226988472623148),(1873,972894627433619589),(1874,3136189716049103593478),(1875,270245118056210477),(1876,972863841108107399),(1878,1010197459362776192571587182654),(1879,243207025469734916),(1880,319785261900906500),(1881,31435797935129352399659049),(1882,1416241614287347687134003805873288013120970758),(1884,2576128491969778721973088668893246),(1888,125357278396470),(1890,7305658333200229924999),(1891,12953288758),(1895,123158255108148),(1896,172881056005563541084963187352185109266436),(1898,243207025671061508),(1899,28412966863737468869582852),(1902,1837537925454864445),(1903,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749552 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc8c39e861d1349 0x66412589991182 0x12b4295859d05f6 0x92e13d87250a16) (w 0x222c4448ad103c5 0x9ec285859d0496 0x92e2ff8e6283c7 0x222213dc11309c9)) (q (w 0x78a146c199034a 0x189430941e39a2a 0x19ec231843d0d72 0x196c438850305ce) (w 0x25e437a8191011e 0x123c1f689ad0bce 0x1c29f80d707ee 0x23c4295803107d6))) (q (q (w 0x225449381990006 0x78c285811d0a5a 0x1674568821a81af 0x19ec25a411d9346) (w 0x268c08e89ad0dea 0x142c0f1889501ae 0x68442640d78b3a 0x30dc06b411d8332)) (q (w 0xcec47841e38b3a 0x35e00180d703c6 0x27da0f1c19910ed 0xc534421b85ea) (w 0xbd61a088e485c3 0x52427380871049 0x209217dc5790bda 0x86a192c01f0032)))) (q (q (q (w 0xc1a083519132 0xb4406343818b3a 0x5cc0bd873d07c3 0x8da0bdc09302d6) (w 0x31a11bc3810b3a 0x1cf419143818152 0x3d407e884a8647 0xb4c16e826688b7)) (q (w 0x12d619d891a895b 0x1d8c1aa83530619 0x2dc18b852f0066 0x1e74285801105de) (w 0x2d62ce80b4861b 0x2541a9c15104cd 0x139639e817302da 0x1fe4186859d0bc1))) (q (q (w 0x342d18b050b2e 0x30dc11b80d70b06 0x2d605a84e78b3a 0x125440d8cff0a5d) (w 0x16662c188150b5e 0x1214409830d1019 0x142c00885830b32 0x24ca2f0c00d0b5f)) (q (w 0x178405a461d868a 0x2d611b80d709ce 0x247a273c003142d 0x16744508323059e) (w 0x2d413080b5034a 0x17860018a6c859f 0x1782312cb911119 0xd1449642cf859e))))) (q (q (q (q (w 0x9cc13580ba8ce3 0x17542d780d684e7 0xb3c18f8007016a 0xecc13340b5846e) (w 0x32044da42378772 0xece19d8926859f 0x2d4391c00311e2 0x23c41a2893e8eeb)) (q (w 0x1e1e1a088f08f0b 0x24323cbc0b50006 0x38b418687d58682 0x160c2d18597160a) (w 0x259400188f101ae 0x2432403c775016a 0x1dd440387970b5e 0x2d606b80b512ca))) (q (q (w 0x162206bc66108c9 0x1b5c5c145af87e2 0x142c14c852c8eeb 0x24b404783568533) (w 0x134c1f5841b0882 0x19be341866e86af 0xf5c4f886cf0fc1 0x68c43b83891b1e)) (q (w 0x1e5e00188d90762 0x1db43018edd0d99 0x14bc01986790c07 0x32ea3f0ca431536) (w 0x16262c4841d0b5e 0x177a2d7c3450f2d 0x142c295854306ae 0x201e156877886af)))) (q (q (q (w 0x202e2e485d117f1 0x203639286810e65 0x54c14548118df2 0x13a427a8bf91016) (w 0x2294047866108c6 0x1e5c05a8356902b 0x142c2c443578b5e 0x1f8617787e08b13)) (q (w 0x3c38488b30e79 0x1f840758815126e 0x43c39288a50f2e 0x106c4e081990222) (w 0x442a18589125a 0x21f465688f50a16 0x341ab80b509ce 0x2f2430143578b5e))) (q (q (w 0x139e2978317062a 0x12ac220880909c5 0xa640c88cff091e 0x178c4eb85df0a56) (w 0x142c2a18051001a 0xcdc46a42999382 0x326c46a44e391ae 0x11b448245af90ee)) (q (w 0x34b4017860f0cee 0x180e44e800d0a52 0x118c0c8850310a9 0x1d8c04786610cea) (w 0x14bc1f583f91622 0x347318d150c06 0x142c2a180510836 0x29a42d78c9b0222)))))) (q (q (q (q (q (w 0x2d44e082990006 0x2b403245af86ae 0xa3c39d4207840e 0x8c00f80248c07) (w 0x17242e887978032 0x21e443a88110436 0x373447445af8b5e 0x235c44c866f076a)) (q (w 0xc43b89c1021e 0xc241e187151d3e 0x202605a83570b5e 0xc8423181911be1) (w 0xc86330808f07d6 0x118e2a180511d49 0x345419048118a16 0x2044297833b122a))) (q (q (w 0xc8628585430836 0x3440b982d10e79 0x373240ac4f7012e 0x10f2183cdcf060e) (w 0x106640a8bff0832 0x231443482e70a06 0x23c68a8661060e 0x2240a4443d8a7e)) (q (w 0x64421e857f10be 0x3bc3b18675031e 0xc8408887e101d6 0x175438a853f0a46) (w 0x1442c4841b021e 0x16bc28585431382 0x3405a83570532 0x10f62f083219012)))) (q (q (q (w 0x220c21e83071119 0xa642d785890642 0x27042a1841b00a2 0x2d4285800d06ae) (w 0xc860a7828a8533 0x384a1abc0031491 0xbd221ec5c90ba2 0x170c1a842f58006)) (q (w 0xa6400182f50682 0xd461f581c085eb 0x694270832310f1 0x24044e0810f0b86) (w 0xa6405a82f5113a 0x1626019867885eb 0x23922d7c61d11c9 0x162225ac003096a))) (q (q (w 0x14bc296831709ce 0x12d614c84b48b13 0x266a2f0c36f1c51 0x1f1233ac41b060e) (w 0x266a33ccd0f06da 0x524121823b12ba 0x148c07586750afe 0xc47287150a7e)) (q (w 0x2dda11dc28d0836 0x8ac01985870eda 0x14bc52184e70b12 0xbbc088823b0a5a) (w 0x43c2a18051096a 0x2d4285894d1382 0xc8a11dc2f50532 0x2ec0ca42f589c2))))) (q (q (q (q (w 0xbd62e182f48647 0x193c34a82dd0d6d 0x1f141cb8ada896b 0x170c5c844e78406) (w 0x43c39282f5118a 0x2d44e0823b051a 0x170c31242998532 0x8ee11d82990e4a)) (q (w 0x49a14cc01f058d 0xcec48a4127803e 0x52e11d814a858f 0x106c21f82cf1771) (w 0xc11d8786859f 0x19d65c382668c4b 0x139c14987878e7a 0x1a0c33d89ad0bc2))) (q (q (w 0xbbc46988f108da 0x3ac0018199136a 0x1d7c3d98769112a 0x142c2a1805101de) (w 0x259405a814b1382 0x8ec312890d01da 0x189448689c11022 0x1c8a0a5c0b50476)) (q (w 0x4442c444e78476 0x1444b284e705de 0x24344e0850b0a86 0x52c05a823b0c4a) (w 0x290c0e6847089cf 0x26d449386490bf6 0x139c21f82cf1772 0x150c0a5852f07d6)))) (q (q (q (w 0x8ec4788625121a 0x2d6001850b016a 0x80a0a5c29b0405 0x8ee194832b0746) (w 0x183a167c11b0641 0xa7c10143218cee 0x80c3dd8c8e88e3 0xcb414f805309cf)) (q (w 0x16ac28585471bc6 0x162600180b5073a 0x1132312c5791851 0x1c8e1f9852f0052) (w 0x38ca3f0c1a5059d 0x124422a480987e6 0x237c404852b0892 0x167446d850b0a02))) (q (q (w 0x169447285ab0b52 0x15040898003016a 0x29a41ce83550b12 0x204600180b506ae) (w 0x2e54259829f09cd 0x144001839d0e96 0x2d44e0850b0a86 0xc4088a69102b)) (q (w 0x9ac1e9481186ae 0x207601082ce9037 0x10842a380470899 0x1c8c6de852e903f) (w 0xe741aa850b1012 0x20860898357016a 0x1a42408c3411021 0x17cc6f248378546))))))) (q (q (q (q (q (q (w 0x34414381f69153 0x23ea459c24517fe 0x24042a088210a02 0x16942d485ab0b12) (w 0x23dc17088150b3a 0xb8605a83571022 0xd5e104820d0ccd 0x11b4280c6ab0c59)) (q (w 0x246c45085f10c9e 0x151c20d891f06ae 0x14bc0758ea510f6 0x1674170850b103e) (w 0xcec2d2891b034a 0x167469e4589816a 0x69448d89150af2 0x16942c4833b1236))) (q (q (w 0x13b42f84589816a 0x28c24683250ccf 0x54c17d88df103e 0x3ac43b82cf0516) (w 0x239409181a50a5e 0x142c2c4889911ae 0x16942ce82e10006 0x99a051c0b50b52)) (q (w 0x11ca167c237161a 0x134c2f8432583d6 0x125406d4589889e 0x169405183db0b52) (w 0xc9442340db816a 0x10fc4048b15008a 0xf6c1f585ab0b52 0x21ec3f080ed0146)))) (q (q (q (w 0x275c075859d05c2 0x2d42d2891b01b6 0x247a192c33b1142 0x38041b885570ca6) (w 0x275c0758325122a 0xcec48d81a501b6 0xfac05a85a50a16 0x1cf430140db8146)) (q (w 0x1ba419a83b9046e 0x812192c6e10da6 0x2d42d585a90b4a 0x11c2c4420587b6) (w 0x237c404822b0a8e 0x1f84145815305f6 0x14b407580ed10ee 0x23940d28123040a))) (q (q (w 0xf6c06d889911ae 0x16942d485ab0146 0x2d4001850b0b3a 0x3bc73240a385c2) (w 0x2704297854301da 0x28c170850b001a 0xdbc179828081b7 0xe7c38e87611466)) (q (w 0xf6c2858eb9101e 0xfcc62b8051092a 0x1bd4123428187e2 0xbee68b86590cf6) (w 0x2d20e0c1c11259 0x270428585430502 0xc5a140c2e10146 0x1ebc1b782f303c2))))) (q (q (q (q (w 0xa0458287611466 0x14a41ed82e10006 0xfc41f989c100a2 0x142c2a180b51c1a) (w 0xf1c3b042818146 0x12ac25985e50e96 0xa0450b45579cb2 0x36a140c0db0006)) (q (w 0xcec140891506a2 0x12541ed85568b13 0x155e50b80510b2a 0x162448d89c10a86) (w 0x2d4001850b0502 0xcec06d80a305c2 0x28c23189c08b13 0xb842c4850b0a5a))) (q (q (w 0x1626638887688c7 0x118c001828111be 0x180e752852c8503 0x150c02882e10502) (w 0xa0605189c10a16 0xc5c18a827103c1 0x8ac58282f30f5e 0x142c70683f307e2)) (q (w 0x36c2ab85290b2a 0x27042a188db016a 0x142c14088e50146 0x180c001846305c2) (w 0x142c2a1805105c2 0x38a2051c0a31382 0x21fc36685f31baa 0xa6c3a083a10f7a)))) (q (q (q (w 0xcac19487b30f76 0xbbc28585410476 0x36e2d5831f000e 0x11dc115c4910891) (w 0x1c8c088876d1012 0x4400180db0a8e 0x28c18f80070a16 0x2d42d585a905c2)) (q (w 0x1ee43f8842281b7 0x8ee2d585410476 0x2bc414e832307a1 0xdbc33c4281873a) (w 0xa04101429d86ea 0x1e8c3b887b300ea 0x1d6c3af8491093a 0x14bc07784550ec6))) (q (q (w 0xbbc574831f000e 0x4442d585a9040a 0x4406d823b0a8e 0xb8400180b505de) (w 0x19c2102c0a30a16 0x3ac146832386e2 0x385a211c5d506e3 0x14bc18b84950066)) (q (w 0x43c08882050846 0x16ac06d823b0a8e 0x4417780030b52 0x2d418f80070a16) (w 0x8ee2ea80a305c2 0x3ab46ee83a30d21 0x20f418f800708aa 0x2b6c238874a8847)))))) (q (q (q (q (q (w 0x2f41368ea688c7 0xe8c1d08abf0f82 0x1274228807108c6 0x1ecc0cb84230922) (w 0x1d7c3c087a30ee2 0x3bc05b87630eb6 0x205417780030a5e 0x444fa80b51c1a)) (q (w 0xb844e081110a16 0x1c6051831f000e 0xfc4404876d1151 0x383403880bd87e6) (w 0x142c00882ef016a 0x2704088831f000e 0x14ba038c0a305c2 0x3ab20cbc5d506e2))) (q (q (w 0x1db43b187c10746 0xdc6738803304e2 0x14a424a8761062e 0x43c0888071032e) (w 0x8ec4fa88151382 0x1c285801105de 0x28c17080b5063e 0x81430e41978baa)) (q (w 0x8ee0cb80b50b4a 0x165c2ca830d0ff1 0x142c7068071160a 0xb8405a831f000e) (w 0x12541b840718146 0xbbc2978317062a 0x2ea186c31f000e 0xc4a05dc27704da)))) (q (q (q (w 0x1f040c980bb04e6 0x12ec1d183a10bca 0x165c5828ead0956 0x27d418f800705de) (w 0x1d430e80bb8f46 0x2dc3b1875b0ee2 0x444038830d01de 0x8ec4fa88151382)) (q (w 0x142c0088003032e 0xb8405a831f000e 0xa0414e41978146 0xc7c00382ef073a) (w 0x18741a281c08477 0xfdc24c848f0476 0x16ac404847700ea 0x2d400185a50b52))) (q (q (w 0x1da405b852b07d6 0x1d6c3b887630f46 0xc7c003801101de 0x142c0cb852d01da) (w 0x18720e0c2e10146 0x364075828d0646 0x20544e08eb5021e 0x2dc3f981c113ea)) (q (w 0xbbc0cb852b0a5a 0xc7c003850b0022 0x65e05182e1016a 0x237c46c8579154d) (w 0x23942ce80db040a 0x65c00180b50b4a 0x12341fb877a81b7 0x3b405b880908ee))))) (q (q (q (q (w 0x36c295852d07d6 0x16942d485ab11ca 0x4418480030b3a 0x2d418f80070a16) (w 0x36e0cb80a305c2 0x15e43128d9d1049 0x2ec0b688e5029e 0x1d6c3b880750712)) (q (w 0x3bc05b88770ec6 0x1c418688df01d6 0x43c4fa850b0022 0x23640d189c10222) (w 0xc7c00380db102a 0xc05182e1016a 0xa3c4cf4071832e 0x391c6c78b791b3a))) (q (q (w 0x7061c481a30af2 0x237c0e080d911c9 0x2dc75a88770fe6 0x1c4295852d01d6) (w 0x20544e088d9021e 0xc0cb80db13ea 0x1c285801105de 0x28c17080b5063e)) (q (w 0x28e3d883d680e3 0xc4758341120d 0xc53940b580e2 0x142c33686cd05de) (w 0xe03880b50cd6 0x18aa038c1e715b1 0x64458d40b58d32 0x36e28285f481b3)))) (q (q (q (w 0x199a0cbc5c112a5 0x17244a941c18b82 0x1e603c8c02840b 0x8ee33d86590c29) (w 0x62a139c68904cd 0x46c42342778552 0xa7608d882c8503 0xb863a2868d0c55)) (q (w 0x99a186c50b1d19 0xb6c03c43238526 0xdc600a81f680f3 0x1dfa211cae512a5) (w 0x368c39e4471998a 0x8740018a268933 0x12ee5c889b2893b 0x185a22bc6a108ad))) (q (q (w 0x8122abc67d0802 0xedc25642058ba2 0x99c40180b48b57 0x185e37087290c07) (w 0x18b230ec2ef1b15 0x48414046258d1a 0x19ae10e89de8503 0x254a338c3b71619)) (q (w 0xa2c2f8815309da 0x19e60d88dd1119e 0x254a244c4890bbd 0x70c2db872389f2) (w 0xcd23b0c5f50bde 0x13d435f47718772 0x1dfe3698d048ef7 0x21ba312c41b0c49)))))))) (q (q (q (q (q (q (q (w 0x7823c0c0891582 0x78618a831706de 0xe74231c21d08c5 0x3694089875f0f66) (w 0x1f8624e80ed01de 0x1ecc1ce84630939 0x44c54383f90ebe 0x3694088800312c2)) (q (w 0x203e16183d088c7 0x142c56884850b31 0x362c0018961093a 0xbbc13d8cff1026) (w 0x17bc4f7833b124a 0x127428588930362 0xc4d0859d12c2 0x17bc74689ee84f7))) (q (q (w 0x224c28581b1090b 0xc4d0859d04f6 0x3ac33c889284f7 0x1276087859d0006) (w 0x12122ccc9ef0bdd 0x19ac13d849d034a 0x1674001850b1342 0x26fc39284ba84f7)) (q (w 0x9ec001859d0b4a 0x18ca242c9c104f7 0x27bc5bc449d8872 0x26ca25dc9a112ee) (w 0x254c408c68108da 0x233c0e086790b6e 0x43c44981b101d6 0x204e00189a1090a)))) (q (q (q (w 0xc344bb8351150d 0x342c2db895286a3 0xc1a889a0902b 0x1a0c13343519026) (w 0x25843f08a749027 0x29d23f0c003137e 0x1f8400189bf08c6 0x1a5470a820488c7)) (q (w 0xb023f0c7251722 0x2d9c10242c1872e 0x9044d98b910d2a 0xc2bf81490486) (w 0x26ca120c53f0a46 0x904121c6610fc2 0x1c9408785d50006 0x224c0cc80eb08c6))) (q (q (w 0xc53a42418006 0xc341218976903f 0x277c12084630006 0x87413d8351090a) (w 0x13e465442418006 0x1662121c1c11a2e 0x8ea13dc9a1034a 0xc3637a8d170dc2)) (q (w 0x345c35f87290959 0x233c32c867b0486 0xd461b581728487 0x27bc13d84bb1029) (w 0x9ee4d081a512ee 0x9044d581a50485 0x108a121c0031342 0x1d4c3aa86dd0d4e))))) (q (q (q (q (w 0x1cdc343873d077e 0x1c9437a88cf0e66 0x16944df88930847 0xc12089ab0b3a) (w 0x1c6c51742438486 0x90c12089ab1a2e 0x812121c81f0006 0x1bd421187330d0e)) (q (w 0x224c12189bf0e4a 0x277c00182411356 0xcd2120c003043a 0x2d413342439692) (w 0x8dc19a86e90602 0x13e43f143018e22 0x259c17d872709da 0x1f5a186cd17061a))) (q (q (w 0xd361a6842384e2 0x228414080fd02f5 0x1744093417b8112 0x1cf439b44638b92) (w 0x12ee0e2823a890b 0x80a276c7150cd5 0x165c29645999cd6 0x20560e98ed08cd7)) (q (w 0x207e39c867711b9 0x1944410c57d0e31 0x192c60246518e06 0x1cdc370872714f2) (w 0xdac48948a98dde 0x23641f888a9117f 0x24dc328892d09da 0x17421c48a98dde)))) (q (q (q (w 0x232e3188934918f 0xd1c27683091152 0x22a626f8b9a89db 0x23b632586551349) (w 0x1c943a884cb17a9 0x248e392844a9213 0x13b41a3834311e9 0x24ee39083d689db)) (q (w 0x22b2404c3db1011 0x18b2456c3191bda 0x1a0c1d3494d8d2e 0x24b431d88ca92b7) (w 0x1c641a489df0afa 0x13b431a86ef0e2a 0x1cda276c3470686 0x2e0c13348cb8e4e))) (q (q (w 0x25d6108830092bb 0xed24cfc08d17b1 0x237a4d4cdcd0d06 0xa140f849bd8afa) (w 0xd1c38189369393 0x256c51444ed89da 0x1a5c35e49d79b9a 0x254c65b87b113b3)) (q (w 0x278646787270e52 0x224c1c4800b0e6e 0xc4bb800313d3 0x113420d879893df) (w 0x15fc087814900ce 0x14fc29185d51b4a 0x6bc07583f1087e 0x224c1c489d7137e)))))) (q (q (q (q (q (w 0xc467850b1d1a 0x254c262866693eb 0x268439b87990e4e 0xe240d7800b13ea) (w 0xc46789ef1126 0xf5c5c187b093df 0x363c341872113eb 0x233c4498389035e)) (q (w 0x27bc506c6d70da2 0x1a0c49d49ef8006 0xe244678d8f0d62 0xc4f78893035e) (w 0x13b400189b309da 0x28c44f08d988d63 0x19ec30986150802 0x25dc32385fb0dea))) (q (q (w 0x26cc19f86b11356 0x24ee27680030482 0x19ec321800b1c85 0x10fc44985fb0dea) (w 0x26ac4d985231276 0x1ac627680030d62 0x32e230ccba30c31 0x1045188413070e)) (q (w 0x19ec32186130c2a 0x224a49dc5fb0dea 0x1ac436c86cf1b26 0x1512358c4ed0006) (w 0x3f430c49e18226 0x18b230cc6f50812 0x27a44bb49ef854e 0x13b450684ed1366)))) (q (q (q (w 0x1ada4f4c6b10c6a 0x1f3434a8dcd12b6 0x18ec49d89aa92b7 0xc2421f834513be) (w 0x1ac44f484ed0a46 0x258a4f4c4ed1366 0x17c3174a0d80fe 0x27a419f890a9447)) (q (w 0x7bc6da49e989da 0x122467f87f2944b 0x18a2244c50b0a5a 0x1cdc35686cf0da6) (w 0xe5438d818f07ae 0x12ac70787430bca 0x165439c8e590966 0x106c02884890b2e))) (q (q (w 0x142c2d28ab51382 0x293e52089989467 0x293c31c8a4111c9 0x1f8c27486be949f) (w 0x184c39387b10802 0x2e2c45187e38c2a 0x293c37a85fb0cf6 0x290445e4a4f8c6a)) (q (w 0x250a527c1a3149e 0x293a52cc8df1276 0x296431a800d1466 0x148c35889e90612) (w 0x222c34c8a909467 0x21dc43a86390eee 0x2662527c3890c6a 0x293a52dc8e50c72))))) (q (q (q (q (w 0x1ac44f48a3307aa 0x293e37a8b209467 0x72c44c86391182 0x7da52fc635038a) (w 0xd1451941f78cf6 0x228c37087e29467 0x1f8e33d86f51716 0x24ac3f183891119)) (q (w 0xd14462863511d2 0x27a43588a3312e2 0x29c666789ac9467 0x296452f87e312b6) (w 0x19ec4d64a598c6a 0x23c434c86390d6e 0x297c3d8895b0eee 0x372253fc37b0c6a))) (q (q (w 0x29fc52c4a838d46 0x29fe351862a94b3 0xc24291834514b1 0x1ddc3d88a5494b3) (w 0x24ac33d8b8b06f6 0x295639288c50c6a 0x26d452a834511d1 0x27a43588a3314b2)) (q (w 0x292431c89029467 0x18e446a4a55867e 0x289447d4a599206 0x19ec3f186150c26) (w 0x297c52a86f50bf6 0x27a435886350a46 0x1a6435b4a559466 0x1ddc548c67b0f62)))) (q (q (q (w 0xdec1c1889d14b2 0x27a4358863514aa 0x241252ac3451466 0x28ce5198a55067e) (w 0x185430983831449 0x1bd42fd867b1276 0xd1431a823d11ce 0x148c21f863d0c6e)) (q (w 0x1ac64f486b11466 0x232431c87e3134d 0xd1447549e98c6a 0x26dc00189e9144b) (w 0x27a6358897309da 0x23ac31c8a91134d 0x27a41bd8777068a 0xc31a89af1192))) (q (q (w 0x27a627686b1136e 0xc4f4863d1449 0x1ac627686b1136e 0x27a60a887291661) (w 0x2a0a512c64d12b5 0x28ce3bb8387074e 0x1f8a52ac6f51355 0x13fc3f447e38cae)) (q (w 0x2a0e39080a28fd3 0x8c00c801f1071 0x290c3028a869523 0xbea553c003153b) (w 0x360a55bca8707d6 0x1a643bb4abf8b82 0x228c3d84ac98d6e 0x1c9c34b8bf88f63))))))) (q (q (q (q (q (q (w 0x9f465c8b8b0d6e 0x18547398613050a 0x24dc37a867b0bf6 0x18d410e8639126a) (w 0x1dcc03a80ba959f 0x2dc3af87630912 0x31c449985a50022 0x142c07780ed10fa)) (q (w 0xc56789391252 0x1ac449e88f5125a 0x2ee553807589da 0x23d23b9c4291299) (w 0x1ac4276893d0176 0x24f40018acf142e 0x2ada05dc6b109da 0xc56788d900ea))) (q (q (w 0x2ec49a84ed127a 0xc5678a170d62 0x1d635884ed127a 0x104c24f846d12cd) (w 0x17ec11d861303d6 0x24d449b867b0dea 0x18d4452843f0c6e 0x202a05dcacf11b2)) (q (w 0x18d45c886951c2a 0x24b403a893f0e4a 0x13b449e80030176 0x1ac449b86b10a46) (w 0x2ee34184b480eb 0x1c24133880314fd 0x24a62008ad6896b 0x1afa4a6c4e913b1)))) (q (q (q (w 0x18e44f349678d02 0x13b449e800300ea 0x202c5c849d98d62 0x1a6427486b493cf) (w 0x228c393826717f2 0x29fe33d88a51716 0x1ad435b845313dd 0x100453f87790d32)) (q (w 0x24dc2fd81ed0c26 0x18d4452863d125a 0x24da4f7c67b0df2 0x23640f486150bf6) (w 0x276449a867b13de 0x1ac449e80030c6a 0x1d603a86f909da 0x99c40186a50c55))) (q (q (w 0x1b64393872917f2 0x10a43cc44ed914a 0x1ac6467872712a6 0x1ac24eccbf104cd) (w 0x194453c87370db2 0x1a5c24582668d63 0x1c9c39486230d32 0x27be34086830dc2)) (q (w 0x29fe34a869717f9 0x1a0c55bc3b704cd 0x1fde3fb8dcd1916 0x1ce44f7c9ef0e6d) (w 0x1ac63588977159f 0x2b5e325864d12ed 0x9fc35b4ad98d62 0x48c4ba4add8d06))))) (q (q (q (q (w 0x233c449873d0722 0x2c3616c8b6892eb 0x7544ba8acd1249 0xdac56b86511216) (w 0x25d432889aa92eb 0x2b3448a465195b2 0x754358836b067a 0x19444bb88fb12de)) (q (w 0x27c4a9465195ae 0x1ac60b6817302a6 0x164a4bac0871419 0x283636a86d102ae) (w 0x96a56cc6971add 0x1ce4341826702ae 0x1b444498a7912a6 0x2b6437788cf0dae))) (q (q (w 0x25dc36786d31932 0x2d2a12dcad70dde 0x664521895301d6 0x96c492889314f2) (w 0x25dc56c8a5303aa 0x2b5c36786d30dde 0x2d415386b684b7 0x1cc4449873d0d32)) (q (w 0x1b4c3678ad704b6 0x1bbc4d586ef119e 0x37bc133425b8ca2 0x368c2e8848b0ca3) (w 0x29e43928c37077a 0x294e51d8cf28e63 0x1bbc22586d91041 0x208636c87368897)))) (q (q (q (w 0x96c4b8865d0895 0x2a9618f8aa48897 0x1cf41c8869d09e5 0x754566891e95af) (w 0x96c19e89a506d6 0x1bbc5294b178896 0x32a529c8fb0cba 0x140c29082d90152)) (q (w 0x35440c888550116 0x43c51d88790e7a 0x22741b580751b4a 0x2402065c8f311f6) (w 0x294c48680cb1a26 0x112c58b88fb154a 0x1852065c25b1366 0x1b6c5c58e73050a))) (q (q (w 0x195433d86f50db2 0x112e31880ca84b7 0x1cea51dc1230669 0x2c9c3094a538e4e) (w 0x1bd439d86e1154b 0x32da58bc6570cf6 0xacc51a86b902a6 0xcd4159c2a70562)) (q (w 0x1b6c37482370246 0x2c5c1c8873d1ce6 0x233c33d86f50a16 0x19258bc8930cae) (w 0x62c1f1833100fe 0x131c26784cb029e 0x186435882891386 0x233c73986130c2a)))))) (q (q (q (q (q (w 0x32dc0cc81230cae 0x186637a867b14a6 0x1864358c6e10e75 0x224c075867b0dea) (w 0xacc1924619962e 0x1cf473982370db6 0x48c0cc86190722 0x19ec37a8b1701d6)) (q (w 0xace4498657119e 0xd2a30cc1f90c49 0x32c22589770566 0x1c62065c0750786) (w 0x19743778707137a 0x2d0c41242b391be 0x3ac0a4808700fe 0x43c39b836b1536))) (q (q (w 0x1b7436f88f11b4a 0x78c38c8cf30db2 0xacc46b89bd10ee 0x237c32e86ef11aa) (w 0x23bc46f8d1311ca 0xfc430740cb8196 0x1bbc4f742b383aa 0x29e453f86228897)) (q (w 0x112c39a86e10e4e 0x27c44da47078dde 0xbfe1db82fe937b 0x1c1c4dec6ef1379) (w 0xace31d82b28e0f 0x23044d684991115 0x270e31d8eb28933 0x270c4d687010931)))) (q (q (q (w 0x192c4de449986d6 0xaca24cc4990e0e 0x2f9c63542b3950a 0x112c39a8a530dc2) (w 0x1bbc1598a79134a 0x112c15988ec8897 0xb640ba86bc8567 0x16942f1819110ce)) (q (w 0x2ad20bac8c10e7a 0xc5467f8b05083a 0x142c2d282ef13c2 0x112c47681748897) (w 0x222c39e89a50d32 0x270c4d388c1123a 0x1d424c82b306d6 0x7e43164175800e))) (q (q (w 0x24143258ace8567 0x348435b444b8dde 0x1b842fb8c628933 0x21e439e86990c46) (w 0x18ec22589050c96 0x5d444e89031622 0x1bbc065843f067a 0x112e1b589c282eb)) (q (w 0x132405a82af1559 0x1ca43418e1304ce 0x1ce43cc86e10e4e 0x1c0c6a2813d0e6e) (w 0x22f449186ef0a7e 0xa344cd864b14f2 0x15ec41087188e0f 0x17d23ccc7070dde))))) (q (q (q (q (w 0x15ec39c86af051a 0xfc445f87070f32 0x1abe06581750c76 0x15ec4768d451349) (w 0x5d437786af1332 0x192c2bd8d448d5f 0x1abc48089050af7 0x62a0bac6ef02ea)) (q (w 0x18c40ba46af846e 0x1cdc393829882eb 0x36940898cbb0952 0x1bbc53c87f711e2) (w 0xfc446d889911d6 0x1c1e19e88d70a16 0x36940898dff1551 0x368c07780ed11e2))) (q (q (w 0x1c1c39e852f0526 0xfc446d88990e06 0x1d4285887705de 0x1c1e474833d11ae) (w 0x1c1c472857b11d1 0x239a383c8d50dde 0x32c0ba87070c62 0x18ec225881e82eb)) (q (w 0xa14523444b87e2 0x17ec73986150e0f 0x1e6633d86f50c86 0x23bc22589ab1366) (w 0x32e06581751216 0x2f4a0bac6431a69 0x13ac064444b87d6 0x1fde0cf85f489d7)))) (q (q (q (w 0x100a410c4d90bc9 0x1ca413949238ed2 0x10f621e8c3684e7 0x1cec34482370ca1) (w 0x26f634387328ca3 0x270e2e485d11521 0xc4a4f0c5c90531 0x172410c49ef902a)) (q (w 0x2b3e1788a4c950b 0x1cf439b82730e71 0x99c345873884e7 0x8443b8468b8e7a) (w 0x13dc04b84a68ee3 0x1dc2253c6870802 0x2c5e37287718e22 0x258a58dc06b0461))) (q (q (w 0xae424e4b2180ee 0x116215cc0b1015a 0x1c3c62e44598202 0x2c9e2b08b50893b) (w 0x155a140c1230501 0x19343b945578cae 0x2cb624a8c588ee7 0x282a308c6fd0c21)) (q (w 0x1bd411d4a0b8ad6 0x12ee0e584ba8477 0x2b62598c7111931 0x1bd44de4ad98c9a) (w 0x2b161ef8ac4937b 0x31423cac5cf0f29 0x1c3c66c426f84de 0x2d261ee8de89687))))))))) (q (q (q (q (q (q (q (q (w 0x9ca130c2610879 0x67c17a42738dea 0x95e12b866e85eb 0xa2a15cc2b10571) (w 0xe8463f428b8332 0x13b637084ec887b 0xd5a337c3dd1d59 0x66c0bd43578416)) (q (w 0x194637a865082f7 0xc92589cc531625 0xf6c05e43258db6 0x42e308810a817b) (w 0x1e21edc6f50975 0x3d440e40798336 0x1846629866e8977 0x19420bdc12302f5))) (q (q (w 0x72c19246518e7a 0x19be1a180ca864b 0xefc3cfc3b70f3d 0x17aa40ec7251182) (w 0x6946854b4f8b6e 0x2d5e1a4866e96a3 0x1cdc39c87291025 0x1af25aec73d16b3)) (q (w 0x65a34fc4e90d3e 0xcec06541978b6e 0x249454e890a96d3 0x26dc065824116d2) (w 0x1cf46414a9d96ae 0x138633884e104ce 0x1a6c69f85ab0ea9 0x19ec358823a8b57)))) (q (q (q (w 0xc5418b836b039a 0x2d5c4d586f505de 0x2494065890b153a 0x1cea11dcb5716d2) (w 0x283a123c3eb048e 0x2e7416746718cae 0x1d5c62746b1846e 0x1d5e0cc838f02e6)) (q (w 0x17fc11d889301fe 0x283e11d834116ae 0x2a7628585fb1549 0x19ec37c86571366) (w 0x2d5c11d8a0f1356 0x19ec3218a9c941f 0x142c4d98e8d1356 0x283c4bb823b0df2))) (q (q (w 0x1a643bc423b96ae 0x104c27c8cb90d6a 0x17ec0ba861303de 0x283e33d86f90c86) (w 0x1e7c6e64a9d9366 0x26cc3cfc7251916 0x54c0c34aa5919e 0x1ad640386b496d3)) (q (w 0x1dcc4a682a7042d 0x97c3ef48078c9a 0x201e44d880696d7 0x8ec06580eb0ead) (w 0x3a3abc66f1126 0x184c4a98ad90db2 0x8ec07585fb1252 0x26cc33d8a530cae))))) (q (q (q (q (w 0x3e37c838f0332 0x184c20984a502e5 0x3c4d986430bf6 0x1be407585230cf6) (w 0x9c4498199071e 0x8ec08983091c56 0xcdc2d289251382 0x26844df80cb0eae)) (q (w 0x2a94065400f8cde 0x522007c66f001e 0x2ac275489b8102 0xe3c5f08c4e89d7) (w 0x9de13b8ae09383 0x32a3b0c1a50ec1 0x1d5c4678523153a 0x3c2ea827b087e))) (q (q (w 0x140c4cf400f8cde 0x66c04684188197 0x44c6d2408d8a06 0x1f8441389bf0ebe) (w 0x258410e89b30c82 0x25dc4db82410c6a 0x3c53a80ef01da 0x242c4d08b570476)) (q (w 0x874500424196ae 0x522120c241001e 0x16946d2810f0f02 0x106639e8a7884f7) (w 0x26cc5c88c8b040a 0x66413d89bf0e4a 0x3c03a88cf01d6 0x90421f857f1342)))) (q (q (q (w 0x8ec44985230a7e 0x20440cb424196ae 0x233c3b0813d0cf2 0x65e6ff8ae8827b) (w 0x90444980eb0279 0x3e5ab823b001e 0x23a209ec94311bd 0x91c543423b9256)) (q (w 0x90600780030c6a 0x91e64283b51b99 0x250c09e863711cd 0x18ac369873484f7) (w 0xed4198868315ba 0x1c443928dcd0d2a 0x19061e38b1c8663 0x17943a1874b1d4a))) (q (q (w 0x2ad402884ab0966 0x12ae28585a50a8a 0x12242cb85951b7d 0x1226285854500a2) (w 0x19be31b863d11cd 0x169455a84ab0911 0x344c52d44898a16 0x4f400689a70912)) (q (w 0x1d40018a590cde 0x31c453644ab801e 0x18e4475848911ca 0x29641988a710956) (w 0x1d431a831f066e 0x4f411d800d14be 0xcc600780030cde 0xc11d8a5f0f3d)))))) (q (q (q (q (q (w 0xf0c38a83310696 0x1d2a255c00f00ea 0x169455a8b950c32 0x2de45a78c6a8cf3) (w 0x13fc2bc8807034a 0x24741ce867914b6 0x4f411d86350a16 0x3c03a80030cde)) (q (w 0x19e42c488e48eaf 0x1d5c31c8a69073a 0xd2c18484ab14e2 0x8ec337813d0662) (w 0xc31a87150a16 0x4f600780750786 0x5d419b87071ce5 0x4f433d86f50bf6))) (q (q (w 0x8ee00780030c6a 0xcc6229849f0825 0x18a41098aff0d72 0x1ca41338699016a) (w 0x7b418d8b8b0db2 0x184c020823b0696 0x1c5429185fb02ea 0x297c03a83c30c6a)) (q (w 0x19ec37a800f0006 0x345409e423b827a 0x12ae638888c88a7 0x24144d784891336) (w 0xc11e843f001a 0x114c4da800f00ea 0x114e11d831f066e 0x28bc1c7871b1715)))) (q (q (q (w 0x1d42d2891f111a 0x1fa435a8a468b13 0x26d42c4899b09fe 0x8f4229834b1a2a) (w 0x1c5409e867b0476 0x297c03a83c30c6a 0x122209ec00f0006 0x19e211dc5a518a6)) (q (w 0xa147394453873a 0x8ea2c4c5fb02ea 0xc31a850b08a6 0x10bc1f2423b801a) (w 0x1ad619d813c8cdf 0x2ee6e680bb0769 0x21c417385031165 0x37fc14a83d10322))) (q (q (w 0x23c1608adb03f2 0x3bc2f087690332 0x44177889501da 0x2ef44868927154e) (w 0x18d428589ad1376 0x1c1e003821d0006 0x17242568af90969 0x1a545c883b70f12)) (q (w 0x268a25ac7251b9a 0x71c31547078e0e 0x1c1c34a8709096a 0x3c001863500ea) (w 0x2d923abc6b5027a 0xedc25682670d06 0x1d43838dcd1b46 0x1b6c35a813d001e))))) (q (q (q (q (w 0x2cd236dc7570396 0xc044af810f0836 0xc0600186350416 0xc5de8c711129) (w 0x1b6c72286db001e 0x2ec0e5889e8db7 0xc6434081be8177 0x2b5a302c6050432)) (q (w 0x222c12b87311182 0xc7528a870c0a 0x1c341de8909063e 0x150c028810f0b92) (w 0x142c61b859d0a8a 0xb9c0464257801e 0xa541e8819110d2 0x1da41608adb1bfe))) (q (q (w 0x223407680ef0bc2 0x2a9c00882ef01d6 0x26bc48f89711336 0x148c29f8637118a) (w 0x4f410e86350a16 0x1d40018905001a 0x95c4d2808d801e 0x95e36d8905136a)) (q (w 0xc31b84ab12e1 0x95c4d284ab801e 0xe543a542578db6 0x18b4374868d066a) (w 0x151420d810f0c5e 0x18162d28711156a 0xfdc295887f0c19 0x1d1418884770d82)))) (q (q (q (w 0x17f46ee874b1c1e 0x33fc6ff8af1053e 0x2a9c008835501de 0x267448d839d15d2) (w 0x18dc003850b0476 0x114c480423b8006 0x114c48e43f791e6 0x142c1fb823b1332)) (q (w 0x87419d80030c6a 0x3c03a8257027a 0xa4c34187868477 0x220c6ff81a508da) (w 0x441aa80eb01de 0x2efc1ce8ae9154e 0x8742858d131162 0xc31b823b027a))) (q (q (w 0x1d412b86b5000e 0x344c5e2460d801e 0x8ec00780030c1a 0x14bc075828a8c1b) (w 0x383405e85b702a6 0x29e40e0896f18d6 0xdac44581a51a26 0x441aa8375021e)) (q (w 0x24741ce861d05de 0x269c46089030d6a 0x874285860d12a2 0x8ec03a8257027a) (w 0x266c18f8488817b 0x3431b808d135e 0x95c00180bd120a 0x2f44d2800f00ea))))))) (q (q (q (q (q (q (w 0x23405e84aa811b 0x3342046c0bd134a 0x14ac18985f31dba 0xc0449382ef016e) (w 0x2de2858965150e 0x114c55a8eb10a89 0xa4c0cb40bd8b4a 0x222448d87df0022)) (q (w 0xc0407680ef017a 0x142c05b8a87001a 0x1c42ff821d00ea 0x184c1f58175039a) (w 0xf6c25a86f50cf6 0xc31a813d0bf6 0xc041fb40b7801e 0x142c25a80b7121a))) (q (q (w 0x17ec03883db00ea 0xc31a808d027a 0x8d45b2400f801e 0x19ec37a81750142) (w 0xf6c33d846c816f 0x1d41e1800f061a 0x26d2007c08d027a 0x2f6007808d1a2a)) (q (w 0xfac18c81cd08e5 0x142c120852f06d6 0x65e33d86f5027a 0x8d64da8ad71119) (w 0xe74177801106e9 0x291c1b5833b123e 0x2f4006819701da 0x4f410e80750a16)))) (q (q (q (w 0x2414007808d0bfe 0x3e09e8341001e 0x4637c877913b1 0x1d64d2863712e1) (w 0x72c4698695172d 0x641f4408d838e 0x1c6205ec01f0046 0x2cdc317413d8ae6)) (q (w 0x72c467883f0ee6 0x8400b801d038e 0xb645c041978c9a 0x9060c68b5c8477) (w 0x251a12bc1d51159 0xa2e597831903ba 0x1fd46d085850a85 0x27344ea43018fe2))) (q (q (w 0xf5a186c6f70e4a 0xe245ae837585ae 0x373418683b487ef 0x11ce15f8c9688a7) (w 0x27442a384b11691 0x62a244c6cb05e6 0x191c55744ab8156 0x12fc06744b58bf6)) (q (w 0x1942285c0ab0316 0xaa413345478526 0x54404d83228b0b 0x1da40b681730806) (w 0x2c92191c0270212 0x1d722f9c5fb03d6 0xe54346862d1396 0x181436183af0e86))))) (q (q (q (q (w 0x1f72302c7110b4a 0xa2a306c6e10396 0x37a145c39f078e 0x193c30246b585e6) (w 0xbc418a46db8416 0x186630c8a1c8e0f 0xc62398c0fb167d 0x6223abc36f1036)) (q (w 0x130425f82bb06a6 0x1e0651989d68ebb 0x19e62d283af0cf1 0x44c19580530a91) (w 0x18746838ae88fc3 0x121637b84848fe3 0x1b64370871b05c1 0x914724862c85c3))) (q (q (w 0x17c433386b30d56 0xdc421c46b38c9e 0x17c428086670d66 0x7c21c43718c9e) (w 0x102c317862b098e 0x1ca4393853b1006 0x17ec37b86d90dc6 0xb2c11945018c92)) (q (w 0x7c01183e28d67 0x200e208840b0916 0x1ea401183e70a75 0x1ea6245801f0032) (w 0x8460e3821116b9 0xf761ee83df0a85 0x28745d484b318f5 0xa8c1d743df8a92)))) (q (q (q (w 0xf7e1ef8a1d0a8a 0x201e393851715a9 0x160ea81cf0009 0x2046377856f1b4d) (w 0xf4c1e783991929 0x1c17780049037 0x322c2424005863e 0x2b5c53c48278e4a)) (q (w 0x2a41df82ba90ff 0x1394351820905a2 0x33bc3ee46a38336 0x1c24392889d1b9a) (w 0x22b61ae8392913f 0x105401e80390191 0xc4c0e787c09167 0x1f043da87f09213))) (q (q (w 0x144476b83de8fe3 0x3ca1efc00d0b52 0x16a6006875b0f06 0x251e5ae83ad07ed) (w 0x257e2d4802f0625 0x13924b2c5131c81 0x144c2a2499f8336 0x2ad24e5c5a91daa)) (q (w 0xebc3a581f90c4a 0x18961ce85a51552 0x8ba302c2110c09 0x7ec56d49cd80d6) (w 0x29406449d78746 0x127c260801e93b3 0x280608088888983 0x259423a829b0f8d)))))) (q (q (q (q (q (w 0x144c0888d2906aa 0x9c41778957102a 0x2fea14dca431536 0xbbc14d84758226) (w 0x287627c81268537 0x122c1f383e31ae9 0x13e400f80190046 0x29042fa81c310ba)) (q (w 0x28ce0d2885d8ae2 0x222439b8b1716b9 0x296645e86f706d6 0x1ca4341877104cd) (w 0x29d639b87390dca 0x754543cb631d09 0x345c39989990cee 0x244c0758bca953b))) (q (q (w 0x385a552c6f704ae 0xfbc1ef8e0d0a96 0xc6436582f30062 0x340ea8e851226) (w 0x5cc44443df8c7a 0x190c73982870b12 0x26642fd867b02ea 0x1bdc52c814307be)) (q (w 0x3c503831f133a 0x2a9e091833b11ca 0x75448988bb0631 0x22ee472899914b6) (w 0xc64557c6e3180d 0x5d42c481cd0e76 0x296445d867b0c86 0x3abc24448bb8dee)))) (q (q (q (w 0x1b2c17980310a96 0x3a1448983df0632 0x2a9c45d448983aa 0x22ee14681230676) (w 0x9146c8828703ed 0x193c256807d05c2 0xc8c0a8884b0696 0x22240b6873102e6)) (q (w 0x22f44ce800d06d6 0xe741aa8a010786 0x2ba40fc861d0226 0x7de4d088bb1236) (w 0xbbc143c95f1535 0x12b414681f6895b 0xe7430e83550226 0x268445d891b001e))) (q (q (w 0x1ca43418a8283ef 0xdac4afc7370e72 0x296645e86f71403 0x7344cc867b02e9) (w 0x239452c83131d0a 0x7dc49981a3068a 0x1bdc45d891b05de 0x28cc4d181f79342)) (q (w 0x22ec51989009177 0x296620a8d749177 0x1bdc45d85771b4d 0x2a0e0a9832e9177) (w 0x95c075816d0382 0x291c53c897f1782 0x3c1b588851482 0x122631c8488954f))))) (q (q (q (q (w 0x2a9c244879912fd 0x260c18f833b11c2 0x26244c388fd12fa 0xdc256ec00f1176) (w 0x238419786830b6e 0x291c0e0873914f2 0x12b41b58aa71482 0x2ba41aa811303f2)) (q (w 0x2b7448b839d0c3a 0x26244be88fd0a7e 0xdc600788bb130e 0x7040058a8302d9) (w 0x2a0e1b580eb110a 0x25fc553c6f502e9 0x255c56ec1cd13c6 0x2b741894aff9486))) (q (q (w 0xbbc57f8a831d0a 0xd144708339122e 0x23f44be8371125e 0x25f40d2800f1176) (w 0x15ea1b8c00f1176 0x25f41b8857b8dde 0x3a121b8c00f1176 0x3dc29b48bb85de)) (q (w 0xc6417983fa9507 0x1c941028b9095bb 0x29443aa4aff99d6 0xa643aac5c913e2) (w 0xec46c08ceb0dee 0x1bdc3aa821894a3 0x23141d88d8119d6 0x1cdc0ad83928eab)))) (q (q (q (w 0x2fe436e8593061a 0x121437b8d810ea6 0x1c94675880b05ca 0x202c17287dd114a) (w 0xc2437b8755114a 0x10e20adcceb0e4a 0x234319864d098a 0x131600e81c70396)) (q (w 0x13143c08ceb1015 0x1c2434a87251722 0x56c37b853f0e7e 0x60c2c7815c962f) (w 0x3dc1f180ad0316 0x2c762998b7f0a6e 0x162633d86430b11 0x26aa073c0e70305))) (q (q (w 0x249417785891d0a 0xdac1a288ef0672 0x257a59ac3090dee 0x301a59bc6f7033a) (w 0x27442a283150a12 0x1a542628b9093a3 0x1c24392873f0f02 0x14243638238967f)) (q (w 0x60c555818a8473 0x8ca285c0a90a16 0xb92555c1d50c76 0x227412482670b92) (w 0x36041c1838706f6 0x1bdc67589f10762 0xdec19f890c86f7 0xe1c1d3802a9693)))))))) (q (q (q (q (q (q (w 0x1a0c13f86ba8057 0x1f725a7c4bf074f 0x14ca1dfc725077e 0x1bdc3998d4319f6) (w 0x4f632e813c96af 0x364a12dc25b0e31 0x1c5c5ab465d8dee 0x200a38bc6d90dba)) (q (w 0xbee68b82fb0e4e 0x2a725abc1b910b9 0x2a7637b8aa50dc6 0x19dc29d83eb11b9) (w 0xdac39b87390dc6 0x95c0758a9d154b 0x16244cd4a9d8dee 0x14ec07581d896c7))) (q (q (w 0x33ac13041d98dee 0x2d961df8dcc84c3 0x1c342798b4f1585 0x16d45c844f38d36) (w 0x2dc60d8885c969f 0x266a0dbc1b710b9 0xb925b9c8bd0f3e 0x15c43b04b758ba2)) (q (w 0x2d663bb8b588ec3 0x360259bc389166d 0x37344cd4b778762 0x2de645e86f7077e) (w 0x268a5bdc4e908cd 0x2dfc52c4b7996f2 0x30240b54a598dee 0x38c0ae4b818a76)))) (q (q (q (w 0x18ca071c18b0312 0x5763528213086a 0x291c31886e11b61 0x84e32a867b1a2e) (w 0x1cdc29b836b1b81 0x1b8c52c44358dee 0x18c639c87370d02 0x3a12352c48b07cd)) (q (w 0x16fc22b4a5985da 0x2e1e27c832e88af 0x24ea008c38d0021 0x2cfc3aa438d941e) (w 0x24023aac53f0dee 0x279c49b493b96e6 0x1d563aa8ceb0e4a 0x279e6c08b75156d))) (q (q (w 0x283e2e885c918d5 0x1bdc47482511d09 0x1a5426283be84a3 0x9443848b911b9a) (w 0xefe392873f0dee 0xefc4d28a0f1721 0x33ac392853f05de 0x8642798a28877f)) (q (w 0x32f430485170cee 0x247c0ea82ed0d92 0x8f447488c504a2 0x33ac39286f719c2) (w 0x32542a5876889e7 0x1b2c17882f30062 0x30e474289130632 0x235a178c63903aa))))) (q (q (q (q (w 0x35cc1e682f10cca 0x37342ce839507ba 0xefc39284f31722 0x114c48e42f38eaa) (w 0xefc17988c1134a 0xc662e88a8485e7 0x33ac46289050436 0x13143cf889e87bb)) (q (w 0xf743848b910d2a 0x1c9439f86f70a7e 0x31ac2e4821a88a7 0x1316481881d1b02) (w 0x21da179c2f308a5 0x114e44c88d9166e 0x24fc279c1a312bd 0x31e2304c36b0dee))) (q (q (w 0x2594332c5a9157a 0x11d42d289d71ce2 0x234c304475585de 0x255c7428c390eaa) (w 0x3c229863903aa 0xdc44cd445385de 0x2362229c30908a6 0x24b2304c8d70672)) (q (w 0x283e48a881d8672 0x1bdc0d18a0107bd 0x182431c81d51872 0xdac53a4a019742) (w 0x24dc487812307be 0x75461c86f71402 0x283c5d086090c72 0x182619c88a087bf)))) (q (q (q (w 0x2a721efc3df114a 0xf7a500c8e514b6 0x222a1efc2f308a6 0xf7c49a88c1166e) (w 0x3a140758aa487bf 0x1bdc4788a7112ae 0xa7c734445385de 0xebc3a58ab50966)) (q (w 0x314c1ce8ae918ae 0xbbc2f084530b4a 0x1dc41b58a58941f 0x22545ae812314ea) (w 0x23c446989b5124e 0x2ab431947718dee 0x2d7415c86990772 0xae61088101064a))) (q (q (w 0x1c44091887703c6 0x14fc44c88e911ae 0x1dac20143258dee 0x151406a8489022a) (w 0x3ac14982390a96 0x2314446825716ba 0x7542d28c530dee 0x48c53a4a598c72)) (q (w 0xdac37b887510f6 0x1c6c7068b1294e3 0x29c408087370472 0x2964244836b06de) (w 0x7542d28c530dee 0xdac2444a598c72 0x25c448a812314ea 0x314c1928a591162)))))) (q (q (q (q (q (w 0x1bdc50787710b4a 0xc9650083df05e6 0x3834348836f1cfd 0x11d41d7874b095a) (w 0xbbc4eb839d12ca 0x66415c448998ae 0x247438881231116 0x26b42d289a50912)) (q (w 0x269c460896f11ce 0x14fc1ef83251332 0xae617986f7001e 0x21e2192cb49127d) (w 0xf7e47a889d166e 0xcfc244c10b10f9 0x381a1efc2b907be 0x2e54360829f1d12))) (q (q (w 0x28bc4b283af0e96 0x24343b8c5a5073a 0x1dc444a4a0191aa 0x18dc500810b10ee) (w 0x42c4414771801a 0x1dc63b88a0191f6 0x3a4464f871d1625 0xb6405480cf00ce)) (q (w 0x21e40cd8b5d0526 0x134c26a84df10aa 0x227431b85e51bf2 0x283e47b85a5120e) (w 0x142c04080771101 0x2d745a383b905b2 0x64443c88550246 0x23544868a0f031e)))) (q (q (q (w 0x1bdc29f88f3113a 0x283c0858e30941f 0xbcc15c83df0ee2 0x1aca179c2b91402) (w 0x42c44443df80de 0xae417986b39202 0x1dc619f890285e7 0xbcc481810b1115)) (q (w 0x294447842b98572 0x189a179c8d91132 0x280629b81490a32 0x2a6c4e880eb021e) (w 0x1bdc71a895f06d6 0x22644afc1a30aea 0xbcc46a8a170b4a 0xbce46c833f11b2))) (q (q (w 0x3c6fc83fb103d 0x24fc46984f2903f 0xbbc742836b162e 0x19dc54349d18dee) (w 0x1bdc39b89d506d6 0x18e4507c72503aa 0x207c1fd88be94a3 0x8e42a2854b01aa)) (q (w 0x3c6fc825701d6 0xfee0ea86390dee 0x207e4e88a511741 0x207c192837b11e9) (w 0x202c10d481f85e6 0xc9467589fd114a 0xc9615c881f0612 0xbbc4ab87551d09))))) (q (q (w 0x169431c8c53001e 0x15d471a8a008eab 0x182459b8ec69017 0x1514087880a8c13) (w 0x1bdc12b80eb0472 0x22940c781d50c72 0x10fc1fd87550c12 0x46c1f142398b4a)) (q (w 0x15d440585350242 0x2b407346099c6a 0x3dc09c8881163a 0x2d6412f83ad0c12) (w 0x68c71a889d128e 0x2b637b8575067e 0x8e4056848911e9 0x2b615c832505e6)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,66527433515093),(2,17614035657403322253988199937570127876),(3,1491011),(5,13758898333),(6,67),(7,712789),(8,12148129954),(9,1805979735667294212),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,85771705958532),(21,1148553157863252130),(22,468426593351049284),(33,59243416400319521383055493),(56,1044961022799356073),(57,1008906931979452512),(58,1035953272043544681),(60,779215654804922503),(65,7969916788280344584325),(70,127558852305022),(80,140203236565158),(81,7121298999747663904928),(86,4624944051151679252501984822616128),(89,17114652865),(90,9076843046387410395302),(91,140203236565161),(93,140203236188329),(94,124809201172684),(101,905319743711608977),(102,7674638256168252850309),(107,7969898772232433639560),(108,436899746289295377),(109,123709554950289),(110,119989023840511190087385094),(113,67103426624814251081171086),(114,1148541614467653792),(133,14295670941),(142,1318928),(147,981897982156128310),(158,1121531563521777865),(162,1148518522240155798),(165,1324092927747874822),(170,423386197419933718),(173,1148544363111383093),(174,9076838540037728886919),(175,98967322140813),(178,123709958062225),(186,1099008066954502308),(187,1004406081533935756),(189,761194658823020598),(198,127005875363985),(203,9076838526290880299092),(211,140204511649982),(219,15101239441),(221,954875284611965093),(222,617050328923709508),(223,1933373),(224,15101190304),(225,123709555335328),(236,1031441426750668853),(239,10773132750418941878276),(240,722987208486467894123423760388),(241,11275608104),(246,1044961022799421613),(248,810742502202318980),(249,1026915284316102788),(250,1026919682362613892),(251,5030609577711469132938314125074485),(257,1324083581899038726),(258,1148554259388268664),(259,7305698876042572267655),(264,1099005314953699485),(265,136905574097064),(267,819750800968704134),(268,126458468614348),(269,140202632192162),(271,100617394061364),(277,3837341644433029382212),(282,1035931830426288254),(283,105015642783906),(285,1071957328373530769),(286,1035937876733272169),(287,15369511069),(288,9003051540100370636945),(289,609128766018704253260907282575),(291,1148544910854889634),(292,981897982156111924),(293,125906162008116),(296,75566350187547316197957682),(297,9003051565393433362596),(299,468429890140839956),(301,75264635327079658514972840),(304,140202028228704),(306,74357498236005667501957255),(307,102266259734690),(311,490934144717955118),(313,125905759649949),(315,628940642424331268322118254734),(317,1026930677478531177),(320,10134519862),(321,130857454665901),(323,25389656068923177734127622),(324,1071984268623061157),(325,21103644618587364169443817899631476742),(326,1319008),(327,1067448230181314708),(328,846773498580074636),(332,981897982156013608),(333,2576128489248662452534512252690452),(334,1026903737162039396),(338,234198726703366148),(341,68009752131199995640807559),(345,1071984270166769703),(346,10256777048639016419346),(348,68917036818755567905349719),(352,14905446628856175190060),(355,109962504765494),(356,144294679032498808326202026140991415001134),(359,549700692219197857197966205078),(367,869296994543485073),(368,9261310487120478986302),(370,17114579119),(376,2454421652226359607716025924460585),(378,1148541610910523542),(380,1099008066954502340),(381,125908377256105),(382,9408654726442077364369),(383,140200551743650),(384,551275048589641246833672240545868781469702),(385,7748456756011550802067),(387,9408879919620000505909),(389,631424986976067851716553605270),(390,17114505389),(396,140203169407180),(400,1067410293070004260),(401,19458337037545868486513313197509618887901422174214),(407,981901280825409620),(408,954878033323925636),(409,9408879931166014644392),(422,3910998008641286946853),(423,33539064520742),(424,720662261975318589),(425,783720904035377307),(426,47832917008403),(427,69821701834430857906126902),(434,200118431744044),(435,9076770979996205965462),(436,3837377684775725842509),(440,1144041311025496151),(442,869299194305044640),(443,123709957939360),(444,869298643609600157),(445,140202028310580),(446,1040449722765156487),(448,6494042131851214160008),(450,1148555360443572414),(453,127558449995952),(454,571997517455008330778064257186),(467,130855843897517),(468,106115690905654),(471,69825297276990),(473,139649319157814),(474,1148522920622260386),(477,70126220906302428157116551),(479,77077433675089306888626229),(492,80273342496835),(493,15369314467),(494,140203169325108),(495,3837251565841264443409),(496,52896740328292604724740232),(497,887298196832829572),(498,896305396087570564),(499,950348591616016516),(500,124804368744580),(507,9002880407162821279901),(509,35393149809428634823337369495432142880),(510,11953940561512800755716),(513,14905446628856040955950),(521,954875284611965060),(522,1026932878649892996),(523,1026937276696404100),(524,112711620116637),(529,3910998007541573992485),(530,1468220762757849094),(538,9224344931486369488946),(540,963883583378350214),(541,1035941177416278150),(542,69826370822199),(549,887255859863134228),(553,5152296604366936989095806070349877),(554,32040076413534073967444034),(555,140203236532431),(556,86321663098964),(557,1008892638194090080),(558,4464566976134219472937),(559,140203236565190),(561,1148540514217672758),(566,1062976516995170461),(567,1513259508011958288),(568,1148553159809269922),(569,571992889958408224),(570,391843407506776071),(571,15053020595190753755202),(573,923326993851793540),(575,7933005268139679858836),(576,932334193106534532),(578,1126017016509251741),(579,986377388634980484),(581,119860593524899),(585,468429892288651341),(587,1040457422434017446),(588,71939646349011352927617092),(590,1071983720276877513),(595,1031437028099858577),(597,8191286718314249896081),(598,3099323250600973582342),(599,572024229395554336),(602,1040457422299799716),(604,107764219936820),(605,122056529387667),(608,1076480171736342663),(610,9408866410467970285620),(624,77078024011428768605511830),(625,92362601037864),(626,6420196608762025509009),(627,4095528490425907470342),(629,7637857358011517993096),(630,621516025942113148433950122048),(633,134153372139682),(640,5091456808033618460875514745004180),(645,42207532655818064223487422742362464392),(656,972888030498160785),(666,118761551593620),(670,129756869337236),(675,9224403461785630515247),(677,3837314625581896466439),(678,1062977070778040484),(680,999917878962077846),(683,125907840344228),(692,16711868617),(701,16711999713),(706,860289795288826018),(708,9003051565390950203560),(709,52232909922324),(712,8191327264454791561351),(716,262461726587279241499545739270),(724,378313914779222020),(725,77077581289595741339459746),(727,123151745286184),(728,311992929939422362203222278210),(745,257522056942888122233301475381),(752,454899300049502253),(761,8560329707623531487365),(764,17113538614),(766,571992890830938160),(769,609136625549358421578226147490),(770,604184865392023229748713627735),(772,9002970485202682642580),(774,134155653865646),(776,15053115172981817532478),(779,75869172023864364499280034),(780,574473998380395573308752715798),(782,571992890495377430),(784,1076488417469587590),(785,1121527164670107874),(786,574473998380409084107232305202),(787,7785431311700773118084),(790,1071984270166769830),(792,9003038047446853288124),(800,4538191810746502094868),(802,1108005919353659542),(808,9224403461786435862685),(814,137453249241245),(818,144297005242303993884846205953379041165318),(819,123709957988512),(821,436895898602676244),(823,8523301094991194112132),(824,1099004218328031428),(825,3837377681477190885412),(826,56825933763533429223432340),(828,70126220505421030774784055),(837,923340189870604445),(840,201218077605934),(841,1044961022799618212),(847,1044948926493753519),(849,77077544157392071705133201),(850,65894242622850078675615876),(852,1144045712428351662),(855,67102135271651103980306574),(856,549700692145365843807141281937),(857,123159597285428),(858,3025504733163744821267),(877,8523220013702877814871),(899,32989308690452),(907,1121532112203849928),(912,106115691282594),(913,9150598490336890830968),(920,959370085461631123),(924,1933500),(926,103915527094429),(932,125909249589412),(934,1148544913472061602),(939,292763115857379348),(941,1751936540138848260),(942,34730280319139297086324912641604296846),(943,1769950938648330244),(944,136354543083640),(945,1787965337157812228),(946,9187541525778134745284),(947,1751958533056086060),(948,1823994134176776196),(949,3318039),(950,1842008532686258180),(951,9076622340864584368191),(952,125357278396468),(953,127007486189734),(954,9224475523229704216733),(955,106115557081250),(956,103915996954786),(957,1062977069167222960),(958,3350797),(959,140204444655847),(960,1148552060901793954),(962,139646432968744),(963,6420241645858012242068),(964,9408911461862038323398),(966,3252503),(968,16442654804),(969,3350807),(970,140202162430114),(971,119860593524892),(972,127008962412712),(973,3318043),(974,3350811),(975,140203236171938),(978,9408947485158948569250),(980,604183655986723404135114801300),(981,3252517),(983,3350821),(984,1031430430157840546),(986,3252519),(987,77078097870501143609884817),(989,3350823),(990,1769972931565568044),(991,14352044320389790793794),(992,1783483730447679532),(993,14499618272979467206722),(994,1819512527466643500),(995,1842030525603495980),(997,31435797989182994966487072),(998,1148544911525945506),(999,3350833),(1000,14794766178158820032578),(1001,65894390187793823386845316),(1002,139649319157812),(1003,3910998007541573992492),(1005,3350845),(1006,1126034060080431266),(1007,9003074053151376294045),(1008,423386197420032007),(1009,1031434828539986082),(1010,3318085),(1011,779213455983091860),(1012,125909182521520),(1014,3252551),(1015,3285319),(1016,21103644583924740579707820717082247208),(1018,14942340130748496445506),(1019,123709555343517),(1020,14610298737421724516418),(1021,136903627808916),(1022,125908377215123),(1023,14430150837),(1024,262470492148165809933201719312),(1025,1031444175731146949),(1026,3285329),(1027,122060489269405),(1028,262470492295739760873408970758),(1029,73752334214780376208031892),(1030,17114759373),(1031,292768063793922065),(1032,136904701649109),(1033,130304611565730),(1034,21103644531929143198848045331077283846),(1036,80273342496875),(1037,122106193731489567527477280),(1038,109963444289600),(1040,436900846203306001),(1041,1040449725517078678),(1042,756685010740740136),(1043,1148544912867999901),(1046,1026900988382969956),(1051,201218077605951),(1052,900800198816596040),(1055,954843394345042004),(1056,864771401797632064),(1057,1143994578694602878),(1058,963850593599782998),(1059,819735405523927094),(1060,126453636186244),(1061,1008886589873487968),(1063,1130537661184376980),(1064,657604719426961424),(1069,534850247008262334054359171206),(1070,15101239456),(1078,436884902143926289),(1081,7084401001952498221200),(1087,1148530617203572893),(1088,810728206269186100),(1096,12685058112),(1099,127008023060627),(1101,7969714098256210960517),(1103,1148552060901687348),(1105,15369470139),(1107,7969961830873688367239),(1108,3837359656632179826705),(1110,7084401003601631346843),(1111,125909182521477),(1113,564563529583925776382690467982),(1115,75264118746180302954217619),(1117,454896551404675113),(1121,9261305965378909757502),(1123,963883583378350223),(1125,16376357052),(1126,515041091276020755919761637440),(1128,574473094970082794893888102536),(1134,3984965149812410720297),(1142,16712015972),(1148,3837377668281373466660),(1156,980480549862111492157183737897),(1160,9076798003793396162710),(1161,3837377668281373466665),(1169,2150098845719558045365482201071620),(1172,9003056068993060806857),(1173,1035953266741813289),(1181,140202765713460),(1185,1026930674324283433),(1189,2150098844208105591415721020260358),(1190,1044962121036144816),(1191,8449581680390435315848),(1193,1117012568181407864),(1194,1040449725718405270),(1195,454893802491289620),(1196,103913848496181),(1197,1148545463832027298),(1198,619027450555899340452879679645),(1199,527423212379180479497462276149),(1201,1116972980930379896),(1202,51682885427219),(1203,127557309145264),(1210,1117003218305491064),(1218,572024230267854903),(1225,15369412734),(1231,783715406141620369),(1236,1148548212611014818),(1240,846764701413154949),(1244,137454792908861),(1246,16779092173),(1248,8412728707044791787668),(1249,1148540514217820232),(1250,1071984270032773325),(1251,2576128490155799620174094440783916),(1252,851279296895164548),(1253,28412966872744667989983236),(1254,3837251552646923583495),(1255,67624126308374),(1257,34088551882774),(1258,17114693845),(1259,571987392802971689),(1260,7674566190327542120583),(1261,17114521813),(1262,10134519894),(1263,8053588008),(1264,9408843893572164190248),(1265,130306355789908),(1266,16577888492),(1267,140201625485474),(1268,855787295844262045),(1269,8006697641899207491636),(1270,119305065365576),(1271,172881056005568493751888534610895322628102),(1272,17114759356),(1273,118761551708341),(1274,619028357324096065914224771229),(1275,17114300597),(1276,864760404399259712),(1277,1148553160883421371),(1279,136905708339413),(1281,1013428673481703560),(1282,1013428677173018784),(1283,119303454752840),(1284,119303454769224),(1285,999917328266281095),(1286,1103503969194827933),(1287,9408798801493884313641),(1288,977386677893398592),(1289,73753182891143743537709225),(1290,105564458188854),(1291,4295409704),(1292,8523368657784919367830),(1293,135255031472338),(1294,8302016732800856014902),(1295,7933005284632488460420),(1296,118211795853513),(1297,74357498236005667501695111),(1298,1148544912062947490),(1299,8053489704),(1300,140204109037756),(1301,999917878962102407),(1302,977381180335259702),(1303,572024229194113079),(1304,887308094182588581),(1305,1843413),(1306,855770251199168654),(1307,9999908916),(1308,7010605009111415439502),(1309,1107989974220161190),(1310,10469507112),(1311,999885439275024526),(1312,15101141152),(1313,30240126828564),(1314,1116974629257904180),(1315,1876156),(1316,4295393320),(1317,16442359860),(1318,262470492037476332793191841836),(1319,127558718603428),(1321,134156258074812),(1322,136355884499044),(1323,16778960957),(1325,8412724196295184293984),(1326,572008835561603134),(1327,92369916469353),(1328,468429891147554852),(1329,16778698909),(1330,32040224014508261408079938),(1331,118761551708308),(1332,3624304680),(1333,11342676022),(1334,10469425192),(1335,8560262140434176327816),(1337,7181090856),(1339,1062977069368484009),(1340,1679548),(1341,119305065381960),(1342,9076770979996205916295),(1343,1076487319165960318),(1344,954851638131720256),(1345,1098997070630109331),(1348,1013428677844189334),(1349,69825498669118),(1350,130857454837968),(1351,122060489244826),(1352,981897982156275784),(1353,46733808001044),(1354,1933491),(1355,1126021967331434643),(1356,4685909891719199383574),(1357,32989040254996),(1358,67707704679824527079153705),(1359,88515048603696),(1360,97317584117820),(1361,136903425425460),(1363,129757876101284),(1364,571992890495352870),(1365,3726571094802407170056),(1366,628941247698974383220416757902),(1367,1130537661385842709),(1368,74357940935341590908985522),(1369,8560262140434176311432),(1370,572010484829143110),(1372,33551602609416438540681262),(1373,572008834085085206),(1375,8302007724501015724182),(1376,436900845800923153),(1377,140204243271902),(1378,32039670540121858879045636),(1379,7969930299079226892424),(1380,71335183686950952019296418),(1381,436900846270783557),(1382,32989040255012),(1383,2150158270771006118239079124811820),(1384,454914145604223049),(1385,16779149525),(1386,1126021967331868829),(1387,1148521821110550685),(1388,1108012517094449353),(1389,34088551882790),(1390,1703910595355922367403968960954374),(1391,8707908164912011411631),(1392,628940642424331266672850813070),(1393,3984965149814021595204),(1394,140202431103133),(1395,3837377660034230853670),(1396,571992890495377446),(1397,1148544913942175945),(1398,869299194305052829),(1399,896286151345365074),(1400,69822679752751),(1401,7932924196748646318227),(1402,1148555360443678935),(1403,8412616123095850721344),(1404,8781695134059420057773),(1405,1116998272919339061),(1406,136904768676053),(1407,1148554259925213304),(1408,1148555905367113890),(1409,936841641964216462),(1410,123314344747336099095494722),(1411,70126147096801536703266948),(1412,3726571094801937383432),(1413,454914145604149268),(1414,936844940499099784),(1415,3837377677628094857224),(1416,8412616116498780954676),(1417,4686022485559046840364),(1418,8412616117598292582454),(1419,1148535008806830133),(1420,846779545021554828),(1421,3837251556495415623687),(1423,554002134774620228),(1424,9150242665829321703544),(1425,382843355278901268),(1426,8560320698775009263749),(1427,122060220833975),(1428,69825297104947),(1429,436895898602676292),(1430,3431418694817707868166),(1431,454899300049461268),(1432,1044962122311065775),(1433,140204243271870),(1434,74961924171241898831183925),(1435,117110941696157),(1436,30240126844950),(1437,10773132750418941878293),(1438,129757741613220),(1440,7674624745369370738828),(1441,70126220933327874010955926),(1442,117110270566547),(1445,986391683225854100),(1446,7010483410271739207822),(1447,1148555359436939483),(1448,123709555335369),(1449,292766963879641105),(1450,7563957791726800871560),(1451,15101239489),(1452,134153372024994),(1453,140204243165391),(1454,134152096858269),(1455,8302007728900203405472),(1456,9002984003701568995476),(1457,73752924614188371092504672),(1458,140204108996770),(1459,130857454641328),(1460,8191340761509778399382),(1461,9003074060298201874589),(1462,972895730301067411),(1463,9003042551046480740557),(1464,15101239453),(1467,17114456257),(1468,123159597531232),(1469,8560262141533687955592),(1470,1013428677844263072),(1471,1098997070630109317),(1472,40546078788255499572696930420981448852),(1473,9224227824150620029085),(1474,51683154124870),(1475,8302016734450324979796),(1476,1035937873579024425),(1477,16779092156),(1478,9076843046387410083975),(1479,1148553160883462334),(1480,140204511650014),(1481,8781690634858913120422),(1482,572008833883758630),(1484,1040457422433992870),(1485,3837283095438514528273),(1487,68916188101871350077071460),(1488,139646432968758),(1489,6936718953624775065733),(1490,134156257820795),(1493,6494006103054195196039),(1495,9076870068535266418886),(1496,609136323133309965396133789758),(1499,9261364533069014925476),(1500,9371972920119111884869),(1502,9371972920119112179817),(1503,8412616117600708796470),(1504,8412670170691841892436),(1505,140202833805519),(1506,8412616116501197168692),(1507,752170963067977783),(1508,454892702778163205),(1511,103908211294240),(1512,7047444454062500708488),(1513,382843355748802580),(1514,140204243140798),(1515,9261373529272213880982),(1516,7674633757517434462344),(1517,14698602653),(1518,968371786755506323),(1519,118209647976595),(1524,53332421550148),(1525,572010485097603104),(1526,17114521790),(1527,140202632470718),(1529,3910984495093021786156),(1530,17114521793),(1531,1117015317564457080),(1532,981897982156210240),(1534,1144034165945630846),(1536,1148524020469465248),(1541,564565040962561218607280554141),(1542,118211795820692),(1544,972895730905170070),(1545,69827176046639),(1546,15369412765),(1547,69825296998447),(1548,91883048187080092137390096),(1551,972895731106496695),(1552,4021795574921199894572),(1554,13466600604851732316226),(1559,8523395679932775022793),(1561,9076798001594171465878),(1562,140204243214558),(1563,17114579127),(1566,247725470584791078),(1567,14698324125),(1568,262473817100029646078455365636),(1569,1148536115364888630),(1570,3837377684772437008389),(1571,1148545463832150192),(1572,468429892825489444),(1573,9076766462650871070886),(1574,968378385771675814),(1577,8523702366),(1578,69825297104955),(1579,69825297129531),(1581,4095528504721639063558),(1583,1148544913740849353),(1587,108312969494662),(1589,1026940575633997924),(1590,140203236507838),(1592,15101141149),(1593,7969961829224622252167),(1595,105011884277854),(1596,468400752277233669),(1598,58830852235332),(1599,69826370846779),(1601,140204108644525),(1602,17114243245),(1603,127008023109777),(1604,70126220825214540153864254),(1605,17114652847),(1608,6936768500367971557521),(1609,9408947490108965724326),(1610,14905446628855839596585),(1614,981902380337037398),(1615,21103644601263457654040081686669410348),(1616,436895898267099168),(1617,134156257820859),(1621,1148544912331448496),(1624,105011884048467),(1625,70126220906306276918108296),(1626,8523368657784785150088),(1627,1117012568382709880),(1628,13758931132),(1631,8523368650087532626056),(1633,77078097870501145153880262),(1635,122408425186410819356295234),(1636,119688342092277903713206338),(1641,436895898266763281),(1643,2398355985748178935849),(1645,8523395679932774949014),(1646,574473094970082794893887996036),(1647,609136625549358428175966994566),(1649,8560262142083443769477),(1650,574473094970082798742581878982),(1652,7564011834922329342097),(1653,17114505421),(1654,936844940499099788),(1656,6493974569610130817159),(1657,1148554810553598168),(1658,3837359659931050475552),(1660,212945636320753039272520499204),(1661,1067478469435760772),(1662,67103426624814250410000526),(1663,15089819494550180372486),(1664,292766964148076561),(1665,1148538315999994054),(1666,140204444541154),(1668,118761551700173),(1670,1035945575395221638),(1671,2028404386586195586886435954900998),(1672,122604070322238),(1673,1843401),(1674,2089189),(1675,2048229),(1677,40878426359450087458638502489129926804),(1678,1044961021390258340),(1679,7932856639454627004456),(1680,1067410293070250052),(1681,1540269),(1682,4990042280206309504225034221305990),(1683,609136020532996765652469596294),(1684,47832447107091),(1685,972895730502000735),(1688,756691059061342248),(1689,125908377215157),(1691,9076770979996407218326),(1692,3837377684775725768740),(1697,1121515068766961797),(1699,1108007568621101266),(1700,123709756727450),(1701,127558718603460),(1702,15101313240),(1704,571992890830938144),(1705,1148541614534877392),(1709,123709958054089),(1710,15101264073),(1711,972863841108033671),(1712,1013431976379072695),(1713,1098997070629601427),(1715,13429698115552707969092),(1716,8191286718315256610966),(1717,1126034063100485789),(1718,8560262142083443753129),(1720,129757607370909),(1724,69825498636355),(1726,140202833731774),(1728,17114456254),(1730,7932955736241568268438),(1731,8523368657784919343254),(1732,119311306784854),(1733,571992890495352854),(1734,9076798003793396162695),(1735,15839273117),(1736,137454792908988),(1737,137455329616029),(1738,7181320242),(1739,123709957996701),(1740,1126034063100485805),(1743,123157449801782),(1746,572010484829167638),(1747,136905574113496),(1749,999917878962151559),(1750,16712007895),(1751,136904768684247),(1753,574474002033395896488501248134),(1755,123709555318944),(1756,16711999704),(1757,981897982155816976),(1761,118761551708317),(1762,17114521663),(1763,14430150813),(1765,70125667499474967975755911),(1766,17114652862),(1769,936844941103202449),(1772,137455329968189),(1773,1040450275608510665),(1774,69826371084375),(1775,589329584920792349826102902918),(1777,572017629976780822),(1779,262471399174598938578800705602),(1781,4685909891720273322016),(1782,892989),(1784,114905475432480),(1787,4464566973385440542788),(1788,53332622811168),(1789,136903760986196),(1790,83019436843090),(1791,19948973304261589440970756),(1793,12876304794493026664514),(1794,1031448573777617060),(1796,8412679160296561352741),(1798,572004986935435337),(1800,572017632325853246),(1801,1008926177124515936),(1802,130857454641353),(1805,3837359664329499680836),(1807,127558718455984),(1808,454892702778335252),(1809,123709488234689),(1811,864795044384989340),(1813,234199826416320516),(1815,8744770122914773704864),(1816,12147982390),(1818,14295834757),(1819,1022421581635739802),(1820,3726625148993387438100),(1821,15089914069593136472110),(1829,8560257638483816398993),(1830,81917307691044),(1832,109963310071862),(1833,8707908163813708046500),(1834,9076870068535266394247),(1840,32038674285319895036256262),(1843,1148555359906750654),(1844,4095654608808867905580),(1846,4685909895568966598718),(1849,604186074354943536044875022504),(1851,122060287959238),(1852,88515048620080),(1853,125351036977206),(1854,628940642682630724100044357767),(1856,1035941177416278183),(1858,454896551270432809),(1859,292763115857453076),(1860,3837377684774920200197),(1861,1035941177416278159),(1862,454910297112125460),(1863,1643872141999194156),(1864,3837377666631099293704),(1865,3837377684775725506565),(1866,3837359658831538552840),(1867,69826370871355),(1868,17613609726801645310645872814238875652),(1870,32038674249289998237229062),(1872,14905541226988472623148),(1873,972894627433619589),(1876,972863841108107399),(1879,243207025469734916),(1888,125357278396470),(1890,7305658333200229924999),(1891,12953288758),(1895,123158255108148),(1898,243207025671061508),(1903,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749552 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26b41bd8a2502b5 0x257a073c9351182 0x24d476085a51182 0x2b449a877101ce) (w 0x28944cd40ad8572 0x266a073c8bd0572 0x268c38a830903ee 0x3b3c056893301ce)) (q (w 0x114a056c0ad1266 0x36044f040e7877e 0x235c67583bd186e 0x664304413991e2) (w 0x234c44a80eb02b7 0x18e437b8a0f04ae 0x39e15c80e70272 0x1bdc486889f1209))) (q (q (w 0xe546e683dc8273 0x416082860883ef 0x7dc1e7818f10ea 0x42c37b89f706d6) (w 0x4e408588950272 0x39e05682b901ce 0x2ad414f84b318b5 0xebc3a58b29064e)) (q (w 0x169454c839d0226 0x7de32686048273 0x235c37b887711d2 0x182211cc43f0272) (w 0xf2c17842f38202 0xc9663c89ca85e3 0xc94710828b1651 0xbc457382330092)))) (q (q (q (w 0x8e431c81d507f6 0x16946298d79001e 0x21e211cc43f0272 0x7dc48242f19c62) (w 0x1bdc178810b11e6 0x39c21f81390472 0x2472073c0ad0572 0x222c39b8ad7077e)) (q (w 0x1c9407388c10dee 0x63c179888a83ef 0x131211cc8c10dee 0x39c4608ceb03ee) (w 0x664080880a83ef 0x379c2888545021e 0x17946fc8deb1116 0x269c37b800f0bc6))) (q (q (w 0x169411c89511182 0xae407381f7135a 0xefc130891a81cf 0x384a0fbc0e71276) (w 0x1cdc4a68b670e4e 0xdac15e864d0d32 0xe741e783d11336 0x2a7448080111b3e)) (q (w 0x239445e82b90dee 0x268c056899914b6 0x2402056c0e703ee 0x22f437b8a9d020a) (w 0x266452d80ad031e 0x2b615c80e711ca 0x291c1c185891369 0x1bdc00789f91a2a))))) (q (q (q (q (w 0xe844f740e78bfe 0x416177847512ca 0x38a0fbc3d50d75 0x130c25f85e5031e) (w 0x24dc6c781f709a6 0xc240ec85891006 0x1ca4371867b0dee 0x1d0c3468a470e4e)) (q (w 0x345c38d8747072a 0x2412071c0e70b4a 0x1bdc1c180e78b12 0x224447a41f7948e) (w 0x38e52380e303ee 0xc4c23a8c551029 0x314c1778965020a 0xe1c1c18e72820b))) (q (q (w 0x19ec68b8a470dc2 0x38e07180ac83ef 0xf4c26982bd0d75 0xa040c542398bca) (w 0xcd2130c4c3097e 0xa9c16c88570502 0x71c51d88a08573 0x1aec1c982b904e6)) (q (w 0x63c0c88261074e 0x28bc1ca868d0472 0x26d42d287470e86 0x16240ec84111006) (w 0x34541e186f70612 0x1b8c36c867b152a 0x345c39387290e36 0x24320ecca4706d6)))) (q (q (q (w 0x1aea11ccd151326 0x1bdc07342619be2 0x38c2073c1d9148e 0x39c08585a5145e) (w 0x345c38d81d90472 0x99a071c0ad01c6 0xc245b140e785b2 0x1acc05680e30dee)) (q (w 0x1cc19a40e381c6 0x1ce1ca839d1236 0x2b605680e3148d 0x37f2071c9650b51) (w 0x15d429941d98a12 0x29842f04239880a 0x9ce2208b1303b6 0x202a15cce030b35))) (q (q (w 0x7662ba853703b2 0x7547428add1225 0xc966f585e485e3 0x1dc29d85191085) (w 0x25c04980cf1166 0x139416c8ced0152 0x225446988710202 0x13c43d4437b8dee)) (q (w 0xe4e438837b09fa 0x17940c781910c12 0x225408088d30dee 0x22740ad88fa875b) (w 0x314c4dd415b90f2 0xf563608b12877f 0x145c0a986091701 0x17941d6818f08fa)))))) (q (q (q (q (q (w 0x225408088d30dee 0x21c40d681d8875b 0xeb426a84d912f2 0x1bdc44a88d30202) (w 0xfee2ba8dc283b3 0x225408086f70725 0x114e16c8ade8727 0x1d0a23ec5a50649)) (q (w 0x1b0c1d78489906e 0x15d40808534898b 0x166e4bc8895080a 0x4044cf864308a5) (w 0x22544698871136a 0x1dc42144538cf6 0xb6405480cd019e 0x134c26f8871133e))) (q (q (w 0x142a066c19911a6 0x13c45fe42d985b2 0x114e229887109fa 0x23ea302c895100e) (w 0x11145c246099ca2 0x178c2f28df91bce 0x2b2359c00f08fa 0x1dc61a287558baa)) (q (w 0x1b6e48e86db1349 0x225443a8b651119 0x1cdc1b582869017 0x4741bd8725050f) (w 0x1bdc00782ef0fc2 0x137c21f84d312ca 0x23400848158bca 0xf743278c8b113e)))) (q (q (q (w 0x6845ec481f8dee 0x234c43880110112 0x137c40a881f121a 0x20562f284d30eaa) (w 0x1f1241bcb17127d 0xe5c3b48d0f18fa 0x2cb4017829704d6 0x2a6c18983d3079e)) (q (w 0xfec4bc487585de 0x1cdc3718725112a 0x1f8441b887506d6 0x1d5410e86f705de) (w 0xfee2f18965001a 0x23ec45889c30435 0x27cc303890290eb 0x106c2a185090d8e))) (q (q (w 0x1984234846707d6 0x19dc43a8575011e 0xfec3ea8ceb13aa 0x134c3b88755102a) (w 0x3c14343fb8bca 0xa1e39282ef0dee 0x205617787e112ca 0x6441d684d306f5)) (q (w 0x20541d6c18f127e 0x205621f83fb0ee2 0x1dc43aa881f0759 0x205640a843f07f6) (w 0x21c408080cb09c9 0xa1c46983ad112a 0x1dc43aa88370322 0x1f841fd818f12ca))))) (q (q (q (q (w 0xd040ad40cb85de 0x1d5437b800f146e 0x1392065c8150196 0x21f442c81011ba6) (w 0xae438e8a2f114a 0x56e006800f023a 0x56a143c21d1491 0x1dc41fdc75509be)) (q (w 0x37e42f1832518a6 0x359a40ac5e509a6 0x106c2a18511184a 0x1984234846707d6) (w 0x24d44968a11011e 0x37e426988150272 0x1d5400783250bca 0x32c6298771001a))) (q (q (w 0x2a40588506902b 0x1a6434082bb0d7a 0x2d7423682d30412 0x193c33c839510fa) (w 0x175437b88a5126e 0x1fc2283c43f0eaa 0xe741b7874b053e 0x314c62b84ad15d2)) (q (w 0xbbc3f085070fe3 0x1dc43aa821d001e 0x1d52283c0cb12ca 0x38342734287850e) (w 0x1d2c1d78113053e 0xa1c1ce8abb172a 0x32c3aa821d0a0e 0xbce37b82f2850f)))) (q (q (q (w 0x139e452892d10fa 0x20540c782870272 0x24da065c7710196 0x1d5449f890f0176) (w 0x8d205dc0cb0ee2 0xe546e6891f118a 0x1c9439b836b079e 0x32c37b811d06f6)) (q (w 0x137c26980bb087e 0x5ec27042358bca 0xcec42b846310f6 0x22841408144850f) (w 0xa1c0e48017038e 0xeb4140cceb028b 0x1bdc11a818f0322 0x10fc06587710eaa))) (q (q (w 0x87453440bb8176 0xa1e10e8a16846b 0x1c7436d82730a85 0x178c6fc8de70a22) (w 0x9ce62983250bca 0x76c3648c451da9 0x2c4c02885e1165e 0x144438e85450a86)) (q (w 0x1d1c6108b1e86f7 0x45406a828b165e 0x15142a180510882 0x1e3c2ef8835098a) (w 0xdec3e882b90f86 0x3aba145cc53001a 0x113c1fa8513008e 0x107470d8e0d0a92))))))) (q (q (q (q (q (q (w 0x9cc36d828b09aa 0x76c1ea4047801a 0x125436d8c490c0e 0x11ac26d85df0936) (w 0x2ec11a8287008e 0x11e0658755001e 0x26ba05dca150ea9 0x2b1a11ac9bb1b9a)) (q (w 0xcec48a8a2d011e 0x9ce28885430836 0x7661df81d91bcd 0xe5426c82350571) (w 0xdac0cc83cf028a 0x3c67589f11016 0x3c0ec800d0dee 0x37e42f185e5001a))) (q (q (w 0x3c2f284d304e6 0x32c02380bb0eaa 0x1bdc14041458ee2 0x25e4179889483b3) (w 0x63c0c881d911a6 0x11c05d8755028a 0x11ba05dc7710196 0x1ef440284031a02)) (q (w 0x5163c5878f0ed6 0x45406a87571625 0x150c1cf8051028a 0x144438e8a8b0a8a) (w 0x341438c570572 0x178c2f2832518a6 0x8740078a691bf2 0x2ec02380cb0eaa)))) (q (q (q (w 0x21ec17989148177 0x4560c7833b1142 0x1d5406580470176 0x56c2c08452808f) (w 0x1dc468a83bf1bce 0x37e40068755001e 0x137c26a84d3008e 0x24da05dc5e30bca)) (q (w 0xf6c33d887d08da 0x32e02387710eaa 0x5163f089650fe1 0x13c417d415b85de) (w 0x404044899f17b2 0xf6c68a889510e2 0x56c33c890483b3 0x32c0c881d9073a))) (q (q (w 0x87400786590682 0x2ec0c780470eaa 0xcec236891e8177 0x1d541ed867b14d6) (w 0x142a05dc0bb008e 0x5ec31682d1056e 0xd5c3518089133e 0x228448f88570c92)) (q (w 0x10146b640cb8202 0x19ec53b892d1422 0x196c234415b8cb2 0x7662028575011e) (w 0x56c68a813912f1 0x134c3aa81d9001e 0x34542cd415b8bca 0x63c3b884e70272))))) (q (q (q (q (w 0x56e02380bb02b6 0x179426981d9058d 0x56c05d80470eaa 0x1d5405d815b022a) (w 0xd1441b8a48808f 0x1d5402385a5043a 0x201c45685928177 0x36045ea87a90dba)) (q (w 0xf3c54d839501d6 0x33ac4f8830d06d6 0xc241e186f70e4a 0x29fc159832a822b) (w 0x26d420d85410c9e 0xae424683ef0892 0x26ec2cf85a30bce 0x12ec40380cd0b4a))) (q (q (w 0x26b444a81010332 0x16743aa800f022a 0x2ec177843f0b4a 0xf7208ac00d008e) (w 0x1d543ea87251722 0x45402385a50b3a 0x7e453f862c822b 0x106c2a0832b136a)) (q (w 0xae424684950892 0x26ec2cf85a30bce 0x12ec066415b8b4a 0x4040cc880702b6) (w 0x3c32c8d15112a 0x16942ce800d0eaa 0x3361778115008e 0x92a0adc3970f79)))) (q (q (q (w 0x1d5408a80cd0682 0x1392066c0470b4a 0x215c0d0887b0202 0x17e402341159142) (w 0x16943aa83b3019a 0x2232066c0cd008e 0x2e4417288c5090a 0x76639280470b3a)) (q (w 0xe4a11ac345126d 0x2ec0c88895100e 0x3340c7843f0b3a 0x92e02385a503b2) (w 0x92c05d81910c09 0x16940ec80cd0b3a 0x66417940bb808e 0x234c125c895019b))) (q (q (w 0x11c2d281d912f2 0x30dc49040478176 0x101433784648177 0x17cc2ba808f0ffa) (w 0x9ce39f883683b3 0x178c192893907f5 0x16942f284d31bf2 0x119c2628aee8503)) (q (w 0x24b4180808f1076 0x37e426982811422 0xc943f085e50bc6 0xbbc139893f0b4a) (w 0x1dc449c88f5121e 0x11c31a8755001e 0x145c21a4273800e 0x15d418c85ab0432)))))) (q (q (q (q (q (w 0x23141778d1500ea 0x18d43aa891f120a 0xa066758725008e 0xf4415e8df10d79) (w 0x37345c883950b3a 0x11c31a82810d2a 0x184a140c72504e6 0x762143c4a1093e)) (q (w 0x4e20ecc4b5038a 0x247c4da8075087e 0x234c1258bbc8517 0x11c31a82ef0c4a) (w 0x211c28b8a828497 0xffc2178429024e 0x134c23484671c6a 0x16942ba808f0bca))) (q (q (w 0xa2c1258927177e 0x11c31a87550dee 0x2972125c2730502 0x4e41ce85e5088a) (w 0xa2e48f89b50b4a 0x3ac1b585011b21 0x14fc1778a430626 0x11c31a85fb00e2)) (q (w 0x169435942b38eaa 0xacc4908927122a 0xa2c0ec8175039a 0x1d5437b824b0cf6) (w 0x9cc00380470c6a 0xe7433c424b8502 0x23cc48689050517 0x9cc02386350496)))) (q (q (q (w 0xd043aa424b8502 0x8d43aa424b8496 0x24d431b892c846b 0xa06023877104e7) (w 0xa0421f834509cd 0xa06125818f0eaa 0x13b417789b90625 0x734205834511ea)) (q (w 0x17ec0ba80710c26 0x18d437b82810cf6 0x8d43aa80470682 0x8d41a2890e846b) (w 0x17468642358eaa 0x23c2818b0308ce 0x18d403a88690aea 0x26d42d281448503))) (q (q (w 0x3c48282ef1a2a 0x6441408755043a 0x1d54023824b031e 0x247c1a082350a7e) (w 0x209c40541458eaa 0xbbc312808d177a 0x11c31a86f7178a 0x1a5428187b68503)) (q (w 0x33444a884d0e12 0xa0421f8139011a 0x4e60c880470c6a 0x734159828b1219) (w 0x2dc33d81d902ea 0x18d43aa86f70272 0x106c73640b7808e 0x142c06585a5072a))))) (q (q (q (q (w 0x1a8c08a8bbf0766 0x3340bd808905ce 0x228443d88570202 0x1d542ea853f016e) (w 0x8d40c8818f008e 0x222a023c1450496 0xd0402340b78c6e 0xcec3aa40478eaa)) (q (w 0x40c5834047808e 0x45628b8ae48197 0x4e627484f50031 0x5160238a331335) (w 0x8620ecc2bd0bf9 0x18c21c42358b6e 0xdc2125c6290c56 0x11c5bc42818e7e))) (q (q (w 0x11e02381450502 0x28cc02383410159 0x2b61cf83cc808f 0x51639287090709) (w 0xa0646086371161 0x186a145c0d50b51 0x26ca159c1ef0822 0xd1c49b42c7808e)) (q (w 0xbee19c892485e7 0xb1e163871713fd 0x1bdc1288aaf1c41 0x241447489a505de) (w 0x247c16386630aee 0x9461638663067a 0xb1e16687670f91 0x94402383431365)))) (q (q (q (w 0x1bdc59a84f284a3 0xb36023890b119e 0x258a180c04715fd 0x1cc419187a902ba) (w 0x4040cc8b5d14f2 0x1b6437087271126 0x258437b836b14ae 0x44418988cf136e)) (q (w 0x11c177861d0226 0x137c11d886e82bb 0x8445ae86990bca 0x169446786f71126) (w 0x242c0ea815d124a 0x84602389771356 0x644449824110dd 0x26fc0ae89250422))) (q (q (w 0x1bdc166893d0602 0x242c0ea8251119e 0x57602388ef1356 0x574023810b1125) (w 0x267a0aec0471342 0x224c080818d831a 0x192c4ff4211919e 0x9440ae823b8e06)) (q (w 0x9060c8884c82bb 0x9460ae881104a1 0x9440ae80470ec1 0x1c7c1d0874682bb) (w 0x1ef41b6831284a3 0x80c6ff87b303ba 0xd5419481130bc2 0x208a166c2ef15b6)))))))) (q (q (q (q (q (q (q (w 0x2be413343018256 0x1cac3968b310c52 0x1a543e68e670dc2 0x192c67943238756) (w 0x173c05d43258efe 0x62a05dc9911376 0x6943758abf0486 0x1c4c2b38a1b02ca)) (q (w 0x3f40b941658256 0x1cf416788190136 0x4ac46482b100b6 0x6445a942438332) (w 0x5cc435836b0563 0x10ec00c809d031a 0x50c02e84c91032 0x1bac2a985590ad6))) (q (q (w 0x62c0a782431b0a 0x223c5ed8199030e 0x16741ca8165133a 0x29cc49c8c530e8a) (w 0x19a433688c90672 0x276490812b0e26 0x2eba0b2c3f118f9 0x27405d42438d2e)) (q (w 0x1aa414440bb9322 0xb3e12a847909ea 0x14ca1abc1fb1d31 0x1dd2065c5350196) (w 0x18c10b437b8da2 0x2e0a1c2c62b0c52 0x24c21c9c6d90dbe 0x245a1d6c92f008e)))) (q (q (q (w 0x2e444c043b38672 0xf563938d4d0ae2 0x26041b88a631109 0x159c4bd85d507aa) (w 0xf563938d4d0ae2 0x1bb21edc2b70781 0xcd21eec1c90396 0xe1c691433580c6)) (q (w 0x23f400788fe870f 0xfd6007883e87df 0x10d645c83fb808e 0x11060108017003a) (w 0x1aea1eac5b707a9 0xe3411e4445898e 0x18e44c6423d94be 0xcba1c6c8e3132a))) (q (q (w 0x2b0a229cc9d001e 0x7c21d44638e16 0x2e1c7114467897a 0x159c2f785b30386) (w 0x2cf444544698372 0x1e5c74284a1093e 0xbbc18981cd10ee 0x31aa236c36b0712)) (q (w 0x36ec33d8b9b07e2 0x1ce45028a910532 0x11b626981c308da 0x1c8c236823d04f5) (w 0x16cc0e18e23068e 0x11a40dc85670bde 0x388c0e18339143a 0x6e42b385ef0b66))))) (q (q (q (q (w 0x8f427c8248847b 0x388c2f781c30b66 0x92427d85670372 0x17bc2d981c31c46) (w 0x8f2236c1b90ace 0x159c0dc846d01b6 0x217423440db8a46 0x36e19f81b901b6)) (q (w 0x353211ec6cf13c9 0xd1406d44698b66 0x36c2de837681b7 0x1b645eb40db8372) (w 0x1a84218878886ef 0x140c17180d088db 0x1c2c2dd8bd488df 0x117c03180a088f3))) (q (q (w 0x117e401853280c7 0x1b8c38d8d110aa5 0x193c30b44858db2 0x1b5c37585368937) (w 0x38e07189ca896b 0x153a263c2c31001 0x210a270c3e507ce 0x139634686950e8a)) (q (w 0x139e48c800f122d 0xeb4276c0031261 0x3c023897c89e7 0x71c0e5862e89f7) (w 0x140645c870f0856 0x141e2e585c50491 0x11c1f743338666 0x2c9c41f451191fe)))) (q (q (q (w 0x1d2c360859d1a72 0x18ac346808d09ca 0x1c44625839507d2 0x2e4a046c1c9038e) (w 0x2122289c1cb038e 0x842b686ef1b4e 0x65a2a0c01d002e 0x3c46288cf0e06)) (q (w 0x18bc31586970872 0x71c46287030c96 0x233c2a088b90396 0x19ec5534197803a) (w 0xd5c3608e888873 0x17842728c7f01aa 0xe74574861d1486 0x754046884705de))) (q (q (w 0x22ac00e80170042 0x1c3c315868d1192 0x2c3a046c1c70396 0x2aa445a8d390442) (w 0xf7436286c10a2a 0x841ce82e109ca 0x106c315801d002e 0x72c0e3870f0c5e)) (q (w 0x88419b88468443 0x297c046889d0df2 0x10e441688d3104a 0x840e283fb108a) (w 0xf72046c01d002e 0x1152110c5150dee 0xda46fb802d0bae 0x88445a83f115a2)))))) (q (q (q (q (q (w 0x13942c686c10d86 0x211c1ce874b05c2 0x20b404682810676 0x22ac0e288d30872) (w 0x18bc20d88391192 0x2114387862b0d1a 0x74010801707f6 0x18ac34a81c70396)) (q (w 0x71c1fd88450e1e 0x8400e80170396 0x7400b88c51082 0x1254115402d8042) (w 0x8ae6e38024811b 0x740108017107e 0x173c392875887bb 0x312c423839d1086))) (q (q (w 0x21040e381c9072a 0x5c22088c50e1e 0x2b0a24ac021003a 0x231438788430b9e) (w 0x110400b8021003a 0x11cc1368c9e89cb 0x17742eb83cf07a2 0x20c44128d6715a2)) (q (w 0x135424987f50c9e 0x190c41683f10892 0x7400b80211516 0x150631a88c91156) (w 0x1b542458e2f0e65 0x286c0d28911090a 0x150445e85670b7a 0x1394218841b0e1e)))) (q (q (q (w 0xf74420853f13ba 0xb422088c50a26 0x8400e80171072 0x16ec23143dd892a) (w 0xe746258846890b 0xe746f14495872a 0x1544423810f09cb 0x842b385bd1ac2)) (q (w 0x1f0a289c01d002e 0x109424587eb091a 0x273c67e8051099e 0x98c12e88470782) (w 0x5c01088c91156 0x33fc3354051803a 0x10943f587f30f86 0x230212ec8c91156))) (q (q (w 0x12c0298b091732 0xcdc412888104ba 0x156428d80510676 0x169c45a89dd0a82) (w 0x1d2c54582210d86 0x14fc0e388c30e8a 0x187c4698513117a 0xb43108839118a)) (q (w 0x8442083dd0d1a 0x1252028c01d002e 0x7400b81c90042 0x167402841c9838e) (w 0x1a3446981c90e96 0xb4462861f1082 0x8400e801707ba 0x10d446283dd0d2a))))) (q (q (q (q (w 0xb600e80170042 0xfec028c64d0a01 0x231400e80170042 0x714729402d805a) (w 0x1c945c541c98396 0x72c0e287488443 0x3b40778cf884bb 0x11fc1a5426385de)) (q (w 0x37607680dc87bb 0x14b2016c02d032d 0x38120cbc0ed0a1e 0x117a21ac1cb038a) (w 0xb222fc5c70b9a 0x4d4358447f868a 0x159c0928a888917 0x133e2e78558892b))) (q (q (w 0xf9c1f289dd0ab1 0x1f9c30d45018a7e 0x15c429a428f851e 0x20403b88448a27) (w 0x1f404288448a83 0x1ee03d89d88a8b 0x337a121c4310485 0x66425d458d9446)) (q (w 0x166e02389968977 0x338a2cfc5b31221 0x195412d45a38272 0x144e080851284b7) (w 0x2ab428582a71d89 0x1bbc52a45a9814a 0x16ce342877a8b57 0x17ce3e984270031)))) (q (q (q (w 0x1542205c40b0a69 0x70c2f5813b097a 0x3f40a4413b8b72 0x4a408f88808bf3) (w 0x148c2b483ee8c0b 0x17cc2aa461791f6 0x14545108c330b8e 0x27ac6d3461f826a)) (q (w 0x241437787150c2e 0x87438a8a268c2f 0x1bbc2bb825a8c43 0x10fc29f83ef02ba) (w 0x33b212dc6210c2e 0x13f44b343ef89fa 0x1d2c2ec83d08c2f 0x1bbc2b68da68c43))) (q (q (w 0x241412d88ff0c4b 0x2df46db824884b7 0x14fc288462f88d2 0x10dc45346639216) (w 0x1c045c786228cd7 0x19be1a3890a8c47 0x22743e68cab0665 0x23fc486821d120a)) (q (w 0x1f344824333801e 0x173c3d246a1913a 0x6d427e80d10132 0x2274033806f10aa) (w 0x26600788ff0e16 0x114426986810d75 0x1a545b386431622 0x18f43508099120a))))))) (q (q (q (q (q (q (w 0x243419988fb0cde 0x141c61a89048133 0x23fc486870b0132 0x1ddc3d84099801e) (w 0x1c3c12141b585ae 0xcce33e82f88487 0x220421b86050aa9 0x363421d45078e1e)) (q (w 0x1c4c2ac46059a06 0xc47e466f826a 0x1a862b3857111fe 0x1c142b681251221) (w 0xff63f283fc8d47 0x30841b2868f1d1d 0x1ac6303860b04ea 0x144435081a50c5d))) (q (q (w 0x922350c25b1216 0x1cea359c5c70b9a 0x10ac48246c9979e 0x1b6e12d890b0a22) (w 0x1542313c0870c4d 0x204a36fc1250d66 0x9245ae8739141a 0x21e444e873d14f2)) (q (w 0x14445f78463056e 0x173c486825b1216 0x21e2124c511121a 0x1afc70a82ad0832) (w 0x13d444e89050c9a 0x359c29744198d02 0x14442b586de8ddb 0x106412d890b0db6)))) (q (q (q (w 0x1b5c390895c8833 0x363c5ac86830da2 0x172c23146db8e7a 0xfb4595469b8d36) (w 0x90e32182428dbf 0x1c7c47a839f0f8d 0x21e43a587431b1e 0x135441984490966)) (q (w 0x23dc61083650b4e 0x19dc20c88fb120e 0x1db43f984248e07 0x1144224802f0096) (w 0x165c249850f0a62 0x9d4381846b06d2 0x14fc47b8d390c0e 0x23ec31b8be90a22))) (q (q (w 0xda612d890b0832 0x175c235c4890e8d 0x3c400484250892 0x1f0c3c187ed106a) (w 0x1122078c7bf0ff2 0x169c26a87430966 0xa4212844c8913 0x1fe407887ed0002)) (q (w 0x1b7c5688e8d0912 0x2fa41b486c10d8e 0x14fc48388f71622 0x23ec48186370a22) (w 0x612d890b0832 0x2412078c07713b1 0x14dc5bf80f70a0e 0x23f452585150ac2))))) (q (q (q (q (w 0x96c48585110002 0xda4350890086d3 0x240c20c88fb0c6e 0x242c124825b1216) (w 0x12c212424984b6 0x122a1b4c44908a2 0x13542ef448b8336 0x10dc6c345078b4e)) (q (w 0x1c0e0818ea28d43 0x173437b8b6f0491 0x1ace2b085150d66 0x1acc2a9870f1209) (w 0x1ace09285610a2a 0x1a8238bc70f0aa5 0x5645ee46a18266 0x1c8e138860e82b3))) (q (q (w 0x1e410383530309 0x81e0cd8133014a 0xd4e7508c1707a1 0x2762396c26d07a1) (w 0xde458c473789fa 0x2b0a16ac2d505be 0x1c943a987dd056e 0x21b23aac6f70e93)) (q (w 0x362429b4759873a 0x17ec32480708ec3 0xf4252841280e3 0xd6413f85848ee3) (w 0x1b4c3678c9284ff 0x1ee27b807a8b0b 0x66c16f83a51471 0x13de0238944874b)))) (q (q (q (w 0x10e2367c51f1561 0x10dc1324775838a 0x167428042658e22 0x1dde00788e28a03) (w 0x200c309477b91c2 0x3c4ca477f8df6 0xfc45714789930e 0xf941f18cbe8f2f)) (q (w 0x19ec32b854c8f4b 0xcaa0e2c1cb038a 0x6220a5c3290296 0x171c35141cb82a2) (w 0x56618281588a9b 0x2d42351c1ad1361 0x1bd449445798af2 0x1836369860c8f53))) (q (q (w 0xaca11cc6fb0471 0x1bbc09e42b38dfa 0x162637a8588827b 0x2c3a109c6f10425) (w 0x1c3419146f18c6e 0x126e36c849a8647 0xb523d8c6691cd1 0x12446f341b38366)) (q (w 0x32e37d80ca85ab 0x346a127c24f098d 0x130c3ae449186ce 0x93e12782c88987) (w 0x24c2131c00d04c5 0xb264cb89190bfa 0xe12263c4ff188d 0x1ae635c862b054e)))))) (q (q (q (q (q (w 0x365a3aec72b169d 0xa9c31547b78b6e 0x1f2638486e11602 0x1f466ca8a650d99) (w 0x138e304863d09c5 0xf941f38c1f108d 0x1f4e007897e8c13 0x30f411647d5931a)) (q (w 0x1ee04b807a8fc3 0x1ae207dc0fb1ac5 0x18a40f781e90662 0xbe40ba85fb0e1e) (w 0x17ba3f2c6fd0c86 0x11c4c047e78b7a 0x1c4c48f47f1801e 0x70c11a85ee9003))) (q (q (w 0x26043f889b30ade 0x35320e1c98f001e 0x15bc68481c30bd2 0x3c4c087f11366) (w 0x26cc2b787f7131e 0x263c00789810fe2 0x13e433382188387 0x16f42f881c317b6)) (q (w 0x23820e1c1c3033e 0x6645b44235808e 0x17a61a1825a8adf 0x336a2f7c0870bf1) (w 0x25423745f98ad6 0x188e34a862288df 0x199e39585c90ea5 0x171c2ac866f0b19)))) (q (q (q (w 0x392a2c6c51b0e1e 0x17ec2c6466f8856 0x200e1b58a9e8fef 0x14b4286850f1011) (w 0x3084303452d8a62 0x1bc31d8450900b 0x14d2403c4df07e2 0xb8c073440d881a)) (q (w 0xb8e2de85ea81cf 0x202e216808b10b5 0x15420b4c36b02d1 0x20ec235480b9016) (w 0x1bec0ba48118fea 0x204e04a8b4082eb 0x358240ace971499 0x9222dcc4310b72))) (q (q (w 0x242c28885b90f32 0x16e6480821d04b6 0x33d41348ab91029 0x12e421c83eb1462) (w 0x241c2398ca117d6 0x23ec47e821d11ee 0x220240ac5ff0832 0x634020826501ea)) (q (w 0x227425c84390c86 0x17fc12d890b0a22 0x20540c888550bf6 0x106400084e310f2) (w 0x243447e821d063e 0x87c12d890b0b72 0x10663598510843f 0x87e12d890b043e))))) (q (q (q (q (w 0x87e10f831f14d1 0x1cfc04c44b99b9a 0x87c1de84b88133 0x12e62b5880a843f) (w 0x2412271c0fd1135 0x1b5c39d421f843e 0x291c2c489048b73 0x23f404c890d0002)) (q (w 0x1d9a04cc90111aa 0x96c1a545898736 0x242a04cc099043e 0x26604c825b0832) (w 0x17ec0388b6b0c05 0x21e448286f50e1e 0x23f4000889d0132 0x210fc6b31202))) (q (q (w 0x196400044198cf6 0x26447e8419043e 0x242c28886b31202 0x96c331400184b6) (w 0x1a6c68a82488133 0x26447f8001121a 0x18ba04cc1a50003 0x96c48585110ace)) (q (w 0x3a2a000c0990002 0x7ec3f040998992 0x92619f8000843f 0x96e5238389110d) (w 0x106637b884f0cb9 0x25ec1f88c7112d5 0x19dc46e83eb0832 0x388407588871b1e)))) (q (q (q (w 0x238c12d898d071a 0xce448c82ef0e2a 0x37344c7425b868a 0x10661c18000871b) (w 0x14462da85bf1939 0x7b62fd864303d9 0xd2e0a480890695 0xa722dac0470fa5)) (q (w 0xd6c074429d8242 0x31ac133882d0a2e 0x60c05580a9014a 0x15cc20a40e99182) (w 0xd6e37985370a76 0x45608a85d118d5 0x24c0b3829d01d1 0x25c0b1819b012a))) (q (q (w 0x16dc2e08c6a81d3 0x17342e38c6a8b7f 0x12fc03b80ce8b83 0x145c28c83e718d6) (w 0x26342da89ab06b6 0xd6e05488c10b82 0xd6c0c2c29d0309 0x9fc1ac83c10152)) (q (w 0x3a4390823705fe 0x66c460816702c6 0x3a60498097012a 0x194061c0c309a1) (w 0x62c21982af056e 0x20b40a98133003e 0x24c0cd873102da 0x25c2e080a901d2))))))))) (q (q (q (q (q (q (q (q (w 0x13bc15580ce82cf 0xaec06284d08557 0xa72062c9ad0d4e 0x16406143598126) (w 0x19425e80ce8187 0xabc15b82a90186 0x54c00f83590316 0x66c398816d105a)) (q (w 0x2a40748093012e 0x30402b82ba856f 0x2a40c0817d0b52 0x16fc08a816702da) (w 0x3a45a58c6b0996 0x30615b80970336 0x66c06087311059 0x230433a80e90126))) (q (q (w 0x3060cd80e9012a 0x15402f84c3019d 0x40406040e9905a 0x17044c687d30183) (w 0x3a46354115812e 0x62c0a9814f05be 0x25c0cd81890396 0x25439081150126)) (q (w 0xc145c140e99182 0x99c1bc882d0e5e 0x2ac05480a518d6 0x254460872101d2) (w 0x2a5a074c093012e 0x31ac133882d0e5e 0x230405580a9014a 0x4540498097012a)))) (q (q (q (w 0x26646d280c482cf 0x18402f898d0556 0x31ac416813300aa 0x54c0a78267021e) (w 0x59c0c481cb0316 0x25c04a819b1182 0x454060897f0126 0x12f414e806480bf)) (q (w 0xabc15480c3019e 0xbfc11b826707b6 0xa7457040659182 0xbfc11b806504be) (w 0x54c0c240659182 0x25c0cd806518d6 0x17c07481150126 0x53c0c24065812a))) (q (q (w 0x24c0cd8065105a 0xd8c2c94065822a 0x31ac133882d0a3e 0x2ac05480a502fe) (w 0x24c08a805f00ca 0x17e4608095012e 0x17c0cd80f502d5 0x5440734065829e)) (q (w 0x30e19b80008183 0x31636b86d113e9 0x2442074c5b715a9 0x187a08ac70b0b8a) (w 0x13340c141678aba 0x3c4c4417d830e 0x3c4c0417f932e 0x37e415c4185931e))))) (q (q (q (q (w 0x72e3f8898e8313 0x59a14ec4fb1315 0x16d44c641678e26 0x1c424d8d168553) (w 0xaae2b6891880e3 0xade23984031035 0x11a215dc6cf0045 0x103c00c42df8aca)) (q (w 0x22140078886866f 0x14fc2bb84e686b3 0xcf46dc82ab1b72 0xd6e3fa82b68557) (w 0xd8e312800f132d 0x524271807707cd 0xd8c11d898886f3 0xf06206801886c7))) (q (q (w 0x103608984210a91 0xb04089802f0ed1 0x34a418983150bc2 0xc7c0038adb0656) (w 0x13c131440f85de 0x187457483170843 0xc9a24dc2ef073a 0x108617783290842)) (q (w 0x2ba408781f91685 0x13e45fc44bf8c3a 0x262c007897c8987 0xc96192856d0aee) (w 0x15b41a183711315 0xc962bd83251b72 0x1894265c00f1261 0x133411d892e899b)))) (q (q (q (w 0x13360928c108477 0x19ca11dc3470475 0x13be31d84d183aa 0xeea078c1a101e1) (w 0xa541e643bb971a 0x15b42bb87d48a3f 0x1d64430457b9b72 0x15ec1a482128b53)) (q (w 0x15f62be8db88af7 0x16d646f83f111c1 0x16de2f285830571 0xd0c00081d50935) (w 0x15dc3bd857b1bf6 0xaac1a48db90ada 0x2c345ae43438476 0x13c4465832e8b7f))) (q (q (w 0xb453c81470b7e 0x3c11d86ef0786 0x2184742836b0aee 0xd642d28ac1023a) (w 0xaac11d832505de 0x3c2bd83490ef6 0x25a4551856d0aee 0x36e42bb8343001e)) (q (w 0x15dc0078aa2864b 0x320c17f43439b72 0x192c311831306d6 0xb41a182ef03aa) (w 0x15ec155823b0786 0x15dc37783490ef6 0xc941b18db90ada 0x34142fb8d388477)))))) (q (q (q (q (q (w 0xd8c2bd81d50c76 0xd242bb877b064a 0x15b411d896b1bf6 0x8ee2be85e91b72) (w 0xaae2178b8d08c9 0x24ba192c0190d49 0x7c19243438996 0xd8e347874a864b)) (q (w 0xaea0d5c1ab0fcd 0x171c70942bb860a 0x164c07083e2860b 0x1622070c53316fe) (w 0x1e540004397872e 0x132e6a18824885f 0x15ee38a83c313bd 0x238a185c5d10615))) (q (q (w 0x15ec477857d846a 0x347a2c4c8e3001e 0x109c6d5855119c6 0x18d427485890ad6) (w 0x1332274c5890b9a 0x238c2c4c4270ad6 0x13a42bd88ef0006 0x109e21384cc89d3)) (q (w 0x13a447085750afa 0xa62266c57b11de 0x21dc00584e997b6 0x15f6291877b099a) (w 0x1c9c2e38a2b01c1 0x15745108c0d0532 0x8d437b88e30a2a 0x13342be88e11132)))) (q (q (q (w 0xa62070c57b11de 0x175c40844cd88d2 0x13f4068455d89aa 0x164e00182348afb) (w 0x16fe474823b11dd 0x32e2ba84050195 0xa62263c64d098d 0x17aa2e0cb7d1b6e)) (q (w 0x173c23845eb89f2 0x3fe07f800088e3 0x120e24185c50c09 0xc52301c5cd0531) (w 0xf4c14b8757159e 0x1b445db4297879e 0x187e1de86668c0b 0xdc2311c0471305))) (q (q (w 0x31e2312c0b3067e 0x275c3eb80e304da 0xcfc000829b020a 0x18942d2840d04a2) (w 0x26241e184f70c46 0x2ce00180470166 0x2ce05983450b25 0xd1448b81050b25)) (q (w 0xdac2d284f70672 0x11c1c180010006 0x2cc19c84e681c7 0xcba082c0470a7e) (w 0x1b6c2c082d70d3e 0x11f42f185e505aa 0x25a4326835914f2 0x13dc311853f020a))))) (q (q (q (q (w 0x16940018047116a 0x1ab41c2410581c6 0xe4c5c187350dd2 0xdec1a282d70e52) (w 0x19e41ca83d70146 0xc7c05989690c9a 0x38c0018047116a 0x245c4428105031e)) (q (w 0x38e00180470672 0x14fc14e8a811481 0x2602082c3c3001e 0x38e007810501c6) (w 0x14fc0e5864d0cf1 0x281c6ae426d873a 0x38c1a1826d053a 0x38e007843f0a7e))) (q (q (w 0x29e404b8ced0e79 0x14140e087b7065e 0x25520d4c1a9116a 0xc74000426d8252) (w 0x41e08380008537 0x2086c3090219 0x1be400040f981f2 0xb5e37f800085ab)) (q (w 0x218ec6fd0001 0xdfc000433f8682 0x7a60f480008683 0x7c20f7c1ef0001) (w 0xc240fa41f18612 0xc6e18d800083eb 0x21bdc38f0001 0x1de4000437f93e6)))) (q (q (q (w 0xe165ef80008707 0x21c7cc850001 0x34cc00043d79816 0x13de3ff8000881b) (w 0x217ec2fd0001 0x30fc0004593982a 0x42e08580008c4b 0x2317c3091c4d)) (q (w 0x2704000421b8436 0x19761848e728c97 0x2331c79f0001 0xc241b84247848e) (w 0xace159800086e3 0xf72008c0110001 0xc244e443dd8612 0x57e184815e8ccf))) (q (q (w 0x233ac3090f31 0xc241a5469f8fca 0x60f680008697 0x2f22065c3090195) (w 0x26020f6c3f91526 0xfe64c383098476 0x922241c5670905 0x1e3c08b425b84b6)) (q (w 0x10e07e80428d4b 0x2f63158b670179 0x103e20782c10a3d 0x39da28fc5631965) (w 0x2c6c3b445638b9e 0xb430446a786ae 0x55430c85488d5b 0xe740a2898882ab))))))) (q (q (q (q (q (q (w 0x38c4c44145872a 0xe5405989691b9a 0x412071c145125e 0x2382082c3f90baa) (w 0x25a45e0863d00e2 0x26041fc88b5020a 0x2cc0828968828b 0xfe44c0897b028a)) (q (w 0x1cac2e2874e8167 0x18ec33941058e16 0x19f432b8612828b 0x4a40a445498802) (w 0x11ea094c07f0ad6 0xbd230cc0fd01ea 0x1ace4cb82f5821e 0xbbc195810f1405))) (q (q (w 0x265411d898e8657 0x2ccc13f86b68d9f 0xa7c1518ada84ff 0x1b5e110898c8547) (w 0x2d9c32188bb1319 0x17246008c9d06d6 0x22e463687cd0d2a 0x238c4c78b770762)) (q (w 0x1b6e0d18249068a 0x1b6c374c3391231 0x172464e46db9262 0x189c2ba894e8df3) (w 0x32a37ec7fd086a 0x12f419240cb8cae 0x196c50984650942 0x1b9c2ba84050df6)))) (q (q (q (w 0x1ff421a86270a2e 0x8e420680cb0dfa 0x18603083348197 0x8d211cc3b50ea1) (w 0x12c3b64235801e 0xcd61518744864b 0x238a202c5c70c05 0x8d643b82351b8e)) (q (w 0x8d447787050279 0x4cc09784ca881b 0x1c142af85150aaa 0x182097c23511de) (w 0x28bc3a388d7072a 0x128c54a87330e36 0x1014478843b0a66 0x1bcc2ce85cf0b9a))) (q (q (w 0x157c28a857b11b2 0x23bc11d812f0e0a 0x14546a3840d046a 0x8d447787050abe) (w 0x4ce3808748825f 0x15cc09e86dd1b85 0x238c43b821302ba 0x4be11a88ef025e)) (q (w 0x21da09ec36d0e0d 0x84e46c867b1b1e 0x8d638585bb0e91 0x4bc44c877b0dea) (w 0x24c0838172880b 0x19d41568010881b 0x190c143838b151a 0x159c26686f50bf6))))) (q (q (q (q (w 0x226400788e30486 0x46474812f11c2 0x3c46768d31133d 0x1dc40208413050e) (w 0xbe4429811d10ee 0x84c33d84391582 0x226400888e50dea 0x190c09788df0bf6)) (q (w 0x9ac566401191d2 0xa1e097877a8427 0x1c3c00d8b6d19bd 0xaac26083ba8037) (w 0x17ec00d85a3104a 0x10ac24e870f0c8e 0x44143801b8ad6 0xa1c215858d11d2))) (q (q (w 0x23a42fd80110c8e 0x10ac32387f68023 0x1a54478401b8036 0x7de37a81f6850f) (w 0x319c155c4bb10ed 0x442ce8045055b 0x14bc06a81168777 0x156446b850909ca)) (q (w 0xaac412843704ca 0x2364387853f0776 0x1f0c3c583eb03ee 0x1040928413091a) (w 0x168433d86130872 0x4bc47088eb11b6 0x169c37a85fb0036 0xa1c34680110b3a)))) (q (q (q (w 0x7de061869e8037 0x167430982ad0c29 0x442fd8e550dea 0x4633d870f0036) (w 0x1ae406182890cb9 0x184c30a80410662 0x17ec314812f0cf6 0x345a00dc6f50e1e)) (q (w 0x101447889850e36 0x36c46c428791ae 0x1a3400888e5050e 0x4633a80c30036) (w 0x4200dc7eb06d1 0x136c22440118c86 0x1cb41e7428787da 0x4600888e88557))) (q (q (w 0x1dda156c1250971 0x4609788e10022 0x1c4c28e81310ab1 0xe8c1008ada8263) (w 0x2b6c02789d28403 0x101606e852c8777 0x3fc1c281291049 0x4940cc856b0bde)) (q (w 0xdac075844a886b 0x189c39d814908c2 0x15ac1bb86d50a3a 0x4942b5842d14fa) (w 0x34c45798824886f 0x1a0457d8713086e 0x17bc5ed829909ea 0x38421a8125084e)))))) (q (q (q (q (q (w 0x4bc470856b1132 0x6a070c1e30ad2 0x3bc0f6401b8f86 0x22641c8847083c7) (w 0x29e427441ed8e16 0x1d6a0f6c69b03da 0xa1c3d384510096 0x143c61081df0926)) (q (w 0x2b4413c81df805e 0x2fa457185070ce6 0x1ebc59d860e8533 0x109e2cb8b051842) (w 0x1c6c3608d210e75 0x9e613c8722886b 0x1efc213882b0dd9 0x2fa42cb84350912))) (q (q (w 0x109e16a827906d6 0xa6621382990a61 0x3084213c6c10911 0x201221bc60f0c16) (w 0x14bc36186c70912 0x174c2cb84370622 0xa665f482790532 0x1fac360855d06d1)) (q (w 0x165c61087c30c0e 0xd9406e882e886f 0x1b042248607083e 0x165c21b848909aa) (w 0x33fc3f9836886cb 0x124c14384510096 0xd9457185071842 0x23ac5e988f903b6)))) (q (q (q (w 0x239c5f4853f11b6 0x76e09788e10022 0x141c29881df15a1 0x12220efcbe915c6) (w 0x2fa40ef8437086a 0x157400d41df85aa 0x1b042cb801b8912 0x10de5f486070f2e)) (q (w 0x6a0efc27503bd 0x182c3398c490d82 0x76c1bd843703be 0x23ac13d8be90532) (w 0x239c2da853f11b6 0x4bc47088df0022 0x16fc07081ed11e2 0x159c23485c08023))) (q (q (w 0x1434610401b8362 0x30820edc52f01c3 0x38429586cd0b0e 0x38613a81db061e) (w 0x1ddc008801b11c9 0x4643b812f11c2 0x96a00dc63d1635 0x4be00786cf001e)) (q (w 0x36c0978b570165 0x4be1a280108167 0x25a400780db12d5 0x8ec10c41db96ae) (w 0x3c1fc41df92a6 0x96e1ea832e83db 0x5964b98165134d 0x1f1213dc4d71589))))) (q (q (q (q (w 0xc3e18f80070d4e 0x10ee51983490f11 0xfc44bd8513110d 0x14c378444b87d6) (w 0x1acc59c40498092 0x108224ec8b915d2 0x12740248dff0736 0x1c0f180ed110e)) (q (w 0x2cc31b84f3063e 0xc44190873a893b 0xeec6ff432186d6 0x265c164839d052a) (w 0x2b4c2518c9d08ae 0x2cc279831f000e 0xe6c0ad42c98396 0x3540a589d30f66))) (q (q (w 0xb22004c2ef0012 0xc84566800903ba 0x146428b85450656 0x15c429a8a670dc6) (w 0x3ac24e897b0dee 0x112c4c885e1043a 0xbbc059863709e6 0x1b1c6f6860681ab)) (q (w 0x221c5b8897b1d1a 0xbbc22580d5062a 0x10ec1548637067e 0xb343b4840e81ab) (w 0x72c00480e30776 0x1c54d8acd03ba 0x13cc17785e1063e 0x188c02380b30c6e)))) (q (q (q (w 0x29e412d414b801e 0xdac1ac819f0382 0x35400780470296 0x87419f843b0552) (w 0x52e37b863081ab 0x10fc367815d03d9 0x3fc325415b81aa 0x77606a8359033f)) (q (w 0x274c1b882f506b1 0x3c0e580e303ba 0x18f4059802d0baa 0x7760ad80d50022) (w 0xdb4624826f061d 0x78c46e821f01da 0x38e42f088bb0ba6 0x264400882ef1c12))) (q (q (w 0x67c44341ed87e2 0xaa40ee897b03da 0x354008863d09e6 0x218a0cfc0b302b6) (w 0x52a0dbc2cb036e 0x6dc2b8885d1006 0x13cc21f819f008e 0x56c06a80110c7a)) (q (w 0x38c0e540d58166 0x18f402389d301c7 0x164c1ac414b801e 0x11c06a814b02b7) (w 0x3c0d483588297 0xdb41ab419f808e 0x8c425681cf03a6 0x2184165815b0466)))))))) (q (q (q (q (q (q (w 0x52c0888113033e 0x11c06a831f000e 0x3c1d6863d0c46 0x190c0e5414b8166) (w 0x278c43085050d7e 0x3542ff82bd0596 0x2cc00783ad008e 0x18f402380e282b7)) (q (w 0x1e8c0ca40e3801e 0x1bc036806b0ec6 0x38c1aa83d10296 0x175418f800702b6) (w 0x1b6059800f075a 0x3c02388b500e1 0x35403680110396 0x1c6385847080db))) (q (q (w 0x3612071c3a30669 0x4de09b820f0772 0x52e32685030511 0x114422480290649) (w 0xa402582a482b7 0x3472014c4510892 0x218a0cfc019066e 0x1ba20d4c861001e)) (q (w 0x2a41f041b78166 0x21cc1538a3a83bb 0x271435d865901ce 0x1a340e08c9d09f2) (w 0x1ca43a38743072a 0x8f454a871b0e4e 0x265c33d88b91a2e 0x24620f6c1b71a2a)))) (q (q (q (w 0x17c42ce81ed145e 0x1c9c0e08c9d09f2 0x6dc4988d170e36 0x6de0d28d15132e) (w 0x291a0e0c0c31231 0x3540e041b7836e 0x38220f6c1b712d6 0x26340df88f90676)) (q (w 0x83e19d8010837f 0x7b40df867711ba 0xfc406a89190c6e 0x26344b58a3312f6) (w 0x6fe68986cf036e 0x265a0f6c1a10955 0x1284230421f8db6 0x7a4008423d8946))) (q (q (w 0x250c5cc8b8883d3 0x9be02887a484b7 0x220a144cbd104cd 0x16c42f140b7816e) (w 0x1f400842a79942 0xb2632f801080fb 0x22da166c3490021 0x47e2b6823b023e)) (q (w 0xbd648d88bb1331 0x15ac29f889704dd 0xf8c1f280d684df 0x11b43708b9081af) (w 0x18dc4b6430f8b96 0x117400843219332 0xc162e68304864b 0xcae392870b15e9))))) (q (q (q (q (w 0xf4c1cc82c50f8d 0xcd62398e3b079e 0xa2a19bc6831b31 0x274c1dd828b805e) (w 0x53c07c816c8693 0x13fc32b8a8c81f3 0xe6e0fc8d8486ab 0xf8648c804709cd)) (q (w 0x62c06380950e41 0x211c03b80a5074a 0x6b445083890d46 0x49457d83a58976) (w 0x62c0b08bd0881f 0x1741bc8077147e 0x154c27183e51cfa 0x15b409987050aa2))) (q (q (w 0x12ec09281ad0dde 0xabc2198ec480bb 0x25c03b8cfd024e 0x5cc423825f0152) (w 0xdec07f840d133e 0x12ec1d2805d081e 0x4945ed81ad1142 0xe96302873a80bb)) (q (w 0x1dc04b81ad0e6d 0x2f6c2e68127081b 0xdec0ee8afa881f 0x138c35180810ada) (w 0x211a219c125035a 0x267c0b58433029e 0x6b4450840f0c32 0x2f6c2e68127012e)))) (q (q (q (w 0x18640a08cf082d7 0x5ac1c481b302ee 0x22842e68127012e 0xa220b5cbdb035a) (w 0x62c03c815102c2 0x139c0b5805d147e 0x4840d688a10202 0x119a03cc0a500ee)) (q (w 0x81c0ee8bd9012e 0x5ac505805d06fa 0x29403b81ad17b6 0x5de4508079133e) (w 0x139c1f085771249 0x1dc03c8d5f02ee 0x10440bd815c80f3 0x3ec29a8379108e))) (q (q (w 0x40449285771b86 0x139c1f086f7019a 0x1e40d688a11232 0x24c0ee899e81f7) (w 0x174423808901fa 0x1e407d816b0976 0x20b202ec1ad1142 0x1e641c8e39148e)) (q (w 0x3ac07f80f508b2 0x204045807702e6 0x14b207dc0890022 0x3420aec4210776) (w 0x29422c40c18182 0x294c37a81f4814b 0x29c13386831922 0x29e0ab80e7018e)))))) (q (q (q (q (q (w 0x1dc0538737003d 0x5cc07f816f0d46 0x1e2053c3c3005a 0x4407f80eb0a06) (w 0x1e607a86a308b2 0x29c03c80fb0181 0x5cc1e1802d02de 0x29e32c8d4a80f3)) (q (w 0x306047856b01ad 0x20e2063c64d1b65 0x21142b580d7864a 0x86207dc82d07f6) (w 0xc9454880c7818e 0xfa407d8609063e 0x12041f283fb108a 0x3ee416847b090e))) (q (q (w 0x15843048e4d0a71 0x75407d883f0dee 0xf8c1f383fb108a 0x125207dc011105a) (w 0xc7c063415787ca 0x121c24083e907ca 0x1bd433840c788f6 0xf8c02888c482d7)) (q (w 0x5d20bbc53f02df 0x18ac2fa83310d56 0x159c0dc870f1732 0x319c1f4802d118a) (w 0x211a0bdc3e3038e 0x23120d9c3390166 0xf8c0bd81b98c86 0xb42ad81aa82f7)))) (q (q (q (w 0x5dc0bd841707c6 0x68c2b885f482ef 0xf8c24f802d02f7 0x1aac6ef88c48357) (w 0xf8c0e383e90392 0x6e40d584ff082a 0x6ac1f184ff082a 0xfd41f1802d02f6)) (q (w 0x105a0bbc177108a 0x420b7c3f502de 0xdac20c864f1226 0xfac1748cb90c2e) (w 0x11fc00888a910a2 0x258c41c84150502 0xb4462834700a2 0x5dc42583e307d6))) (q (q (w 0x11c4b14177905a 0x5bc1f1802d068e 0x11fc008416f82ee 0x5ee3ba88c482ef) (w 0xf8a0d5c7130edd 0x2d820b7c16f02f6 0xce42b088471c9a 0xd1c0ea89630882)) (q (w 0x5bc12e882d0492 0x11fc45a80110dee 0x14406b417b805a 0xd1c462847f12c6) (w 0x5bc12e882d0492 0xb6016817b001e 0x8ac422804703bd 0xb423d84870902))))) (q (q (q (q (w 0x304063860880a3 0x121c02884530ad6 0x306016848108f6 0x2a42063c6610021) (w 0x120423d84870182 0x29c41640d7805a 0xfa431e86370022 0x140463b417b82de)) (q (w 0x68c36c871b0146 0x121c0288453066e 0x964016848108f6 0x47403c88508373) (w 0x6e442083df004a 0x57c0f882211086 0x186c00881cd0cce 0xfa405386f50cf6))) (q (q (w 0x120406b817b02de 0xb407d4025805a 0xe741314079804a 0xcec228804b108e) (w 0x141c0708493050e 0x2f4c300827506ca 0x2fa4007843711f2 0x20b41f888190532)) (q (w 0xf6403c821d004a 0x35c0bd8051107e 0x941a28840804b 0xc44297402580f2) (w 0xb043078d67079e 0x33d43fa8c211062 0x17841f88be91942 0x494267407985de)))) (q (q (w 0xf9401288430e16 0x121c028845307ce 0x96016848108f6 0x1c2c2dd856709c1) (w 0x120423d848708a6 0x944258051005a 0x35e3878848814f 0x182430e810f0aaa)) (q (w 0x210405388430ace 0xf94012884b0366 0x121c028845307ce 0x77c016848108f6) (w 0xb4240847b090e 0x53c5e9004b 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,127008962355252),(1,66527433515093),(2,17614035657403322253988199937570127876),(3,1491011),(4,262462935402449919082944962579),(5,13758898333),(6,67),(7,712789),(8,1376296),(9,1805979735667294212),(12,119860593524869),(13,4464440855001540378631),(15,119860593524871),(17,119860593524883),(18,80273342496821),(20,31435023117832311753842706),(21,1148553157863252130),(22,89619996655748),(33,7231862353554427674757),(35,14295179351),(36,4464566976134219358215),(40,117107787350148),(46,100066095407158),(47,1026907036435193956),(48,9076694405056833142919),(49,140203236565127),(50,1026907036569444452),(54,8301998670015848063031),(56,140202162356386),(57,4990027413439234661082624713826367),(58,1035953272043544681),(60,144297005587186668443625848353800958943264),(61,7564070381717485133959),(62,9195020328),(65,7969916788280344584325),(70,468425493705203782),(76,126457260597391),(78,118206023688246),(80,140203236565158),(81,7121298999747663904928),(82,707147064845394004),(83,136898996650116),(86,571992890830880815),(89,15101075511),(90,9076843046387410395302),(91,1026930676673224809),(93,7181353014),(94,609138438975003867262011965606),(96,110510717583492),(97,1499188),(98,74053827750395783004029085),(99,15638011944),(101,15369674953),(102,117111478567069),(106,1026944424460492855),(107,1112507315259490436),(108,436899746289295377),(109,15101255873),(110,14647097636781151133702),(113,572024226576769071),(114,1148541614467653792),(115,102266460979345),(116,1126023616599310493),(120,114358941220999),(124,846764701413171252),(127,10537312308),(130,140203706245335),(131,86321663090740),(133,14295474228),(134,7822122130718134927413),(138,1148538315999994006),(142,1318928),(143,136903627702419),(147,981897982156128310),(148,968384431541878919),(151,1581096),(152,999917328065290387),(153,1148554810553516194),(155,968374537145409671),(156,119860794826885),(157,123709555400911),(158,35738087759892),(162,3726656680789190975524),(165,8781690621112198930577),(170,70126220505419381507285014),(171,8302003196159423725700),(172,118210050556051),(173,1012666387158558897180176982034),(174,2150163224949346994436955225645109),(178,1026930673384751189),(179,968391031363395746),(180,5903665253400882282557),(181,125909249630404),(183,108311694327940),(186,1062976521022120100),(187,1335336),(189,5387052824449145184329),(190,932349587209011350),(191,139652339761278),(194,15436792020),(196,2150175606767886689423385835356192),(198,8523220009856600801425),(203,50583239565331),(207,8560320694376492990597),(211,140204511649982),(212,117661972430864),(213,7932924208294592167999),(218,125907034841250),(219,125909182627926),(221,954875284611965093),(222,617050328923709508),(223,15101247574),(224,117653515976756),(225,15436882077),(226,15369576611),(229,15436791929),(236,797206957395509303),(237,123708481478728),(240,722987208486467894123423760388),(241,55531041890309),(244,125905154768936),(246,999912929481638033),(247,125905155432500),(248,774711505958502453),(249,1026915284316102788),(251,71939794170730649237487668),(256,571987392802971655),(257,1324083581899038726),(258,1148554259388268664),(263,1499176),(264,9150625509184130654328),(265,270246217769164845),(267,819750800968704134),(268,126458468614348),(269,140202632036404),(271,117656200593472),(272,17114636476),(282,1148552060499320994),(283,105015642783906),(284,77078245480485827162505378),(285,2040039),(286,8744729581171271843976),(287,15369511069),(288,702640713217089569),(289,127008962699471),(291,1148544910854733876),(292,1581108),(293,609138438975003871660595593416),(295,17614096561584327188257083269163991089),(296,69825297080375),(297,9003051565393433362596),(299,468429890140839956),(301,64987142393719795766599721),(304,8781713125361339580448),(305,25995041347460474903633926),(306,8560329705974398378119),(307,102266259734690),(310,1040449725718405255),(311,8523364146483743998084),(313,8412616123098266935360),(315,628940642424331268322118254734),(316,468429891147636781),(317,2150145892881955051442342805422084),(319,77078097870503344243974306),(321,130857454665901),(325,378322711207911430),(326,1319008),(327,604183958513249633633201004692),(328,846773498580074636),(331,17614096554156082120668584334258864148),(333,9002857882567748780084),(334,123159664599136),(337,61026586763311),(338,234198726703366148),(339,171519927166718675446301482841313359970336),(340,125358687854692),(341,35738289020960),(342,8191322753158717087889),(344,436884902009708561),(345,8707894651364685422644),(346,10256777048639016419346),(347,122106193731489567057715232),(348,32039965719555534293139522),(349,74357940935334443680751763),(355,32038674262801896899411984),(356,16712015912),(358,2039848),(359,76775349870719781553152165),(362,2007092),(363,16443416628),(364,5152286701149666038394332898271368),(367,136904298946775),(368,9261310487120478986302),(369,123709555400912),(370,17114579119),(376,2109620688057955812204622354128902),(377,16711991360),(378,68917036679086797603905577),(380,1099008066954502340),(381,136352394838070),(382,9408636703796895031348),(383,140200551743650),(384,1040449725517078711),(385,7748456756011550802067),(386,1008928926507565152),(387,9408879919620000505909),(388,16711843924),(389,77078245480468785201938582),(390,17114505389),(391,1148545463832207567),(396,140203169407180),(397,12684927028),(398,16443547700),(400,8412724213887370338400),(401,9408884439711967797410),(405,17114710231),(407,981901280825409620),(409,1099005318041018564),(410,123617351006007853526097952),(415,1384500),(416,12685107252),(417,117661972824128),(420,3099332257800228478997),(421,5030572429837740226421119087943733),(422,3910998008641286946853),(423,33539064520742),(424,720662261975318589),(425,1000293939048493144323469443104),(426,130857253478601),(427,2150098843603716459575852614696964),(428,14363033756),(429,21103644591356310488466182758279225376),(433,572008835024666671),(434,778587062877619725137624271373136388405446340690605080597),(435,9076770979996205965462),(436,98531291608713162979352644),(440,1144041305388277813),(442,869299194305044640),(443,1130522268155822230),(444,4381522934052738601692297142878353),(445,12684861492),(447,118761551708212),(448,6494042131851214160008),(449,103915527094324),(450,118208037281844),(451,1581229),(453,127558449995952),(454,140202095394902),(455,17114177588),(457,1112493574183149725),(459,14352044306644888641580),(461,7932955736241568137255),(466,9003074083389556883620),(467,130855843897517),(468,106115690905654),(470,963875881494413376),(471,69825297276990),(473,116561185243190),(474,1148522920622260386),(477,34088551882759),(479,17046528094),(480,8043753310768690528389),(490,15101288532),(491,564565040962561218605871243316),(492,80273342496835),(493,9372022455321329352886),(494,5030569956678113783759648618348597),(495,3837251565841264443409),(496,117659958976566),(499,950348591616016516),(503,923334141616988300),(507,9002880407162821279901),(508,14228062292),(509,657599221734514775),(510,14942313101453748117508),(513,14905446628856040955950),(514,8052379083746471807875246555832326),(517,1031443076219510932),(518,112710479126663),(521,954875284611965060),(522,1026932878649892996),(528,3173222820734921252885),(529,3910998007541573992485),(530,1468220762757849094),(531,38387232141441502609481796),(535,140202162274356),(538,9002857852327152099396),(540,15504023716),(542,69826370822199),(546,1062963875161890992),(553,981902380739707084),(554,32040076413534073967444034),(556,86321663098964),(557,1008892638194090080),(558,4464566976134219472937),(559,73752924609699617221288146),(561,140203706269911),(564,123709756735703),(565,1648387290794016846),(566,9408884439714182652111),(567,7416370328338242347144),(569,571992889958408224),(570,391843407506776071),(571,15053020595190753755202),(572,140202833797310),(573,923326993851793540),(574,572010484829118496),(576,932334193106534532),(577,77078097834468499038855368),(578,140203706294487),(579,986377388634980484),(580,38387896246746154290192452),(581,67103315912816914985099409),(584,4990042280206309504225031604060308),(585,468429892288651341),(586,15101255878),(587,1040457422434017446),(588,71939646349011352927617092),(589,38386567995586860485615652),(595,1031437028099858577),(599,572024229395554336),(602,118761551454356),(607,4706091023448653364388929567383605),(609,8302016732800856096832),(610,1648387288914878542),(611,1148544913673625776),(616,31435797966661147733434409),(625,7969714102104635875461),(627,117661972742198),(629,7637857358011517993096),(630,7896071221203576725568),(631,3726656680789191073833),(635,14430150708),(637,123153423269975),(640,74356870735914802328141919),(643,572010485164662857),(645,42207532655818064223487422742362464392),(648,9408852910117939150934),(655,70126220946838673564442760),(656,972888030498160785),(662,32039928803546089866297350),(666,118761551593620),(670,129756869337236),(672,963850594338021462),(675,9224403461785630515247),(676,1099004218328064201),(677,3837314625581896466439),(678,16711901399),(683,125907840344228),(689,140202229817542),(692,16711868617),(695,999919526551462038),(700,15101190345),(702,7563957791725995524232),(706,1148552610657673382),(708,14430101705),(709,52232909922324),(712,8191327264454791561351),(716,262461726587279241499545739270),(717,1144031967391498361),(719,9076811514592278274198),(724,524930102672417253277450035241),(725,16442654820),(727,123151745286184),(728,311992929939422362203222278210),(729,1044947826982125741),(731,2150175606465323148087106826944544),(732,137454792704179),(752,454899300049502253),(756,2039860),(757,123709958062285),(759,7969898751339095310469),(761,8043748802220925706402),(764,1040453574143320214),(766,571992890830938160),(772,65289927088805083517845558),(774,15235276974),(776,15053115172981817532478),(780,923326994590113926),(782,571992890495377430),(783,140204243116215),(784,38387453493360987906490416),(785,66527634841684),(786,14698127412),(787,950370033166598281),(790,1071984270166769830),(791,864795044049289269),(800,4538191810746502094868),(802,1108005919353659542),(808,9224403461786435862685),(817,140203236016180),(818,144297005242303993884846205953379041165318),(821,8523368657785120546951),(823,8560329699926614810769),(828,70126220505421030774784055),(837,923340189870604445),(840,201218077605934),(841,1044961022799618212),(845,17114521807),(847,589330793846625478553500041268),(848,1040450275608510599),(850,1801487131491844102),(852,1144045712428351662),(854,65289927223913072338960438),(855,67102135271651103980306574),(856,172881887584471195191372177407473497948218),(858,3025504733163744821267),(868,9224471044910588756000),(871,14362280022),(875,1148535565340934230),(877,140202094542912),(879,436895898602676297),(888,4464566976134219612168),(892,9408843897970345214038),(897,118761551110277),(907,8523395679932775022742),(912,106115691282594),(920,959370085461631123),(924,1933500),(926,103915527094429),(932,1148553161286074530),(934,1148544913472061602),(938,1148553159809605794),(939,292763115857379348),(940,4685909879623900274705),(942,140203236532443),(943,1769950938648330244),(944,9002970490149545115734),(945,1787965337157812228),(946,9187541525778134745284),(949,3318039),(950,1842008532686258180),(952,116561655931021),(953,127007486189734),(958,3350797),(959,71335183677961896652873934),(960,1148552060901793954),(962,139646432968744),(963,6420241645858012242068),(964,136353804877944),(966,3252503),(968,16442654804),(969,3350807),(971,3984965149814021595209),(973,3318043),(974,3350811),(980,1044961022799618249),(981,3252517),(984,499942443484299308),(986,3252519),(989,3350823),(990,1769972931565568044),(992,1783483730447679532),(993,14499618272979467206722),(994,1819512527466643500),(996,631425288912419899384035377314),(997,31435797989182994966487072),(999,3350833),(1000,302087596051906424127971934258),(1002,125358688600164),(1003,3910998007541573992492),(1005,3350845),(1006,1126034060080431266),(1007,9003074053151376294045),(1009,1031434828539986082),(1012,125909182521520),(1014,3252551),(1015,3285319),(1016,15436030039),(1018,14942340130748496445506),(1020,14610298737421724516418),(1021,136903627808916),(1024,135805122830390),(1027,3726679198787327827985),(1028,262470492295739760873408970758),(1030,17114759373),(1031,292768063793922065),(1033,7674624745370176069774),(1038,109963444289600),(1040,436900846203306001),(1041,1040449725517078678),(1046,1026900988382969956),(1052,900800198816596040),(1055,954843394345042004),(1056,864771401797632064),(1057,1143994578694602878),(1059,819735405523927094),(1060,126453636186244),(1078,436884902143926289),(1087,1148530617203572893),(1099,127008023060627),(1105,15369470139),(1108,3837359656632179826705),(1111,125909182521477),(1117,454896551404675113),(1123,963883583378350223),(1126,515041091276020755919761637440),(1128,574473094970082794893888102536),(1134,3984965149812410720297),(1142,16712015972),(1156,980480549862111492157183737897),(1161,3837377668281373466665),(1169,2150098845719558045365482201071620),(1173,1035953266741813289),(1185,1026930674324283433),(1189,2150098844208105591415721020260358),(1193,1117012568181407864),(1195,454893802491289620),(1196,103913848496181),(1197,1148545463832027298),(1201,1116972980930379896),(1202,51682885427219),(1210,1117003218305491064),(1218,572024230267854903),(1231,783715406141620369),(1236,1148548212611014818),(1246,16779092173),(1251,2576128490155799620174094440783916),(1254,3837251552646923583495),(1257,34088551882774),(1259,571987392802971689),(1261,17114521813),(1262,10134519894),(1263,8053588008),(1265,130306355789908),(1267,140201625485474),(1268,855787295844262045),(1270,119305065365576),(1272,17114759356),(1277,1148553160883421371),(1284,119303454769224),(1291,4295409704),(1292,8523368657784919367830),(1293,135255031472338),(1295,7933005284632488460420),(1300,140204109037756),(1303,572024229194113079),(1305,1843413),(1306,855770251199168654),(1307,9999908916),(1310,10469507112),(1313,30240126828564),(1314,1116974629257904180),(1315,1876156),(1316,4295393320),(1318,262470492037476332793191841836),(1319,127558718603428),(1321,134156258074812),(1331,118761551708308),(1334,10469425192),(1335,8560262140434176327816),(1340,1679548),(1341,119305065381960),(1349,69825498669118),(1351,122060489244826),(1357,32989040254996),(1360,97317584117820),(1361,136903425425460),(1364,571992890495352870),(1365,3726571094802407170056),(1366,628941247698974383220416757902),(1369,8560262140434176311432),(1370,572010484829143110),(1372,33551602609416438540681262),(1373,572008834085085206),(1376,436900845800923153),(1377,140204243271902),(1378,32039670540121858879045636),(1380,71335183686950952019296418),(1381,436900846270783557),(1382,32989040255012),(1384,454914145604223049),(1387,1148521821110550685),(1388,1108012517094449353),(1389,34088551882790),(1395,3837377660034230853670),(1396,571992890495377446),(1397,1148544913942175945),(1398,869299194305052829),(1400,69822679752751),(1403,8412616123095850721344),(1404,8781695134059420057773),(1405,1116998272919339061),(1406,136904768676053),(1410,123314344747336099095494722),(1413,454914145604149268),(1414,936844940499099784),(1417,4686022485559046840364),(1418,8412616117598292582454),(1424,9150242665829321703544),(1425,382843355278901268),(1426,8560320698775009263749),(1427,122060220833975),(1428,69825297104947),(1432,1044962122311065775),(1435,117110941696157),(1436,30240126844950),(1442,117110270566547),(1446,7010483410271739207822),(1450,7563957791726800871560),(1451,15101239489),(1452,134153372024994),(1453,140204243165391),(1454,134152096858269),(1455,8302007728900203405472),(1469,8560262141533687955592),(1471,1098997070630109317),(1476,1035937873579024425),(1477,16779092156),(1480,140204511650014),(1482,572008833883758630),(1487,68916188101871350077071460),(1488,139646432968758),(1489,6936718953624775065733),(1490,134156257820795),(1493,6494006103054195196039),(1496,609136323133309965396133789758),(1500,9371972920119111884869),(1502,9371972920119112179817),(1503,8412616117600708796470),(1504,8412670170691841892436),(1505,140202833805519),(1507,752170963067977783),(1517,14698602653),(1524,53332421550148),(1525,572010485097603104),(1526,17114521790),(1529,3910984495093021786156),(1530,17114521793),(1531,1117015317564457080),(1545,69827176046639),(1548,91883048187080092137390096),(1552,4021795574921199894572),(1559,8523395679932775022793),(1562,140204243214558),(1568,262473817100029646078455365636),(1569,1148536115364888630),(1571,1148545463832150192),(1574,968378385771675814),(1579,69825297129531),(1583,1148544913740849353),(1587,108312969494662),(1593,7969961829224622252167),(1598,58830852235332),(1603,127008023109777),(1604,70126220825214540153864254),(1605,17114652847),(1608,6936768500367971557521),(1610,14905446628855839596585),(1614,981902380337037398),(1615,21103644601263457654040081686669410348),(1616,436895898267099168),(1617,134156257820859),(1621,1148544912331448496),(1624,105011884048467),(1626,8523368657784785150088),(1627,1117012568382709880),(1633,77078097870501145153880262),(1635,122408425186410819356295234),(1636,119688342092277903713206338),(1641,436895898266763281),(1643,2398355985748178935849),(1646,574473094970082794893887996036),(1650,574473094970082798742581878982),(1652,7564011834922329342097),(1653,17114505421),(1658,3837359659931050475552),(1661,1067478469435760772),(1663,15089819494550180372486),(1668,118761551700173),(1674,2089189),(1675,2048229),(1681,1540269),(1682,4990042280206309504225034221305990),(1683,609136020532996765652469596294),(1685,972895730502000735),(1691,9076770979996407218326),(1692,3837377684775725768740),(1700,123709756727450),(1704,571992890830938144),(1705,1148541614534877392),(1709,123709958054089),(1716,8191286718315256610966),(1717,1126034063100485789),(1720,129757607370909),(1726,140202833731774),(1728,17114456254),(1730,7932955736241568268438),(1732,119311306784854),(1733,571992890495352854),(1735,15839273117),(1736,137454792908988),(1737,137455329616029),(1749,999917878962151559),(1750,16712007895),(1751,136904768684247),(1762,17114521663),(1763,14430150813),(1765,70125667499474967975755911),(1766,17114652862),(1772,137455329968189),(1773,1040450275608510665),(1774,69826371084375),(1784,114905475432480),(1787,4464566973385440542788),(1788,53332622811168),(1789,136903760986196),(1791,19948973304261589440970756),(1800,572017632325853246),(1801,1008926177124515936),(1802,130857454641353),(1807,127558718455984),(1808,454892702778335252),(1813,234199826416320516),(1819,1022421581635739802),(1820,3726625148993387438100),(1821,15089914069593136472110),(1834,9076870068535266394247),(1840,32038674285319895036256262),(1852,88515048620080),(1853,125351036977206),(1856,1035941177416278183),(1859,292763115857453076),(1862,454910297112125460),(1864,3837377666631099293704),(1865,3837377684775725506565),(1866,3837359658831538552840),(1870,32038674249289998237229062),(1872,14905541226988472623148),(1876,972863841108107399),(1890,7305658333200229924999),(1891,12953288758),(1903,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749552 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb2070c00f0c45 0x16ec28840218042 0x3ee2e68daa805b 0xc120afc70d0c3d) (w 0x7143f141b38b7a 0x7160d684e28373 0xc0a03dc19b00f5 0x4241e0412d825a)) (q (w 0x10e04080428213 0x3242099c6ef0265 0x1c2c24141c78722 0x77638682388393) (w 0x1e5a032c065173d 0x19a455c41df8c6e 0x81e0d6837883eb 0x12062c19d0189))) (q (q (w 0xb6c008400583a6 0x8ae16e801083a7 0x420f2c1e50021 0x192400842398cb2) (w 0x976327801084b3 0x4213ac6530021 0xb4c008428185ce 0xa261688010850f)) (q (w 0x42044c0890021 0x214008408f811e 0x8261048010810b 0x42106c20d0021) (w 0x79c008420b8416 0x7ae0f5801083cf 0x4214cc33f0021 0x87410b4011848a)))) (q (q (q (w 0x7ce10e81f2842f 0xbaa0f8c21d03e1 0x87457d4245843a 0xb0663e86b0843b) (w 0x1204243815708a5 0x55e028802108f6 0xb02168c0250185 0x315c3a586c10dbe)) (q (w 0xe741f88a2f075e 0xb0406b85008583 0x210c5f482d1108e 0x5ec0ab8e13085e) (w 0x304420883907e2 0x114c01283d90492 0x8423d8481090e 0x258c028883f105a))) (q (q (w 0xbe44244051814e 0x9416a816f0cf6 0x1c84062402580a2 0x15ac047846480a3) (w 0x23c0638464814f 0x35e1b58acc8183 0x152a0abc2af042d 0x5be18982f10d96)) (q (w 0x147a0bdcc13058d 0xb5c14d421789fe 0xb46140857c858f 0x2c12169c7271b25) (w 0xb5e2f385e50b4e 0x99a16dc23b05e5 0x244a16ec22b050e 0xb9e31d83f106a2))))) (q (q (q (q (w 0x8c00f80190049 0x8e2b2813a8033 0x25a201dc03b03e1 0x79c3ef42e9808e) (w 0xbae37a86870d26 0x92178c0c714dd 0x4b208dc1210236 0x349469b41218a3a)) (q (w 0x17ec0f58b2485e7 0xb3c0f841eb84b2 0x100432b8ab2859f 0x384c2f98b7a8607) (w 0x126c0f44305917a 0x145417941e9839a 0xc9602c8d3685e7 0x1c1411d85151a4e))) (q (q (w 0x15602a83248663 0x2682192c23b1335 0x290a19bc32509f6 0x5aa018c0330062) (w 0x12f422240338bf6 0xae385802a82d7 0xcee14e88bd085d 0x266a19fc2d51019)) (q (w 0x1c9414e85c51722 0x26f41b582f4868b 0x384c4448a7910fe 0x1c9445e833b068a) (w 0x8214ec29d0d36 0x291a00bc017003a 0x225200ec67b1592 0xbd652380218712)))) (q (q (q (w 0x760da86430039 0x82612e82090169 0x184c527838b0375 0x345c1af86e105ba) (w 0x1bd433d8017148e 0x17dc24c433b8472 0x97434c8209050e 0xd162188494850f)) (q (w 0x1aa41d382450d75 0x24bc05983b2848b 0xd4602081f08167 0x130a0fbc67b03ed) (w 0x159c0e48d531786 0xde614187c886bf 0x1aea1bec695188e 0x5d21d3c4f90d0a))) (q (q (w 0x21f20bac1e70cfe 0x18521e0c73b0e7a 0x79e37a868903ce 0x1f603e80850049) (w 0x262a042c4ed125d 0xc48c43d9866e 0x14a40ad43e3922e 0xe5421043e581da)) (q (w 0xfd60bb842e87d3 0x215a200c20f123d 0x103e43d805d80ba 0x34540b280791349) (w 0x2d5400c4411801a 0x29e41c88070882f 0x220c5ed80190833 0x5de0bb869b0822)))))) (q (q (q (q (q (w 0x5dc4b580791319 0x34540b28003001a 0x1e41fa898e80f3 0x22420b40798006) (w 0x1e420041778502 0xfd66e2842080f3 0x1046110836b1536 0x19c5ed8281082d)) (q (w 0x1774228888d10d2 0x105e1f8869b031e 0x269420b83f51615 0x263c00184110322) (w 0xfd620080790006 0x217c34d8bdb02ed 0xa620bbc96b1106 0x63c001817707ea))) (q (q (w 0x1d203cc0790322 0x220a03ac0791a2a 0x1e600b891510fe 0x26020bbc20f122d) (w 0x1d64cd893700ea 0x159c0e485eb0031 0x1d438585bb16b6 0x1d400781bf0393)) (q (w 0x99c1b08d4887eb 0x29e4691869d0032 0xd8623c84850d36 0x2ac00c440186d6) (w 0x105e0db80d48823 0x7240bb806d12f5 0x4bc03a83f512d2 0x5c015836080eb)))) (q (q (q (w 0x17cc11585b28057 0x4942b18071022a 0x5c03a80c70ad6 0xdac00786d680e3) (w 0x1c6038818480eb 0x23c053840904dd 0x125c106842b04ea 0x1c434a832a822b)) (q (w 0x26a413f8a2882ef 0x92a0e4c6950e12 0xa0435e84f10c1a 0x18dc1438ac110c6) (w 0x34542ce898d07e2 0x262c4b58dcd1586 0x97434a8709001e 0x722106c17700e2))) (q (q (w 0x92e12e820b0b0a 0x246418384290df1 0x3c5618e150496 0x97434a8709002e) (w 0xd0c0bb820d00e2 0x13e400c417782ee 0x1b841be846d041b 0x92e3ae85bb1722)) (q (w 0x774016822b074d 0x82c31586e10e9e 0xb612e86950e12 0x92c007841712d5) (w 0xbfc3a841dd802e 0x77427f837d0506 0xb448c86950e12 0x9740bb824b001e))))) (q (q (q (q (w 0x62016c01700e2 0x5de34a8105061e 0x1c400b825d12b5 0x41400c402d805a) (w 0xa620eec69b067e 0x74c068402d805a 0x330a04ac19b012a 0xe5c3c140d18e12)) (q (w 0xbe01780f30692 0x2b6c11581f90179 0xe5417f85d10b92 0x1a543848dcd1586) (w 0x245c038801704ba 0x24ba016c02d041e 0xb7457c4071825e 0x170c4fd874d01a2))) (q (q (w 0x1d7412e86950e12 0xb60168298817b 0x38e2068c1ad19d1 0x1ea2079c2e701d6) (w 0xa6a0e9c5fb0c8e 0x2e22083c1071746 0x24aa105c02d1b9a 0x62115c02d1b9a)) (q (w 0x48c0cc830b02be 0x221c386872510fe 0x57e00b8bed1232 0x9fe0078c430db5) (w 0x2472141cd150455 0xb9e48a891f15d6 0x24da17fc5490031 0x2bac49643078672)))) (q (q (q (w 0x24d2185c323126a 0x3b41ab430f8492 0x1c4ab8ae70bc2 0xc8e1778edf063e) (w 0x21a444685cf0559 0x3c1c642ad92e2 0xf62195cdc5072a 0xcfe4b6899915d6)) (q (w 0xb431e86391336 0x9f613e81f08693 0x69c263864d06f1 0xbfa0d3c4ff0d2a) (w 0x2e2436886e10e56 0x16ec12587531256 0x35f401680170e16 0x69c4b542ff8c6a))) (q (q (w 0x5c31e82ff030a 0x1dc01241a7805a 0x1cfc1d4827e85ff 0xd5e035880884ff) (w 0xab44d2845d085d 0x1c9401680171722 0xb443682210b9e 0x2840318156855b)) (q (w 0xf341b582ac80c7 0xa7401641578656 0x2fd449b415782ae 0xab62e7870b186a) (w 0xab21b0c3b1126d 0xef40af415782ae 0xdb419143799232 0x18944f380188647))))))) (q (q (q (q (q (q (w 0x29e44c68323071e 0xdac4c880170442 0x1b6c195802d079a 0x55c44383790006) (w 0x9fc5f641578006 0x1b6a13fc0030db6 0xf32156c003055a 0x55c19580170802)) (q (w 0xc8e0ab8003037e 0xac5c88d5b06bd 0xae36d85bb0e4a 0xd7e00184790db5) (w 0xde62dd869508c5 0xc8c36d835f06c2 0x57a0abc1570006 0x2bac11543238a7e))) (q (q (w 0x1b4c0e4420b8416 0x5c68a894318be 0xc8a115c02d0c6a 0x18e431e82e7077a) (w 0xf32191c02d02ae 0x55c31c832b00ea 0x91c48c435f805a 0xd7a123c017001e)) (q (w 0xeac14143238646 0x5c173830b126e 0xb431c863d0c6a 0xc2e183891e8507) (w 0xa0c1afc00f0db5 0x290a141c1570646 0x1d4111853f0842 0xcac1e6863915b6)))) (q (q (q (w 0x1d6141802d02ae 0x222c43382fd00c9 0xb431c80171286 0x21b41b580750442) (w 0x55c1a4832b079a 0xdac0dc4065805a 0x24ac56d8223159a 0xcac49b82491712)) (q (w 0x194141802d02ae 0x24d4369878080eb 0x2b6c0fc80a10c56 0x18e431a832b002e) (w 0x194141802d02ae 0x28603a86950e12 0x1a5434f867d02ed 0xb431c8635061e))) (q (q (w 0x1d4050835f02ef 0x55c141831f00ca 0x63c1e8836080cb 0xcac0c28b8901ca) (w 0x55c00781a7005a 0x18c4c6407580ca 0xc7c03a824b0143 0x19400781a70506)) (q (w 0x5c0ab86350c72 0xc0af4065805a 0x387a03ac91f077a 0xc2c16588690a06) (w 0x1d431a892b1712 0x1d603282bd005a 0xb41e1831f0439 0x1a741c140e58e2a))))) (q (q (q (q (w 0x3940abc22103ba 0xfa44ab40e5802e 0xb400189a517da 0x5c072842f02bf) (w 0x69e38a821c81cb 0x263a0dcc3c3063e 0xab4001807501ca 0x88406b815681cb)) (q (w 0x24ac06bc00f131e 0x5c03a80e50452 0x72203ac065005a 0x117443340e58dea) (w 0x32ac35d807909fa 0x1a6c08280190d02 0x1a5403282bd005a 0xb403282cb00ea))) (q (q (w 0x1d434a81dd1a2a 0x71c0a5896a80f3 0x26341da835908ba 0xf8c1c6824710c6) (w 0x5c1658d1500f2 0x1a5403282bd005a 0x9fc03cc00300ea 0x1a041e582608297)) (q (w 0xe542ce801919ae 0x37340ee8463020a 0x41634a82bd0d36 0x22ec4ab83c50841) (w 0x1d4082806482af 0x198a0e3c02d0296 0xe3403187d502ae 0x1d40328017038e)))) (q (q (q (w 0xb40a5831f0006 0x18e016829d055a 0x52e32685030cdd 0x18e431e822b05cd) (w 0x3944c64157805a 0x18d400b81571232 0xe32072c02d0c72 0x2b6c0bb40a18142)) (q (w 0x2841058105072a 0x1d400780e5063e 0x19403182270c72 0x18f431c833f005a) (w 0x18e016807500c6 0xae031800f0055 0x18e40728d151349 0x3c016802b00f2))) (q (q (w 0x34540af82d48057 0xac0318017046a 0x269203ac06306f2 0x18e4114824b01ae) (w 0x18c00b80750c6a 0xb6032802d0056 0x105c4b584c70309 0x3c03282bd005a)) (q (w 0x2604015c02b00c6 0x18e0ea816e805b 0x174400c868b1109 0x2b0c64583b70b92) (w 0x1a5438480171b9a 0x276c015c02d0056 0x1962db85e6805b 0x9203ac09705a1)))))) (q (q (q (q (q (w 0x6b45aa40798206 0x3d407e88428143 0x1bd419989b481af 0x33d400c83eb1772) (w 0x160c2d88bdb0952 0xb44dd853f0bce 0x160400c40e59942 0x28406782a70156)) (q (w 0x21c404481ad0502 0x134c26f84d50bae 0xb44dd853f01ca 0x2ac5ed801881cb) (w 0x6b414080a1019e 0x134c26f88710112 0xb44c480e50bca 0x1b140bd40e5801a))) (q (q (w 0xfc41e882c303c2 0x3a841b6840307e6 0xf943ab829706d2 0x179c6508beb08ee) (w 0xd3c1dd82028207 0x9c41b989c7049a 0x4160068a431536 0x1ed466387d9142e)) (q (w 0x40c2d3800d1992 0x11dc3d587ed07ca 0x3429f8cc9198e 0x179c2d38ca117d6) (w 0x57e097893882af 0x19a404e816f930a 0x55e0ab809d8cda 0x103a0bbc39d02b9)))) (q (q (q (w 0x5ee29f8177041e 0x55c2eb85a709be 0x99c07a8158838f 0xa0404a88cd161a) (w 0x5c08e88590112 0x134c0e38095825e 0x39404e815709be 0x1fd41a98c9e813b)) (q (w 0xc4c362846a82af 0x55c1b783d304d6 0x179426a87f51076 0x2a6a0accca117d6) (w 0x2520e3ca430846 0x137c0ac85e509a6 0xb404e83bf0bca 0x3a7204ec0e5001a))) (q (q (w 0xaac1e78af106da 0x245c574839d07a2 0x23474a804b041e 0x169c4c1800d0572) (w 0x1044067404b8b42 0x224140808d8142 0x179c06c84d310c2 0x1c40cc8bdb0096)) (q (w 0x294586899e8097 0xa0404481ad019e 0x134c26f8861002e 0x39404e804b0bca) (w 0x2360cd808c8097 0xf441e78af10805 0x24b41078915073a 0x179c2cb8cc7025e))))) (q (q (q (q (w 0xb44bc89731282 0x147407a812c813b 0xbbc1ce82b4814b 0x33243c6820f122a) (w 0x25e44b989410a7e 0xa0404640cf805a 0x137442f80d98112 0x65c2698bdb019e)) (q (w 0x24b204ec09d0bae 0x27604e80cf825e 0x55c127836f07a5 0x39662b85e51bf2) (w 0x217c04482810141 0x39425484d90032 0x1794097892d17b6 0x2fac4b98941013a))) (q (q (w 0x12c4b4802d12f2 0x27601688948097 0x40c43e81051d8d 0x1eb423b85e707ca) (w 0x169c3fa87d90f72 0x3466487ed0b42 0x5dc53640a19942 0x175c51e85a70a7e)) (q (w 0x12c04e853f0142 0x19a40b780ba8143 0x27429f80a10cda 0x56451e40a18096) (w 0x3404e80a1077e 0x12c442804b005a 0x62025c04b1106 0x2d5404680a189e2)))) (q (q (q (w 0x2245ed81038502 0x63c0c88871020b 0x55e0168785005a 0x108415185991535) (w 0x2ba41ce804f0e96 0x315c1778d8b0936 0x5bc107805c82df 0xb429f85d9077e)) (q (w 0x6440bd41778322 0x19a44c280ba82f7 0x141c0bd41c98cda 0x55c29f81c902ee) (w 0x9c41b941778096 0x1f6c1f28a9b1486 0xe8c151874a82f7 0x7860bb8a1683bb))) (q (q (w 0x37fc00986a51671 0x3bc2948449083e 0x2c140ee81c701da 0xefc0f0825102f6) (w 0xb429f85dd0bb2 0x5dc0258157001a 0xfc429387d08027 0x3be177815b07da)) (q (w 0x99c04d81e50521 0x2bc05880250e7a 0x3bc23b848d0032 0x53c00b82dd038e) (w 0x15bc0c3818b02a2 0x1d041d183a1024a 0x176c2d0815d072a 0x340c7853f0b3a)))))))) (q (q (q (q (q (q (q (w 0x25204dc507032e 0x26c2ef84d309be 0x4c0af8a1702ae 0x217a009c1770096) (w 0x2560c78191020a 0x1e2c29880310ebd 0x341dd82b50842 0x33a018c19705de)) (q (w 0x4e0258013012a 0x176412881dd038d 0x6440828860812b 0x4c0258071031e) (w 0x1d0c320874a8027 0x26e0098a6c80e3 0xe740b785d90061 0xb429f8895111e))) (q (q (w 0x28f404d80130096 0x4e00988850026 0x2f6c10482eb0031 0x12e38782430bf6) (w 0x5c31a8bbf123e 0x1f7a04dc013041e 0x1bd433d80af83ce 0x5c00e890e8163)) (q (w 0x26e04d8a6c819f 0xb44da804b1779 0x12e00b80130c6a 0xa7c1e885d900e1) (w 0x9c41b68e9d15e2 0xc4210849b1536 0x7241ce8ae90776 0x12e04d853f0096)))) (q (q (q (w 0x1c3c10480170161 0x18d413989370bf6 0x12e09780130096 0x7a421c409d813a) (w 0x21f2058c0b7111a 0x82400b86f516b2 0x4bc13940b78bf6 0x274058888d016e)) (q (w 0x12c446870f0a7e 0x2ba025c0130136 0x5c2fd89e30dea 0x260438785fb0412) (w 0x25a45e08637110a 0x4e00986350096 0x12e17681ab1651 0x162c25882a11499))) (q (q (w 0xc441b6836f089e 0x137c5608ca1017e 0xac443683df00de 0x6204dc1910596) (w 0x60c2e6816307de 0xe441dc80a90916 0x2f6c0cd81350e7a 0x1734357409d802e)) (q (w 0x4d427880ab1026 0x35a058c0170336 0x25c27e80d101e2 0x2c45ed809d0032) (w 0x14fc05d809b10e2 0x345d0802d124e 0x17205bc02d0026 0x17629f80bb0136))))) (q (q (q (q (w 0x247c067845d1cf5 0x176009800d00ba 0x169c2ec83351609 0x136c2ed835a817f) (w 0xec1d240cf8b42 0x5cc3708771051e 0x113a01dc6f50e76 0x1862077c44906ae)) (q (w 0x25c27e80d101e2 0x2c404e8bdb0032 0x3c600b8869012f 0x219c526871b0a8d) (w 0x20ec71c8e8708d6 0x165458287f507ca 0x5ca09ac0170b2e 0x9943b8873d0c32))) (q (q (w 0x17ec32182f91662 0x55e00b86810dea 0x7541f884271a71 0x12a400c815710ce) (w 0x56462b85dd026a 0x174078811d017e 0x14fc05d809b17b6 0x4d605b8013001a)) (q (w 0x57612181570031 0x4d40ae84d110cd 0x26c078811d17b6 0x4c29f80bb001a) (w 0x6ec17c409b80ba 0x10e433d86f502ae 0x642068618826b 0x5c0588bdb031a)))) (q (q (q (w 0x202408c80de82af 0x293414f86c50036 0x1c423584c506d2 0x32543f5814d1d0e) (w 0x1e743c983e51076 0x165458287f50f86 0x5642ee8c570b2e 0x1ad206fc0bb017e)) (q (w 0x1e6c3b18119029a 0xfcc292806b0ed6 0x112422787c50f82 0x3a1c03884b30d1e) (w 0x37448440718176 0x107c362839f078e 0xf9422484890c22 0x177406f80710a52))) (q (q (w 0x165c05f815918ae 0x10a038c0bb0b2a 0x14c1f3822f039a 0xfac4048443008a) (w 0x156409885090a56 0x168406780ef0836 0x5c09587130b3a 0x8cc0e78c9e8087)) (q (w 0x101400d806b03fa 0x315c3fa87f9192a 0x111c0e78232808b 0x2a2c5f48b130792) (w 0x177c26d80450e3a 0x65c283804302b2 0x4c006809b00e2 0x17405b853f0176)))))) (q (q (q (q (q (w 0x11619c88588087 0x24204dc1cf06e5 0x13411780b9039e 0x1bc227842500a6) (w 0x1140ab80f0809b 0x17641b483f3009a 0x1fac582877d0bae 0x2ec2ca85970f86)) (q (w 0x26c18b40458a7e 0x73c60c404d862a 0x14c454822f0462 0x14a467f806b089a) (w 0x11ac362871f009a 0x1f6c3e7883b008a 0x14fc05d8b050fea 0xc1a022c5970b2a))) (q (q (w 0x9e4489404d826a 0x16541f88e3906ca 0x1360268e7a80a7 0x13542f2818f00a6) (w 0x4c00680450b4e 0x17405b853f0176 0x66402640458086 0x114268804300ba)) (q (w 0x5c04b40438026 0x179426c80e4808b 0x11442f404d8322 0xce449680bf009a) (w 0xb44bc800d0b2a 0x179c26e8476809b 0x16842d38191066a 0x11442f81910bc6)))) (q (q (q (w 0x1340168979001a 0x2ec0218915103a 0x21f2021c0130a7e 0x21ec038804d8672) (w 0x4c006802d112a 0x56a02ec0430a7e 0x12345898477019e 0x7c420986c304d2)) (q (w 0x1045f485310a56 0x223417c843907d6 0x34445867b0dea 0x13440cb853f0176) (w 0xb402188950a0e 0x21ea02ec01300ba 0x220c021805d009a 0x4c0dc80438086))) (q (q (w 0xeec56287d0809b 0x25438f83a1095e 0x165476f82ef038e 0x26b202ec9d70b2e) (w 0x24fc22e8021148e 0xe2406283f68043 0x1c600b8199043a 0x73c3b681ff1399)) (q (w 0x165c2ca89c7160a 0x1ac06e87a28123 0x135467a84510326 0x108429488a90122) (w 0x3b7c029805d01da 0x59411f893880a7 0x14fc026802100a6 0x10c009800d005a))))) (q (q (q (q (w 0x26b417a893e8043 0xd3a026c4d1005a 0x2a6c0e3852d03fe 0x10841ca80708123) (w 0xc7c29f87150122 0x1c602689d70a0e 0x6d41c4839515d9 0x19a40b289390e8a)) (q (w 0x6e402680710cda 0x5c02180130042 0x255c1fe852e8043 0x335c21083af0806) (w 0x275c76f839d017e 0x255c02e404d8b2e 0x19ec46e896e80bb 0x1742948d8f0cee))) (q (q (w 0x3429f804d125a 0x136016897912e6 0xe7466b83bb1245 0x5440be405d93ae) (w 0x2f6c00580a30032 0x1c600b819d0712 0x1744968395024a 0x25e4026819712e6)) (q (w 0x1360068edf005a 0x255c0e6843912dd 0x13421089711486 0x4c021853f0042) (w 0x223421c888a8043 0x2fc24d82c1039a 0x223c2ca800d0a7e 0x14fc44a888f00a6)))) (q (q (q (w 0x4c021800d005a 0x72402e404d8042 0x21f400e888c80a7 0x14c268888b002e) (w 0x13444a8edf032e 0x10c006802d0a7e 0x8444180210026 0x22a402288608043)) (q (w 0x278c37a83a507d6 0x38841b581cd12fe 0x4c4b48315062e 0x3a5403240438042) (w 0x64403784df095e 0xb44c4804510c2 0x10c362804d9306 0x4c006802112d2))) (q (q (w 0x1d0456088608087 0xb44c4804d008a 0x84009800d12d2 0x2746748018809b) (w 0x21b4430819b0162 0x840098bdb009a 0xc5a021c04301d6 0x24ba026c315069a)) (q (w 0x8448b80430766 0x14e0cd81028087 0xd8a02ec2c91b59 0xb5a032c39d0b4e) (w 0x4f471d8a4d09aa 0x21ba037ca9b06de 0x34c03e8103101e 0x2ba03ec199022e))))))) (q (q (q (q (q (q (w 0x5c12e867b0bf6 0x8045ed807c8123 0xbbc194839d0a7e 0x1945828793073a) (w 0x1744b089b700de 0x126a032c5950b2e 0x14fc0328d510622 0x644082886e80cb)) (q (w 0x163c2a7406f831e 0x32dc01e851b02e2 0x32d40608cdd11a2 0x31c387842b022a) (w 0x35441b589b3011e 0x1bc0328a7b12ee 0xf602e85230a7e 0x1a6c5ed841912a5))) (q (q (w 0x174492803d137e 0x1b942dc403d802e 0xf6107803c80cb 0x134c26f80d910dd) (w 0xf46e3898680fb 0xb246fd8718812b 0x1c1401e87910a7e 0x1a84012403d812a)) (q (w 0x224a04ac51501ee 0x173c099403d807a 0x17401e4097802e 0x176080888c807b) (w 0x26ca04dc1011115 0x36243b08b7f012a 0x14fc3c889870a2a 0x21bc022821c813b)))) (q (q (q (w 0x2be1e1863b1152 0xec020839103e1 0x16ac21c867b05f2 0x25dc0cc80af1356) (w 0x92020c0eb0a46 0x494057c1290bde 0x10444b856b0332 0x224c01e80eb0a52)) (q (w 0xfac5914041813a 0x10e433d82f9039a 0x25dc71c89ab0b56 0x106020809d007a) (w 0x32dc50c86271969 0x225c2b58bdb024a 0x5c4d988930082 0x18d412b88ec8083))) (q (q (w 0x2763fd8afd01d6 0x18d410388a910d1 0x6640928daf0922 0x3ac294856d023e) (w 0x22342b489710e0a 0x1d92058c0170476 0x345c3708a4f06a2 0x38e44d288ed0cf6)) (q (w 0x22345ae82550162 0x15a44b8809d07f2 0x10411d803d0dde 0xd44309403d802e) (w 0x19ec68b86e1149e 0x266a020c6ef0caa 0x13e4171409d8386 0x15b401182df0032))))) (q (q (q (q (w 0x3a2011c03d064a 0x83428d859f0db2 0x125409285ed16be 0x2c60d885670b7a) (w 0x6203ac08900e9 0x16f42f584690276 0x8c4d080b78ace 0x1c841fb4023807a)) (q (w 0xf600b8387033a 0x156205cc2890701 0x14401e40bf82d6 0x224c00b83870712) (w 0x8c16d8023127a 0xf632280188047 0x1c82028c01704cd 0x5c39e40c1802e))) (q (q (w 0x33e00b8382818f 0x1f72069c017085d 0x5c3ef40d9802e 0x39600b821a81bf) (w 0x1942074c017046d 0x5c3c340ed802e 0x3c600b8ad681df 0x267a081c01716b1)) (q (w 0x5c0664105802e 0x45e00b8b36819b 0x189a08cc0170319 0x5c304411f802e) (w 0x4ce00b87548263 0x1d220a6c0170369 0x5c0514157802e 0x39e00b80e68147)))) (q (q (q (w 0x3120acc01702cd 0x5c30c40c5802e 0x57600b8a1e82b7 0x720afc01713cd) (w 0x5c1e0401d802e 0x5e00b80bc82c7 0x25629b8b7f0129 0x25205ec12f1279)) (q (w 0x22ec4d540958a2a 0x1c3c28a8a1a82cb 0x155c04382ce82cf 0x32d20b5c6570606) (w 0x191450c8cb7023e 0x225c387856b024a 0x1b8c05f416f9366 0x2e2c5fb89530db2))) (q (q (w 0x2c5ed814d0cf6 0x1f42f340bf8712 0x224c011806f17b6 0x1be4d0897713be) (w 0x26ac643880710dd 0x2c5ed80bf12a6 0x261c09289b31126 0x26844bb88931b8e)) (q (w 0x126c4df407d80de 0x10e468a8925039a 0x26cc29f89ab026a 0x261c03e893d0332) (w 0x13ba03ec8931b8e 0x1f44bb806f0046 0x1be4498dc7130e 0x5bc03780b11125)))))) (q (q (q (q (q (w 0x18bc064824480df 0x4fc2998739094a 0xd1c11d86811a12 0x7c37985370202) (w 0xbcc19883670132 0x1c1411d85151a6e 0x153409282cd0ada 0x26942688980803f)) (q (w 0x195431a823b12e2 0x15b46d7801f059a 0x8c0378569012e 0x8e07889f0803f) (w 0x1be55684c9118d 0x190c35b86990205 0x26cc0b2814d0cf6 0x3c3c880bd05f6))) (q (q (w 0x1f649e801f132a 0xc4a04bc50b0209 0xbbc0888251000a 0x40c06083748133) (w 0xdac3c880b1870e 0x26540d1800f00fa 0x112203ec93d003e 0x80c3dd88290c7e)) (q (w 0x26cc316841b15d2 0xfac20a85ff0472 0x24c26985170a76 0x2c3402983db055e) (w 0x25c12f82930172 0xa0408280750112 0xc7c2d28ac110de 0x44c087800f0f22)))) (q (q (q (w 0x6643c481010c3a 0x26542ea89771126 0x26fc03e83c3003e 0x1f418f83c3043a) (w 0x1d4066889280eb 0x1e203ac01f0f12 0x854762407981ee 0x1bc65885428113)) (q (w 0x204590406f8836 0x2494108886e8103 0x16944bb8ac100ea 0x7c4ca89bf00fa) (w 0x25e007898680fb 0x1f603e801f0f11 0x26ca05cc3b905b1 0x25d40a4407d80fa))) (q (q (w 0x261c4f68b450202 0x3c0cc8123087e 0x249400f89951126 0x2a3a03ac07d00ea) (w 0x3604028895306ba 0x4cc06c830d0dba 0x1c94291879113e2 0x33ac10282e519d6)) (q (w 0x265403a800f130e 0x2a45a64075803e 0x1d451989a080fb 0x1d600f8995012e) (w 0x55a05ec1890bc5 0x33ac18c87010de6 0x1ce41c88040817f 0x1d2020c67b00ea))))) (q (q (q (q (w 0xb6c03a40c9859a 0x14d43818cfa81b3 0x1040cc81490a7a 0x1874087888d00ba) (w 0x32421f833d123e 0x1d411d857701b2 0x26d2020c0750612 0x10602080750476)) (q (w 0x10411d80bf1301 0x334446404180ea 0x10403a823b12e2 0x10418480748083) (w 0x7e00f86cf001e 0x2212020c3bb1d39 0x262202ec01f0042 0x221a03ac01f0042))) (q (q (w 0x1c3c40040bf808e 0x14fc023817e8193 0x3c63618e8c81b3 0x7c4be801312f5) (w 0x26d4016898e81ef 0x268c01089968207 0x44600f802b1312 0x44e00f80211301)) (q (w 0x24c2099c021122d 0x268a09fc93f005a 0x26ea0a6c98b005a 0x17f20abc991005a) (w 0x22320b2c36f0426 0x2cc4be409d813a 0xe740208ae882df 0x26b4016898c8083)))) (q (q (q (w 0x2934663882082e3 0x167464441778806 0xe7457484bf03f2 0x5f60748c4c82f7) (w 0x25a20c1c1cd0871 0x26420c3c96b001e 0xac0bf40e181c2 0x24b40ed896c8313)) (q (w 0x3c02380b28317 0x63e174896a831b 0x64e44a802d110d 0x620cbc02b1311) (w 0x11a4063813b14f2 0x25ac31b898c8277 0x6760df83d88337 0xc1428d81b3185d))) (q (q (w 0x674215821714de 0x10fc504808f0c6a 0x17d415e8e788357 0xd1400c84f90716) (w 0x36c1398469073a 0x83c5df86350ace 0x6ac0cd802d177a 0x7c0d58321003e)) (q (w 0x4540ce419b813a 0x9420582ba8357 0x145402886a100f2 0x159c37d81eb02ea) (w 0x1c3c2fd82090486 0x376456641758676 0x10e402881cd0e52 0x82437a867b03ce))))))))) (q (q (q (q (q (q (q (q (w 0x67438781751236 0x83c31a85fb0356 0x2dc4c7419b8336 0x85a0cdc19b1336) (w 0x7620d5c25d011e 0x6453c838b06d6 0x17d41b58aa08363 0x6427c8a790716)) (q (w 0x9742b38469068a 0x6e606d890e836b 0x2bdc143813b10f9 0x59c05980db126a) (w 0x6d40d5870f0ace 0x2ce04e819d0336 0x14c297827b10c9 0xeec4ce842117b6))) (q (q (w 0x37dc0f180670926 0x25b407b83f1089a 0x222420d842b1b8e 0x53412e839d02f6) (w 0x266c107891b0336 0x2cc4cc85af003e 0x4540ba4053833a 0x276029819d013a)) (q (w 0x242059c20f1231 0x22240fc86f5016a 0x5342fd825915d2 0x266c387820f1236) (w 0x7c04e805307b2 0xdc4029c09d0b5e 0x5c06c40918e7e 0x7c02983370122)))) (q (q (q (w 0x24629f83e0802f 0x72a04ec047003d 0x14c29f801f002e 0x29c203826e802f) (w 0x9d4047842b04da 0x6841a540a78166 0x154c2ce8ac110ae 0x1e41078915024a)) (q (w 0x1c3c2b085150d42 0x7c1e187150166 0x7c0488017014e 0x60c1894091841e) (w 0x27c44cb40a785de 0x2ce1b581931b8e 0x27437d8091014e 0x2401740a7803e))) (q (q (w 0xbbc2f08313062a 0x7c291809102ae 0x29c0b886f70166 0xc52004c01f013a) (w 0x412017c3130516 0x7c05f88630202 0x158428a8716814f 0x1d2c0c8859d014e)) (q (w 0xa4c14a829f07a2 0x724017836d0082 0x43c0b28aa90776 0xbbc291801713a6) (w 0xbe0048091073a 0xe74017825d0cf1 0x2604880170012 0xbe37b85610129))))) (q (q (q (q (w 0x4bc04e80091262 0x38c078898c8013 0x4f40e680410872 0xeec07b82630936) (w 0x5fc1ce81650cf2 0x9740c380e10686 0x2400b85d50056 0xa7c3104091803e)) (q (w 0x4f40088041057a 0x126c2108031039a 0x2aa433c81f912f6 0xd0c0bf839d02ca) (w 0x244047827501c2 0xbbc004802b002e 0x146c6ed4011803e 0x33745378ce50272))) (q (q (w 0x10ac08a856b011e 0x24008801304ea 0x46097801f002e 0x24008820f09cd) (w 0x4942c4803c8063 0x246537803d8ad6 0x15ac04782750856 0x4401880c90026)) (q (w 0x2600f80170012 0x8a008c01f0396 0x72c00f40178dee 0x246e3888c8047) (w 0x34ac0ee40318022 0xf7410c804102b6 0x6642c48bdb027a 0x43c4c0888d0842)))) (q (q (q (w 0x1c541ce81650c3a 0x72401880130ad6 0x7c008853f0012 0x3d40ae82f08083) (w 0x2f6c1ee85ef024e 0x21ec09281990b12 0x23c2b587150082 0x7c01880110026)) (q (w 0x35c21682f08083 0x16245ed83dd0032 0x1040c981250332 0x15ac016853f0e2a) (w 0xc40088013011e 0x2449b4013803e 0x4429f80530026 0x4605b891a8013))) (q (q (w 0x26107812f0011 0x4e48b85a9125d 0xc600f81a70011 0x124425a817900c1) (w 0x14541798d37164e 0x117a020c7130256 0x3ac710809b0df6 0x24740804b0082)) (q (w 0x4ac28a83671a6e 0x564593859d0e26 0x2d1408486ac8083 0x1e4533404b863e) (w 0x1454020866b00a7 0xdbc0bb40418062 0x4a4090813080c3 0x4ac18f81990bde)))))) (q (q (q (q (q (w 0x1fd426c884c80f3 0x331c4428beb0bca 0x148403c8241056e 0xc7c05d812b001a) (w 0xf424680090a7e 0x31c39d40958e26 0x8f436a86eb026e 0x1fc04dcc7306ee)) (q (w 0x3d407e815b02ba 0x2ce389803d0256 0x1040188095111a 0x11841208df0816b) (w 0x2cc086803f0106 0x47c2ce803d012a 0x225c21583010bf2 0xc40958713016a))) (q (q (w 0x1e443e403f8082 0x1bac09b81628107 0x31cc1bb823d0daa 0x3f40ad815d00fe) (w 0x1c4c01e812b01ea 0xc401f808310fa 0x10e021805c807f 0xc418f8041007e)) (q (w 0x1e4444403f803e 0x5040ae809a8083 0x4ac07a80fd08b6 0x1044448713007a) (w 0x12a020c03f0062 0x191428a805506ce 0x5a41e6404b8e26 0x3614039809f0302)))) (q (q (q (w 0x155416586eb02fa 0x16402b801910ca 0x5407d8ea90b22 0x52438986450012) (w 0x67a00ac12b0332 0x1bc401b89990c86 0x1554096841b0262 0x191418f801f06ce)) (q (w 0x6640a480670e26 0x94c4cc40558256 0xe401a803701e6 0x1b54373851d0262) (w 0x25f400a899b00aa 0xc7c0cc81490096 0x24cc00480310256 0x5601f804112da))) (q (q (w 0xd600482bf0159 0x5601f80151111 0x3b201bc6a11335 0xdc37186eb026e) (w 0x116c4be8e391332 0x222400480eb0202 0xfc020896d002a 0x12c08840158062)) (q (w 0x4ac0cc80790292 0x64c01880150a7e 0xde00a801f0a7e 0x21c416581910d91) (w 0xddc11e807b0daa 0x57400c814118e6 0x3d407e80fb00ea 0xb400480d70202))))) (q (q (q (q (w 0x1c4c0958645003e 0x4fc4d180370326 0x7c016853f002a 0xc7c02140158062) (w 0x542b0856b0062 0x35a40774037803e 0x1a240d9801901d2 0x4ac004803b0d0e)) (q (w 0x38e44cc836b17b6 0x219201cc00912fa 0x106165803f808a 0x2401c804387a6) (w 0x12e09a899a808b 0xf3400d83950735 0xbb43d081950596 0xd418a894b0f7a))) (q (q (w 0x4f474380450072 0xc7c05d812b001a 0x7c004853f0222 0xf7c01f401b8332) (w 0x24cc00480310622 0x5401b853f1412 0xfe02180088073 0xb2c555804b1331)) (q (w 0x3743d0806b032a 0x2400687c10f7a 0x25f429f831f0176 0x1041e640438332) (w 0x2401a80430732 0xd629f8111007e 0x8b417681f902f9 0x9a40e782c50626)))) (q (q (q (w 0xc400d8039006a 0x24cc004856b0ac2 0x5429f80371412 0x5401b88890286) (w 0x2d7c10685ec802b 0x167c2de84950ace 0x4942b380310e26 0x96a00ac015034a)) (q (w 0x7c02c807f00ae 0x225c012401b8012 0x6c6e54035810e 0x5ac495401b8c6a) (w 0x29ba01bc009003e 0x6c01b80350856 0x18d400f802d007a 0x294441401b8e26))) (q (q (w 0x1bd421c833318ce 0x18d44a185fb04ca 0x7c004863d1712 0x90c3228019006b) (w 0x5400d8b891286 0x4ac389801f0012 0x2f6c441401b8062 0x250c12180350032)) (q (w 0xc400d856b1712 0x7c00480150c7a 0x16743738bb0802b 0x7e408785f91046) (w 0x10ac3878adb13a6 0x2f6c00580188037 0xd64468589002a 0x5c44eb804d0035))))))) (q (q (q (q (q (q (w 0x14fc00482ef12ae 0x17e42ce83bf0786 0x524075801f005a 0x29bc32380150346) (w 0x225c0928823023e 0x1c3c01e842b0ad6 0x6c6b5887a8037 0xddc36a811f047a)) (q (w 0x225c2158823007a 0x4942b580350e1e 0x6e00a8339002a 0x68c29b89590161) (w 0xb600a85150dee 0xb406d81131335 0x44a016c01b002a 0x159c2b0899b0036))) (q (q (w 0x4cc00f402d805a 0x371c43d40358036 0xf0c0dc891b006a 0x14a016c015005a) (w 0x158401685150d42 0x54005805c806f 0x18ca01cc0370036 0x2b6c34181f91ae2)) (q (w 0xe5406084310d2e 0x22145ed80710032 0x494016870f0072 0x7c00d8021002a) (w 0x744cc4021806e 0xf0c0c5845d01b6 0x7c004801b002a 0x840b78021005a)))) (q (q (q (w 0x8600a83c3006e 0x6e448d802f0069 0x8401680150786 0x250a010c0150672) (w 0x6c00a8b89003a 0x5600f80090042 0xeb400f401b8046 0x1cc42a04021802a)) (q (w 0x5400f804710c6 0x2b343328a428047 0x16941288965000a 0x7c00a80e108ea) (w 0x1600489d705de 0xf0c0028117110d 0x87a016c0150a46 0x541f0802d008e))) (q (q (w 0xb601883c3003e 0xc40168b5707b1 0x60c0c2402d802a 0x7c015817f0936) (w 0x72a017c01512f6 0x7c0178343003a 0x38dc56c401d802a 0x5441c9896b193a)) (q (w 0x314051845d05a6 0xd0c1ca81af0016 0x126c1b5842106b2 0xaa40ea88bb12ae) (w 0x244bd801d0036 0x7c015817f07c6 0x2ad2005c02d002a 0x1d2c1d787b10966))))) (q (q (q (q (w 0x16940b2839d04a2 0x275c0058003000a 0xf8c015800902fe 0x7c00a802d07b2) (w 0x2e00a819c800b 0x142ea818506e2 0x5400f802d0056 0x218c2a080b8800b)) (q (w 0x241b580c70562 0x664091801507b2 0x845a28a470037 0x19ec39f80051b1e) (w 0x24c2010c01512f6 0x84443402d8672 0x8c05c4021802a 0x25ac1ef8863014e))) (q (q (w 0x2d140cc80cd0036 0x2439f80050246 0xb400f8015017e 0xaa40ea8015000a) (w 0x25ec00f80090042 0x5c4434021802a 0x25ec0028021132e 0x32c1544017802a)) (q (w 0x8e2ea800a8043 0x334c0304017802e 0xac45f5847306da 0xf64004800d0322) (w 0x11bc06f402d802a 0xac00a808b0172 0x48c33d86f5003e 0x3a403e402f8332)))) (q (q (q (w 0x48c1c880c70036 0x6a4523801b8332 0x6240158991005a 0xc600f80150a46) (w 0x11bc02880e913d1 0x48c00a808b0172 0x3ac08c8184806b 0x6c01a81871c72)) (q (w 0xc40d4811d0552 0x1419c8085005a 0x2401581891322 0x5c2918359003e) (w 0x27400bc023002a 0x20f43488ddc8037 0x11cc23e8335017a 0xd6401781a90322))) (q (q (w 0xf6400485a5000a 0x344c1802b1312 0x5c001801b002a 0x58451a400d803e) (w 0x3b1402d8bab072a 0x11640a0874701ce 0x1cec01d871b0e52 0x6c01589890012)) (q (w 0x48c00f80170006 0x19ec37a8199000a 0x1dc0a783fa8047 0x3a405480b9146a) (w 0x5c00a8391018e 0x48c00f801b0056 0x7140118199000a 0x15fc0378ac10352)))))) (q (q (q (q (q (w 0x169438a800d030e 0xd640cc80050246 0x54015898907b2 0x7c00b80030036) (w 0x11cc0348e60801b 0xb2c0c8823315ce 0xdac1b780350352 0x169462b8005063e)) (q (w 0x26241ec83590332 0x75400d89830056 0xc00a818f0012 0x2b2a011c01f002e) (w 0x8c4898063091e 0x541ec85a50012 0xc00d802b1312 0x222011c017003e))) (q (q (w 0x61408c845900ee 0x5c001801b002a 0x6a40028123003e 0x8c21f8ac100de) (w 0xd640cc800d12fe 0x541ec85a50246 0x6c0158989000a 0x3600f80170006)) (q (w 0xac00a83710309 0x175400f80170036 0xce4042400d801a 0x6c0068015000a) (w 0x840c74005803e 0x1431c863d002a 0x362918009003e 0x9a43eb4017803a)))) (q (q (q (w 0xe7420481f10132 0xcc21c825102aa 0x275c00b85a50cf2 0x140e580e10c6a) (w 0x5400681890012 0x9f43f44017803e 0x5c1ec88af0872 0x7c00a81cb07c2)) (q (w 0x18f40c340178012 0x7c0068009000a 0x5c154401b802a 0x7c00480050c72) (w 0x221a00bc01b002a 0xce41a1897b0062 0x5400685d5002e 0x114c1428a52803b))) (q (q (w 0x10e456c840903e2 0x18e400789e30066 0x1c4400681d30dea 0x72c00d80170bf6) (w 0x1400f8009002a 0x5c00e800a802f 0x1431c800d0faa 0x1600f8009002a)) (q (w 0x142f440098532 0x3600284f68017 0x1442ce82af03d9 0x1ca41708a2f0efe) (w 0x277439d871b0e4e 0x421c82b30636 0x218c0e586430bf6 0xf8418e839d0eb2))))) (q (q (q (q (w 0xeb4061867b033a 0x11c14c85230492 0x265a00ac005001a 0x3402380151a2a) (w 0x141bd8d90802b 0x1a6472a8c66802f 0x37c0cc80f90db2 0x224c002801706f6)) (q (w 0x17ec000843905f2 0xc7433d89b30c86 0x14061401b800a 0x54005801a803b) (w 0x141a088a2802b 0x7e00281c08037 0x3fc0cc8385015d 0x8600281250ad6))) (q (q (w 0x1a3418d8ba51309 0xa6a011c1f70872 0x223407f837b00ca 0x1433d831d000a) (w 0x3440508b0c805b 0xdec07f81a1020a 0x9403b802f800a 0x294c1c2802d03de)) (q (w 0xc74434888d06f6 0x8c00287590cf6 0x1400a867b063a 0xc6c65180508047) (w 0x7dc21c80010d32 0x1433d8015063a 0x940118102804b 0x26ca011c025123e)))) (q (q (q (w 0x8e0048023004a 0x72c2ce8bc70ee5 0x2ac04989dd04ee 0x294c64e808d09d6) (w 0x265c48c831d094e 0x33c33d80150056 0x6840458503161a 0x218c1ce8359000a)) (q (w 0xac4cb89190eb2 0x265400a83c30012 0x1dc40b9402d8046 0x3fc33d837b05f2) (w 0x684016898f110e 0xac4cb875910c6 0xc7401189951232 0x8e0028009002a))) (q (q (w 0x24da016c0051491 0x960028249004a 0x9400282491261 0x19e43f840238046) (w 0x1fc43218025873a 0x14fc0c4853f07c2 0x25a018c023002a 0xc60188023002a)) (q (w 0x54124800f125d 0x8e0188023000a 0xc600280151545 0x61a011c00b0045) (w 0x7dc1aa81bf00da 0x5400d80510d32 0x261c4c080050002 0x8c00a897d0062)))))))) (q (q (q (q (q (q (w 0x6e00282d48003 0xdea018c0050639 0x1451b4033800a 0xde002837e806b) (w 0x33a01cc0051489 0x141c2403b800a 0xfe002838e807b 0xf5a020c00501a5)) (q (w 0x145f94043800a 0x12e00282a4808b 0x38aa026c0050215 0x140724051800a) (w 0x15600280fe80a7 0xa202bc0050491 0x140fb4029800a 0x16e00282c680b3))) (q (q (w 0xbfa002c005020d 0x17602a8149038a 0x2e92030c125007a 0x1a3434c87450076) (w 0x54018867b00b2 0x2684499814d073a 0xf6419b823b00ae 0x6da018c0231336)) (q (w 0x4018800f016e 0x1c742c187468003 0x401180108063 0x6000801509ce) (w 0x2682008c197130d 0xac4cb4015829a 0x740004023932a 0xee56c80188003)))) (q (q (q (w 0xcc5ed80d1065d 0x4c6438885006a 0x4e00680091302 0x221a02cc147005d) (w 0x4e009897b009a 0x10e00080330085 0x4c4be800d1315 0x7d421e4013803a)) (q (w 0x10d43a34045808a 0xa2026c01b0bb2 0x2c2c28783af0bb6 0x2bc4022406395a2) (w 0xf3c1558ca119ea 0xfc41ce8a8b07a2 0xf402a80ae80cb 0x2232034c56b024a))) (q (q (w 0x474034884d0296 0xcc02f817280d7 0x474445886700aa 0x16402e405f8002) (w 0x1ac08e812510be 0xa202ccbdb007a 0x744610850f0926 0x77c5688b0b0a0e)) (q (w 0xfc4032804d028a 0xe74545803300b2 0x17f2014c75900be 0x2e54228836b044a) (w 0xe742ec85dd009a 0x220c1f8806500c6 0xe74035805f0052 0x4c0e480070eb2))))) (q (q (q (q (w 0x22a420740298012 0x6640348b15122a 0x24014800110f6 0x52c43340298026) (w 0x18e44a1892b0eb2 0x13600080290012 0x10ac2b5808f0121 0x247c5df86390e1e)) (q (w 0xa431a804d123a 0xa3403440298002 0x1fbc1b4404d9112 0x16b422a88170926) (w 0x10d45178985096e 0x6c1f8839d0062 0xc9c02480508063 0x51436581d71b16))) (q (q (w 0xcc018852b0a62 0xe741f886391112 0x25b40008999133a 0xa448d8009009a) (w 0x1f2a003c013000e 0x2f6c01740298b2e 0x21bc01e8081005f 0x2444989250eb2)) (q (w 0xba003c0071342 0x216402e802f828e 0xf44968af71152 0x18e40cc81250042) (w 0x24f44998935005a 0x21f400080070026 0x114a003c01d000e 0x1dcc0b680d102a6)))) (q (q (q (w 0x1444c78e8d12d6 0x1b0402781f91d26 0x1d1c1d78abb172a 0x6844c68639073a) (w 0x148c004875910c6 0x2654009898b1262 0x4019800700aa 0xaac0148044805b)) (q (w 0x26444a483cf08e6 0x263431c839d1516 0x2c3408240298002 0x12c62040318a06) (w 0xcb401382f703fe 0xe74087811b1b16 0x6840458030804f 0xfc40de403180aa))) (q (q (w 0xc42bf896b0292 0xa42ec85db004e 0x263431c802d0b4e 0x243ac88630342) (w 0x4c4c589310a46 0x1c02a8991132a 0x7c00388870002 0x1e0058057000e)) (q (w 0x7ca009c6dd0a6d 0xffc01d401f8d06 0xdc29a86e70a2e 0x4e2ba89b30026) (w 0x5c02d8005003d 0xcc02186e30dd6 0x4c44981990002 0x11c00780390036)))))) (q (q (q (w 0x3a42002c009000e 0x10740a487b100ce 0x19342a1857f030e 0x38441d781fb021e) (w 0x945ca8abb0396 0x740cc83e1073a 0x14fc3ea8c570c72 0x1449789870012)) (q (w 0x400385a5001e 0x140078359006a 0x15c00580070a7e 0x1419b8006800b) (w 0x17540ce80b7000b 0xf540d84007800a 0x72c0c3864d0af2 0x11c007853f01aa))) (q (w 0xf82009c001000a 0x1c29f8013003a 0x1c0c680048027 0x28cc3c440138026) (w 0x4c003853f000a 0x58016 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,229),(1,66527433515093),(2,127),(4,40),(5,249),(6,1761493),(7,712789),(8,136353669955668),(10,1117015861346697302),(12,14631420108),(16,14430052509),(17,1117010369560166486),(21,17114497145),(23,119311441305745),(31,2089133),(32,2089175),(41,2089182),(48,972895727750717585),(91,1843415),(175,17114456236),(201,85770363674710),(388,16711843924),(717,1144031967391498361),(1108,3837359656632179826705),(1500,9371972920119111884869),(1653,17114505421)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2749552 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (w 0x57c00c85c900a5 0x64a003cceb007e 0xc2400840138042 0x342cd4011800a) (w 0x2c4df400d800a 0x1e0038005001a 0xc009400d8022 0x2400289ad0c72)) (q (w 0x182008c001001a 0xbc4384013835a 0x26b431c8bb91152 0x34002801112f2) (w 0x21c400980010012 0x25e45dc86391152 0x400289ad0022 0xc0c98009001a))) (q (q (w 0x3400289ad0c72 0x8c00a80010012 0x26fc4d686390006 0x240028007001a) (w 0x2dc01140118002 0x26fc4d686390006 0x1c0068009000a 0x104000c0110002)) (q (w 0x1c000802b132a 0x5800d001e 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h14 h15 h28 h44 h51 h58 h59 h62 h64 h76 h79 h92 h110 h120 h126 h128 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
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
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749552 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3689,(R u1 Z3 1),(R u1 Z3 1)⟩,Z953,Z1750,Z2548⟩,⟨⟨(R u76 Z178 76),(R Z3948 u14 14),(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1105 85),(R u101 Z1894 101),(R u126 (R u120 Z2793 120) 126)⟩,⟨⟨(R u76 Z498 76),Z4041,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u121 Z1274 121),Z2055,(R u121 Z3026 121)⟩,⟨⟨(R u79 Z766 79),(R Z4117 u51 51),(R u79 Z766 79),(R u79 Z766 79)⟩,(R u126 Z1536 126),Z2276,Z3385⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3769,(R u65 Z31 65),(R u65 Z31 65)⟩,Z992,Z1774,Z2626⟩,⟨⟨(R Z296 u69 69),Z3986,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1143 21),(R u101 Z1934 101),Z2849⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4059,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,Z1352,Z2112,(R u57 Z3124 57)⟩,⟨⟨(R u79 (R u76 Z808 76) 79),Z4138,(R u79 (R u76 Z808 76) 79),(R u79 (R u76 Z808 76) 79)⟩,Z1566,Z2385,Z3470⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u92 Z1032 92),Z1819,(R (R Z2672 u51 51) u56 56)⟩,⟨⟨Z391,Z4002,Z391,Z391⟩,Z1188,(R u101 Z1987 101),(R u57 Z2923 57)⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4079,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,(R u92 (R u76 Z1434 76) 92),Z2188,Z3227⟩,⟨(R u21 (R u1 Z847 1) 21),Z1601,(R u79 Z2417 79),Z3521⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3907,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1068 85),Z1866,(R u120 Z2692 120)⟩,⟨⟨(R u65 Z437 65),Z4023,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u120 Z1223 120),(R Z2032 u56 56),(R u121 Z2939 121)⟩,⟨⟨Z702,Z4097,Z702,Z702⟩,(R u85 Z1487 85),(R u76 Z2253 76),Z3320⟩,⟨Z906,(R u37 (R u1 Z1678 1) 37),(R (R Z2457 u44 44) u176 176),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3696,(R u1 Z9 1),(R u1 Z9 1)⟩,Z969,Z1754,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u76 Z184 76),(R Z3952 u14 14),(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1109 85),(R u101 Z1901 101),(R u126 Z2797 126)⟩,⟨⟨Z503,Z4045,Z503,Z503⟩,Z1288,Z2064,(R u121 Z3036 121)⟩,⟨⟨(R u79 Z774 79),Z4123,(R u79 Z774 79),(R u79 Z774 79)⟩,(R u126 Z1542 126),(R u37 Z2285 37),Z3422⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3800,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1002,Z1797,Z2641⟩,⟨⟨(R u79 Z334 79),Z3990,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1157 85),Z1958,Z2858⟩,⟨⟨(R u76 Z547 76),Z4065,(R u76 Z547 76),(R u76 Z547 76)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2135,(R u126 (R u121 Z3138 121) 126)⟩,⟨⟨(R u79 Z812 79),Z4143,(R u79 Z812 79),(R u79 Z812 79)⟩,(R u79 Z1585 79),Z2394,Z3489⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3871,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1045 21),(R (R Z1839 u44 44) u164 164),Z2677⟩,⟨⟨Z401,Z4007,Z401,Z401⟩,Z1196,(R u101 Z1997 101),(R u57 Z2927 57)⟩,⟨⟨(R u76 Z613 76),Z4083,(R u76 Z613 76),(R u76 Z613 76)⟩,(R u92 (R u76 Z1440 76) 92),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u85 (R u65 Z873 65) 85),Z1614,(R u79 Z2424 79),Z3545⟩⟩,⟨⟨⟨Z147,(R Z3911 u51 51),Z147,Z147⟩,Z1076,Z1870,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z455,(R Z4027 u51 51),Z455,Z455⟩,(R u120 Z1228 120),(R u120 Z2043 120),(R u121 Z2943 121)⟩,⟨⟨Z718,Z4103,Z718,Z718⟩,Z1496,Z2257,Z3325⟩,⟨Z924,(R u101 (R u65 Z1704 65) 101),Z2470,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3747,(R u1 Z16 1),(R u1 Z16 1)⟩,Z980,Z1758,Z2586⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R Z3956 u14 14),(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1128,(R u37 Z1907 37),(R (R Z2827 u51 51) u56 56)⟩,⟨⟨Z528,Z4051,Z528,Z528⟩,Z1305,(R u57 Z2076 57),(R u121 Z3040 121)⟩,⟨⟨Z797,Z4127,Z797,Z797⟩,(R u126 Z1546 126),(R u101 Z2320 101),Z3428⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3816,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1014 u28 28) u148 148),Z1808,Z2645⟩,⟨⟨(R u79 Z346 79),Z3994,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1167 85),(R u37 Z1969 37),(R u120 Z2898 120)⟩,⟨⟨Z554,Z4069,Z554,Z554⟩,(R u92 Z1372 92),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u126 Z3202 126)⟩,⟨⟨(R u76 Z816 76),(R Z4149 u51 51),(R u76 Z816 76),(R u76 Z816 76)⟩,(R u79 Z1589 79),(R Z2408 u15 15),Z3498⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3899,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1053 21),(R (R Z1844 u44 44) u164 164),Z2681⟩,⟨⟨Z405,Z4015,Z405,Z405⟩,Z1214,Z2009,(R u121 Z2931 121)⟩,⟨⟨(R u79 Z647 79),Z4087,(R u79 Z647 79),(R u79 Z647 79)⟩,(R u21 Z1456 21),Z2218,(R Z3259 u128 128)⟩,⟨Z896,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u79 Z2428 79),Z3560⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3917,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u21 Z1081 21),(R u37 Z1879 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4033,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,(R u57 Z1242 57),(R u120 Z2047 120),(R u121 Z2974 121)⟩,⟨⟨(R Z722 u110 110),(R Z4107 u51 51),(R Z722 u110 110),(R Z722 u110 110)⟩,(R (R Z1523 u14 14) u62 62),(R u76 Z2262 76),Z3351⟩,⟨Z930,Z1726,(R (R Z2485 u110 110) u128 128),Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,Z985,Z1763,Z2591⟩,⟨⟨Z289,Z3982,Z289,Z289⟩,(R u21 Z1133 21),(R u37 Z1912 37),(R u120 Z2839 120)⟩,⟨⟨(R (R Z537 u12 12) u15 15),Z4055,(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u121 Z2100 121),(R Z3099 u128 128)⟩,⟨⟨(R u79 (R u76 Z804 76) 79),Z4133,(R u79 (R u76 Z804 76) 79),(R u79 (R u76 Z804 76) 79)⟩,Z1557,(R (R Z2353 u14 14) u62 62),Z3446⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1022,Z1813,Z2662⟩,⟨⟨(R Z375 u136 136),Z3998,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u85 Z1171 85),(R u37 Z1973 37),(R u120 Z2908 120)⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4073,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,(R u92 (R u76 Z1426 76) 92),Z2167,(R (R u126 (R Z3208 u110 110) 126) u128 128)⟩,⟨⟨(R u76 Z822 76),Z4157,(R u76 Z822 76),(R u76 Z822 76)⟩,(R u79 Z1596 79),Z2413,Z3505⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3903,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1062 85),Z1848,(R u120 Z2686 120)⟩,⟨⟨(R u1 Z417 1),Z4019,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u120 Z1218 120),Z2020,(R u121 Z2935 121)⟩,⟨⟨(R u79 Z656 79),Z4091,(R u79 Z656 79),(R u79 Z656 79)⟩,(R u85 Z1475 85),Z2222,Z3263⟩,⟨Z900,Z1659,Z2439,Z3603⟩⟩,⟨⟨⟨Z173,(R Z3944 u14 14),Z173,Z173⟩,(R u21 Z1085 21),(R u101 Z1889 101),(R (R Z2777 u56 56) u62 62)⟩,⟨⟨Z491,Z4037,Z491,Z491⟩,Z1256,(R u120 Z2051 120),(R u126 (R u121 Z2979 121) 126)⟩,⟨⟨(R u79 Z760 79),Z4113,(R u79 Z760 79),(R u79 Z760 79)⟩,Z1529,(R u76 Z2267 76),Z3372⟩,⟨Z936,Z1732,(R Z2511 u51 51),Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3690,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z959 u51 51),Z1751,Z2551⟩,⟨⟨Z180,(R Z3949 u14 14),Z180,Z180⟩,(R u85 Z1106 85),(R u101 Z1895 101),(R u126 (R u120 Z2794 120) 126)⟩,⟨⟨(R u76 Z500 76),Z4042,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u121 Z1277 121),(R u120 Z2056 120),(R u121 Z3027 121)⟩,⟨⟨(R u79 Z771 79),Z4118,(R u79 Z771 79),(R u79 Z771 79)⟩,(R u126 Z1539 126),(R u37 Z2278 37),Z3412⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3773,(R u65 Z32 65),(R u65 Z32 65)⟩,Z993,(R Z1788 u51 51),Z2630⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z3987,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u21 Z1144 21),(R u101 Z1937 101),Z2850⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4060,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,Z1355,Z2117,(R Z3129 u62 62)⟩,⟨⟨(R u79 (R u76 Z809 76) 79),Z4140,(R u79 (R u76 Z809 76) 79),(R u79 (R u76 Z809 76) 79)⟩,Z1571,Z2387,Z3471⟩⟩,⟨⟨⟨Z87,Z3867,Z87,Z87⟩,(R u92 Z1035 92),Z1822,(R u120 Z2674 120)⟩,⟨⟨Z392,(R Z4003 u51 51),Z392,Z392⟩,Z1190,(R u101 Z1988 101),(R u57 Z2924 57)⟩,⟨⟨(R u92 (R u76 Z607 76) 92),Z4080,(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,(R u92 (R u76 Z1436 76) 92),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1606,(R u79 Z2418 79),Z3522⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3908,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1069 85),Z1867,Z2697⟩,⟨⟨(R u65 Z443 65),Z4024,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u120 Z1224 120),(R Z2034 u56 56),(R u121 Z2940 121)⟩,⟨⟨Z705,Z4098,Z705,Z705⟩,(R u85 Z1488 85),Z2254,Z3321⟩,⟨Z908,(R u101 (R u65 Z1692 65) 101),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3742,(R u1 Z10 1),(R u1 Z10 1)⟩,Z971,Z1755,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u76 Z185 76),(R Z3953 u14 14),(R u76 Z185 76),(R u76 Z185 76)⟩,(R u85 Z1110 85),(R u101 (R Z1904 u69 69) 101),(R u126 Z2799 126)⟩,⟨⟨Z504,Z4047,Z504,Z504⟩,Z1293,(R u57 Z2067 57),(R u121 Z3037 121)⟩,⟨⟨(R u79 Z775 79),Z4124,(R u79 Z775 79),(R u79 Z775 79)⟩,Z1543,(R u37 Z2287 37),Z3424⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3810,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1010 u28 28) u148 148),Z1799,Z2642⟩,⟨⟨(R u79 Z335 79),Z3991,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1158 85),(R u37 Z1959 37),(R u120 Z2888 120)⟩,⟨⟨(R u76 Z548 76),Z4066,(R u76 Z548 76),(R u76 Z548 76)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3143 121)⟩,⟨⟨(R u79 Z813 79),Z4145,(R u79 Z813 79),(R u79 Z813 79)⟩,Z1586,Z2399,Z3491⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3872,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1046 21),(R (R Z1840 u44 44) u164 164),(R u120 Z2678 120)⟩,⟨⟨Z402,Z4008,Z402,Z402⟩,Z1199,(R u101 Z1998 101),(R u57 Z2928 57)⟩,⟨⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z4084,(R (R (R Z640 u5 5) u14 14) u15 15),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,(R u92 Z1442 92),Z2201,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u85 (R u65 Z875 65) 85),Z1620,Z2425,Z3546⟩⟩,⟨⟨⟨Z151,Z3912,Z151,Z151⟩,(R u21 Z1077 21),(R u37 Z1873 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z459,Z4028,Z459,Z459⟩,Z1229,Z2044,(R u121 Z2944 121)⟩,⟨⟨(R Z719 u110 110),Z4104,(R Z719 u110 110),(R Z719 u110 110)⟩,Z1500,(R u76 Z2258 76),Z3326⟩,⟨Z925,Z1712,(R (R Z2482 u110 110) u128 128),Z3644⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3749,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z981,Z1760,Z2588⟩,⟨⟨Z284,(R Z3958 u14 14),Z284,Z284⟩,Z1129,(R u37 Z1908 37),(R (R Z2829 u51 51) u56 56)⟩,⟨⟨Z532,Z4052,Z532,Z532⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u57 Z2080 57),(R u121 Z3041 121)⟩,⟨⟨(R (R (R Z798 u12 12) u14 14) u15 15),Z4128,(R (R (R Z798 u12 12) u14 14) u15 15),(R (R (R Z798 u12 12) u14 14) u15 15)⟩,Z1547,(R Z2325 u110 110),Z3430⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3817,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1015 u28 28) u148 148),Z1809,Z2646⟩,⟨⟨(R Z349 u69 69),Z3995,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1168 85),(R u37 Z1970 37),(R u120 Z2901 120)⟩,⟨⟨(R u79 Z556 79),Z4070,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1384,(R Z2164 u110 110),(R (R u126 (R Z3205 u110 110) 126) u128 128)⟩,⟨⟨Z817,(R Z4151 u51 51),Z817,Z817⟩,(R u79 Z1591 79),Z2409,Z3500⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3900,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 (R Z1059 u5 5) 21),Z1845,Z2683⟩,⟨⟨Z406,Z4016,Z406,Z406⟩,(R u120 Z1215 120),Z2011,(R u121 Z2932 121)⟩,⟨⟨(R u79 Z648 79),Z4088,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u21 Z1461 21),Z2219,(R Z3260 u128 128)⟩,⟨Z897,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2429,Z3598⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z3941 u14 14),(R Z163 u12 12),(R Z163 u12 12)⟩,(R u21 Z1082 21),(R u37 Z1880 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4034,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,(R u57 Z1245 57),Z2048,(R u121 Z2975 121)⟩,⟨⟨(R Z723 u110 110),Z4108,(R Z723 u110 110),(R Z723 u110 110)⟩,(R (R Z1524 u14 14) u62 62),Z2263,Z3352⟩,⟨Z932,Z1727,(R Z2486 u128 128),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3757,(R u65 Z25 65),(R u65 Z25 65)⟩,Z988,Z1765,Z2592⟩,⟨⟨Z290,Z3983,Z290,Z290⟩,(R u21 Z1140 21),(R u37 Z1913 37),(R u120 Z2840 120)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4056,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,(R u92 Z1325 92),(R u121 Z2102 121),Z3105⟩,⟨⟨(R u79 Z805 79),(R Z4134 u51 51),(R u79 Z805 79),(R u79 Z805 79)⟩,Z1558,(R (R Z2354 u14 14) u62 62),Z3447⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3824,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u92 Z1023 92),Z1814,Z2663⟩,⟨⟨(R Z376 u136 136),Z3999,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1180,(R u37 Z1974 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z4074,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,(R u92 (R u76 Z1428 76) 92),(R Z2168 u110 110),(R u126 (R Z3209 u110 110) 126)⟩,⟨⟨Z830,Z4160,Z830,Z830⟩,Z1597,Z2414,Z3506⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3904,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1064 85),Z1849,Z2689⟩,⟨⟨(R u1 Z420 1),Z4020,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1220,Z2022,(R u121 Z2936 121)⟩,⟨⟨(R u79 Z660 79),Z4092,(R u79 Z660 79),(R u79 Z660 79)⟩,(R u85 Z1478 85),Z2250,Z3317⟩,⟨Z901,(R u37 (R u1 Z1666 1) 37),Z2444,Z3604⟩⟩,⟨⟨⟨Z174,(R Z3945 u14 14),Z174,Z174⟩,(R Z1102 u150 150),(R u101 Z1890 101),(R u126 (R u120 Z2790 120) 126)⟩,⟨⟨Z492,Z4038,Z492,Z492⟩,(R u121 Z1265 121),Z2052,(R u121 Z2980 121)⟩,⟨⟨(R u79 Z761 79),Z4114,(R u79 Z761 79),(R u79 Z761 79)⟩,(R u126 Z1530 126),(R u76 Z2268 76),Z3375⟩,⟨Z941,Z1734,(R u121 Z2516 121),Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3692,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z962 u51 51),Z1752,Z2557⟩,⟨⟨(R u76 Z181 76),(R Z3950 u14 14),(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1107 85),(R u101 Z1896 101),(R u120 Z2795 120)⟩,⟨⟨(R u76 Z501 76),(R Z4043 u51 51),(R u76 Z501 76),(R u76 Z501 76)⟩,(R u121 Z1280 121),(R u120 Z2057 120),(R u121 Z3028 121)⟩,⟨⟨(R u79 Z772 79),Z4119,(R u79 Z772 79),(R u79 Z772 79)⟩,Z1540,(R u37 Z2281 37),Z3415⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3774,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z995,(R Z1791 u51 51),Z2632⟩,⟨⟨(R u79 Z331 79),Z3988,(R u79 Z331 79),(R u79 Z331 79)⟩,(R Z1154 u151 151),(R u101 Z1938 101),Z2851⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4062,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,Z1358,Z2122,(R u126 (R u121 Z3132 121) 126)⟩,⟨⟨(R u79 (R u76 Z810 76) 79),(R Z4141 u51 51),(R u79 (R u76 Z810 76) 79),(R u79 (R u76 Z810 76) 79)⟩,(R u79 Z1582 79),Z2388,Z3472⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,Z1038,Z1824,Z2675⟩,⟨⟨Z395,(R Z4004 u51 51),Z395,Z395⟩,Z1193,(R u101 Z1995 101),(R u57 Z2925 57)⟩,⟨⟨(R u92 (R u76 Z610 76) 92),Z4081,(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,(R u92 (R u76 Z1437 76) 92),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1608,Z2420,Z3524⟩⟩,⟨⟨⟨Z139,Z3909,Z139,Z139⟩,(R u85 Z1073 85),Z1868,Z2700⟩,⟨⟨(R u65 Z449 65),Z4025,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u120 Z1226 120),(R Z2035 u56 56),(R u121 Z2941 121)⟩,⟨⟨Z708,Z4101,Z708,Z708⟩,(R u85 Z1490 85),Z2255,Z3322⟩,⟨Z921,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3745,(R u1 Z11 1),(R u1 Z11 1)⟩,Z972,Z1756,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z186,(R (R Z3954 u14 14) u51 51),Z186,Z186⟩,(R u85 Z1111 85),Z1905,Z2806⟩,⟨⟨Z510,Z4049,Z510,Z510⟩,Z1294,(R u57 Z2070 57),(R u121 Z3038 121)⟩,⟨⟨(R u79 Z776 79),Z4125,(R u79 Z776 79),(R u79 Z776 79)⟩,(R u126 Z1544 126),(R u37 Z2290 37),Z3425⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3811,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1011 u28 28) u148 148),Z1800,Z2643⟩,⟨⟨(R u79 Z343 79),Z3992,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1159 85),(R u37 Z1960 37),(R u120 Z2889 120)⟩,⟨⟨(R u79 Z550 79),Z4067,(R u79 Z550 79),(R u79 Z550 79)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3144 121)⟩,⟨⟨(R u76 Z814 76),Z4147,(R u76 Z814 76),(R u76 Z814 76)⟩,(R u79 Z1587 79),(R Z2404 u15 15),Z3495⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3896 u14 14),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1050 21),(R (R Z1842 u44 44) u164 164),(R u120 Z2679 120)⟩,⟨⟨Z403,Z4011,Z403,Z403⟩,(R Z1205 u56 56),(R u101 Z1999 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z4085,(R (R (R Z642 u5 5) u14 14) u15 15),(R (R (R Z642 u5 5) u14 14) u15 15)⟩,(R u21 Z1449 21),Z2204,(R (R Z3237 u59 59) u191 191)⟩,⟨Z883,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u79 Z2426 79),Z3547⟩⟩,⟨⟨⟨Z157,Z3913,Z157,Z157⟩,(R u21 Z1078 21),(R u37 Z1874 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z469,Z4029,Z469,Z469⟩,Z1235,(R u120 Z2045 120),(R u121 Z2945 121)⟩,⟨⟨(R Z720 u110 110),Z4105,(R Z720 u110 110),(R Z720 u110 110)⟩,Z1501,(R u76 Z2259 76),Z3327⟩,⟨Z927,Z1723,(R Z2483 u110 110),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3752,(R u65 Z19 65),(R u65 Z19 65)⟩,Z982,Z1761,Z2589⟩,⟨⟨Z287,(R Z3960 u14 14),Z287,Z287⟩,(R u21 Z1130 21),(R u37 Z1910 37),(R u120 Z2837 120)⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4053,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u121 Z2093 121),Z3052⟩,⟨⟨(R (R (R Z799 u12 12) u14 14) u15 15),Z4130,(R (R (R Z799 u12 12) u14 14) u15 15),(R (R (R Z799 u12 12) u14 14) u15 15)⟩,Z1553,Z2330,Z3441⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3820,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1016,Z1810,Z2647⟩,⟨⟨Z353,Z3996,Z353,Z353⟩,(R u85 Z1169 85),(R u37 Z1971 37),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u79 Z557 79),Z4071,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1393,(R Z2165 u110 110),(R (R u126 Z3206 126) u128 128)⟩,⟨⟨(R u76 Z820 76),(R Z4153 u51 51),(R u76 Z820 76),(R u76 Z820 76)⟩,Z1592,Z2411,Z3501⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3901,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1060 85),Z1846,(R u120 Z2684 120)⟩,⟨⟨(R u1 Z408 1),Z4017,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1216,Z2016,(R u121 Z2933 121)⟩,⟨⟨Z651,(R Z4089 u51 51),Z651,Z651⟩,(R u21 Z1462 21),Z2220,(R Z3261 u128 128)⟩,⟨Z898,(R u92 Z1643 92),Z2435,Z3601⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z3942 u14 14),(R Z165 u12 12),(R Z165 u12 12)⟩,(R u21 Z1083 21),(R u37 Z1882 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u76 Z486 76),Z4035,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u57 Z1248 57),(R u120 Z2049 120),(R u126 (R u121 Z2977 121) 126)⟩,⟨⟨(R u79 Z753 79),Z4109,(R u79 Z753 79),(R u79 Z753 79)⟩,(R (R Z1525 u14 14) u62 62),(R u76 Z2264 76),Z3357⟩,⟨Z933,Z1728,(R (R Z2487 u110 110) u128 128),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3765,(R u65 Z26 65),(R u65 Z26 65)⟩,Z989,Z1770,Z2593⟩,⟨⟨Z291,Z3984,Z291,Z291⟩,(R u21 Z1141 21),(R u37 Z1914 37),(R u120 Z2841 120)⟩,⟨⟨(R u76 Z541 76),Z4057,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1339,(R u121 Z2106 121),(R u57 Z3117 57)⟩,⟨⟨(R u79 Z806 79),Z4135,(R u79 Z806 79),(R u79 Z806 79)⟩,Z1560,Z2382,Z3449⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3825,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u92 Z1026 92),Z1817,Z2667⟩,⟨⟨(R Z377 u136 136),Z4000,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1182,(R u101 Z1985 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u92 (R u76 Z601 76) 92),Z4076,(R u92 (R u76 Z601 76) 92),(R u92 (R u76 Z601 76) 92)⟩,(R u92 (R u76 Z1430 76) 92),(R Z2169 u110 110),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4161,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u79 Z1598 79),(R u79 Z2415 79),Z3517⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3905,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1065 85),Z1855,(R u120 Z2690 120)⟩,⟨⟨(R u1 Z421 1),Z4021,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u120 Z1221 120),Z2026,(R u121 Z2937 121)⟩,⟨⟨(R Z669 u69 69),Z4093,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u85 Z1481 85),Z2251,Z3318⟩,⟨Z903,(R u37 (R u1 Z1672 1) 37),Z2450,Z3613⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z3946 u14 14),(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1103 85),(R u101 Z1891 101),(R u120 Z2791 120)⟩,⟨⟨(R u76 Z496 76),Z4039,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u121 Z1268 121),(R u120 Z2053 120),(R u121 Z2981 121)⟩,⟨⟨(R u79 Z763 79),Z4115,(R u79 Z763 79),(R u79 Z763 79)⟩,Z1532,(R u76 Z2269 76),Z3380⟩,⟨Z942,Z1735,Z2537,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3694,(R u1 Z7 1),(R u1 Z7 1)⟩,Z968,Z1753,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u76 Z182 76),(R Z3951 u14 14),(R u76 Z182 76),(R u76 Z182 76)⟩,(R u85 Z1108 85),(R u101 Z1898 101),(R u126 Z2796 126)⟩,⟨⟨Z502,Z4044,Z502,Z502⟩,Z1282,Z2059,(R u121 Z3029 121)⟩,⟨⟨(R u79 Z773 79),Z4121,(R u79 Z773 79),(R u79 Z773 79)⟩,(R u126 Z1541 126),(R u37 Z2284 37),Z3420⟩⟩,⟨⟨⟨Z35,Z3794,Z35,Z35⟩,Z996,Z1796,Z2639⟩,⟨⟨Z332,Z3989,Z332,Z332⟩,(R u85 Z1156 85),(R Z1957 u110 110),Z2852⟩,⟨⟨(R u76 Z546 76),Z4064,(R u76 Z546 76),(R u76 Z546 76)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2126,(R u126 (R u121 Z3137 121) 126)⟩,⟨⟨(R u79 Z811 79),Z4142,(R u79 Z811 79),(R u79 Z811 79)⟩,Z1583,Z2390,Z3488⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3870,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1044 21),Z1831,Z2676⟩,⟨⟨Z400,Z4006,Z400,Z400⟩,Z1194,(R u101 Z1996 101),(R u57 Z2926 57)⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z4082,(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,(R u92 (R u76 Z1439 76) 92),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1609,(R u79 Z2421 79),Z3525⟩⟩,⟨⟨⟨Z141,Z3910,Z141,Z141⟩,(R u85 (R Z1075 u69 69) 85),Z1869,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u65 Z450 65),Z4026,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u120 Z1227 120),Z2042,(R u121 Z2942 121)⟩,⟨⟨Z714,Z4102,Z714,Z714⟩,(R u85 Z1493 85),(R u76 Z2256 76),Z3323⟩,⟨Z922,(R u101 (R u65 Z1703 65) 101),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3746,(R u1 Z15 1),(R u1 Z15 1)⟩,Z979,Z1757,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u76 Z187 76),(R Z3955 u14 14),(R u76 Z187 76),(R u76 Z187 76)⟩,(R u85 Z1112 85),(R u37 Z1906 37),Z2826⟩,⟨⟨Z512,Z4050,Z512,Z512⟩,Z1296,(R u57 Z2074 57),(R u121 Z3039 121)⟩,⟨⟨Z777,(R Z4126 u51 51),Z777,Z777⟩,(R u126 Z1545 126),(R u101 Z2317 101),Z3427⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3813,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1013 u28 28) u148 148),Z1801,Z2644⟩,⟨⟨(R u79 Z344 79),Z3993,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1166 85),(R u37 Z1961 37),(R u120 Z2897 120)⟩,⟨⟨(R u79 Z551 79),Z4068,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u92 Z1369 92),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3150 121)⟩,⟨⟨(R u76 Z815 76),(R Z4148 u51 51),(R u76 Z815 76),(R u76 Z815 76)⟩,Z1588,(R Z2406 u15 15),Z3496⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3898,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1052 21),(R (R Z1843 u44 44) u164 164),(R u120 Z2680 120)⟩,⟨⟨Z404,Z4012,Z404,Z404⟩,(R Z1206 u56 56),(R u101 Z2000 101),(R u121 Z2930 121)⟩,⟨⟨(R u79 Z645 79),Z4086,(R u79 Z645 79),(R u79 Z645 79)⟩,(R u21 Z1452 21),Z2217,(R Z3258 u128 128)⟩,⟨Z894,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u79 Z2427 79),Z3551⟩⟩,⟨⟨⟨Z160,Z3915,Z160,Z160⟩,(R u21 Z1080 21),(R u37 Z1875 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z479,Z4031,Z479,Z479⟩,(R u57 Z1239 57),Z2046,(R u126 (R u121 Z2973 121) 126)⟩,⟨⟨(R Z721 u110 110),Z4106,(R Z721 u110 110),(R Z721 u110 110)⟩,Z1511,Z2261,Z3328⟩,⟨Z929,Z1724,(R (R Z2484 u110 110) u128 128),Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3754,(R u65 Z22 65),(R u65 Z22 65)⟩,Z983,Z1762,Z2590⟩,⟨⟨Z288,Z3981,Z288,Z288⟩,(R u21 Z1131 21),(R u37 Z1911 37),(R u120 Z2838 120)⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4054,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 Z2096 121),(R u92 Z3088 92)⟩,⟨⟨(R (R (R Z800 u12 12) u14 14) u15 15),Z4132,(R (R (R Z800 u12 12) u14 14) u15 15),(R (R (R Z800 u12 12) u14 14) u15 15)⟩,Z1554,Z2340,Z3445⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3821,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u92 Z1020 92),Z1811,Z2661⟩,⟨⟨Z370,Z3997,Z370,Z370⟩,(R u85 Z1170 85),(R u37 Z1972 37),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z558,(R Z4072 u51 51),Z558,Z558⟩,(R u92 (R u76 Z1423 76) 92),(R Z2166 u110 110),(R (R u126 (R Z3207 u110 110) 126) u128 128)⟩,⟨⟨(R u76 Z821 76),Z4156,(R u76 Z821 76),(R u76 Z821 76)⟩,(R u79 Z1595 79),(R u79 Z2412 79),Z3503⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3902,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1061 85),Z1847,(R u120 Z2685 120)⟩,⟨⟨(R u1 Z414 1),Z4018,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u120 Z1217 120),Z2018,(R u121 Z2934 121)⟩,⟨⟨Z654,(R Z4090 u51 51),Z654,Z654⟩,(R Z1470 u157 157),Z2221,(R Z3262 u128 128)⟩,⟨Z899,(R Z1656 u128 128),Z2437,Z3602⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z3943 u14 14),(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1084 21),(R u37 (R Z1888 u5 5) 37),Z2753⟩,⟨⟨(R u76 Z489 76),Z4036,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u57 Z1251 57),Z2050,(R u126 (R u121 Z2978 121) 126)⟩,⟨⟨(R u79 Z754 79),Z4111,(R u79 Z754 79),(R u79 Z754 79)⟩,(R (R Z1526 u14 14) u62 62),(R u76 Z2265 76),Z3359⟩,⟨Z934,Z1729,Z2488,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3767,(R u65 Z27 65),(R u65 Z27 65)⟩,Z990,Z1772,Z2625⟩,⟨⟨Z293,Z3985,Z293,Z293⟩,(R u21 Z1142 21),(R u101 Z1932 101),(R u120 Z2842 120)⟩,⟨⟨(R u76 Z542 76),(R Z4058 u51 51),(R u76 Z542 76),(R u76 Z542 76)⟩,Z1341,(R u121 Z2109 121),(R u57 Z3118 57)⟩,⟨⟨(R u79 Z807 79),Z4136,(R u79 Z807 79),(R u79 Z807 79)⟩,Z1562,Z2383,Z3469⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u92 Z1030 92),Z1818,(R (R Z2669 u51 51) u56 56)⟩,⟨⟨(R Z378 u136 136),Z4001,(R Z378 u136 136),(R Z378 u136 136)⟩,Z1187,(R u101 Z1986 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4078,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,(R u92 (R u76 Z1432 76) 92),Z2170,Z3211⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4166,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u79 Z1599 79),Z2416,Z3519⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3906,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1066 85),Z1865,(R u120 Z2691 120)⟩,⟨⟨(R Z429 u137 137),Z4022,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1222,Z2029,(R u121 Z2938 121)⟩,⟨⟨Z700,Z4094,Z700,Z700⟩,(R u85 Z1482 85),Z2252,Z3319⟩,⟨Z904,(R u37 (R u1 Z1677 1) 37),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3632⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z3947 u14 14),(R u76 Z176 76),(R u76 Z176 76)⟩,(R u85 Z1104 85),(R u101 Z1892 101),(R u120 Z2792 120)⟩,⟨⟨(R u76 Z497 76),Z4040,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u121 Z1271 121),(R u120 Z2054 120),(R u121 Z2982 121)⟩,⟨⟨(R u79 Z764 79),Z4116,(R u79 Z764 79),(R u79 Z764 79)⟩,(R u126 Z1533 126),Z2270,Z3384⟩,⟨Z944,Z1749,Z2541,Z3670⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
