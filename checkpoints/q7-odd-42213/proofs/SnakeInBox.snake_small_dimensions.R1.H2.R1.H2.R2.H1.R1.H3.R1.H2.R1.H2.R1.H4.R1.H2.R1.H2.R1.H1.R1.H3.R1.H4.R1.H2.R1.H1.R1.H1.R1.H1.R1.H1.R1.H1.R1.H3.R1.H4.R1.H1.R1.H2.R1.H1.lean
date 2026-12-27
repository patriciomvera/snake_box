import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s2569913 : Store4 := (node (node (node (node (node (lf 155653) (lf 35737416572945) (lf 123710025162959) (lf 3473751)) (node (lf 927837190414786694) (lf 1441187619047702560) (lf 68727060930605) (lf 9663873040)) (node (lf 10403094669) (lf 1794243) (lf 16980599003) (lf 15033720928)) (node (lf 26940786663461) (lf 51132995510293) (lf 3211559) (lf 16913031292))) (node (node (lf 1409359877) (lf 33538661834789) (lf 15101321437) (lf 3375461)) (node (lf 10403094675) (lf 11953940561512599404548) (lf 1957999) (lf 138548129792016)) (node (lf 7010483411371519295630) (lf 15906480269) (lf 1139548160517701820) (lf 1597480)) (node (lf 1532077) (lf 188022327394326) (lf 3227955) (lf 125359358771296))) (node (node (lf 2617319431) (lf 4228341811) (lf 129757741859012) (lf 3211631)) (node (lf 10182981044251920580612) (lf 12027736546106338197510) (lf 62129856946225) (lf 16107044888)) (node (lf 1335331) (lf 62128917192783) (lf 3252619) (lf 15301640244)) (node (lf 12684992677) (lf 14967070875) (lf 3440961) (lf 16108052592))) (node (node (lf 22541666164741) (lf 11658900736126696767532) (lf 127008761233574) (lf 3187075)) (node (lf 963857191810515078) (lf 13289160840) (lf 811059) (lf 16912728188)) (node (lf 55528894341157) (lf 16174948497) (lf 3522835) (lf 16912449600)) (node (lf 11745419407) (lf 123709890978005) (lf 3260747) (lf 11745419407)))) (node (node (node (lf 9518817198302440767492) (lf 91882494582086001678942224) (lf 122609976598687) (lf 3178845)) (node (lf 114908697043081) (lf 565315) (lf 110016824881924623630434348) (lf 9664004112)) (node (lf 12684796045) (lf 6241787981) (lf 2072701) (lf 15436374118)) (node (lf 1333091880732508196) (lf 12544200348022960848916) (lf 3408169) (lf 126458065109076))) (node (node (lf 4630683653) (lf 1387141674136125460) (lf 1859683) (lf 3506533)) (node (lf 12013723795) (lf 15369674949) (lf 7584211023) (lf 327704)) (node (lf 8191210140627843072142) (lf 7449747535) (lf 25636585534) (lf 15301640232)) (node (lf 1925295) (lf 122060220711062) (lf 3424565) (lf 131956428636256))) (node (node (lf 4765048839) (lf 12550824091) (lf 129757741613220) (lf 3408241)) (node (lf 1237015) (lf 15503909063) (lf 1657386792662171696) (lf 1294376)) (node (lf 811043) (lf 12396644407632502292496) (lf 3350935) (lf 16107044916)) (node (lf 15906218125) (lf 53332555817045) (lf 3547567) (lf 15906218125))) (node (node (lf 9731907719) (lf 138551150198956) (lf 909419) (lf 3416479)) (node (lf 18143619751945) (lf 630851) (lf 2056403) (lf 1335348)) (node (lf 94569074278532) (lf 6107603027) (lf 3326231) (lf 14362894422)) (node (lf 8781505959783715618958) (lf 16980353243) (lf 3211601) (lf 8781505959783715618958)))) (node (node (node (lf 1597573) (lf 131953275027628) (lf 1008928926440472734) (lf 3318163)) (node (lf 7674638256168252850312) (lf 1614019) (lf 132507057823917) (lf 13087408144)) (node (lf 990879889287708812) (lf 7315628109) (lf 1711436586065690684) (lf 1925283)) (node (lf 385069) (lf 120960574963860) (lf 3522857) (lf 138552693194836))) (node (node (lf 13221568645) (lf 1564851) (lf 1876069) (lf 3424615)) (node (lf 1220629) (lf 125907840311429) (lf 110620845065368920025317422) (lf 1597464)) (node (lf 53328528744465) (lf 16040730831) (lf 2072801) (lf 16107044904)) (node (lf 4094042157) (lf 6241869851) (lf 3178813) (lf 15772450916))) (node (node (lf 11208417415) (lf 35738222026805) (lf 1612349146651181126) (lf 3506545)) (node (lf 1252047976952643590) (lf 118211393151111) (lf 16175194349) (lf 1597598)) (node (lf 1859747) (lf 14027448465) (lf 3514795) (lf 14227767360)) (node (lf 7449485359) (lf 68725987057749) (lf 3342661) (lf 7449485359))) (node (node (lf 9731940485) (lf 1432179870104240174) (lf 1958123) (lf 3539325)) (node (lf 1261025489527668744) (lf 745539) (lf 1728691) (lf 1597475)) (node (lf 1368103) (lf 14430150867) (lf 3473689) (lf 15302418532)) (node (lf 62125695688745) (lf 16980386013) (lf 3391829) (lf 62125695688745)))) (node (node (node (lf 1335443) (lf 11289668610479358230546) (lf 193520556802080) (lf 3473761)) (node (lf 1812111379) (lf 1613893) (lf 139104127393965) (lf 125353990062096)) (node (lf 990895282853150860) (lf 14832738501) (lf 16980599021) (lf 16912769148)) (node (lf 876603) (lf 1761367) (lf 3309867) (lf 14362173526))) (node (node (lf 13221798021) (lf 1368215) (lf 1603340847750594596) (lf 3178861)) (node (lf 29138736029701) (lf 56630687948871) (lf 1080995317913796814) (lf 15301640216)) (node (lf 10805829777) (lf 16040845519) (lf 3187075) (lf 1597492)) (node (lf 7315365933) (lf 16846135515) (lf 3326271) (lf 15772467302))) (node (node (lf 1122313) (lf 68723839311925) (lf 127008828350631) (lf 3424627)) (node (lf 10671546503) (lf 14027382981) (lf 1007715) (lf 15302115428)) (node (lf 29139809902597) (lf 14027432081) (lf 3326217) (lf 15435874368)) (node (lf 11879702695) (lf 12839492374438441861204) (lf 3342663) (lf 11879702695))) (node (node (lf 13758734477) (lf 35738356260897) (lf 68727060930661) (lf 3441023)) (node (lf 12550660251) (lf 1794253) (lf 8389615707) (lf 14228414548)) (node (lf 10847144907794593103878) (lf 14430134419) (lf 3293467) (lf 1597547)) (node (lf 26941055115281) (lf 16980353229) (lf 3539285) (lf 26941055115281))))) (node (node (node (node (lf 548869) (lf 62126769446953) (lf 123710025162911) (lf 3490135)) (node (lf 44533509398537) (lf 1441187619047604256) (lf 68726792429645) (lf 10604380176)) (node (lf 12684845205) (lf 1053962173398220994) (lf 16980598971) (lf 15301640227)) (node (lf 22542605918217) (lf 1531274456545771588) (lf 3227943) (lf 117661971955796))) (node (node (lf 2483101701) (lf 33538661834773) (lf 15101321425) (lf 3391845)) (node (lf 12013707411) (lf 14295867589) (lf 7584211047) (lf 1294360)) (node (lf 8191075032088930599054) (lf 8707854109071898083468) (lf 8255299647) (lf 14227767336)) (node (lf 1925293) (lf 122060220809414) (lf 3309875) (lf 126458870415456))) (node (node (lf 4764803079) (lf 12819341499) (lf 129757741858980) (lf 3285391)) (node (lf 14295408787) (lf 14430101703) (lf 62129856716849) (lf 16912449560)) (node (lf 303139) (lf 53331750412305) (lf 3260675) (lf 15435874356)) (node (lf 11611185293) (lf 14698569883) (lf 3473729) (lf 16912449643))) (node (node (lf 22541666230281) (lf 11658900734477227950124) (lf 130857387475110) (lf 3219847)) (node (lf 18143619768341) (lf 13960265864) (lf 679987) (lf 327715)) (node (lf 55528894275589) (lf 8855446076609906966672) (lf 3178773) (lf 14227767363)) (node (lf 16040452263) (lf 15101305051) (lf 3293515) (lf 16040452263)))) (node (node (node (lf 1106053) (lf 91882494649641645491191824) (lf 1008928926708973774) (lf 3277149)) (node (lf 6493974569610265067656) (lf 581699) (lf 110016824868412175078228012) (lf 9664102416)) (node (lf 14832607381) (lf 7315529805) (lf 68727732019293) (lf 876579)) (node (lf 1333088032240467976) (lf 1531274456545656852) (lf 3424553) (lf 14227955796))) (node (node (lf 4630814725) (lf 1387137825643986964) (lf 6913040483) (lf 3539301)) (node (lf 14161207443) (lf 14295801989) (lf 7584210991) (lf 426008)) (node (lf 8191210140077751713934) (lf 7449731143) (lf 25636487230) (lf 15435874344)) (node (lf 1053944579064430754) (lf 1794139) (lf 3473717) (lf 138553498501216))) (node (node (lf 11208302727) (lf 16845856923) (lf 1892455) (lf 3441009)) (node (lf 47830433718291) (lf 14430036103) (lf 13577312605488510795824) (lf 1294388)) (node (lf 1351843) (lf 12396716465226540220432) (lf 3416479) (lf 16912449588)) (node (lf 1433647) (lf 68725987057755) (lf 3178821) (lf 1433647))) (node (node (lf 9731907717) (lf 1564735) (lf 876643) (lf 3441021)) (node (lf 1261025489527685140) (lf 745549) (lf 2056371) (lf 524323)) (node (lf 125355869642914) (lf 5704933395) (lf 3375385) (lf 15033172035)) (node (lf 1450033) (lf 123709890928845) (lf 3244369) (lf 1450033)))) (node (node (node (lf 1204359) (lf 1466419) (lf 1843297) (lf 3375457)) (node (lf 7674638256168252833928) (lf 1630403) (lf 132507057627309) (lf 116557896908816)) (node (lf 990895282853200020) (lf 6241755149) (lf 1711436586065559612) (lf 16107044899)) (node (lf 368675) (lf 117112082825364) (lf 3162411) (lf 123159664394326))) (node (node (lf 11074117765) (lf 1466535) (lf 55531981545509) (lf 3457383)) (node (lf 29138736029715) (lf 125908377182341) (lf 132507192058063) (lf 14227767320)) (node (lf 53330676293657) (lf 14966972615) (lf 1974497) (lf 16912449576)) (node (lf 7315267629) (lf 12765696388745191374874) (lf 3244349) (lf 131956697071716))) (node (node (lf 13355901063) (lf 68723839311931) (lf 1612349146651181094) (lf 3539313)) (node (lf 10671546515) (lf 127007486173319) (lf 16175194321) (lf 14228373588)) (node (lf 1351717) (lf 132505178595473) (lf 3547567) (lf 14362001472)) (node (lf 4228243495) (lf 68725987057741) (lf 3211591) (lf 4228243495))) (node (node (lf 11611021453) (lf 12819325087) (lf 1925347) (lf 3359103)) (node (lf 155035032051730) (lf 12175328519692063703106) (lf 137454121795762) (lf 1335363)) (node (lf 56628003282983) (lf 14698586323) (lf 3490073) (lf 15435874371)) (node (lf 35737416622097) (lf 139103053717709) (lf 3424597) (lf 35737416622097)))) (node (node (node (lf 1597587) (lf 1532083) (lf 1585320401323032608) (lf 3490145)) (node (lf 5570224147) (lf 55531042086981) (lf 8855504637150434525356) (lf 126453501706256)) (node (lf 122606352326811) (lf 15906480325) (lf 16980599005) (lf 426024)) (node (lf 10994736881380318609442) (lf 188022327492678) (lf 3326251) (lf 15772336214))) (node (node (lf 7231862348606289805445) (lf 104465551376534) (lf 13134568224772871192612) (lf 3309933)) (node (lf 46730922074117) (lf 47834057990151) (lf 1080995317913600174) (lf 15435874328)) (node (lf 15100813471) (lf 16040714383) (lf 3195139) (lf 14227767348)) (node (lf 11879686309) (lf 14832853147) (lf 3350935) (lf 131956831289446))) (node (node (lf 13745036271623) (lf 68723839311917) (lf 131407143297191) (lf 3506547)) (node (lf 118208171532423) (lf 13356277897) (lf 1007699) (lf 15436333158)) (node (lf 55528894308389) (lf 123709085556881) (lf 3293453) (lf 876608)) (node (lf 12819243183) (lf 12839492374438441861196) (lf 3162443) (lf 12819243183))) (node (node (lf 87420906365063) (lf 35738356162593) (lf 62129722662989) (lf 3473791)) (node (lf 14698143899) (lf 1925325) (lf 8389615675) (lf 14362001443)) (node (lf 15503581351) (lf 14698569875) (lf 3277089) (lf 16107044931)) (node (lf 62125695672361) (lf 9298167940976811344076) (lf 3359063) (lf 62125695672361))))) (node (node (node (node (lf 548871) (lf 62125695639569) (lf 123710025097375) (lf 3539287)) (node (lf 82209907429036952849055752) (lf 1441187618913386528) (lf 68726792429613) (lf 9663963152)) (node (lf 12684845197) (lf 1679437) (lf 16846119099) (lf 15302156388)) (node (lf 26940786663433) (lf 1531274456545771540) (lf 3309863) (lf 123159530176596))) (node (node (lf 4630585349) (lf 33538661720085) (lf 15101305041) (lf 3424613)) (node (lf 14161191059) (lf 15369609413) (lf 62129856897103) (lf 286744)) (node (lf 8191210140627843104918) (lf 1695823) (lf 25636585582) (lf 14362001448)) (node (lf 1433763) (lf 122060220809366) (lf 3375413) (lf 15033262176))) (node (node (lf 2617434119) (lf 12685107379) (lf 125909249589412) (lf 3342703)) (node (lf 14295408773) (lf 15503843527) (lf 62129722499121) (lf 1294371)) (node (lf 319523) (lf 62128917192781) (lf 3293443) (lf 876596)) (node (lf 15906218149) (lf 9224371956933029675162) (lf 3506497) (lf 16913358972))) (node (node (lf 9739988966106397196292) (lf 16980091067) (lf 1925227) (lf 3375485)) (node (lf 13745439023113) (lf 13960249480) (lf 1666398938913718322) (lf 1335336)) (node (lf 88255274378863047984037892) (lf 1728595) (lf 3211543) (lf 14228676692)) (node (lf 16040583343) (lf 139103053766869) (lf 3342667) (lf 16040583343)))) (node (node (node (lf 1204357) (lf 132503030849681) (lf 1008928926708973726) (lf 3293533)) (node (lf 7674566190327676371080) (lf 680003) (lf 139104396091621) (lf 9664200720)) (node (lf 14832607373) (lf 6241755205) (lf 68726792364093) (lf 1925155)) (node (lf 1333091880732508168) (lf 121510330785989) (lf 3457321) (lf 15772319828))) (node (node (lf 10000343173) (lf 11363464594523139899412) (lf 15504023779) (lf 3359079)) (node (lf 14161240211) (lf 15369543813) (lf 7449927759) (lf 524312)) (node (lf 1318945) (lf 14027448519) (lf 210014909087806) (lf 876584)) (node (lf 1417261) (lf 6241869907) (lf 3506485) (lf 126459138850916))) (node (node (lf 13355786375) (lf 9224227824150620029082) (lf 61029808365639) (lf 3457393)) (node (lf 47830433718279) (lf 15503777927) (lf 1657386792661942320) (lf 1294400)) (node (lf 1368227) (lf 15101206735) (lf 3449251) (lf 548928)) (node (lf 3288719399) (lf 68725718605909) (lf 3227973) (lf 3288719399))) (node (node (lf 79174032212100) (lf 4362592315) (lf 1007723) (lf 3473789)) (node (lf 1261021641035644936) (lf 647235) (lf 1859795) (lf 1335360)) (node (lf 1026915284114751620) (lf 6107619411) (lf 3408153) (lf 15033983072)) (node (lf 35737416622121) (lf 15101305045) (lf 3342673) (lf 35737416622121)))) (node (node (node (lf 1335431) (lf 3959857203) (lf 53332555735073) (lf 3408225)) (node (lf 1204243) (lf 1728707) (lf 139104127590605) (lf 117657408552976)) (node (lf 990895282853200012) (lf 14832771277) (lf 14020088513050138345532) (lf 16107462768)) (node (lf 483375) (lf 990909030104334484) (lf 3195179) (lf 125358687682646))) (node (node (lf 11074183301) (lf 1466519) (lf 59930162274341) (lf 3506535)) (node (lf 46730922074131) (lf 8412670172895966150788) (lf 132507192058031) (lf 14362001432)) (node (lf 53330676293649) (lf 16040714439) (lf 16913400032) (lf 524340)) (node (lf 4094009381) (lf 14967087323) (lf 3211583) (lf 138553766936676))) (node (node (lf 13356032135) (lf 68723570860085) (lf 1612345298024710182) (lf 3359091)) (node (lf 118208171532435) (lf 127008023044231) (lf 16175177937) (lf 14362591318)) (node (lf 29140078370853) (lf 15101206733) (lf 3383707) (lf 15033172032)) (node (lf 7449468967) (lf 68725718556749) (lf 3227975) (lf 7449468967))) (node (node (lf 13758505101) (lf 12819226783) (lf 2056427) (lf 3383707)) (node (lf 155037179789339) (lf 1695949) (lf 2056315) (lf 1597603)) (node (lf 56627600613383) (lf 14295916691) (lf 3522841) (lf 15436636262)) (node (lf 62126769446959) (lf 14832804045) (lf 3473749) (lf 62126769446959)))) (node (node (node (lf 873787397950718084) (lf 1466515) (lf 193520556703776) (lf 3514795)) (node (lf 82814444134824463330082835) (lf 55531042021381) (lf 9298240007368015970476) (lf 9664552976)) (node (lf 87421577519247) (lf 15906611405) (lf 16980598973) (lf 524328)) (node (lf 1433773) (lf 188022327492630) (lf 3178801) (lf 131955757547606))) (node (node (lf 1105927) (lf 4228358203) (lf 1603336999258325028) (lf 3342701)) (node (lf 46732801155093) (lf 56630687883271) (lf 1974385) (lf 876568)) (node (lf 123705863954577) (lf 8781650092566125265038) (lf 3219847) (lf 14362001460)) (node (lf 12685025453) (lf 14967070931) (lf 3375425) (lf 138553901154406))) (node (node (lf 22541666164743) (lf 68723570810925) (lf 130857387704518) (lf 3252619)) (node (lf 14429708439) (lf 13960265924) (lf 1007667) (lf 1294443)) (node (lf 55528088969221) (lf 16175079633) (lf 3522833) (lf 1925184)) (node (lf 16040468655) (lf 12839492372788973043788) (lf 3195211) (lf 16040468655))) (node (node (lf 96217938927759) (lf 11806208975238779502624) (lf 62129722662957) (lf 3506559)) (node (lf 14698111123) (lf 1695939) (lf 1007707) (lf 14362632278)) (node (lf 15503515783) (lf 8043744303020015894674) (lf 3227941) (lf 16107724912)) (node (lf 35737416605713) (lf 123710025195735) (lf 3408215) (lf 35737416605713))))) (node (node (node (node (lf 548883) (lf 62126769446929) (lf 122610245099679) (lf 3391835)) (node (lf 97316510998665) (lf 1597507) (lf 110016382146554406048989228) (lf 10939924496)) (node (lf 14832328845) (lf 5436448837) (lf 1135045110511911098) (lf 15435874339)) (node (lf 10920688686960707141640) (lf 1531270608053633044) (lf 3375401) (lf 125358553464916))) (node (node (lf 2483200005) (lf 1387141674136125476) (lf 1013431976714698912) (lf 3457381)) (node (lf 10403111059) (lf 13758931077) (lf 62129856897071) (lf 1335320)) (node (lf 8191210140627843104910) (lf 5436465223) (lf 210014909087806) (lf 15033172008)) (node (lf 1532079) (lf 118211594469526) (lf 3391797) (lf 15772418144))) (node (node (lf 4764917767) (lf 12685107355) (lf 1062975421309026468) (lf 3375473)) (node (lf 116558232961156) (lf 13893165191) (lf 1657386792662171728) (lf 1335454)) (node (lf 417827) (lf 62128917192721) (lf 3326211) (lf 1925172)) (node (lf 15906349229) (lf 1810525) (lf 3522881) (lf 138554572243056))) (node (node (lf 9740061023700435124228) (lf 16980091053) (lf 893035) (lf 3391869)) (node (lf 18143619768329) (lf 647245) (lf 2056419) (lf 426019)) (node (lf 125905692565637) (lf 5839167571) (lf 3277079) (lf 14362001475)) (node (lf 16040452239) (lf 14832853205) (lf 3178833) (lf 16040452239)))) (node (node (node (lf 1335429) (lf 132503030833297) (lf 1008928926708908190) (lf 3342685)) (node (lf 7674638256168252850316) (lf 811075) (lf 132507057823949) (lf 9664225296)) (node (lf 846764701211852940) (lf 7315497029) (lf 1711436586065690716) (lf 1335403)) (node (lf 1333091880732491784) (lf 120960574963908) (lf 3506473) (lf 131955623329876))) (node (node (lf 11074084997) (lf 1387141674136010772) (lf 8634112179769926238370) (lf 3408231)) (node (lf 7748434236364146507923) (lf 125908377247941) (lf 7449927727) (lf 548888)) (node (lf 35736342700049) (lf 14966989007) (lf 2072817) (lf 1925160)) (node (lf 3288703013) (lf 8255152219) (lf 3522869) (lf 15301697636))) (node (node (lf 11208351879) (lf 1548349) (lf 61029808136231) (lf 3482023)) (node (lf 1252013892092182534) (lf 127008023109831) (lf 1657386792527724592) (lf 1294403)) (node (lf 1466531) (lf 16174948559) (lf 3482023) (lf 1597504)) (node (lf 4228259887) (lf 53332555767885) (lf 3293509) (lf 4228259887))) (node (node (lf 1207006484530044932) (lf 4362592303) (lf 1941739) (lf 3506557)) (node (lf 1261025489527685128) (lf 745551) (lf 1859763) (lf 548899)) (node (lf 125355399856260) (lf 5839151123) (lf 3424537) (lf 15301640259)) (node (lf 26941189333009) (lf 15101305037) (lf 3375445) (lf 26941189333009)))) (node (node (node (lf 1597575) (lf 3557187603) (lf 193520556802128) (lf 3440993)) (node (lf 1543675923) (lf 1859779) (lf 139104127590573) (lf 123154966773776)) (node (lf 990895282450497676) (lf 15906513101) (lf 1711436585126035516) (lf 16912449571)) (node (lf 876591) (lf 120960574849172) (lf 3244331) (lf 126458199326806))) (node (node (lf 13221666949) (lf 1564839) (lf 1603340847750594628) (lf 3539303)) (node (lf 46732801122323) (lf 1630279) (lf 131407143362735) (lf 15033171992)) (node (lf 1297089473536073744) (lf 13893165199) (lf 3162371) (lf 548916)) (node (lf 7315234853) (lf 14832853203) (lf 3277119) (lf 15435915366))) (node (node (lf 7305658333200028598407) (lf 35738221977645) (lf 1612349146650951718) (lf 3391859)) (node (lf 14429642899) (lf 8486466157489704943750) (lf 1085498367919390896) (lf 15033679968)) (node (lf 55528357437477) (lf 16174948557) (lf 3178761) (lf 15301640256)) (node (lf 7449600047) (lf 12839366271999406669900) (lf 3293511) (lf 7449600047))) (node (node (lf 13758472325) (lf 35738356260913) (lf 1941613) (lf 3408255)) (node (lf 10671579283) (lf 1679555) (lf 1024123) (lf 14227767331)) (node (lf 10846892702916925472774) (lf 14698602707) (lf 3162395) (lf 1925187)) (node (lf 35737416605737) (lf 16980353237) (lf 3490133) (lf 35737416605737)))) (node (node (node (lf 1089541) (lf 12550824083) (lf 1585320401323032608) (lf 3539297)) (node (lf 10134659219) (lf 11953868503918561476612) (lf 9298226494919463764140) (lf 131951059927056)) (node (lf 122608365592719) (lf 14832738445) (lf 16980484317) (lf 548904)) (node (lf 1417379) (lf 1540278906820018198) (lf 3211569) (lf 138552827412566))) (node (node (lf 1543577607) (lf 4094124059) (lf 1603340847750348836) (lf 3162479)) (node (lf 46732801122309) (lf 12027664488512300269574) (lf 62129856946257) (lf 1925144)) (node (lf 15100813457) (lf 1712209) (lf 3227907) (lf 15033172020)) (node (lf 15906250925) (lf 16846151899) (lf 3408193) (lf 16107044971))) (node (node (lf 13745036271621) (lf 11658630518499585720364) (lf 130857387704486) (lf 3449251)) (node (lf 14429642887) (lf 114362498449544) (lf 811091) (lf 16107421808)) (node (lf 29140078338053) (lf 15101206673) (lf 3391763) (lf 16107044928)) (node (lf 12819226791) (lf 12839492374438441812044) (lf 3244363) (lf 12819226791))) (node (node (lf 113810124972175) (lf 1441187619047702576) (lf 68727060930637) (lf 3539327)) (node (lf 102815008776339) (lf 1794255) (lf 1007675) (lf 15033172003)) (node (lf 1035923583015338118) (lf 1744981) (lf 3309861) (lf 16912449603)) (node (lf 62126769446957) (lf 123710025195679) (lf 3424599) (lf 62126769446957))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14823e4c2b90735 0x197c30b47cb87ee 0x1f3e20c87cd8ade 0x1f4605e83d101d6) (w 0xe723e9c4f70a51 0x136c29447d586ce 0x188e33486228faf 0x17ec1d047d98c92)) (q (w 0x3bc3edc56b0aaa 0x1f7e05e82288fbb 0x199a3f0c6750bf5 0x1f9630a87e38cd2) (w 0xf4c3f3c4190a1e 0x18400447e98906 0x79c04047eb80ba 0xc7c1da83028fdb))) (q (q (w 0x117a18fc10f0226 0x128c29347ef89de 0x1fce3f0856a8fe3 0xffc18147f5873a) (w 0x138c1ce47f7880a 0xdc061801c8ff3 0xe123fdc38f0722 0x19d433947fd86ce)) (q (w 0xea2400c6650fff 0xe4a401c4010586 0x1f8c32448058556 0x2026263850f100f) (w 0x14aa296c4d90a59 0x14aa405c5550ce6 0x14c43aa480d8cee 0x1142408c761101f)))) (q (q (q (w 0x202c2de48138856 0x19d42f7480b84fa 0x14b422848158bf6 0x205e33485be8a5b) (w 0x184a40cc6630bb9 0x2076339881b8cea 0x1954272481f883a 0x19cc29446558aaa)) (q (w 0x16a2410c5bd0aaa 0x193c30048238cbe 0x19a42f848258c66 0x17ea414c615104f) (w 0x20ae1cd881b9036 0x1182416c5550b49 0x187430d482f8592 0x1074419c5c51063))) (q (q (w 0x20de40b85a6906b 0x149241cc2c9074d 0x197c2f9483b89ee 0x15442d6822a907b) (w 0x100c1d2483f8bee 0x210e26d85249083 0x19f2422c6610b61 0xa8c1c748478aa2)) (q (w 0x212e2df82849093 0x16f2426c2cb0751 0x16f4141484f8cea 0x149c428c6730aaa) (w 0x21562b280ce90a7 0x215e2e08823045d 0x1d8242cc2a3072d 0x13dc42dc75f0a5e))))) (q (q (q (q (w 0x217629585290946 0x148242fc6150839 0x1492430c3c708ee 0x19d4323486389ba) (w 0x1d02433c62d10cb 0x18442f148698552 0x21ae0cd82f30b32 0x166e0cd85490b35)) (q (w 0x10f2436c7d70735 0x186c20e486f89c2 0x128c295461b8aa2 0x21ce1fb839090e3) (w 0x21d61f383f50605 0x169a2b4c5490ad1 0x18742d648778cd2 0x20fc1c348798bee))) (q (q (w 0x189c32785f490f7 0x21fe21e838710fb 0xe5a440c2cb074d 0x220e15183f50186) (w 0x19ca442c21d0039 0x2144295484f909e 0xa12444c4a3110f 0x18742fb488b906e)) (q (w 0x223e27883a6911b 0x14a2448c6750c59 0x14041e2489389ba 0x225e20186c8912b) (w 0xe1a44cc3e90605 0x16640cd489b89c6 0x219643286728b33 0x227e295889d899a)))) (q (q (q (w 0x22861bd80fd0789 0x169c29484dd0455 0x228e2aa854b0ce6 0xa0c452c5bd0b7e) (w 0x15543168450914f 0x214642887f09153 0x1b4636386d10039 0x1fea411c8230cd5)) (q (w 0x197c33547fb90ea 0x22ae411851290eb 0x222c11748ad845e 0x13ca457c15b0406) (w 0x3141cb48b18772 0x741fa82a31167 0x1fec1b983750606 0x21661fa8858916b))) (q (q (w 0xa1245bc4f70a25 0x16417248b9825a 0x22f627b85109177 0x199a45fc4430f0d) (w 0x23061408817902e 0x169c461c6690b11 0x231e1e0840a918b 0x232609481210666)) (q (w 0xc0a465c2a90889 0x141427948cd86e6 0xe5c062801c919f 0x1fee3fd83f506ea) (w 0xe6a455c8ab044d 0x22d2468c5550bf6 0x53414988b5858a 0x235635f88d380aa)))))) (q (q (q (q (q (w 0x12c417988190c81 0x17fa40cc26f0c83 0x236633c88d78cbe 0x197429f48db8736) (w 0x237e004859711bb 0x110422281c50939 0xe6c271822a91c3 0x15542a585fb0b4e)) (q (w 0x56c0c485870b12 0x239632f858a91c7 0xbcc00488dd0bbd 0x1f963f2851291bb) (w 0x177a473c2b311c1 0x136421c48e98cba 0x23b646885ee91d7 0xf12477c3e90789))) (q (q (w 0x3ec47748f181f6 0x23ce24a844091df 0x6aa47ac4950885 0x2262132c26504ce) (w 0xdc191489987f2 0xc0c0d5801d0932 0x45407d80f90142 0x23de44c82650232)) (q (w 0xc0c00e85011141 0x226447b807500e2 0x10f247cc1391133 0x207429448fb82b6) (w 0x151e2a4854691fb 0x105a2a4c21b09e5 0x37435148ff9062 0x240e20985349203)))) (q (q (q (w 0xb92482c61d0c05 0x5ec44c490780d6 0xd1c09686810d46 0xa4c20b8419067e) (w 0x226635f8055029a 0x44c09581390101 0x1ae2484c6a301ee 0x146422088e391c6)) (q (w 0x2941c384f30532 0x8e411b89090162 0x17bc0b8821d0d56 0xd9c1cd85fb0aaa) (w 0x80c0a686bf04ca 0xd422288e29213 0x622471c0b1006e 0xf0c279490b82b6))) (q (q (w 0xcc28c8303022e 0xab42228441092a 0x8cc471890b0d72 0x5c415b82930d56) (w 0x80c484801d0d7e 0xf1c0bd86a904ca 0x15542c386131132 0x1ab4481839b0bf6)) (q (w 0x1540a682930d82 0xd9c16286bf08b2 0x235435982c90d6a 0x9e43e94899856e) (w 0x199433c84190a26 0x17fc2aa854d0c26 0xf44471c39b0bf6 0x14bc35686c309ee))))) (q (q (q (q (w 0xb2435a83671132 0x226646a86b3056e 0xf4427b836711c5 0x26604c80f291c7) (w 0x1b0c47182c90d69 0x1acc15b852f0d5a 0x13dc287490991aa 0xc7c0bd8264921b)) (q (w 0xe1420c80b1025a 0x17ec2aa85ef0c26 0xa4c20583c10736 0xccc35f814d0826) (w 0xb2435a83671132 0x14d415b88d50d66 0x13ca18fc9090826 0x102c1de85010466))) (q (q (w 0xc7c1e886c30592 0x116420988990666 0x13ca18fc8d50d66 0x102c1de83c18a02) (w 0x10fe0ad843e9133 0x235620c88330501 0xa02415c82b0831 0x1062484c229106e)) (q (w 0x205c28847e58fca 0x1442487c259050a 0x56c45f49118902 0x152c2d3822702a6) (w 0x243c14284770b7e 0x154c2ba48bf84b2 0x1e0a489c0f10aeb 0xd1c20e49158592)))) (q (q (q (w 0x246641e866a922f 0x11dc14c850f0716 0xe1248dc443088a 0x17dc289891d89b6) (w 0x16b42a685510cd6 0x14fc00445518b52 0x17cc1c245a98a82 0x8a433584e30a9a)) (q (w 0xe122f9c5510a26 0x17c22fbc36711da 0x138c1c248c39186 0x169c2f8822b123f) (w 0x248e0b8818a9243 0x3ba492c0f90249 0xddc467492780c6 0x2f412c85f2919f))) (q (q (w 0x24ae2cd86449253 0x24b619f847709ad 0x1642497c30f0a1d 0x24c60c685918aa6) (w 0x66a2a9c5530b5d 0x2f449048df91be 0x54c14c84449267 0x2f42f889330716)) (q (w 0x13742a882289267 0x24a412c80bd0aa3 0x24d638e871b1253 0xe1249bc5970335) (w 0x10da49cc50f1232 0x177c179493b89b2 0x24fe40b8516927b 0x199c1c184db0a25))))))) (q (q (q (q (q (q (w 0x19324a0c54b0be2 0x250e30c864d8c9e 0x15b24a2c05901e1 0x242a4a3c5a70cd2) (w 0x226c11549498406 0x8aa4a5c5a70be2 0x125c221494d817a 0x254614c8386929f)) (q (w 0x254e1c388270ad9 0x255629c85370011 0x15c44abc64f0b19 0x256e15b839a92b3) (w 0x25243e3836105c9 0x14dc29c85cb0542 0x18c06580090d42 0xa64012805900ba))) (q (q (w 0x252c07880eb079e 0x152c2b585871242 0x256c2fd85fd0aaa 0x5c439987610266) (w 0x2f41b3877f0e2e 0x25763f9839e9297 0x4e427983bf0249 0xc0c00e837b01fa)) (q (w 0x18c35082c5055a 0x152c2b680f10dc2 0xa6418d83870be2 0x56c3da84450886) (w 0x8e411b82330e66 0x1540a682930266 0x2f41b387c508b2 0x1e7c3a5894b02a6)))) (q (q (q (w 0x3f63b0831f0592 0x211e30188470a49 0x107426e839b0652 0xa84179815b129a) (w 0x14e42a085cb0bbe 0x32c00485370a7e 0x3ac1c3805d00c2 0x16942f7861301e2)) (q (w 0x4cc05e83670ad6 0xe6a4a5c3c9079e 0x2f42fb495f86ce 0xe824b1c3d112c3) (w 0x154c4a649658192 0x97c422863e92cf 0x75c19484bf0962 0x14940dc823d08ce))) (q (q (w 0x105c289850f0fa6 0x153430986650cf2 0xe6c2fd85ff0aaa 0x112c15b84f711c6) (w 0x253212fc36707a2 0x97a31fc143028e 0x1d4a12fc2b712c6 0xb2412f83d11252)) (q (w 0x3f412f873d063e 0x1d5a07ec31f0592 0x97e0a9815b088a 0x198c2dac5b504e1) (w 0x12a425582f30bba 0x137410a85250a52 0xe1c14c825f129a 0xf3c1e48735017a))))) (q (q (q (q (w 0x16943ad874d08b2 0x19e42fd85550bde 0xd9c1cd85ff0a9a 0x1cd212fc71d056e) (w 0x1d4c3af825f12c2 0x14bc18f82c9056e 0x56c3ca425f81fa 0x211605e89331242)) (q (w 0x21142a586150831 0x17dc09984590e4a 0x1efa422c0bd056e 0xa842c3894b1292) (w 0x2429b85390b96 0x32c06685a50c7e 0x941e7828901d6 0xe1c099856b01e2))) (q (q (w 0x24861b380bd0bde 0xd1c1a187bf05e5 0x155c2ef892100ce 0x14dc29f85390a82) (w 0x33401282890012 0x18fc1c3841d0196 0x17bc30980eb01e2 0x17ec2aa856b0b4a)) (q (w 0x5c415b83670736 0xf3c05e81330a5e 0xc0a29bc8450792 0x4541ac853981f6) (w 0x23de132813911ee 0x1704490c65f0add 0x1b524a5c0eb1267 0x25400e807111ee)))) (q (q (q (w 0x34407540958f36 0x107430b854d0ade 0x15942ef82f30682 0x14ec29f853d0a82) (w 0x18c34a80950fd6 0x1e6405e829300ba 0x25609987670df6 0x6ac07d821b0499)) (q (w 0x23d44a785190606 0x54c3ca86d50886 0xa0c0c3894904d6 0x15342a785c10b1a) (w 0x254078856f0ae2 0x1c941328203058a 0x14dc3cd879d02f6 0x21141e383cf0792))) (q (q (w 0x5c40a68293017a 0x4cc297845900aa 0x1c44428898812b 0x1b2c34588f711f2) (w 0xf1c19f8347058a 0x15543098419083a 0xd9c1cd85fb02f6 0xa4c39e87470e92)) (q (w 0x1540a68413056e 0x97c04a813308b2 0xc7c16480fd0a5e 0x12c4136892a812b) (w 0x3f6292852903ae 0x97e07889470455 0x1e1c27985190881 0x162c1cd894906ca)))))) (q (q (q (q (q (w 0x185c2aa854d0bf6 0xcfc16c841d0c26 0x14bc3c78751056e 0xc0c15284408a6f) (w 0x1e1c27985010a32 0x162c1cd894906ca 0x185c2aa854d0bf6 0x1e3415b82930c26)) (q (w 0x14f6297878f0ea2 0x1e3414988f90da5 0x14f420e83470d26 0xb143c188990a6e) (w 0x5ec11987230592 0x5c40a684130e76 0x14bc3c7845900aa 0xc7c04a87510266))) (q (q (w 0x2c41e383908a6f 0xa4c3cd88b48a7b 0xc0a2a7c055029a 0x13cc280851b1092) (w 0x107419f82e48a37 0x15541cb8613005a 0x742fd83c70546 0xdd41cd882b0606)) (q (w 0x4cc28d836506e6 0xadc149871d0e5e 0xbee17d87fa8b17 0x1ec22c6c8cd0a35) (w 0x1d1c3e084411292 0xbec2c6846f0eba 0x1f0217dc5870a5e 0x1ec43ae87471292)))) (q (q (q (w 0xbec15182a90b1a 0x146a17dc52f0b0e 0xe6c1b284f308ea 0x162c17d85550bf6) (w 0x8cc16482c50a9e 0x5c40a682b70526 0xc7c29b845900aa 0x146e159844485f7)) (q (w 0x14de25e82fb1205 0x15bc2a7c0b901e1 0x14fc2a680090fd6 0x165c20e85410c2e) (w 0x7dc07e819b0652 0x1494136826f117e 0x1d8c37b844b0fa6 0x13dc3a881330f16))) (q (q (w 0x14440f5892c8a7f 0x184c3328285083a 0x33429f45418b7a 0xe6c1d084e306de) (w 0x15042aa85fb0ce6 0x1d44099825909ee 0xadc39185370f1e 0x1cec18f845908b6)) (q (w 0x245417d80950f22 0x3dc0894095812a 0x14de469809485f7 0x8a429fc4dd0a25) (w 0x15062a585a70cce 0x10722a5c6610aed 0x23a2a6c3a11036 0x1d7429b420f841e))))) (q (q (q (q (w 0xdd410e84f28aab 0x15de07b80ae8adf 0x244c30f458b8186 0x22ca2c6c4190162) (w 0xd94155882b078e 0x1e6c2b784f3003a 0x1554099853708ea 0x116414982b7029a)) (q (w 0x8cc1648055063e 0x19d42c34095812a 0x116607d8112863f 0x139425881491255) (w 0x954111832903ae 0x1f4c23381b9097e 0x143c28984170a4a 0x199430986790cb6))) (q (q (w 0x180c33a865f0c3a 0x257c2fb85fb0bfe 0x88e1e884f706ce 0x143a29bc3710749) (w 0x9242794555878e 0x97428842498496 0x91c134424b8902 0x2060f08080848f)) (q (w 0x13220f0c2010509 0x7c4134c52510ca 0xcdc29c45978956 0xa4c3fb8129024a) (w 0x169e20184268a73 0x177e222831b0885 0x6222ffc299072d 0xbc17246178b22)))) (q (q (q (w 0x199e4a582848cb7 0x4aa33ac6750c41 0x3fe13980d301fe 0x8ac3f5c4e10871) (w 0x197c2d786250ff7 0x16be338866b0b92 0x19ca40dc4a30a49 0x227429246758cea)) (q (w 0x221632f8678908b 0x189244cc42d08c1 0xe8a43ac51110ea 0xe9a44ec37707fa) (w 0x143a459c0d706f2 0xc7c2fd48b589b2 0x1f5440a83848bf7 0x115c30e8634917f))) (q (q (w 0x19a431746038c06 0x234e19a84ba919b 0x23d625684af10d5 0x219e264886708a1) (w 0x192a47bc42d08bd 0x114c31884c90cbe 0x23e63ec84c88c97 0x1322489c4a308a1)) (q (w 0x180c1cd49158946 0x136422846038946 0xe2448c85149257 0x189228ac29b0906) (w 0x21f421b46258cbe 0x19ce416867290fb 0x2112416c8850c61 0x1fdc365484589ee)))))))) (q (q (q (q (q (q (q (w 0x18ca3fbc7390e8e 0x23342f846338c9e 0xc7e18f862c8be3 0x189a316c4790a21) (w 0x1f40f446278c9e 0x11dc14c832283d3 0x93607c824c8c9f 0xb8a442c2990879)) (q (w 0x128c3c448cd80da 0x134230492d8f1e 0x143c40384ce9297 0x151e2a3800892c3) (w 0x4a24b0c4f712c1 0x1ec048496380fa 0x202e251880a92d3 0x202a4b5c42b08a5))) (q (q (w 0x80434f480b8406 0x17242e3496d8406 0x1a0410286c08b8f 0x25c603f833c92df) (w 0x14aa4b9c4f509e5 0x197c3184975905a 0x25de216845c8c63 0x1d7a45fc367117d)) (q (w 0x17324bcc68d040a 0x23a615082f311d2 0x2023f6c33b0fd9 0x11d4283404f809e) (w 0x12e623884b88103 0x10ba16bc29305ad 0xa541be442f852e 0xad614882b486fb)))) (q (q (q (w 0x12ea0bfc14d02fd 0x11bc24d44bb88e2 0x1276237849c8937 0x5b224fc46f093d) (w 0x52c0b4416d8296 0x5be0a5816e82d3 0x234a0b5c14b02d5 0x119c245450788e2)) (q (w 0x122623384888917 0x5da243c467090d 0x5140bc4177828a 0x8660a3821882f3) (w 0xafa150c2890541 0xa2c16042bf8516 0xa7e144829e8583 0x592258c4690961))) (q (q (w 0x4ec29c41658286 0x14561ea85148a73 0x22469c46911e9 0x14ec00445458a8a) (w 0x262a180088a77 0x2722a1c55f0139 0x164c0cd409d8ac2 0x66e2ca819a8abf)) (q (w 0x8622b0c5a10431 0x176c17942198b46 0x16562ee82f28b27 0xbca2d0c5e105e5) (w 0x179417945a38bc6 0xece30383b285e7 0x13922edc65709c9 0x19a42a144e58cb2))))) (q (q (q (q (w 0xece33483b28a87 0x13922edc6690bb5 0x18742b944e58cbe 0x15762e4855c8ae7) (w 0x157a04ec5c90139 0x19842c9455f8cc2 0x14ee331853a8b27 0x16520cdc6630335)) (q (w 0x19742be45958cc6 0x160e32e85828afb 0x17522e4c65d0b99 0x19742b045cd8cba) (w 0x2632180088ac3 0x156a2d0c6430b41 0x18442bc455b8c22 0x173e30885ce8af3))) (q (q (w 0x18322eac6110bad 0x18442a245d78c22 0x168e30885a28a8b 0x15622dcc5bb0b71) (w 0xbf400e45598b76 0xa5614a801c85fb 0x72148c2910039 0x1de400e45bb8de2)) (q (w 0xa1e143801c8bbb 0x72149c2930039 0xbdc00e4297852e 0xc06180801c85ef) (w 0x722f0c7210039 0x1d9400e45e38ee2 0x181e3a7801c8bcb 0x72306c7810039)))) (q (q (q (w 0x1da400e46118efa 0x190e3ba801c8c3b 0x7232bc6b10039 0x1ce400e46598eda) (w 0x76348801c8cbb 0xc0a00dc01b0605 0x44181465f8dea 0x5e00b83028023)) (q (w 0x10ba181c7110cbd 0x5042dd442f82a2 0x16ee38785dc8283 0xa5a143c6f3050d) (w 0x1b942f0429782a2 0x178638285e28bbb 0x181a2f1c6f90bc9 0x1c6430645e58dda))) (q (q (w 0x183638a86108c0f 0x190a308c6fd0c39 0x1a9c32b461d8e12 0x195e38086588c87) (w 0x7232cc6e90cb9 0x56c3fd401d8d0e 0x56c43782268cbb 0x198615582948cbf)) (q (w 0x198e10b821511bd 0x19a6117822902b2 0x197e43b86230cbd 0x89a343c5410b7d) (w 0x19ac2a986250fd6 0x56c23c85110ce2 0x1d2425187428d23 0x16ac31384388d63)))))) (q (q (q (q (q (w 0x1a4411384d90de3 0x1a4426e847902b6 0x5742e5829e8d23 0xd0421c84370b26) (w 0x136427c83d107a6 0x19343168517099e 0x16fc2e186230fc6 0x1bd61018479050a)) (q (w 0x188c3f188b50871 0xdac1b488dc8df3 0x209c44d82288e13 0x15442f9471190ee) (w 0x5cc0ba88de8aa3 0x1c860b881888be7 0xbca39cc3f90229 0x131a3a7c341068a))) (q (q (w 0x13a41d3476588f6 0x107c43084ce8ed3 0x157c2d882628edb 0x16c6101828484c7) (w 0x1dc623384690991 0x1dd60a281430311 0x1404203837711dd 0x1df62ba86528ef3)) (q (w 0x159a3c0c61f0839 0x122a004c0d10012 0x10622b3c5a30c76 0x18241ee47eb8792) (w 0x4e434647fb8b26 0x21be16382de90c3 0x244a44dc3f31091 0x6c2f248b58856)))) (q (q (q (w 0x24a46fc011002e 0x25a2477c07100d6 0xd4404948f580d2 0x25a6038806b0022) (w 0x1b324bdc345083d 0x36c426497d81ba 0x25fe23c8436909b 0x1f0a4c0c3d1083d)) (q (w 0x260e233846d0a22 0x22024c2c4f70c59 0x10241d4488181b6 0x262627d8512930f) (w 0x149a486c4791219 0xe0a0e8c1cf03a2 0xe9a4c5c28d0512 0x18e4244498d81ba))) (q (q (w 0x6cc4c7c4670b26 0x82c2af859c9323 0xd2c2c985e68417 0x264e16483a28b3b) (w 0x17424cac1b30911 0xa24014829f0a8e 0x7a613a81e88ba3 0x24da4cbc46b0871)) (q (w 0x181a120c2410ac2 0x176a2b0c0df01ae 0x6c428b49998856 0x262612989889337) (w 0x3c24cec04708a9 0x1c224cfc0610176 0x262c1c2838b0536 0x262e022899c8e13))))) (q (q (q (q (w 0xf72183c307053d 0x16842d4860b016a 0xc4c037499d927a 0xc4e188899080df) (w 0x119c4ca859b0c79 0x11b423485249323 0x9b427f8528932b 0x268e18884369343)) (q (w 0x14924d2c2c908b9 0x265a4d3c41d0652 0x6c4288499788ce 0x9b414049a9890a) (w 0x24ee49d85109357 0x26a24d6c0390521 0xe124d4c48511d6 0x178204dc0b50136))) (q (q (w 0x26be008801b002e 0x63a4cdc1b31335 0x20e24d8c15d00c2 0x15cc07549b386e2) (w 0x25664ac818e936b 0x13644d349b781e2 0x26b60a589ac9373 0x237a4ddc0dd0475)) (q (w 0x13fc29348df8eba 0x26fe0b8823a937b 0x121a4e0c01b0525 0x12c24e1c5a30c76) (w 0x94c4d544b18c8a 0x7b40fb85988c8b 0x12d40bd845e9357 0x27161fb879e896b)))) (q (q (q (w 0x6c00880170c21 0x171c322479b8f36 0xb2c06f83a6938f 0x208641082809393) (w 0x3c24d0c9a110d5 0x15d44cf49cb9266 0x273e2818520939b 0x14924c9c3711325)) (q (w 0xb2417149d18942 0x230646088b693a7 0x1f924eac9cb0505 0xf1c2c649d789ee) (w 0x27661b883908b1b 0x237a419c8330831 0x2324edc4070812 0xf4420c411d823a))) (q (q (w 0x3c43e6841c93bb 0xb0c16589c093bf 0x6c00b860c9383 0xa9c17249e18f82) (w 0x24fc14249e386b2 0x279640b8284927f 0x279e16184090745 0xc0a4f4c06905c5)) (q (w 0xa5c149814f0782 0x278e03589e293d7 0x27b6034836105c5 0xb72217c473085d) (w 0xb724f7c2e30062 0x20a41c249f1856a 0x13dc42849f38832 0x27d61dc808090a3))))))) (q (q (q (q (q (q (w 0x27de16580df0751 0x14924fcc3790529 0x23a40ec419103a 0x12ea106c20d00fa) (w 0x12415f49fb8662 0xa842e7863a93fb 0xc9c228463b890e 0x280620e89ff8652)) (q (w 0x24c03d80710bc9 0x7f41424a038122 0xa7405d838a940b 0x282612c8510940f) (w 0x9a20b6c2a902d9 0xb5a134c4a309ee 0xb244594a0b8666 0x283e33e852a941b))) (q (q (w 0x252a508c64d0999 0x1f841ce494b8096 0x5fa509c4190c26 0x116e02a81e308b6) (w 0x5b250ac04d0bb9 0x172c150416d8556 0x125c2904a1792aa 0x12ac27f886a9433)) (q (w 0xe6c29585290656 0x117a50dc7e10ffe 0x283a50ec45d012a 0x10b42214a0f920a) (w 0x28862168440943f 0x288e06980d90bb9 0xe5a512c371074d 0x5f444c416d82da)))) (q (q (q (w 0x23f647e8418944f 0x1492514c42d1439 0x20942284a2b8952 0x10ac4bf48258742) (w 0x28b616482dc92ff 0x128c40d8865098d 0x28c61b8838e945f 0x289243ec87d070d)) (q (w 0x10ac21c4a3381be 0xf2c1b68a12946b 0x96c4cd8284946f 0x28e621684f29337) (w 0x1a424dac9b50b59 0xdc1c84a3b84b2 0x12845144a3d871e 0x290643c8228947f))) (q (q (w 0x290e06282ab072d 0x2692522c2c508b9 0xa2447d49a5885a 0xaa41c94a47851e) (w 0x292e0e281689493 0x27c2526c2c905c1 0x185c31549f193de 0x293e2a9862a8c2f)) (q (w 0x29461d28333074d 0x294e32a85a50451 0xc661c883190725 0x291a52ac671116d) (w 0x8041414a578c46 0x296e416845094b3 0xe9252ec5530455 0x14e1b883a300a6))))) (q (q (q (q (w 0xe9a52fc48d0885 0x1f642634a6180a2 0x2f41c34437886e 0x244a3ecc289051a) (w 0xe6a489c28f0516 0xe6a531c28d0516 0xdc444d4a65920a 0x29a6201884c94cf)) (q (w 0xe5a535c355084d 0xdd41c84a6d8552 0x29c60e4849c94df 0xe1a539c405084d) (w 0x96c4884a419482 0xfbc09d84269223 0x29de1f183c494eb 0x132a53cc2030999))) (q (q (w 0x9641134a7b8c9a 0x29fe40f852a94fb 0xb72540c3f7071d 0x54c2244a838552) (w 0x2a1e16282e2950b 0x8ea544c2a91461 0xddc1d24a8b84d6 0x11145258440951b)) (q (w 0x103a547c4ed1497 0x160c0bc4a9185f2 0x2a560e181689527 0x1dea54bc1690885) (w 0x96414049139226 0x2a6e03582de9533 0x5c008801b0bc5 0xb544fc4a9d8f1a)))) (q (q (q (w 0x257a4fcc3a9074a 0x13416b4a9f8572 0x2a8616e82e5066a 0x1f9e1e884f70fcd) (w 0x25c2551c03902d1 0x13dc40e497186a2 0x9944e74aa587a2 0x2fc2a349cf8356)) (q (w 0xf444a04aa7816e 0x5c00d86429283 0x5a554c6bf0022 0x2782555c34d06aa) (w 0x8a24f0c7c10022 0xfac42446638cc6 0xb02424c4ed07d7 0x51c53e4aad864e))) (q (q (w 0x19e42944a7d8286 0xadc1d044e589ca 0x18c10089d4955f 0x23de0bd88f693ab) (w 0x1c0a421c8430739 0xb9414c82a9087a 0x5240a183670dee 0x2ace03180f09563)) (q (w 0x50255ac2030ee9 0x2ade00880170036 0x232a55cc3711491 0x93c2904abb89da) (w 0x25d64ba8452957b 0x1c1a55fc4f71035 0x1c1e292881b147e 0x1b9a3fec3d10ff9)))))) (q (q (q (q (q (w 0xf9c55b4a3f94fa 0x1baa386c70d07ea 0x2ac251fc877147e 0x164342871306c2) (w 0x1dd40c582010406 0x189c2c48143028a 0x5240a386550b56 0x1b9c53e84f70b4a)) (q (w 0x1a1637586e3147e 0x110251fc31705c9 0x72424d4ab1862e 0xf3c4bd4ab78642) (w 0x2ad655a871292f7 0x18fe373863f0d49 0x18fc2d589570ee9 0x1bac37187130406))) (q (q (w 0x2b0634287170a5e 0x2b0e34285310e2d 0xfdc3e584e90729 0xa6423b824f0162) (w 0x10f421c82270456 0x1b9c0a48143028e 0x1854311861f0aa6 0x3941018186872b)) (q (w 0x136c115839d0dc6 0x154c3f087ff0e0e 0x51430f86130b22 0x1bac3738143028e) (w 0x1a1438b852f0e26 0x17fa562cac30dfe 0x8ac21e85ff8162 0x25242c488770c46)))) (q (q (q (w 0x5141ca8419078e 0x1b9c0a48143028e 0x148c2b384c8828b 0xa0c1a0830909fa) (w 0x194c20e84190e0e 0x164456287ff0b86 0x1dd4381858712ae 0x4cc3718203028a)) (q (w 0x1bdc38586ef0326 0x14bc38986eb1582 0x2b0c37f86850e2e 0xc241ee41458d4a) (w 0xc9c26d839a8293 0x86c1264193934e 0x148e43c8384872b 0x154c12c83d114a9))) (q (q (w 0x14cc31f87170dfe 0x5022b3c6e70a5e 0x276451e80c31392 0x154c33888b7078e) (w 0x14bc38b825914fa 0x1bec2b386f706e2 0x50637586e7028a 0x2c41c889e70e19)) (q (w 0x50c0a3822b0d8a 0x1b9c0a286fb06e2 0x1c4c10186ea8287 0x16ac4ab87750282) (w 0x2ad20a1c6e30286 0x5062d589570282 0x22f20a2c3d10aa1 0x1b8a0a3c47904b2))))) (q (q (q (q (w 0x1bda0a0c6eb0282 0x5060a081430c7e 0x29c20a1c82d1035 0x1f6435745678642) (w 0x1a1609789d48c7f 0x280a352c1af1351 0xbfc20846c58272 0xf3c179440d881a)) (q (w 0x10ac47d44118792 0x1b9e55b81188dc7 0x62a375c1630455 0x285a377c17500ba) (w 0x21e411746f78282 0x1bfe21784f28df7 0x1c0e1158a4f0879 0x1c1e07587f30fa9))) (q (q (w 0x14942a284ab0b31 0x8ac26e8217042a 0x1c2e0a0847d086a 0x1742386c7b1135d) (w 0x50407880ef012e 0x1c4e065839c812f 0xe6c06582b911b9 0xe0a38bc1410faa)) (q (w 0x1f8c41383d5125e 0x1f6626d8a2a8eeb 0x28123f9c6230cb9 0x11f44354879825e) (w 0x50421e8439061e 0x2376164889c917b 0x149247dc2ab1535 0x1764160492f89fa)))) (q (q (q (w 0x19c42e3827e9353 0x1f7e10a87de935f 0x275620e83090831 0x234a07ec14101f9) (w 0x50433448d38282 0x17ce0a085f28cd3 0x14ea4aac14112a9 0x5042a3453b8282)) (q (w 0x16a60a085a88a8f 0x16622a2c1410a89 0x5042cd45998282 0x24de0a089368b37) (w 0x66a2afc1410abd 0x504384419b8282 0x260a080088e13 0x21aa4d0c1411341))) (q (q (w 0x504120486b8282 0x26ae0a089aa8483 0x98a105c1410415 0x5044ce42638282) (w 0x17460a085d0933b 0x286a4c8c1411321 0x5043314a038282 0x5060a08aa68cc7)) (q (w 0x28163c8852f0f1d 0x285e25484ad0f75 0x5260a485a10c15 0x21aa50dc5450b31) (w 0x118a0fec59d03fa 0x28ae4d982c90472 0x29563ca815b0e49 0x29c60e281bb09ad))))))))) (q (q (q (q (q (q (q (q (w 0x19c2abc9550aad 0x5942a2857e80cf 0x24dc2c181768aff 0x29f61e489f282ef) (w 0x6c00880170cad 0x151c1794a9b8f4e 0x2ad62708452954f 0x2ade1bc80d70749)) (q (w 0xf1c1e885210d85 0x45c08d81189583 0x46e0ad822a822f 0x28f4016831505bd) (w 0x462561c2a30632 0xf5a0e3c1c9038e 0x15fa1ebc5930c12 0x15fe1138229004e))) (q (q (w 0xb7a29dc53b10a9 0x56c0c74855805a 0x24f42e682c0958b 0x2b2627b87f0958f) (w 0x11cc23782a90881 0x2b362ba80ec9597 0x1942567c48110d5 0x185c21c465191fe)) (q (w 0x23fe43182288c2f 0x25924d4c5471351 0x1f124b2c23b056e 0x11e426447cb8f96) (w 0x110c551844095a3 0x11cc23781a31547 0x287429987a695a7 0x68c108847308e2)))) (q (q (q (w 0x2841494ad58352 0x1ffc4364037806e 0x9643e5486d8fc2 0x1f2e2378475049e) (w 0x2b5e12882570b35 0x17ca41bc83704fd 0x62456cc215042e 0x21dc47282271362)) (q (w 0x243c2df85c1090a 0x13dc12c815b050a 0x1e9c3e287b10266 0x1194299852f15a6) (w 0x1ee43ae81eb0eee 0x68c108872f15aa 0x24a20d1c7470352 0x68c35f41a987a2))) (q (q (w 0x1ec06c80568347 0x155c0324ad580d2 0x2b6e09982828aaf 0x2b7627c83cd0a1d) (w 0x14ea56fc5f30311 0x1545194ae1816e 0x1545304ae382fe 0x2986253886a80ab)) (q (w 0x25aa572c2250509 0x28d218fc90b063e 0x16fc2f9862308fa 0xc7c05980b904da) (w 0x56c457880b050a 0x1cbc3d887cb0406 0x1ddc2328acb0e8e 0x11c450e87b90946))))) (q (q (q (q (w 0x4cc29787c108e6 0x14c43d3875d0d7e 0x187c26e896688cb 0xf1c3e5c419103a) (w 0x22bc0ad824f0a42 0x1cbc56980bd0f62 0x4cc232878d0e8e 0x28743dc84a30d7e)) (q (w 0x14c429787a70f82 0x11cc237847108ea 0x234c41d44658eba 0x1ffc32282850d4a) (w 0xf2c2e386230fc6 0x1f9430f86150c26 0x13dc3bb841d0fd2 0x28743dc86bf0266))) (q (q (w 0x14d426b833f08e6 0x11bc23881a30826 0x11943e2874704b2 0xf2c46941a38eba) (w 0x11c656987b088df 0x1a4439741a38346 0x1f143ae874704b2 0x1e9c29987c108ca)) (q (w 0x114a0d1c4710346 0x188c3188a350302 0x132413b87f088cb 0x1f8c323867b0c5a) (w 0x11e431788910c66 0xa12238c4f70946 0x11ec43544739066 0x272c142447588fa)))) (q (q (q (w 0x1cbe46d881a8d7f 0x9fa3a3c15b044d 0x89a3aecac9109e 0x12b42924777842a) (w 0x1e9e2af86388f1b 0x11523d8c2170011 0x113c0c547b98be6 0x55c0fb818e889f)) (q (w 0x874069858a8f83 0xa7421e458b86ea 0x9b44de47c582ba 0x16d60cd85b49017) (w 0x109a419c0610a89 0xf2c3a749cb86be 0x151a565c419083a 0x16a2569c0cb019a))) (q (q (w 0x9542884ae780c2 0x21aa574c86b09f6 0x1d3c20e4aeb8682 0x2a660998a9895db) (w 0x182e2d0860b07b5 0x9b42cc4aef861a 0xd9c3ba4af184de 0x115e0b884568eeb)) (q (w 0x206c579c4d908a5 0xd042084af58946 0x26fe10989be95ef 0x296216fc33f05bd) (w 0x2fc2d44a59826a 0x17406680ec95f3 0x2bf62a28af095f7 0x2b4c2a382bd073d)))))) (q (q (q (q (q (w 0x2c06578852a95ff 0x268e14d89a30705 0x20ea581c3af0ca9 0xf6a582c39b0656) (w 0x2ab41cd4b0785de 0x2c2e24285109613 0x62c0c781cd02f1 0x2c3e031818e961b)) (q (w 0x62a588cad30821 0x1a43624b138092 0x32c37b46c58bca 0x2c561cd828b019a) (w 0x2c5e29084f50a49 0x1bda27dc4fb0a21 0x2c6e0658b198512 0x1bda58ec1b5031d))) (q (q (w 0x9437b4b1f861a 0x2c8e2f989489643 0x11b4592ca090eb5 0x151410c4b2788ce) (w 0x95c0b0822e8433 0x2cae13c88929653 0x2c2a596c5b904e1 0xd7416e4b0b84b6)) (q (w 0xb042268654965f 0x1ffc17783af125e 0x113612984fa8583 0x33a549ca93126d) (w 0x104447485690002 0x61e4830d0d5e 0x63a067c17d08c1 0x1952010c021004e)))) (q (q (q (w 0x131a013c46d08d6 0x24da2b4c3270656 0x95c11741ef83de 0x2fc5704b3182aa) (w 0x13f41794ae18d5e 0x2cce29585290656 0x122259ac6af0a75 0x56c32e822f0372)) (q (w 0x2cde255852a8913 0x14a259cc07b00ad 0x107211ec4ff047a 0x7c449b4b3b864e) (w 0xc442454b3d83f6 0xf541e6893c967f 0x7be0fc81ee9683 0x7e612b825115bd))) (q (q (w 0x7bc0e685570315 0x7be35785a9126e 0x2c1a3bbc2550eed 0x7bc0c442e785ce) (w 0xe1a0f7c6af0be6 0x2c4a56fc385163e 0xfc0c54b078086 0xe7e583839f008a)) (q (w 0x111c019c0331529 0x8861108654888f 0x6aa32ac49702d1 0x68c47341ab8346) (w 0x9960d1826491cf 0x14e2470c1a311c1 0x68c00845398346 0x5e0d180168023))))) (q (q (q (q (w 0x25a200dc1a30035 0x68c4e049698346 0x2a560d18aaa9383 0x19620d1c1a3139d) (w 0x74c54949cf8022 0x2c1e00d86069557 0xd541a68a950022 0x6c00b89ce952b)) (q (w 0x2c4e32684c8939f 0x2c7e008801b0bb9 0x2d0e35180bd0d95 0x145a01dc0710075) (w 0x1374113451784b2 0x4400b8b06968b 0x94412b8598960f 0x1adc05e873e968f))) (q (q (w 0x2d165a285129693 0x2d2e36080bd0e91 0x1d045a6c0bd0d71 0x1cc03a849a969f) (w 0x3ba5a8c1190a42 0x3e40d5405b80b6 0x99408c811300e6 0x9d413981aa96a7)) (q (w 0x107402c82de96ab 0xfa446f42df81e2 0x2d660e3852096af 0x2b7a1d9c4f90765) (w 0x5c58f4b5b8056 0x2d7614e8aa6963f 0x2754569832705e5 0x38c05d841d0fd6)))) (q (q (q (w 0x36432b4b5f8516 0x34c3214b6181a6 0x209c21589a296c7 0x13f430549a38c46) (w 0x6aa5b2c2b91036 0x9fa492cb55124a 0x12ac2644b6783a2 0x2d541328b5896d3)) (q (w 0x139c277823b04ea 0x2dae13c822e96b3 0xc3401584330ded 0x117a219c3870456) (w 0x250c2664b6d8a0e 0x2dbe06685449287 0x20c43ea8b5f0735 0x18b25afc367120a))) (q (q (w 0x20b44b5462d900e 0x182e14d860a900f 0x194a495c4a31255 0x7445b44b718b8e) (w 0x2b36566860483a3 0x21f25b9c1af0991 0x2b3a43ec29b0622 0xfbc00d4acf88fe)) (q (w 0x12844bb4b7587c6 0x18cc33e852c96ef 0x12b41cd8601120a 0xa94224452d8572) (w 0x9bc5b34b79891e 0x8bc59481630cc6 0x16fc33b85f90aa6 0xb725b3c3870e22))))))) (q (q (q (q (q (q (w 0x7d45b44b7b856e 0xb9419682d696d3 0x8842f74b7d85c2 0x2092110c38710fe) (w 0x1f843ea4b7f8572 0x9bc0bb4b818b4a 0x2e1609a834a9707 0x2e1e06980d90c0d)) (q (w 0x21aa5c4c4a910d5 0x121a5c5c3d5079a 0xd1c20f47a78f4e 0x2c2420b4b8d8262) (w 0x1afe10386be9613 0x105a5c7c2750475 0x9f2414c3851052 0xae4553427d84d6))) (q (q (w 0x20b44384aa7857a 0x2e461a384cc905b 0x2b7c5c9c02b070d 0x2e5643b88270456) (w 0x2e5e09a82070505 0x8a4115825702c9 0xe1c305838482cb 0xa6c5ae460b904e)) (q (w 0x4d441a8b9696bb 0x29f45764835868e 0xd9c12b82790b36 0x13741108b669733) (w 0x85c5ae822189c2 0x24dc23d8b6896cf 0x1bac2a385a905e6 0x17e412b82510aa6)))) (q (q (q (w 0x29065ae83871482 0x2d761c38aef0709 0xe1c1c2829d1621 0x7d42674b9b86ce) (w 0x12a42eb8b00973b 0x2902580caef07b6 0x182e5b3860b0c92 0x2ca42198af109c9)) (q (w 0xe1c14e8545070a 0x1f84160839a8867 0x2b4c2ec84330b4a 0xd9c1c38385053a) (w 0x13f406680cb017a 0x1bac57e85288583 0x17bc2a987ff1652 0x32c05e82c10bf2))) (q (q (w 0xd22160c4fd019a 0x12ac443889f025e 0x10ce2cc8af103ea 0x2c04254825711fd) (w 0x19f41c3830d15de 0x2e042fe8905104e 0x2f41b387d5117e 0x1bac588841889cb)) (q (w 0x17e441385530c2a 0x176609980bd1736 0x1662520cb3b12bd 0x15141288435173a) (w 0x1bac114894d070e 0x154c413864d1652 0x107430f86150c32 0x2f41b385d90682))))) (q (q (q (q (w 0x176606680cb0266 0x2bbe06680cb1641 0x12a41a0881f0a49 0x29f42ec84dd16ce) (w 0x4cc38380cd06ce 0x2d6c11745d9817a 0x207e43b88270e22 0x245a580c2850b7e)) (q (w 0xd1c1038943026a 0x2d9e1378b9896b7 0x28725abc3f916ad 0x20fc1c249d193a2) (w 0x79c4648898907f 0x176c27e8aa6973b 0x1f5441285fd1346 0x1cba2edc42b06ce))) (q (q (w 0x268e26e8217154e 0x249a5cfc4e108a1 0x131420b49278262 0x189c30a818f0cba) (w 0x17d441385910aa6 0x1f2c1c280e70bf2 0x12223e5c15b017a 0x2aca244c8770c46)) (q (w 0x245c3e68ba18262 0x205438b49178262 0x27cc4cf83cf15be 0x205605e836714fa) (w 0x5cc27f8b2d0e9d 0x206c438892f082e 0x22443ff861515ea 0xd9c1c285ef104e)))) (q (q (q (w 0x138443f4b2d8946 0x2b3656687d49747 0x2c340c785831679 0x253410a8b3c974b) (w 0x2e9e2c88553031e 0x1972076c95901d9 0x17e42fa85530c4e 0x2e9a5d4c38512b3)) (q (w 0x2eae4d485cd02b2 0x19f41c3870b0cb9 0x1742a988270c46 0x18142fe890500c2) (w 0x2f41b3839d159a 0x9842d485b2975b 0x19740dc8215053a 0x188c117894d070e))) (q (q (w 0x19fc33b8553104e 0x2872130c15b017a 0x14943ac85b38942 0x2ebe27384f51036) (w 0x39c2c884c1031d 0x27cc3e585f912b2 0x1f2e0ad80bd070a 0x131c26e89670ca5)) (q (w 0x2e6c25483410a4a 0x2eb40ad80bd12b2 0x2e6c192840a92cf 0x4a4090888d01f6) (w 0x8bc13a807d0b5a 0x11dc290824f04ca 0x2ebc3e583c712ce 0x32406680cb04c2)))))) (q (q (q (q (q (w 0x14241cc815b175a 0x1a3420986ed0e9a 0x14bc3af891710c2 0x2f436683670e3a) (w 0x152c07a42618d5a 0x2742e58229047e 0xe1c56f82a1042e 0x17f4030805d104e)) (q (w 0x2e041e783c90c0a 0xd9c45f839d159a 0xa64220409d817a 0x2ebc33b8827070e) (w 0x1d7c1b384e70a32 0x56449140f58a5e 0x1d644d485911132 0xc9415b85f901ce))) (q (q (w 0x17dc1c289f3165a 0x1d3438e83c716ae 0x32c0668367017a 0x28bc586423f8d5a) (w 0x25342c1841509ba 0x16442a98ba701e2 0x9c22a5c0bd0aea 0x217426484ff039a)) (q (w 0x16e4251881b15ea 0xe6c2b48411158e 0x181431b86530cfe 0xf241e7874d06ce) (w 0x152c0ac86f68b07 0xe1c1e78aef0b06 0x32c06680bd070a 0x160e3a68367013a)))) (q (q (q (w 0x2cb458480e71755 0x32c06680bd13e6 0x152a2dcc3670736 0x1044569806102b2) (w 0x18541cd85690b72 0x17d441387e10c9a 0x3342c185f90bde 0x152e3a68367013a)) (q (w 0x7645ac806b152d 0x102c197808d011e 0x48408280fb0206 0x99c13a807d0252) (w 0x152c23b852104ca 0x27406480f5047e 0x1a3443082610eae 0x1b34297875f122e))) (q (q (w 0x1bb43a6871d0732 0x203c20986ad017a 0x1741a0899c81eb 0x284c20e897b0fd6) (w 0x15d405d836701de 0x1f543f086130c0a 0x1d6c07a87348207 0x8fe12681aa81eb)) (q (w 0x2e72130c3391249 0x98425d440b82f6 0x102e5aa840b04c3 0x148e05f85230dd5) (w 0x148a2a5c1e71191 0x148e05f829d1746 0x15a622086550889 0x2bd22c1c615082d))))) (q (q (q (q (w 0x23da2dcc8910ffe 0x1fc04641dd83ba 0x8ec0bd823e8beb 0x6ac2a58460847f) (w 0x152e10d82330fde 0x23ca32ac947045d 0xb1454d46f7854a 0x8fe5aa823e8f97)) (q (w 0x265431f8b3b1735 0x1ffc44688310736 0x1c1c2d285ad0fc2 0xd9c0ad80bd045e) (w 0x12cc522480f8266 0xe561ca81aa90bb 0x218605e813313e5 0x28d2479c84f1125))) (q (q (w 0xf2431388f7931e 0x85c115883f0b56 0xa7412b825103de 0x10ac0ad887f0536) (w 0x15144d5831e83df 0x33406588d30be6 0x1c1c53e825704a2 0xa6c14e8133101e)) (q (w 0x10ac1b3815b10fe 0xe141e4898e9247 0x21dc41386230cba 0x1f2402381ef0b12) (w 0x21fc14d85090736 0x95c215836702b6 0x85c4aa41ef81ea 0x18cc11586391316)))) (q (q (q (w 0x17f430085530912 0x1226215815b0c0a 0x1f04142813500c9 0x10444c783130ab2) (w 0x294c41f8a3509fa 0x85c4ab86270b7e 0x8bc29d85ab10ee 0xe6c3e481ef008e)) (q (w 0xa6c14e85090912 0x10ac1b3815b10fe 0x263a032c0f51246 0x197412888d316fe) (w 0x154c311822f1662 0x22fc30285fd0792 0x21fc14d80650faa 0x56c07a850906ce))) (q (q (w 0x6ec22140658856 0xfa429041ef9546 0x8543dc43138a02 0x9b44694489842e) (w 0x4a229dc5290a4a 0x2cc4334455996aa 0x1ee61b38ba88cbb 0x17bc3ff8b2b13e5)) (q (w 0x155a3e0c367070a 0x16444a4818f0082 0xe6c4158605026a 0x155e101815b0d5e) (w 0x11c48585fb0739 0x80c2ab89a90092 0x1f0441f49238d5e 0xe142fc8553045e)))))))) (q (q (q (q (q (q (q (w 0x267c56f47c186ce 0x19fc33b8575104e 0x139c27a89d0928f 0x262e02387d492cf) (w 0x19a24c7c6490991 0x554023899d8aa6 0x1f042fb88bf0bf2 0x13322fbc367070a)) (q (w 0x248c1a084a90ca2 0x23e451a49238406 0x192e0b8864a91f3 0x6ac25d80730be9) (w 0x2c422fac13913f6 0x31c4f0801f064a 0x72408a80a101f6 0xf1c1bf849b038e))) (q (q (w 0x274624c877b0f7e 0x12ec41383251735 0x139c4b38a1d0cee 0xf1c0ce89d10a42) (w 0x27463bd87bf0f66 0x152e5aa84ef0a95 0x8ec28c817b0345 0x2d540d1c54b047e)) (q (w 0xf1c298839913a2 0x107228cc7150192 0x9bc30f886b0686 0x1a7c5d086850aea) (w 0x95c12885190272 0x1dec36f880f049e 0x29f438387b30f7e 0x3d443083cf0266)))) (q (q (q (w 0x19d44cb451986ce 0xa3c43f4685932a 0x56c34285d90512 0x25a4063428f86ce) (w 0x72408a80a101f6 0x28609c8499037e 0x1484050854b047d 0x93c063c13916a2)) (q (w 0x1a644b38b010db2 0xa3c382876f128e 0xdfc28c8203122e 0x21841e385310732) (w 0x32c06680c906ce 0x8fe07a81330e0e 0x1efc3bd80650f75 0x13745ca40658f66))) (q (q (w 0x251c40a881b0ada 0xa3c3d7876f0f5a 0x32c066836700ca 0x8fc07a81330e0e) (w 0x2d6c1378b8880cb 0x47408a423f906a 0xbdc1908317005a 0x28406c80d30936)) (q (w 0xdfc5608b51018e 0x221a050c6a7078e 0x19f4250883116ce 0x9442738967143a) (w 0x47409c80a0823b 0x95c128823f0d02 0x1abc1cc88af049e 0xf241e786850406))))) (q (q (q (q (w 0x47607a815b0f82 0x28444f84e70b65 0x1054096824f04f2 0x2b1a050c1350d02) (w 0xe6c1cf84cd0952 0x16ac3f089570c9a 0x1054050822f0b4a 0x1abc1b38399023a)) (q (w 0xf3c36086850406 0x3d40ad87c10792 0x19429886a30896 0x2a7c13688bc8143) (w 0x16ac3f08a030c4e 0x11f44d1822b0b4a 0xc7c47c829d02e6 0xd9c21584a310fe))) (q (q (w 0xf241e786850406 0x28435d815b0f82 0x3d403286c10d5e 0x1c2a032c0650d72) (w 0x17bc11085530ffe 0x1ee441f85230bf2 0x2860ad8367070a 0x476031812f136d)) (q (w 0x17b430782e70865 0x32c0668ad30a8a 0x26c446183868443 0x154c594423f853a) (w 0xe6c10a86050442 0x182c4d482eb0582 0x2b4c050860f05ce 0x14245d680cd0196)))) (q (q (q (w 0x80c11f87a50ed6 0x8861b380f50f52 0xd2423e8af1113d 0x183c43e88f905ce) (w 0x128c05085450bda 0x3340658ad30856 0x47411f8bad0442 0x1e943b5850906ce)) (q (w 0x1ea40ad80f50406 0x8862a28b468143 0x1943d080a10d6d 0x1802032c52f0a62) (w 0x1d3c1ce84a91422 0xd9c0a08ae10822 0x2861e480bd0d5e 0x5062c485fd073d))) (q (q (w 0x19e42c888d7073d 0x12ac5c4423f8cfe 0x136411f8525051f 0x197c21e825704a2) (w 0xf2405081410c46 0x80c1b38381079e 0x2f4357815b0d0a 0x176c10a85988143)) (q (w 0x1514570817308fa 0x128c15e831f11f2 0x1a1405089230aae 0x1abc05b80bf06ce) (w 0x2d24101815b017a 0x2d3c29880f51696 0x1762032c52f00ca 0x1ca4398871f0e5a)))))) (q (q (q (q (q (w 0x19435480f50e4e 0x16fa032c52f0a62 0x2c0414282890e22 0xd9c33380cd0196) (w 0x125c5aa83948143 0x168c578423f8a42 0x259c2928529142e 0x13d40998947132a)) (q (w 0xa2c476863e8583 0x28a435d42e786ce 0x2bf218bc4a10946 0x80c1418395933e) (w 0x1e8a1cfc5750b8e 0x9e4438852b16ee 0x1ffc1cd82b7073e 0xd9c2fc85ef0fc2))) (q (q (w 0x2b32219c7a50ed6 0x17f224bc0cd00ba 0x13941ce83b10a86 0xec610b80cb117e) (w 0x2d942b4842d0f45 0x2b7c14c830d003e 0x16b44468385070e 0x9fc1cd826f0cba)) (q (w 0x207c2df85fd0cee 0x14241b3876b0f4a 0x126e07a82030862 0x13960ba82bd0c05) (w 0x15141ce8af1141d 0x2dc05f836715c2 0x61a28cc0bd0d5e 0x11401f839b0bf6)))) (q (q (q (w 0x218c1134045808e 0x181448285530cfa 0x2b8428c839d02aa 0x102a291c0bd06ce) (w 0x18144a785c71172 0x11c022839b02a6 0x10b420983990192 0x2d8c20545299452)) (q (w 0x54c222894f055a 0x149409684dd044e 0x171c2a9867d050a 0x14a41ce8605120a) (w 0x139435d842d1452 0xc5c3518523007a 0xd9c1cc86bd0d4e 0x3d41018413017a))) (q (q (w 0x187c26e89a68817 0x267c2b68575172a 0x72c4d08b470a8a 0x93c12b82c1047e) (w 0xf3c1e387bf0e2a 0x10c4099894710c2 0x15b41ca82808583 0x28440f81f70b7e)) (q (w 0x29f436f80cb0582 0x1b040998497013a 0x1efc173843106ce 0x5644db409d81ea) (w 0x17e41c38adf15de 0x95c4a38995073e 0x1c1c05083cf0196 0xd9c0998861092e))))) (q (q (q (q (w 0x1aea160c20305ce 0x132c54f84771442 0x620a82990002 0x19341c283870faa) (w 0x19e433d882711ae 0xd9c443852b0cee 0xe5618b86bd0862 0x1d3c30c8b3f14f5)) (q (w 0x2e6453e89f30c72 0x9bc13c855f0b36 0x95c173850906ce 0xe6a1cfc0f504a2) (w 0xe5433c88d71316 0xe5618b83670a56 0x1f541c380010509 0x1f84326888d0b7e))) (q (q (w 0x16942d585ad10ee 0x17dc18b83670cba 0x1af4101839504de 0x617384310582) (w 0x24142a9867d11fd 0x1aec294839d0c0a 0xe541cf800109ca 0x1af435383170d46)) (q (w 0x274160820306ce 0xe1a000c0f50862 0x15ac2f780f115de 0x242204ec70706ce) (w 0x1ffc501889304ae 0x9dc5c4839e8583 0x9bc13682e704ae 0x166c576439581ea)))) (q (q (q (w 0x207c0ff8615073f 0x9b413783950142 0x334065809d0582 0x218453e8707079e) (w 0xb9c07a83670266 0x439687310d52 0x7c2b440018862 0x10cc1c38adf0532)) (q (w 0x1dac21880f506ce 0xec204ec727092e 0x28607a850906ce 0x11dc251864b0475) (w 0x14843d18b6104ea 0x10b41e3801f047e 0x2b7c27384ef0852 0x95c219809d070a))) (q (q (w 0x80c3808367049e 0x3d436b8727092e 0x10c43b587a50142 0x1adc24b80a10936) (w 0x1ea439387a50ed6 0xe7a000c5310002 0x14ac497826f04f2 0x1f8448286130cfa)) (q (w 0x94428c8045073a 0x1af418b822504ae 0x2f435783670816 0x2d2c35480f50406) (w 0x45a48001017a 0x629780650a62 0x106420e8ad315ed 0x248441880eb133e))))))) (q (q (q (q (q (q (w 0x3ba022c5c10b8a 0x2c74578406580ba 0x39414182850a8a 0x40c2e2858f019a) (w 0x4cc5af80b50176 0x27607a82030a12 0x98c09c81ad0345 0x1d143748509078e)) (q (w 0xd9c1cc89f3049e 0x1c5a050c5310e7e 0x26dc32380610fc2 0x98c0dc81b50992) (w 0x1d0c4f983cf0792 0x9b413780a10d62 0x324141828504d6 0x1c1c02286cb0d16))) (q (q (w 0xd9c0998917092e 0x80c39b87450a12 0x14c439f874901ea 0x27435540458d56) (w 0x1d2439b8745008a 0x438d85310e7e 0x5ec5c740018a5e 0x2764978b5c808b)) (q (w 0x1dc2050c92f10d5 0x2a8a07ac99510ca 0x7d45a34103835a 0x6d62528a608347) (w 0xfe41ac80750645 0x7e211fc495054a 0x20dc11741f9844a 0x98e4798908844b)))) (q (q (q (w 0x2b605683c306f9 0x1ffc43b88930451 0xb0613f85bd0b7e 0x26a2173c1b31321) (w 0xa2c59043178516 0xec605e8ae0872b 0x2b1a1e1c28911d1 0x119c567440b8516)) (q (w 0x11d623384748867 0x6d224bc28b154d 0xdb453e41b588d2 0x132e1458b328937) (w 0x22f207ec99501f9 0x840fc44e5932e 0xe56021839483f3 0x1152265c9950995))) (q (q (w 0x13ac11d4519892e 0x12a425183168a47 0x150e57882828a53 0x155e5aa89631249) (w 0x161a2c7c1590455 0x17660ad85891146 0x221a131c2630501 0x2bcc3f845db8956)) (q (w 0x17de15e8b348bdb 0x17ee0ff81f50b35 0xc5a300c34d14e5 0x9ac2954603864a) (w 0x118c27784a10476 0xe7415b80c908c2 0x182e3f087ff0736 0x1c8c30f815b14b9))))) (q (q (q (q (w 0xfdc20c87870e76 0x994290460f878e 0x14944d388188c33 0x19fc4ea89950fae) (w 0x18fe14684db0c3e 0x180a12fc15b04bd 0x183c4158a9d042e 0x1cec1e383e907f2)) (q (w 0x1142fa46038002 0x139c2758503143a 0x3aa063c413018e 0x31c06484eb8fea) (w 0x31e22583990c06 0x16b4281c74f0c35 0xdb41b7822b0a8e 0x1a4c36980c709c6))) (q (q (w 0x93c02c805d00c2 0x80c45789b7023a 0x1cec391878f02b6 0x43c387630f16) (w 0x2b6a063c52f0266 0x26d41154603914a 0x3f2307c2170196 0x8ac26e80fd934e)) (q (w 0x21dc3ff861f1662 0x56c2b6856b0aea 0x26ac57886028c37 0x192e0ad825104ae) (w 0x9b443b89ab1095 0x15143258263045e 0x186c0788afb00c2 0x56c307877b0f7e)))) (q (q (q (w 0xf74415461b8266 0xa2c14682e905e2 0x17403085d70a8a 0x22bc34289b70c96) (w 0x56c307861b0406 0xba609980010a12 0x2bc45a3888b1661 0x183c301854504de)) (q (w 0xbc6030805d0266 0xf7657885db0b31 0x13ae1b780cb09d5 0x2bc41ee82510581) (w 0x18417881550a8a 0x4cc275820300ba 0x182c0be85e08583 0x1b9c1d680c3018a))) (q (q (w 0x14842cd813905e6 0x9bc36c83c70682 0x275420e824f04a2 0x259c14282830832) (w 0x1ffc2e2861f1662 0x15ac2b9857510ee 0x80c3d7876f0ada 0x95c1ee42f18f66)) (q (w 0xb0407845db84a2 0x1ecc48b869905e2 0x112c174876f0f5e 0xdd42bb42e98266) (w 0x8ec0be85dd0186 0x141c23042f19446 0x152c1198a1d033a 0x4e451182f109de)))))) (q (q (q (q (q (w 0x180c344826b0d92 0x104c00f802300be 0x10c3ed80ea8a97 0x152c2a24043819a) (w 0x1cb438f81330bb6 0x256c231454b8e62 0x9cc11b88d70bea 0x224c02282f10cf2)) (q (w 0x275426542738426 0x1f843ff88310736 0x9cc37585a50b5a 0x19cc3754273803e) (w 0x9ca178c4e30fae 0x7c17886c91446 0x2d1c2cd86890a8a 0x152c0fa820704ee))) (q (q (w 0x1cb438f825104ae 0x10c02c84eb0e62 0x198a00fc1330732 0x9ce594822f02c6) (w 0xd0426181ff0141 0x16fc4ea841d050a 0x16b443b87ff1062 0x9b413782730b4a)) (q (w 0x4cc021801f04c6 0x7e398872d0e3e 0x2ab4021c3ad0735 0x176a050c5d50b46) (w 0x3341ce42f18346 0x2862d180a1075a 0x2841788af104c5 0x10644ea841d0682)))) (q (q (q (w 0x21dc3f0861f1652 0x3c42b6856b0aea 0x1cb43948731003e 0x4cc22582e90e3e) (w 0x132e43b87f2803f 0x221c2de852910d9 0x9822a5c13315b6 0x182c50e817b0472)) (q (w 0x10ea130c4df0852 0x188c3c08261060e 0x16242c385910272 0x6b423e81570312) (w 0x9bc57886cb02f2 0x25542c285cb0a96 0x112c02e80610a8a 0x80c39b87450266))) (q (q (w 0xd0405042618e92 0x1db420c89d507ba 0x193430f8967047a 0x15d40ab87e10ffe) (w 0x3c44db856b0ae2 0x112c000824f04c2 0x13ac10187370e8a 0x1d2448b868b0266)) (q (w 0x1d3c18b8042847b 0x26c420e8ad30682 0x3343f088e51062 0x11cc2de85c10b8a) (w 0x13ac11e82850cce 0x1d143a087370406 0x31c00f87490e36 0x7e29781330896))))) (q (q (w 0x1b9437482e90bc5 0x7c00c800f002a 0x1ea200fc52f0002 0x151417840438a62) (w 0x14c445787a50ed6 0x183c4db805d00c2 0x1e82063c20302b6 0x235c557423d8a62)) (w 0x14ac19f867905c6 0x261913e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(4,3173137230899041058820),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(15,626467483756637358542324703252),(16,1333091880732368901),(19,227056332455986),(25,1351821),(27,7342691439533838475398),(29,7231862348606625349765),(33,139104327958624),(34,1040429382202810518),(39,113260906021007),(41,122060220833927),(42,118211594215559),(45,10330320810210796642311),(50,10330361346455935041543),(51,19948751844240868136501252),(55,1207015830378881028),(64,138555311210682),(74,127006949040225),(75,693271812246240726328182636550),(76,155035032051733),(77,12544200348019135275027),(78,520007951360306000798161105686619610431508),(80,551314261058928101830060188649189190156313),(86,117661972979867),(99,344384532718191267714536266888218079862804),(103,127008761233543),(118,14508622630532926236950536),(122,7584178224),(126,7748752015258965038000572410986528),(127,999901932284960910),(129,129757741858861),(139,8228238752157246062732),(141,11363649242107862130708),(142,19646815640836177815306257),(160,15348082927576656674823),(161,197370525392999),(162,4612122914324513988628),(163,14020088508101866037301),(164,2515281262251981731508037960171586),(178,6247705145133200958469876819853316),(180,11544076420),(181,15302230181),(182,990909027553943700),(183,15302172804),(187,32038674249289998237229062),(188,1324114368627269638),(191,126455515504774),(201,945892588104166460805685567520),(205,1769972931565568044),(209,122105677222655503727239217),(212,4612122914324849532953),(213,102266259734690),(218,279808000370424893023302664236),(227,1067474069577007252),(232,14094969864054763257903),(238,127008962388143),(240,11806208974137992675345),(244,8781442908838572581009),(247,129757741858993),(252,402911936794586907784554544737503779397650),(254,152464114477142015958780054190553332850734),(261,277330607695589446404865884176),(262,72845455265533977341075596),(263,72845455256526777146785932),(268,19949416080169151068422148),(272,2150098845719558045365482201071620),(273,37782695435645196773670965),(274,19647332235247981995261972),(286,139103522553952),(287,139103590523025),(288,32038858743756181790359570),(291,138551150084251),(292,124258908332187),(293,14020088513050473570349),(294,9224227824150620029087),(303,250079908047615781915729231880),(304,41107647326501842226380822),(305,2398355985748044546068),(306,139100905914530),(308,563012083076882480),(313,51177428023221085793878941840464576518),(318,11806776430441095626784),(323,80273342496835),(327,279808000481105357465559973932),(328,887298196832829572),(329,896305396087570564),(330,950348591616016516),(331,124804368744580),(335,1459212463857246212),(336,1459221259950268420),(346,1026937276964839556),(351,1468220762757849094),(352,153825244086817488691483324377709309755401),(363,1035945575865442438),(367,871594419770074149615621578772),(371,37480832969660160073408558),(376,122105677222655503727239200),(377,15053020595190753755202),(379,923326993851793540),(381,8117414157133750108307),(382,932334193106534532),(384,986377388634980484),(385,119860593524899),(393,139104060399804),(395,3763487110841554223108),(396,117112082899092),(399,33249260523574189116170278),(446,981902380739747986),(458,3689691127350883926025),(463,58488323989294119146862892459881758752),(472,382835106928304134),(473,15385147558010829815834),(480,1139534965237235890),(481,32040223973969267557703684),(491,262472305979671137239970709570),(501,123709354033357),(517,32040297760945562395926534),(518,123160269340830),(520,123314344747336099095494722),(535,15436906723),(537,309519165997544756919495245870),(539,34156213174253781957345348),(543,13134568224770857803817),(547,1062975421309026445),(550,1711436585125814331),(551,89464606292576719482421256),(555,1612380483202375750),(556,8117553784115428581524),(557,16040648871),(562,8539926918379562255679575762018345),(567,2535576054278599099717986134999084),(568,13245325257006199382081),(569,3579082717203525926944),(570,279807395833728110513388732462),(579,13429734148748914294828),(580,487301963791058876397327453678848872620036),(581,13429788191944442740780),(587,262474421489161483201370275844),(589,3579078225700204052500),(590,1135039063399170220),(591,1135037413527748780),(600,15053047628335000698926),(602,132506655146159),(604,131957436235982),(605,131957436039342),(613,15385071001762416369684),(626,59152937974807478921969944492704645156),(629,391830761445163027),(637,1711436585125773371),(641,1062275868309898563590482837536),(643,131957435981998),(650,309521885785468468857410125844),(651,14020088505352482988085),(652,59485103001838242485684987619474292740),(653,1031448573777313925),(657,138001461330070),(660,4169464099250867585028),(662,463918595878543422),(667,122060220833942),(668,8301953676907440758934),(669,945823066051963421149261996076),(670,117112081981461),(671,1711436584052031539),(672,15385147558008749203476),(673,122113314174702018609119264),(674,1823994134176776196),(675,1842008532686258180),(676,137454121795771),(677,18777313049614705084634754833572741124),(678,3579060207452397240342),(679,10330415389651463372805),(680,4612100396326377136148),(681,3547445),(682,1711489362825265260),(683,67101729398244386517729425),(684,67101729398244386517729422),(685,3318029),(686,3547409),(687,1751958533056086060),(688,1135025313731870844),(691,138554573168781),(692,1139536614974324868),(695,137454121820307),(697,3514649),(698,3547417),(700,3318043),(702,3252517),(703,51177306242105847302383458256748167174),(705,228704928890960),(709,14295490707),(710,8154131970252561653768),(711,11363433067675876753413),(712,3547433),(713,14352044320389790793794),(714,14499618272979467206722),(715,549501284194312233),(716,1819512527466643500),(717,1842030525603495980),(718,277330608654923736974124138512),(720,14794766178158820032578),(721,14942340130748496445506),(723,8302025743298779676831),(724,1787965337157812228),(727,14056905428455328612372),(728,11806425149670160670752),(729,127008760520801),(730,3910998008641085620268),(732,227056735281190),(733,80273342496875),(739,3547457),(740,3252549),(742,3252551),(743,3318085),(744,3099395315889445421062),(746,3318087),(747,3318109),(748,10957820877434255646740),(750,80273342496808),(751,125909249663140),(752,1026900988382969956),(753,954843394345042004),(754,80273342496832),(758,115465624150921100168511526),(760,2941269),(761,2150190453584585897409895756611588),(763,31133049908314295937155076),(765,15089945617330784911409),(767,120960573808661),(768,1013430876330262687),(771,1134987379439861884),(773,1860113650837807186),(774,1080944183911415920),(775,26296092093637178211598355),(776,963850593599782998),(779,32644723813277031559643172),(780,9335178530961013194914),(782,1035908187637710950),(785,3416421),(786,3449189),(787,3481957),(790,13614260143428863828028),(792,3449191),(793,3481959),(797,33853944789819434383802372),(799,1069614047629090456813932388384),(800,2271904730338006202848682145497134),(801,80273342496792),(802,1441220604597854240),(806,3481969),(807,8117504253864033755205),(808,202866405638224),(810,1265544484197007380),(811,1008886589873487968),(812,80273342496820),(813,114362363977861),(815,15385039458423552778281),(816,7859263343234412331142),(820,51177427936563469212387987541813526534),(826,3137893),(835,11843372695856515293204),(840,4612194980714644938793),(850,14021128846212858257453),(856,131956831281204),(863,279794096136818097629750763528),(866,62870636590027277679493184),(872,86871217586308),(881,13134545706772720951337),(887,10920936384940078211079),(888,1391671665264181284),(890,20771479608898340437291402634765606944),(891,139103590695117),(892,15385147566807594008612),(893,1535760461839237140),(895,1126026365982359730),(897,30528992813381748808515604),(899,3210116292387652419604),(900,6896281739058667973788143892611076),(902,1026940575633997924),(904,15384967400829514850324),(905,1540278906819649555),(912,1333157302144147492),(919,4501514517373711433798),(924,9334975842585475760268),(931,11363649245956354228265),(935,123314603042287727034376258),(942,37783101291024319976538160),(946,13577312605488041033805),(948,138003139313814),(952,202317723689008),(954,15385147574503235821645),(955,1387177408666705956),(956,139102919516319),(958,3023129),(960,237501021814816),(966,210014909030479),(973,981902380337037398),(979,277331515939669825596911108140),(984,25994340330651076257693700),(994,13134536697925339521029),(996,1540287703248683087),(997,8523404688230803103840),(998,2892057),(999,154487894016032),(1000,37782510914142568894898198),(1001,25636610110),(1002,188022327517206),(1003,25636266046),(1004,210014304886863),(1006,3210048738393241862152),(1007,11363577188362718978073),(1008,3383639),(1009,3416445),(1010,4612235510914415558688),(1011,563009333559468064),(1012,4612235513113774497824),(1013,1585320401255964704),(1014,131401304367238),(1015,130857387319462),(1019,123710025072692),(1020,188022327238678),(1021,307041169708493863709275947074),(1022,12544348973408069525524),(1023,3383679),(1024,3137917),(1025,123709488226454),(1026,117112082432133),(1027,1724939137335468070),(1028,37783433377478385121067088),(1029,210014103412795),(1030,27918188606),(1032,8322285632),(1033,1612349146651205702),(1035,3121473),(1037,210014909112423),(1038,549499634189041696),(1039,69288037731723697135210547218877661190),(1040,549474892828344352),(1041,3121461),(1042,4058747620859629322262),(1043,3416405),(1044,3579082728200118861844),(1045,3579082729299630407712),(1046,197369921331262),(1047,127008761372838),(1048,3514721),(1049,122406174390860263425384454),(1051,1391648023146627120),(1052,127008023134358),(1053,25636610158),(1054,3449173),(1056,1013428127752511638),(1057,1720563081526566934),(1058,563012083210911792),(1059,23019339886),(1060,124809670992077),(1061,1873533183140954144),(1062,122060220391559),(1063,3137857),(1064,37783101291024319976439840),(1065,4501500985682430394400),(1066,936857587298771077),(1067,1445688469291827220),(1068,14295867540),(1069,8322416704),(1070,132506655146191),(1071,228704928792608),(1073,25636487219),(1075,34156213174254881468891184),(1076,117111209623604),(1077,262470492037476332793191841836),(1079,936862535100989575),(1080,210014305050686),(1081,139102516822164),(1082,1607853794636169276),(1083,3416373),(1084,11806208974138261053457),(1085,25692699239112873404039188),(1087,30528992889958886600376340),(1088,118211594150023),(1089,14295867539),(1090,1603389776018030628),(1091,495431697299800096),(1092,4169428067158266871840),(1094,3514709),(1095,118210789007510),(1096,3383655),(1097,25636094003),(1098,9335052421375286984858),(1099,123710025162792),(1100,127008962560166),(1101,139102516822221),(1102,123709756727494),(1103,508967236401610800),(1104,1126021967399051411),(1107,19647332203720035019259924),(1108,1860047126156558406),(1109,37783433282875301464260644),(1110,37783433282875301464145940),(1111,279804976653788186213557207060),(1112,1017935026519163058),(1113,14430027923),(1114,1612350795918647366),(1115,208915598639164),(1117,13960249353),(1120,4612100385331395133472),(1122,2531625),(1123,1008928926440472731),(1124,554661822473859659052858130574),(1125,125909249728676),(1126,936857583808987268),(1127,1017933926738911410),(1128,227054990278726),(1129,33551491928950896100589612),(1130,3579082717203660242976),(1131,3449175),(1132,3137879),(1133,210562315862086),(1134,127008694296791),(1135,119860593524800),(1136,9298240002969432588484),(1137,4612122915425703477313),(1138,3449129),(1139,76171182104325592368906373),(1141,1603349094557589540),(1143,936845490254913669),(1144,9224371956933029675167),(1146,7674638256169192398983),(1147,484582695801235959953653036336204828999716),(1148,34156213174254881670037540),(1149,959381083127947397),(1150,549492487027671072),(1152,14429642776),(1153,16913399905),(1154,3514711),(1155,114362363814021),(1156,19647332235247982129446932),(1157,10920927384338698674214),(1158,1711436585461653596),(1159,37783433354935644281241632),(1160,14020088513050473668653),(1161,196828688343107),(1162,1657386792527913008),(1163,4169401032363879858193),(1164,3121493),(1165,567044848352607465658708041748),(1166,1531291499445788692),(1167,1531274456545517588),(1168,3449113),(1171,10330613552982870114321),(1172,4612100396326712680473),(1173,1612356294147891270),(1174,1080990368634101844),(1175,25636487259),(1176,1950085029682266120),(1177,2629913),(1178,563000536660770841),(1179,1783483730447679532),(1180,37783433354950489835978772),(1181,114861087508179586625601596),(1182,14610298737421724516418),(1183,37782916774043986845630496),(1184,15385147560759206117436),(1185,1589832798251384880),(1186,1261083214357930004),(1188,89464680070542517336350758),(1189,127008760733831),(1190,11363577184513824161817),(1191,1139536614974136484),(1192,1531332180906229780),(1193,1265558230038773780),(1194,1751936540138848260),(1195,3481897),(1196,12581165902558564524052),(1197,188029843726418),(1198,1265559329550417942),(1199,188022327517254),(1200,4612194984565083340848),(1202,12618469267208731410519),(1203,210023567122529),(1205,1612349146651205670),(1206,1080943079768596521),(1207,1080943078694789144),(1208,8781650092015765151889),(1209,124258908258427),(1210,495452590436761638),(1211,130857387729094),(1212,1080943079701487657),(1213,12987016787981436035104),(1214,14429642816),(1215,13134644792563942072388),(1216,12987070831176964505632),(1217,208924121587772),(1218,1711436585461653564),(1219,968387732626989206),(1220,1711436584052072507),(1222,118211594469535),(1223,1873559574775955504),(1225,127008492937429),(1226,3129451),(1227,195720251220004),(1228,15385134053259932745778),(1229,114859759342597481028755488),(1230,71946615370702779726509972858693910534),(1231,10330559509787811454981),(1232,7748142939086975578280643652861996),(1234,130857387729111),(1235,14094897806459651350560),(1237,14905446628855839596585),(1238,108312969494662),(1239,1715907196317302832),(1240,10920927381589449711621),(1241,127008023158934),(1243,14508622630536774728974344),(1244,14094897793815267631136),(1245,968378385436033183),(1246,210014103388219),(1247,104463671386151),(1248,8043748802220791185540),(1249,2271899778577775274351287710793772),(1250,995413179688255574),(1251,1950127362490720288),(1252,14430126215),(1253,1013431976714305681),(1254,15975263196342934249477),(1255,119860593524788),(1257,127008023117960),(1258,193520556679200),(1259,563003285909766176),(1260,120960709206164),(1261,1004420928095117376),(1262,1585335794821406752),(1263,3579028655863706583048),(1264,1080983771162443888),(1265,13758505093),(1266,1715907196182986784),(1267,118211594543263),(1268,114362498031751),(1269,626461136084909589234153734276),(1270,132504439890055),(1271,13960265861),(1272,1026937277233332422),(1273,3579082728200118468628),(1274,138555311235258),(1275,14899929223),(1276,8523395679379461947524),(1277,131957436063918),(1278,1468220762757849127),(1279,1612345298024800335),(1280,108211847827261846859669536),(1282,116556554960980),(1283,12544240884268098854917),(1284,14020088513050138124341),(1285,1035950524204638342),(1286,15503909011),(1289,3579082729299630096406),(1290,896296599390552104),(1292,9335178527112722612397),(1293,262463237744553761983627837444),(1294,130857387704417),(1295,129757876101284),(1296,129757876101316),(1297,87421308928040),(1298,118211795796118),(1299,127008962560135),(1300,130857387728993),(1301,130857387614421),(1302,127008023118020),(1304,120960709206212),(1305,118211795796103),(1306,1603340847884836900),(1307,4612122917624860639254),(1308,1126026915805282482),(1309,4612194980714980483113),(1310,120960574963845),(1311,130305886814344),(1312,106398090135930783023095840),(1313,14765695109),(1315,1603336997177827369),(1316,125908377288852),(1317,125909249589380),(1318,127008023019656),(1319,2924853),(1320,118211594543254),(1321,36875853429412795251048468),(1322,1026938368556441637),(1323,1878056574447427625),(1324,11806353092076256960529),(1325,1724939137335443526),(1327,1139543212245663908),(1329,22951944259),(1330,235851083300934),(1331,139102651064525),(1332,123709487833223),(1333,1013431976714674336),(1334,125908847075476),(1335,120960574455955),(1336,1085498366040055973),(1338,1013431975909367967),(1339,9224385468831423414426),(1340,13577312605486631624745),(1343,495449290693918752),(1344,139102516822212),(1345,125908377272518),(1346,129757741613093),(1347,127007553347720),(1348,125908847091925),(1349,97867676172351),(1350,122060489285782),(1351,125908242956420),(1352,1008928925903593630),(1353,32040297616812779986280454),(1354,1135030815786934396),(1356,96718677692073663508422681),(1357,1008926177124515936),(1358,981901280825409620),(1360,1076486769141743812),(1361,129757741858988),(1362,563010433071095840),(1364,119860593524760),(1365,32040297639337375192899590),(1368,1031448573509214404),(1369,10330361346455935025169),(1370,1612349146650796070),(1371,14899929235),(1372,125908511531156),(1373,125908377297060),(1374,1139548160517701693),(1375,210015110439015),(1377,959382183109771397),(1378,10920927384338698674184),(1380,1720443784716410942),(1381,1010265462141191375150966652960),(1384,13577366650333441073200),(1385,15089828501747556081668),(1386,891803996355960967),(1387,15089914069593136472110),(1388,2150190453584401461496005454520324),(1389,11806353092076257017881),(1390,1711436585126027349),(1393,1035946126090813607),(1394,96716463884617087231197205),(1395,119988322751631005075972102),(1396,517249969098023311461261407400700556984364),(1397,18777495616067495222851165422361100332),(1400,1819512527936544812),(1404,119989023840511190087385094),(1405,10330568516986596392967),(1407,8296352310013454361379438493581316),(1409,15237452008780970213426),(1410,14094852772111974023247),(1411,1135026966690889852),(1413,14020088513049668362285),(1415,10920688686960572833809),(1416,17614238568164834107961725334996574212),(1417,1914091971422289968),(1418,6936831698753890546002719190212612),(1419,14094452012776959737966),(1420,3689691126247949647876),(1421,247614304797868534487954014212),(1423,119860593524776),(1425,27039040427022260400586103174857123343236390338564),(1426,14020088513050138468405),(1427,208915598762037),(1428,11363649248705133256724),(1431,132506252263620),(1432,11363487112520941248532),(1435,210014304714799),(1436,59847953106111429574983815),(1438,14610330271413866733609),(1439,13429788191944442880044),(1440,119688268305299409180672066),(1441,10603896853),(1442,114859316620739711664037924),(1443,14905446628856040955950),(1444,123151745458197),(1445,131948912222229),(1446,1026875696326549525),(1449,626464157218677832465725423761),(1450,105014904504479),(1453,508967237542486033),(1460,1657386792527601711),(1461,93089686470811944692752404),(1462,8855477611152677388454),(1463,122406949266701350246432772),(1464,3023169),(1465,13577312605488510509093),(1466,123709890871443),(1468,132506520756388),(1469,13960249415),(1470,1035945575193837702),(1471,4058747620859629395990),(1473,262462935697620342260434788358),(1474,831929559901757939104627564577),(1475,1134994527406293116),(1477,2535563671855448907461402672087084),(1478,12987016787981905371153),(1480,13577312605487772336145),(1481,12544168821173281521669),(1483,11806425167262682431505),(1487,1612349146650951731),(1488,10330613552982870097937),(1489,30528513261094473547677716),(1490,6003873049170070558240544252821510)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569913,get4 s2569913 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569913 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x252413084ab1525 0x94412b82790bb2 0xdbc29442618406 0x1ffc1d0839d1086) (w 0x98411785a50fc2 0x16402e80e700c2 0x21dc5b5426182b6 0x9840c785890bb2)) (q (w 0x263a130c15b0406 0x1e9413042e98996 0x31e063844b0a62 0x8f2130c5310f09) (w 0x1c9a021c043018e 0x14c439f40c78a62 0x7c0638043060f 0x1040bc401f8a5e))) (q (q (w 0x8ac25f88628083 0x21dc26587ff0f02 0x56c2c485870b22 0x2524020818e8087) (w 0x9bc0cd85810086 0x22bc1288257114e 0x2aa2021c20302b6 0xb9418982c50546)) (q (w 0xba419f847705c6 0x160402043dd913e 0xf740ea80418336 0x95c13c85d91292) (w 0x1af4225824f04a2 0x13920eac0590406 0x182c26f836d0fb2 0x255c313894902e2)))) (q (q (q (w 0x16ac136826f0ffe 0x56c11782250b4a 0x17640c742258406 0x10c112827903aa) (w 0x1acc35e86af0896 0x10e101815b0002 0x10e02185310d6d 0x94412b81d30081)) (q (w 0x1ae402186c08083 0x14bc00f86ab0d52 0x11dc4b38520803f 0x16242c384cb0ffe) (w 0x147c01a816c8087 0x232c2208569038a 0x24bc1cf416d8552 0x21dc3ff861f1662))) (q (q (w 0x9bc2b6856b0aea 0xb0444380f104da 0x1e2c3c7820303ab 0x4297816d0ec6) (w 0x28a42508133085a 0x80c09981d4844b 0x10b40b6826083ab 0x7c000822504f3)) (q (w 0x8940b68722844b 0x89600f842d0002 0x4112816d0e75 0x1aca112c01f085a) (w 0x7c216822502da 0x250c20e401f8002 0xb1415188de844b 0x1d3c17182e50756))))) (q (q (q (q (w 0x1842a38225067e 0x1d344db805900ba 0x218c11542c18eb6 0x187c30985530ffe) (w 0x149427f8598873f 0x132c2fe86770142 0x10644ea8341098a 0x7c40fd839f083a)) (q (w 0x1d6c3a6844b0582 0x1e02050c15b0c1e 0x242c30b8591097e 0x1842a2858502f2) (w 0x12ac0ad89b700ba 0x130c265885e82f3 0x287421481790982 0x112c30780a10942))) (q (q (w 0x210a050c15b0e9a 0x1f843ff818f01ce 0x5e632986470b22 0x179446f85010add) (w 0xb3416282ab0546 0x15ba0fdc2e305ca 0x63c2f280430a3a 0x7ec02c894b00d6)) (q (w 0x1a340bc84cd067e 0x56c297875f122e 0x10e50e84a107ee 0x15bc51e82cd13d5) (w 0x5ec280837308c2 0xcc41ac89fb11be 0xdd443941798a5e 0x23bc362417b8186)))) (q (q (q (w 0x2874021817903d6 0x14bc3af89170d1a 0x5ec36683f7025a 0x5f41668ad48087) (w 0x13b451e85e503f7 0xfdc366817b0086 0x1d7c48b868d0142 0x1cd400087510a5e)) (q (w 0x1424408801f0eae 0x5b43a84043803e 0x438e8043085a 0x7e00f86ad003e) (w 0x146c021c035072d 0xdb41cd40a18566 0x64e0c9841c8583 0xa0a18bc32b062d))) (q (q (w 0xa0a1cfcaf11356 0x68e57882810346 0xeae03880c50231 0xf76202807f0251) (w 0x24221dc42d1195 0x12ae03f8129065e 0x6aa260c8470735 0x7fc57844c383b6)) (q (w 0x118c3f78964898b 0x1f5c292826b0942 0x1ffc3f0860b09b6 0x14765a382728a37) (w 0x131614084c50509 0x2d1a294c0250879 0x68e0d184c50322 0x85411444c58a8a)))))) (q (q (q (q (q (w 0x15de06186588ad3 0x226217dc0c305f5 0x6bc142458196da 0x1ae22c2c257045e) (w 0x6c148443b8876 0xacc1578303002e 0x3a402e84c48b97 0x3ba2ecc0b30172)) (q (w 0x15ac2ec81a316de 0x176e05980b90b7a 0x2e406680e30989 0x17418b44c58166) (w 0xc5e07783a11086 0x23c2032c0cd00c9 0x17d61fb850106e6 0x180e1ce83650721))) (q (q (w 0x21cc0bd8661072d 0x185e572818e8c17 0x15c42b989570b8a 0xfdc301461b81de) (w 0x8f2301c7e10162 0x239413cc279158a 0x407284c50b82 0x80c3d2876b003e)) (q (w 0x176413c464b8e4e 0x192c30185bd0b0e 0x1ea43aa87270406 0x4298876b0f4a) (w 0x186a13cc52f003e 0x171431f85d90406 0x4cc18b85730aea 0x1ffc4ca80b30172)))) (q (q (q (w 0xe741b683a10516 0xfdc30543178fc2 0x2c428d814d02fa 0xdcc18182928bb3) (w 0xb3415582a306ea 0xb8c1728391058a 0x1641e3833f0c07 0x4cc0778419083a)) (q (w 0x182e309856b0162 0xa540bc894b0c05 0x5ec27682ab143a 0x249c3468391072e) (w 0x182c376871d07ee 0x5e62ec856b0162 0x11844a5814d0529 0xc416d84ed06ea))) (q (q (w 0x180e3018391072e 0x106420e83c7067e 0x184c0bc80e30c17 0x9e400f80b10bb2) (w 0x5e6000826081c7 0x2bc44728155030d 0x13142a2854b0b82 0x5c418b80cd01ca)) (q (w 0x5e409985db0a36 0x2cc05c844b0406 0x1e3c391878b0ec6 0x38c3a8852f0002) (w 0x273a071c01f0002 0xdcc1518a1d0662 0x21cc1cb860309da 0x1cec1fb85310e7e))))) (q (q (q (q (w 0xa520bcc0b10002 0x13b41ba82d9019e 0xe5c1c886030556 0x38c0bc801e830f) (w 0xa0413689aa81c7 0x74c1104179850a 0x171c2c8861683a7 0x9e61b6839c8443)) (q (w 0x1abc4aa85630181 0x54c0ad843a8183 0x10ee09c8b52862f 0x61a262c2170a89) (w 0x435986a707ee 0x7e071801f0162 0x61e10182070d11 0x8ba046c07b0119))) (q (q (w 0x12c22a5c65f0bfe 0x231411744b18b36 0x26fc4854563831e 0x20dc3a345d98e8e) (w 0x185e1b9838e8bb7 0x1fe4114463f87ca 0x15b42b588770fc2 0x231c094464b81d6)) (q (w 0x12ae03e84ab0242 0x13ca32ec575124d 0x53c0a8830306e6 0x198e271839a8cc3) (w 0x3c20e6c1cd0415 0xa6421f420b8caa 0x199e527822e8cab 0xa52339c34f05c5)))) (q (q (q (w 0x7b414146858606 0x23d42ee46c584de 0x2b4a373c13911de 0x1842a746eb80c2) (w 0x129415c88128e17 0x1ffc3f081928e2f 0x1db62e8811a8327 0x105e20c8b85082d)) (q (w 0x10744d3832711b5 0xe74023840a8f03 0xd4458f440b8736 0x5f423147b986b2) (w 0x1f5e251892e8f83 0x151a3ecc351150d 0x14a23edc0b90166 0x206a0b1c54f02c6))) (q (q (w 0x13416e452989b2 0x36411d47ef85ca 0xd3c1ab80108fe3 0x1fd605c85448fe7) (w 0x203e06682bd0741 0x272a389c36f0e25 0x8145874813827e 0x1fc60be87f0840b)) (q (w 0x212a272c4ff09c9 0x19b450444ff8cbe 0x119c0ad89970c4e 0x2c943a2465f88da) (w 0x20664278526902b 0x25da41ac0dd0db9 0x11443db48378966 0x20d641a83a8907f))))))) (q (q (q (q (q (q (w 0x11ac23482c9107d 0x20fe3328891056e 0x260a423c2590e89 0x1f0c3ad8847107e) (w 0x20d62988799106a 0x1e6441a84030db9 0x20fe52d8994906b 0x219a423c1330eb5)) (q (w 0x20fc3db484b8406 0x11ac23482b70592 0x1f8c2aa8a3c88d7 0x26543e886770f16) (w 0x27241d385bb0192 0x11ac459846d08ce 0xf4449c4555908e 0xd941b8878b017a))) (q (q (w 0x155623684670aaa 0x1e2c05e895105bd 0x19fc2ba836506e2 0x19f44188677104e) (w 0x1f4605e80ea85bf 0x441c9832f10a9 0x1e2c53382ab0c7e 0xe8c2dd80c90fa2)) (q (w 0x15d416f89c9074e 0x15543e189950cfe 0x1d1423588471166 0x1e6435e88350f4a) (w 0x106e3a7841a85bf 0x302235c4771411 0x30635785a91682 0x1eac2aac5330f8d)))) (q (q (q (w 0xffc1f08426906b 0x54c214844287c3 0x255c319818908a6 0x211e11c845e907f) (w 0x21560a7815109e5 0x1cf242fc12f0d05 0xe8a430c73b0002 0x70c55148658586)) (q (w 0x1bc408d41c38886 0x219620088648de3 0x2adc436c9ef0529 0xd34161886513ee) (w 0x2704597487d8802 0x6c00889e10522 0x454e488b802e 0x13b41d1489f8f36))) (q (q (w 0x12a429548a3888a 0x3c4012838a914b 0x209c30f85750176 0x35c14848a78c2a) (w 0x1dc43df48b981be 0x3c401f87088ee3 0x19e2384ca0701d6 0x128c134867708ca)) (q (w 0x119623c842b157e 0x7ce0f981f50b39 0x22f614982950745 0x122e2cd863d0915) (w 0x20ea3b2c3450ec9 0x80c3ae48bf8b66 0x231609781e09187 0x54c26e846b0891))))) (q (q (q (q (w 0x11ae12c822f0452 0xb240a6815108c1 0x123450f48c78dfa 0x236e1f6838e891b) (w 0x2be2474c3ef14d5 0x52c46548ed816e 0x52c2ef48f182a2 0x177e221849d02a2)) (q (w 0x5340a789bb0d8d 0x67c2ef46c784d6 0x11420a8c1510296 0x26da2efc45313fa) (w 0x231a479c1330406 0x96437448f5803e 0x23fc37a86e491ff 0x1c642f2870f0de6))) (q (q (w 0x6425e81510bc2 0x17940998015001e 0x1bd600a800f0032 0x1872491c2030dc9) (w 0x1ffc37a88f510e2 0x17944918adb0b7a 0x21c600a800f0032 0x1d403f84e90cc1)) (q (w 0x4e4049809110e6 0x186c00e833f00b2 0x178c5ad82250162 0x1bf4070800103aa) (w 0x177410886c70946 0x9ac11d80c90cb2 0x248c47a861d10e2 0x12f42f281330dea)))) (q (q (q (w 0x3c0a78019033e 0x1bcc0d2814d002a 0x132200ec6a70e1e 0x11e425184f70c5a) (w 0x179451d86e48127 0x196400a800f0032 0x5400780190e32 0x3840a8870481c3)) (q (w 0x14c438040e1897a 0xa1200ec0e1003a 0x2aca070c207025e 0xd7c2d3414f825e) (w 0x67e06e855682a3 0x696149898d0da1 0x15120eac01d052a 0x12ea108c0b50176))) (q (q (w 0x186e230845d03c6 0x85459e805d15cd 0x46c485818b042e 0x17342ef462d82b6) (w 0x12f447045cd927a 0x7417b8291052e 0x178451d88de8cc3 0xbf428486610de7)) (q (w 0x198600e830105ee 0x227c30388e10de5 0x7541488297097a 0x7418082f705fa) (w 0x19841fb860683ab 0xa5414881d5071e 0x75632c85dd003a 0x287217bcab111c1)))))) (q (q (q (q (q (w 0x180c1c884d309da 0xc06034808c85fb 0x27c2330c8170b61 0x14fc3a346f3858a) (w 0x78229fc8770fc6 0x1f8c5a241e1826a 0x10ac50046f590ee 0x2cc0ad860e8dfb)) (q (w 0x205e16788368e1f 0xe3c51e82a902dd 0x10e01c8042906f 0x20dc438c2a9151d) (w 0x2922021c04302de 0x101c546416f90e2 0x21ce1b88392906f 0xe8a44fc53d045d))) (q (q (w 0xea247ac45d0672 0x4219ac3350672 0x1c0a485c3f507ce 0x29c08749238856) (w 0x16c10440a7813e 0x66c2a2859f019a 0xa1414081cf0b32 0x444123811880b7)) (q (w 0x91e0ad89228413 0x11122cfc3fd1519 0x1f8c2354923885a 0x101c2e549258aa6) (w 0x29242768444925f 0x76459c49438552 0x76603d88c90956 0x8ba255c3ed084d)))) (q (q (q (w 0x1aaa0d8c1b1035e 0xb0c00849478266 0x2ac436494b9382 0xcd447a833100a2) (w 0x28a421688990c36 0xcc437940518592 0x2ae22e861b05ea 0xed41978315139d)) (q (w 0x80c09982248663 0x21b62548b8a8de7 0x165247ac4030d95 0x122a2cac5d30fae) (w 0x10a421587410206 0xd0423b85950bbe 0x193453c84c9068a 0x16f42e188910ffe))) (q (q (w 0x80c00087450e6e 0x40e3a5852f0e92 0x1d2c29785290e91 0xadc447823a8b2b) (w 0x170e229845102e2 0xd040dc87d710d5 0x191c53c84c9068a 0x1cdc2ca85c31122)) (q (w 0x9bc136826b0e8a 0x1d241018285110e 0x16563a588610a5e 0x10ac1a281b90915) (w 0x19342e18a790992 0x165433c867b0c62 0x9b41378103050a 0x1d0c358888704d6))))) (q (q (q (q (w 0x3743a482030e8a 0xdfc43086cb0a5e 0x13b405541038e96 0x40c164883900a2) (w 0x218429786e901ba 0x146365874b06fe 0x40e4bd8a010b99 0x1cd44a380510e35)) (q (w 0x1d2a028c74b060e 0x23ec34543078a62 0x1bcc5ad82b7067e 0x34c39e81d5104a) (w 0x165606480dd01b2 0x2c155806b16f9 0x206c0b888068b9b 0x2322403c4f50a46))) (q (q (w 0x1a403d82e30272 0xcfc34585cd0cb2 0x1ac435586f316b6 0xe9a2e6c73f0e92) (w 0x299c29b84071296 0x15bc2e646f386e2 0x1bcc443826b100e 0xc1c39f81330b2a)) (q (w 0x1ba43a0842f0856 0x1aac028873b0e96 0x1d2439a82030d62 0x2a02183c7430e36) (w 0x1656154816d09da 0x14439d874b060e 0x1cf406e86f2860f 0x1aac374830701c6)))) (q (q (q (w 0x1d2c028873b0a5e 0x37436540518d96 0x57405d89b6860f 0xfac43289ce8177) (w 0x23d41d1415d86e2 0x186a2e6c0ab09da 0x1734164842d10fa 0x1ba446e82c902ba)) (q (w 0x59c221415d897a 0x13b41688b55117a 0xe941d48539139e 0x1b2c06e8a750b3e) (w 0x1d0423b833f156e 0x1ba42328269108a 0x1d0c25e86b100a2 0x14da0b3c71b0406))) (q (q (w 0xb5451945cd81ba 0xf441b389f28de7 0x2b60568248900f 0x273a124c0db0d95) (w 0xefc279482581f6 0x21962478a20908b 0x273a447c3f5071d 0x1cfc1f18315069a)) (q (w 0xc1e1838a8c917b 0x28824a3c3710745 0x1f2443549518922 0x8412d85f292ab) (w 0x23140318713031a 0x1a2c3228201029e 0x171c3a2873706c2 0x1f8430f85910aea)))))))) (q (q (q (q (q (q (q (w 0xcfc1e3841f0c26 0x1cd402888bd0266 0x1c6c20985090a6a 0x4aa010c8bd00a2) (w 0x32413586cb009e 0x249c52c83bb0a36 0xd841a7868b139e 0x15d42e383150662)) (q (w 0xf1c20f86130c3e 0x1cd445e8133067e 0x142448188bc809f 0x843a1804f00a2) (w 0xfea010c6ab0e36 0xc5417f832d128e 0x273c06e8a8c809f 0x104c010873d009e))) (q (q (w 0xcc40288509117a 0x273a010c6cb062a 0x273a027c4070812 0xcc6374894b0ce6) (w 0x299c154894b05b9 0x107e4a583a88777 0x137c1d182b708a1 0x78c230467386ca)) (q (w 0x12e425d82c9085a 0x40e3f5810283c7 0x2a42230c33512e1 0x1dc19144b985ea) (w 0x13c36548bd854e 0x258e2848050924f 0xe9a0cfc139033d 0xa8c447496585aa)))) (q (q (q (w 0xea4365804f111f 0x92612483710596 0x15da447c371111d 0x223c4934577818a) (w 0xc64374894a911f 0x2a432c496786e2 0x259c1dc84f30556 0x10bc1b883930722)) (q (w 0x223c29b8053128e 0x2a644780530aee 0x2ae4124c2490aed 0x14dc04f82928773) (w 0x2a2029c94700a6 0xf9c4e7409f8772 0x249c4a382cf0153 0x27c12483190722))) (q (q (w 0xdc1e2409f86e2 0x1fc4124037871e 0x2762124c129024a 0x14e1b88a3d00a6) (w 0x192431187e31275 0x26ca1dcc479098e 0x20ea1e2c2ab1172 0x20962d284c78ffe)) (q (w 0x6f612181bd0985 0xc8a121c3590601 0x115c4dd4447888e 0xe941d484f1056e) (w 0x9414f445781ba 0x18041ff8b06853f 0xe141868b188987 0x137c38144f1870e))))) (q (q (q (q (w 0xf62381c38709c6 0x33a175c3df05d6 0xdec45843d9859a 0x74246871487bf) (w 0x223e38c848d8296 0x33a306c1d50c19 0x7438a40cf85aa 0xb561bb83c0803b)) (q (w 0x1cc43af88c50d3d 0x20417f84ba8783 0x22c606e86de8e2b 0x1c94493c0dd0d91) (w 0x1acc00086b49277 0x1c8c000872492cf 0x25c64b6897892d3 0xe3a4bcc5cb0881))) (q (q (w 0xeca4c5c37307ce 0xbf21d9c369079a 0x1bd411783c70162 0x1f4c33f86770aa6) (w 0xe4a17ec5330d6e 0x1b40168a1d09da 0xb74170836109a6 0x2546154895080db)) (q (w 0x20ea4c6c35705c9 0xe1a4c7c7d303ae 0x100c2e646fb8df6 0xf7609e83dc8b9b) (w 0x122a0a8c13d02a1 0x11a4258448b88ce 0x26462568b7e8963 0x16022abc1390aad)))) (q (q (q (w 0xc0c4454581885a 0x476100811c8607 0x522307c0b30c1d 0x65c0f941498612) (w 0x2ee03080ba832f 0x1d2a0cbc19703f9 0x2a120f9c6c3017a 0xe0428b86f508ee)) (q (w 0x7f612c87e30532 0xcc10481c10231 0x159c0e382088233 0x71e23388148383) (w 0x2192104c4c3084d 0x265420544c3854a 0x219612d8878902b 0x2b4c10c802705e5))) (q (q (w 0x66450480cd0196 0x2b4c179846708da 0x666008860c804f 0xb1425b89fb05b9) (w 0x124c1914219943a 0xab4222407980f2 0x124e216882e88db 0x29ba121c0750485)) (q (w 0x3741d444b78186 0x21e606e86e0905f 0x14a445c8b9074d 0xdcc54a499787da) (w 0x12224d1c6030722 0x188c448811b0f8a 0x63c2c4858710ee 0xadc16487bd0856)))))) (q (q (q (q (q (w 0x21ea244c77f0f86 0x23442c347c59746 0xb7402c82b7031e 0xd9c3e2829905ca) (w 0x1a841af820302b6 0x1b0c0ad8555023a 0x23463cf87610e66 0x26a610482430c0d)) (q (w 0x4b42c583ed1486 0xd7c36180eb0dc2 0x1f843fc811a9367 0x26cc2b6856b10ee) (w 0x56c361811d0d42 0x26a24d9c7330ec2 0x93c1f6858b0756 0xd7c399815b045e))) (q (q (w 0x39c0d149a9827a 0x16fc4d8818f0a8a 0x26a42d5887712ae 0x26cc06580cd0dc2) (w 0x1dfc3e1811d0d42 0x1d84101815b0d86 0x1e443cf87330aaa 0x290c54748d191a2)) (q (w 0x26a615483ed11b6 0xb74017892305ad 0x2c17a835505ca 0x11dc589857085eb) (w 0xbc3508449029e 0x1ef45be84a300d6 0x2c17a88e1085a 0x15543b08203097a)))) (q (q (q (w 0x1b0c46887b50e66 0x209c3ff809c85eb 0x212c32486470572 0x80c3bf87c30992) (w 0xb5a04ec4a306ce 0xb9416e833700d2 0x1a841af813f011e 0xcc0b481bb023a)) (q (w 0x27423b844902a6 0x1ccc214842d0f7a 0x1e7c20987610aaa 0x1ed44d487910d86) (w 0xbd452582f511a2 0x181a04ec8d10f6a 0x1cc091830101ee 0x1084583855700fe))) (q (q (w 0x2e1c1af820907c6 0x53c37086a1027a 0xa941c385f90aea 0x1c6404e8299055a) (w 0x1e7c1b387330ec2 0x1ed44d487910d86 0x212a04ec05111a2 0x82615b842908ee)) (q (w 0xa9416e84450892 0x15543998a95160e 0xff443c8a8c85af 0x26943de84a305ae) (w 0x56c3da887d03c6 0x1d2c25e871902a6 0x196a17ac7330aaa 0x2c1c16b8607054a))))) (q (q (q (q (w 0x100c2cf8ab7152a 0x128c16586e101ba 0xb5e38c887d0aaa 0x2a5458382a505b9) (w 0x1c6443e82d7113a 0x278c03186a085af 0xea458386070912 0x1e442cf8803156e)) (q (w 0x173453480dd0806 0x1ed447c847d0dc2 0x1d2c36184a305ae 0xbd439985550406) (w 0x222c16e42d7813a 0x186c54a84ed13de 0x1c6416488dd10fa 0x1d8217ac555097a))) (q (q (w 0x27417a87bd05ae 0xb5e1f68a42813b 0xbd604e81f30f22 0xbd617a8b870dc1) (w 0x7e42ec80e904f9 0x171c2c88553031e 0xa640ad86e30c56 0x29b41cb82030f6a)) (q (w 0x2cc3c883ed0ec2 0x1dfc3e1874b03e6 0x1ccc04e80b10d86 0x268a074c2f50aaa) (w 0x2c40f9879107da 0x3a43de409d813a 0x23a44a5409d813a 0x7e607d8a7681d3)))) (q (q (q (w 0x45409183b507f5 0xa744a9854e84fb 0x187c0c942f580c2 0x29021fdc56b0aea) (w 0x1d2a244c6050c3e 0x9427880670236 0x19f44d384dd070e 0xd0c2f7895f120a)) (q (w 0x1dfc20e8193064e 0x96244855306ce 0xe543a5811b0e65 0xcac29284dd070e) (w 0x209c3f087ff12be 0x154c01286150c26 0x2c6a012c3670912 0xe1c3e88065133e))) (q (q (w 0x16fc2e088271242 0x125c4af406786ce 0xd0e2b685fd133e 0x94443583fb133d) (w 0x209c40f8b3109e2 0x19c362834310ee 0x1c1c27583cf019a 0xd9c09989f30936)) (q (w 0xfec01280f080cf 0x1eac38380cd09d6 0x27343024025813a 0x94179840b15a6) (w 0x27cc24d8707079e 0xd9c3bf87c30266 0xd0e361809d0f56 0xf3c17a80251621))))))) (q (q (q (q (q (q (w 0x1c1c1a189f300ce 0x1f0c36181f30266 0x2743d583670efe 0x96399876100a2) (w 0x28e2033c5450a39 0x2c1c10d850506e6 0x1c6425a885d0356 0xbd62618951085a)) (q (w 0x27721a1c13b0da9 0xe7a1cac8270c2a 0x15d44cd80650422 0x4cc39b87450b8e) (w 0x944c48367070a 0xe7e39e88610e76 0xe7c244c61f13b9 0x1cf443080250266))) (q (q (w 0x20c44ee439f8e76 0x94099839f0cde 0xe5439d873d10c2 0x4cc39d8861004a) (w 0x1bac07843958e7a 0x121449f439f81d6 0x1cea24dc1f704b6 0xc8424f451d813e)) (q (w 0xb343e041c98392 0x191a190c4a10d62 0xc8424fcad1098e 0x290c32c89a90e82) (w 0x80c36583ed0b16 0x1d2c38d85330e92 0x13ea190c73512c6 0x13ee129826d135e)))) (q (q (q (w 0x10a4250872108bd 0x19343a1843915a2 0x19b404985910c4a 0x55c12d86710cd6) (w 0x24e27b84791222 0x14d20abc3210e75 0x55c284854f897a 0xb344f4415780a2)) (q (w 0x165c436849e8aab 0x14423c87370e8a 0xf441ca449f8406 0x127c486439586fe) (w 0x80c27b809309f6 0x165e02887e308f2 0xd2409788650a85 0xf542d185930bce))) (q (q (w 0x1cdc3a283d1079a 0x192456883290b7e 0x1440ab86ab0b2e 0x33410843298406) (w 0xd9c41e8385073a 0x2da439e866b0b32 0x57404984fb121a 0x14423c87370e8a)) (q (w 0x150e3a181570406 0x150c39f813313b9 0x17f430a86490652 0x55c02886ab0b2e) (w 0x150e09989808653 0x14423c820312c1 0x24c27d849e8b2f 0x55c194859709ee))))) (q (q (q (q (w 0x1cd402884790406 0x129c0b984528127 0x144232809282af 0xca61e8851c8127) (w 0x17a441f81730335 0x1334264834908ee 0x19dc33d87750c9a 0x14b4097825304b6)) (q (w 0x1ac4428875d1592 0x12f420987450e86 0x1d0439a820306ce 0x1cec02884f70126) (w 0x22621a4c6ab0642 0x1fdc124445392b6 0x54c3458923054a 0x8dc0c6818900c6))) (q (q (w 0x239422981710472 0x1b2c09d86ab11ae 0x8de33c87d28313 0x24c3a081890691) (w 0x1cec101823706ce 0x62602887350642 0x92429c87ed12ed 0x8de09d88e90252)) (q (w 0x10141cd82b70c35 0x62438d4249846e 0x209c10883848313 0xaf415c8af11716) (w 0x206c39784810cee 0xc8439d836704d2 0x1d1427b826f04da 0x62402886ab0e6e)))) (q (q (q (w 0x1c6c3a187350406 0x108415284468693 0x8dc29c84770846 0x117c5c582390a1e) (w 0x1d1425084a912ee 0x1d0421683d90e6e 0x13dc488871b0126 0x19e441d80510e6a)) (q (w 0x1cec136826f0cd6 0x14439a86cb0642 0x8de0c4834904d6 0x235c22982390491) (w 0xf6439d8367046e 0x10b413584bd0642 0x24c3a083490d96 0x1d220c4c1890e36))) (q (q (w 0x59a0c4c1890a66 0x1cd40c4873d11ea 0x1d240ae85330e92 0x5760c4873d0a66) (w 0x57439f832900a1 0x45c0108a2c82cf 0x196429d80770e86 0xa64079803d0766)) (q (w 0xe0c05880b50422 0xe9c182836513e6 0x15e436580dd009e 0x209c3ff86c50b32) (w 0x187c30a86130b8e 0x10640dc824f04a6 0x1aac09987e70fca 0x57439f87370e8a)))))) (q (q (q (q (q (w 0x22cc38d81670e6a 0x14404f873b09ee 0x45e049874880ef 0x574284854f090d) (w 0x2d42f9418980a2 0x10ac3c684550e12 0xc140c482c90e86 0x157c31c86cb009e)) (q (w 0x22443ff82530d8a 0x6e42e38575104e 0x185430988a70fca 0x4cc4ee87e70c3e) (w 0x1cfc39b87450d56 0x1c6c0b3873502ba 0x1cec27b8077056e 0x27ca027c051013e))) (q (q (w 0x15e41b483b30132 0x94c12d8af111a6 0x1f9447e8aa50c2a 0xcc203bc4f70832) (w 0x2adc32c82a7060e 0x26616d82cb009e 0x1d041568ab70cb1 0xb2c04c87490126)) (q (w 0x45a04cc04f0e36 0xc415387410662 0xea41bb88b9055a 0x1c6c37480990746) (w 0x57429a4031809e 0x197204cc0510a12 0x1a2c546861f0192 0xd5c1b0894b0a86)))) (q (q (q (w 0x1ba417282e1067e 0x1474018804f0e36 0x1cfc39a80510132 0x1222018c6ab02ba) (w 0x147409980ef0aea 0x57439f873500a2 0x1d0c18280768133 0xea454682c91296)) (q (w 0xc402c80990192 0x1cdc3a286e90a3a 0x4cc027816700a2 0x1cd40ae873f0d56) (w 0xd6430b89ce8063 0xb843458021065a 0x1cec02c806305ca 0x1440188735072a))) (q (q (w 0x2aea027c15d0e7e 0x232a021c38f0086 0x2662768a8f005e 0x13404c85770725) (w 0x10c0108a8305ca 0xe5439d80930e82 0x1cfc02880310e6a 0x21a439d409f82ba)) (q (w 0x1441ca8093013e 0xc40ae873f0e6a 0x2662049c71b0e92 0x185419584b10482) (w 0x20ac129826f0196 0x275c47e8a130832 0x13dc099881d0936 0x2c2c58289a0813f))))) (q (q (q (q (w 0x1f8c3f087ff0d8a 0x187c30a86130b8e 0x271c33f40b589ee 0x2c2a08bc9a110d6) (w 0x59e12d81f713ca 0x45c3e9884f0d89 0x2d43c085a315e2 0x1cdc3a2809f0796)) (q (w 0x4cc27b81670fd2 0x14439a815d0e7e 0x1b14427898e813f 0x171441881928313) (w 0xc6405442118b7a 0x18407880b10722 0x84432289370b52 0x45c19283fb00ca))) (q (q (w 0xd941b6836f0312 0x13dc3f48167013e 0x1cf409987370e8a 0xe5439d8093097a) (w 0x1cfc01887350e36 0x10a049c05102ba 0xd941548a490b1a 0x1cf43f081330736)) (q (w 0xe5439d80930e82 0x14401887350e36 0x10a04fc15d0e7e 0xadc54182a90042) (w 0x1cec0498741013e 0x14439a871b072a 0x86018815d0e7e 0x106405883c714d9)))) (q (q (q (w 0x842b5861301e2 0x1cec04987410266 0x14439a871b072a 0x86018815d0e7e) (w 0x1d0401082a9009d 0x1c6c1ca873b0126 0x57439f873500a2 0xd9c1c140218062)) (q (w 0x84355403187a2 0x13e039820e8043 0x2d52028c3cb0c81 0x91405740938e0a) (w 0x1c340d585e106e6 0x48403f807d00f6 0x3642f0409f8e0a 0x27c057c58b0153))) (q (q (w 0x4e403980710212 0x1c3204fc075020a 0x1782082c3ff080a 0x1c32084c0db01aa) (w 0x27a0aec409080e 0x27e039870516aa 0x15c044c0890679 0x4a416881df03ca)) (q (w 0x178407d80db002e 0x1c409c82fb0226 0x1d40ae807d013e 0x41c084812281b7) (w 0x1d409c815d01b6 0x48a06dc07d00e2 0x2ba083c107015e 0x134044410980e2))))))))) (q (q (q (q (q (q (q (q (w 0x15c1968090809b 0x77c0f281db009a 0x3ec00b81090252 0x41c17d81130bc2) (w 0x27c03880750272 0x2bc0ec404d80fa 0x15e038813903b6 0x7a2044c3e708b1)) (q (w 0x242025c0870096 0x36c03e804b00ae 0x1c341978339020a 0x1d409c809f0112) (w 0x162c2f0404b809a 0x482025c0710096 0x3e4049804d815e 0x1cc382804b0356))) (q (q (w 0x224386807f00e2 0x12e03a8139013e 0x1ec08081390099 0x1c402580c30bc2) (w 0x12e039870516aa 0x1363ab81a90041 0x1e5400080578f6a 0x1d408287a102ba)) (q (w 0x12e35c804b0f0e 0x228410f810d0499 0x1c340d585e10a0a 0x1c1403f807d00f6) (w 0x12c038807500e6 0x4a407b80a8810f 0x1c409c8087024e 0x1c140398b550096)))) (q (q (q (w 0x1c60d487568097 0x2dd4043c7b50f42 0x1e1c01086b907d2 0x1ffc3e940898186) (w 0x1f5204fc6650127 0xac4208795162a 0x19dc33c871111ae 0x1e8411484e30fa6)) (q (w 0x2a649483d50352 0x8ba049c0930b49 0x93c3ab80930152 0x22444a81150f6a) (w 0x3dc02581390e1a 0x2c408f807f04d6 0x1ae40618787014a 0xd6c21340898042))) (q (q (w 0x99439c409396ea 0x24c3d0804d0f6a 0x30c3c386b90112 0x3dc02581390e0a) (w 0x13608f807d00fe 0x1ed4135809f116d 0x4441278265078e 0x1c1403e804d021e)) (q (w 0x13607b804b0272 0x23c18a832f0e19 0x43c08881bd076a 0x43ca40898e0a) (w 0x12c082815d04fa 0x24e3c381390246 0xfbc1fc80570f41 0x48c044810b0126))))) (q (q (q (q (w 0x15e3c381390096 0x412049c13313bd 0xcfc04987a106b6 0x1d5c045808f00b2) (w 0x1ae402b8115037a 0x48c04480b10186 0x12c09c8705009a 0x1ae2026c0d301ee)) (q (w 0x1e841fa87870352 0x4941da8b750e1a 0x9943da802100fe 0x4e407b812100fa) (w 0x2c1440a40578e0a 0xd9c3f087ff0113 0x282432783868127 0x112c04986650bde))) (q (q (w 0x24a41e6823b02fe 0xc141ad836709ee 0x1e8420181050f2a 0x28c3c386b90352) (w 0x15c08880b10186 0x1f413280210f6a 0x1c1406981250242 0x3dc009804b0272)) (q (w 0x21a009c757009a 0x1e1c35c8b7507f2 0x84061807f0e1a 0x43c0928121076a) (w 0x13400980a7022a 0x4e025813901ee 0x160a026c1390485 0xe1449c8827097e)))) (q (q (q (w 0x1c435c405787a2 0x1e84121810480e3 0x4c2f0813900e2 0x1f65cf822880e3) (w 0x43ca824302b9 0x178409c80710f6a 0x259430640138026 0x21e495881a80e3)) (q (w 0x1e42049cb050815 0x183204fc79f004a 0x2012051c0c50186 0x2f40a240a5818a) (w 0x232c01a8a4a814f 0x143a054c2a91492 0x11c50d40af8b5e 0x23f412e825503ae))) (q (q (w 0x2a9450980b7017e 0x201c41584f713ae 0x278206dc3d106ce 0xffc0fc40f78c02) (w 0x3ee187863a81f3 0xf1c2868655072d 0x41e16382dc8203 0x42606f80d70c19)) (q (w 0x42e0be845b1199 0x35c45c829305b9 0x167c4a5410d81be 0x11ba06bc0d71166) (w 0x131c2f7410f87a6 0x198c11341118ffa 0x19fc33c855311ae 0x9443ef41139076)))))) (q (q (q (q (q (w 0x1b145a38178822b 0x27c50682908243 0x223c21682f507b2 0x134422084430072) (w 0x1b52091c42d143a 0x20ea045c08b0272 0x49612c86f50cee 0xe440588825045d)) (q (w 0x1acc4bc8373024f 0x96409283c707a2 0x10b422181530042 0x107419389c28253) (w 0x1f8c41889830a22 0x19f414583cb07a6 0x20ec08989d70cee 0xaa43c1414589ee))) (q (q (w 0x5e61df808082bb 0x8741bc8a39074a 0x57406788b9135a 0x4a40d48133028a) (w 0x54c01c81a1035a 0x11042218aa30296 0x12cc091825909a2 0x12840108431097a)) (q (w 0x2882091c42d143a 0x28447382b3063a 0x2cc2bf4129885a 0x4a430641458452) (w 0x240a094c42d0ade 0x127455141238246 0x106437a86148297 0x1f1c0d4878e82bb)))) (q (q (q (w 0x6f627b890e835b 0x22a0d6c1ad0d81 0x8641b181dd03ce 0x104c17282e10a0e) (w 0x10b409186f7143a 0x11b4019802f149a 0x10b4091801f055a 0x75e09c808e8117)) (q (w 0x6ec0eb89170d29 0x3fc0d5894f0066 0x12ec4fd83390676 0x2f436a80d3008a) (w 0x10b44b489670f06 0x874010801f091a 0x2874045860d141a 0xce21683d90246))) (q (q (w 0x124c0f182390669 0x7c019879d008b 0x5b4091842d143a 0x48c2978123085a) (w 0x8741bc8a388067 0x22e21680cf135a 0xddc091c239074d 0x1ff20b6c4930592)) (q (w 0xdcc05441bb817a 0x19dc41381bb0ea2 0x237c0b687531076 0x14bc26186ad0ec2) (w 0x287425080210966 0x240a054c033085a 0x11450e416d803e 0x2a40b68753085a))))) (q (q (q (q (w 0xbc52640338066 0x248c51081c502d2 0x141c0ce814a808b 0x2264167801105aa) (w 0x42421682350472 0x10b408482b1108e 0x141c3b440a9808a 0x110c551808b033a)) (q (w 0x20dc36b416d885a 0x67428341d79536 0x75c298814b0c36 0x269419a816d0636) (w 0xcc21680450152 0x42c09f808e808b 0x13cc1be800d011f 0x8cc17f833b0252))) (q (q (w 0x12ec4fd8715144e 0x6840df85070b02 0x14c42b3814b033a 0x7c29a400d885a) (w 0xc6c00640a98f26 0x27ec19d808e801b 0xe40ce85810976 0x7bc2218aa30386)) (q (w 0x3621680a9001a 0x11dc047c4dd1411 0x154c33784430452 0x1bec2fc888d02a6) (w 0x96405e8367070e 0x10b451f88e08217 0x28840e28169005e 0x14c43c941299246)))) (q (q (q (w 0x109a0b6c01f0297 0xf7c51c83bf0686 0xb643cd829306f6 0x10b415282ad058a) (w 0x1b4a0dfc129003a 0x4ec36686a30216 0xdec51c83bf084e 0xb64149801b07be)) (q (w 0xaa415282ad058a 0xa64010801d085a 0x8cc054809d037e 0x3422f845d02fa) (w 0x36216816d0252 0x32054c09d0f55 0x2822006c033008a 0xedc51c40459046))) (q (q (w 0x5e44fc41298a0a 0x110c01c808b1172 0x10b40d084910882 0x86c4678a9a8117) (w 0x22c55181ab091e 0x14bc21684b5102e 0x155a045c5330e02 0x5b62828549077a)) (q (w 0x4ac32b80a10159 0x2a6c199833701fe 0x171c462869702da 0x11743f886710472) (w 0x134410d8a0908be 0x6ac5aa8477091e 0x1c0421684b51546 0x843aa82590e4e))))))) (q (q (q (q (q (q (w 0xdcc2508126815b 0x289c169801708be 0xabc25b865702fa 0x54c01c810b0f0a) (w 0x124422084430532 0x1e4c36b84f7015a 0x96421686b70116 0x8429780a90eaa)) (q (w 0xe3427940398a66 0x42c11387850426 0x1104221829902a6 0x154c0d0849113ea) (w 0x9641e388b70ce2 0x4a43e540ad8152 0x123c268821b08ba 0xe40568aa30356))) (q (q (w 0x1c043aa808b0f26 0x12d429785330d6e 0xcc010842d001a 0x132c0588100801b) (w 0xce0ad86230df2 0xe652184b703a9 0x1ab43558a3b0d51 0x8a2045c00d0d72)) (q (w 0x96427184db008a 0x23e0478228815b 0x22649483cd0111 0x27bc45982970155) (w 0x145404487250592 0x1a2426e835f0aaa 0x1f843ff80e10452 0x19c433285c70aa6)))) (q (q (q (w 0xdfc05e80ad028e 0x28ec23c82590896 0x2b61af85548113 0x171c07086890072) (w 0x1c8c1f689850ce2 0x22612c8a3b0112 0x4ec07c8601002d 0x139c27688490db2)) (q (w 0x3e61f6803907b2 0x1b6400989e30209 0x4e09f835f084e 0x15544f788b303a9) (w 0x1e1a07fc35f0592 0x1afa009c0f90026 0x24a2080c12f00c6 0x40434c8013078e))) (q (q (w 0x3e43c380bd04b2 0x1d5c009c0890e52 0x16457d8ba48113 0x2f4381829905ca) (w 0xd7c07f875302b6 0x1624102875b0d1a 0x56c4ac84cb0ada 0x95438e80bd0896)) (q (w 0x3404484790026 0x1a4438e40f98116 0x34044801301f2 0x2b40ea40f98116) (w 0x1624102868d0756 0x11e4348824f0066 0xfb425b808902b6 0x22c00980f90ea2))))) (q (q (q (q (w 0x17fc21f4033801a 0x8142c486230996 0xfb4019813f0d1a 0x3e423c80130ea2) (w 0x34045808902b6 0x22c00680130e3a 0x14c404e40138042 0xb72009c0130067)) (q (w 0x53c34f835f12b6 0x16b414c87e10ae6 0x2d2c11786fb0b4a 0x1ecc0ad83670d82) (w 0x843af82590f1e 0x432044c531013a 0x13b41aa883913de 0x237443e80ab0606))) (q (q (w 0x74044879d0592 0xf8407b401d8e62 0x16fc1e0835f027a 0xe44058822f10ee) (w 0xb5c306408987d6 0x224276837507b2 0x96436086df07da 0x21dc2a540898ebe)) (q (w 0xf1c29f408b82b6 0x56c04440ad8116 0x1cc4298809d003a 0x3400987b30042) (w 0x28f408480708027 0x761b883f702f6 0x2ac27688b1074d 0x6b400f879d0592)))) (q (q (q (w 0x2782038c75f0042 0x28ac56183b50672 0xdc451e82c91326 0x22408488388113) (w 0x13b41ec408986e2 0x3de0718534813b 0x1b0403880890f3a 0x1c6009800d0f52)) (q (w 0x1ad451d801f0d85 0x1c92044c6b90d5a 0x3e600986a901ee 0xfdc01c809d0721) (w 0x28ec07b879f0f06 0x27601080bd0162 0x20c403285471595 0x16c42e085c51242))) (q (q (w 0x1e5407187b504b2 0x2e4099809d0f5e 0x1dfa04ec0210166 0x1dbc3b38a3b01c6) (w 0x7ec37040ff8042 0xfd43ec8b068203 0x164080803907ce 0x56c08e88f30d42)) (q (w 0x8407187b5013e 0x20c41cf8aca81c7 0x16c42e085c51242 0x38c51d82590f5e) (w 0x38e07f81330042 0x16fc43b87b10235 0x255c55589488203 0x2410b822b0b56)))))) (q (q (q (q (q (w 0x80c07581010506 0x22bc12b825105be 0x23cc02e80610266 0xa0c10b81d28013) (w 0x255c2e2811b0c5a 0x15b42b8857310ee 0x17403088af0406 0x4cc16f88f30012)) (q (w 0x2740718a550f2a 0x4c006844b01fe 0x2607c802100e2 0x4c00480f70ea5) (w 0x1c400680f90112 0x1040c740098042 0x16242d882831292 0x106101815b0b7e))) (q (q (w 0x2aa044c3f713b1 0x240441c409d8592 0x1b0c00e809d09da 0x1aa435c86ad1476) (w 0x240108071001a 0xa5c19780108157 0x272451688b30746 0x14841fc84ed0592)) (q (w 0xa6404e831309ce 0x46c23b84e1087a 0x21dc31184cb049e 0x112c0ad8041115e) (w 0xe6416f8021001a 0x2ac09980710012 0x20e406e86d881c7 0x34071809d09da)))) (q (q (q (w 0x249c41c40e38012 0x34071809d09da 0x25f441c40e38012 0x24006809d09da) (w 0xcbc25c836281ef 0xe8c14b80dd00d6 0x20e45268a2d1166 0x3e627682c91392)) (q (w 0x27407c84291109 0x188c05e878702b6 0x2f439187870082 0x4c006844b01c6) (w 0x241cc82df0042 0x2ac07b813300e2 0x14d2004c009003a 0x176a004c0090026))) (q (q (w 0x2ae10a825104da 0x38e3a98a3b0f3d 0x2f42f78057098d 0x15e27b83670376) (w 0x37404e84ed1071 0x7c3c986d7003a 0x843aa8a3b0f56 0x1c400487a10e4e)) (q (w 0x195a004c00d0026 0x1a5c4f6836113de 0x8bc43b85bf118a 0xb2405488b304b2) (w 0x1adc0ad80bd0a5e 0x28ac2698a2c8027 0x240098785078a 0x4e00687a10e02))))) (q (q (q (q (w 0x16fc43b889f0de9 0x20d40978259050a 0x12f429783730d6e 0x2f442b88c4803b) (w 0x9412c86b7003f 0x80400e87850002 0xd841ab86971536 0x112c049401d869e)) (q (w 0xf541e683670f4a 0x1f843ff8001004a 0x2f411789290b4a 0x401282590d6e) (w 0x56c00987930f0a 0x241a038c00d0f42 0x24e2aa86570556 0x8bc1e380b10c05))) (q (q (w 0x23142df88770dea 0x1b5c2c580930d2e 0x14bc35b883504b2 0x2425e801d00e2) (w 0x1e4c00687a102b6 0x8439387550026 0x4c29980088027 0x7605a87808027)) (q (w 0x64c20c87e900a1 0x1ffc27b883b131e 0x14633788310cca 0x6a405e81110ea5) (w 0x1ab40ad812480e3 0x1c4049c6a90d72 0x1fd4117409d87a2 0x15d42a9812100ca)))) (q (q (q (w 0x56c33f870f0b8e 0x1c8c41d813304b2 0x1e2c3b187830ea2 0x27604e86b30f0e) (w 0x2d600980950245 0x1b144d3859b0821 0x171430f8b31070a 0x15d443b88270ffe)) (q (w 0x8542b6856b0ae6 0x97c07884dd09c6 0x46a07bc133017a 0x17142d68121098a) (w 0x185433b80fc81f3 0x2e415d854481fb 0x8bc0e3859910d6 0x3f443b87e30eee))) (q (q (w 0x59c0c487e90796 0x964099870f0fca 0xa2c010815b09ee 0x138c176801c81ff) (w 0x21dc3bb87470962 0x59c3f4846901fa 0x6240ad80ff0226 0x96409987e50796)) (q (w 0x28b200ec02109ee 0x134c2f280ff854e 0x2874067885d11be 0x2400984ed06ee) (w 0x118a080c2c91166 0x17944f784d3016a 0xb2445981011392 0x1ffc4c740b58012)))))))) (q (q (q (q (q (q (w 0x95419584b10bde 0x2740dd80a704ba 0x12f422580210446 0x14bc3b08013001a) (w 0x243a880b50ea6 0x13b442e890a813b 0x182a080c0a51486 0x184c0988ba10162)) (q (w 0x7ec28d868d0ad6 0x1c742c585e502fa 0x4c05a87530202 0x1ab43668009013a) (w 0x2a6442787d2813b 0x1514032805a816b 0x9ca02dc0b90166 0x16c078864b007e))) (q (q (w 0x2bc408b821107f6 0x21dc05a826f04da 0x1f9458583cb01fa 0x1e1c09987e900a2) (w 0x1e0c359878b0ec6 0xec2028c25909ee 0x238c1c2839d008e 0x20f435a83d106ce)) (q (w 0x144c332866b0fc2 0x96402883d10352 0x22fa023c09f09ee 0x3743ff883909da) (w 0x6a428986a30cca 0x4c27b825907a2 0xd843504051813a 0x3dc02c806313a6)))) (q (q (q (w 0x1ed43bf86c30e66 0x14bc009800d00a2 0x841cc82df0012 0x3fc14a4051813a) (w 0x28740678a9d09a6 0x20dc1d484ed0812 0x14436980dd1072 0xe6416488c71166)) (q (w 0x12f4006844b008e 0x274004852f0026 0xf1403640478042 0xe6416486f3118e) (w 0x2312028c0090026 0x118c34a84a11032 0x1fc413582cd13da 0x18440be83d909de))) (q (q (w 0x96436a858b0202 0x1e7c35a872509ee 0x24010809d0a5e 0x2512028c04700a2) (w 0x134c30582e30162 0x146c231856b0c26 0x24023817d059a 0x4c028809d0266)) (q (w 0x1dfc3e1806680b7 0x8400e86c500c2 0x177200ec13309d6 0xfc00e86c90b16) (w 0x7609980eb01e2 0x1ebc39488330241 0xb94155801d0ede 0x13ac0758059007e))))) (q (q (q (q (w 0x1074058833f01e2 0x15ac2d286130c16 0x34225851b0b7a 0x11c010852f097a) (w 0x14404e81330012 0x275a00ec05b0026 0x162c370803f84b2 0xdd40108391078e)) (q (w 0xaac148809d0266 0x14bc0a6805b00da 0x24009801d012a 0xaac14880c3008e) (w 0x740a6809500da 0x4c004804700b6 0x162c0808296803b 0x12843408a1d03f6))) (q (q (w 0x1ffc2df883b03c2 0x96435485a510ee 0x27429786c30d46 0x2402380130042) (w 0x16cc0494051803a 0xe5c1c983c709da 0x8bc0588013001a 0x14bc361825900a2)) (q (w 0x743548317013a 0x4e0108009008e 0x4c155858b0c85 0x1443a382130fe2) (w 0x96417e86a304d6 0x1b0c35c86a9062e 0x340108047003a 0x2604e80090a5e)))) (q (q (q (w 0x2240bd80c503a9 0x4e1258ae8801b 0x1b3200ec257051d 0x11e4057404793b6) (w 0x23ac504405182b6 0x19e008868480b7 0xf8c036c0170331 0x1b2049c3ef16ea)) (q (w 0x5c033406d8036 0xfa41fc806c80cf 0x2761288908812b 0x27e1f283f300d9) (w 0x1b2057c1a90f05 0x19c402d40cf86aa 0x89c2d585530c4e 0x1f345c6405b84b2))) (q (q (w 0x20044c240f79742 0x100c3ca40fd957e 0xc240da40ff8db2 0x2bc2080c4c9099e) (w 0x28d426485d5035e 0x189432685df1592 0x19ac33689ff0ffe 0x10ac48688090cca)) (q (w 0x13dc23c84a308e2 0x42e1f684b6820b 0x3561bc80d50749 0x4363f18b8b1219) (w 0x7fc23e816111f1 0x252c20484608223 0x48e1fb8a42822f 0x14041f280370721)))))) (q (q (q (w 0x49626d881c806f 0x35a093c4570d91 0x101c36440d79106 0x11f45b984388253) (w 0x51e004872a8257 0xb7417280a11429 0xaa41c7837509da 0x1cbc1528b7a8143)) (q (w 0x18041ff84f7163e 0x964010414d884e 0x1ca20bcc71d02db 0x43c5188b0b055e) (w 0x19fc45b8525078e 0x24395871f0ce2 0x964131826d09ee 0x1c741b883190162))) (q (w 0x2de404086fe82fb 0x84c11d8ae3034e 0x154c117822902a6 0x374131826b02fa) (w 0x1b2412c82f90012 0xc64058871d0e66 0x8186e2 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(4,231),(6,1139528917520007281),(8,119860593524869),(9,4237311749177297981555786200275051154778791982),(11,119860593524871),(13,119860593524883),(14,18777597050398434003827652823878156341),(15,210469453936931386624741416977),(16,52),(18,138546787311701),(19,37729248325347791434723999827214144285145443786756),(24,12544348973408069525572),(25,1843324),(27,626464763342024317485643481222),(28,120960574341233),(29,7231862348606625349765),(31,4612122918173140230176),(32,8437762201608271202782193664729120),(33,125908847075524),(34,11400650854583381794869),(35,122609976574016),(37,1026908135946821732),(38,112710613344391),(39,8892267487368991350926),(40,309521886228262389716424663060),(41,999920077985456290),(42,118211594215559),(43,37783101264014818383667225),(45,37782916814576383022219300),(50,10330568516987066195975),(51,981900731069595794),(54,131956026753228),(55,1207015830378881028),(56,64682143530850379264073753),(59,20771337624602265529684672428978479136),(60,8892321549808993599661),(62,886458159475190208738879774740),(64,5111763972206778540680180593393696),(67,1720571877821046854),(68,139102651064468),(69,126038634221539773659914281),(70,62870046294216368882516103),(71,940927521757171778295085572116),(73,131956496638158),(74,139104328851662),(75,693271812246240726328182636550),(76,1031441426817777801),(77,12544200348019135275027),(78,19647332230744382502076436),(79,1139542661952872654),(80,1031445275242790952),(81,131955690741894),(82,14295908485),(83,4612122914324513988633),(84,16912449632),(85,3726535069304258691113),(86,126038375570805974517588009),(87,529902414494705247877689942041),(90,4612122903329531928601),(93,30528513107957241534947333),(96,2535563671855190409825249164050436),(99,16979329064),(103,1080987620258488526),(106,122060220391571),(107,1013428127953862803),(109,309517049934625066598818816032),(112,11806425149670160539665),(113,76170222351147474696445993),(116,68010268689594547740885152),(118,14508622630532926236950536),(122,7584178224),(123,34155733486817281222803473),(124,582581026488277597285617794656410508771332),(125,4132561619850535206916),(126,563012082741321788),(127,1026944425064693846),(128,61146779985817524549330004855967055916),(129,3992312526887182991684210175118659438808416288),(130,309519165886922851918522531905),(131,114363102429319),(132,131955824976004),(133,15101239443),(134,567611759503734255396903468784800263159852),(135,309518561313305554164122075180),(136,34156213151735781605679149),(137,37782990538505032326094884),(138,11363577191111498047513),(139,539806844529100956085009957009),(140,1135028063450693780),(141,11363649242107862130708),(142,2398261396959851085841),(144,122113314174702018944639008),(145,16980287621),(146,495449291499397152),(147,108207052178256419049234472),(148,122610245099560),(149,111234309995293603084910637),(160,15348082927576656674823),(161,197370525392999),(162,51177306242105847302383458256748224518),(163,835624),(164,307041169708493863709477290050),(165,139102582997078),(166,2553741615919974215794574816514152463185100840),(167,10330469437794794242065),(168,1013430876867125393),(171,13208377720165357707305),(174,37782510945671615986565152),(177,881497936505247464562423439365),(178,6247705145133200958469876819853316),(179,37783433323410446352719904),(180,11544076420),(181,15302230181),(182,8389140541),(183,125908376780932),(187,32038674249289998237229062),(188,8389107752),(189,16980287635),(191,126455515504774),(195,79172421034033),(203,18611342099260499994968268333807779889),(205,1769972931565568044),(207,8191322737215798501521),(209,122113314206249757130006560),(210,7933045796687095840900),(212,4612122914324849532953),(214,76171182027701718755057717),(216,1387137825576951828),(222,4612172442924828983328),(224,9298240007367076085908),(228,138554371768461),(230,277330607695589446404731625488),(232,14094969864054763257903),(236,37222724788102937235504225288597864583),(240,11806353092076122742801),(249,138546787295253),(254,1032511208379248949119349596181),(258,10920981420936351916049),(260,586852192503846489082196140073),(261,18135842811238431282331656),(262,72845455265533977341075596),(264,1445708812538994720),(272,1072075721021279122924192833544),(274,4169459609949052469280),(286,139103522553952),(287,139103590523025),(291,31133566403653505653219348),(304,139102448779348),(305,2398355985748044546068),(308,563012083076882480),(316,188022595969046),(323,80273342496835),(328,887298196832829572),(329,896305396087570564),(330,950348591616016516),(331,124804368744580),(335,1459212463857246217),(336,1459221259950268420),(346,1026937276964839556),(351,1468220762757849094),(352,188022595969094),(363,15101239429),(367,876630),(371,37480832969660160073408558),(372,279807698323486957053413761044),(373,1567320846489067604),(376,122105677222655503727239200),(377,15053020595190753755202),(379,9298240002969432629444),(384,7674566198024459092103),(399,33249260523574189116170278),(463,1012719580152844817852717539348),(473,1878069770197835802),(476,37783101322569309785456700),(477,76473007681313984837451938),(481,32040223973969267557703684),(482,1040449725718372514),(491,262472305979671137239970709570),(494,8301967182756440096913),(495,1017935026518900883),(496,8302021238599640678559),(518,123160269340830),(520,123314344747336099095494722),(523,871611341558262914637223264321),(525,8276094662233603991440655548694560),(527,8191336271656999207062),(535,15436906723),(537,309519165997544756919495245870),(539,34156213174253781957345348),(541,76472675441733133778714769),(550,1711436585125814331),(551,89464606292576719482421256),(562,563012082741321769),(565,940927525594490895379565289492),(568,13245325257006199382081),(569,3579082717203525926944),(570,279807395833728110513388732462),(579,13429734148748914294828),(581,37480722248663321169739820),(587,262474421489161483201370275844),(597,1013431976244936864),(603,14765695123),(608,549499633517871174),(613,15385071001762416369684),(626,59153140828614983371089976507165425700),(629,391830761445163027),(632,841829452995864751357164568580),(639,250084442072927238925756735520),(641,1062275868309898563590482837536),(651,14020088505352482988085),(652,59485103001838242485684987619474292740),(657,138001461330070),(660,210014305050723),(667,122060220833942),(669,945823066051963421149261996076),(670,117112081981461),(671,126035128835757662777286697),(672,15385147558008749203476),(674,1823994134176776196),(675,1842008532686258180),(678,3579060207452397240342),(679,16913268849),(680,4612100396326377136148),(681,3547445),(683,8191129076934062030993),(684,67101729398244386517729422),(685,3318029),(686,3547409),(687,1751958533056086060),(688,1135025313731870844),(689,18135842865286575351300104),(692,1387141674538803220),(697,3514649),(698,3547417),(700,3318043),(702,3252517),(706,96725429056282854917668884),(709,14295490707),(711,11363433067675876753413),(712,3547433),(713,14352044320389790793794),(714,16980418773),(717,1842030525603495980),(718,277330608654923736974124138512),(719,123709756727446),(720,14794766178158820032578),(721,14942340130748496445506),(723,8302025743298779676831),(724,1787965337157812228),(728,11806425149670160670752),(730,3910998008641085620268),(732,227056735281190),(733,80273342496875),(737,108206793811227406198693986),(739,3547457),(740,3252549),(741,1031444175731146949),(742,123709488275615),(743,3318085),(744,3099395315889445421062),(746,3318087),(747,3318109),(750,80273342496808),(751,108210888628097960200814670),(752,1026900988382969956),(753,954843394345042004),(754,80273342496832),(758,115465624150921100168511526),(760,2941269),(761,2150190453584585897409895756611588),(762,1139532766214004895),(763,31133049908314295937155076),(765,15089945617330784911409),(768,1013430876330262687),(771,1134987379439861884),(774,131951194325124),(775,3209972179399069605907),(776,963850593599782998),(780,9335178530961013194914),(782,1035908187637710950),(785,3416421),(787,3481957),(792,3449191),(793,3481959),(799,139102919499972),(801,80273342496792),(805,26296350424615403810635796),(806,3481969),(808,202866405638224),(811,1008886589873487968),(815,4612167959117216260137),(816,14056927926662725967904),(819,1607818055877165076),(820,51177427936563469212387987541813526534),(825,13208868674098198011987),(826,3137893),(835,11843372695856515293204),(840,4612194980714644938793),(850,14021128846212858257453),(866,1441187618040913952),(867,14429741119),(872,86871217586308),(881,13134545706772720951337),(883,7674638255618564169768),(887,10920936384940078211079),(888,267425577478387965482737369108),(890,15385147558008749203492),(893,25692699239116721896062996),(894,108211847827263496127111200),(901,10330415394599735599109),(903,30528586917451534510006291),(904,15384967400829514850324),(905,188022327025683),(907,13208377720165559361615),(919,4501514517373711433798),(931,11363649245956354228265),(935,123314603042287727034376258),(942,37783101291024319976538160),(946,13577312605488041173069),(948,138003139313814),(950,51177326569086128661915355073256505350),(952,202326246514736),(955,1387177408666705956),(956,139102919516319),(958,3023129),(966,210014909030479),(979,277331515939669825596911108140),(988,119860794368040),(994,30528513261094473681895444),(996,1540287703248683087),(999,154487894016032),(1000,10330559516384881221654),(1001,25636610110),(1003,210014305050715),(1005,15089733919008555704326),(1006,3210048738393241862152),(1007,11363577188362718978073),(1008,3383639),(1009,3416445),(1010,4612235510914415558688),(1012,4612235513113774497824),(1013,1585320401255964704),(1015,13960249479),(1017,132505782591621),(1018,122406174444903459155230726),(1020,188022327238678),(1021,307041169708493863709275947074),(1023,3383679),(1025,123709488226454),(1029,210014103412795),(1030,27918188606),(1031,1540287703248216071),(1032,8322285632),(1033,123709958094993),(1037,210014909112423),(1040,549474892828344352),(1042,20737663086),(1043,3416405),(1044,3579082728200118861844),(1046,197369921331262),(1047,122060220711071),(1048,3514721),(1051,120410952949910),(1053,25636610158),(1056,1013428127752511638),(1057,1720563081526566934),(1058,1017936126030790834),(1061,279807698323495988993156718633),(1062,122060220391559),(1065,4501500985682430394400),(1066,16778936483),(1068,14295867540),(1069,8322416704),(1071,711647910324084761),(1073,25636487219),(1075,34156213174254881468891184),(1077,262470492037476332793191841836),(1079,936862535100989575),(1080,125908377297028),(1081,118211795779732),(1082,1607853794636169276),(1083,3416373),(1085,25692699239112873404039188),(1086,123709488226466),(1087,30528992889958886600376340),(1088,118211594150023),(1089,14295867539),(1091,495431697299800096),(1092,4169428067158266871840),(1094,3514709),(1096,3383655),(1097,25636094003),(1099,123710025162792),(1101,139102516822221),(1102,123709756727494),(1105,8449608703087040037028),(1106,210014304854078),(1108,1860047126156558406),(1109,37783433282875301464260644),(1110,37783433282875301464145940),(1111,279804976653788186213557207060),(1113,14430027923),(1114,1612350795918647366),(1115,208915598639164),(1116,968382232652865668),(1117,13960249353),(1118,1062970472298815621),(1120,4612100385331395133472),(1121,37783101291024319976538153),(1122,11806208974137992618001),(1124,554661822473859659052858130574),(1125,125909249728676),(1129,33551491928950896100589612),(1130,3579082717203660242976),(1132,3137879),(1133,123709354033348),(1142,14647097636781151133702),(1143,936845490254913669),(1144,15369674915),(1145,279803767727882993844539785224),(1147,484582695801235959953653036336204828999716),(1148,34156213174254881670037540),(1149,959381083127947397),(1151,89618586804285),(1152,14429642776),(1153,16913399905),(1154,3514711),(1155,114362363814021),(1157,121510330744965),(1158,1711436585461653596),(1159,37783433354935644281241632),(1160,14020088513050473668653),(1161,196828688343107),(1162,1657386792527913008),(1163,4169401032363879858193),(1164,3121493),(1165,567044848352607465658708041748),(1166,1531291499445788692),(1167,1531274456545517588),(1170,1072182112987325703163883200532),(1171,14429642792),(1172,4612100396326712680473),(1174,1080990368634101844),(1175,69219231389185426411004063),(1176,1950085029682266120),(1177,2629913),(1178,563000536660770841),(1179,1783483730447679532),(1180,37783433354950489835978772),(1181,10134143016),(1182,14610298737421724516418),(1184,15385147560759206117436),(1185,125908376912020),(1187,122060220833990),(1188,89464680070542517336350758),(1189,981902929958592674),(1190,11363577184513824161817),(1194,465523892308099012833568045482388725547052),(1195,3481897),(1196,12581165902558564524052),(1198,1265559329550417942),(1203,139102583947288),(1204,139102583947304),(1205,1612349146651205670),(1206,1080943079768596521),(1207,1080943078694789144),(1208,131951059410985),(1209,124258908258427),(1210,495452590436761638),(1213,12987016787981436035104),(1214,14429642816),(1215,13134644792563942072388),(1218,1711436585461653564),(1219,968387732626989206),(1220,1711436584052072507),(1221,14698586308),(1222,132504910069896),(1223,25636610095),(1224,463924643528040470),(1226,3129451),(1227,1013431976379195554),(1230,71946615370702779726509972858693910534),(1232,7748142939086975578280643652861996),(1237,14905446628855839596585),(1238,108312969494662),(1240,10920927381589449711621),(1243,14508622630536774728974344),(1244,14094897793815267631136),(1245,968378385436033183),(1246,210014103388219),(1250,995413179688255574),(1252,14430126215),(1258,193520556679200),(1259,563003285909766176),(1260,120960709206164),(1261,1004420928095117376),(1262,1585335794821406752),(1265,13758505093),(1267,118211594543263),(1270,132504439890055),(1271,13960265861),(1273,3579082728200118468628),(1275,14899929223),(1279,1612345298024800335),(1280,108211847827261846859669536),(1282,116556554960980),(1285,1035950524204638342),(1289,3579082729299630096406),(1292,9335178527112722612397),(1297,87421308928040),(1298,118211795796118),(1304,120960709206212),(1306,1603340847884836900),(1307,4612122917624860639254),(1309,4612194980714980483113),(1310,120960574963845),(1313,14765695109),(1315,1603336997177827369),(1316,125908377288852),(1317,125909249589380),(1320,118211594543254),(1321,36875853429412795251048468),(1322,1026938368556441637),(1323,1878056574447427625),(1325,1724939137335443526),(1327,1139543212245663908),(1329,22951944259),(1330,235851083300934),(1332,123709487833223),(1336,1085498366040055973),(1340,13577312605486631624745),(1343,495449290693918752),(1345,125908377272518),(1348,125908847091925),(1349,97867676172351),(1351,125908242956420),(1356,96718677692073663508422681),(1357,1008926177124515936),(1360,1076486769141743812),(1370,1612349146650796070),(1371,14899929235),(1372,125908511531156),(1374,1139548160517701693),(1375,210015110439015),(1380,1720443784716410942),(1385,15089828501747556081668),(1387,15089914069593136472110),(1388,2150190453584401461496005454520324),(1389,11806353092076257017881),(1390,1711436585126027349),(1397,18777495616067495222851165422361100332),(1400,1819512527936544812),(1405,10330568516986596392967),(1407,8296352310013454361379438493581316),(1409,15237452008780970213426),(1419,14094452012776959737966),(1423,119860593524776),(1425,27039040427022260400586103174857123343236390338564),(1427,208915598762037),(1428,11363649248705133256724),(1432,11363487112520941248532),(1435,210014304714799),(1436,59847953106111429574983815),(1439,13429788191944442880044),(1441,10603896853),(1444,123151745458197),(1445,131948912222229),(1446,1026875696326549525),(1450,105014904504479),(1453,508967237542486033),(1460,1657386792527601711),(1464,3023169),(1468,132506520756388),(1470,1035945575193837702),(1473,262462935697620342260434788358),(1477,2535563671855448907461402672087084),(1480,13577312605487772336145),(1481,12544168821173281521669),(1483,11806425167262682431505),(1488,10330613552982870097937)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569913 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c7404081330d51 0x1c8c0d486a88103 0x84399871d0102 0x1ee437340819206) (w 0x1c7c2d4805f0d12 0x1d409c808c80bf 0x107419f80830d12 0x9a041c0590d92)) (q (w 0xf2c27180230f92 0x1f8c2a08229045e 0x16f42df87e110ee 0x85449b402784b2) (w 0x187c2a982290362 0x7ac0e7808300be 0x1cac0138a99050a 0x96409982f90012))) (q (q (w 0x1c7c39683050e3a 0x17e36480cb007a 0x138c10a81cf12a9 0x16141e58a99050a) (w 0x15043f085c50452 0x15b42b5857310ee 0x3c2041c13304b2 0x177404180eb00be)) (q (w 0x216405880c50186 0x1cac396871f0266 0x1aa438e83050012 0x20439980210e4a) (w 0xf4449a86a880bf 0x1c8c0bec7330103 0x9642a8405f80be 0x29440948b1e8313)))) (q (q (q (w 0x1c8c49383710a6e 0x1502094c05f02fa 0x5f62b6808307a6 0x1cac396871f0042) (w 0x5e4392871d0012 0x1142c241938162 0x8c08940458366 0x21ac08785450572)) (q (w 0x9c142804515e2 0x9b413783cb07a6 0x13dc01080b513ae 0x3ac07880cd0196) (w 0x1c7c39281790326 0x2c4004872b0e5a 0x1aa4094871d0266 0x252c4c340238e66))) (q (q (w 0x3743728837163e 0x102458f41938d92 0x4cc01f80208333 0xf1c399871d0d52) (w 0x4cc04180f0807f 0x9c02282848107 0xbcc56980b90106 0x9bc1e583d310d6)) (q (w 0x275c27b80b504da 0x24395872d0e3e 0x1c74099832504b2 0xf452185dc804f) (w 0x2e41e982f30a8e 0x28dc3258a130166 0x1cb438f8133004e 0x9e192871d04b2))))) (q (q (q (q (w 0x11627c83cb0fc9 0xdd458f80270d51 0x841c8836506e6 0x8c02f8733007e) (w 0x1c8a011c1290e4a 0x8e39980230102 0x9e0bb8ab50289 0x177a01fc0090f11)) (q (w 0x4a02fc42b0946 0xa94191408183a2 0x34c308408380ea 0x2e42c7414581b2) (w 0xfc00087968343 0x6ae34385b0834f 0x23a067c34d019d 0x35a047c8770fc6))) (q (q (w 0xb5c36840d78032 0x35c1b889c90b9a 0x96000802481af 0x29c20d7c2591389) (w 0x1e7434a83611542 0x21dc2df85b1118a 0x1c940a98169045e 0xadc0c084548363)) (q (w 0xa142a98a83045e 0x16fc317867109aa 0x6ac2a085170f3a 0x10a423b851f0f3e) (w 0x243cb88cb0892 0x1e0c0d783c70552 0x60401a81b08303 0x6bc39280090162)))) (q (q (q (w 0xd63c182a90086 0x250c005802f16f9 0xaa4004803502de 0xfb43c9400b8f06) (w 0x1ad43c1800b0266 0x1e0c15480430ea6 0x38c3ce40358042 0x22ba0b7c5310a66)) (q (w 0xe3c05884e9157a 0x148c2904181872e 0xaac27f8145049e 0x9ac1fb81810532) (w 0x5c436a8477110e 0x38c251831f11f2 0x1e5c52a87830406 0x5bc3c981330012))) (q (q (w 0xd43ca80210e4a 0xc02071c6b50ea6 0x128430884d70392 0xd8409c85df11de) (w 0x1e340f586950baa 0x162c14288c50242 0x2b42df862f0cee 0x1e7c27b82590daa)) (q (w 0x4cc071879d0a5e 0x1e0c3a987990d6a 0x1e4c00487970856 0x1e54010872502de) (w 0x1fcc1724035806a 0x9640fe894081c7 0x21ba0b7c3d10312 0x264524418186a2)))))) (q (q (q (q (q (w 0x10a016c2a9005a 0xd3c08340438552 0x13542204099802e 0x30c149829705ba) (w 0x26447888711492 0xaa402183f507ce 0x30c01680e28187 0xb6154804307ce)) (q (w 0x26604c83570fdd 0x19e1ba837300cd 0x6aa061c0690301 0x1943ed40e384b2) (w 0x128c4214107873e 0x15ac0c0c7e10ffe 0x2b6411541ab81d6 0xd7425541838306))) (q (q (w 0x10620d7c6c90276 0x101c0cc41b18796 0x1b401b83a28333 0x226c4f388810332) (w 0x1b241b886e50a5e 0x1c9c3728996806f 0x1c9c44b80370252 0x1c9a01bc0370252)) (q (w 0x18c403e406d912e 0x206c33f86790aa6 0x1f625184f70572 0x114413782bd004d) (w 0x1f8c3188281130a 0x19fc33b86790b8e 0x8a410a84e10946 0x243c4098186804f)))) (q (q (q (w 0x4a61f684f70e3a 0x11fc01387d707ad 0x1c7c39681290902 0x1c9403e841306fe) (w 0x24395871d006e 0x4a43eb8432804f 0x230410a867704de 0x1f401382290a82)) (q (w 0x2439584a3104a 0x1c7c38e80370e4a 0x110c1dc8728804f 0x70408c84ed0532) (w 0x12f42848391072e 0x1a2203ec33f07da 0x2c4013812f1026 0x128c38e802100fa))) (q (q (w 0x4ec21380090e56 0x1caa013c6a907da 0x1cc203ec009157e 0x1c740b68027035e) (w 0x1cc2013c6c90066 0x1cc04641198a5e 0x1a409c87b90aae 0x17d45118b5b0d12)) (q (w 0x48c251871d0d92 0x1cac29787310072 0x1c9c01183f70012 0x1512013c6e5004e) (w 0x15ac31081a302c6 0x202c5c140738b7a 0x1cc3ff85b90a56 0x4cc21584a30222))))) (q (q (q (q (w 0xf4354813309d6 0x1cb405883f70072 0xdc392871d0e3e 0x165439480090e56) (w 0x10ec13a81d880e7 0x1a2451180690272 0x2d6c1fb81230072 0x9c206871d0dca)) (q (w 0x1cc25180370826 0x31c01080090e56 0x108c05040378232 0xdc01187270842) (w 0x5e407e4027804e 0x8c39385330e62 0x2439580370e66 0xdc0138728806f))) (q (q (w 0x1c941b3814c804f 0x1a2409e815106be 0x19fc2e380e10d92 0x1f8c45b83d10e4e) (w 0x9c3918abf0cee 0xde38e816d0d52 0x206c26c88910b85 0x14ac36480dd04d6)) (q (w 0x1322039c7250946 0x95c0ff8227036e 0xe2459f84c88143 0x8a4115802b04ee) (w 0x1aa2063c0a102ca 0x15f40638119817a 0x2842cd89370c7a 0x1cc2d285ef0c8e)))) (q (q (q (w 0x137426d826f0042 0x1cb440d852b1016 0x9c39180250946 0x148c02a817e8143) (w 0x9fc127852109d2 0x9bc5b481f508ee 0x2e4c0b240c78396 0x24dc2be80bd129a)) (q (w 0x1aa4094c4df09c2 0x1c94218872d0b86 0x840138723004a 0x9443ef86a8827b) (w 0x112c01080c7027a 0x154c2e387250946 0x18c433b88270cfe 0x28433d864d0cf2))) (q (q (w 0x1c8c01287330e3a 0x31e2188037004e 0x9c39180251275 0x11440248176827b) (w 0x4a4010404992ea 0x19dc413867f0aa6 0x28433c86310092 0x1c8c39684a30862)) (q (w 0x82024c6a9004e 0x9c39186a9022a 0x1c9c56d86a88253 0x4a402481f50a62) (w 0x171c09e80c704d6 0x1c74050867f0aa6 0x12621880370e66 0x6e40108119045d))))))) (q (q (q (q (q (q (w 0x1240ff84c9036e 0x193433f85530946 0x1c8c38e80a10cf6 0xde2188037004e) (w 0x14bc01185330e4d 0x2cda01bc0370e62 0xdc0a3404984de 0x2b242988732806f)) (q (w 0x49a050c6470ffe 0x191c44880a104d6 0x174c2ef40a18946 0x26f4293819b09b2) (w 0x25a41fc8192818f 0x46601b80270046 0x1c8c1f889350e65 0x1c9c01b83c7004e))) (q (q (w 0x1bd201bc6a90232 0x96428b8941086a 0x8a08cc7e307a2 0x3a441741278a5e) (w 0x100c09d85a707c6 0x1c9c1ae86e50d92 0x1ffc03940e9824e 0x2bac20e40738c26)) (q (w 0x19ec095880b0092 0x40c44886330c8e 0x188c03987eb12f6 0x9c391871f0e5a) (w 0x128c01b87290856 0x185431781028093 0x1cac21584a30092 0x1ca438f872d0012)))) (q (q (q (w 0x3a43988399006e 0x12638e80270e46 0x1aa402481330e39 0x1cac05081008093) (w 0x204c0c3871f0012 0x244456e844d00da 0x1c9c0138723121a 0x1ca423c871d0092)) (q (w 0x13dc0748731006e 0x19943ff807c80db 0x1ccc074873100da 0xf1c082814680db) (w 0x1ca4396873300da 0x3a43988399006e 0x12439385310e3a 0x7fc129810c8093))) (q (q (w 0x3f438b867703ea 0x11c4251883b04d2 0x1c7c396802508f2 0x2439580370e52) (w 0x1c9401387230e3a 0xde29987310092 0x25a401b80230e4d 0x29e2011c0270092)) (q (w 0x50c45a402796e2 0x1c2c2a28120806f 0x22443ff85ec8093 0x25bc5c8406d8946) (w 0x1d7a039c6c10d02 0x184105407d835a 0x1bbc02440a18172 0x3a62e385750b22))))) (q (q (q (q (w 0x21ec469896b0541 0x7dc0c285cf079e 0x85c04d836b04da 0xa0414281210fd6) (w 0x82c02e80a10092 0x20c444685a51122 0x15cc07588770b7e 0x26e099822f0b5a)) (q (w 0xd1c5d0877d0999 0x41610182248207 0x2bc417881550135 0x4141a085a3110e) (w 0x4cc10183cf0792 0x27ca086c0bd0946 0x49609980bd024a 0x128c3a986b5006a))) (q (q (w 0x243cb852f0f3a 0x49e15f8036806b 0x66c43585d3075e 0x1e5418f811102ea) (w 0x9bc1a283410016 0x80c443822504da 0x8c08684a30266 0x1d9c00487970d6a)) (q (w 0x1e743a980350f32 0x2e0a580210a5e 0x8b2018c0310049 0x8a01ac5130a7a) (w 0x101c54d41298d22 0x7dc2cd412b8812 0x2b5c140828504da 0x4cc34b413d8d8a)))) (q (q (q (w 0x4d435b41438d02 0x23c41484135825e 0x52e299860c828f 0x14bc30383d100ed) (w 0x1a9c30e86ed0266 0xa4414385bb0012 0x18342f1814b0cae 0x26aa03bc2b5060a)) (q (w 0x13fc11782170fea 0x1ddc09988ff006a 0x154c33686ed0dde 0x56c31586270b22) (w 0x16ec01180210dc6 0x52c32b8299050e 0x13d4004861d0bc2 0x184403b837110aa))) (q (q (w 0x14bc38c40358522 0x1a9c148860d006a 0x1a9c14840358522 0x1c3c074862a80ef) (w 0x1874010815b0dc6 0x16ec37681330012 0x17841488299050e 0xd40a5865700ee)) (q (w 0x2f401040358046 0x13dc14886a71236 0x52c32b85e307a2 0x26b401a8a5f0c0e) (w 0xd203bc60d052e 0x183201ac077028e 0x33a03bc6070a5e 0x3740a240cf86ba)))))) (q (q (q (q (q (w 0x4ae201812a828b 0x9209ac1350285 0x15c012414393ba 0x51e23387a680af) (w 0x23a0a6c8f10775 0x36c012408f84b2 0x54612c817c81b7 0x17940d485330cad)) (q (w 0x190c306807702c7 0x230436381a482cb 0x1794099825900ee 0x195c51883c700ee) (w 0x178c1b8803511b6 0x7320b6c64302ca 0x5de0c7818b0d4a 0x16fc2b680650091))) (q (q (w 0x17840ad860f015a 0x16ec14380231496 0x5b43088297006a 0x179412c86430266) (w 0xd603b814b0cae 0x1dc01a81630bc5 0xd601086430c1a 0xe1427184df0de1)) (q (w 0x1aea03bc15b12b2 0x18d4043414b8012 0xf4428b41638cfa 0x1e0c20186d282f3) (w 0x2cc10b822a82fb 0x874422894a830b 0xe9432b8a25085e 0xaac15188b9078a)))) (q (q (q (w 0x61e1b889c90e02 0x1e120c9c90b1485 0x66605880bd1572 0x6320d2c2a51319) (w 0x20b445a418d8b0e 0x107a0d6ca25056e 0xab4084812b106e 0x19c4b941af854a)) (q (w 0xadc1638231006e 0x13403d8b391192 0x93c58b40678272 0x16242c3808b0ffe) (w 0x2664c580988367 0x2240bd80c50069 0x2d5408f804e8113 0x5ee2dc818c823f))) (q (q (w 0x111422482091145 0x6d62518824831b 0x14620dbc2550ad1 0x142c529821715b2) (w 0x28d41c28485079a 0x16b44488627111a 0xa6c14e85a50b56 0x10ac0ad887f045e)) (q (w 0x2bea0dcc02506ce 0x6ee06682bd12ba 0x6fe03081590ac5 0x1ffc036880b0be5) (w 0x80c578827f0b7a 0x39c024406d8946 0x255c2b985bf031e 0x2cc42d585ad10ee))))) (q (q (q (q (w 0x6fc2a2806d02aa 0x64c01a40498406 0x1ee03d807f00db 0x39e1548a8f071d) (w 0x21d424281610871 0xd20b0c25d090a 0x4600d80170022 0xbca00bc3c70c31)) (q (w 0x2c9c3e1401b8bf6 0x6fe1d68b028327 0x4fe09f813b0d05 0x5920e0c2071721) (w 0x5960358069156e 0x25044c4830f028d 0x9643f183d102f2 0x70e12c88aa828f))) (q (q (w 0x5a20e2c0690069 0x5401a4169917a 0x42007c019001e 0x2a2c4494015864a) (w 0x10242ac40198426 0x3741a9807f009e 0x104203fc00f0272 0x85404e41c7827a)) (q (w 0x2e5c5b881c0813b 0x221c1a0801a8393 0x274131801d14fe 0xae01583c2803b) (w 0x2762e385530b09 0x1c441178b290055 0x26e4500402b90ee 0x72e30f86370cfe)))) (q (q (q (w 0x2b5c0d1802b0b7d 0xf2420885a310d6 0x199c37141cd879e 0x19d429d41d182b6) (w 0x1b6427b86e302ce 0x420e9c6db0d9e 0xa8c0e989e7080e 0x14c5188a890532)) (q (w 0x74e007800906e2 0x170a0eac5090a69 0x234c0ebc6790c62 0x13dc21581670a76) (w 0x123c03c816883b3 0x1e1c03cc2a516f2 0x9ac136835703b2 0x4cc20480b50022))) (q (q (w 0x6f20b4c76301ba 0x22f434984770402 0xd44a589e30fe6 0x5a442680d50752) (w 0x1b4c06e883703aa 0x104c09981d3007e 0x8c1e883d30796 0x24ba06ac00f078e)) (q (w 0x1ae435181698812 0xa6405886bb03a2 0x9640298a3113b2 0x354359800f0012) (w 0x35601183c707a2 0x95c12885911645 0x80c37184ff0c56 0x7664e4800c83a7)))))))) (q (q (q (q (q (q (q (w 0x76e00487bb06e2 0x77600480bd0d75 0x6142a3850301f1 0x2ec479887700ba) (w 0x4cc101815b0082 0x73411f801480bb 0x245c136826f0d36 0x1eb409983cf003a)) (q (w 0x1edc3b983c900ba 0x1b6c35d80090ef2 0x1eec0ed803f03ba 0x2406a87bd0046) (w 0x2406a87bd0a5e 0x4442f9831e802b 0x7625182030156 0x1de411f81170021))) (q (q (w 0x884329403f801e 0xfc34980630382 0x2e4059801d0f0e 0x1b4c35980dd0266) (w 0x80c3b1878b0946 0x17605889d90f1e 0xf1c05889d90f22 0x3e600a80d50046)) (q (w 0xdc44ec89c90145 0x28a08bc7910147 0xadc01b40a3878e 0x11dc29084f50ed2) (w 0xf1c45782e9049e 0x56403741cd8406 0x68c10280850ab6 0x171c2c8855d013a)))) (q (q (q (w 0x18c1a381c10ca6 0x7343c3803f0d26 0x1b4c35980dd0266 0x1e2c3c7892d0406) (w 0x241e381170146 0x5406a802301f2 0x24f425284cc80df 0x5d40e988ed082a)) (q (w 0x164432489490ee2 0xf24371862b0c46 0xe0405f80b7079e 0x21610180bd0d5e) (w 0x4d434083470209 0x104c5a18901007e 0x2142518b4d017a 0x21605e86c103e6))) (q (q (w 0x154c3ff88630235 0x1d3c53c86530c8e 0xa34144887e813b 0xc7c0b9859b013a) (w 0x56c21580ab0222 0x170a04ec2030946 0x9ac44887ff0a52 0x1a0403981c90c8e)) (q (w 0x1ae435180dd007e 0x240c1e4809d0946 0x2141cc82df021a 0x244c2f884f08147) (w 0xa340018005000e 0xe6416f809d0146 0x21aa001c0850792 0x60c0b985530396))))) (q (q (q (q (w 0x56c05d89b7063e 0x132c406400591a6 0x140f682e704ee 0x26c12b825111a6) (w 0x1b04002c15b0266 0x1dec04283cf0792 0x71a003c0030f7e 0x15cc2ba85c50396)) (q (w 0xfc34f409b8266 0x1b7c04d80a39742 0x1b7c06e877b0f7e 0x1f1c00387b30d82) (w 0x8c03780850006 0x1e42001c01501aa 0xf1c05889d90a5e 0x18843ff8018800f))) (q (q (w 0x91c37180df00aa 0x28f425b829902da 0x14bc3c883711462 0x3540018007078e) (w 0x1b82003c0150046 0x1ed40298a3102d2 0x14bc00783c70f22 0x1e00380d50006)) (q (w 0x16403f81a50021 0x665d080f10d42 0xcfc19280790021 0x2cc4362841d10d6) (w 0x21dc2e2861f022a 0x642b685730aea 0xf1c37080dd106e 0x1f0c3bf83cf0792)))) (q (q (q (w 0x1b0c09987b503e6 0x138c3e240198a5e 0x1b0a02ac15b048e 0x1dfc3e181f3000a) (w 0xf2425e80190a5e 0x540018007079e 0x1e8a001c02301aa 0x5a436b40078a62)) (q (w 0x35c3d040158f42 0x5a429886d68033 0x2bc408481ac80df 0x1e943d484a30222) (w 0x28f403780d70032 0x1c1b880531462 0x14bc130800f0012 0xf1c28482eb0bae))) (q (q (w 0x14cc00a40198006 0x74429987a280df 0x276414c80b100de 0x96400480531462) (w 0x14cc3c2406f801e 0x1be011806f00f3 0x1e8c3d480fd0029 0x5605482590012)) (q (w 0x3fc36f80fd0db5 0x100c2e5808584b2 0x28c400a840107fa 0x2a4004839900a6) (w 0x33c2134015801e 0x4ec029c0dd106e 0x1e141cc817d0da6 0x64054806f002a)))))) (q (q (q (q (q (w 0x286200ac003078e 0x67c1d2826709d2 0x47200cc00f01ba 0x125434b844902a6) (w 0x37409581af007e 0x1be35b86d7001e 0x47434b80190dad 0xd4156818d02a6)) (q (w 0xf1c0378ab713ee 0x1c3d484a30d6e 0x14bc5a487a10012 0x16940df83da8137) (w 0x2b642af811b0c12 0xc7c186829d02e6 0x10ac02a80ab0222 0x1c28484a30136))) (q (q (w 0x2d243b587a50012 0x8c29787a90406 0x26e2988003002a 0x26ea05dc9331189) (w 0xd455b821d023e 0x278c026820d02fe 0x1fc09c801100ea 0x53a03fc00f06c2)) (q (w 0x20dc03f40bb8176 0x1b5c03fc00901ba 0x2a412c80bb0d2e 0x1ea401186b71692) (w 0xc00a809b0a9e 0x14e201805281ab 0x1b0400f88130d3d 0x7e12c815b1476)))) (q (q (q (w 0x2672029c13b00a5 0x9bc33f848102ea 0x230c55f826902f6 0x2f436f86cf0406) (w 0x33c45d40df84b2 0x1a8c36e80df054a 0x10041fe80110db6 0xab423540df8012)) (q (w 0x16fc0b688770fc6 0x217c1428ab713ee 0x1a8c05e881312da 0x37e02980df04b2) (w 0x37c042801f0db1 0x14cc02980090732 0xc04d80a9078e 0xe01180d5002a))) (q (q (w 0x12f4001850910b5 0xdc444086cc802b 0x28f425b816d003f 0xc3a883c706e2) (w 0x1d541e88760810b 0xc00a80850137 0x21604d8750802b 0x7e001801f0111)) (q (w 0x245c346823f008d 0x40a023c0bd0046 0x2263af868d12e2 0x2f404480190d99) (w 0x243ac84a30d5a 0x1ab402380230ebe 0x18bc2e140198ebe 0x11dc24c84cb16aa))))) (q (q (q (q (w 0x37403a83590646 0x1b34007842b13b6 0x2f404480550532 0x1d64011875f0946) (w 0x5a023c7570012 0x6744a584e90932 0x3740cf83a9074a 0x224366800f0ef2)) (q (w 0x8c3af84a3017a 0x1ab41e38019008e 0x1d443aa80090eb2 0x5e0018015003e) (w 0x188c4bf8a890ead 0x28c414c881b0cee 0x1d7c3ac808509ee 0x2400183c70ec2))) (q (q (w 0x5da00ac015002e 0x188c3f189570eee 0x5e2b6857110ee 0x111423b842910cd) (w 0xb9415b802f0892 0x22a200cc2ad13de 0x22742148647056e 0xcfc06782f7099a)) (q (w 0x1b3200fc2ad0032 0xf1c00a800300a6 0x5609987ce8007 0x21dc413891f0235) (w 0x27244f3806c805f 0x5a023c3710b16 0x68407d401782b6 0xe141c5850f09c6)))) (q (q (q (w 0x2f443b88270fc6 0x1b605e8827123a 0x1d6401859f0021 0x252a042c00f0529) (w 0x3c5aa409b801e 0x356007887c819f 0x22b2007c00f035d 0x1b8c24540df89ee)) (q (w 0x96433088b681e3 0xcbc4a340f98266 0x18fc04f814d0136 0xdc444d82a91512) (w 0xdc4440800c813f 0x3f6004875881f7 0x1d841b881d90ebd 0x1b344be803e81ff))) (q (q (w 0x2f43a840898112 0x2263b080890207 0x170c13588a5018d 0x19dc23e897d02ae) (w 0x1d4401780770c5e 0x10ac251839905be 0x224081875701fa 0x1d7c07e84a301fe)) (q (w 0x13dc02887568113 0x8741ef809a818f 0x22428489028137 0x3fe40880898d5a) (w 0x241a028c0bd00a1 0xab400f897106be 0xadc52d8abe803f 0x10a427684a3074e))))))) (q (q (q (q (q (q (w 0x42403a82a51496 0x128c2848755003e 0x2c443940758ebe 0x2c606b80c7030e) (w 0x2c43a880510ead 0x13dc3af80fd00ea 0xc356808901fe 0xfc36d40518046)) (q (w 0x1f3c34d87d10192 0x1e2409980bd01ee 0x206a03ac0090d76 0xd1424540898ffe) (w 0x191c2c28a790992 0x9bc04485bd0b4a 0x128c101885304da 0x20c409e841a8163))) (q (q (w 0x170c31b86350b8e 0x13f4444826b018f 0x1b4c06e80b109b2 0x2c610184a30ec6) (w 0x261a064c4a30249 0x37402e80950586 0x4cc06486d30162 0xfc09a405d8a12)) (q (w 0x136427e80c6812b 0x80c444826b0946 0x191c01f80728163 0x240404a80b10112) (w 0x128c02e86af0d46 0x10c429a809f00ea 0xfe209839905be 0x76c3c480bd005d)))) (q (q (q (w 0x3e409980410f7a 0xb7c00486bb0f5a 0x3ec3da405d8732 0x1b8203ac7870db2) (w 0xdc44e4800d008e 0x9ac0eb8524801b 0x1b4c06e88870162 0x1d4215800d0ec6)) (q (w 0x128c07c81330192 0x13f4093400d8406 0x174c476809d05de 0x3ec0cd89370d66) (w 0xc7c361817302ea 0x1a8c51d80ab0222 0x128c00686af0d72 0xb7c101803f00ba))) (q (q (w 0x54051400d8732 0x1e3c5a586df01ba 0x1b042098535013e 0x11c36f403f801a) (w 0x18543f5800480bb 0x1dc02a802f061e 0x1f43c785091696 0x4cc01f87b300ba)) (q (w 0x3436087bb0ef6 0x8c16f80090006 0xe12002c0510732 0x191c41388910ce6) (w 0x6419f8a790c92 0x1bc4fb8ab702da 0x1e8c0cc87850946 0x80c0048531013e))))) (q (q (q (q (w 0x1b6c0498052801b 0x19943ff8abf0012 0x14d412c80d5116e 0x29e2006c00d0152) (w 0x18bc324805f13fe 0x3b201fc42b0946 0x74014806101a2 0x188c0c28a470dc6)) (q (w 0x15942e9803f10ee 0xc7c0b981750336 0x8f40ad80ab0222 0xb7c00480070946) (w 0x1400682030732 0x1e001802300a2 0x1eb445b80890cc9 0x2a451d825909ee))) (q (q (w 0x24001800d000e 0x1e02880050046 0x210453483790109 0x14c400f81090d46) (w 0x3600486bb0946 0x174c476802f007d 0x5cc0ba819b126e 0x1ae40558111063e)) (q (w 0x128c06b86b3001a 0x1c35786bb0d6e 0xb7c00480030406 0x141cc802300a2) (w 0xd7c0b282e4800f 0x1b7c34f8403001e 0x9642a085bf118a 0x35c3c785310152)))) (q (q (q (w 0x96406f400d8f52 0x1ecc0ad85310152 0x35c3c78b4b001a 0xc00386c10f52) (w 0x16002802300a2 0x1e34689711721 0x363c481a90f79 0x22cc25b88830135)) (q (w 0x10bc4e480a5006a 0x3e004802d06e2 0x15b403f8ba10d19 0x2f4218806d003f) (w 0x12f442d80a704ba 0x1d5c017801e8053 0x1d4405e86cd0052 0x140018023001e))) (q (q (w 0x7e2998754801f 0x1b4a007c005001e 0x103a014c6e10352 0x294425b821d07be) (w 0x2942b080350a6e 0xbe1b889c90826 0x22b437781850fe9 0x56c57885910aa6)) (q (w 0x1b3c36d81670ce2 0x13dc46088b70db2 0x11c01782590266 0xe64016842f05be) (w 0xbe011852f0012 0x1fc35080151741 0x14bc011879103e6 0x1fc3494015805e)))))) (q (q (q (q (q (w 0x22dc33885c7118a 0x8c00a81a904b2 0x14bc0178029005e 0x35c02386d6802b) (w 0x14cc49487848053 0x3c00a80a90052 0x3e002852f0006 0x8c0f0807f0d01)) (q (w 0x144c33885c70d46 0x14bc36184f704b2 0x14cc35b40158d5a 0xc00780150053) (w 0xc3421b4003800a 0x943fd81490622 0x1ffc3268080800b 0x15b42b585710fc6))) (q (q (w 0x9c4564400f89ee 0x19942a987ff036e 0x16dc27b80130ce2 0xae439740138b42) (w 0x194c0318930802b 0x5cc1cf8101026e 0x3c0ca819103e2 0x16842bd82f30026)) (q (w 0xf0c0ac8204801f 0x22341cf8387026e 0x16ac2d689570ae6 0x15ec1798367017a) (w 0x5642d440138b42 0x4c114822f042e 0x6ec02b800f0a1a 0xf3449e8367017a)))) (q (q (q (w 0x136c532401387aa 0xbe15c803702c6 0xac0af85fd15fd 0x6c10b875d15e2) (w 0x6d408a8229045e 0x168c1b380bd04b2 0x19443b2401b85e6 0x263c2da402b868a)) (q (w 0x3aa01bc7ff0fa6 0x17f41ce403f82a2 0x941b380bd011e 0x14646c8278808f) (w 0x44c56984ad05e5 0x1fa402284970fba 0x13dc0ad813100c6 0x15ac12a803680a7))) (q (q (w 0x18c0988ba10416 0x62c01b858680ab 0x2e402982550be6 0x4c4031860f00aa) (w 0x10ac27b816102b6 0x1fe4241876c80a7 0x1f843718a35101e 0x15b42b588770c46)) (q (w 0x4cc01f405582b6 0x27542e886e2807f 0x181430f862b101e 0x2cc05e815b01d2) (w 0x56c0a340578266 0x57430a81cf03ee 0xf440a188d508e6 0x28202ec02504b2))))) (q (q (q (q (w 0x139440d405f82b2 0x189c38b81570fae 0x16942d588910ffe 0x56447940638856) (w 0x124178854500c2 0x1260d584eb019a 0x16f444887ff010d 0x2c3cf406d8b62)) (q (w 0x18fc06180108017 0x1bc02686cc80df 0x191c37180070532 0x68424b40078c42) (w 0x206c00284dd0056 0x22443ff88b50fae 0xbc0318185000e 0x1d843ad874d0946))) (q (q (w 0x1d54005815b0856 0xe400180090eb2 0x8c09180e70eae 0x1d44356876107ee) (w 0x1d7c001800b004a 0x2e403088f2800b 0x10404582f10a8a 0xf43d6815b0c1e)) (q (w 0x1edc091803901ce 0xfdc09980090ee6 0x174412b80f0800f 0x9b42d88065122a) (w 0x191c059834504de 0x221c2de856b0c42 0x128c0c081ab044a 0xae0998203004a)))) (q (q (q (w 0x19fc3eb4041800e 0x3943ed82210e9e 0x128c11280cd0092 0x58a024c2030266) (w 0x1241458a63120a 0x1ba024c20301ea 0x102031c04d0532 0xc00580070092)) (q (w 0x1ef2003c0050046 0xc00580090056 0x2400387bd0092 0x1401180030016) (w 0x11d402887d6800f 0xbc18f88f902e6 0x1e84251815b0156 0x2c3b582030086))) (q (q (w 0xfdc00180090f46 0x11dc0d9402f8152 0x56c00e88f91362 0x32c02187a10946) (w 0x1e9405483f7005e 0x2400387a30ed6 0x8c10180030016 0x19c0394007800a)) (q (w 0x16437186230c92 0x6cc2e4818f053e 0x5cc23b847b126e 0x44418f88f902e2) (w 0x1ae406c815b0156 0x10bc01c80f50946 0x80c00186b70086 0x52c351800907ee))))))))) (q (q (q (q (q (q (q (w 0x2c01280050046 0x1c36180070006 0x1e140158022800f 0x143c88009034e) (w 0xc0058025000e 0x69c00280230092 0x1c3c287910012 0x259c001800b004a)) (q (w 0x2c01280070f22 0x275447b40078006 0x187c315825704f2 0x2644074864b0c0a) (w 0x10ac0ad80570c1e 0x1efc3bd80430f66 0x1f1c1fb80090f76 0x2c09980250f1e))) (q (q (w 0x1c3d480050006 0x18c371401d8046 0x3a408e862b0d3e 0xd43d9815b00ae) (w 0x243dd81230086 0x162c09987bf0ef6 0x943c787c707ee 0x8c00e80cb0dbe)) (q (w 0x2c00387a9000a 0xcc00386c10006 0x1e06c8034800b 0xbca00ec1d50009) (w 0x185431781070dfa 0x11943ab402b8ada 0x8c021800501fa 0x1f5a017c01d07da)))) (q (q (q (w 0x16f415c84330ffe 0x4bc070806d037a 0x230c136826f0406 0x12c046403384b2) (w 0xcc34c835f00d2 0x28ec3b786d90276 0xbc51d87950f5a 0x2400180230086)) (q (w 0x741f68039000a 0x4a402186b88073 0x1401c802f04b2 0x42017c01d07da) (w 0x18041af804d07c2 0x231436f869f027e 0xb5c01a875f07da 0x22c2df86c10216))) (q (q (w 0x96401180430f66 0x741f6802f0ebe 0x2bc3c9402f800a 0x3600687a28073) (w 0x2e2a020c0030ea5 0x10e27b8367002a 0x4a024c7ff157d 0xf341ea800f08f2)) (q (w 0x13dc00a801a801f 0x24a41e683d506ce 0x6e15289248027 0x12e1ce85f70735) (w 0x17ba028c02f0ea1 0xe1412a825d006e 0x13dc00a800f0aa2 0x1d343ad80bd06ce))))) (q (q (q (q (w 0x144209800501fa 0x1ab4020801d0046 0x1b743678012801f 0xcfc01380e0806f) (w 0x9e40984270d2a 0x4433f801b0ced 0x180401383ff157e 0x4ec2518a3b0f2a)) (q (w 0x1a5200dc2590daa 0x64097814507ba 0xf1c049842501c6 0x2f413586d50036) (w 0x1e0c3ca84a30eba 0x80c12c80030f2e 0x1400e80231476 0x6e004802f001e))) (q (q (w 0xa940268a0b05b9 0xd7c40983ff0022 0x2ec300869b004f 0x24a405e813b078e) (w 0xc3c487ad0db6 0x28ec12c802f0012 0x140078023003a 0x4423b8082809b)) (q (w 0x180440983ff04d2 0x1a008c35f0276 0x4404983dd01a6 0xcc349835f0032) (w 0x28ec3b187870da6 0x80c3ae826b0946 0x44347400784b2 0x4434e40198ede)))) (q (q (q (w 0x2ec00c80130f5e 0x24a405e8037078e 0xbc00d804d000e 0x8c51d820304b2) (w 0x1e00e800f000a 0x14ec0ac849714b5 0x2cc411784e1042e 0x128c27b81b50452)) (q (w 0x11fc31783b304b2 0x15e4425845101e6 0x85c3348af1057a 0x128c1148b3109c2) (w 0x80c3ae826d04de 0x502008c259036a 0x3040aa89110fc6 0x13dc35780150086))) (q (q (w 0x1d74136826f06ce 0x2fc05b82590406 0x5602486648027 0x22dc59380130021) (w 0x964359814b002a 0x8c00386b50d5e 0xbc0028003001e 0x1a7c3008026800f)) (q (w 0x8c0dc80bb0f66 0x154436f83c70276 0x1efc3bd80090f76 0x1e3c3af8259017a) (w 0x1c001879d005e 0x1c3608005003a 0x140168794800b 0x242003c0030f06)))))) (q (q (q (q (q (w 0x1ec09c88ef038a 0xa1434a81eb06c2 0x162c05685bf03c2 0x1e0c00286d5000e) (w 0x2c09982590046 0x1e4a003c0410006 0xc00280070a66 0x1042998038800f)) (q (w 0xc005800706fe 0x1e340cb4007800a 0x24142e3867d050a 0x125c2a683a10c0a) (w 0x13dc01f80b90166 0x9644eb83d3008a 0x482005c0b504da 0x3e17985450422))) (q (q (w 0x290c2a2803d0069 0x59c2c583c715e2 0x183c02f815d1042 0x13dc3d181330db6) (w 0x1ef4299815b04b2 0x1d64016852f0f5a 0x1400487730f6e 0x3ba008c0070046)) (q (w 0x4e0ad860f00aa 0x188c41881b10055 0x14c00b40158c52 0x16400980cd012e) (w 0x10f414c809916fa 0x2400187e9002a 0x56c1bf874d0eb6 0xb43ab842b0046)))) (q (q (q (w 0x14bc3b084f70022 0x1425e85330eaa 0x27b401a4013800e 0xea00ac36111f6) (w 0xd4155806b018a 0x5ac00a88c901b2 0xd8403d804f019e 0x4c4366868d0b16)) (q (w 0x14cc3aa8013025a 0x4e0028003005a 0x3a00bc52f0009 0x32c06683d315a6) (w 0x2c4eb804500be 0x1672005c13304b2 0x10744ea82b70582 0x181430f81cb002a))) (q (q (w 0x183c08e80e90d42 0x1ed42c5815b00ae 0x2c00b802d0dc2 0x440118005097a) (w 0x3e00980070266 0xb42fe8a570edd 0x1f8c0c9401994c6 0x3c4ca852f0cee)) (q (w 0x1400380230032 0xb429987a0801f 0x181440785448033 0x183c41080e915e2) (w 0x6e27b825900be 0x9ec57889b10a89 0x19dc37787130fa6 0x6c05685890bfa))))) (q (q (q (q (w 0x5840ad800704b2 0x6421580230026 0x2a427b8011000a 0x1daa008c00f002e) (w 0x197c008401b8a66 0x5c05480190036 0x8c0028013001e 0x9742af85e6801f)) (q (w 0x29c185834b04aa 0x20a409884af095a 0xf4403884f71272 0x941b380bd01b6) (w 0x1d6c3ac874d0ea2 0x1c00780090006 0x2812008c005097a 0x1e243c587630016))) (q (q (w 0x24008813300ba 0x1c0118005097a 0x7c002400b801e 0x1e400240118016) (w 0x32009c00b001e 0x3c00280090a66 0x1c00980110002 0x12b415c84c08003)) (q (w 0x11c0aa8486801b 0xd9c1e18ad30df6 0xf542c9863905e6 0x2f412c8551079a) (w 0x113c41d400f804a 0x1f843ff89570736 0x56411785a50b56 0x6e425e800f00c2)))) (q (q (q (w 0x9641b384f7001a 0x8c0028025017a 0x1c00980110002 0x1e29987a48003) (w 0x14003801b0001 0xadc00a40018016 0xf2c3ff89a0800f 0x1d1c0e184830b4a)) (q (w 0x96400086af00b6 0x17f2005c15b09ee 0x8541cd810f0a7e 0x10ac0b0800b09c6) (w 0xc00086b50d5e 0x12b425784f704b2 0x3601686b88017 0x14000852f0d85))) (q (q (w 0x1a04003800a801f 0x19dc2c581e11076 0x3435180ad0b7e 0x96400486bb0d7a) (w 0x3c00280010d5a 0x435940078046 0x140008029000e 0x2dc05f804a800f)) (q (w 0xf440b781890bfa 0x1ae400486bb06ce 0xc35a8007004a 0x12005c0010d5a) (w 0x2c35b400d8a66 0x105a005c001001a 0x24640bc400d8bd6 0x9414d84830062))))))) (q (w 0x1f24476800c801f 0x4642fe86150282 0x56c1b383d1001e 0x96401186bd0372) (w 0x9400284bd0d5a 0x2c00186b5000e 0x435780090d76 0x8400280010052))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h15 h28 h44 h47 h52 h58 h59 h63 h64 h78 h91 h100 h108 h116 h122 h124 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u128 := (R u124 (R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123) 124)
  have u92 := (R u124 (R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123) 124)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u90 := (R u124 (R u92 (R u91 Z1424 91) 92) 124)
  have u96 := (R u124 (R u92 (R u91 Z1427 91) 92) 124)
  have u84 := (R u124 (R u92 (R u91 Z1429 91) 92) 124)
  have u76 := (R u124 (R u92 (R u91 Z1430 91) 92) 124)
  have good : Claims4 f s2569913 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1199,Z2413,Z3721⟩,⟨(R Z349 u69 69),(R (R Z1629 u28 28) u64 64),Z2768,(R Z3895 u76 76)⟩,⟨(R u78 Z702 78),(R u101 Z1898 101),(R u121 Z3137 121),Z4000⟩,⟨Z990,Z2135,Z3500,Z4100⟩⟩,⟨⟨(R u1 Z37 1),Z1293,(R u128 Z2464 128),Z3775⟩,⟨(R u65 Z437 65),(R Z1735 u36 36),Z2806,Z3916⟩,⟨Z771,(R u101 Z1941 101),(R Z3209 u122 122),(R Z4021 u84 84)⟩,⟨(R u85 Z1062 85),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3557,Z4133⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1458 21),(R (R Z2588 u116 116) u122 122),Z3820⟩,⟨(R Z481 u14 14),(R Z1788 u36 36),Z2863,(R Z3936 u76 76)⟩,⟨Z830,Z2019,Z3322,(R Z4042 u90 90)⟩,⟨(R u85 Z1107 85),(R u101 Z2317 101),Z3616,Z4155⟩⟩,⟨⟨Z155,(R Z1524 u14 14),(R (R Z2644 u116 116) u123 123),Z3866⟩,⟨(R Z560 u76 76),(R (R (R u100 Z1868 100) u108 108) u116 116),(R u57 Z2927 57),(R Z3979 u15 15)⟩,⟨Z901,(R u100 Z2056 100),Z3410,(R Z4077 u96 96)⟩,⟨(R u85 Z1167 85),Z2356,Z3666,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1205,Z2426,Z3742⟩,⟨Z392,(R u37 (R u1 Z1666 1) 37),Z2777,(R Z3900 u84 84)⟩,⟨(R u78 Z714 78),(R u37 Z1907 37),Z3158,Z4004⟩,⟨(R (R Z1011 u28 28) u52 52),(R Z2142 u58 58),Z3509,Z4117⟩⟩,⟨⟨(R u1 Z44 1),(R (R Z1311 u28 28) u58 58),Z2488,Z3782⟩,⟨(R u65 Z446 65),(R u100 Z1752 100),(R u63 Z2814 63),(R (R Z3922 u76 76) u84 84)⟩,⟨Z775,(R u37 Z1961 37),(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64),(R Z4026 u84 84)⟩,⟨(R u85 Z1068 85),(R (R Z2221 u108 108) u123 123),Z3566,Z4137⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1490 85),(R (R Z2593 u116 116) u122 122),Z3827⟩,⟨Z512,(R u100 Z1799 100),(R (R Z2881 u52 52) u64 64),(R (R Z3963 u15 15) u84 84)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z2033 u36 36),Z3328,(R Z4046 u90 90)⟩,⟨(R u85 Z1112 85),Z2330,Z3620,(R u85 Z1112 85)⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z1548 u90 90) u96 96),(R u37 (R u21 Z2716 21) 37),Z3875⟩,⟨Z576,(R u37 Z1874 37),(R u121 Z2940 121),(R Z3984 u90 90)⟩,⟨(R (R Z930 u84 84) u90 90),(R u57 Z2070 57),Z3430,Z4084⟩,⟨Z1180,(R u78 Z2365 78),Z3690,Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1230 u84 84) u96 96),(R Z2433 u127 127),Z3756⟩,⟨Z404,(R u101 (R u65 Z1692 65) 101),Z2792,Z3905⟩,⟨(R u78 Z719 78),(R u37 Z1913 37),(R (R Z3180 u58 58) u64 64),Z4008⟩,⟨(R u21 Z1044 21),(R (R Z2166 u108 108) u122 122),Z3515,Z4122⟩⟩,⟨⟨(R u65 Z65 65),(R u92 (R u91 Z1368 91) 92),Z2541,Z3787⟩,⟨Z459,Z1757,Z2829,(R Z3927 u76 76)⟩,⟨Z795,(R u101 Z1987 101),(R u128 (R u124 Z3302 124) 128),(R Z4030 u84 84)⟩,⟨(R u21 Z1078 21),(R u37 Z2285 37),Z3598,Z4143⟩⟩,⟨⟨(R u65 Z128 65),Z1501,(R (R Z2615 u52 52) u59 59),Z3831⟩,⟨(R (R Z538 u15 15) u27 27),Z1809,(R u128 Z2887 128),(R Z3968 u15 15)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z2044 100),Z3337,(R Z4068 u96 96)⟩,⟨(R u21 Z1133 21),Z2341,Z3641,(R u21 Z1133 21)⟩⟩,⟨⟨(R u78 Z284 78),(R (R Z1574 u15 15) u27 27),(R u101 (R u85 Z2742 85) 101),Z3879⟩,⟨(R (R Z591 u28 28) u44 44),(R u37 Z1882 37),(R u121 Z2944 121),Z3990⟩,⟨Z936,(R u121 Z2093 121),Z3436,Z4088⟩,⟨Z1189,(R u78 Z2371 78),Z3708,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1256 u27 27),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3761⟩,⟨(R u1 Z411 1),Z1712,Z2799,Z3910⟩,⟨(R u78 Z723 78),(R u101 Z1936 101),(R u128 Z3186 128),Z4014⟩,⟨(R u21 Z1057 21),Z2170,Z3524,Z4127⟩⟩,⟨⟨(R u65 Z71 65),(R u92 (R u91 Z1375 91) 92),(R (R Z2563 u52 52) u58 58),Z3810⟩,⟨Z473,Z1782,(R Z2853 u127 127),(R Z3932 u76 76)⟩,⟨(R u78 Z805 78),(R u101 Z1998 101),Z3318,(R Z4037 u90 90)⟩,⟨(R u21 Z1085 21),(R u101 Z2310 101),Z3612,Z4149⟩⟩,⟨⟨Z141,Z1513,Z2636,Z3837⟩,⟨(R u91 Z555 91),(R u100 Z1845 100),(R u57 Z2923 57),(R Z3973 u15 15)⟩,⟨Z897,(R u100 Z2050 100),Z3359,(R Z4072 u96 96)⟩,⟨(R u85 Z1156 85),(R Z2352 u14 14),Z3651,(R u85 Z1156 85)⟩⟩,⟨⟨(R u78 Z293 78),Z1609,Z2764,Z3883⟩,⟨(R u78 Z647 78),(R u101 Z1891 101),(R u57 Z3111 57),Z3996⟩,⟨(R Z962 u27 27),(R u121 Z2106 121),Z3447,Z4093⟩,⟨Z1194,(R u78 Z2375 78),Z3715,Z1194⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1200,Z2415,Z3722⟩,⟨Z372,(R (R Z1631 u28 28) u64 64),Z2770,(R Z3897 u15 15)⟩,⟨(R u78 Z703 78),(R u101 (R Z1904 u69 69) 101),(R u121 Z3138 121),Z4001⟩,⟨Z992,(R (R Z2138 u44 44) u58 58),Z3501,Z4114⟩⟩,⟨⟨(R u1 Z38 1),Z1294,(R u128 Z2469 128),Z3776⟩,⟨(R u65 Z440 65),(R u100 Z1749 100),(R u63 Z2811 63),(R (R Z3919 u15 15) u76 76)⟩,⟨Z772,Z1957,(R u63 Z3226 63),(R Z4023 u84 84)⟩,⟨(R u85 Z1064 85),(R (R Z2217 u108 108) u123 123),Z3560,Z4134⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1475 85),(R (R Z2589 u116 116) u122 122),Z3823⟩,⟨(R u78 Z492 78),(R u100 Z1796 100),Z2869,(R Z3938 u76 76)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2020,Z3323,(R Z4043 u90 90)⟩,⟨(R u85 Z1108 85),(R u101 Z2320 101),Z3617,Z4158⟩⟩,⟨⟨Z158,(R Z1525 u14 14),(R (R Z2645 u116 116) u123 123),Z3868⟩,⟨Z566,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u57 Z2928 57),(R Z3981 u84 84)⟩,⟨Z903,Z2061,Z3412,Z4081⟩,⟨(R u85 Z1168 85),(R u78 Z2359 78),Z3668,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1206,(R Z2429 u127 127),Z3746⟩,⟨Z400,(R u37 (R u1 Z1672 1) 37),Z2778,(R Z3901 u90 90)⟩,⟨(R u78 Z716 78),(R u37 Z1908 37),Z3166,Z4005⟩,⟨(R (R Z1013 u28 28) u52 52),(R (R Z2143 u44 44) u58 58),Z3510,Z4118⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1312 u28 28) u58 58),(R u57 Z2490 57),Z3783⟩,⟨(R u65 Z447 65),(R u100 Z1753 100),(R u63 Z2815 63),(R (R Z3923 u76 76) u90 90)⟩,⟨Z776,(R u37 Z1970 37),(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64),(R Z4027 u84 84)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2276,Z3568,Z4139⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1493 85),Z2594,Z3828⟩,⟨Z516,(R u100 Z1800 100),(R Z2883 u64 64),(R (R Z3964 u15 15) u90 90)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z2034 u36 36),Z3331,(R Z4048 u90 90)⟩,⟨Z1129,Z2332,Z3632,Z1129⟩⟩,⟨⟨(R u100 Z180 100),Z1553,(R u37 (R u21 Z2719 21) 37),Z3876⟩,⟨(R (R Z588 u28 28) u44 44),(R u37 Z1875 37),(R u121 Z2941 121),(R Z3987 u96 96)⟩,⟨(R (R Z931 u84 84) u90 90),(R u57 Z2074 57),Z3432,Z4085⟩,⟨Z1182,Z2366,Z3691,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1235,Z2435,Z3758⟩,⟨Z405,(R u101 (R u65 Z1698 65) 101),Z2795,Z3907⟩,⟨(R u78 Z720 78),(R u37 Z1914 37),(R (R Z3181 u58 58) u64 64),Z4009⟩,⟨(R u21 Z1045 21),(R (R Z2167 u108 108) u122 122),Z3517,Z4124⟩⟩,⟨⟨(R u65 Z67 65),(R u92 (R u91 Z1369 91) 92),Z2551,Z3789⟩,⟨Z462,Z1758,Z2838,(R Z3929 u76 76)⟩,⟨Z796,(R u101 Z1995 101),(R u128 (R u124 Z3307 124) 128),(R Z4032 u84 84)⟩,⟨(R u21 Z1080 21),(R Z2299 u47 47),Z3601,Z4144⟩⟩,⟨⟨(R u65 Z129 65),Z1504,(R (R Z2616 u52 52) u59 59),Z3832⟩,⟨(R u91 Z550 91),Z1810,(R u128 Z2893 128),(R Z3970 u15 15)⟩,⟨Z883,Z2047,Z3339,(R Z4069 u96 96)⟩,⟨(R u21 Z1140 21),Z2343,Z3644,(R u21 Z1140 21)⟩⟩,⟨⟨(R u78 Z287 78),(R u91 Z1591 91),(R u101 (R u85 Z2745 85) 101),Z3880⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u37 (R Z1888 u5 5) 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3991⟩,⟨Z943,(R u121 Z2096 121),Z3437,Z4089⟩,⟨Z1190,Z2372,Z3710,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 (R u91 Z1274 91) 121),(R (R Z2459 u47 47) u64 64),Z3762⟩,⟨(R u1 Z421 1),Z1729,Z2802,Z3911⟩,⟨Z754,(R u101 Z1937 101),(R u128 Z3187 128),(R (R Z4017 u84 84) u90 90)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3525,Z4128⟩⟩,⟨⟨Z87,(R (R u91 Z1393 91) u123 123),(R Z2564 u52 52),Z3816⟩,⟨Z474,Z1783,(R Z2856 u127 127),(R Z3933 u76 76)⟩,⟨(R u78 Z807 78),(R u101 Z2000 101),Z3319,(R Z4039 u90 90)⟩,⟨(R u85 Z1103 85),(R u101 Z2311 101),Z3613,Z4150⟩⟩,⟨⟨Z146,Z1515,Z2639,Z3840⟩,⟨Z556,(R u100 Z1848 100),(R u57 Z2924 57),(R Z3974 u15 15)⟩,⟨Z898,Z2052,Z3378,(R Z4073 u96 96)⟩,⟨(R u85 Z1157 85),(R Z2353 u14 14),Z3661,(R u85 Z1157 85)⟩⟩,⟨⟨Z331,Z1614,Z2765,Z3884⟩,⟨(R u78 Z648 78),(R u101 Z1892 101),(R u57 Z3112 57),Z3997⟩,⟨(R u91 Z980 91),(R u121 Z2109 121),Z3472,Z4095⟩,⟨Z1195,Z2376,Z3716,Z1195⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1201,Z2417,Z3724⟩,⟨Z379,(R (R Z1632 u28 28) u64 64),Z2771,Z3898⟩,⟨(R u78 Z705 78),Z1905,(R u121 Z3150 121),Z4002⟩,⟨Z995,(R (R Z2140 u44 44) u58 58),Z3505,Z4115⟩⟩,⟨⟨(R u1 Z39 1),Z1305,(R u128 Z2475 128),Z3778⟩,⟨(R u65 Z441 65),(R u100 Z1750 100),Z2812,(R Z3920 u76 76)⟩,⟨Z773,Z1958,(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64),(R Z4024 u84 84)⟩,⟨(R u85 Z1065 85),(R (R Z2219 u108 108) u123 123),Z3563,Z4135⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1478 85),(R (R Z2591 u116 116) u122 122),Z3825⟩,⟨(R u78 Z503 78),(R u100 Z1797 100),Z2875,(R Z3961 u15 15)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2025,Z3325,(R Z4044 u90 90)⟩,⟨(R u85 Z1109 85),Z2325,Z3618,Z4159⟩⟩,⟨⟨(R Z163 u36 36),(R u78 Z1536 78),Z2700,Z3873⟩,⟨Z567,(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3982 u84 84)⟩,⟨Z906,Z2064,Z3424,Z4082⟩,⟨(R u85 Z1170 85),Z2361,Z3670,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1218,(R Z2431 u127 127),Z3747⟩,⟨Z401,(R u37 (R u1 Z1677 1) 37),Z2790,(R Z3903 u96 96)⟩,⟨(R u78 Z717 78),(R u37 Z1910 37),Z3178,Z4006⟩,⟨(R (R Z1014 u28 28) u52 52),Z2148,Z3512,Z4119⟩⟩,⟨⟨(R u65 Z63 65),(R Z1313 u58 58),(R u121 Z2516 121),Z3784⟩,⟨(R u65 Z450 65),(R u100 Z1754 100),(R u63 Z2823 63),(R (R Z3925 u76 76) u96 96)⟩,⟨Z777,(R u101 Z1985 101),(R u63 (R (R Z3237 u47 47) u59 59) 63),(R Z4028 u84 84)⟩,⟨Z1076,(R u37 Z2281 37),Z3569,Z4141⟩⟩,⟨⟨(R u65 Z118 65),Z1496,Z2606,Z3829⟩,⟨Z521,(R u100 Z1801 100),(R (R Z2884 u52 52) u64 64),(R (R Z3966 u15 15) u96 96)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z2042 100),Z3333,(R Z4065 u96 96)⟩,⟨(R u21 Z1130 21),Z2335,Z3635,(R u21 Z1130 21)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R u63 Z1557 63),(R u37 (R u21 Z2720 21) 37),Z3877⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 Z1878 37),(R u121 Z2942 121),(R Z3988 u96 96)⟩,⟨(R Z932 u84 84),(R u57 Z2076 57),Z3433,Z4086⟩,⟨Z1187,(R u78 Z2368 78),Z3696,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z1242 57),Z2450,Z3759⟩,⟨Z406,(R u101 (R u65 Z1703 65) 101),Z2796,Z3908⟩,⟨(R u78 Z721 78),(R u101 Z1933 101),(R Z3183 u58 58),Z4010⟩,⟨(R u21 Z1050 21),(R Z2168 u122 122),Z3519,Z4125⟩⟩,⟨⟨(R u65 Z69 65),(R u92 (R u91 Z1370 91) 92),Z2560,Z3791⟩,⟨Z463,Z1763,Z2839,(R Z3930 u76 76)⟩,⟨Z797,(R u101 Z1996 101),(R u128 (R (R Z3314 u96 96) u127 127) 128),(R (R Z4035 u90 90) u96 96)⟩,⟨(R u21 Z1081 21),(R u101 Z2304 101),Z3608,Z4146⟩⟩,⟨⟨(R u65 Z130 65),Z1507,(R (R Z2618 u52 52) u59 59),Z3833⟩,⟨Z551,Z1811,(R u128 Z2899 128),(R Z3971 u15 15)⟩,⟨Z894,(R u100 Z2048 100),Z3341,(R Z4070 u96 96)⟩,⟨(R u21 Z1142 21),Z2346,Z3645,(R u21 Z1142 21)⟩⟩,⟨⟨(R u78 Z288 78),(R u91 Z1596 91),(R u101 (R u85 Z2746 85) 101),Z3881⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u101 Z1889 101),Z3105,Z3992⟩,⟨Z946,(R u121 Z2100 121),Z3439,Z4090⟩,⟨Z1191,(R u78 Z2373 78),Z3712,Z1191⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 (R u91 Z1277 91) 121),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3763⟩,⟨Z429,Z1732,Z2803,Z3912⟩,⟨Z761,(R u101 Z1939 101),(R u128 Z3188 128),(R (R Z4019 u84 84) u96 96)⟩,⟨(R u85 Z1060 85),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3545,Z4129⟩⟩,⟨⟨Z88,(R u21 Z1449 21),(R (R Z2565 u52 52) u58 58),Z3817⟩,⟨Z475,Z1785,Z2859,(R Z3934 u76 76)⟩,⟨Z812,Z2009,Z3320,(R Z4040 u90 90)⟩,⟨(R u85 Z1104 85),(R u101 Z2313 101),Z3614,Z4152⟩⟩,⟨⟨Z149,Z1518,(R (R Z2641 u116 116) u123 123),Z3854⟩,⟨(R u91 Z557 91),(R (R (R u100 Z1865 100) u108 108) u116 116),(R u57 Z2925 57),(R Z3975 u15 15)⟩,⟨Z899,(R u100 Z2054 100),Z3399,(R Z4074 u96 96)⟩,⟨(R u85 Z1159 85),(R Z2354 u14 14),Z3663,(R u85 Z1159 85)⟩⟩,⟨⟨Z334,(R Z1627 u28 28),Z2766,Z3885⟩,⟨(R u78 Z651 78),(R u101 Z1894 101),(R u63 (R u57 Z3117 57) 63),Z3998⟩,⟨(R u91 Z982 91),Z2112,Z3491,Z4096⟩,⟨Z1196,Z2409,Z3718,Z1196⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1202,Z2421,Z3735⟩,⟨Z391,Z1659,Z2776,Z3899⟩,⟨(R u78 Z706 78),(R u37 Z1906 37),(R Z3155 u127 127),Z4003⟩,⟨(R Z1010 u28 28),(R (R Z2141 u44 44) u58 58),Z3508,Z4116⟩⟩,⟨⟨(R u1 Z43 1),(R (R Z1310 u28 28) u58 58),(R Z2483 u108 108),Z3780⟩,⟨(R u65 Z443 65),(R u100 Z1751 100),Z2813,(R Z3921 u76 76)⟩,⟨Z774,(R u37 Z1959 37),(R (R u63 (R Z3233 u59 59) 63) u64 64),(R Z4025 u84 84)⟩,⟨(R u85 Z1066 85),(R (R Z2220 u108 108) u123 123),Z3564,Z4136⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1481 85),(R Z2592 u122 122),Z3826⟩,⟨(R (R Z509 u76 76) u90 90),(R u100 Z1798 100),(R (R Z2880 u52 52) u64 64),(R Z3962 u15 15)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2031,Z3327,(R Z4045 u90 90)⟩,⟨(R u85 Z1111 85),Z2329,Z3619,Z4163⟩⟩,⟨⟨(R Z164 u36 36),(R u78 Z1546 78),(R u37 (R u21 Z2710 21) 37),Z3874⟩,⟨Z570,(R u37 Z1873 37),(R u121 Z2939 121),(R Z3983 u90 90)⟩,⟨Z928,(R u57 Z2067 57),Z3427,Z4083⟩,⟨(R u85 Z1171 85),(R u78 Z2362 78),Z3689,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1224,(R Z2432 u127 127),Z3749⟩,⟨Z403,(R u37 (R u1 Z1678 1) 37),Z2791,Z3904⟩,⟨(R u78 Z718 78),(R u37 Z1911 37),(R (R Z3179 u58 58) u64 64),Z4007⟩,⟨(R (R Z1015 u28 28) u52 52),(R (R Z2164 u108 108) u122 122),Z3514,Z4120⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1314 u28 28) u58 58),Z2537,Z3786⟩,⟨Z455,Z1755,(R u63 Z2824 63),(R Z3926 u76 76)⟩,⟨Z794,(R u101 Z1986 101),(R u128 (R u124 Z3301 124) 128),(R Z4029 u84 84)⟩,⟨(R u21 Z1077 21),(R u37 Z2284 37),Z3570,Z4142⟩⟩,⟨⟨(R u65 Z126 65),Z1500,Z2613,Z3830⟩,⟨(R (R Z533 u15 15) u27 27),Z1808,(R (R Z2885 u52 52) u64 64),(R Z3967 u15 15)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z2043 100),Z3335,(R Z4066 u96 96)⟩,⟨(R u21 Z1131 21),Z2340,Z3639,(R u21 Z1131 21)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u63 Z1562 63),(R u101 (R u85 Z2736 85) 101),Z3878⟩,⟨(R (R Z590 u28 28) u44 44),(R u37 Z1879 37),(R u121 Z2943 121),Z3989⟩,⟨(R (R Z933 u84 84) u90 90),(R u57 Z2080 57),Z3434,Z4087⟩,⟨Z1188,(R u78 Z2370 78),Z3707,Z1188⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z1245 57),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3760⟩,⟨(R u1 Z408 1),(R u101 (R u65 Z1704 65) 101),Z2797,Z3909⟩,⟨(R u78 Z722 78),(R u101 Z1934 101),(R (R Z3184 u58 58) u64 64),Z4013⟩,⟨(R u21 Z1052 21),(R (R Z2169 u108 108) u122 122),Z3521,Z4126⟩⟩,⟨⟨(R u65 Z70 65),(R u92 (R u91 Z1372 91) 92),(R (R Z2562 u52 52) u58 58),Z3792⟩,⟨Z469,Z1765,Z2851,(R Z3931 u76 76)⟩,⟨(R (R Z801 u14 14) u15 15),(R u101 Z1997 101),Z3317,(R Z4036 u90 90)⟩,⟨(R u21 Z1083 21),(R u101 Z2307 101),Z3610,Z4148⟩⟩,⟨⟨Z139,Z1511,(R (R Z2619 u52 52) u59 59),Z3835⟩,⟨(R u91 Z554 91),Z1817,(R Z2908 u116 116),(R Z3972 u15 15)⟩,⟨Z896,(R u100 Z2049 100),Z3351,(R Z4071 u96 96)⟩,⟨(R u21 Z1144 21),(R Z2351 u14 14),Z3649,(R u21 Z1144 21)⟩⟩,⟨⟨(R u78 Z291 78),Z1608,Z2753,Z3882⟩,⟨(R u78 Z645 78),(R u101 Z1890 101),(R u63 (R u57 Z3106 57) 63),Z3995⟩,⟨(R Z957 u27 27),(R u121 Z2102 121),Z3441,Z4092⟩,⟨Z1193,(R u78 Z2374 78),Z3713,Z1193⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z1280 121),(R (R Z2461 u44 44) u64 64),Z3764⟩,⟨(R u65 Z434 65),(R Z1734 u36 36),Z2804,Z3914⟩,⟨Z770,(R u101 Z1940 101),(R u128 Z3198 128),(R Z4020 u84 84)⟩,⟨(R u85 Z1061 85),(R (R Z2194 u44 44) u59 59),Z3546,Z4131⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1455 21),(R (R Z2567 u52 52) u58 58),Z3818⟩,⟨Z479,(R Z1787 u36 36),Z2862,(R Z3935 u76 76)⟩,⟨(R u78 Z818 78),Z2011,Z3321,(R Z4041 u90 90)⟩,⟨(R u85 Z1106 85),(R u101 Z2316 101),Z3615,Z4154⟩⟩,⟨⟨Z152,(R Z1521 u14 14),(R (R Z2642 u116 116) u123 123),Z3861⟩,⟨(R u91 Z558 91),(R (R u100 Z1866 100) u108 108),(R u57 Z2926 57),(R Z3977 u15 15)⟩,⟨Z900,(R u100 Z2055 100),Z3403,(R Z4075 u96 96)⟩,⟨(R u85 Z1166 85),(R Z2355 u14 14),Z3665,(R u85 Z1166 85)⟩⟩,⟨⟨Z335,(R (R Z1628 u28 28) u64 64),Z2767,Z3886⟩,⟨Z656,(R u101 Z1895 101),(R u63 (R u57 Z3118 57) 63),Z3999⟩,⟨(R Z985 u84 84),Z2117,Z3495,Z4099⟩,⟨Z1197,Z2412,Z3719,Z1197⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
