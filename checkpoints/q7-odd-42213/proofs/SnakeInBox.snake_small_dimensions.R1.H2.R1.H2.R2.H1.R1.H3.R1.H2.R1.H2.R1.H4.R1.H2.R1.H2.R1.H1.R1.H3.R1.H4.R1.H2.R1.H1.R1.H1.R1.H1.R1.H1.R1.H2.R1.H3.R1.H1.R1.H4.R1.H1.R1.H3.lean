import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s2675589 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16913465464) (lf 57349) (lf 57349)) (lf 106114751766673) (lf 14832853147) (lf 3211569)) (node (lf 113811198713999) (lf 139101174472877) (lf 61029808136231) (lf 3359079)) (node (lf 8191210140627843104910) (lf 8412670172895966150788) (lf 131407143362735) (lf 16912728094)) (node (lf 8560118009301034107016) (lf 62127843434513) (lf 1153060609606910140) (lf 15772155968))) (node (node (lf 4630585349) (lf 1482805) (lf 1135030266232520908) (lf 3473729)) (node (lf 12013707411) (lf 4228243487) (lf 128108608659625) (lf 3441009)) (node (lf 29140078370853) (lf 1712325) (lf 9445818464107210014896) (lf 15301640227)) (node (lf 7315234853) (lf 16174948497) (lf 141303956250817) (lf 16107044931))) (node (node (lf 4764803079) (lf 4228276263) (lf 123710025097375) (lf 3293515)) (node (lf 117110136283283) (lf 106115557171361) (lf 1925227) (lf 3539321)) (node (lf 8412490009117514285188) (lf 1794255) (lf 2056419) (lf 13087604776)) (node (lf 3154436111) (lf 12544200348022960848916) (lf 3383707) (lf 125358687682646))) (node (node (lf 9731907719) (lf 12685107355) (lf 15504023779) (lf 3490135)) (node (lf 102815008776339) (lf 1614019) (lf 139104396091597) (lf 123154966773776)) (node (lf 26940786663461) (lf 15906611405) (lf 3080313) (lf 123157382692916)) (node (lf 62126769446959) (lf 9076798001593970114710) (lf 3178789) (lf 15772450916)))) (node (node (node (lf 1204357) (lf 132503030800529) (lf 6510321755) (lf 3506485)) (node (lf 10035389090457605734408) (lf 4362592315) (lf 128108608413863) (lf 3506535)) (node (lf 123708011454609) (lf 12027664488512300269574) (lf 1974385) (lf 12080930868)) (node (lf 1925293) (lf 12396716465226540220432) (lf 8255168575) (lf 14227767363))) (node (node (lf 4630814725) (lf 1387137825643986964) (lf 53332690034719) (lf 3178821)) (node (lf 172051) (lf 1581121) (lf 136904835915945) (lf 3539313)) (node (lf 55528088969221) (lf 647245) (lf 9445818463007429755056) (lf 1925155)) (node (lf 15906250925) (lf 5704933395) (lf 3162371) (lf 2064451))) (node (node (lf 13355786375) (lf 20804255782) (lf 53332690051153) (lf 3244369)) (node (lf 118208171532435) (lf 141300197630113) (lf 1007723) (lf 3359103)) (node (lf 2751782919) (lf 1053962173398220994) (lf 1859763) (lf 125355600674856)) (node (lf 11879702695) (lf 14832803989) (lf 3490067) (lf 131955757547606))) (node (node (lf 11342585993) (lf 1548349) (lf 1603340847750594596) (lf 3375457)) (node (lf 4093812749) (lf 1613893) (lf 8855504637150434525356) (lf 16912613392)) (node (lf 1333091880732508196) (lf 5436465223) (lf 1007707) (lf 15772057652)) (node (lf 35737416605713) (lf 16711950551) (lf 3309863) (lf 15435915366)))) (node (node (node (lf 1335431) (lf 434227) (lf 6510321741) (lf 3424567)) (node (lf 7674638247921714299016) (lf 4362592303) (lf 9076870068535266394278) (lf 3309933)) (node (lf 319523) (lf 15503909063) (lf 62129722499121) (lf 1335363)) (node (lf 1925307) (lf 132506252353743) (lf 210014908956734) (lf 15033172035))) (node (node (lf 10000375941) (lf 103916265447589) (lf 6510338127) (lf 3342661)) (node (lf 172037) (lf 175926223028272) (lf 132506789388457) (lf 3539315)) (node (lf 99517413531813) (lf 647235) (lf 811091) (lf 16107462768)) (node (lf 12684992653) (lf 14698586323) (lf 3293443) (lf 125358553464916))) (node (node (lf 1122313) (lf 136901614280873) (lf 1585320401457348688) (lf 3391829)) (node (lf 18790645768) (lf 9445602264933595480224) (lf 2056427) (lf 3506559)) (node (lf 6912532487) (lf 7315529805) (lf 16712130775) (lf 131952670539816)) (node (lf 11745419407) (lf 1761367) (lf 3473689) (lf 126458870415456))) (node (node (lf 5167521805) (lf 4362575925) (lf 130307497435301) (lf 3490145)) (node (lf 1279072873453092876) (lf 11953940561512599404548) (lf 62129856897103) (lf 98966650126366)) (node (lf 101716168335525) (lf 7449731143) (lf 16980598971) (lf 12885450816)) (node (lf 62125695639569) (lf 2040021) (lf 3457321) (lf 16107044971)))) (node (node (node (lf 873787397950718084) (lf 417811) (lf 139103322218709) (lf 3350935)) (node (lf 1204243) (lf 4228341791) (lf 9076870067985174806694) (lf 3309935)) (node (lf 1368227) (lf 127008023044231) (lf 1657386792527724592) (lf 14362001443)) (node (lf 4094042157) (lf 14027432081) (lf 141304224751809) (lf 15436636262))) (node (node (lf 13221798021) (lf 846777897163571348) (lf 52232909938719) (lf 3342663)) (node (lf 5704425477) (lf 106115691389105) (lf 16712081641) (lf 3424633)) (node (lf 125905424130181) (lf 1695949) (lf 2056439) (lf 2064547)) (node (lf 3288719399) (lf 51132995510293) (lf 3449251) (lf 131955623329876))) (node (node (lf 2751537157) (lf 136352328261800) (lf 9445746397716005126304) (lf 3359063)) (node (lf 18790645768) (lf 565315) (lf 13429734148749316948012) (lf 98965710602256)) (node (lf 127005338427527) (lf 7315628109) (lf 3080313) (lf 12080144436)) (node (lf 8781505959783715618958) (lf 188022327492678) (lf 3293467) (lf 136354475212896))) (node (node (lf 87420906365063) (lf 139101174472891) (lf 1062975421309026468) (lf 3375461)) (node (lf 52231030431771) (lf 15369543813) (lf 110620845065368920025317422) (lf 123155906297886)) (node (lf 8560118009301034123428) (lf 16040714383) (lf 141304224653501) (lf 123158187999296)) (node (lf 97318524493969) (lf 6376087635) (lf 3309867) (lf 2064491))))) (node (node (node (node (lf 286725) (lf 132504104607917) (lf 14698569883) (lf 3375413)) (node (lf 113811198828687) (lf 139100905971885) (lf 1612349146651181126) (lf 3408231)) (node (lf 8191210140627843072142) (lf 1630279) (lf 1080995317913796814) (lf 11274616867)) (node (lf 10994736881380318609442) (lf 62128917192781) (lf 1153060609606779068) (lf 131954281152576))) (node (node (lf 1409392645) (lf 33538661834789) (lf 1826911) (lf 3506497)) (node (lf 10403111059) (lf 106115691405471) (lf 136905372803303) (lf 3457393)) (node (lf 55528357437477) (lf 1908933) (lf 8892402629997261095088) (lf 15302156388)) (node (lf 7315365933) (lf 1728595) (lf 141303956119745) (lf 16107724912))) (node (node (lf 2617368583) (lf 170428463464486) (lf 122610245099679) (lf 3342667)) (node (lf 117110136283269) (lf 141300197728433) (lf 893035) (lf 3187075)) (node (lf 8412526040113556504708) (lf 1925327) (lf 2056403) (lf 116559507521576)) (node (lf 4228243471) (lf 1531274456545656852) (lf 3178761) (lf 126458199326806))) (node (node (lf 11342520455) (lf 12550824091) (lf 1876069) (lf 3539287)) (node (lf 120409073901723) (lf 1630403) (lf 139104396091565) (lf 125353990062096)) (node (lf 22542605918217) (lf 14832738445) (lf 17249018041) (lf 125356405981236)) (node (lf 35737416605737) (lf 15101255893) (lf 3227941) (lf 131956697071716)))) (node (node (node (lf 1335429) (lf 132504104607889) (lf 6241869909) (lf 3522869)) (node (lf 114910844559503) (lf 4362592303) (lf 127008828350631) (lf 3539303)) (node (lf 123156108132496) (lf 12027736546106338197510) (lf 62129856946257) (lf 12885426211)) (node (lf 1532079) (lf 15101206735) (lf 7449862207) (lf 14228676692))) (node (node (lf 9463472261) (lf 1387141674136010772) (lf 53332690001999) (lf 3195205)) (node (lf 3556941843) (lf 1441187619047702576) (lf 15638257833) (lf 3359091)) (node (lf 55528894341157) (lf 630851) (lf 1007715) (lf 1335403)) (node (lf 12684992677) (lf 6107619411) (lf 3187075) (lf 2064579))) (node (node (lf 11208351879) (lf 170428463464486) (lf 1585320401457348688) (lf 3293521)) (node (lf 118208171532423) (lf 7121298999747529801888) (lf 1941739) (lf 3383707)) (node (lf 6912548903) (lf 1679437) (lf 1728691) (lf 126455112319016)) (node (lf 12819243183) (lf 14295802005) (lf 3375385) (lf 136353804124246))) (node (node (lf 756683911430455428) (lf 4362575931) (lf 1603336999258325028) (lf 3408225)) (node (lf 6241296397) (lf 55531042086981) (lf 9298240007368015970476) (lf 10603487262)) (node (lf 1333088032240467976) (lf 6376005711) (lf 1007675) (lf 131953475846196)) (node (lf 62126769446957) (lf 2040023) (lf 3375401) (lf 15772467302)))) (node (node (node (lf 1597575) (lf 3959857203) (lf 6241820749) (lf 3473719)) (node (lf 7674638256168252850316) (lf 4362592287) (lf 8781695141208057757862) (lf 3342701)) (node (lf 417827) (lf 14430036103) (lf 1657386792662171728) (lf 1597603)) (node (lf 1053944579064430754) (lf 132505178595473) (lf 210014103650366) (lf 15033983072))) (node (node (lf 11074117765) (lf 101716973625493) (lf 53332689936415) (lf 3211591)) (node (lf 434197) (lf 175926223011888) (lf 16712016101) (lf 3252619)) (node (lf 125905692598437) (lf 745551) (lf 811059) (lf 16643981347)) (node (lf 15906349229) (lf 14295916691) (lf 3326211) (lf 126458065109076))) (node (node (lf 1140924423) (lf 136902151184553) (lf 193520556818512) (lf 3473749)) (node (lf 2293780) (lf 9445602264933327044768) (lf 1941613) (lf 3539327)) (node (lf 88859811084653856798556166) (lf 5436448781) (lf 16577781975) (lf 136350717116456)) (node (lf 16040452263) (lf 52232641470535) (lf 3490073) (lf 15033262176))) (node (node (lf 112709673787525) (lf 4362575917) (lf 1062977070778040516) (lf 3514795)) (node (lf 1279072875734843412) (lf 15369609413) (lf 7584211023) (lf 13087522846)) (node (lf 101716705222823) (lf 7449862223) (lf 16846119099) (lf 13087801408)) (node (lf 62126769446929) (lf 2040033) (lf 3522857) (lf 16108052592)))) (node (node (node (lf 1089541) (lf 12550840499) (lf 139103322218701) (lf 3375425)) (node (lf 5570207763) (lf 4228243487) (lf 132506789404901) (lf 3342703)) (node (lf 1466531) (lf 1630405) (lf 132507192107185) (lf 14362632278)) (node (lf 3288702989) (lf 132505178579089) (lf 141304224686305) (lf 1925187))) (node (node (lf 7231862348606289805445) (lf 828761849185206420) (lf 6376054863) (lf 3162443)) (node (lf 5704687637) (lf 141300197744825) (lf 136905372803241) (lf 3449251)) (node (lf 125906229502117) (lf 1679555) (lf 2023651) (lf 98967321215016)) (node (lf 4228259887) (lf 1531274456545771588) (lf 3482023) (lf 136353669906516))) (node (node (lf 2751602697) (lf 4228358203) (lf 1859683) (lf 3408215)) (node (lf 1269787) (lf 581699) (lf 13429720636300764741676) (lf 13087408144)) (node (lf 783718705347707014) (lf 6241755149) (lf 3080313) (lf 13087703092)) (node (lf 1450033) (lf 188022797295686) (lf 3391773) (lf 16913268832))) (node (node (lf 113809185431687) (lf 139100906021045) (lf 1062977070777794724) (lf 3391845)) (node (lf 1288081174635470874) (lf 125908377247941) (lf 132507192058063) (lf 125354929586206)) (node (lf 8560081976655523119240) (lf 8781650092566125265038) (lf 141304224522429) (lf 125357211287616)) (node (lf 106114751783057) (lf 6376087579) (lf 3326251) (lf 2064619))))) (node (node (node (node (lf 9518817198302440767492) (lf 106114751733905) (lf 1810525) (lf 3391797)) (node (lf 927837190414786694) (lf 1564735) (lf 1612349146651181094) (lf 3424615)) (node (lf 106113677910161) (lf 56630687948871) (lf 1080995317913600174) (lf 11275624488)) (node (lf 1433773) (lf 53331750395921) (lf 1139548160517701820) (lf 136352327729216))) (node (node (lf 2483200005) (lf 1387141674136125476) (lf 53332690034775) (lf 3522881)) (node (lf 14161240211) (lf 106115691307167) (lf 16175145191) (lf 3482023)) (node (lf 29139809902597) (lf 1712265) (lf 9445818464107209818288) (lf 15435874339)) (node (lf 11879686309) (lf 5839167571) (lf 1157563659344281824) (lf 16643981379))) (node (node (lf 4765048839) (lf 20804255794) (lf 122609976598687) (lf 3178833)) (node (lf 98966046916740) (lf 141300197695665) (lf 909419) (lf 3219847)) (node (lf 1368103) (lf 1794243) (lf 2056371) (lf 117659019165736)) (node (lf 7449600047) (lf 14295916693) (lf 3457297) (lf 14362173526))) (node (node (lf 9731907717) (lf 16845856923) (lf 55531981545509) (lf 3440987)) (node (lf 119859250946194) (lf 1728707) (lf 139104127590605) (lf 15771762704)) (node (lf 26940786663433) (lf 15906480269) (lf 1153058410315186360) (lf 126455917625396)) (node (lf 26941055115281) (lf 1761493) (lf 3326245) (lf 136354743648356)))) (node (node (node (lf 1597573) (lf 8855234388183685070992) (lf 53332555767885) (lf 3359031)) (node (lf 6493974569610265067656) (lf 4362592287) (lf 131407143297191) (lf 3178861)) (node (lf 1335331) (lf 14430101703) (lf 62129856946225) (lf 12886237248)) (node (lf 1925295) (lf 16174948559) (lf 210014909087838) (lf 14362001475))) (node (node (lf 10000343173) (lf 101716973740197) (lf 6510338135) (lf 3227973)) (node (lf 5704425491) (lf 1441187619047702576) (lf 136905372803301) (lf 3391859)) (node (lf 55528894275589) (lf 745549) (lf 1007699) (lf 1925283)) (node (lf 11611185293) (lf 5839151123) (lf 3227907) (lf 117661971955796))) (node (node (lf 11208417415) (lf 106115288703145) (lf 1585320401457348688) (lf 3342673)) (node (lf 117657878806662) (lf 9445602264933595545776) (lf 1958123) (lf 3408255)) (node (lf 56627600613383) (lf 5436448837) (lf 1126035161941164210) (lf 11275165736)) (node (lf 16040468655) (lf 121510330671253) (lf 3408153) (lf 16913186902))) (node (node (lf 1155085) (lf 4094124085) (lf 1603340847750348836) (lf 3440993)) (node (lf 6241624085) (lf 55531042021381) (lf 1957999) (lf 10940039198)) (node (lf 1333091880732508168) (lf 7449747535) (lf 8255135803) (lf 136351522422836)) (node (lf 35737416572945) (lf 1843413) (lf 3408169) (lf 136354877866086)))) (node (node (node (lf 1335443) (lf 3557187603) (lf 139103322218715) (lf 3506487)) (node (lf 7674638256168252850312) (lf 4228341791) (lf 9076843046387410583718) (lf 3211631)) (node (lf 811043) (lf 15503777927) (lf 1657386792662171696) (lf 14227767331)) (node (lf 1417261) (lf 15101206733) (lf 141304224751857) (lf 15301640259))) (node (node (lf 11074183301) (lf 103915996881045) (lf 6510338079) (lf 3227975)) (node (lf 696341) (lf 106115691421873) (lf 136904835899561) (lf 3375481)) (node (lf 99517145063557) (lf 745539) (lf 679987) (lf 16644333688)) (node (lf 15906218125) (lf 1744981) (lf 3350935) (lf 14227955796))) (node (node (lf 2751537159) (lf 105565532881064) (lf 193520556802128) (lf 3490133)) (node (lf 18790645768) (lf 9445602263833815416992) (lf 62129722662989) (lf 9663963152)) (node (lf 127005338443943) (lf 6241755205) (lf 2039929) (lf 16912810024)) (node (lf 12819226767) (lf 1540282755446358086) (lf 3522841) (lf 15772418144))) (node (node (lf 112711552868493) (lf 4094074925) (lf 1062977070778040484) (lf 3539297)) (node (lf 1279072875734843404) (lf 15369674949) (lf 7584210991) (lf 116558836432926)) (node (lf 128104984289447) (lf 16040730831) (lf 139105067180253) (lf 116561118134336)) (node (lf 91882494649641645491191824) (lf 1794139) (lf 3162411) (lf 16643981419)))) (node (node (node (lf 1409359877) (lf 12148170899) (lf 139103053717709) (lf 3408193)) (node (lf 10109185075051814354963) (lf 516143) (lf 136904835916005) (lf 3375473)) (node (lf 1859747) (lf 1712327) (lf 141303419314353) (lf 15033172003)) (node (lf 7315267629) (lf 16175079633) (lf 141304224686273) (lf 1597547))) (node (node (lf 1105927) (lf 846776247694688404) (lf 52232641437727) (lf 3195211)) (node (lf 3556941829) (lf 141300197744817) (lf 16175145129) (lf 3473785)) (node (lf 125906229436549) (lf 1925325) (lf 2023635) (lf 105564391079976)) (node (lf 7449485359) (lf 1531274456545771540) (lf 3514795) (lf 16913170516))) (node (node (lf 9740061023700435124228) (lf 4228341787) (lf 6913040483) (lf 3424599)) (node (lf 6107127827) (lf 680003) (lf 139104396091621) (lf 116557896908816)) (node (lf 1035923583015338118) (lf 15906513101) (lf 3080313) (lf 116560312827956)) (node (lf 35737416622121) (lf 1540282755446358086) (lf 3522845) (lf 126459138850916))) (node (node (lf 96217938927759) (lf 106115557138605) (lf 1892455) (lf 3457381)) (node (lf 105014031999119) (lf 117111747289221) (lf 132507192058031) (lf 15771877406)) (node (lf 8560118005452542083208) (lf 1712209) (lf 139104127525053) (lf 126456722931776)) (node (lf 132504104607919) (lf 104576584825608357357961242) (lf 3457327) (lf 136355548954736))))) (node (node (node (node (lf 1106053) (lf 132504104607913) (lf 53332555817045) (lf 3473717)) (node (lf 10035389090457605750792) (lf 4362592315) (lf 1612345298024710182) (lf 3457383)) (node (lf 123708011454623) (lf 56630687883271) (lf 1076488969238724782) (lf 12080021539)) (node (lf 1532077) (lf 62128917192721) (lf 1153060608667254972) (lf 16913006656))) (node (node (lf 4630683653) (lf 1387141674136125460) (lf 6510338139) (lf 3547567)) (node (lf 1220629) (lf 105015844126878) (lf 16712016103) (lf 3506545)) (node (lf 55528894308389) (lf 1044949476048404616) (lf 9445818464106941382832) (lf 15436374118)) (node (lf 12685025453) (lf 6107603027) (lf 1157561459784024256) (lf 16644595832))) (node (node (lf 11208302727) (lf 20804157478) (lf 1843297) (lf 3211601)) (node (lf 116558232961156) (lf 141300197695649) (lf 876643) (lf 3416479)) (node (lf 3154452519) (lf 1925339) (lf 1859795) (lf 123156577386536)) (node (lf 91277957943850287122137102) (lf 14832804037) (lf 3522833) (lf 15772336214))) (node (node (lf 11342520453) (lf 9224227824150620029082) (lf 1603340847750594628) (lf 3318163)) (node (lf 6241624091) (lf 1859779) (lf 139104127590573) (lf 136349106503696)) (node (lf 26940786647049) (lf 1695823) (lf 2056315) (lf 12080472116)) (node (lf 62125695672361) (lf 1843415) (lf 3227943) (lf 16913301604)))) (node (node (node (lf 1204359) (lf 1466419) (lf 6510321749) (lf 3408183)) (node (lf 7674566190327676371080) (lf 532543) (lf 9076870068535266394310) (lf 3195245)) (node (lf 303139) (lf 15503843527) (lf 62129856716849) (lf 548899)) (node (lf 1532067) (lf 14027448465) (lf 210014909087806) (lf 14362894422))) (node (node (lf 11074084997) (lf 103915996995749) (lf 53332690001951) (lf 3293509)) (node (lf 3556941843) (lf 175926223028284) (lf 16175145189) (lf 3506547)) (node (lf 88255274378863047984037892) (lf 876621) (lf 1007667) (lf 16107044899)) (node (lf 15906218149) (lf 6107586579) (lf 3252619) (lf 123159530176596))) (node (node (lf 13356032135) (lf 136902151184565) (lf 193520556818524) (lf 3375445)) (node (lf 18790645768) (lf 9445602264933595545760) (lf 1925347) (lf 3441023)) (node (lf 6912598055) (lf 6241787981) (lf 16712130791) (lf 15771959336)) (node (lf 12819226791) (lf 990909030104334484) (lf 3424537) (lf 125359358771296))) (node (node (lf 1140957189) (lf 35738221977645) (lf 130307766132901) (lf 3473761)) (node (lf 6241624077) (lf 11953868503918561476612) (lf 7584211047) (lf 92369580261406)) (node (lf 1333091880732491784) (lf 6375989319) (lf 16980599003) (lf 16912908340)) (node (lf 62126769446953) (lf 16711950549) (lf 3424553) (lf 16913317990)))) (node (node (node (lf 1597587) (lf 483379) (lf 139103053766869) (lf 3522871)) (node (lf 7674638256168252833928) (lf 516155) (lf 9076870068535266164902) (lf 3244399)) (node (lf 1351843) (lf 127007486173319) (lf 1657386792661942320) (lf 14228414548)) (node (lf 3288703013) (lf 16174948557) (lf 141304224751841) (lf 15302418532))) (node (node (lf 13221666949) (lf 846777897163571364) (lf 6376087639) (lf 3293511)) (node (lf 3556941829) (lf 106115691421857) (lf 15638241449) (lf 3408249)) (node (lf 125906229469349) (lf 12175328519692063703106) (lf 1666398938913718322) (lf 2064419)) (node (lf 1433647) (lf 51132995625029) (lf 3416479) (lf 15772319828))) (node (node (lf 1140924421) (lf 136351858458792) (lf 15101304993) (lf 3539285)) (node (lf 2293768) (lf 1597507) (lf 62129722662957) (lf 10939924496)) (node (lf 127004935774343) (lf 7315497029) (lf 3080313) (lf 105565196386356)) (node (lf 16040583343) (lf 188022797295698) (lf 3244315) (lf 131956428636256))) (node (node (lf 112161729912964) (lf 106115557187765) (lf 1044961022799544484) (lf 3342691)) (node (lf 1279072875734794252) (lf 14295801989) (lf 7449927727) (lf 117658348077086)) (node (lf 6789194545579406164104) (lf 16040845519) (lf 141304224653533) (lf 117660629778496)) (node (lf 106114751783081) (lf 6376104027) (lf 3244331) (lf 16644923512)))) (node (node (node (lf 2483101701) (lf 12550824083) (lf 1008927827197329612) (lf 3440961)) (node (lf 10403094675) (lf 516127) (lf 15638257893) (lf 3408241)) (node (lf 1351717) (lf 1908935) (lf 9445818464107210014928) (lf 15033720928)) (node (lf 4094009381) (lf 15101206673) (lf 141304224555201) (lf 1925315))) (node (node (lf 2617319431) (lf 846777897163456660) (lf 6376054815) (lf 3244363)) (node (lf 5704687637) (lf 106115557171377) (lf 16712016041) (lf 3506553)) (node (lf 6641602578041397330052) (lf 1695939) (lf 2023603) (lf 11274838056)) (node (lf 4228243495) (lf 1531270608053633044) (lf 3547567) (lf 123159664394326))) (node (node (lf 92918464454791) (lf 12819341499) (lf 106993846205060452603936802) (lf 3473751)) (node (lf 10404369013426501148690) (lf 811075) (lf 132507057823917) (lf 117657408552976)) (node (lf 1384489) (lf 14027432077) (lf 3080313) (lf 117659824472116)) (node (lf 62125695688745) (lf 14430134423) (lf 3522847) (lf 15301697636))) (node (node (lf 113810124972175) (lf 139101174472885) (lf 56631493189671) (lf 3539301)) (node (lf 8191210140627843104918) (lf 125908377182341) (lf 132507191861423) (lf 136350046027806)) (node (lf 8560118009301034123400) (lf 62128917192783) (lf 1153060609606910172) (lf 12885778496)) (node (lf 106114751766697) (lf 14967087323) (lf 3178801) (lf 16913399920))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x200e182842b07a9 0x173c402c6bb0cd9 0x20261d283d6900f 0x19ea405c52d0b21) (w 0x203e34f880d8d8e 0x172c2e0865907b5 0x204e21783da9023 0x84440ac0bb044d)) (q (w 0x20663658658902f 0x172c40dc6cb0c19 0x207e0698245103b 0x208e05d88218422) (w 0x209602a80590009 0x60c14e81470485 0x16bc2f085f7025e 0x142d485ad0b56))) (q (q (w 0x209e277858e8bc3 0xd2403b807b0121 0x20a640c85ca80f7 0x14bc122482b87ae) (w 0x1b3c30a882d8b22 0x197433085b90b7a 0x20c629a83d6905f 0x1b22419c2110489)) (q (w 0x2d406748358d96 0x20de0598226819f 0x20e62e086c90b25 0x20ee2cc85970ef1) (w 0x20ec3ed85a30f0d 0x20f629c857e8b47 0x20fe15182a50325 0x1db4420c3f10eb9)))) (q (q (q (w 0x21161f887749087 0x1b1c2ed48478f0a 0x1b2436586b48bb7 0x1ae42ae48498ab6) (w 0x2136336884b8b72 0x213e32c86cb0c9d 0x1f6437f81070f09 0x214e363861c90a3)) (q (w 0x1b2442ac6cb0cd1 0x14da42cc45310af 0x197a355c5c10d56 0x2176343885b8d4a) (w 0x194242fc81b0c05 0x218e33588618d8e 0x19a242ac8550cb1 0xc4424a48399072))) (q (q (w 0x19c6339867090cb 0x19c422848678c46 0x21a6296858c88a3 0x21ae2db86b70ab9) (w 0x21b61d283bf0ca2 0x186a437c28f0b21 0x212c30f48718d96 0xac2439c2b11097)) (q (w 0x21d636485c10c36 0x90c43bc81b0c35 0x14fc11c48798562 0x21f60ff819290f7) (w 0x844114886b0c09 0x70c0e0824290d7 0x70e14782b08383 0x81c16a487f9096))))) (q (q (q (q (w 0x220e30682429103 0x1612442c2110451 0x1632443c40509a6 0x1b2c34e48898a5e) (w 0x222e26e85868d3b 0x114a446c5450b01 0x199c320488f909a 0x22460c183370bf2)) (q (w 0x224e060821d0471 0x160a44ac3130031 0x16d42fd489784fe 0x1b1c35b45fb8306) (w 0x202c1ea48998c0a 0x2276299846a9137 0x7fc44fc5710325 0x10b422948a183ee))) (q (q (w 0x229627785929147 0x1812453c1a50325 0x1e9c00c48a98d8e 0x19cc30447a78e6a) (w 0x1a9432948ab8caa 0x11ac1df88ad8cfa 0x21c643886c8915f 0x195243ac8750b25)) (q (w 0x9442b246558ce6 0x225617188949163 0x5f2459c2070301 0x161a45ac1170232) (w 0x1aec35c48b789a6 0x1ada45cc61f0d73 0x1b2c34048bb90c2 0x1b2e2b485908d03)))) (q (q (q (w 0xefa45ec52f0b21 0x17e40c148bf8a6a 0x1a7634e86c88bf3 0x1a8c2ac85bb0d79) (w 0x202c1eb45bb8a2e 0x170432c86c91183 0x1bb437980189187 0x12f4103817e8ddb)) (q (w 0x231614782488de7 0xaba43bc877055d 0x16643e648c7851e 0x232e14782429193) (w 0x233614788770485 0xf52467c2f508ed 0x170432c88d1885a 0x235629a822691a7))) (q (q (w 0x16f436786611135 0x90c30886150b72 0x19722dcc28f085a 0xf542dec6cf0d76) (w 0x16e4297853510de 0x1aec30843d5885a 0x16e62c882430d9e 0x17dc308c6b30b59)) (q (w 0x6bc0c0465d800a 0x64a44dc4eb0352 0x1aec2f748d78506 0x9ee13d88d691b3) (w 0xcdc00286110c7d 0x235e10882248c23 0x11a246dc6b30c7d 0x234c32748dd8a56)))))) (q (q (q (q (q (w 0x220e2e0888291a7 0x90a46fc4e508e5 0x84412148e18a66 0x2396093846a91c7) (w 0x16ca473c8570b21 0x14c423345b38b6a 0x16dc328867b0776 0xeec17484728b6b)) (q (w 0x198633986608cf7 0x28c06648e98c2a 0x23ae216844e819b 0xef2476c12702d1) (w 0x11b2477c40f017e 0x218c22748f1824e 0x149c0d4851e91e7 0x23de0f782b091eb))) (q (q (w 0x5ce0e4817302b5 0x91a47cc3f10f59 0x8441ed88e991d2 0x15544218303085a) (w 0x211a47dc145049e 0x514181855507aa 0x175247cc8f911f6 0xc4447c45d58b7e)) (q (w 0x23ee1c3845291f3 0x122447ec54f0ac9 0x16b400248f991f2 0x9a440b48ff8b5e) (w 0xe9446983bc9203 0x73c0e482cc91a7 0x241629a83bc9207 0x241e30286510452)))) (q (q (q (w 0x24260e781c905a1 0x1d12485c28f11ed 0x23de1ea828f11ee 0x1bda486c05b01ad) (w 0x1a6a487c42d086a 0x2d41e1469b8bf6 0x17be40285ee9223 0x185a2f9c5bf0be5)) (q (w 0x2ec44246178b7e 0x16fe2df860a900b 0x241a305c65d0305 0xba423b465d8176) (w 0x194432e83c3023e 0x17dc0c1465d8176 0x18fe31f83368bef 0x1a8a442c2770325))) (q (q (w 0x244e33786a38d4a 0x8f248ac4550a32 0x1b1c2e649178a8a 0x2d41de46058c0a) (w 0x8e248cc6c70ca2 0x2ec114491b8356 0x247e14f8822923b 0x24862cc82530ac9)) (q (w 0x2092491c52f10dd 0x11d22d6c5af0b5a 0x103c22745af89ce 0x92440e80d6904b) (w 0x249e43085cc924b 0x16a62d585a90009 0x9222d5c40f0785 0x103c1de4929853e))))) (q (q (q (q (w 0x24b605a80d29257 0x2d4207830311a5 0x24be18887cd11a7 0x17442f8c6a50be1) (w 0x34c41483d89263 0x23a41ec4933874a 0x24de49380d2926b 0x19a44124939877a)) (q (w 0x10b446886590b82 0xc0c3bb8659874a 0x24bc2cc83111277 0x241c09387c0927b) (w 0x208a32ec0bb0cba 0x1aec2e74907851e 0x34c49fc61f0b9f 0x34a4a1c2b11283))) (q (q (w 0x143c22a4945814e 0x16dc30e866b0562 0x14bc1de858f0ca2 0x24f40a2828f1196) (w 0x165418888d30f92 0x183405a840f125e 0x14d446546c98d92 0x183449e81450d92)) (q (w 0x234e29a82468d93 0x170449ec5cb01a5 0x5ca364c0b50d92 0x214c32841738232) (w 0x18340a288c48ca3 0x23dc128875e90a7 0x149c1ea87c9120e 0x214c2e0861b02e6)))) (q (q (q (w 0x123402781450606 0x153c364831d0aca 0x24aa0b9c3110912 0x1734069431d816a) (w 0x103c32e85b7091b 0x19643a2875f0176 0x24ec2b28921049e 0xc4449786c902e6)) (q (w 0x122c244854f0606 0x13e4144869a82e7 0x122e2c68591038a 0x91a0adc11902b5) (w 0x5cc47c45b78422 0xf5418887ac8cb3 0x16643ba81450606 0x1bd21eac1730cb2))) (q (q (w 0x143c2294659886a 0xf561f883d48cbb 0x11da34dc8d307b1 0x24fc06b46c985fe) (w 0xf543de48538566 0x91a0b9c17307e2 0x114a1eac5c10c1a 0x1d122e0c3db10aa)) (q (w 0x334081460d885a 0x19a447540cd8202 0x219e433845490ab 0xef2462c20f0475) (w 0x1532469c469115a 0x2212131c26504c6 0x1a7428a426584fa 0x1a7627a81df0b1a))))))) (q (q (q (q (q (q (w 0xac2442c05b0dc1 0x207406946518ca2 0x23e605a893291ef 0xaca490c5f302d1) (w 0x14cc234492b9282 0x148249dc229125f 0x120a4a0c52706ba 0x9924a3c3d90a62)) (q (w 0x252616982cf03f6 0x16042a281a5046d 0x20a4068494b8352 0x253e277858c929b) (w 0x12524a8c6bb0d9d 0x254e2a7849d08c2 0xef24aac43f10a1 0x992427c809109e))) (q (q (w 0x18aa4abc27f0ff6 0x2566323862b8d8a 0x61c10d8141046d 0x145435d86a092b7) (w 0x92a350c4850d0a 0x203c28a424b8a5e 0x25762778482901f 0x120a4afc4ef0a29)) (q (w 0x12e43f949618a56 0x22b6456846692c7 0x1a124b2c4d30b01 0x1a94343495192a2) (w 0x19f6352867c92cf 0x99441f81c905a5 0x80441f496984fa 0x7624b5c2cf05aa)))) (q (q (q (w 0x25a441f81fb00fa 0x25a64b5827d04ca 0xf5c4b6c8190d69 0x16f4404496f8aae) (w 0x25c6174846a8b7b 0xe942ab88bb0779 0x25ce26e85809177 0x25d63dc84ef0f65)) (q (w 0x1252453c1cb114d 0x86c45340498092 0x229e16a8239047e 0x8da4b6c96d0aad) (w 0x152411d49778a92 0x25ee1b2807692f3 0x1fb22d9c5b30009 0x4f411d497d8296))) (q (q (w 0x260622e848492ff 0x8ea4c1c6b50aad 0x189c312491b9236 0x261622e84868c4b) (w 0x261e26985670b01 0x20224c4c07f06f5 0x1ee2343c68710b6 0x31a42dc6dd03e2)) (q (w 0x1a124c5c00f000e 0x9e40c946858d76 0xe9442746bb8502 0x177e31385de909f) (w 0xbc419b88db0c59 0x26362a0847891b7 0x132c2c0498f8afe 0xb3c11c88a70a8a))))) (q (q (q (q (w 0x6b40a048a784fe 0x141a4c8c1170066 0x13342814507899a 0xc0617083008a07) (w 0x14120aec11902b9 0x132c2744505899a 0x13ae26584ea89d3 0x4fa0a0c1170281)) (q (w 0x45c0a1413f822e 0x136e26184da8287 0x54a26cc4c309b1 0xb6417841538222) (w 0xc2616d830885e3 0xbba185c2db0615 0x131427c42ef85b2 0x117e263845e89f3))) (q (q (w 0x252a097c10f025d 0x132c44d494b8506 0x63e0c7895a9137 0x25a24adc10512d5) (w 0x4c03d4969820a 0x178608785e080f7 0x272002c5b10009 0x17d40c1409d8b92)) (q (w 0x71e2fe81c68307 0xcda2d8c63b066d 0x190419b45c98c7a 0xcde32183368beb) (w 0x117a1fec66507f9 0x1ab429b445f8cee 0x18ee35885368bfb 0x17f229bc6af0a6d)))) (q (q (q (w 0x1a942e245fd8d8e 0x71e35281c68b8b 0x2722e9c6730ba5 0x189c2ee409d8ce6) (w 0x171e31385c68bbb 0x16c20c1c6c30305 0x1b1434745b18d86 0x172636285c88c4f)) (q (w 0x179a2f1c6b30bc5 0x1acc31645e78d66 0x18d635986348c5b 0x18ba2ecc6670bb1) (w 0x199c31b462f8cce 0x18f6333864a8c6f 0x17d2002c6670009 0x18642f245f58cce))) (q (q (w 0x18663cf80188bcb 0x6219fc33f0031 0xb8400c42e585ca 0x19063ce801885c3) (w 0x6216bc2d70031 0xb9c00c42e385c6 0xcee19d801885cf 0x621a2c3450031)) (q (w 0x1e5c00c46438e82 0x19963c580188c97 0x62333c7730031 0x1e8c00c46738f56) (w 0x1a3e3c780188cef 0x62352c7990031 0x1d6c00c46ad8f26 0x6636d80188d5f)))))) (q (q (q (q (q (w 0xd2200bc0170691 0x341a446b18e26 0x4e0098348801b 0x18621a4c72d0d61) (w 0x1cac32046198e5a 0xb5e38882d68c83 0x117a173c11d05cd 0x1c14321445f822a)) (q (w 0x192e391864a8c87 0x199a332c7170cc9 0x1ce433946678e1a 0x19de39886768ce7) (w 0x1a92347c71b0d1d 0x1c7c35646a58e4e 0x1abe38486ae8d5b 0x1ea00cc6d70031))) (q (q (w 0x49c49d407b800e 0x1ace42582b28d63 0x1b0e093889d0449 0x1b1610a82130c15) (w 0x1b1e1158227024a 0x1b0e454880d0d85 0x3400980170f4d 0x203423446d78fee)) (q (w 0x1c3649782248db7 0x1b4c388c6170489 0x13a40d985828e27 0x1cae14f88328e4f) (w 0x1cb62ac8899044d 0x87411d47318422 0x22e41574741826e 0x9c4359475b8ab6)))) (q (q (q (w 0x6741ab88908ee7 0x1e2e234846b0986 0x10e621e84390be9 0x10f63b584ef0ec9) (w 0x2022393c7270afd 0x1014227478f905e 0x1e5e17483ce8f27 0x2323ccc20f0489)) (q (w 0x8da046c1cb03aa 0x63c10d879d806a 0x252c0e58193031f 0x1e7e45382d5059e) (w 0x18423d1c62905dd 0xf0a308c3a9074e 0x2d43d5c0d9124e 0xe0c48a484b881e))) (q (q (w 0x6bc274489d89aa 0x22e602a8610914f 0x160c11b8361114d 0x229e29c853f0b02) (w 0x22a443088bf044d 0x160c0d4889e917f 0x1894485489f8b0e 0x1e7a48ac5610d82)) (q (w 0x41432c479f84fe 0x115422783870dba 0xd40d781408cb3 0x160c2a282370472) (w 0x196420289278b0e 0x24543ba827f0f3e 0x19c43db871702be 0x169a32cc5610d7e))))) (q (q (q (q (w 0x1424223892f8552 0x86c0c782389277 0x8040fd8192831f 0x5bc028809692d7) (w 0x264e0af811f1322 0x9144b582850595 0x83c0b7805b0dba 0x29c11f8239023e)) (q (w 0x63c06987b70e2e 0x8e24cac15f04fe 0x9fc16582850f32 0x144446e858e8f33) (w 0x85c3c548dd8a1e 0x10c4121878b8a66 0x237422a845307ee 0x29c06c816702ca))) (q (q (w 0x77c16582850f32 0x1c543d8899503b6 0x203430b827f0f12 0x19c435a88350d6e) (w 0x196449d87750d7e 0x158436085d50be6 0xa7c37a47998f76 0x16c36e8245020a)) (q (w 0x8e408f820f02de 0x237606980a7047e 0xcdc2c982990bf5 0x1044204837f0a1e) (w 0x1bd421a844f08a6 0x77c0f3885b020a 0x1e2438a879911ba 0x1ad441a86170f6a)))) (q (q (q (w 0x1dd413f86bf0ce2 0x1b042ea85f31276 0x1eec32c85090ac2 0x13bc0a584848cb3) (w 0x154c3d9879988ba 0xc44282849891bb 0x1bd43d9807d00fe 0x91c14f81450296)) (q (w 0x8f41078549048a 0x17ea49dc993012a 0xcdc4c9c245042e 0x13542c584f5132b) (w 0x145c1fb843109ae 0xdf422a84530a32 0x1ec428480511276 0x29c3da87890e2a))) (q (q (w 0x24ee188849889eb 0x175430b84f501ad 0x1afc33886c10be6 0x1eec2b086bd0d46) (w 0x1b2e21386ca89eb 0x265e1bf8383066d 0xe1c04480eb08a9 0x13d44ccc6dd00b6)) (q (w 0x1b042e385d501a6 0x1eec2b086bf0ce2 0x266e2b4858c89eb 0x266a4cec4d50a25) (w 0x266e2878997084e 0x109c2c5899d066d 0x17ec4cd84530862 0x15ac2fd499b852e)))))))) (q (q (q (q (q (q (q (w 0x1b2c28789970b1e 0x268605880d8933f 0x114c21884111329 0x266c365899f08aa) (w 0x13d44cac1df03ce 0x1ed43c487150f62 0x1ad441a86c10c2e 0x1af435186bf0ce2)) (q (w 0x26024cdc7bb0ac2 0x23744cd49a38296 0x1a043d88775058a 0x19643dd85610d6a) (w 0x115444385189337 0x10a6214844e910f 0x1424223892f1335 0xb1c2d3492f8f5a))) (q (q (w 0x19642848447125e 0x1ec446e84f4858f 0x1eec2b086b50d02 0x16041b0841e89eb) (w 0x15c410d826701c6 0x1c5c0fd896b113e 0x243436e48dd8f6e 0xa7c37a88dd125f)) (q (w 0x36c21a80fa9337 0x15c410d82670dea 0x1c5c223896b11ba 0xae44cd892f0f6e) (w 0x177c2ea844709ea 0x1eec32c85610d82 0x3ee082899881b7 0x10d427ac29f1059)))) (q (q (q (w 0x36c06980fb0dea 0x1b042e385d50c2e 0x1afc33886b5106a 0x160a06dc7bb0ac2) (w 0x116c49d40fb8ace 0x14340a2816108d2 0x261c2c745df89da 0x154c2ef48dd8a26)) (q (w 0x1ec40a587b30bbf 0x267c46e492f8492 0x1c541688285125e 0x1b0430b87b50f12) (w 0x1ad441a86b7101a 0x1eec2b086bd0d46 0x23760f381df03b6 0x1412482950bf1))) (q (q (w 0x16402a81650152 0x41437a80d701a6 0x77c0f3885b11ba 0x1ed43c4871501b6) (w 0x158436085d50c2e 0x114a06dc7bb0a12 0x96242dc5170b16 0x19640af82c701b6)) (q (w 0x7bc15940db8f5a 0x9a413f8775058f 0x1584360862501b6 0x131428a40db8f76) (w 0x43c0b446598986 0x1843d348dd8222 0x1b9a49dc065125f 0x261e39a87f712d6))))) (q (q (q (q (w 0xc724ccc5d501ad 0x237435b88610c22 0xe0c1bf86590be6 0x19c435e86a310b6) (w 0x266402a80590d7e 0x2d41df431d8d82 0x267e16e82d91337 0xc7635b8861063a)) (q (w 0x1b8e37d81050dc5 0x34a18ec31d0ac1 0x1aa428a49a58baa 0x162c4cb85fb09ae) (w 0x19d41de844f074e 0x103c05a89a50cae 0x1fd43998297053a 0x1aa442d49a78f4a))) (q (q (w 0x2d44d246a98cea 0x1f944d386a9134b 0x16445c431d863a 0x103c05a80d9077a) (w 0xc7618e80da8d53 0x136e2fa869109b5 0x16ca45cc0ad01a5 0x35c4d3c05900aa)) (q (w 0x10c419b49a99172 0x265c22a8453081a 0x16124d6c9a91357 0x134c20280a7122e) (w 0x119c1dd83bf023e 0xb6416f879508d6 0x1b2c32c89ad05ba 0x20d433886a311ba)))) (q (q (q (w 0x17542f98861101a 0x1adc35a86bf0d7a 0x113a48bc5610d82 0x109c36589af90ae) (w 0x13cc19b49b1880e 0x1a8c28c851709aa 0x26a44d689970cde 0x48c0a389929367)) (q (w 0x9124c9c16f02da 0x269c4c949b58432 0x26ac2f88993936a 0x17442e7881b0cda) (w 0x1f944d889b30b96 0x245c39987f50f4a 0x15842f886bc922f 0x36a2b0c73311ba))) (q (q (w 0xeea18ec31d122e 0x109c2274917880e 0x10a24d9c407134f 0xd842744407880e) (w 0x202c1de44298b02 0x19ac3348861106a 0x14d412249b7889e 0x218440d83bd1373)) (q (w 0x26ee06985cd0b96 0x26aa4dec5710b05 0x103444e49ab9366 0x269e20489a6913b) (w 0x2a42d989bf932e 0x266402a805901a6 0x4a417749c18baa 0xc724e1c46708d2)))))) (q (q (q (q (q (w 0x23744e049c587ca 0x34a4e0c6590be6 0x16b42fb49c78152 0xac4143828b1332) (w 0x237431282b304e6 0x16b62ea89c70be6 0x272614f84350b25 0xcda4e5c78d1381)) (q (w 0xd641b983f71326 0x114c28c851710b6 0x216e32c88dd08aa 0x1afc33886171396) (w 0x1af435186c10be6 0x27143e0878d0abe 0x111422186d6938b 0x272e1f287ca8887))) (q (q (w 0x257218ec9c5063a 0xdfc22a495d88ba 0x1aa644e840f0d52 0x17cc30b89c110b5) (w 0x4c00b866690b7 0x19c442d4667801a 0x1af4351877b0ee2 0xacc2af86c10d7e)) (q (w 0x9a42af86c10c4a 0x1eea42dc31d04fe 0x1ccc354889d87ca 0x19c43f287a50fea) (w 0x187c31188610b9e 0x1f2c3c282b30c3a 0xc74134827f10b6 0x1aa60b0878a863b)))) (q (q (q (w 0x11523c5c149048d 0x35a42dc40f0706 0xedc2fe49c180aa 0x1c84121846b0b12) (w 0x444089810f022a 0x1adc40686c10c2e 0x130c2628512876f 0x115422983b7135a)) (q (w 0x1af435186c10baa 0x157c35f86711366 0x4542348720876f 0x59c06b49c5821e) (w 0x131c3ef8469139b 0xedc28889c5135a 0x203436085d51366 0x157c35f86710d6e))) (q (q (w 0x1adc430899f076f 0x36e06d831d0abe 0x267e0888113048d 0x20d436086171329) (w 0x1a8c35f86710d6a 0x1e3438c855f0d7a 0xc741f287c10f8a 0x177c3f640db81b6)) (q (w 0x20d412187990b1e 0xa5c406881b0d02 0x17342e5856b042e 0x26cc4d589ad0bf6) (w 0x1fd439981e703be 0x19d22efc7e50f4a 0x20b22efc5df134a 0x19d43348617106a))))) (q (q (q (q (w 0x177c4e587ba905b 0x36e06d831d0f96 0x36c3d483b70f79 0x17544d489aa863b) (w 0x1ea435f83b78ce2 0x196436085f311ba 0x36c2af86bd0d46 0xf9406d87bd063a)) (q (w 0x1e9a18ec0db0f9a 0x2002064c0c90196 0x163a06dc0db063a 0xeea18ec1bb037a) (w 0x164a2efc2dd05b2 0xe2232cc1bb037a 0x1364348863d121a 0x1154227835106d6))) (q (q (w 0x19c436085d5033a 0xcda4cac55f0d7e 0x26a432649ab9352 0x8fa4d6c6c10baa) (w 0x17544e049cf84b2 0xe2402d80ce93a3 0x1b042ea89ad13a7 0x19c422a844f06d6)) (q (w 0x271443085df0d7e 0x26542da82eb101a 0x26562af86b701b6 0x7d426c86270c01) (w 0x1362300c19d06a2 0xd444d6c5b10d1a 0x26b24eac4c3033a 0x20fc16849ad8986)))) (q (q (q (w 0x27660ce89ac93af 0x6ec0dc824b0639 0x7d40c185fe8497 0xe242d8864483eb) (w 0x191614b82428bff 0x18ac2e482df1385 0x90a4edc3890c8e 0x119c236853302c2)) (q (w 0x1adc40686c10c2e 0x277e14b81f493bb 0xd3423689dd032e 0x67426c49e193b6) (w 0x58410b864493c7 0xb7c346846b0306 0x26b426c870f05b2 0x203436086170986))) (q (q (w 0x16cc31846458d6e 0x1c3e16c802705de 0x278c4ed84c71385 0xe24323862b0c4e) (w 0x232c4ef89dc8c57 0x14ac0cb8161063a 0x119c23689c50a66 0x18ac197834d06a2)) (q (w 0x1adc40686c10c2e 0x24342af86b5106a 0x157c36085d5084e 0x594123419786d6) (w 0xcbe2ea861701ae 0x11544ca80db032d 0x157c35f8671089e 0x26562638468832f))))))) (q (q (q (q (q (q (w 0x243435b880d13c1 0x109c1b586c10baa 0x13e42c749db8496 0x6ec0dc824893bb) (w 0x25664ac838893bf 0x26024f0c11f139d 0x3620dcc1bd0372 0x1af24f2c0590172)) (q (w 0x157423489e78cfa 0xbac30849e988ba 0x27ae2ef83bd0786 0xdce1b783730905) (w 0x35c4f6c5d50d81 0x11a24f8c55d13df 0x277c0b385330c02 0x175430b80d7065e))) (q (q (w 0x27ce1a682ee8c03 0xe224fac45d08cd 0x11b2196c333065a 0x23fa199c35506b2) (w 0x1dc24fbc63f0152 0x1e863d487a10b3a 0x27642348533065d 0xfdc21889cd0666)) (q (w 0x203430049cd8baa 0x18062af86c10d6e 0xee64e183b908cd 0x1806229890d0c01) (w 0x65c06d87a1139a 0x1adc40686c10baa 0x270e2af86bf0ce2 0x1b024fcc4e3107d)))) (q (q (q (w 0x157c35b880d139a 0x8f42a28582939b 0x18024fec27f13f7 0x17540cb80db139a) (w 0x157c35f86710d82 0x119c13f88b68c03 0xb7c3d48771139b 0x10144e1860105b2)) (q (w 0x157c35b880d032e 0x270e1ac89d88c03 0x1724144869513b9 0x27a429584c71122) (w 0x1adc406833308d2 0xcce2af86b5106a 0x232c05382591189 0x47c0b3816101b2))) (q (q (w 0x10c44e189c50666 0x65c06d815f07ee 0x203436085d50c2e 0x774154855f0d6e) (w 0x1a4a12cc60103c6 0x1a4e26189e30bf6 0x231626484c50b19 0xdb41dc852b0b19)) (q (w 0x17ec31884091122 0x9a415782890d26 0x59c06c80a7139e 0x18940af811f021e) (w 0x1adc40686c10baa 0xd3c0f181dd0552 0x231435f867108a6 0x18c62af86b5106a))))) (q (q (q (q (w 0x1a4c4e182890d95 0x27a4295848a9387 0x1adc40689c308d2 0x157c35a8835118a) (w 0x14ac34984688917 0xdb42c9858d0512 0x20d435b880d0916 0x122e1a7855f0d6a)) (q (w 0x1a44317840f05dd 0x4544e2846b13c6 0xd3c318848b0006 0x65c06d825908a6) (w 0x1afc33886b7101a 0x18040f181dd0abe 0x13e422e83b88007 0x18b4144856b0b1e))) (q (q (w 0x172431f88910d2a 0x9662b58590832f 0x18c424543b98512 0x1914233448b88a6) (w 0xb6416f832b066a 0x7740f180030662 0x157c35b880d0c02 0x27b42af400381b6)) (q (w 0xcd6188848e8663 0x10c4229836d0b19 0x18be26189948c03 0x502318c03905c1) (w 0x103c3d8464589c6 0x12348c00307ca 0xcbc06b821900b2 0x1e5439087df0bf2)))) (q (q (q (w 0xaba34ac5d51382 0x77434a828704d6 0x157c360862503c6 0x265621a844e8d2b) (w 0x3d419680f901bd 0x66c0cc85d70c92 0x5940fa88ff0492 0x85c10c805900b6)) (q (w 0x11544ef832f01ae 0x177433889c1089e 0x1b0435f86170baa 0x1e5439087df0abe) (w 0x4c32540f98d2a 0x3e20cdc00d002e 0xe00180db0d22 0x3e6094805902dd))) (q (q (w 0x21fa0fac163048d 0x174c069432f8006 0x1a5606186728d23 0x29c4e1c33101a5) (w 0x27fe498816e93bb 0x1ce44ab4a0181b2 0xf943ba4a0384fe 0x3ee07d8600940b)) (q (w 0xb7c3d487a11399 0x9fc07d49cd85b2 0x1ee43de863f0b3a 0x270447f83e50f6a) (w 0x281435b880d139a 0x1afc33886c10baa 0x271c2ae86b5106a 0x237407c84090822)))))) (q (q (q (q (q (w 0x157436085d50be6 0xcbc202800301b6 0x5bc05389e081f7 0x103c07d432f81b2) (w 0x18c608b863081f7 0x57c2ea85f3065d 0x199e3c08666865f 0x11b24e6c4270b91)) (q (w 0xd442da49e1823e 0x19241c445b5869a 0xea402a805b11fe 0x16d405a83bd01b2) (w 0x177c22a844f06d6 0x1754430867113ca 0x158436086b70d7e 0xc2b0c0db0abe))) (q (q (w 0xd344ac45df81f6 0xb7c2d6464993e6 0x273a2d6c62f08d6 0x19242d6811f128a) (w 0x1acc134832f00b6 0x1adc40685d502be 0xdac36085f301f2 0x1afc3388455089e)) (q (w 0x2734323432f8abe 0x7d22d6c36b0712 0xd44233846d0a66 0x192440686170b5a) (w 0x17cc07c836b00b6 0x130c263846683eb 0xdac02d864903ea 0x17cc35b880d01f2)))) (q (q (q (w 0x13620fac55f0d82 0xe2409186470c4e 0xb7c195846708d6 0x203402d864903ea) (w 0x1b042f980f90d6e 0x163a0fac36b0abe 0x7d406b432b8ad6 0x113c2af86c10baa)) (q (w 0x157c35f867108aa 0x3ee07d800301b6 0x3ea0fac9670d79 0x19344e940fb8bbe) (w 0x21fc3bd44c79352 0x1bea001c0fb0006 0xe1421a86e313ae 0xcdc2068455089e))) (q (q (w 0xf943d889b31352 0x15c4300819303fa 0x161c2c184e30ace 0x1c843ef87e10e46) (w 0x9fc3f1859d0f2a 0xd3448845ad8baa 0xf943d889a9066e 0x1154227836b084e)) (q (w 0x1f7c3f385ad080a 0x1b042ea87950e42 0x1ad441a86b710c2 0xc2af86bf0ce2) (w 0x14a2001c0db01f6 0x17e207dc2d113f2 0x122a2d6c1dd03c6 0x7742af86bf0ce2))))) (q (q (q (q (w 0x65c06c448b83c6 0x17544ec833302ce 0x20d435b880d0d82 0x78c0ee855f0d6a) (w 0x70c24583f70862 0x1f143c687190822 0x1ddc2af86c10c4a 0x58429988ca82cf)) (q (w 0x18ac1a6846d08ce 0x109c19781ed13aa 0x59c227845506d6 0x185c3c680db076a) (w 0x19c435b880d0d82 0x1f043bb855f0d7e 0xdac2ff41678006 0x113c22a85b503da))) (q (q (w 0x1eb44d9840f0ac2 0x1f143c680db02ce 0x157c35f86710d6e 0x59e00187c10eee) (w 0x5c00680130d1d 0xc44fe41978f8e 0x204048899100ee 0x14402d86df071a)) (q (w 0x65c0c981fd13e2 0x138427185710ade 0x57c20285870b06 0x167413f871b0f8e) (w 0x1ad441a89da8063 0xcbe2af86c10c2e 0x275419785b51355 0xaa43e2878d0e32)))) (q (q (q (w 0xdac36085d50d6e 0xc4227842708aa 0x1afc33887c90f9a 0x1f0a197c7c10abe) (w 0x5141818489130a 0x20c0ec852706f6 0x65c0c9883f09fe 0x138427185710ade)) (q (w 0x1c6c3e385870b06 0x13ec47a41d98b3a 0xb443e1883f094a 0x1b7c233810508ba) (w 0x18fc1a88385069a 0x105c0cb89c711fe 0x1c6c3e381d9083a 0x20343e2878d0e32))) (q (q (w 0x9fc35a86810d6e 0xdac21187c90b3a 0x19c422a837d089e 0x17cc07c86f70d7e) (w 0x157c36085d51382 0x82c48686de83b3 0x1b042ea87c903b2 0x16d426341d98abe)) (q (w 0x10d419781d90f5a 0x113c22a836b084e 0x175433887cd0062 0x157c36086b70d7e) (w 0x1c6406d87c902ce 0xe00187c10f1a 0x1eea018c625055d 0xee44484167881e))))))))) (q (q (q (q (q (q (q (q (w 0x173c30f82ae83b3 0x224406b826b065f 0x3c61a980f08667 0xd4e33a85d5019d) (w 0x3621c2c2eb1095 0x142d64489927e 0x185c15789b504d6 0x1544f586570c4a)) (q (w 0xcca245c0b500b2 0x78c245884b05d6 0x1e943fa873303ba 0x16d419b4333881e) (w 0x173c33889a908aa 0xac430e861f0c46 0xf943dd840f0666 0x1fd43998431084e))) (q (q (w 0xcce3c2828f0f4a 0x26da0b3c3e502cd 0x1eec0b384c7816a 0x1f94147833307ca) (w 0xcce00187850f96 0x206c41a89230489 0x177e158861b0ac3 0x1d42c0856f0dad)) (q (w 0x1674168883f09c6 0x82c3fb87351002 0x1fc1328075820a 0x41404b809500fa) (w 0x16c373820b0742 0x1ff43fb873500a2 0xc341c6837a8c4f 0x64c36b84ff0106)))) (q (q (q (w 0x138427185710ade 0x1fdc39a85870b06 0x9140a386a8861b 0x206c2f882491326) (w 0x17342e585d1101a 0x1fd439983371352 0xf943dd83850f4a 0x79409189fe8c57)) (q (w 0x17fc19b88911352 0xa5c14e8455070a 0xf943dd83530c56 0x10c43d287f50e66) (w 0x16741868405084e 0x108c21a86ff04fe 0x162c4d141e58ffa 0x41416843538492))) (q (q (w 0x1f2c0f28800870b 0x9fc2ce830c83cb 0x3ea186c4051002 0x167410583a1020a) (w 0x1bfc31381e481f7 0x36c00187e5086a 0xdc424341e58666 0x189e0a5845d1346)) (q (w 0x85c10c829b0c15 0x11a2305c2470492 0x182c0918169033a 0x1a0c30b85f3101a) (w 0x1674400460b8d16 0xdc01c823c8c57 0x13840c983010436 0x14a419384fd09c6))))) (q (q (q (q (w 0xde25283110a4e 0x121c323c6390611 0x175434089a90c4e 0x52c22e86750cd2) (w 0x16d434184868c93 0x18e422e85ff0612 0x25a196c64d065a 0x182c37f810500ea)) (q (w 0x1fd439983670c4e 0x200413f820b0f4a 0x27aa03ac14b08ba 0x26a405685cd10c2) (w 0x113403a832d0b66 0x1fb40a5840f0c92 0x18ac400827f006e 0x1ccc39a83e50f76))) (q (q (w 0x1f943d287f70fea 0x16402887cb03ca 0xe84199820b00aa 0xc3fe805b0dce) (w 0x2074494403781b6 0x74c0c9407581ae 0x15042b88495091e 0xcb62c3858309c6)) (q (w 0x99c05a82851375 0x1b5c0c984010436 0x13842ba84fb09fa 0x1cd4294852709c6) (w 0x1006202827f0fee 0x15c424b851b0b01 0x7f40b68193028a 0x11322bac1db0406)))) (q (q (q (w 0x15d4336840106fa 0x33c2e885cf0be2 0x1294188832d080a 0x9fc3fb87350aa6) (w 0x19d44e88648819f 0x1bfc186844d889e 0x33c3f6814b00ea 0xf943dd862b1002)) (q (w 0x1ff43e587a50e66 0x36c00187e5006e 0x1b5a067c1e50666 0x1d2186c38d072e) (w 0x110c24b86ff028a 0x15c42c084e10a36 0x100410181fd0326 0x9fc19683ff061a))) (q (q (w 0xf943dd862b1002 0x1cd42a984a50622 0x1014226430d8fee 0x200413f84e10b0e) (w 0x110c31583e50f76 0x1fb40a580750dfe 0x1e943998037061a 0xccc0f280cf0fca)) (q (w 0xc3e580db0ffa 0xde2b885808007 0x23fc4d4881d1369 0x27aa03ac63f066e) (w 0x16405a848b0ca2 0x10442ff40cf80aa 0x122415840db8812 0xc36498816a83cb)))))) (q (q (q (q (q (w 0x270445c89e511fd 0xffe00986308667 0x100621884270be9 0x113621884270c7d) (w 0x1d617682eb00e9 0x245a244c40f098d 0x220c2f5448b874e 0x146e49880d6898f)) (q (w 0x266433a457582da 0x25240eb82648b6b 0x996082895b12d2 0x80e10181fd0325) (w 0x182e08d8117046d 0x18ae06c880708a5 0x912318c44d0b19 0xb8a324c61b1036))) (q (q (w 0xa3c2b0464d8182 0x194649b83c28ac3 0xef22efc28f0bbd 0x1aa6227866d90c6) (w 0x1e7411c46e3816a 0x1e760a581688df7 0x11a44c081610a29 0x113c42b858c903b)) (q (w 0x1a2c1db868890af 0x1a2e1f58002876f 0x218e1f8840f0f59 0x1d21e6c3cd0479) (w 0x33c42589250292 0x1e3438c84890862 0xa3c4d887c10f8a 0xc43183f10f5a)))) (q (q (q (w 0x8da03ac68b0eee 0x14fc2c086fb0c8a 0x12e42b240cf8a72 0x16843e6827f019e) (w 0x1d4127868b02be 0x13bc40e46458006 0xedc3cc481d88ba 0x129c1f887c30f5a)) (q (w 0x166413f88a70aca 0x93c32287c90f9a 0x1e343e287c100ea 0xe001868b0e32) (w 0x114a03ac07f0dad 0x114184437386e6 0x140a88246876f 0xda424146458bf2))) (q (q (w 0x24a1b6c37306da 0xaca1b9c0950056 0x10cc22941e983d2 0x1a2e27684848867) (w 0x1afa425c84d089d 0xbd40a048638ce2 0x25401580769107 0x10fc427402b8126)) (q (w 0x23d626e857e9173 0x122130c26101c9 0x20641eb4049808e 0x14b41eb49118cd2) (w 0x2446488844e922f 0x1152491c4d308cd 0x2092489c5171226 0x33c4534931909a))))) (q (q (q (q (w 0x24fe2968910819f 0xbc2441c2f71105 0x502178c5a90c52 0xf3a314c23b1236) (w 0x4ec23a491b8762 0x128c2b244df89be 0x5cc24849498a9e 0x118423a4173891e)) (q (w 0x25a6256856492b3 0x264e24e846108e5 0x14524ccc59512d1 0x239c22749a983b6) (w 0x1274230817291cf 0x12742b249ab8a9e 0x13cc2c649b78a9e 0x137441e89989377))) (q (q (w 0x217642e8486907b 0xb2e082896b0595 0x251e40c8681128d 0x11a2456c8ad077d) (w 0xeac48849c788ba 0xfdc1fc83bc939b 0x444089824287f3 0x27464b683d8939f)) (q (w 0x155a4e9c2dd05b6 0x93444049d593ce 0x1adc430899a9103 0x266e16c82dd0ab6) (w 0x156c4ebc81b0d69 0x89a4edc24513b3 0xa3c12249e78422 0x1a46348860893f3)))) (q (q (q (w 0x281e05989ff844e 0xefa504c21104e2 0x259c2434937926e 0x103c3284a0b8c26) (w 0x2cc0694a0d816a 0x16ae05a85aa941f 0x2846216828f105d 0x284e16e82db07b1)) (q (w 0x198a50ac42d1049 0x225a4d2ca13134a 0x26943c44a138b32 0x26961f5878d07e2) (w 0x1e3250bc8ab044d 0x266c3c483e313a6 0x1b042ea8a0e87c7 0xf8c3d2499b8ab6))) (q (q (w 0x9a441b43e3934a 0x23441f2878c906f 0xb6c2af86b51032 0x21842d549d385ba) (w 0x274c3c4855b0d6e 0x1e941f1879105b2 0x9c446343e3934a 0x1b0431288c6934b)) (q (w 0x160c13488c78ab6 0x2866187848e93a7 0xf3a50dc5530669 0x2cc396447188e2) (w 0x1c4638886628e5b 0x113a50ec5bf0cfd 0x107a146c28d105a 0x93c11c482d87e2))))))) (q (q (q (q (q (q (w 0x192632482ae943f 0xf7616e82db07b9 0x123c0ac83770a09 0x32c1f04a21892a) (w 0x8c611884748197 0x2342511c2f508e5 0x149a512c2dd05b6 0x14bc4ed42098412)) (q (w 0x28a61038528944f 0x27c2515c0a710d9 0x137401b4a2d80a2 0x28be2cf8896806f) (w 0x27e250bca17077d 0x6cc2754a318422 0x216642c85929467 0x148251ac24f0ac9))) (q (q (w 0x17544a24a3786ea 0x28ee217844e9473 0x159251ec59b1115 0x29062518a3f8b2a) (w 0x34a070c0e104cd 0x20c41234a438176 0x3400b8664948b 0x1412523c7b70026)) (q (w 0x86c11b4a49839a 0x7dc43e4a4b826e 0x27461d289d090fb 0x23ce20788f311dd) (w 0x29361ac83f7066d 0x293e14b829d1121 0x6ac01cc039027d 0x1504528c47508e6)))) (q (q (q (w 0x165426e888b0afe 0x26261c7898894a7 0x295601a802d02ed 0x4ba362c6c5044d) (w 0x17dc00285e30f16 0x10b440445e38bf2 0x1c6412386150cc2 0xfc41f5871d0e2a)) (q (w 0x1c56089811107e6 0x25b41eb88491015 0x20643348a149093 0x295e216896d9012) (w 0x792197c32f01a5 0x270a0f2c05b03da 0x7d42424a59816a 0x3620fac4ef0ab2))) (q (q (w 0xf3a4f6c55b13da 0x21a41eb497192e2 0x296e02d80d890d3 0x21e6089811110f1) (w 0x44c08889d91195 0x297e4b3848494bb 0x91a530c54b0475 0x444531c55d13ae)) (q (w 0x13a42c04a658226 0xfcc3994a678836 0x23a41eb4a6994ca 0x1c661f5871891d3) (w 0x1b52535c13b0b5d 0x237402d81db070a 0x157c36085f302d6 0x934381810f0222))))) (q (q (q (q (w 0xa14147870b04fe 0x273a1c2c7150e66 0x1ccc1c286d593b2 0x289c2dc43858e2a) (w 0xe143758435053e 0x29a438e81130222 0x1c2a1c2c7150e66 0xa1436a46eb94ba)) (q (w 0x434525887d059a 0x1c5439983850e52 0x22842c046d584fe 0x11a414284d3059a) (w 0x1adc30b880d139e 0x1b54390855b0d82 0x4540878729021a 0x9fc38a8733070a))) (q (q (w 0xa140ed82cc821b 0x185c2f989cf11ba 0x434381855b0d82 0x1c54399838504fe) (w 0x43638a87330dd6 0xcd21c2ca650e65 0x7d4399433588c2 0x4442ce85990e5e)) (q (w 0x165439741f5822a 0x12142af84ef0e66 0x184c40d89670d6a 0x45408981111196) (w 0x1c6208ac1f50e16 0x185c3698593085a 0x1c7408981111196 0x1664385828f14d2)))) (q (q (q (w 0xa3c43c4111821a 0x166438589c50a1a 0x26ac08685950e5e 0x29a438e811109da) (w 0x19fc30b89ce8223 0x1664385828f0222 0x4543928385021a 0x17b2086c737021a)) (q (w 0xc6c23b41118db6 0x93413b8a4a822b 0x9de059822883eb 0x43438388a9021e) (w 0xbd41e7410d8226 0x44e13488b6821f 0x4364cf810d0c1d 0x18041b4852d11a1))) (q (q (w 0x1b56138822a870b 0x148429483750a0d 0x1bae4a8894e8db7 0x5ca16fc2df08bd) (w 0x165441e41738a9e 0x1c0e2618a4c88bf 0x125a26dc4c309b5 0x294a249c4930a76)) (q (w 0x1a43734497895a 0x18c3d347078ea6 0x49c435470b8ea6 0x1c6622e88e48e2b) (w 0x161c4fd854308e1 0x5c1ff44718b06 0x1c764ea871887ff 0x52c1088617048d)))))) (q (q (q (q (q (w 0x71426381688e43 0x6e64d1814b0372 0x52c10883d50bd5 0xd5c28689e2898f) (w 0x1c8433f846b08d2 0x60c34684c702d2 0x8440dc845d0296 0x4344d184c5024e)) (q (w 0x15b41d7863a8307 0xebe1ab89ac8373 0x18ec2d483a70f45 0x60c1d7856d0372) (w 0x11a41ab850d033a 0xf8c390867f08d6 0x1040b489a30c4e 0x11740a5848702d6))) (q (q (w 0xb7c35541b9821a 0xebe096822885bf 0x8aa178c10d05e1 0x101413483bd1156) (w 0x213a263c57f0b02 0x1de42b6c42d081e 0xfac3bb862787e6 0x291231dc555108e)) (q (w 0x211233fc81b1032 0x2d431d4725876a 0x11aa31dc7250eea 0x1162392c229143a) (w 0x20a44044729873a 0x2384242472f81a6 0x6f60de81bb0e67 0x161a0cdc7e10335)))) (q (q (q (w 0x115239bc4e30506 0x1932414c55710c6 0xc6c1e7464d8186 0x864123483d8c9a) (w 0x156433f86b4908b 0x10fc14f88c090c7 0x1ad440c883510f3 0x5c00c48a18aae)) (q (w 0x22ae3728013001a 0x1ac2465c52d1375 0x1b0435b85bf101a 0x136a46ec0bb0aba) (w 0x23862898517033a 0x11a41ab84d71121 0x1632472c10d08d6 0x21a24a8c569086e))) (q (q (w 0x289c2c7499f887e 0x271631c830a9377 0x43421b843b1121 0x27561098814939f) (w 0x113a4f1c547079d 0x1b1a1a7c453069e 0x4342d446c7821a 0x184608686108b53)) (q (w 0x23fa2d9c10d0b65 0x43400248ff821a 0x17e608685f8800b 0x17da2fdc10d0bf5) (w 0x4344f545f7821a 0x76608681d893d7 0x16b2448c10d1121 0x43419945ad821a))))) (q (q (q (q (w 0x27de08689f68667 0x1a4a387c10d0e1d 0x4343224693821a 0x28760868a4e8c8b) (w 0x178a362c10d0d89 0x16543dc410d821a 0x17a40a945e38f7a 0x127c19a4a4d800a)) (q (w 0x293e00285f8866b 0x294e3e081270e89 0x1362018c0310da5 0x117438c846906ae) (w 0x16a42e144d9824e 0x2d4397405d80ba 0x3400986ac8b87 0xcda38cc7d5002e))) (q (q (w 0xa1c2d64a5d8b66 0x1212532c2af0566 0x185c34082470a66 0x14a2534c6c10d6a) (w 0x15bc20f4a6d89ba 0x8a2537c5810b0e 0xbc0bc4a71824e 0x100c072402f82fe)) (q (w 0x6a416840a5814a 0xdac28941a98366 0x1ad441a84f30b1a 0x18fa1b5c6bd0d46) (w 0x2052201c42b084a 0x30c1e7481584e2 0x47c259847494e7 0x29de001871894eb)))) (q (q (q (w 0x132c266839d0a3d 0x132c268858094f3 0x132c24f8a2294f7 0x13c2474a7d899e) (w 0x133c266804f8922 0x29fe18f84988923 0xc2a540c3e7032d 0x32a541c63f0c6a)) (q (w 0x248436043198632 0x52c47149218ab2 0x2a161c3882891c7 0x1fec15a82bd14f5) (w 0x133c2658a22856b 0x288e53d87fa857b 0x133c2658a7502d1 0x2a1e259856494eb))) (q (q (w 0x12b423983210a3d 0x133c26584cd0b42 0x2a2e20788289513 0xd1c19e83430e32) (w 0xdf453c82bd0f6e 0x1fdc26584cd0a3e 0x1e7253cc4af1512 0x47c2ab86c10be6)) (q (w 0x76c53c851d08ea 0x1fdc3a784cf0996 0x13c4323451d9512 0xea424284870b66) (w 0x21b402a83bf0a62 0x1a0435b88610f36 0x1da2278c5590d6a 0x13c405380bf047e)))))))) (q (q (q (q (q (q (q (w 0x1fcc3a782f50f6e 0x29d43fb44f185d2 0x47c00f847909e2 0x133c265816902da) (w 0x14740ed814b0e9e 0xb14161874f0fc2 0x191e2cc87fa89e3 0x17c435e855f0fee)) (q (w 0x107c2bf44f189e2 0xcf426884470ff6 0x1cc2436c4cb068e 0x9a413f8769017e) (w 0x1f5408482cf0ff6 0x1cc63fb87b710da 0xad439882bf1445 0x14740c68189041a))) (q (q (w 0x11e2398c4f10fc2 0x21b626784cb05ea 0x14bc1c188ff0c61 0x89428b814d015e) (w 0x20d435181690456 0x1ad435e85f30b7e 0x6c38c85590d82 0x9a43b4813f0832)) (q (w 0x62453d827f0afe 0xd1c1a1833d09a2 0x1d3c3cd84cb0982 0x21b43fd84ef023e) (w 0x1fcc0ed87f70e62 0x147627887e10a3a 0x1a9a318c4b30579 0x18c420f445188a2)))) (q (q (q (w 0x15fc1f98347067a 0x13c43fd84d10996 0x218a278c7e10a3a 0x1c843b4451d8296) (w 0x118c2ac80030d82 0x1f52318c4f10e9e 0xd1c0cb863107ce 0x60a318c33d0686)) (q (w 0x238c11282970346 0x1a0440d88a90422 0x17b440684690bd6 0x1d3c0c1c45d024e) (w 0x76c093879d09e2 0x29da2f6c74f09e2 0xd1c0cb846307d2 0x1da2353c33d0686))) (q (q (w 0x13c43a786a70bda 0x29ea2f6c6310fee 0x18c60c687fb1406 0x19fc124858b1301) (w 0x5b42f5881b0d02 0x18c2353c14b00b6 0xfb43ea47218c8e 0x162c12447318f6e)) (q (w 0x52c1a9851c8f3b 0x1b0435a86170d02 0x1fdc2f6874f0aba 0x5a21a9c4f10e42) (w 0x1da4093814b0306 0x13c40ed83530bdb 0x222411343538e9e 0x1b0435a85bf106a))))) (q (q (q (q (w 0x280c3b480b30ab2 0x634268858104d2 0x2a12278c7fb0996 0x167c2c28719080a) (w 0x132c26884f10586 0xd1c1a182051156 0x1fcc3fd84ef067a 0x16ea278c353040e)) (q (w 0x76c2cf8719070e 0xd1c1a182051156 0x81c3f984ef067a 0x11447f45bb86a6) (w 0x1214241863f0e43 0x1c403783fb0702 0x3cc28b8533042a 0x1a04351822701ee))) (q (q (w 0x1ad435e85bf0bba 0x1da405985590d82 0x15fc1348a03080a 0x13040c684d10b02) (w 0x16ec3fd879b0996 0x81445581db09e2 0x13bc19e83470686 0xd4c10387f30ff6)) (q (w 0xcf41f9882c80df 0x1664038c57f068e 0x13443fd806f0fee 0x49c46b406f8996) (w 0x5cc1f987d481e7 0x1fac26784cd094e 0x21406640f780de 0xd0c0c6815b040a)))) (q (q (q (w 0x1340814353856a 0x1bf408383530096 0xc0c24943818846 0x13c6216867e87f7) (w 0x123c0a285530f8e 0x16ee26784cd0926 0xf6c4e8842d0e61 0x155c35a88190e63)) (q (w 0x133c1818a1b0f8e 0x1fdc03787eb099a 0xe043ea482d81ee 0x185c2dd867f1252) (w 0x1f1c2ae86c10d6a 0x124c24781450aa6 0x1bc3f584cf105a 0x3dc3fb84cd056a))) (q (q (w 0x12c08381028703 0x56c37e8423009a 0x5140ba89290cfe 0x5b22ddc2b5031a) (w 0xb3c126874f00b6 0x3c03c82611156 0x9861a38343067a 0x15402c835114b9)) (q (w 0x1fcc0b685150a2e 0x214102820b0e9e 0x162c108876904c2 0x76c4228249048e) (w 0x1e6c2608343031a 0x1a8c36085f30c2e 0x3dc3fb855d0d7a 0x10fc37e84370876)))))) (q (q (q (q (q (w 0x2d44f54261856a 0x127c1f6819b0f6e 0xd1c1a1833d00b2 0x1adc43087eb0982) (w 0x8f415f823a905b 0xa5c08642bf8a7e 0x20cc09381210156 0x9415f87690422)) (q (w 0x5bc06a811f014e 0x5240a38405105a 0x814045874f08b2 0x185c3cd84c103b6) (w 0x157436085f30baa 0x41c07b87f700de 0x3c07240258dfa 0x40c1308025010a))) (q (q (w 0x10fc37e810701fe 0x6440c684230876 0xe0415a8343068e 0x20241f687b6801f) (w 0x1fdc2ae86b51032 0x28c072408b81ee 0x108c0c880250202 0x1bf4083800f0876)) (q (w 0xd1c1c0808b087e 0x1294106400f856a 0x960c681890956 0x20b428a85b30e05) (w 0x5a42c58055003e 0x1fcc422824902da 0x814105800f0e9e 0x1264045843b004a)))) (q (q (q (w 0x1e6c26781db0b76 0x1b042f986170d6a 0x1fac2ae86bd0d46 0x1fdc1c084cd00de) (w 0xd0c1a38a8101ee 0xc3b4400f867a 0x66c21188ed10c6 0x1b94082849f0206)) (q (w 0x5b4026804b00b6 0x24a43a7815b0dfa 0x6340ed814502ea 0xad41a38343067a) (w 0x3dc3fb806f0fd6 0x1362d989c4804b 0x66c1d688cb01f2 0x25bc022874f0fe6))) (q (q (w 0x12ac252849f0cfe 0x154c3e3842d0e62 0x3c38c80250932 0x185c3cd84cf03b6) (w 0x20d440c86c10be6 0x1bc3f5855d0d6a 0x3dc3fb8381099a 0xc7c19e8343068e)) (q (w 0x12ac3f5400f8702 0x22ec001402580de 0x167c2c28719080a 0xd1c1a1833d09a2) (w 0x91a045c7fb0996 0xc5424c810d828a 0x22c3db80c30c32 0x8dc29f820f0142))))) (q (q (q (q (w 0x49c3b4823f014e 0x185c26784cd023e 0xd1c0cd855f0d82 0x1262050c343067a) (w 0x50418a82370a7e 0x62406080c30c32 0x29fa0bac4cf099a 0x13340ba82390a7e)) (q (w 0x1c520bac49f099e 0x5d43b481918166 0xd1c24f819b0e9e 0x22a0bac343067a) (w 0x1edc4028769016a 0x284490814502ea 0xb1416181db093e 0x1fac2af86c10b7e))) (q (q (w 0x1d3c07b87f700de 0x1fea012c025001e 0xf6c21687d50b3e 0xc0c2ac86b51032) (w 0x286c3e3800f0926 0x1fac26684cf004a 0x22e07b87f700de 0x8dc49081270ed1)) (q (w 0x6240ed819b0282 0xd0c1a380f70fee 0x3c16282c3067a 0x56c003853f028a) (w 0x2863a7808b031a 0x4fc1748a2b0471 0x29f423a84730f6e 0x14fc0ad80070142)))) (q (q (q (w 0xb0c265818d0312 0x3dc3fb800f058a 0x133c0128a1b0f8e 0x22c03787eb099a) (w 0x284248815a8143 0x1fac012818d0116 0x108c1a9408b80de 0xb240a281570cfe)) (q (w 0x22c40c88790dfa 0x286c3e3800f106a 0x1fac26684cf004a 0x108c06640a180de) (w 0xc0c18a83db010a 0x21e437e80a10926 0xb240c68819106a 0x3c15a808b040a))) (q (q (w 0x133c0128a1b0f8e 0xd0c03787eb099a 0x3e07b87f71306 0x9623a803908e5) (w 0x1eda01cc5890bf9 0x76c43f406f877a 0x18441dd40858f02 0x1e6c26084310892)) (q (w 0x28621685de8117 0x3362168a1107b5 0x3de26584d10afd 0xf620a0c87f0fed) (w 0x1b0430b81759372 0x2120c4c6b51032 0x10144754085801e 0x67c0d184688337))))))) (q (q (q (q (q (w 0x2141f987f684c3 0xafe1f587c6856b 0x3c3c081db0142 0x2143fb82b50faa) (w 0x21629f8236801f 0xa3c36086170491 0xb0e2af82b58296 0x1fea164c8771065)) (q (w 0x1c626584d100e2 0x1c4c2c9433d8c8e 0x10b41478a111062 0x5cc3f584ef0687) (w 0x16543f984cf099a 0x165c3ea833d0f02 0x16e2038c2bf00e2 0x284406688310902))) (q (q (w 0xafe1478343085a 0x8aa038c0710ff5 0x258c0384347823e 0x1c425f874e86a7) (w 0xcf41a187808703 0x129c3f5835309de 0x17b2248c7c700e2 0x12441e887e10006)) (q (w 0xcf43c0838103de 0x129c3f584b306a6 0x1354448449180e2 0x1a043cc45b989ae) (w 0x29ec13482b30c36 0x1e041a981ef0b2e 0xe0424887d5067a 0x1c425387eb0ff6)))) (q (q (q (w 0x2704002433d8fc2 0x1c4259833c86a7 0xcf6418871280e3 0x1cb21c0c1270449) (w 0x124603887f704d2 0xe843a7890d0dc9 0x13342928521097a 0x1b042ea800f0996)) (q (w 0x1c43fb85bb8aae 0xd409f45df8fe6 0x17b61348226806b 0x14722fec42d07b5) (w 0x16743fd451d885a 0x177e3f987810bbe 0x48e09181e302dd 0x186609380bb0455))) (q (q (w 0x191e09482ed08d5 0x1c0e0a683071309 0x36a389c43b066d 0x23ac22980d700b6) (w 0x17543cd84c1085a 0x1f8422e836d0d82 0x19c435a8681095e 0x12943f5855f0d7e)) (q (w 0x132c266800f0a46 0x36e03887f70fe6 0x1c5636085d51485 0x36c00189a50ed1) (w 0x132c2668523095e 0x1b04312874f001e 0x166c3ea85df0abe 0x1c43fb87f30ff6))))) (q (q (q (q (w 0x8c1ad89f681b7 0x2240b680d90086 0x10c40f6805b010e 0x115422986e507ee) (w 0x19c406d837d0742 0x1afc2ea85f30b8e 0x1e6c260855f0d82 0x166c3ea85df0e9e)) (q (w 0x1c43fb87f30ff6 0x1c43fb87f30b76 0x13044fb80d28047 0x10e21883f70f36) (w 0x1edc15e89f50fc1 0x10c206835506b2 0x1fac4f7805700a6 0x1b9421687c71436))) (q (q (w 0xdf41d0882908a6 0x132c26684bd0a46 0x1b042ea800f099e 0x1afc33886b7101a) (w 0x10e03887f70abe 0x1f52029c0a91385 0x1fcc3fd859b0086 0x10c25e85208087)) (q (w 0x132c26687f30046 0x1c40a04023801e 0x10e011874f03de 0x15fc202841900dd) (w 0x29ec24885350166 0x13442cf86310ed2 0x154c19a40578996 0x1e0402b87fa80df)))) (q (q (q (w 0x157c35b88610086 0x10e03887f70faa 0x236a02bc5fb132d 0x15a41dd83bd0172) (w 0xdfc285858d0a5a 0x1e6c260844b0706 0x24c43fb40878046 0x18643b440db80e2)) (q (w 0x118c06d842d0006 0x1fdc2af86c10b7e 0x2a2c3fb414180e2 0xfc0b442bd80e2) (w 0x236c0d0808b02de 0x10c415e838309b6 0x26cc4f28141104a 0x17cc2ea879b0982))) (q (q (w 0x19c435b88610d82 0x1fdc011855f0d7e 0x1c543b4408b80e2 0x118c06d842d0006) (w 0x50603887f70abe 0x10c426d8383110d 0x16142028087084e 0x22c13481a30282)) (q (w 0x21843cd84cb09a2 0x19c435a88350d6e 0x157c35e86a30d7e 0x1c43fb87fb0046) (w 0x10f 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1026920227353051177),(2,1823994134176776196),(6,1053962173398220933),(7,1925297),(9,1053962173398220935),(11,1053962173398220947),(12,657604719426961424),(17,1925232),(18,71335183677961894102401192),(21,62871669684270893737582734),(23,8560118009301034123397),(24,210560839303228),(26,810742502202318997),(27,9445872508951535780027),(28,15385025962469554118706),(33,15771959392),(36,9076843046387410083975),(38,30830486412040401280090116),(39,9076870068535266394247),(41,991251),(43,2292174757820739162940200808988716),(46,19948751844240868136501252),(55,130857387729111),(56,2040043),(58,74961444515344891086233720),(61,4746623651983288989274405549965447),(66,1112492474403037348),(67,8670460660334891237417),(70,7047444454062500708488),(78,15827675737901775355923),(80,53332152950832),(82,14161494171),(100,9150553421901131186296),(101,74357129229057803179778183),(102,53332152991809),(103,633901773785923822537653264552),(109,129199126593621),(112,75564874335441879278280851),(120,10478165009568131923988),(121,1387164214594281513),(123,140754468823260),(124,1333121018260430853),(125,5132046387553528776555256953954449),(134,20805115954),(135,1031445275242807444),(136,1337628469735735332),(137,1153060607592603709),(138,1044961022799569060),(145,10920927390935567114248),(151,10773348923201055662084),(159,810742502202318980),(161,1026919682631049348),(169,10847144907794660253702),(173,95668787273862),(174,126455515504774),(179,1117010913141727325),(185,9187550532977523703905),(186,1540401502702059582),(193,1337625720956297257),(196,207263780880446),(199,8412562077158187901096),(200,66527231909929),(203,981902380337037398),(205,193528878342231),(212,9445800424966601416864),(220,7261835529744121292993717613133828),(222,13209264929288661360678),(224,170427658133519),(225,21475369008),(227,128452426897000134244352014),(236,63472786966907651102848931733105393708),(242,292768063391170577),(244,1441187618913361937),(250,1031430430090764457),(257,8892384591956164354210),(260,77380144857964063808102545),(280,71335183677961894706487477),(293,210027525054511),(300,210013029646395),(304,1603336999258267693),(305,1108009767241474203),(306,633896029395834130855070261393),(315,169328347856932),(317,9335106447525834768546),(326,436900847075991583),(346,207264854581289),(351,549495785898303553),(353,66527366225961),(355,1441214007528095785),(356,35738289143861),(357,4746561749540568281227065086435473),(363,80273342496835),(367,124836643967869845626306610),(368,887298196832829572),(369,896305396087570564),(370,950348591616016516),(371,124804368744580),(375,1459212463857246212),(376,30225949706249592599789572),(384,1026937276964839556),(388,1468220762757849094),(389,1468229558850871302),(390,1265534037829910536),(396,74357461301979076927676551),(398,210014908588079),(405,210014103388219),(406,348491185552477204878943435650418651660450),(407,35738289143828),(408,2302073),(409,1788082989398769705),(410,1108016365720871127),(411,15053020595190753755202),(413,923326993851793540),(414,1725066680080195646),(415,932334193106534532),(417,60479649800257),(418,986377388634980484),(419,1387199398966370324),(420,119860593524899),(423,193520556818509),(425,14943123743887035875332),(437,1697924137312157775),(438,13209454080476299665487),(441,7674638256168252850309),(448,11363649245956354228265),(450,115465403821309382422569039),(471,11363649242107861958661),(475,1468220762757849127),(476,210013029670971),(486,66801010733996155004666020),(490,27716370470),(494,188022797295683),(497,67),(508,1531276106215890964),(509,1071984270166507591),(510,126941712488478997090025498),(511,8634058124478226407589),(512,14942340134597927993410),(513,119687567288493311217205314),(515,1585320401255964703),(532,633901773896658352168154661036),(537,1585320400517718047),(540,122407650373614628820762655),(542,1080990366486618164),(545,9150589481488032718968),(550,14610298741271156064322),(552,1661881595122647120),(559,9335174030110769250488),(568,633901773121805020831254225044),(580,53332622876734),(581,1531277205727518788),(582,3407892),(584,129205300273202),(585,1071984270166769830),(587,76473745654667421699965096),(611,5192923331761277002917761473871892),(620,901327947130237140924564340777),(621,32946918338680239438708780),(623,8892375604550803300525),(628,1080994217999302828),(629,1135039063399170220),(632,227055661408294),(634,210027525423135),(636,13503521126143398363182),(641,131957436235982),(642,131957436039342),(643,131407076245678),(653,2433032),(654,544992186270933033),(667,1927607717301207090),(688,27716730945),(694,53332153114644),(698,26391030841352),(721,141303955062848),(724,1751936540138848260),(725,186923486978116),(726,14905446628855839596585),(727,9335097462319832473764),(728,14352044320389790793794),(729,1842008532686258180),(730,2891784),(731,20804182054),(732,2292182188181463838263381710028846),(734,210562785665109),(735,3547445),(736,436900846740570182),(737,6308946005),(738,3481873),(739,3547409),(740,14499618272979467206722),(743,3449113),(745,3514649),(746,3547417),(748,3318043),(749,3416349),(750,3547421),(752,421967749281312230811522458248172875595780),(753,1157562007659872340),(754,3350821),(755,3252519),(758,1387212592636117012),(759,2892073),(760,3481897),(761,3547433),(762,14942340130748496445506),(763,1783483730447679532),(764,1819512527466643500),(765,1842030525603495980),(766,188022998622278),(767,277330608654923736974124138512),(768,1720568579890094159),(770,2531609),(773,103366442524835),(774,963862685744357416),(776,262468981064678267941168398340),(779,3547447),(786,3547457),(787,9187343287670272426004),(788,68915560935102388437680260),(789,436900846270316552),(790,3252549),(791,195720251220004),(792,140753260519605),(794,3252551),(795,3318087),(797,16711680064),(798,3318097),(799,14610298737421724516418),(800,80273342496875),(801,756685010740740136),(802,51509735027119074660946957828498800644),(803,13134536697925339521029),(804,35738289143858),(805,1026900988382969956),(806,7859209291242790887558),(808,50583239688212),(810,3514709),(812,210013029539887),(814,12987016795678822875185),(816,3514711),(818,954843394345042004),(819,981897982156210240),(822,1589821251701587988),(824,3514721),(825,138548264091780),(827,1080944183911415920),(829,841870561897736548819600580690),(830,3481957),(831,227055460081702),(832,3383655),(834,3449191),(835,197368646131797),(837,1612420065151172646),(839,963850593599782998),(840,2531348),(841,33853944681723146380099628),(842,9298118379386046660742),(845,1540401502702059558),(846,4501514520122959978537),(848,34156213174254881468710950),(849,3481969),(850,1035908187637710950),(851,3800484190578509422609),(852,3579091739247865643028),(853,1860053722890649650),(854,1008886589873487968),(855,810728206269186100),(856,107605761626495690282967060),(857,66524816048176),(860,3449209),(861,9335106449725394895010),(865,15385039458423552778281),(866,51177427936563469212387987540404125700),(867,51177427936563469212387987541813526534),(868,8560320698775009263749),(869,210013231210558),(874,1387144422915080212),(875,1117012568181407864),(877,77380144848956866029813934),(881,436900847076155474),(885,1616859344019447902),(886,711649014467035166),(889,8892199939422498898056),(893,846777897163571333),(897,13208332683068834127879),(899,1116968032187777040),(901,9150242661430939549736),(902,107605761626495690752827428),(903,3099395315889445421062),(904,23018848306),(905,123314344738327250707513410),(906,25300738101),(908,1008926177124515936),(910,4464575992129231691817),(912,14647034586385428398084),(914,30528992813381748808515604),(915,77380587633869427754893516),(916,9445818456959444811936),(917,20804182047),(919,51682885672980),(921,13209264933140576059430),(923,9445872508950931742893),(928,8449437547607555735699),(941,66524816064572),(953,66524815990832),(965,170427658084359),(967,51682885673022),(969,193528878342238),(971,990909030103941189),(972,1612350795918647337),(974,170431752167462),(975,42540427894171886084087061399695802528),(976,141294760910912),(977,1747442840008957956),(979,1116972980930379896),(981,414377899525832712),(1025,12618036870511105556559),(1026,169330495365156),(1027,2892057),(1028,188022797295701),(1029,210013029818430),(1030,3416421),(1031,1607847196761096240),(1032,154487692648518),(1033,1540284404713701407),(1034,1387155418836803634),(1035,169330495422517),(1036,3383639),(1037,3383607),(1038,911232080909486138256526188585),(1039,4161159188),(1040,4161183764),(1041,5704761397),(1043,1720442135448969278),(1044,66526963794000),(1045,154487692648530),(1047,23019110462),(1048,188022797295667),(1049,20804255797),(1050,3383679),(1051,169337474687026),(1052,194071185047614),(1053,1157564209166024768),(1054,66498779337645340180627590),(1055,8633945526239057166495),(1056,136901277941812),(1057,98964100251700),(1059,105561170018368),(1060,66526762426430),(1061,66526963810396),(1062,2891897),(1063,423388948346871828),(1064,9150310206077084893214),(1065,35738154827784),(1066,226505905635415),(1067,549499634189058140),(1068,495449291633590334),(1069,1585329197751640141),(1070,1544791303614152742),(1071,2548021),(1072,3416405),(1073,66526762426406),(1074,9076843046387410722982),(1075,176478126571600),(1076,1720563081526624343),(1077,66524010545172),(1079,210014908956737),(1080,3137857),(1081,66524816064560),(1082,495447640419844144),(1084,210029672849439),(1085,1112492474403037332),(1086,8633945523490613698722),(1088,77380144655277889508679840),(1089,959375034069352613),(1090,1008885487810977801),(1093,9445872508951536042172),(1094,1153060608666992819),(1095,66526963810384),(1096,262470492037476332793191841836),(1097,959370087072440467),(1098,968383332164452484),(1099,9445872513898734166197),(1100,3088693),(1101,623994324093810174514053849224),(1102,136353871233108),(1103,633901773306272447823716139170),(1104,8120885279),(1105,193520556761168),(1106,1720437186975481918),(1107,633901773785977887723682726069),(1108,3416373),(1110,32644723813297375276466196),(1111,30528992889958886600376340),(1112,9445854497302006636713),(1113,72846340790327503502999688),(1114,1044936279962443912),(1115,1153060607593250925),(1116,414379000178401300),(1118,210013029646387),(1119,15384967400829514850324),(1120,1720563080452825150),(1121,227055460081726),(1122,25636462686),(1123,8120705084),(1124,1157562007794753622),(1125,1720437186371412047),(1126,35738154844198),(1127,1044961022799683748),(1128,1540284404713799750),(1129,267425577478563625112409767956),(1130,1387154318989631508),(1131,169328817643556),(1132,3449129),(1133,262473514794756239832709087236),(1134,4464598510128509394985),(1135,9335097462319832735940),(1136,7464206541841843005539712053641282),(1137,1396172513494868009),(1138,484580867991042345405566264820243863289892),(1139,549492487162134590),(1140,423386199231971366),(1143,1531277205324841013),(1144,13134568224770857803817),(1145,436900846606368821),(1146,9445872513900143747292),(1147,2547732),(1148,5839167558),(1149,1585329197751713809),(1150,1153058409375654072),(1151,1787965337157812228),(1152,169337474949173),(1153,9445602263833815408807),(1154,1531274456545517588),(1155,5704785973),(1156,9445602263833211363488),(1157,175929444278313),(1158,18790817809),(1159,117658348167263),(1160,436900847076171858),(1161,4169459609949858037808),(1162,66528037314601),(1163,188024743510103),(1164,229254349103186),(1165,990912328840544404),(1166,1387155418031472676),(1167,5704687647),(1169,1603411766250586180),(1170,4161060872),(1171,633901773084911518939671339176),(1173,35738154827796),(1174,2293845),(1175,9150242665829321703544),(1177,47834460635156),(1178,391858252256002086),(1179,46734747664404),(1180,50583239802900),(1181,1116972981668618360),(1182,3375124),(1183,553996086789505111),(1184,9445818464106941358256),(1185,35738289045524),(1186,2293909),(1187,1860047126156468294),(1188,1153058409979633848),(1189,9445872477612233072813),(1190,23018504200),(1191,1720442135448969310),(1192,210014103625815),(1193,1121523316177813670),(1194,74959341208183481526050880),(1195,869298644079460514),(1196,1062977070912282788),(1197,633896029395852146902847185041),(1198,1612350795918647366),(1199,1657386792527913008),(1200,1612356293946564678),(1202,1153060609606516845),(1203,3481959),(1204,9445854497302611009720),(1205,8633945523490613641361),(1206,53332622893141),(1207,66526762426450),(1208,881479806750528373025441333284),(1209,9445872513900143747260),(1210,1080990368634101844),(1211,1022420481855627428),(1212,1022418282630906004),(1213,130303671771268),(1214,1117019159478476839),(1215,8449437547608159715461),(1216,1612349146651205670),(1217,3375225),(1219,9150454357554480742416),(1220,8781650092015765151889),(1221,14228299911),(1222,1130533264211607716),(1223,77380587570812985120686244),(1224,125355601207437),(1225,1121526065091354820),(1226,193520556802079),(1227,123314603042287727034376258),(1228,9335174032860353700024),(1229,991285),(1230,13577312605488041033805),(1231,1720563081526566943),(1232,18790547461),(1233,1612349146651205673),(1235,23623114843),(1236,1657421977235603564),(1237,1121527164602982497),(1238,33853944744784538091667500),(1239,210562987049052),(1240,53332421550142),(1241,193520556793941),(1242,20804255763),(1243,1153058409308528824),(1245,210014841978942),(1246,1153060607593251003),(1247,123323420617485105863729218),(1248,18790817799),(1249,991252),(1251,1603340847884836900),(1252,210014103674911),(1253,136353737015382),(1254,436900847076204631),(1255,262472003526792244406432153644),(1257,9445872513898733576257),(1258,1387155418501308469),(1259,3088695),(1260,2547833),(1261,8120680498),(1262,1220729),(1263,20804149295),(1264,1603372184301772868),(1265,1022438075987951764),(1266,153937332477957),(1267,169328817643540),(1268,544994935452770340),(1270,8120336392),(1272,991240),(1273,1459212464192790532),(1275,262470492037476332790708486148),(1276,20804280370),(1277,77380587498732848476881044),(1278,77380587498735597255950484),(1279,32988906012692),(1280,216195324518236168),(1281,106115557138606),(1282,118210385576000),(1283,4026966066),(1284,532533),(1285,1400676115538296870),(1286,6510256196),(1287,2293813),(1288,188572754436161),(1289,9335178538107838931125),(1290,193520556761173),(1291,25692699239116721896177684),(1292,9076870068535266394319),(1294,32039854985043497655459884),(1295,9187347846801680384148),(1296,609139043437913678975786860679),(1298,188022998622275),(1299,8255381566),(1300,77380144848956864553558185),(1302,1122425),(1303,9335178524913699397813),(1304,20804280373),(1305,1135039063399170237),(1306,9445854497302006735029),(1307,77380144848956864620781744),(1308,3547285),(1309,1585320401323089951),(1310,9335137994716412084412),(1311,9335174032860353724600),(1312,9335174032860353716408),(1313,18791178293),(1314,1540401503171960870),(1315,981901280825409620),(1316,131957436039345),(1317,8449455565305607004329),(1318,252559716987521837668862312452),(1319,262463237744553761983627837444),(1320,71335183677961894706446504),(1321,8412679160296561352741),(1322,6789194545579406041221),(1323,6510272597),(1324,991317),(1325,153934379515921),(1326,262470492037476332790507159556),(1327,1914090321685004326),(1328,950360688592978068),(1329,8120582182),(1330,14906410421716555104297),(1331,5192923331761425220963724221186220),(1332,207265324654630),(1333,9335097462319832539309),(1334,77380587593332633129058480),(1335,77380587570810235804811452),(1336,11363649242107862130708),(1337,8117526774614708363397),(1345,262474119257666047147430658054),(1347,1153058410315161784)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2675589,get4 s2675589 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2675589 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcac3b4825b13a9 0x10c421688910006 0x22e3cd84c1084e 0x1c43fb888f0085) (w 0x118c26a808a8283 0x1ad441a86c10b7e 0x1c43fb80230abe 0x17dc0a488fe8117)) (q (w 0x23841ac88288343 0x50421384310116 0x77c0f3850d0a22 0x1af4351879b010e) (w 0x8c3a780430abe 0x1da2043c0710fee 0x169c501852f0922 0x142c07b85850b1a))) (q (q (w 0x13442278453080a 0x8c28484cb031a 0x22e3fd8071088e 0x1f1a0a0c3e50f6d) (w 0xd6e21682bd87ca 0x20d435f86710116 0x1c43fb855f0d6a 0x21e02180870f6e)) (q (w 0x22e00188dd0ed1 0x1f1c2a983350fc2 0x257c3f580db085a 0x157c35e86a3099a) (w 0xcd603887f70046 0x16342b4856b1121 0x13041c1837f0a1e 0x1ad441a84530f36)))) (q (q (q (w 0x1fdc2af86bf0ce2 0xcd40f381df00e2 0x118c04544cf8046 0x1faa045c0710fee) (w 0x133428984ef00de 0x8c2af86bd0d46 0xcaa286c0710fee 0x14462878891052e)) (q (w 0x22c3f0850d0706 0x109c218842d0f8e 0xcd40ef81e7099e 0x1ad441a879b0982) (w 0x1c43fb80230abe 0x1a7409085fa8117 0x14bc10989970456 0x1da424889a70166))) (q (q (w 0x16142d382691406 0x113c229840501ee 0x132c260818d09a2 0x16fc22385090f36) (w 0x157c35f86710d82 0x1fec03887f70046 0x21c04587b706b6 0x3da021c74f0086)) (q (w 0x41c16840878832 0xa7c40b86fd04d2 0x156c36085bf0117 0x18c404387690f6e) (w 0xa1414787810b3e 0x1fec03887f7001e 0x1c443987f681ef 0x10141348586831b))))) (q (q (q (q (w 0x202c45e83bd044e 0x1ad42df8861106a 0x2ec2ad86c10d6e 0x18c404387690f6e) (w 0x3dc0c687810b3e 0x1f5403887f70996 0x289c2c840f78ff6 0x6362ad86b5106a)) (q (w 0xcd614780710fee 0x1edc00782850115 0x2242007c59f010e 0x89c27983550332) (w 0xefc1de85690ad6 0x202c2c888bd0b26 0x218441a8659001e 0x1b0435b86b50b7e))) (q (q (w 0x1da43db80bb0ab6 0x1e042cf8631010e 0x1e6c26080f7066a 0x1f5401180710fee) (w 0x12ac249400f8ff6 0x8c266894f0fd6 0xc0c29681450086 0x20d433f83db07ae)) (q (w 0x1fdc2ad86b51032 0x36c007402380e2 0x3e01187c70282 0x8e0388a590fed) (w 0x167c13488c70f01 0x1edc20c80870b0a 0x1fdc26584d10046 0x10e3ea87fb00e2)))) (q (q (q (w 0x1a6a007c42d001d 0x10a038c041007e 0x8c3db82bd001e 0x8e1cf8458801f) (w 0x10e14882890bf1 0x21e11581210d8d 0x1212045c1450491 0x13bc4a780db8a56)) (q (w 0x5064df845281ef 0x5b215ec05501a9 0xcd61858041008a 0xd6e35982730085) (w 0x109e2d9830707b1 0x5ba1adc35b10e5 0x1140b5449180b6 0xbc2260c05507b2))) (q (q (w 0x76c16844cb85b2 0x133e147858e899b 0x3541b7802111b5 0xd5440483f907b2) (w 0xfe61d283bd077e 0x13464dd84810491 0x14361b7804d051e 0x8aa1adc5ad06b5)) (q (w 0x14a2291c26f0256 0x177e26e85bb895e 0x186613f859f05a9 0x161c4fd84d313c1) (w 0x484137822a8c63 0x1a6e14b825884df 0x49c10881210bc1 0x15ac12d85908bc3)))))) (q (q (q (q (q (w 0x1374257847a84b7 0xefc1aa82f08d3b 0xd1c4c742f1877a 0xd1e26e888b04d2) (w 0x1b962cd859d0ef1 0x1aaa217c42f0e01 0x9d411542238446 0x162416f46fd8242)) (q (w 0xb7e12382450296 0x1aaa396c54108e5 0x126c23947318b12 0x86439889b48e9f) (w 0x1da607682ae8e63 0x64a3a7c4610e9d 0x3c03d4193801e 0x1e06007883e80f7))) (q (q (w 0x1aea3cdc00f12b5 0x3c13d46bb801e 0x36007800c84f7 0x227a3cfc00f0f3d) (w 0x3c4b547b7801e 0x4e00780128f8f 0x3ea00bc00f002d 0x3c19640fb801e)) (q (w 0x9960078264865b 0xb2a101c00f0405 0x3c43e42cb801e 0x3e00783fe8fab) (w 0x1462120c2410d55 0x182c3cf43ff83de 0x1e7e00b86728d57 0x12f43f0c4ed0a4d)))) (q (q (q (w 0x1a8c28a47eb873a 0x7d42b88a668fe7 0x7dc4a587d50f6e 0x1fde13f86191102) (w 0x1e7a3fdc04107b1 0x1d823cfc00d0026 0x45c11d48258176 0x1174235411b8236)) (q (w 0x20fe05d8762905b 0xc9a097c1eb025d 0xbb452e484586ba 0x1fde2cf87f690db) (w 0x21de20284d311a5 0x7d425b87d50301 0x15c40c9487d826e 0x17a431b830a90ff))) (q (q (w 0x2e42d945e982a6 0xc7415640ad815a 0x220626e872c863b 0x244a443c8f50962) (w 0x103c3364889870e 0x1b4407b466d942a 0x223e32f866112ce 0x12a447e489f9012)) (q (w 0x22ee1d289369157 0x92242ec85d07b1 0x206c14789b50e42 0xdbc17685cb0c7e) (w 0x23e42e188bb01a6 0xf8c209840b016a 0x170e05a89388817 0x2442390c3a50816))))) (q (q (q (q (w 0x284440448bd885a 0x2d419748d3885a 0x16f42c848dd84d2 0x28bc2b3829f087e) (w 0x16f420288b88b7b 0x1f643fb8851016a 0x1b9a2dec7850e6a 0x295c2de48b9812a)) (q (w 0x296439085bd9002 0x174c33083f891d7 0x23b6307861510c2 0x8da490c4ef12c1) (w 0xa3c46e8245041e 0x64a494c0b511da 0x31c2738a55039e 0xb342a2821d0b02))) (q (q (w 0x167c3ea823f046e 0x24a43c2827f03ea 0x4dc39a83e3076a 0x7d652c88010fca) (w 0x29640fa8a570fb1 0x16be2d7819283eb 0x16ba0fac8eb03e9 0x72413d8a4b12ee)) (q (w 0xcba0bec17d0302 0x7e40bf45af851e 0x4dc45a817c83f3 0x23ae0e6849282fb) (w 0x16ca494c0b51175 0xc1c19b881b0e62 0x24e41fb843b0b96 0xe9439780d31266)))) (q (q (q (w 0xfcc0fa493185da 0x86c0988192926f 0x1f6a4adc239047e 0x258e49b896194ae) (w 0x10ac1bf83050b81 0x10402289248b83 0x25ae47c84131506 0x22b617583591159)) (q (w 0x117445689311251 0x1f3c14783a512d6 0x1e3c21d84371272 0x15b41f183a5051e) (w 0x29c43b48ad816a 0x11742c08a13023e 0x1f4429c808510f6 0x1de4455856504fe))) (q (q (w 0x159241dc7cf1076 0x21de2cc8a130a72 0x258c4568a571075 0x7d425f83a5126e) (w 0x9fc2d787789077 0x1d0411b80a704d2 0x1d0609b86ad043a 0xfcc3a0840f1179)) (q (w 0x258c0be806300ce 0x7d41d284bf1076 0x7d41f9876c83eb 0x295c3b0474194b2) (w 0x1e120fac1f50e82 0x29643f2824d0816 0xe942e181f504a2 0x1d0602282488817))))))) (q (q (q (q (q (q (w 0x8f441dc0a70e5d 0x91410782af04d2 0x202433186170c4a 0x22f60f082b0915b) (w 0x28f431185fb0ffa 0xcdc2e9826b04e6 0x34c19788dd06de 0x2d41fb88f90826)) (q (w 0x101452c88010fb2 0x4dc1d288ad0b86 0x1e1420588d3051e 0x7d41f1824d04a2) (w 0xfcc3b0440b94b2 0x2964205876d115b 0x114240804c91bb 0x206441a83d90b1e))) (q (q (w 0x1d5c46988dc9263 0x7d4205876d04a6 0x4dc04241f594b2 0x237620789388817) (w 0x160416784e70f01 0x10ec0208a82926f 0x196c06a880907b2 0xc724b1c3a50b9a)) (q (w 0x148c09686c50522 0x1b3432b85bf0456 0x4b61df88bf0c3a 0x1c4a18eca591001) (w 0xe944b18809084e 0x1b162768492884f 0xefc45782230c9d 0x1c4e48381f48447)))) (q (q (q (w 0x20642e9865507f1 0x205c1fcc6030c12 0x22fc2e680d4915f 0x7e52e8029003e) (w 0x15b245fc8a91029 0x26163ed896b817e 0x145a4d2ca1d0b1d 0xe1c22a49b983b6)) (q (w 0x2ec1d28938937f 0x27463028816938b 0x27560288303064d 0x213a457c0bb115d) (w 0x4ac44849e1885a 0x27ae1f9831c8257 0x2612479c3a511e5 0x29724c2c1f513d6))) (q (q (w 0x1b124f7c307060a 0x25ac3ec46c58606 0xbc401483be93eb 0x27ee45488610452) (w 0x252509c1f30561 0xbac4364a1580fe 0x1c46388880890db 0x1e142cf842d0fb1)) (q (w 0x2ec45f848c9437 0x14bc111812c891b 0x123410a886d0a66 0x4b60fa80bb074a) (w 0x173432d87fb01a9 0x9c4021832e8447 0x148c1df82eb0bea 0x4b411188a910c2))))) (q (q (q (q (w 0x286c05d87a5074a 0x261421b843b03ea 0x104c00f412d94b2 0x20542e1822b042a) (w 0xfe405d87a504e2 0x286c05d87a5074a 0x261421b843b03ea 0x24aa00fca59025a)) (q (w 0x9c42f2822b025e 0xefc1de8355066e 0x411183f910c2 0x10ec21b812d003e) (w 0xe943ec859b0ffa 0x286c05d87a502be 0x10b40fa8a59130a 0x7e05d872e8003))) (q (q (w 0x24d2000c00103ea 0x1eda096c151060e 0x10fc397412f83ee 0x170a111c6ff02a3) (w 0x1cb42bf448d880a 0x205a291c4e505e6 0x22a450e85c384ea 0x24e42e6835506de)) (q (w 0x290c45d89331046 0xe541c586d707ea 0x2ec3d283a508b2 0xd563ec81070846) (w 0xd541cac4051271 0x17e21aac0bb074a 0xa5414d88a90b86 0x104c41185cd0872)))) (q (q (q (w 0xd5437f89c5141e 0x2ec000872f0f4a 0x2964389878503ea 0x7d41d280bb0cda) (w 0xa5603481808003 0xa6e00087130b45 0x7d414d88f3085a 0x160c2df89008537)) (q (w 0x213c1eb84050cc6 0x24e21aac0bb074a 0x1cc421344398176 0x1174176881b1032) (w 0x22bc50b86031152 0x104c2c18269102e 0x2ec1d28439080a 0x14e421b83e30422))) (q (q (w 0x7d414d84bf0aca 0x1f42213c1f5003e 0x7d44b5842707e6 0x1de214dc29b1156) (w 0xa6c129896b07e6 0x1a040dc429b83ea 0x8a4392860305da 0x844093845d0306)) (q (w 0x109e09285e085db 0x1864167894b0f01 0x15c421487b68873 0xb443e381fb0402) (w 0x58c23287488403 0x218406a8805077e 0x198429b85d50b7e 0x23a42b386630cb6)))))) (q (q (q (q (q (w 0xe9410883551012 0xe843f043558176 0x12e436c84850416 0x23a42e58533121a) (w 0x197a214c14b0cfe 0x23a4404853314be 0xe943b2843d0296 0x258c17583be88cb)) (q (w 0x201430488a90caa 0x49c4024537824e 0x168e30788ed1152 0x14da2e1c0bb1066) (w 0x35229bc0bb074a 0x198c40285d502c6 0x84440483f911d2 0x20222f0c0bb074a))) (q (q (w 0x14dc3e745e5929a 0x186621b83e307e6 0x51408f811512a5 0x23b41fc8247100a) (w 0x118c1f180bb0422 0xb7c2e5411588c2 0x4840b185fb01aa 0xa5c14e8247100a)) (q (w 0x8442e188ed07f2 0x186216fc0bb074a 0x129c23e801f022a 0x4561f98746803f) (w 0xb7c2f0401f803e 0x2ec3e882ed05bf 0xbb429b43f987c6 0xfcc1fc45378176)))) (q (q (q (w 0x8aa00fc115003e 0x10fc2f243f984d2 0x12cc24689268bc3 0x1d84127827f146a) (w 0x7c1f98599074a 0x10a200fc29b14ae 0xe943b284650d0e 0x29c4274429885a)) (q (w 0x9fc44b8a1f080a 0x14fc29c85990852 0x25ac00f842d0a9e 0x9fc41d8a1e8853) (w 0x10b44b584290e76 0x10a600f853f0536 0xb7c1aa84370a6d 0x118c16f435587c6))) (q (q (w 0xa6c1f1859906aa 0xb7e214829b022a 0x1664127827f019d 0x16c18680d2819f) (w 0x10fc37c82650dc2 0x1014053811f109e 0x9fc44b8a1f046e 0x1f443b0814b049e)) (q (w 0x1c42186c5990e3e 0xc321aac43f053e 0x153c29f853907e6 0xc3616f8429003e) (w 0x29c49b81510ddd 0x225c50f80cf08ae 0x1c143a3824f04fe 0x10a416f830d0e76))))) (q (q (q (q (w 0xa6c00f85390a7e 0x19f4358401f8b32 0x33e32b86530b7e 0xa6e10885a3048d) (w 0x1ac2067c0cf0779 0x189a089c22b0226 0xc9a00fc01f016a 0xdfc4fb42df871e)) (q (w 0x114c42d89b300aa 0x198c2ea80b901ae 0x10b440488190cd2 0xa6e05d829a861b) (w 0x202433086d11189 0x1f4a214c01f085a 0x7e00f842907e6 0xc9a214c4fb0925))) (q (q (w 0x8a2180c0470602 0x138c3c04457884e 0x149a232c581059a 0xbcc537448d89f6) (w 0xbe409e84768a6f 0x3c1c685288b47 0x11cc2b7820305e6 0x1f540bf461988ea)) (q (w 0x150430c4627916a 0x186626e8973006e 0x27ec11380e70139 0x8441d280bf077a) (w 0x191c0dc409d90c2 0x184c40685f112ce 0x844093845d0c1e 0x191e36980f681cf)))) (q (q (q (w 0x3de340883501ed 0x25cc20285410cf5 0x1d4a329c4dd1116 0x88412b46558002) (w 0x19b600f865b82be 0x1b9c32b85d514b5 0x1bfc428810511de 0x19ee05d83a502a2)) (q (w 0x19ec16782850b85 0x7c33687a50fea 0x63fa80008cdb 0x19b4343c753003e) (w 0x10b43c7466d803e 0x108c20287288d63 0x1b9c02d85e51272 0x1bfc3ec885101f6))) (q (q (w 0xe94252815111ba 0x1bbe00f80b50e6a 0xbac388c1491505 0x17c41df83d902da) (w 0x172c2e888611032 0x35421d84370b9a 0x76c373805b0bca 0x1fd41d282d10402)) (q (w 0x5b623187350f4a 0x806397842d12a9 0x105420d80750129 0x16c3738023073e) (w 0x104c388407580a2 0x20641de824907b2 0x17342e588611036 0x10ec21b807501aa)))))))) (q (q (q (q (q (q (q (w 0x54437f872f0846 0xa1415c86b10fb2 0x2d4377820102da 0x1fb43d287f5074a) (w 0x24244754075803e 0x23c051892e81ab 0x83403f81030202 0x1dc187838b01aa)) (q (w 0xb4420a841b0dae 0x15bc1c586d68147 0x28c44b852308b2 0x54437f872f0846) (w 0x18640af856d0fb2 0x168c05a8a6b0e6a 0xbc2051c49f08c2 0x86402c80550c9e))) (q (q (w 0x10fc1aa85e11186 0x28c14287810dfe 0x118453580b50402 0x1e941d287e5093e) (w 0x1fb403a801f0e6a 0x1d600f866d0eda 0x28e00f82010d55 0x5b600f8201059d)) (q (w 0x29ac0b687810445 0x1cd4051849f08c2 0x1fb403a80b5003e 0x57c00f866d0eda) (w 0x93400f85bc80eb 0x19b43b680750ea6 0x57c12b4075803e 0x274406c40a384fe)))) (q (q (q (w 0x28c169898700b6 0x19ec0a886ff0f02 0x1cd413c828104d2 0x1d413f876d016a) (w 0x43a94075803e 0x25b2000c01f00ea 0x7c2cf87d91436 0xe941ca40018002)) (q (w 0x28e0a5829a80eb 0xb4420281fd0f6d 0x1ff405a8201109e 0x924242828509de) (w 0x197c299861712ce 0xe9440488e90cc6 0x5460a5801f0e6a 0x1a04124858b0909))) (q (q (w 0x5b632b864f0c2e 0x1b9c3fe81f10d4d 0xef420280230e52 0x52c1d2845d02da) (w 0x8e21687d90846 0x1a820b6c4af0c31 0xb440ed8075116e 0x92412382850a66)) (q (w 0x5b43fe84ef11da 0x214405a80230fca 0x52c0a8842d087e 0x7c39a87a50fea) (w 0x8e00f87f50caa 0x1fd432a814b113d 0x8c2ce87fd1436 0x177a011c01f0002))))) (q (q (q (q (w 0x28c3b64075873a 0x8c3fa87a504fe 0x7c343801f0002 0x1f5c0b687ce8003) (w 0x28e09782d08047 0x80a000ca590001 0xc3c214412f806e 0x80617988de82a3)) (q (w 0x1e12106c38d0919 0x7c000821994b2 0x7e12a88fc8003 0x13f427d83490325) (w 0x15042b7857102e6 0x1b8a111c4e109c6 0xe941118583080a 0x5cc27688568447))) (q (q (w 0x160420285410ace 0x5ce21682230b0e 0xef432b85bf0da9 0xc3c38c4223880a) (w 0x88c2c1832d0ade 0x161a12bc71f09c2 0x209409382570446 0x153c1f981730ec2)) (q (w 0x1db2111c001074a 0x88e0008223120e 0x1f3a12bc4e30325 0x88c3f283f302e6) (w 0xaa400f4173894a 0x8aa00fc4a50002 0x49c05d82238d22 0x7e134801f0eda)))) (q (q (q (w 0xfcc41f856d0f9d 0x7e0b9801f0fca 0x16542cd89f50ed9 0x13ec50c401f803e) (w 0xa6e0e4852082e7 0x39e14780e711c5 0x134c20280bf019d 0x33e2ca85810b06)) (q (w 0x238a12ac2550ac9 0x844147881510be 0x95429c80cf0fba 0x415483a50972) (w 0x22b2067c595003e 0x33e06782b994ae 0x181c269867d138d 0xb3e093822b098e))) (q (q (w 0xa6a178c4ff0a3d 0xa3c2e1429b83a6 0xd561f180010fd2 0xe941aa80bf059d) (w 0x1854454809c859f 0xa3c09688e30c1e 0x14e416787dd0422 0xe941f184b904aa)) (q (w 0x165400f80010552 0x27615c80cf04d2 0x1db43f280e70fd9 0x7e000801f013a) (w 0x11d419081a50a51 0x29444b9409d804a 0x165426e85390a76 0x27423940cf895a)))))) (q (q (q (q (q (w 0xa44155409d895a 0x25cc13486c703ba 0x1e443e9809d0a82 0x9bc2ca84dd07e6) (w 0x17542df896b057a 0xe941de86570c4a 0x7c0008497080a 0x10144f040e7816a)) (q (w 0x39c1f980b50ec2 0x200fc01f092e 0x4b63b680e7920e 0x514362401f803e) (w 0x1d1c4b5873a834b 0x7e00f875307e6 0x23a12ac49b12b1 0x203c4e3426f871e))) (q (q (w 0xae62e68a5a8557 0x892167c4ef0fe5 0xc342b64355884e 0x22b43b587590ece) (w 0x7e073873b003e 0x21da073c4a502a1 0x166c03a4151849e 0x5ce252817280eb)) (q (w 0x1a4a16ec2dd0c21 0xb6c026430d833a 0xe56126887c809b 0x256a1cfc24d0fed) (w 0xb6446d44138c16 0x116616d8a828853 0x27ba246c4c30b71 0x53c0de44c385b6)))) (q (q (q (w 0x6e609381b8837b 0x1432263c62f11c9 0x153c52042db85b6 0x143625c8a3e89f7) (w 0x148626e823112e5 0x10dc40d874108b1 0x1cbc1b782eb0b96 0xa3c47c892901a6)) (q (w 0x1f4c23e87cf0a47 0x159600088d307e6 0x9542b782f3001d 0x137429081731326) (w 0x129c2a785951332 0x7bc4a1400f88c2 0x159400787d702e7 0x4469828f07e6))) (q (q (w 0x1fa429187dc801f 0x52c47b82488a47 0x148e000828f0a46 0x1f4c0a588ed0491) (w 0x4469828f0fa2 0x3c29183f308c6 0x452007c01f07c6 0x3e007800111a6)) (q (w 0x160c2c3857104ad 0x241c3b381f4803f 0x7d208ac00f0002 0x446982210fa6) (w 0x3e007811507e6 0x13bc0264115825a 0x1fd4390412d89e6 0x194a0fac00f0002))))) (q (q (q (q (w 0x17340e6886104f6 0x12bc26e80d30a3e 0xe942cd839d00ea 0x234c3ec81150e6a) (w 0x3c0fa87e50002 0xa3c0b98752822b 0x3c00081150ffa 0x3c00087f50e26)) (q (w 0x3e07182668003 0x56a071c3d50b95 0x1294073820d0392 0x605a8000822b) (w 0x5ce00381150019 0x72642e85331269 0x7361c388671425 0x209a0fac07f04dd))) (q (q (w 0x9ec20940db81b6 0x652c800084af 0x99e13d89bd0325 0x17fa137c5410b05) (w 0xd3c22989a706d2 0x22a4406811286d3 0x20ac0694113824e 0x2044069439d875a)) (q (w 0x1eec1f987ae874b 0x165426e809c8a47 0x19d4451409d88c2 0x148a2b2c0d90baa) (w 0x19c40cd452387e2 0x114a2b6c55b0d7e 0xdc402645b9870a 0x170e09688688b7b)))) (q (q (q (w 0x177e20a841b148d 0x1786230849f119d 0x5e401781af0285 0x105c20e86d6805f) (w 0x72e0e581928bcb 0x181e12985991155 0x10a308c4051095 0x6ac0c9461583d6)) (q (w 0x9ac13985f88c33 0xabc30a82b28ca7 0xeac2b483fc8c2b 0x9d42fc43fd886e) (w 0xfec0c4465584da 0x20d44dd855b09da 0x2932045c81b0116 0x69443443fb875a))) (q (q (w 0x195e2fe867f034b 0x197e3c283ef0ee9 0x19fc1eb829d07f5 0xfee1f188191186) (w 0x34c2e5881b1461 0x206441a86568cdb 0x19ee49e8657885a 0x1e1432f84a90ef2)) (q (w 0x197e00089c30cda 0x28a336c2531155 0x21e414288510bda 0x206c40c88351066) (w 0x34c2e685cb1152 0x1cd422382a90422 0x167c33687bb0832 0xebc1fd40a38002))))))) (q (q (q (q (q (q (w 0x17f425080450fca 0x22a440c86570cfe 0x10b406985cd0b96 0x8440af847d0fb2) (w 0x270c32f86070146 0xfbc33d87608147 0x28c3b6875d0952 0x1eea051c0011386)) (q (w 0x115a1f7c00107da 0x10b414b83d7075a 0x844123814907c6 0x206c40c88330833) (w 0x1fd42e685cb1152 0x1d4c1f787d901a6 0x10621f7c0a31386 0x1d0a20cc42d118a))) (q (q (w 0x1064461445787e2 0x22a440d8819106a 0x10b406985cd0b96 0x44e184570a46) (w 0x270c42183ef0146 0x1141ed40a38002 0x1066093870c87df 0xd24009801705c1)) (q (w 0x13217dc2ff05f6 0x171c33a40418082 0x2cc051404d8112 0x21a402a85bc88af) (w 0x17fa250c0d707b6 0xf5c43483710756 0x148e21683db121a 0x24c22dec3ed0ec1)))) (q (q (q (w 0x230c1e982490876 0x1b0435a81890c2e 0xfbc1fd45c787c6 0x1d721f7c8190cfe) (w 0x195a1fdc00107da 0x1d842ad86b50956 0x2c425043fb87f6 0x20d421683d7075a)) (q (w 0x1ad42ea85bd1032 0xfec39d855b0d82 0x422b876d0eba 0x2102051c0a308fa) (w 0x28e22b80a30002 0xf5c1ec842b0081 0xf8c038805c8083 0x162c246851480bb))) (q (q (w 0x115e1d583d687f7 0xffa250c3ad07ad 0x23a1ffc4d306fa 0x134c20c408f80f2) (w 0x16f647a857f0f9e 0x1b0c2f6c0a70f2d 0x18144f3465f8226 0x52c531460581a6)) (q (w 0x49c4f4466d8422 0x19f61088a068cf7 0x22a440c8831044d 0x2cc50785cd0b96) (w 0x17b62f688f08d0f 0x1a461d1853112e1 0x1a4e103824d0599 0x8da350ca690ab9))))) (q (q (q (q (w 0x11e2353c24d0262 0x151435343cd879a 0x93434984650f02 0xa9a232c27f040e) (w 0x19f20c2c185030e 0x19fc49e418784d2 0x221c2b782fa854f 0x14c450546a791ea)) (q (w 0x1252355c935048e 0x14d4355410d821a 0x19ec3e841c98392 0x1d843ec87470f9e) (w 0x21e15e80868cf7 0x16fc32f85430b79 0xaf635b880d0d82 0x134c1e782e911e1))) (q (q (w 0x9a42c185870a86 0x203408980a7057a 0x8406b42bd8d6e 0x1a341fe80dd0b52) (w 0x13643818357135a 0x1e443e8867b0e3a 0x1adc40685d50d72 0x235c13a86b50d02)) (q (w 0x49c2ae86c10b7e 0x1d843ec87470f9e 0x6dc059808681bb 0x1c8c3ef82690d76) (w 0x10fc34340878f2a 0x13664cd876087fb 0x29c1a345a98fb2 0xd41e74347879e)))) (q (q (q (w 0x9fc011403588f2 0x8e231871f0a12 0x7b429283930dc1 0x1e5c318452583b6) (w 0x16f644b854304fe 0x1be200fc6bb003d 0x107438c46319142 0x1a1e353867b882e)) (q (w 0x14cc22e8a4d048d 0x1c41e782e908ce 0x35c05380b10152 0x1b042ea86171386) (w 0x1ad440c86b7101a 0x179c34b40718aba 0x9fc126840a8bcf 0x1a3614288488817))) (q (q (w 0x16f20e4c14b0391 0xc5c24c4697928a 0x8c20acc50102b2 0x117c44584970a82) (w 0x8c625684dd11ea 0x99a18bc34905c9 0x130400243498e6e 0x84c10a80270b5a)) (q (w 0xe04361822b0a6a 0x1640681270c5e 0x1d2a109c2210145 0x28c3ee42158146) (w 0x9c400287728703 0x1b042df85f30d6e 0x162ad86b51032 0x299222fc0b101a5)))))) (q (q (q (q (q (w 0x104422a45ad8ca6 0xa2c0ee82b08c5f 0xd6a2d6c5ad03bb 0xe141adc9a70bea) (w 0x2932353c34f08a6 0x11414e80b10902 0x230c0698a4510d2 0x20d421684a10bfa)) (q (w 0x1ad430b85d51032 0x1aae39f855b0d82 0x114c21688c50a45 0x1b042ea8509069e) (w 0x10b451286bf0ce2 0x155c35a88351032 0x9fc49346ab8d56 0x20bc19e88c08d63))) (q (q (w 0xda42fe433d853e 0x175440c8671121a 0x10b436086b50d7e 0xd9c06e43698ab6) (w 0xaf405184050cf6 0x1d1c28485550442 0x37635587cf0aae 0x82c1d081051429)) (q (w 0x16c2de86e10cf6 0x34c06b80a700a2 0x3743b088a10df2 0x203436085d50e8e) (w 0x1de43e785570d6e 0xdb409540dd8d56 0x1ad4340845d13d2 0x1d2c2ad86bf0ce2)))) (q (q (q (w 0x1acc148830d0146 0x189413889a7055e 0x8841dc88c5144a 0x1b0435a8819106a) (w 0x19c4216834f0a12 0x2894002855b0d7e 0x162ad86b51032 0x17fc448827303d1)) (q (w 0xd240db812b870a 0x114c227834f080a 0x1424382873b134e 0x10b41dc88c5144a) (w 0x231451286a683d3 0x140f4842d0772 0x206441a86bf0ce2 0x156c36086250d6a))) (q (q (w 0x7b42ff400581ba 0x19c413889a70d66 0xd3c1c2855b0d7e 0x206441a867108a6) (w 0x14242ad86b50d7e 0x10b43a487950fbe 0xd3c4d3812a83d3 0x1afc312867108a6)) (q (w 0x20d41dc88190d82 0x6dc2af812b885a 0x1c8c3ef83491306 0x7a43b185090f2a) (w 0x374002842d0c22 0x25042b78718800b 0x129427e8583041a 0xac43e8826903b6))))) (q (q (q (q (w 0x189414782b50eb6 0xaf43b083490d82 0x1f3c2ad87470e3e 0x8320f4c00501ba) (w 0xac43e881db094a 0x1b04312828f056a 0x156c3a381e90cf6 0xd2002c00501ba)) (q (w 0xa5c1aa403585ea 0x376108878b0942 0x1b042df82f5068d 0x7a62af88f50a86) (w 0x114c1be84af0a3d 0x23d42b3858d09da 0x1ad441a842d09ba 0x82e2af86bf0ce2))) (q (q (w 0x8943c58259084d 0x231410884a101ba 0x24c0d8802a81bb 0x19c43c9820a8057) (w 0x6c6216855f0d7e 0x1504140827f0049 0x9626e88f51116 0xf3a0d8c1b10009)) (q (w 0x16a2105c98f046a 0x6c400285550046 0x7a60f480048047 0x1b0431285250565) (w 0xbec106c4ff0abe 0x7a43b0827b0416 0x137447a85430ade 0x1de43a3871f000a)))) (q (q (q (w 0x7a613481b10046 0x19ec26c820d04f5 0x1426e826903d2 0x8c3bc87470e3e) (w 0xdd42dd41e98362 0x9c435981db0a4a 0x14940e1420b89ba 0x64c36084ff0c4a)) (q (w 0x1d841e6813b0abe 0x15042a2867b0416 0x7a44b980371116 0x1c7c3a380230ef2) (w 0x1600284dd0362 0x8e03e81050125 0x1b042ea8a0f0e75 0x21c3bd41b18abe))) (q (q (w 0x17541348419010f 0x1adc40686c10b7e 0x8c37841e98abe 0x1aec36c87c7067a) (w 0x1d5c38488fb04f2 0x19c40d881e90ed6 0xd941ae84d30d7e 0x10b42af81b309d2)) (q (w 0x1d444a782148047 0x197c28587e28417 0x114c35b826903d2 0x157c35f8671085a) (w 0x836051843c83d3 0x197c04341e983d2 0x1634105820d04d2 0x15fc2a18567085a))))))))) (q (q (q (q (q (q (q (q (w 0x16fc2ea86b70046 0x157c35a88350d82 0x34c05889f68047 0x203440e40879382) (w 0x1a8c35a86810d6e 0xe1404342158d7a 0x175412cc9a708a6 0x1ad441a88190d82)) (q (w 0x1dfc3b886bf0ce2 0xd2c15ac55f085a 0xa0c39e84e9057b 0xaf4333428384fe) (w 0x1cf4141857f0ade 0x8e002802304fe 0x10b435a88350415 0x20d4216858d03d2))) (q (q (w 0x1c9c2b385430d6a 0xad20f4c55f0672 0x157c35f8671069e 0x7a413f873d085a) (w 0x8e2b680050046 0x16442c681c500e1 0x160c26985430ace 0x20d43a4873f0b0e)) (q (w 0xf44306855f0d6a 0x1afc338860d0f26 0x44a038c3d10abe 0xe02089c80d0bda) (w 0x159c21687e3129e 0x44c10641e98b06 0x150c2c384d303d2 0x1ad441a858d0d6e)))) (q (q (q (w 0x160c2b3842d0aae 0xf3c0d7888283d3 0x1b042ea894513fa 0x160c2a181e90abe) (w 0x1401180710b0e 0x6a60d484e883d3 0x27ca0f4c56d03d1 0x14c423484670252)) (q (w 0x18b431a833511a2 0xd3c4d3850f0c7e 0x1b042f9842d08a6 0x1ad440c86b7101a) (w 0x155c10a86bf0ce2 0x134c2b3858d06d6 0x10b400085870b06 0x1ad441a877f0ee2))) (q (q (w 0x19c43c9877b0aae 0x7a43c185570d7e 0x140118071085a 0x143c4a885f48047) (w 0x1d42038c2b30c2a 0xd3c1c2807106b6 0x19c4360862508a6 0x231440c8a250d7e)) (q (w 0x1ad441a842d0772 0x1401182690abe 0x160c2b3886e80e3 0x1afc338844f080a) (w 0x7a62af86b5106a 0x1a9a105c3d10c1a 0x289410586bf0ce2 0x10b41dc88c51032))))) (q (q (q (q (w 0x1c42af86b5106a 0x29c08740238046 0x139409f898e80e3 0x1f4082802b06e6) (w 0x1cf413f81b0827f 0x20d451280dc8363 0x1ad430b85bf1032 0x9a4216855b0d82)) (q (w 0x28c21e899e81bb 0x82c09f86f08417 0x10141be86d903f6 0x19c4227845311f6) (w 0x1afc17a8819106a 0x1c2435d855f0d6a 0x6c421680dd0ed6 0x14011827f0502))) (q (q (w 0xdfc4d3808681bb 0x17543388453069e 0x10b42af86c10d7e 0x3743c1877f0ee2) (w 0x172043c0050362 0x34c25088fb003a 0x175440c867101ae 0x1b0435a86bf0c2e)) (q (w 0x763a8855b085a 0x160c2a189dd021d 0x1afc338844f080a 0x21c21680230abe) (w 0x1760a580f68047 0x1a82043c60b0e11 0x18f41c440dd8296 0x114c1a78043070a)))) (q (q (q (w 0x206441a8671055e 0x1afc0f181ed0c4a 0x156c35986c10d6a 0x1d443f88269085a) (w 0x1912021c023000a 0xa2c14381eb0c2e 0x1acc36080b70156 0x181410882c90e96)) (q (w 0x1cfc39d80a30ab6 0x7bc35940ab8e9a 0x15a055c0ab027f 0xee422989a703d6) (w 0x189441a86710566 0x157c36086b50d7e 0x10b4055827b036e 0x4fc39f87050e9a))) (q (q (w 0x10e02182690046 0x8c021842d03d1 0x15042a180348047 0xd64af84d30afe) (w 0x40411380a500e1 0x3dc24284230a66 0x1f408288d702c2 0x1b841fe86f90f02)) (q (w 0x1f44277803503e2 0x1a8c34082790146 0x1ad407987cf0d7a 0x1d842ac86c10b7e) (w 0xa0438f86bb04fe 0x1d1c00287d704d2 0x5342d940358046 0x1bf40b480af017a)))))) (q (q (q (q (q (w 0xd4419b84db0242 0x13bc4af89510a2e 0x20d436085bf0be6 0x156435e86a30d6a) (w 0x4141c7802a8087 0x1b841fe80810df2 0x1f4402181db03e2 0x107433d83670146)) (q (w 0x1b042df80f3006a 0x9fc35d87610ab2 0x1d1c38f87d30f22 0x9a400280230fae) (w 0x1de409f8746806b 0x143eb8269006a 0x1a5c3b040358046 0x160c26985430226))) (q (q (w 0x175401a87470b0e 0x156435b880d0d82 0x35a021c0230f9e 0x24c202bc105110a) (w 0x9141248a270a6a 0x15c0d48285136a 0x1d1c3c888a10df2 0x175430b86b50ef2)) (q (w 0x1262038c5590d82 0x2062a08539061e 0x2040a2879d10c5 0x135c50e408189da) (w 0x254428a858f09aa 0x1e443cc87d10102 0x185c3eb87470fa6 0x1ad441a86810d82)))) (q (q (q (w 0x1f3c2ac86bd0d46 0x1602040c56706ce 0x1d1c07c808100e2 0x1f3c2ac86c10be6) (w 0x13b44c4407186ce 0x6244dd84230606 0xb4437082851092 0x15c03881db03e2)) (q (w 0x107433d88a10df2 0x1ad42ea88350086 0x1f5c3a385590d82 0x8c3bc8035000a) (w 0x28c33687d08087 0x1c601187470442 0x157c3e882cf0d79 0x99c38c86ad02b2))) (q (q (w 0x14e42b780c10186 0x11c426984e709ca 0x1c7c2c3858304de 0x29621f833c8103) (w 0x124a055c4ef01b9 0xf6c0a28303093e 0x127c04540af948a 0x145427680af0b16)) (q (w 0x2064360861709a6 0x157c35e86a30d6a 0x1b82057c0ab0fa2 0x64c02d82d103f6) (w 0x47c09d816f0f02 0x16042a28571079a 0x2ac3e88461015e 0x1c7c43c86f900ae))))) (q (q (q (q (w 0x206436085f30baa 0x2042af86b5106a 0x161a040c7790ec2 0x139c09d820f079a) (w 0xb441428781048a 0x1be43e8805708c2 0x185c38f88790156 0x20d440c86c10baa)) (q (w 0x2040ed855f0d6a 0x1d1c02180710ec2 0x1de401a80050fae 0x10dc1fd40358046) (w 0x1f5c48a80348087 0x160118747000a 0x1439e859d0039 0x13bc434401d888e))) (q (q (w 0xa4432c82b08047 0xf44284860d0256 0x1b04312874d0e7e 0x18ba01ac6b5106a) (w 0xd42d340718706 0x156c22380050aaa 0x114a00ec01d0552 0xd6216834f0a46)) (q (w 0x16743d0877f06d1 0x7422380050a12 0xd63f880348103 0x2be1c184110895) (w 0xd405788c504b1 0x1ad440c883507ba 0x1afc33886c10baa 0x1644d040358abe)))) (q (q (q (w 0xd62168034815f 0x2f641a88190b71 0x37635f86710d6a 0xd600e80810069) (w 0x23141dc80dd06b5 0x19c41a786b5106a 0x20641ee855b0d7e 0x74216855b0d6a)) (q (w 0x78c159401d806a 0x71427c403584e6 0x206296880b0b1a 0x20206ec6571305) (w 0x89a079c5f50d32 0xa2c45e40f78caa 0x44e2fa86150ca6 0x44a090c59d1451))) (q (q (w 0x1674232412b80e2 0x2042f38152827f 0x57c43483710902 0xf6c02283d7003a) (w 0x232c4a785e88103 0x6fc022852d0102 0x230c33f83db07ae 0x20d440c801d02be)) (q (w 0x76216855f0d6a 0x120a040c4b702f9 0x233a0a6c53107a6 0xa6c3794153896e) (w 0x161405383f882b3 0x28a0b0c54113c6 0x1d1a0bec5e1026e 0x1b9400e87d10586))))))) (q (q (q (q (q (q (w 0x6a61f6801d000a 0x6c600e83ed0e8d 0x6a400e80ab0fad 0x1f420d4c3ed0362) (w 0x740d481b187da 0x1c7c09f86308353 0x740d4877909b2 0x162412041c587da)) (q (w 0xf4c0f1c8351376 0x13bc011895d1302 0x1ad440c8681106a 0x1f3c3eb845d0aae) (w 0x7161f681c5003a 0x185c14784d10311 0x157c35a88350d82 0xf6a0e2c1c503d3))) (q (q (w 0x28dc34341ed860e 0x137437282070242 0xe2105c7790962 0x251c434847f07a6) (w 0x20cc108824709de 0x206436086170d6e 0x1f5c2ae86b5106a 0x54a01cc01d0416)) (q (w 0x4dc13f824d12ee 0x743bc80390ec2 0xf6a01cc3ed03d2 0x62440c89470b16) (w 0x7120f4c55f0d6a 0x740d881a90072 0x13041a584588073 0x47c21d843709d2)))) (q (q (q (w 0x8f41eb83d9035e 0x150c2a583a30b0a 0xf5c26a89ce8353 0x220c348846d032a) (w 0x4320cac2e9023e 0x8f429f820f0a92 0xa7414b81950636 0x6a41e783230116)) (q (w 0x1f5c3e9879108fa 0x185c01c80a30e8e 0x1adc40686c10be6 0x1f3c2ab86b51032) (w 0x167413f89dd003a 0x43601c80a3000a 0x24a0cac1f10921 0x654370807f071e))) (q (q (w 0x8e408f8991058a 0x40203fc747047a 0xa1424c837906ee 0x91c12280e5028a) (w 0x83c2a4821d0436 0x277403f40e58a7e 0x105c33d830f01ca 0x228437c810d00ae)) (q (w 0x1b0430b85d50be6 0x1f5c051855704fe 0xe400287470b3a 0x189a02bc01d0ef2) (w 0x12ac12b818b02aa 0x34c06b80a700a2 0x155c12686c10baa 0xe43bc80570146))))) (q (q (q (q (w 0xe202bc01d0e3e 0x2c42e3407f8146 0xa3c4da80d3144e 0x15c36085d50c2e) (w 0xa3c04540578ab2 0x15e1f6805681cb 0x43609e82ff08f1 0x12438c831505bd)) (q (w 0x14f41d983b105ca 0x1244a2810e8093 0x17542f981950dc2 0x1f5c2bb855f0d82) (w 0x45c00e80050e8e 0x1374100817d023e 0x118424f82f508e6 0xe42f0807f027a))) (q (q (w 0x1e12002c3ed00ae 0x245a00ec5950b3a 0xe621682bf1422 0x25fa024c5b30281) (w 0x23541de40578186 0x5f60a381a080ff 0x6863ba80050eed 0x1d720d4c3ed0f59)) (q (w 0x6a60d480051336 0x6842b7841513a5 0x15bc20a81a9145e 0x16c4f641a987ce) (w 0x1d74000875e835f 0x1400086648363 0x65c0008a46838b 0x10c427985928417)))) (q (q (q (w 0x36401083c2841b 0x218433a85d50172 0x169c2c342158cd6 0x15c413c80e08483) (w 0x4f44bc86c881c3 0x156c4eb89de84b3 0xfc527426f90e6 0x92422f80d7042e)) (q (w 0x26d42ea826f048a 0xfe2ad86c10c2e 0x2672137ca590341 0x127423b42798706) (w 0x400287ae8503 0xa1e25d88b28507 0xa2e12689570825 0x1d7c148c0030e89))) (q (q (w 0x46408e84948537 0x1d7c00281b08233 0x95626e8254823b 0x21a15ac28f1375) (w 0x1e9a043c70904fe 0xf9434742bd8aae 0x2c3d381c5057f 0x120a161c011002a)) (q (w 0x1c5a162c485076e 0x2c3d382c314b2 0xb0e39c8011002a 0x2c00a83eb0d1d) (w 0x7bc05042c98022 0x41f88664859f 0xb0c00880150016 0x4616187390592)))))) (q (q (q (q (q (w 0xaca13bc21104ed 0x126435242b383e6 0x92427684ef028a 0x4417182e71376) (w 0xaf61f582bc8587 0x189415881eb007d 0x190414782bd0d82 0xaf61f587a705ae)) (q (w 0xf94164ca590cc9 0x141216fc5510f4e 0xbee24a848f03a6 0xb8c19f82df0956) (w 0xc1e28482e70022 0x1e9c18381910c85 0xb7c17d849f0c96 0xb9c00882e3067e))) (q (q (w 0x190a0c8c3eb0a12 0x1abc1e880030956 0xb8c17d849f0322 0xcfc16f850905ce) (w 0xf9c38c41918022 0xcec1a2833f0322 0x67450e41918022 0x145c1fb83590862)) (q (w 0x1a8c4df88fb0a26 0x157c35f86bd0ce2 0x1b5a0cec38709de 0x640ce82e387d6) (w 0x93414f86ed04ca 0xaf433382d70c82 0xf9c38c81910d4a 0x441a2833b067e)))) (q (q (q (w 0xfac05587a6860f 0x64435283070c86 0x9340558642860f 0x9fc2b8830d8596) (w 0x15540ce85a50032 0x199c16b86410a12 0x6443528285057a 0xcec19f83e70e32)) (q (w 0x1bb41838011068a 0xb9c2a682e3053e 0xcec19f82df05ca 0x19ca16fc011068a) (w 0xcfc15e86670b32 0xc1c00883450676 0x9fc186801885cb 0xb943d385a5033a))) (q (q (w 0xa7c37682df0436 0xb5c3208509060e 0x1a9414282bd0cce 0xcfc1f387190322) (w 0x6600883450676 0x17541f28a430cc9 0x6435785590d82 0xcec1a2833f05c6)) (q (w 0x259c32340198022 0x19ca0c8c6130c2e 0xcfc15e866704fe 0x676008833b068a) (w 0x1a942a989d90585 0x1e9c00c858f09de 0x12344e342df87d6 0x102c042864b023e))))) (q (q (q (q (w 0x53c0a58643049a 0xb0c2a982430d4a 0x67415e866705ae 0x64365820d0ce6) (w 0x1b0430b856b0a5e 0xb7c2ad86b7101a 0xcfc19d83e70e32 0xfac3d38011068a)) (q (w 0x6438a86ae8033 0x1e9c2ac86b5106a 0xf94332401987d6 0x88406240198032) (w 0x6761f886d6818b 0x65c33981c50416 0xcec19f83450032 0x18404740198022))) (q (q (w 0x5be28d816e811f 0x5a20e2c5a112d1 0x6ac3c0424383de 0x4143cd820505a6) (w 0xaf622e87248357 0x1162007c573001d 0x49c15e42c386de 0xa062308280857b)) (q (w 0x17e216bc27f1465 0x24fc42b42df8802 0xb960eb819285c7 0x17242268569129d) (w 0x6c2173c6330c6a 0x210c3b783b507d6 0x64452241b18aaa 0x1cca0c8c14b111e)))) (q (q (q (w 0xb92183c6170d0a 0x97c29485270366 0x78e23f81e28367 0x446094811101f1) (w 0x14d44e0814901c5 0xc360b1846a85cb 0x163c36983070d9d 0xc8e17382c4860f)) (q (w 0x4be0fe86bb025d 0x63219eca590eb9 0x1674097418d853e 0x41403e802a825f) (w 0x74c24a402b83f6 0x154c1888461093e 0xcf21a3c5030a0a 0x10d40c6433d87ca))) (q (q (w 0x1db419e811c831b 0x12f4104411d8362 0xb741dd41b18742 0x4743b740b98172) (w 0x231c0cc82b0823b 0x1b04312828f007e 0x29c4f642098abe 0x2fc46a88ee867b)) (q (w 0x19ac43086750b7e 0x2f621680bc817f 0x69e12f81a70395 0x1e22010c02105dd) (w 0xb820e5c7a9000a 0x19da170c4770d92 0xb8409e80198032 0x1d0c000874485c3)))))))) (q (q (q (q (q (q (w 0x1eec00087ca85df 0xd462cd87288697 0x143da81cb0411 0x1a3416843558002) (w 0xd241a881fd0846 0x438b827f0b36 0xc3c18041fd800a 0x12940b6817301ce)) (q (w 0x177c20a8391022a 0x1c5c1cf81fd0836 0x4051859b04fe 0x29437a40e7800a) (w 0x400280e7020e 0x39c1aa877481cf 0x10e2073c0050002 0x456083827f0b3e))) (q (q (w 0x5ce05789c111fd 0x7f626e84af08e9 0x56a05cc0b90785 0x124c1bd804b03a2) (w 0x74606182588097 0x38212cc253050d 0x16740b640e18546 0x7e2ce801e82db)) (q (w 0x6ca08bc1170355 0x8440dc41ab834e 0x962ce80248367 0x11da08cc1190659) (w 0x21920dcc49f05f2 0xa1e2a98461093e 0x167426e898d12e5 0xa3c01884ce8547)))) (q (q (q (w 0xf6416183d68063 0x400287b28587 0x91c387830c8603 0xb0c29a85310136) (w 0x81414a405580aa 0x1d5400287428137 0x3e4091817c852b 0x259c0d9412383de)) (q (w 0x91c0b5861300b2 0x1ef2093c1270306 0xfcc4008a5907da 0x60e240886882fb) (w 0x20d40d9c1e9085a 0xb0e2ae86b51032 0xb0c2ae84f10d69 0x175433a80bc8587))) (q (q (w 0x27ac4b0430d8b96 0x6462168190865b 0x11ca049c3630125 0xc721a4c2f3108a) (w 0x3743e6431d8aaa 0x1ef41f683e50fb6 0x100c0a040dd863a 0x200218ec8ff0b66)) (q (w 0xd7c03b43518abe 0xd6620787bc86ab 0x1e8a104c3e30411 0x1c3c069435b8b62) (w 0x20640ba435f9382 0x10d447341759036 0x17bc0ca42938526 0xd9631282c686c7))))) (q (q (q (q (w 0x43a1b4c3330c7d 0x6d44bd436b8766 0x11e023815c836b 0x185c35a879d0cfd) (w 0x86c007436f8d82 0xd5404a400f8596 0x9f40d381d5011a 0x63c10141a792ae)) (q (w 0x63e103827f025e 0x47203ac12f00e9 0x25cc001412f92ae 0x9fc08e420384fe) (w 0xa2c449869484fb 0xd56126873912ae 0xdc62558a2d0c4d 0x140be82c30fb5))) (q (q (w 0x1f6a0bec0050fde 0x4260848105085e 0xb0e0ab815506a9 0x1439c89dd0515) (w 0x62c12683708517 0x62e00282c30516 0xa2e2ae836f0d41 0x1a520bec18b02f9)) (q (w 0xcc0d3418b8182 0x35c3748051011a 0x280c39c8331121a 0x1d5411c823b056e) (w 0xa144ed403393ba 0x212a019c033041e 0xe6420280970212 0xbf40398a7300ca)))) (q (q (q (w 0x1f1c3ed87cd0a96 0x1c02039c21b0e72 0x23639c82cb1476 0x97419a881301bd) (w 0x19401d806d01ea 0x175c31c832905ee 0x23fc2d9816500aa 0x108405489f107ea)) (q (w 0x234134822f01a6 0x1ea43fc83b5080a 0x17742f9801b0436 0x1ad440c86b7101a) (w 0x1e2c12286bf0ce2 0x83c30b82470296 0x17543ed890d0dd2 0xee3e6855f0d82))) (q (q (w 0x1cc01d82f7079d 0xf941f6890d0dd2 0x157c36085d50fce 0x62c2a5821d0ce6) (w 0xd842578a328077 0x744086823f14e6 0x19cc01d813d05fe 0x62c2a4854b043a)) (q (w 0x11a41ab835e8077 0x1174020405588d6 0x2a44f880550a62 0xfb43e687db01a6) (w 0x1754406881907ca 0x156436086b70d6a 0xed400d80570fce 0x62c01d823b023e)))))) (q (q (q (q (q (w 0x15e24f80dc8037 0x1f3402b851d0fdd 0x1d541f683e50fb6 0xcc01d801b0c52) (w 0x1f6a00dc18b0eaa 0x58c02a40338a3a 0x1041078531048e 0x175440688190c52)) (q (w 0x16405380a90c2e 0x270c36086b70d6a 0x15c3f3855913e2 0x1d543ed80330fde) (w 0x1c1f287cd07da 0xd6a00dc3b50036 0x126c26f4027804e 0x29643d8403388c2))) (q (q (w 0x20c4324403b800a 0x253a020ca11085a 0xcb43de40559242 0x63c16a40578f9a) (w 0x168402b806d84fe 0x1ce1f583f1049e 0x2c08d83f1018d 0x2e1278073002a)) (q (w 0xfac3eb8a570f91 0x12042fe401587e6 0x2361f887b880e7 0x2e08e800b002a) (w 0xfc43e4896b0f71 0x2c1f987d707d6 0x9640e78618802b 0x97c0d583250de6)))) (q (q (q (w 0x81c00882d305aa 0x37625c85a104a6 0xcb207ac42d0f99 0x3ec36f41098002) (w 0x174c3958a5b0dee 0x201430186091036 0x1c6c05d816d14a6 0x174c521410d8002)) (q (w 0x9a4113811b8c12 0x15c1778211021a 0x59606e84b90176 0x1ec4093c14b024d) (w 0x15c051816d0f66 0x84438b8221030e 0x3740b287430f5a 0xfac005801507e2))) (q (q (w 0x1ebc00087da8017 0x3761f887bf002b 0x24e20b2c3f307d6 0xb0408641878a6a) (w 0x1f0417687c309f6 0xed405d800105de 0x1eca086c3eb0972 0x1ec410880a3024e)) (q (w 0xfc411087430f5a 0x1432086c3eb021a 0x44067816d0582 0x15a086c221021a) (w 0x69e1f8818b87d6 0x69a0d5c3f100ad 0x962086c00b021a 0x50e00380630286))))) (q (q (q (w 0x8ac0e8c3d50c05 0x96408f82110166 0x74c1348527064a 0x5140a1815d1206) (w 0x12e4110802f09c6 0x94c2d08607040e 0x1b6c1928158805f 0xba0a1c2070a52)) (q (w 0x15c303814309ba 0x94c1f583f10972 0x6aa017c5a1021a 0x14b4473410d87a2) (w 0xa140acc42d1222 0x416684050f5e 0x21c13f818f112e 0xfcc51a8539021a))) (q (q (w 0x93c2d084b907e2 0x15a043c02f023a 0x168451a85390406 0x1c6c09f8056821b) (w 0xd040eb8506831f 0x1a4c085841f0362 0x15c13f815109c2 0x4343a28143031e)) (q (w 0xfac1f883f30f7e 0x93c4a480870972 0x2c2d0802f023a 0x1ee400087fe8017) (w 0x17c00b07e2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,1026920227353051177),(2,139102516093015),(5,136905372475504),(6,119860593524869),(7,4442325605485793215859007794962577),(8,163),(9,119860593524871),(10,123159530176599),(11,119860593524883),(12,131951194325124),(13,76170185817992933575819385),(14,1157564208629350464),(15,9335137989766461898914),(16,1459212463857246217),(17,14094852765515978096727),(18,76473450466229845700911272),(19,262470492258846274375257702421),(21,62871669760841434258464913),(23,136902150586455),(24,67077591801916),(25,1085494519158710445),(26,175926222889001),(27,9445872508951535780027),(28,56631359103041),(29,1139536058171293783),(31,4464589483686459064364),(32,436896996973330492),(33,500914421501820485028089689451089635967022),(35,126455515504777),(36,7139687986974379796684182502031364),(37,589329584920774334878307631272),(38,13023761630398553096200),(39,9076870068535266394247),(41,991251),(42,14094924823110016024646),(43,16913187028),(46,1860048775423967273),(54,633901773564405265466955940000),(55,130857387729111),(56,193521630584909),(57,12618072902607330533415),(58,9335137994716411863202),(61,539804728798110070748749037703),(63,102770058275970783923052564),(64,9335083926778918805640),(66,1112492474403037348),(69,15238055566999353483326),(70,136905304703060),(71,7674566198024459092103),(73,66800826302577616448790670),(77,8560158546095726952593),(78,76473745654668521815572648),(80,53332152950832),(81,139103724535895),(82,712735),(85,66528037625897),(86,1842018981268070406),(87,18790817797),(92,841831266642862133021472489478),(94,1860180166660776015),(95,1589824000480477237),(98,81923415244853),(100,9150553421901131186296),(101,74357129229057803179778183),(102,53332152991809),(103,76473745681695617137934504),(106,5192871332535827907674167399800992),(109,115465624150921100168511526),(110,136904231796832),(112,9334921798841399500947),(113,18858000422),(114,15238055566999353483329),(115,9335137995815922901079),(120,10478165009568131923988),(121,63472908691079461323538316001926545474),(122,138552827191391),(123,122112871452837652644347924),(124,1333121018260430853),(125,626470506219192748801013309585),(132,712789),(135,1031445275242807444),(136,3984951637362918891525),(137,792315781208162599688567537729),(138,76472859994754359898685599),(139,77378373727303970311102609),(140,5192923330552536312854939442921660),(141,20737335349),(142,1474612),(144,76473450484245892672528553),(145,402913099930017104502027374830162899255304),(147,463926290513543209),(149,7140200496266596183360915615793217),(150,4169464099250867585028),(151,869298643609600052),(159,76473450290563068531589279),(160,123323420617485105863835714),(166,13208364209366274596947),(169,1031448573777354916),(172,53332488675390),(173,95668787273862),(174,126455515504774),(176,6247608626919592062976466960687140),(178,2039904),(179,1117010913141727325),(182,9335137994714264338594),(183,26391030824968),(185,1788082988123496466),(186,227054990180414),(190,7859182269645496197207),(193,115465033810065948022464551),(194,12819210398),(195,50583239548948),(196,207263780880446),(197,16913473748),(198,8120967199),(200,508963389251969065),(201,102266259734690),(202,1333127614860394513),(203,981902380337037398),(205,193528878342231),(206,981901830581223544),(208,9335016377178527531072),(210,945889561731937214215408377895),(211,2064633),(212,9445872500154771120212),(215,66523205107729),(217,115465033891135689788678183),(218,15905955972),(220,1040457423171911813),(222,1612459097813557295),(224,170427658133519),(225,21475369008),(226,9187586566722210504888),(227,128452426897000134244352014),(228,56630687875113),(229,66526292639811),(230,4169401060404111065105),(232,20737048614),(236,63472786966907651102848931733105393708),(238,175926222905385),(241,1022575046514515068809237815335),(242,292768063391170577),(244,66527366406214),(246,1540287703718486023),(250,7637672709877039988872),(252,70124486727690471911596168),(254,1139543212245663908),(256,1139538264443338957),(260,8121040961),(261,9335034403677772824780),(262,1720437186572705854),(265,139103723774005),(266,194069977014277),(268,136352327442496),(273,32988905898004),(280,77380587629366377950445736),(288,626472622134718654160500687036),(289,10920981434130827100196),(293,210027525054511),(298,1139543212379906212),(299,76471347307691621823561876),(301,210013029638203),(304,1603336999258267693),(305,1108009767241474203),(306,77378373727310567179542673),(307,77380587498728999716487330),(311,1139528366354800704),(315,20669964324),(316,13577312605488041173069),(317,1139514621721690274),(318,139101174472756),(320,1121523316177797284),(321,1139533859148005463),(323,127008962699430),(325,66527366406182),(326,436900847075991583),(328,8412679167448890220630),(329,549492487027695647),(330,756671263690883112),(333,8412679160297299820596),(337,76473450452700903064961188),(339,51682885287956),(341,34156213174254881670037540),(345,1441214007528095761),(346,210014841978945),(348,228701170204689),(350,31133566403653505653219348),(351,959346993972412502),(354,108210888628097960200814670),(355,1441214007528095785),(356,954843394345042041),(357,477902286077402023408285507729),(359,508960090045816873),(363,8855504620655411175605),(365,7748648027992806282226133677162500),(366,32039670540121858879045636),(367,262472608284849956900372332588),(368,4868352778273971378819967776604294),(369,495449291633688663),(370,5570371591),(371,7748690115536696318428627797114946),(376,77380144848956864553672879),(381,74357793388417197140459718),(384,1139537157682937943),(387,549499634591449126),(388,1468220762757849094),(389,1468229558850871302),(390,154487893975119),(395,65894242622850078675615876),(396,74357461301979076927676551),(398,58488323989294119036227468410065305604),(401,4259929636046356571905761915381018138847576130),(405,210014103388219),(407,35738289143828),(409,1788082989398769705),(411,15053020595190753755202),(413,923326993851793540),(414,10000211976),(415,932334193106534532),(417,60479649800257),(418,986377388634980484),(419,1080995317578129614),(420,8560320698774472671368),(421,1139547059529613432),(423,193520556818509),(424,25234997496),(425,14943123743887035875332),(428,138552692973661),(433,1589832793620512785),(434,1950120765420961833),(436,693278461854829523738739359785),(437,1031445275242299539),(438,13209454080476299665487),(439,207265391632422),(458,8449478080004202184840),(462,51682885140499),(466,51682885550100),(471,11363649242107861958661),(490,27716370470),(497,67),(503,15237470023728966729732),(508,1387212592636002324),(511,13577871106268465733673),(515,1585320401255964703),(521,6936804533563708219540),(532,32040223973969267557703684),(537,1585320400517718047),(545,9150589481488032718968),(550,14610298741271156064322),(552,1661881595122647120),(555,188022797328471),(559,2293765),(562,633901773564405263816883191967),(580,53332622876734),(581,1531277205727518788),(582,279807395833728110513388732462),(585,1071984270166769830),(587,76473745654667421699965096),(592,188022797295635),(608,103374078441400680801665031),(609,262474421489161483201370275844),(611,59152937974807478921969944492704645156),(613,3689691126247949647876),(614,9445602264933595349041),(615,210014909087809),(621,32946918338680239438708780),(628,1080994217999302828),(629,1135039063399170220),(634,210027525423135),(637,1139547611097522360),(648,519970234150792705786515481399957096087596),(656,5192923331761462132468469508546741),(667,633901773380099976308758978748),(688,27716730945),(690,436896997979619336),(698,26391030841352),(721,1044961022799421573),(725,186923486978116),(726,1819630178432196649),(727,4362567700),(729,1842008532686258180),(730,2891784),(731,20804182054),(735,3547445),(736,508963389251969103),(737,7748727253737432085907214025408516),(738,3481873),(743,3449113),(745,3514649),(746,3547417),(748,3318043),(749,3416349),(752,127008962683044),(753,1157562007659872340),(754,9335169515514951745656),(760,3481897),(761,3547433),(762,14942340130748496445506),(763,1783483730447679532),(764,1819512527466643500),(765,1842030525603495980),(766,188022998622278),(767,277330608654923736974124138512),(768,1720568579890094159),(771,1139547610426122409),(779,3547447),(786,3547457),(789,436900846270316552),(790,3252549),(794,3252551),(795,3318087),(797,16711680064),(799,14610298737421724516418),(802,51509735027119074660946957828498800644),(806,7859209291242790887558),(808,50583239688212),(809,1819512527936528430),(810,1819512527668027438),(811,1860114204955779159),(813,136351857418281),(814,12987016795678822875185),(816,3514711),(824,3514721),(825,138548264091780),(830,491573),(831,227055460081702),(832,3383655),(834,3449191),(837,1612420065151172646),(841,77380144655278989490167977),(845,25636356155),(846,1139543212245418148),(848,66527836299302),(849,3481969),(852,3579091739247865643028),(856,633901773084911521688450408616),(869,210013231210558),(874,1387144422915080212),(885,1616859344019447902),(889,8892199939422498898056),(893,846777897163571333),(894,1387137825308483604),(899,1116968032187777040),(901,9150242661430939549736),(917,20804182047),(935,1085497268072390852),(948,1441203012411834389),(960,869299742987010207),(973,77378373745326614956466321),(975,138553096519884),(979,1116972980930379896),(981,414377899525832712),(1013,9445818456956357386351),(1025,12618036870511105556559),(1026,169330495365156),(1027,2892057),(1030,3416421),(1035,169330495422517),(1036,3383639),(1037,3383607),(1039,4161159188),(1040,4161183764),(1041,5704761397),(1044,66526963794000),(1046,1603338098971279396),(1050,3383679),(1051,169337474687026),(1052,194071185047614),(1054,66498779337645340180627590),(1059,105561170018368),(1060,66526762426430),(1062,2891897),(1065,35738154827784),(1066,226505905635415),(1067,549499634189058140),(1068,495449291633590334),(1069,1585329197751640141),(1072,3416405),(1073,66526762426406),(1076,1720563081526624343),(1077,66524010545172),(1080,3137857),(1082,495447640419844144),(1084,210029672849439),(1085,1112492474403037332),(1087,1139548706112372898),(1088,9335183037310225391812),(1091,77380587593330983257538729),(1092,4169459609949857775633),(1094,1153060608666992819),(1096,262470492037476332793191841836),(1097,959370087072440467),(1098,968383332164452484),(1099,9445872513898734166197),(1100,3088693),(1101,623994324093810174514053849224),(1102,136353871233108),(1106,1720437186975481918),(1107,633901773785977887723682726069),(1108,3416373),(1112,9445854497302006636713),(1116,614081130122143145027645145104),(1121,227055460081726),(1122,25636462686),(1124,1157562007794753622),(1125,1720437186371412047),(1126,35738154844198),(1127,1044961022799683748),(1129,53332153114689),(1132,3449129),(1134,53332018872340),(1136,7464206541841843005539712053641282),(1139,549492487162134590),(1147,2547732),(1149,1585329197751713809),(1151,1787965337157812228),(1154,1531274456545517588),(1155,5704785973),(1157,175929444278313),(1158,18790817809),(1159,117658348167263),(1161,4169459609949858037808),(1164,229254349103186),(1165,990912328840544404),(1166,1387155418031472676),(1167,5704687647),(1169,1603411766250586180),(1170,4161060872),(1173,35738154827796),(1174,2293845),(1180,50583239802900),(1181,1116972981668618360),(1182,3375124),(1185,35738289045524),(1191,1720442135448969310),(1193,1121523316177813670),(1198,1612350795918647366),(1202,1153060609606516845),(1203,3481959),(1205,53332153114677),(1207,66526762426450),(1209,9445872513900143747260),(1210,1080990368634101844),(1211,1022420481855627428),(1212,1022418282630906004),(1214,1117019159478476839),(1216,1612349146651205670),(1221,14228299911),(1222,1130533264211607716),(1225,1121526065091354820),(1226,193520556802079),(1227,123314603042287727034376258),(1229,991285),(1233,1612349146651205673),(1234,7748182559213894889247706624573484),(1235,23623114843),(1236,1657421977235603564),(1237,1121527164602982497),(1239,210562987049052),(1240,53332421550142),(1241,193520556793941),(1242,20804255763),(1243,1153058409308528824),(1244,1657421977235603536),(1245,210014841978942),(1247,1585329197751697425),(1248,18790817799),(1249,991252),(1252,210014103674911),(1253,136353737015382),(1254,436900847076204631),(1258,1044949475913162761),(1262,1220729),(1263,20804149295),(1265,1022438075987951764),(1266,153937332477957),(1276,20804280370),(1279,32988906012692),(1280,216195324518236168),(1282,118210385576000),(1284,532533),(1286,6510256196),(1287,2293813),(1294,32039854985043497655459884),(1296,609139043437913678975786860679),(1304,20804280373),(1305,1135039063399170237),(1306,9445854497302006735029),(1308,3547285),(1309,1585320401323089951),(1313,18791178293),(1314,1540401503171960870),(1315,981901280825409620),(1316,131957436039345),(1321,8412679160296561352741),(1324,991317),(1325,153934379515921),(1328,950360688592978068),(1333,9335097462319832539309),(1334,77380587593332633129058480),(1336,11363649242107862130708),(1337,8117526774614708363397),(1347,1153058410315161784)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2675589 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbc043c3eb0f91 0x844093402f8016 0x10b40d9867e821b 0x71a093c8351032) (w 0x70427b814f037a 0x92c0e34143853a 0xa740e084f7029e 0x1400087b8829f)) (q (w 0x63e52c87b882a3 0x1ff43e481510ffd 0xf940c74151805e 0x5460a8802f0ffa) (w 0x1f3402b817d0035 0x5f618087c28037 0x1f020c7c2830f7d 0x166451a403b8076))) (q (q (w 0x6c61f987da8357 0x1efa0d9c3f30f7d 0x28c0d941bd8002 0x71e41c844e8383) (w 0x4720e9c4a102e5 0x30411e40038006 0x109422b41d7843a 0x6f60de87ae8407)) (q (w 0x153c2cc8a350145 0x166412786b0845f 0x96600683168477 0x21520acc28f02b1) (w 0x13cc42c425d8cae 0x1dd4000877684bf 0x153c25488b0856f 0x96600982588583)))) (q (q (q (w 0xb0e21284091399 0x186c2e5876901a5 0xc0c134811885a7 0x9740668041080a) (w 0x1eb43de85e3051e 0x128c0b2854f07d6 0x15540178847011a 0xfac148408d87e2)) (q (w 0x21fa066c165023a 0x44019852109fa 0x94406684611356 0x21c25184fb0b2a) (w 0x2340b2811d0002 0xce04683b50316 0x34a043c3eb0f89 0x2361f189c1015a))) (q (q (w 0x1eb2056c3eb0e89 0x144208cc3f107d6 0x70c10681eb03c2 0xa3c4d9885b08aa) (w 0x1b34335861d07c6 0x12a424e80cc83c3 0x216c26580b884bb 0x19c44da89c113ca)) (q (w 0x188c218881b0b9e 0x70c43a861b0c3e 0x118c4d581ef09da 0x218414780cd015a) (w 0xfac0d5877703c2 0x21c2a7811d04ba 0xcc1da818b0002 0x5540fc40b982ca))))) (q (q (q (q (w 0xef429a881e819b 0x33413d8413014e 0x73436f80b900d2 0x158c0f0828f10c2) (w 0x1ddc01980870022 0x153c08e825d0356 0xfac1da818b0002 0xb0405c40cd82ca)) (q (w 0x1ef205cc11d019a 0x129c11740cd87e2 0x4640668159108e 0x2e60b285550172) (w 0x181c2cc89b70475 0x2e4202811d049e 0x41a18846819b 0x284334865c8317))) (q (q (w 0x10b40c588470ac2 0x103c08c418b8002 0x62c05c8165039b 0xcc0b28555019a) (w 0x8840e04033834e 0xc6c4a940b98066 0x137412a899302e2 0xcc11084fb013a)) (q (w 0x47c08d8804813b 0x153c17d831b0502 0x129c23080a30232 0x2760198221013a) (w 0xefc206852d1349 0x2184369848b0786 0xba42db860f0c2e 0x24740cf811f0502)))) (q (q (q (w 0x254c0a2811b102e 0x13b404e8367061e 0x21c10883e31356 0x2e405181190176) (w 0x21e019822107d6 0x27601980bb11ed 0x294c3038a310eed 0x8840518211123a)) (q (w 0x21c04e811b0066 0x884051811907d6 0x185c39540338066 0x23dc39540878da6) (w 0xce01981a6813b 0x2e652d8807137d 0x215a066c2510239 0x52c121411b8ad2))) (q (q (w 0x5c6127811c82cb 0x2b41f880010e85 0x21c4e440ad8eaa 0x62e2968856810f) (w 0x4720cfc42d05c5 0xf943a241a78df6 0x7060568753052a 0x2b43a98a590529)) (q (w 0xf9452c874283c3 0x2b43a981e10e8a 0x5340f186a0815b 0x1a04277894f03d2) (w 0xed40e0414d906a 0x78610e811c8383 0x78e3fc80050f69 0x28c37a824d0229)))))) (q (q (q (q (q (w 0xf440c7871710f2 0x3cc1eb4115800a 0x19c405e834f134e 0x1ad435f8819106a) (w 0x29640e581e30aae 0x2f623e8509085a 0x268a079c14b0515 0x11943a1814b06de)) (q (w 0x1d43d88a0f023a 0x1a0436085d50e2e 0x1ad4093818f0b3e 0x29437a83d10abe) (w 0x16240a640758002 0x1ee44ba89bb10d2 0x1ad441a881900ea 0x1d600087b30abe))) (q (q (w 0xadc15a848106dd 0x7a435a883500ea 0x43d983d10abe 0x1d0c02c812280eb) (w 0x11416d87b90f62 0x129424f84ab042e 0x5d41228249136a 0x1e2414780e50ac2)) (q (w 0x1b042f986170f6a 0x1662af86b5106a 0x3960968129098d 0x10ec21b8533042e) (w 0x230c12289b51376 0x1adc40686c10c2e 0x51c2af86b5106a 0x10ec02141238292)))) (q (q (q (w 0x10c25085c28087 0xa5c16881db01f2 0x1b042f98123050a 0x1a8c35a88351032) (w 0x5240a3855f0d7a 0x10e266804281f3 0x6241ed8285052e 0x1ad440c814701f2)) (q (w 0x3e62af86bd0d46 0x85c142829d0085 0x3e41238249148a 0x1b0430b859f020e) (w 0x1af435186b51032 0xa7407240438abe 0x1a6c02285311196 0x230c33f84a110d2))) (q (q (w 0x10b410183db12de 0xf443d88043037a 0x405286f50f12 0x20d440c86b7101a) (w 0x2592021c55f0d6a 0x13b40c985150ae2 0x1104187804b01aa 0xb4452381db0716)) (q (w 0x63c2cf81070352 0x195c1008a6b050a 0x10c24f84610116 0x29437a87170e86) (w 0x157c35e86a30d6a 0x402c826f04fe 0x10e03a80a307a2 0x425586570229))))) (q (q (q (q (w 0x63a022c8351032 0x10c3dc80bd01ce 0x1ad402c826f008a 0x41e880750abe) (w 0x116098811c8087 0x472025c2370239 0x8f408e40598472 0x22e11f811c80eb)) (q (w 0x472051c0c10239 0x8cc08e40bd8186 0x30e126811c8183 0x47206ac1350239) (w 0x86c08e40e7845a 0x41e09b811c81f3 0x47208ac13b0239 0x8d408e4123827a))) (q (q (w 0x4a6458811c824f 0x472098c27b0239 0x25e408e413592ee 0x4ee453811c826f) (w 0x47209ec2650239 0x88424b4147912e 0x5d641e811c829b 0x4720c4c64d0239)) (q (w 0x21408e41a994e6 0x72e1ca811c810b 0x4720edc87b0239 0x88406741e994d6) (w 0x7e62d1811c819f 0x472101c2670239 0x1a4c08e421b84ae 0x206040811c843b)))) (q (q (q (w 0x47209fc13f0239 0x224c08e422185ae 0x8be170811c845b 0x472119ca610239) (w 0x6c08e406d80da 0x3e007811c8037 0x4720ebc1d70239 0x270c3e5411d8356)) (q (w 0x1eec01987b28357 0x155405a81aa846b 0x11840dc41ab8f5a 0x117427782c48373) (w 0x1f04259847a846f 0x47c2be821114e2 0x1eb417a82690456 0x29c43e08269102e))) (q (q (w 0x1d140b882110166 0x14c4242423984a6 0x184c43089670782 0x1eb427785b70c1e) (w 0x52c174802f05ea 0x1f0420280330f86 0x5c410880b314e2 0x11da11dc2530e8a)) (q (w 0x13bc242845b0966 0x52c08f82a30f92 0xcc3e182530e8a 0x1f04114861312ce) (w 0x1d140b8821114e2 0x22044b9422984a6 0x8a42db423d895a 0x5c401987c30296))))))) (q (q (q (q (q (q (w 0x8ec114c2530e8a 0x8e60b880b30472 0x46211dc0b302e1 0x13bc2428531077e) (w 0xcc3e1814d0f92 0x259c307886105d2 0x1f0411c814b0c26 0x5c4108823b057a)) (q (w 0x1f0c17482530e8a 0x91c30788a90066 0x1d140a581710422 0x53601987c304a6) (w 0x2cc11382690451 0x5c4108860f1152 0x5c41088247029a 0x1f0c12987450296))) (q (q (w 0xc1a0a6c7cd0066 0x1f0c277814b050a 0x26a416642278066 0x20dc2c084d3044e) (w 0x259c35184850a56 0x1f342cc85b70c26 0x8440a6853909de 0x89e01987c30296)) (q (w 0x89c0a688c9150d 0x1f32113c15f14a6 0x89c3e481c5019e 0x9dc0af814d14a6) (w 0x1f0c108814b03a2 0x45c04d40cf8066 0x9d410a86448137 0x185c41a814f04da)))) (q (q (q (w 0x19d4334866f017e 0x103c04d86df137e 0x1e343e284bf0232 0x1d1410888c9029a) (w 0x13bc04386f7019e 0x21e01780330f86 0x21c08c83a911b9 0x1bda043c1b30166)) (q (w 0x1f0a04dc6f50002 0x4ba000c2350002 0x4dc23b402b8056 0xdf41c388b8819f) (w 0x20642e781d2822f 0x7620a7c61b0c3e 0x20d433a89a7069e 0xd42e585d5061a))) (q (q (w 0x2a41ce41b383ba 0x53c0d98172838b 0x53e0e287a50fea 0xf6a0b9c1510f05) (w 0x20d440c867f034a 0x1eb402187bc834b 0x26ec3f587ae8367 0x87437a8285031a)) (q (w 0x20d438b8207027e 0x4fe2ce827d0d6a 0x6cc00183e70f5d 0x9f438b816d0086) (w 0x4fe2ad813f0e86 0x1ba0d9c27d02d9 0x218403f41d1868e 0x3c422a407f9152))))) (q (q (q (q (w 0x22442ec841101be 0x26d421a84310ca6 0x176c40d856113be 0x9cc13585cd0b96) (w 0x1e343e2832f01a6 0x1b4c3658675014e 0x29c4a1828f1472 0x9c43bb40df851e)) (q (w 0x12dc083847a81e3 0x7660f8888883a7 0x1e7a10ec80701a5 0x1d52113c38d072e) (w 0x246c05386e9035e 0xbd44148405044e 0x43a0d7c3a106fa 0x151c02d8417067a))) (q (q (w 0x11cc3a281970dbe 0xbd40d784dd000a 0xe5c1d083e5095e 0x22640b0405b871a) (w 0x74c239811f0ab6 0x12bc17a84dd0d3a 0x1154229840501ea 0x21341f2805b06fa)) (q (w 0xecc1d8825880b7 0x5860c787da81eb 0x16e1f683e500b6 0x5820cbc5d51219) (w 0x1f320b0c3ed07ca 0x89e26e81af87ca 0x17f443484810fdd 0x206441a86570cfe)))) (q (q (q (w 0x89c216855b0d6a 0x89e0b084af09ba 0x19fc2fe818307dd 0x60e41a8819085a) (w 0x3c63e6812101e1 0x57c07880b70305 0x16fc112855b0d6a 0x8442ad886b0d82)) (q (w 0x58402d83e503a6 0xbd4113847b023e 0x275424340b7895e 0x1ad42f9868102d6) (w 0x1f0c0a5855f0d82 0x3cc3f740f18e8a 0x3c400281c10243 0x11ec22d811f016e))) (q (q (w 0xbd411384730e9e 0x16e02d83e5095e 0x161205bc0630395 0x4c2078c10f024e) (w 0xaba093c57b05e2 0x7742fb828904b6 0x25cc00e8035029e 0x19a43128835024e)) (q (w 0xe34216844f0cea 0x1d4c07884050bca 0x11cc0e985410a8e 0x4440084dd0d3a) (w 0x1f643fa84af05ea 0xfc402d87cb07da 0x1b5400e403587ca 0x16fc1fc80b312e6)))))) (q (q (q (q (q (w 0x2cc216844f0cea 0x1a74239811f0a82 0x1f6425782f509ba 0xfc402d87cb07da) (w 0x2004202803507ca 0x1fb2078c3f100b6 0x211c40082130072 0x1f2c1f687d9076a)) (q (w 0xd41f283f100b6 0x942ce8886806b 0x16c25780f11002 0x9601a82f507e2) (w 0x159201ac1910fd9 0x77c32a405b870e 0x17d40928a010456 0x7b41bf84090b66))) (q (q (w 0x10b4315844f0282 0x206445487f50f4a 0x175433a80710b96 0x173440082130fda) (w 0x3c6059805101b2 0x264078805b0e0d 0x2cc028802d018a 0xdaa016c0250ffa)) (q (w 0x19c4df8019080a 0x1ff40e0870700c6 0x66c087405b804a 0x136c28c40c58766) (w 0x23ec0f884090856 0x1b9a078c387137e 0x1bf406280f11276 0x1e94231802d00b6)))) (q (q (q (w 0x1c42e886a31152 0x3642e685d50cea 0x943fe80b300a2 0x75c1348852805b) (w 0x19c08381f30e16 0x943fe87530e0e 0x3ac4df405b80a2 0x19c452d80c58112)) (q (w 0x188431185cf0b8a 0x3ae1c381ef0c3e 0x3b4074804d137d 0x1714044404d870e) (w 0x36405c85d101de 0xe1c07582b3009a 0x1c418e404d83de 0x75c08f816e8113))) (q (q (w 0x222074c78503de 0x173c33880af1382 0x9a4163861f0c46 0x1843d3809901d2) (w 0x16c02686e700ca 0x1443fa87a50f0a 0x13601680250ffa 0xac0fd807d0125)) (q (w 0x1302015c105025e 0xac0eb811f05ca 0xc942028a3b0dfe 0x241d9806b021e) (w 0x57c026802d0022 0x17c42e58819007a 0x312004c9c10ba2 0x194373838703e2))))) (q (q (q (q (w 0x17442e280090032 0x1c418e803d1382 0x1ff402887f50f4a 0x2c405480a7004a) (w 0x17ea004c0510b6a 0xcdc0dd821703ce 0x170449282470aea 0x127c32b402b8296)) (q (w 0x1e94161802b0fda 0x1c42e5881b0fea 0x2406c85d50cea 0x2601287fd00a2) (w 0x30c3d380a3019d 0x12dc05b8067020e 0xb402680090382 0x264e582f50022))) (q (q (w 0x24015c3ed0fb1 0x1c4054831c8013 0x172c33480d3015e 0x43c1b08220805b) (w 0x941d9822d0146 0xf432b802c809b 0x7e4239804d0f4e 0x1e9417a8461093e)) (q (w 0x440e587530fea 0xd401287fd0012 0x2400881cb0ea6 0xac4e580250ffa) (w 0x9a41b28752806b 0xf6402c81070cc6 0x152c1d183c50466 0x188c33a812a809b)))) (q (q (q (w 0xe942e985d5084a 0x13408780a701a6 0x1ff43fa87a50b82 0x1f2c01a8785004a) (w 0x1fb41f687d907ca 0x8ba026c303062a 0x5d44f183b3063e 0xbd4008804d0312)) (q (w 0xffc239404d804a 0x1a8c00482f5064e 0x943fe82c70c42 0x16e13480350f0a) (w 0x16c24f897d02d1 0x7bc163861f11b2 0x47c08382690ea6 0x151c1e2823300b2))) (q (q (w 0x1e1401287fd0a96 0x200202dc04d006a 0xb2030c46f0482 0x12c107814b07aa) (w 0x1f643fa87a500c2 0x9a4495402d8ffa 0x1fb43a981ef005a 0x943fe849f096e)) (q (w 0xf943e580350f0a 0x1e9c01e80a707da 0xbd40d4810f0146 0x2041ae889a805b) (w 0x18601282f503a6 0xc9c03082cf0ea5 0x1ff417a805b005a 0xd43c28009004a)))))))) (q (q (q (q (q (q (q (w 0xf943e583ed0fb2 0xb3c3c2402d809a 0x1f6401287fd006a 0x226a01ac9cb07da) (w 0x12dc0e9808106c2 0xbd401680350ea6 0x1d2016c009004a 0x13651980358792)) (q (w 0x15f401a405b86c2 0x54c2a4805b006b 0x9417a810703a6 0x9401a804c80b7) (w 0x65c33a403586c2 0xdf41c784550dce 0x1f6402d8753080a 0x7243f6404d87da))) (q (q (w 0x1341938303061e 0x13ac1f285e50f96 0x9417a8035022a 0xd8402d87530012) (w 0x152407388ce806b 0x18618181c8809b 0xe3c22a83630dcd 0x1794030832706fa)) (q (w 0x20043fe87d9080a 0x47c3f683e50f96 0xd4239847b08c2 0x2401282f5009a) (w 0x16c3a983ed005a 0x1360c88752806b 0x1f6401281910ff9 0x1fb402d875307da)))) (q (q (q (w 0xd64e58035093e 0x4ac3c280c30099 0x174c2ea86230cea 0x1e9406985c10586) (w 0x3042f087ed0fea 0xf943e5802d014e 0x1f2a016c0250ffa 0x1ff43f683e5009a)) (q (w 0xdd407a404d804a 0xc5402783270692 0xbd4008849f045e 0x13e1d9853d004a) (w 0x13c026810702a5 0xbd4016810f13c6 0x2601580350012 0x8a016c5fb0281))) (q (q (w 0x8e40c8835085a 0x20d440c842d10d1 0x172c5078008806b 0x1ff4011802a809b) (w 0x2410987ed004a 0x1341f287cb1002 0x13617383088057 0x7ac28a81a30559)) (q (w 0x16e2ca8230809f 0x159c29589230b09 0x4544c6858080c3 0x9f4008878109ce) (w 0xf9c02181aa80cb 0x1ac1f9834a80d7 0x2572035c3ed07ce 0x20d406d40818dd6))))) (q (q (q (q (w 0x27e2044c4ef0d02 0x34c2e5881b030e 0x9f415b840f016a 0x246430e40938f5a) (w 0x9a446682af0a6a 0x2242f54099851e 0xdea051c28f02ca 0xc8421184ff0106)) (q (w 0x239c105809b0636 0x15bc0c982f30526 0xdc11e84050ace 0x1f242ca805b12e6) (w 0x1c6c08f81150146 0xa3c2aa80330002 0x15042c0400182be 0x1374256859508ea))) (q (q (w 0x16c2028098806f 0xde3d6829b006e 0x7bc044861b0385 0xa3c01987c30f92) (w 0x2cc13882228107 0x58c345851e8113 0x1fc3d583210d06 0xba41e3845b0f5a)) (q (w 0x16c23d8475080a 0x22408f8a5309ba 0xcc3e182710166 0x22625c815f0b2a) (w 0x137423d83c7006d 0xfcc3df800300b6 0x12e4044814b02be 0x201bc0330f86)))) (q (q (q (w 0x101401281190132 0xfcc3df800300b6 0x1f0c044814b02be 0x76a000c0370066) (w 0x9c4066812901be 0x405684bb0b2a 0x613483f30f7e 0xfc43d680b50b5d)) (q (w 0x2c3bb40018002 0x244a000c5090002 0x13bc0f88387039a 0x243c0e688568017) (w 0x13bc00586df0f36 0x1f0c38d85830ace 0x166400087c90066 0x21c13e400b829a))) (q (q (w 0x2e05687bf0016 0x1bdc487829f038d 0x4f40ec86de806f 0x1c6c04384ef006e) (w 0x1f0c00087c9015a 0x1efc0a685990066 0x2e035800b080a 0x20a01bc18b0d51)) (q (w 0x2b400587770296 0x2e00080330f86 0x16e1f980930f7d 0x20e00584bf0251) (w 0x16c09d81070109 0x2c06680010106 0xcac16f405b87e2 0x1b4c13c804f0b26)))))) (q (q (q (q (q (w 0x206c30b86a30c36 0x83c3e082450c26 0x22c02c81b7020e 0x1e343e280df0436) (w 0x1f0c3e484ef0e36 0x1efc14780cd0066 0x1ddc000800b0b2e 0x2242027c05b0b32)) (q (w 0x20340f5869f04f2 0x83424684c70556 0x117427786cb0656 0x1f0414782af10e2) (w 0x1e343e2811f020e 0x1efc3bb80330f86 0x11d2041c1b704d2 0x9e41914089896a))) (q (q (w 0x83404487c10133 0x188434088350d46 0xc4157852b0c36 0x1e343e28137051e) (w 0x33401987c309de 0x1a8c10680988063 0x186c3108681106a 0x1174277828f055e)) (q (w 0x24c1e5847a8113 0x1f1404487c1096a 0xc401987c30f1a 0x15e438d81310106) (w 0x165c3df804f04d2 0x2c02d85990eee 0x27fa000c0010f92 0x21c000400b8176)))) (q (q (q (w 0x1ddc48381188063 0x2b2000c0010062 0x9f402c40318302 0x16e2a48058809f) (w 0x1b2041c1070159 0x1bcc056406d8b3a 0xd14002819c810f 0x19cc008833b067e)) (q (w 0xb243d34089857e 0xd14044820b07d6 0x19cc008833f0676 0x24e25e80ac8113) (w 0x38204cc10903c5 0x440b6409b843e 0x10e00280428147 0x9a020c28f0081))) (q (q (w 0x7fc056402785b2 0x11602280ac814f 0x2b2054c1f70159 0x81c05640b7840a) (w 0x33625a80ac818b 0x2b2067c4bf0159 0x12dc05640d98962 0x37e25580ac81b7)) (q (w 0x2b2061c0c30159 0x17c056406980d2 0x18e03180ac80bf 0x2b206ac0d50159) (w 0x55c05640e182aa 0x3a609980ac81cf 0x2b2075c1390159 0x5e4056406780ce))))) (q (q (q (q (w 0x3be0bb80ac81db 0x2b2078c17f0159 0x57c0ad40ad82f6 0xfe0cc803e81eb) (w 0x6a083c08308ed 0xd3c261401b8186 0xf441f68056821f 0xf8208cc7cd0fb6)) (q (w 0xbcc29d84430636 0xbe4064847b08ea 0x19d4300412588f6 0x9d450e852d106a) (w 0x24e417585cb0baa 0x1944521800b1046 0xb32005c0b50422 0x10d414641278186))) (q (q (w 0x1b4434480548253 0xc54073849280ab 0x4c00b80888257 0x3a423a400d801a) (w 0xdfc219401389ce 0x47c0a280ee802f 0x2dc0348030825f 0x4ce05b86de8263)) (q (w 0x4de230849f0401 0x216c00b840706d1 0x6444a80ca802f 0xccc2fb40198022) (w 0x4e620b800c8197 0x19c06d80eb0061 0x132426284ce827b 0x516218825e8283)))) (q (q (q (w 0x1b442ea8671002d 0x59c3ec40178da6 0x154c18c414d87d6 0x54e0358800829f) (w 0x5360a683e9029a 0x414373821d137d 0x2cc0a6809d0dfe 0xf7c131409d8ffa)) (q (w 0x1e040c981030202 0xbec22180e106f2 0x4dc143806f0026 0x37c2a987e508c2) (w 0x24e2080c0110622 0x2e059800b074e 0x4020aac0b30439 0x227448f86ff0016))) (q (q (w 0x1e943fa814d013a 0x22204ec8010fb2 0x3ac0c981018136 0x1e40ae80ad01d2) (w 0x41405b809500fa 0x1b9c383837d01b6 0x1bfc4df84550fca 0x53448f81550016)) (q (w 0x227400887a50fea 0x200404e87d90ffa 0x1a040a180f6812b 0x172c2e888a91036) (w 0x29b204ec2110b9a 0x11543f2837d01b2 0x1fd43d281550016 0x3141f287bb029a))))))) (q (q (q (q (q (q (w 0x1f6440082a9003a 0x28243c2400b812a 0xa41a682dc812b 0x20141de83c308aa) (w 0x175445488610cea 0x252014c0bb0b9a 0xb941de400b8016 0x2342e6802910c2)) (q (w 0x113c22a8431132e 0xa605d8155134e 0x2ec03f85cd1485 0x1e9401487ba80ff) (w 0x29c2014c14d0fea 0x2364548861120a 0xf943ec80290ff9 0x196c3cd40298016))) (q (q (w 0x23415c40ad8022 0x28c05687e50dce 0x53405d807f04d2 0x2c400801d0f0a) (w 0x7601483e50f76 0xa842ea82750195 0x122433a80bf0532 0x7437f8435132a)) (q (w 0x1f643d287f5029a 0x2e1f287bb0016 0x54c00582a90129 0x7600881928017) (w 0x3ea014c0110f01 0x44165407f8022 0x2560088202811b 0x1b200fc011003d)))) (q (q (q (w 0x44007406d8022 0x4600881b2801f 0x5ca005c3eb0015 0x11c01840a39412) (w 0x274507404781da 0x104420485f50166 0x1ac3ec87f50f4a 0x1984401409d9002)) (q (w 0xc1404080550a5a 0x1f6404e8055885a 0x2c3e5880100d6 0x20041a5802b0fca) (w 0x200410987ed0016 0x2063fe800b0f96 0x2874011867904c1 0x1e9421688a508ba))) (q (q (w 0x1ac3ec80550fea 0x1f6421689af1002 0x1f9433e880100d6 0x1f2c400834b0056) (w 0x114413c409d8016 0x13bc08d40ad8706 0x1ac3ec842d0ffa 0xac3f280ad013a)) (q (w 0x20403587d9085a 0x84c3f684ef0696 0x1ff400587cb1002 0x22a41d781828057) (w 0x2cc06985cd0b96 0x1f9400587cb0422 0x1f92040c02b004a 0x1eec0128081021a))))) (q (q (q (q (w 0x2c3e5802b12d6 0x54c3ec402b8fda 0x84c400402b8056 0xae00587cb0056) (w 0x20640083ed0695 0x283a04ec0a70039 0x43e640ad8b96 0x2ee015800b0003)) (q (w 0x20d433a88c50059 0x20842e585d5037e 0x283c1368275054e 0x10b41f180b30cfa) (w 0x2c06e80a30176 0xfcc015400b8056 0x18c044400b8016 0x1cc33f402d80ce))) (q (q (w 0x19e2168819006a 0xbc3bc877d015a 0x2c05d85090066 0x282401583f30056) (w 0xfc41f981bc8017 0xe6c006402b8362 0x13cc218858c80e7 0x2b60be87ee8147)) (q (w 0x1ef2005c99b0015 0x1ac3e640b380d6 0x276054809c8177 0x1e1a05fc2830fb5) (w 0x107409c40cb8342 0x37605d87be81b3 0x7441bc84450205 0x2643e240e980de)))) (q (q (q (w 0x296400280b281d7 0x822059c18f01ba 0xfc02040ed8ff2 0x2fa020c0a1051e) (w 0x2b424f83ed0cae 0x6c2af86b501e6 0x6bc076878707a2 0x3ac10440a18016)) (q (w 0x9f4061813481d7 0x36c46780eb0342 0x2841f28083076a 0x242c0d040eb8016) (w 0x3b600287c9076a 0x3448d80c1001d 0x35c02881f501b2 0x65403b86df020a))) (q (q (w 0x7a408f81230052 0x11842f0849f026e 0x3b413e80ab015a 0x1754312818d0dee) (w 0x1f242af86c10be6 0x141f280eb004a 0x37400582f50142 0x24050800507ca)) (q (w 0xe400040098016 0x261f88008801b 0x2c13e80850239 0x10c422488e0801f) (w 0x822012c4ef00ba 0x17652c80090f6a 0x1ef40058009027d 0x17452c80090eea)))))) (q (q (q (q (q (w 0x2a409e80c68143 0x7840458009003a 0x30c041804b01f2 0x36c00940a98016) (w 0x1ef413e81350152 0x2c00480830186 0x2a600487bc8027 0x7a403b808f01e9)) (q (w 0x4140fc83750a02 0xa1c0e88137093e 0x1b743d6846100de 0x9448680430f66) (w 0x1bd423184090822 0x1b042ea86b5031a 0x4c2af86bd0d46 0x1743ba80a90f72))) (q (q (w 0x2c1f180090142 0x113402988fe804b 0x1c405789c1089e 0x1afc2ea8671004a) (w 0x1dd4009855f0d82 0x241f187b50f72 0x4e52c80a100ba 0x13740fe85470249)) (q (w 0x5643e580831002 0x9600587fd095e 0x10c42ff834d1419 0x26c4207844f08aa) (w 0xd4a029c28f03ca 0x185c2ea85ad136a 0x14c33a82150c4a 0x1bfc14787f5004a)))) (q (q (q (w 0x243dd840f0252 0x20040058010804b 0xf8c01287850ffa 0x4c00487bb016a) (w 0x34c0c380e28023 0x19d442d8112804b 0x34c2e985d50c46 0x14c1bf814480a7)) (q (w 0x1e1414789b1016a 0x14e3fa80090f76 0x41c09a827d1001 0x19ac43085ab05d2) (w 0x4c420786e7137e 0x20c00487bb0186 0xf8c029800b01b6 0x13d2029c0110026))) (q (q (w 0x34c00b85cb1036 0x110c00c4017886a 0x2c23b81f905e6 0x2400b87ba8033) (w 0x1c421440178fea 0x19c410685ab13ca 0x188c41a88610b9e 0x26c430d861d0c3e)) (q (w 0x1e140f7828f0386 0x4402987f508c6 0x17600980090f76 0x92037c31f07c1) (w 0x127c012c7ed0296 0x15242a581e10032 0x142400487bb0a7e 0x6e401240198016))))) (q (q (q (q (w 0x9600487bb081e 0xaec273853700c9 0x2c13e80090052 0x108c277803680cb) (w 0x19407480ff0fda 0x940648089013e 0x6403a804b1316 0x41413e8509088e)) (q (w 0x1bfc3e580b90dce 0x1eec05a840f002e 0x7200cc00b0012 0x1f403c801d8202) (w 0x13bc01b84230206 0xa406480e90fda 0x41400c81150246 0x42440087cb00ba))) (q (q (w 0x1bfc05c86e70a12 0x1eec05a840f002e 0xf8c00880530012 0x32008c00b0026) (w 0x2411a877507d6 0x2006c02f0aaa 0x34009c10907d6 0xe43d6400d8022)) (q (w 0x5e00883eb0012 0xfac00b88d30001 0x42400040178022 0x1ecc46987c28033) (w 0xcc00483eb002e 0xd640cf40178022 0x20c00783eb0f5a 0x244ba80cd02e2)))) (q (q (q (w 0x3e00580330a12 0x8d41f581910f59 0x1dd400785550012 0x3400b80130012) (w 0x2c025400d8022 0x460058058801f 0x22a009c00b02e1 0x2c05e40178016)) (q (w 0xde00581e0804b 0x9f2025c00b01f1 0x2c09d40538016 0xe005800280b3) (w 0x51a02ec00b034d 0x2c04240658016 0x1de00581da80eb 0x8b203cc00b0129))) (q (q (w 0x2c036407d8016 0x20e005811c80db 0x30a042c00b027d 0x2c027408b8016) (w 0x16e005805a809f 0x112047c00b01a9 0x2c00d40458016 0x2e00581268037)) (q (w 0x240068a590f5d 0x2541f587d8812b 0x3400a4095801a 0x3404a87bf0012) (w 0x15a00ac3e7001b 0x54006800900d6 0x79c0ef85f88013 0x560218056801b))))))))) (q (q (q (q (q (q (w 0x10e048839300e5 0x1ae3e5818d0ded 0x1ad441a81410411 0x50401f40738ab6) (w 0x189441a81c3055e 0x156c14786c10d6a 0xf8c1f287bb007f 0x24401f87ca8123)) (q (w 0x28143bb403f87c6 0xbac506403f807e 0x246139826b1122 0x25630f85cf1259) (w 0x254158824b0121 0x24f440d88350b5e 0x26c405a84890862 0x1fd43f287d9051e))) (q (q (w 0x241f1803f00e6 0x13a201fc03f0432 0x14c03285850b3a 0x22c04340738012) (w 0x29c02280ee810f 0x167400540918116 0x5a005c053018a 0x1140234095811e)) (q (w 0x132023c2a50052 0x13622e895d06da 0x9604480250129 0x152c06f8a21029d) (w 0x13c03b805b0f66 0xf44c58313009a 0x1e243da87b10116 0x16e00487b900a6)))) (q (q (q (w 0x5e04789dd002d 0x22401b89dd0021 0x1ee4038805b002e 0x1a0441a8671010a) (w 0x156c37a86b50d7e 0xf943de8053031a 0x92008c03f0116 0xf943d7401780fa)) (q (w 0x240018011004b 0x39c0434011804a 0x24c023402580c6 0xde04580c50016) (w 0x39c27689b901e1 0x11e03180df0256 0x3a008ca590021 0xa402284e3111a))) (q (q (w 0x14c045859d0016 0x39c070801c801f 0xc40788045011e 0x174063401d8116) (w 0x14c025809b009e 0x12e06f801c808b 0x4ca027c0110f99 0x37c023801d070e)) (q (w 0x1c402687c3005a 0x1f400b87c9007a 0x1e340278053001e 0x1ac001808b0f8a) (w 0x1ad441a86810f7e 0x1af435186bf0ce2 0xfc00887c10ab6 0x4600881ab0012))))) (q (q (q (q (w 0x10140e3401d9002 0x149c0e784ed00f2 0x1a41d0818501e2 0x1674062808b0126) (w 0xb60058285001e 0x107420b839300f5 0x6d4021403d81b2 0x1942c381d50ade)) (q (w 0x1c02f803d003e 0x22c0298017030a 0x3c005859d018a 0x1c24487ba800f) (w 0xa1437f810b086a 0x1f64005800f00da 0xa7c24440078116 0x1bfc21a83e50f76))) (q (q (w 0x874227400b8fb2 0x12c3f6400f881e 0x1c1c31a8237003f 0x19ac03889bf089a) (w 0x1e9432788610d02 0x2421887e50fea 0x8dc028801e807b 0x19a42ea868101a2)) (q (w 0x7e00487e50cea 0x6b403a806f0061 0x45c04b802901fa 0x1b9c3838105011a) (w 0x7c22a89bf06fa 0xbac1d1844d0c6a 0x1e9401e85ab077a 0x27420787e50fea)))) (q (q (q (w 0x1f2c00784310846 0x2d400480530116 0x2c1f287bb008a 0x1f2c3ec80070ffa) (w 0x4401f808b003a 0x2400887d90006 0xc00083eb0007 0x26402080ca8003)) (q (w 0xe08483e307a2 0x15840ac828f05a5 0x421680030f0a 0x8d2003c3f10007) (w 0x15541e880190072 0x18ec0008003000e 0xb408540038006 0x4216803700da))) (q (q (w 0x6c40040078116 0x5c01280068017 0xf44045800b00a6 0x48440040078002) (w 0xa9c058810e801f 0x72433481c50586 0x1fd43f6814b00ce 0x3e216800f000a)) (q (w 0x1437f807f0dcd 0x1ad4486835100a6 0x3c25281a50b96 0x544003842d014a) (w 0x52003c0010006 0x4243dd800f87a2 0xc01780070002 0x1f9401d87e6800f)))))) (q (q (q (q (w 0x4bc41640118012 0x253c36786851302 0x19e4277842d00c2 0x8406840158046) (w 0x18b405b8015004e 0x104447d863f0dce 0x172c3348063080a 0x13bc02a8023033e)) (q (w 0x14c00b83b5085a 0x22c16187f50f4a 0x10140394015800a 0x2740cf83390ae2) (w 0x3c404884ed1492 0x22c06f80630256 0x142400a87ed01ce 0x140458053002e))) (q (q (w 0x41e880110016 0x2e1f88003000e 0xd42fe80a301c9 0xeb44068819106a) (w 0xa5c29685310756 0x1adc35a8149037e 0xd44431884912de 0xf8c1e880111002)) (q (w 0x340884015885a 0x4b4298848d0c6e 0x232c14e81490616 0x19fc2fe83d70d36) (w 0x206441a88c3006a 0x361f18191085a 0x19a44e0845f0091 0x714161800d0b96)))) (q (q (q (w 0x1fd4006c3e3085a 0x2c0038015000a 0x1600083d10022 0x6443ee87e90019) (w 0x1c00280330016 0x33a002c0090002 0x166402c80830322 0x3c3dd82350026)) (q (w 0xf44084805700a6 0xc00385090002 0xaa001c009000a 0x405f87d907a2) (w 0xe1f380018006 0xe00180bb0001 0x161e880810001 0xf4422380b30231))) (w 0xc00280030002 0x107e6 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h11 h12 h14 h16 h27 h28 h36 h44 h52 h58 h59 h62 h63 h64 h100 h108 h122
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2675589 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4165 u62 62),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1222,(R u101 Z2311 101),Z3546⟩,⟨Z336,Z1541,Z2613,Z3784⟩,⟨Z774,Z1763,Z2851,(R Z3979 u62 62)⟩,⟨Z1041,Z2021,(R Z3206 u122 122),Z4074⟩⟩,⟨⟨(R u1 Z39 1),Z1288,(R Z2379 u78 78),Z3617⟩,⟨(R u65 Z440 65),(R u63 Z1573 63),Z2677,Z3828⟩,⟨Z894,(R u108 (R u100 Z1855 100) 108),Z2907,Z4001⟩,⟨(R u21 Z1083 21),(R u100 Z2056 100),Z3308,Z4095⟩⟩,⟨⟨(R u1 Z92 1),(R u27 Z1352 27),Z2417,Z3668⟩,⟨Z495,Z1644,Z2700,Z3864⟩,⟨Z932,(R u101 Z1895 101),(R u121 Z2939 121),Z4021⟩,⟨(R u21 Z1141 21),(R Z2142 u58 58),Z3341,Z4125⟩⟩,⟨⟨(R u100 Z174 100),(R u85 Z1481 85),(R u121 Z2516 121),Z3722⟩,⟨Z656,(R u101 (R u65 Z1692 65) 101),Z2793,Z3909⟩,⟨Z990,(R u101 Z1939 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4041⟩,⟨Z1191,Z2222,Z3488,Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1227,(R u14 Z2333 14),Z3569⟩,⟨(R Z379 u16 16),(R u63 Z1557 63),Z2630,Z3791⟩,⟨Z823,(R Z1787 u36 36),Z2859,Z3984⟩,⟨(R u85 Z1064 85),(R Z2034 u36 36),(R u63 Z3227 63),Z4081⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1312 u28 28) u58 58),Z2386,Z3632⟩,⟨(R u14 (R u12 Z460 12) 14),Z1606,Z2682,Z3832⟩,⟨Z899,(R u37 Z1873 37),Z2911,Z4006⟩,⟨(R u85 Z1106 85),(R u57 Z2074 57),Z3317,(R Z4099 u62 62)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),Z2437,Z3691⟩,⟨Z551,Z1652,(R u37 (R u21 Z2720 21) 37),Z3880⟩,⟨(R u27 Z944 27),(R u101 (R Z1904 u69 69) 101),(R u121 Z2943 121),Z4026⟩,⟨(R u85 Z1156 85),(R u108 Z2156 108),Z3408,Z4129⟩⟩,⟨⟨(R u100 Z186 100),Z1500,(R (R Z2563 u52 52) u58 58),Z3758⟩,⟨(R u14 Z688 14),Z1712,Z2802,(R Z3916 u62 62)⟩,⟨(R (R Z1011 u28 28) u52 52),(R u37 Z1959 37),(R u63 (R u57 Z3117 57) 63),Z4045⟩,⟨Z1196,(R u108 Z2255 108),Z3505,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 (R u27 Z1239 27) 57),(R u14 Z2344 14),Z3575⟩,⟨Z402,(R u63 Z1562 63),Z2642,Z3816⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1799 100),Z2875,Z3991⟩,⟨(R u85 Z1073 85),Z2045,(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4085⟩⟩,⟨⟨(R u65 Z66 65),Z1325,(R u63 Z2390 63),Z3641⟩,⟨(R u14 (R u12 Z470 12) 14),(R (R (R Z1631 u16 16) u28 28) u64 64),Z2686,Z3841⟩,⟨Z920,(R u37 Z1878 37),(R u57 Z2926 57),Z4010⟩,⟨(R u85 Z1110 85),(R u121 Z2096 121),Z3325,Z4116⟩⟩,⟨⟨Z141,Z1435,(R (R Z2459 u16 16) u64 64),Z3708⟩,⟨(R (R (R u12 (R Z587 u11 11) 12) u16 16) u44 44),Z1656,(R u101 (R u85 Z2746 85) 101),Z3885⟩,⟨(R u27 Z956 27),(R u37 Z1908 37),(R u121 Z3028 121),Z4030⟩,⟨(R u85 Z1167 85),Z2170,Z3436,Z4134⟩⟩,⟨⟨(R u14 Z262 14),(R u14 Z1512 14),Z2586,Z3762⟩,⟨(R (R u14 Z693 14) u16 16),(R Z1735 u36 36),Z2812,Z3964⟩,⟨Z1017,(R u37 Z1970 37),(R u121 Z3138 121),Z4065⟩,⟨Z1201,(R u108 (R u100 Z2263 100) 108),Z3512,Z4154⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 (R u27 Z1251 27) 57),Z2367,Z3613⟩,⟨Z406,(R u63 Z1569 63),Z2646,Z3824⟩,⟨(R u85 (R u65 Z868 65) 85),Z1811,(R (R Z2885 u52 52) u64 64),Z3997⟩,⟨(R u21 Z1078 21),(R u100 Z2050 100),Z3303,Z4090⟩⟩,⟨⟨(R u65 Z71 65),(R Z1337 u122 122),Z2395,Z3651⟩,⟨(R u12 Z474 12),Z1637,(R u100 Z2690 100),Z3860⟩,⟨Z925,(R u101 Z1889 101),(R u121 Z2935 121),(R Z4014 u62 62)⟩,⟨(R u21 Z1130 21),Z2135,Z3333,Z4120⟩⟩,⟨⟨(R u12 Z155 12),(R (R Z1445 u76 76) u91 91),Z2485,Z3716⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u37 (R u1 Z1666 1) 37),(R Z2777 u62 62),Z3901⟩,⟨Z981,(R u37 Z1913 37),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4036⟩,⟨Z1180,(R (R (R Z2194 u11 11) u44 44) u59 59),Z3447,Z4138⟩⟩,⟨⟨Z331,Z1530,(R Z2592 u122 122),Z3775⟩,⟨Z740,(R u100 Z1754 100),Z2829,Z3972⟩,⟨Z1037,(R u101 Z2000 101),Z3199,Z4070⟩,⟨Z1214,(R u37 Z2287 37),Z3524,(R Z4158 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1223,(R u101 Z2320 101),Z3563⟩,⟨Z346,Z1544,(R (R Z2615 u52 52) u59 59),Z3786⟩,⟨Z775,Z1765,(R Z2853 u127 127),Z3981⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2025,(R Z3207 u122 122),Z4075⟩⟩,⟨⟨(R u1 Z40 1),Z1293,Z2382,Z3618⟩,⟨(R u65 Z443 65),Z1582,Z2678,Z3829⟩,⟨Z896,(R u108 (R u100 Z1858 100) 108),Z2908,Z4002⟩,⟨(R u21 Z1085 21),Z2064,Z3309,Z4096⟩⟩,⟨⟨(R u1 Z100 1),(R (R (R u27 Z1363 27) u28 28) u59 59),Z2421,Z3670⟩,⟨Z505,Z1647,(R u37 (R u21 Z2710 21) 37),Z3866⟩,⟨Z934,(R u101 Z1896 101),(R u121 Z2940 121),Z4023⟩,⟨(R u21 Z1143 21),(R (R Z2143 u44 44) u58 58),Z3351,Z4126⟩⟩,⟨⟨(R u100 Z177 100),(R u85 Z1490 85),Z2541,Z3724⟩,⟨Z660,(R u101 (R u65 Z1698 65) 101),Z2794,Z3910⟩,⟨Z992,(R u101 Z1940 101),(R u108 Z3097 108),Z4042⟩,⟨Z1193,(R u108 Z2250 108),Z3491,Z4144⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1228,(R u14 Z2336 14),Z3570⟩,⟨Z389,(R u27 Z1558 27),Z2636,Z3792⟩,⟨(R (R Z825 u76 76) u78 78),(R Z1788 u36 36),Z2862,Z3987⟩,⟨(R u85 Z1066 85),(R u100 Z2042 100),(R u63 Z3231 63),Z4082⟩⟩,⟨⟨(R u65 Z62 65),(R (R Z1314 u28 28) u58 58),Z2387,Z3633⟩,⟨(R u12 Z462 12),(R (R Z1627 u16 16) u28 28),(R u100 Z2683 100),Z3833⟩,⟨Z901,(R u37 Z1874 37),(R u57 Z2923 57),Z4007⟩,⟨(R u85 Z1107 85),(R u57 Z2076 57),Z3318,(R Z4100 u62 62)⟩⟩,⟨⟨(R u65 Z126 65),(R (R u27 (R Z1367 u11 11) 27) u59 59),(R (R Z2456 u44 44) u64 64),Z3694⟩,⟨Z556,Z1653,(R u101 (R u85 Z2736 85) 101),Z3881⟩,⟨(R u27 Z945 27),Z1905,(R u121 Z2944 121),Z4027⟩,⟨(R u85 Z1157 85),(R u108 Z2158 108),Z3432,Z4130⟩⟩,⟨⟨(R Z188 u76 76),(R u14 Z1503 14),(R (R Z2565 u52 52) u58 58),Z3759⟩,⟨(R u14 Z689 14),Z1729,Z2803,Z3961⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 Z1960 37),(R u63 (R u57 Z3118 57) 63),Z4046⟩,⟨Z1197,(R u108 (R u100 Z2257 100) 108),Z3508,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z1242 57),(R u14 Z2347 14),Z3577⟩,⟨Z403,(R u63 Z1563 63),Z2643,Z3817⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1800 100),(R (R Z2880 u52 52) u64 64),Z3992⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2047,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4086⟩⟩,⟨⟨(R u65 Z67 65),Z1328,Z2391,Z3644⟩,⟨(R u14 (R u12 Z471 12) 14),(R (R (R Z1632 u16 16) u28 28) u64 64),(R u100 Z2687 100),Z3854⟩,⟨Z922,(R u37 Z1879 37),(R u57 Z2927 57),Z4011⟩,⟨(R u85 Z1111 85),(R u121 Z2100 121),Z3327,Z4117⟩⟩,⟨⟨(R u12 Z146 12),Z1438,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3712⟩,⟨(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),Z1657,Z2753,Z3886⟩,⟨Z959,(R u37 Z1909 37),(R u121 Z3039 121),Z4031⟩,⟨(R u85 Z1168 85),Z2181,Z3437,Z4135⟩⟩,⟨⟨Z286,(R u14 Z1514 14),(R Z2588 u122 122),Z3763⟩,⟨(R (R u14 Z694 14) u16 16),(R u100 Z1750 100),(R u63 Z2814 63),Z3968⟩,⟨Z1020,(R u37 Z1972 37),(R u121 Z3150 121),Z4066⟩,⟨Z1202,(R u108 (R u100 Z2266 100) 108),Z3515,Z4155⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z1268 121),Z2369,Z3614⟩,⟨(R u1 Z415 1),(R u27 Z1570 27),Z2674,Z3825⟩,⟨(R u85 (R u65 Z873 65) 85),(R u108 (R u100 Z1846 100) 108),Z2889,Z3998⟩,⟨(R u21 Z1079 21),Z2053,Z3304,Z4092⟩⟩,⟨⟨Z87,(R Z1338 u122 122),(R u63 Z2399 63),Z3661⟩,⟨(R u12 Z475 12),Z1639,Z2691,Z3861⟩,⟨Z927,(R u101 Z1890 101),(R u121 Z2936 121),Z4017⟩,⟨(R u21 Z1131 21),(R (R Z2138 u44 44) u58 58),Z3335,Z4121⟩⟩,⟨⟨(R u12 Z158 12),(R u21 Z1449 21),Z2488,Z3718⟩,⟨Z618,(R u37 (R u1 Z1672 1) 37),(R Z2778 u62 62),Z3905⟩,⟨(R Z983 u91 91),(R u37 Z1914 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4037⟩,⟨Z1182,(R (R (R Z2195 u11 11) u44 44) u59 59),Z3452,(R Z4139 u62 62)⟩⟩,⟨⟨Z333,Z1533,(R Z2593 u122 122),Z3776⟩,⟨(R (R Z747 u11 11) u16 16),Z1755,Z2838,Z3973⟩,⟨Z1038,Z2009,Z3200,Z4071⟩,⟨Z1216,(R u37 Z2291 37),Z3525,(R Z4159 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1225,Z2329,Z3564⟩,⟨(R Z349 u69 69),Z1553,(R (R Z2616 u52 52) u59 59),Z3787⟩,⟨Z811,Z1782,(R Z2856 u127 127),Z3982⟩,⟨(R u85 Z1060 85),Z2026,(R Z3209 u122 122),Z4076⟩⟩,⟨⟨(R u1 Z43 1),(R (R Z1310 u28 28) u58 58),Z2383,Z3619⟩,⟨(R u65 Z450 65),Z1587,(R u100 Z2679 100),Z3830⟩,⟨Z897,(R u108 (R u100 Z1862 100) 108),Z2909,Z4003⟩,⟨(R u85 Z1103 85),(R u57 Z2067 57),(R Z3311 u127 127),Z4097⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),Z2426,Z3689⟩,⟨(R (R Z506 u76 76) u78 78),Z1650,(R u37 (R u21 Z2716 21) 37),Z3868⟩,⟨Z936,(R u101 Z1898 101),(R u121 Z2941 121),Z4024⟩,⟨(R u21 Z1144 21),(R u108 Z2147 108),Z3395,Z4127⟩⟩,⟨⟨(R u100 Z180 100),(R u85 Z1493 85),Z2551,Z3737⟩,⟨(R (R Z669 u69 69) u78 78),(R u101 (R u65 Z1703 65) 101),Z2796,Z3913⟩,⟨Z995,(R u101 Z1941 101),(R Z3100 u122 122),Z4043⟩,⟨Z1194,(R u108 (R u100 Z2251 100) 108),Z3496,Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1231,Z2340,Z3572⟩,⟨Z400,(R u27 Z1559 27),Z2639,Z3810⟩,⟨Z830,(R u100 Z1796 100),Z2863,Z3988⟩,⟨(R u85 Z1068 85),(R u100 Z2043 100),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4083⟩⟩,⟨⟨(R u65 Z63 65),Z1316,(R u63 Z2388 63),Z3635⟩,⟨(R u12 Z463 12),(R (R Z1628 u28 28) u64 64),Z2684,Z3835⟩,⟨Z903,(R u37 Z1875 37),(R u57 Z2924 57),Z4008⟩,⟨(R u85 Z1108 85),(R u57 Z2080 57),Z3321,Z4114⟩⟩,⟨⟨(R u65 Z128 65),Z1431,(R (R Z2457 u16 16) u44 44),Z3696⟩,⟨(R (R Z562 u76 76) u91 91),Z1654,(R u101 (R u85 Z2742 85) 101),Z3882⟩,⟨Z946,(R u37 Z1906 37),(R (R u121 Z2945 121) u122 122),Z4028⟩,⟨(R u85 Z1159 85),Z2161,Z3433,(R Z4131 u62 62)⟩⟩,⟨⟨Z247,(R u14 Z1506 14),(R (R Z2567 u52 52) u58 58),Z3760⟩,⟨(R u14 Z690 14),Z1732,Z2806,Z3962⟩,⟨(R (R Z1014 u28 28) u52 52),(R u37 Z1961 37),(R u57 Z3124 57),Z4047⟩,⟨Z1199,(R u108 (R u100 Z2260 100) 108),Z3509,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1245 57),Z2358,Z3578⟩,⟨Z404,(R u27 Z1565 27),Z2644,Z3820⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1801 100),(R (R Z2881 u52 52) u64 64),Z3995⟩,⟨Z1076,(R u100 Z2048 100),Z3301,Z4087⟩⟩,⟨⟨(R u65 Z69 65),Z1331,(R u63 Z2392 63),Z3645⟩,⟨(R u14 (R u12 Z472 12) 14),Z1634,Z2688,Z3858⟩,⟨Z923,(R u37 Z1882 37),(R u57 Z2928 57),Z4012⟩,⟨(R u85 Z1112 85),Z2117,Z3328,Z4118⟩⟩,⟨⟨(R u12 Z149 12),(R (R Z1441 u76 76) u91 91),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3713⟩,⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),Z1658,Z2765,Z3898⟩,⟨Z969,(R u37 Z1910 37),Z3052,(R Z4032 u62 62)⟩,⟨(R u85 Z1169 85),(R (R Z2191 u44 44) u59 59),Z3439,Z4136⟩⟩,⟨⟨Z289,(R u14 Z1517 14),(R Z2589 u122 122),Z3764⟩,⟨(R (R u14 Z695 14) u16 16),(R u100 Z1752 100),(R u63 Z2815 63),Z3970⟩,⟨Z1022,(R u101 Z1987 101),Z3192,Z4068⟩,⟨Z1206,Z2276,Z3517,Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z1271 121),Z2372,Z3615⟩,⟨(R Z429 u11 11),(R u63 (R u27 Z1571 27) 63),Z2675,Z3826⟩,⟨(R u85 (R u65 Z875 65) 85),(R u108 (R u100 Z1849 100) 108),Z2903,Z3999⟩,⟨(R u21 Z1080 21),(R u100 Z2054 100),Z3305,Z4093⟩⟩,⟨⟨Z88,(R Z1339 u122 122),Z2400,Z3663⟩,⟨(R u14 Z476 14),Z1641,(R u100 Z2692 100),Z3862⟩,⟨Z929,(R u101 Z1892 101),(R u121 Z2937 121),Z4019⟩,⟨(R u21 Z1133 21),(R (R Z2140 u44 44) u58 58),Z3337,(R Z4122 u62 62)⟩⟩,⟨⟨(R Z164 u36 36),(R u21 Z1461 21),(R u57 Z2490 57),Z3719⟩,⟨(R u14 Z625 14),(R u37 (R u1 Z1677 1) 37),Z2790,Z3907⟩,⟨(R Z988 u91 91),(R u101 Z1934 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4039⟩,⟨Z1187,(R (R Z2196 u11 11) u59 59),Z3458,Z4141⟩⟩,⟨⟨Z334,Z1537,Z2594,Z3780⟩,⟨Z767,Z1756,Z2839,Z3976⟩,⟨Z1039,Z2011,Z3204,Z4072⟩,⟨Z1217,Z2299,Z3540,Z4162⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1226,Z2330,Z3568⟩,⟨(R Z378 u16 16),(R u27 Z1554 27),(R (R Z2618 u52 52) u59 59),Z3789⟩,⟨Z813,Z1785,(R Z2858 u127 127),Z3983⟩,⟨(R u85 Z1062 85),Z2031,(R Z3210 u122 122),(R Z4077 u62 62)⟩⟩,⟨⟨(R u1 Z44 1),(R (R Z1311 u28 28) u58 58),(R u63 Z2385 63),Z3620⟩,⟨Z459,(R (R Z1605 u91 91) u127 127),(R u100 Z2681 100),Z3831⟩,⟨Z898,(R u100 Z1867 100),Z2910,Z4004⟩,⟨(R u85 Z1104 85),(R u57 Z2070 57),(R Z3315 u127 127),Z4098⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z2435,Z3690⟩,⟨(R (R Z507 u76 76) u78 78),Z1651,(R u37 (R u21 Z2719 21) 37),Z3875⟩,⟨(R u27 Z941 27),(R u101 Z1901 101),(R u121 Z2942 121),Z4025⟩,⟨Z1154,(R u108 Z2154 108),Z3399,Z4128⟩⟩,⟨⟨(R u100 Z183 100),Z1496,(R (R Z2562 u52 52) u58 58),Z3756⟩,⟨(R u14 Z681 14),(R u101 (R u65 Z1704 65) 101),Z2797,Z3915⟩,⟨Z1001,Z1958,Z3105,Z4044⟩,⟨Z1195,(R u108 (R u100 Z2254 100) 108),Z3501,(R Z4146 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1235,(R u14 Z2342 14),Z3574⟩,⟨Z401,(R u63 (R u27 Z1560 27) 63),Z2641,Z3811⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1797 100),Z2869,Z3989⟩,⟨(R u85 Z1069 85),(R u100 Z2044 100),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4084⟩⟩,⟨⟨(R u65 Z64 65),Z1319,Z2389,Z3639⟩,⟨(R u14 Z465 14),(R (R (R Z1629 u16 16) u28 28) u64 64),(R u100 Z2685 100),Z3840⟩,⟨Z906,(R u37 Z1876 37),(R u57 Z2925 57),Z4009⟩,⟨(R u85 Z1109 85),(R u57 Z2083 57),Z3322,Z4115⟩⟩,⟨⟨(R u65 Z130 65),Z1433,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3707⟩,⟨(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),Z1655,(R u101 (R u85 Z2745 85) 101),Z3883⟩,⟨(R u27 Z954 27),(R u37 Z1907 37),(R u121 Z3027 121),Z4029⟩,⟨(R u85 Z1166 85),(R Z2168 u122 122),Z3434,Z4133⟩⟩,⟨⟨(R u14 Z258 14),Z1511,Z2580,Z3761⟩,⟨(R u14 Z691 14),(R Z1734 u36 36),(R u63 Z2811 63),Z3963⟩,⟨(R (R Z1015 u28 28) u52 52),(R u37 Z1969 37),(R u121 Z3137 121),(R Z4048 u62 62)⟩,⟨Z1200,(R u108 Z2261 108),Z3510,(R Z4152 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 (R u27 Z1248 27) 57),Z2361,Z3579⟩,⟨Z405,(R u63 (R u27 Z1566 27) 63),Z2645,Z3821⟩,⟨(R u85 (R u65 Z862 65) 85),Z1810,(R (R Z2884 u52 52) u64 64),Z3996⟩,⟨(R u21 Z1077 21),(R u100 Z2049 100),Z3302,Z4088⟩⟩,⟨⟨(R u65 Z70 65),(R Z1336 u122 122),(R u63 Z2394 63),Z3649⟩,⟨(R u12 Z473 12),Z1635,(R u100 Z2689 100),Z3859⟩,⟨Z924,(R u37 (R Z1888 u5 5) 37),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4013 u62 62)⟩,⟨Z1129,Z2122,Z3331,Z4119⟩⟩,⟨⟨(R u12 Z152 12),(R (R Z1444 u76 76) u91 91),(R u108 Z2474 108),Z3715⟩,⟨(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),Z1659,Z2766,Z3899⟩,⟨Z972,(R u37 Z1911 37),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4035⟩,⟨(R u85 Z1170 85),(R (R (R Z2193 u11 11) u44 44) u59 59),Z3445,Z4137⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1527,(R Z2591 u122 122),Z3774⟩,⟨(R (R u14 Z697 14) u16 16),(R u100 Z1753 100),(R u63 Z2824 63),Z3971⟩,⟨Z1036,(R u101 Z1998 101),Z3198,Z4069⟩,⟨Z1213,(R u37 Z2278 37),Z3521,Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1280 121),(R Z2377 u78 78),Z3616⟩,⟨(R u65 Z437 65),(R u63 (R u27 Z1572 27) 63),(R u100 Z2676 100),Z3827⟩,⟨Z883,(R u108 (R u100 Z1852 100) 108),Z2906,Z4000⟩,⟨(R u21 Z1081 21),(R u100 Z2055 100),Z3306,Z4094⟩⟩,⟨⟨(R u1 Z91 1),(R Z1340 u122 122),(R u63 Z2401 63),Z3665⟩,⟨(R u14 Z478 14),Z1643,(R u100 Z2693 100),Z3863⟩,⟨Z930,(R u101 Z1894 101),(R u121 Z2938 121),Z4020⟩,⟨(R u21 Z1140 21),(R (R Z2141 u44 44) u58 58),Z3339,Z4124⟩⟩,⟨⟨Z173,(R u85 Z1475 85),Z2511,Z3721⟩,⟨(R Z644 u5 5),(R u37 (R u1 Z1678 1) 37),Z2792,Z3908⟩,⟨Z989,(R u101 Z1935 101),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4040⟩,⟨Z1189,(R u108 Z2200 108),Z3467,Z4142⟩⟩,⟨⟨Z335,Z1539,Z2610,Z3783⟩,⟨Z773,Z1758,Z2842,Z3978⟩,⟨Z1040,Z2019,(R Z3205 u122 122),Z4073⟩,⟨Z1219,(R u101 Z2304 101),Z3545,(R Z4163 u62 62)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
