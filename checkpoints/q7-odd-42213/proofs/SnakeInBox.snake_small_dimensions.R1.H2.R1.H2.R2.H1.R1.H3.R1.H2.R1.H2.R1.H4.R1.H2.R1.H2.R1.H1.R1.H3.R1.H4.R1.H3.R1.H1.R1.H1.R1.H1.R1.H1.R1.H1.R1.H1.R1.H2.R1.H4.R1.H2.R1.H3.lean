import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2753263 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136354743648356) (lf 57349) (lf 57349)) (lf 3288719377) (lf 50583239802900) (lf 1153061709118554334)) (node (lf 756683911430455428) (lf 12550824091) (lf 69825364451359) (lf 3293509)) (node (lf 163848) (lf 918844288368394372) (lf 56631426072614) (lf 117658213859356)) (node (lf 22542605918217) (lf 5436448781) (lf 16040960233) (lf 13087703092))) (node (node (lf 1597587) (lf 1482931) (lf 122609976533143) (lf 3293443)) (node (lf 7674638256168252850316) (lf 4094074909) (lf 1843297) (lf 3260753)) (node (lf 423372451913842702) (lf 127008023060679) (lf 16712016103) (lf 14362001438)) (node (lf 8560118005452542083208) (lf 6375989319) (lf 1007667) (lf 14362894422))) (node (node (lf 7231862348606289805445) (lf 846777897163571364) (lf 6376087635) (lf 3293467)) (node (lf 1220629) (lf 17114325167) (lf 8302034753247350751392) (lf 3244399)) (node (lf 55528894341157) (lf 43985364631560) (lf 9150634525732254580904) (lf 13422362659)) (node (lf 1532067) (lf 53331750395921) (lf 140754200232120) (lf 117661166649416))) (node (node (lf 13356032135) (lf 12416622761) (lf 6241820701) (lf 3309867)) (node (lf 85771907383428) (lf 1728707) (lf 59380406698020) (lf 9664364560)) (node (lf 8412526037914533249156) (lf 876623) (lf 15906480301) (lf 17046683683)) (node (lf 8707709976289488437388) (lf 8265082710607389065360) (lf 7315628093) (lf 123159664394326)))) (node (node (node (node (lf 286727) (lf 136354877866086) (lf 286727) (lf 286727)) (lf 11215841098488869093392) (lf 52232641372183) (lf 1148555359906676926)) (node (lf 95117487743109) (lf 4094124085) (lf 69825364353055) (lf 3227975)) (node (lf 1286173) (lf 47834058006599) (lf 128108608413863) (lf 10469859356)) (node (lf 22542538801160) (lf 14027432133) (lf 17248936113) (lf 123157382692916))) (node (node (lf 2483101701) (lf 1466515) (lf 999917878962077846) (lf 3178761)) (node (lf 1543675923) (lf 103916332482716) (lf 53332622934096) (lf 3342675)) (node (lf 303139) (lf 118211393151111) (lf 136904835915945) (lf 876574)) (node (lf 483373) (lf 7449731087) (lf 67076786634802) (lf 15302418532))) (node (node (lf 4764803079) (lf 846777897163456660) (lf 16846151899) (lf 3260709)) (node (lf 46732801122323) (lf 4161241136) (lf 9445746396616225063072) (lf 3252619)) (node (lf 88255274414894044026257412) (lf 119310502109321) (lf 876643) (lf 14362001443)) (node (lf 3288703013) (lf 123709085573321) (lf 1040507) (lf 13422649416))) (node (node (lf 4899020807) (lf 136351858458792) (lf 1826911) (lf 3162419)) (node (lf 2080563207) (lf 55530505183301) (lf 1062977070778040484) (lf 15771762704)) (node (lf 10846892702916925472774) (lf 1794253) (lf 69826438291503) (lf 13087604776)) (node (lf 4228243495) (lf 5704933395) (lf 7248511036) (lf 15772336214)))) (node (node (node (node (lf 1106053) (lf 17047576702) (lf 1106053) (lf 1106053)) (lf 11879686289) (lf 51682885550102) (lf 17249018081)) (node (lf 112711552966797) (lf 4094124061) (lf 123710025195735) (lf 3162443)) (node (lf 6936696433977169445004) (lf 56629748359175) (lf 1071984270166999206) (lf 286750)) (node (lf 128104447402149) (lf 13758931085) (lf 1153052362330144976) (lf 15772057652))) (node (node (lf 4630814725) (lf 29140480991253) (lf 136903762043081) (lf 3293455)) (node (lf 3422740499) (lf 8523341883) (lf 123710025179297) (lf 3342687)) (node (lf 1351843) (lf 8486466154191170060422) (lf 15638241449) (lf 11274616867)) (node (lf 876603) (lf 16040714439) (lf 1859795) (lf 1925187))) (node (node (lf 9597689991) (lf 12416508055) (lf 53332555817045) (lf 3227943)) (node (lf 3556941829) (lf 491568) (lf 15504023779) (lf 9663922192)) (node (lf 99517145063557) (lf 8560226109437932765320) (lf 1925347) (lf 15301640227)) (node (lf 7315234853) (lf 14027432137) (lf 8523833403) (lf 14362001492))) (node (node (lf 4899086345) (lf 8254890043) (lf 53332690001999) (lf 3326259)) (node (lf 14429642899) (lf 55531042086981) (lf 1892455) (lf 10469269532)) (node (lf 11342766215) (lf 1925327) (lf 16040911055) (lf 123156577386536)) (node (lf 12819243183) (lf 14698602707) (lf 69827176546398) (lf 126458870415456)))) (node (node (node (lf 1204359) (lf 3959857203) (lf 122610110881991) (lf 3195139)) (node (lf 44533509398537) (lf 4094009373) (lf 140202833862863) (lf 3342667)) (node (lf 279240221072211982) (lf 98531217785703672605851654) (lf 15638257893) (lf 548894)) (node (lf 101716705222793) (lf 5436465223) (lf 1153052362061512880) (lf 13423370312))) (node (node (lf 13221601413) (lf 32988905898004) (lf 136354006221000) (lf 3293461)) (node (lf 10403111059) (lf 69823216705567) (lf 123709890961569) (lf 3309933)) (node (lf 1351717) (lf 44535120453641) (lf 16712016073) (lf 548899)) (node (lf 1532077) (lf 53331750412361) (lf 2039929) (lf 16644595832))) (node (node (lf 10134610055) (lf 104465954128022) (lf 6510321749) (lf 3162411)) (node (lf 46732801122309) (lf 680003) (lf 59930162520101) (lf 98965710602256)) (node (lf 125906229436549) (lf 647245) (lf 7315693613) (lf 1925155)) (node (lf 15906250925) (lf 15101206729) (lf 1144052309766652090) (lf 876628))) (node (node (lf 110512261111943) (lf 12685107355) (lf 53332689936415) (lf 3178821)) (node (lf 1476558856) (lf 97926681115943859833552900) (lf 61029808136231) (lf 10469531676)) (node (lf 15503515783) (lf 1679437) (lf 140203773452495) (lf 15771959336)) (node (lf 16040452263) (lf 51132995625029) (lf 141304358985919) (lf 139653010145376))))) (node (node (node (node (node (lf 155653) (lf 139653278580836) (lf 155653) (lf 155653)) (lf 3288703017) (lf 46734747664404) (lf 1153061709118554302)) (node (lf 900812293645844612) (lf 16845856923) (lf 69825364418639) (lf 3342661)) (node (lf 10404369013426366930962) (lf 1026930679425286276) (lf 60480052314150) (lf 123155772080156)) (node (lf 26940786663433) (lf 6241755205) (lf 16040960209) (lf 109963242962996))) (node (node (lf 873787397950718084) (lf 12550840499) (lf 999917878962176198) (lf 3318163)) (node (lf 7674638256168252850312) (lf 103916399665309) (lf 53332690051153) (lf 3293521)) (node (lf 123705863938193) (lf 118210990497927) (lf 15638257865) (lf 15033171998)) (node (lf 8560118009301034123400) (lf 7449731143) (lf 811091) (lf 15033172035))) (node (node (lf 1105927) (lf 846777897163571348) (lf 8255168603) (lf 3178789)) (node (lf 1946329107) (lf 139650796044462) (lf 9445746397716005191840) (lf 3285391)) (node (lf 55528894275589) (lf 43985364615176) (lf 1925227) (lf 13423108168)) (node (lf 1925307) (lf 53331750363153) (lf 136904768684216) (lf 123158724870216))) (node (node (lf 1122313) (lf 16711622837) (lf 123709890977949) (lf 3326251)) (node (lf 1237015) (lf 1859779) (lf 55531914428452) (lf 117657408552976)) (node (lf 1368103) (lf 12175328519692063703106) (lf 1067481769849749676) (lf 17046986878)) (node (lf 3288719399) (lf 1728595) (lf 8188166236) (lf 125358687682646)))) (node (node (node (node (lf 548871) (lf 139653412798566) (lf 548871) (lf 548871)) (lf 11879702697) (lf 51682885648454) (lf 17249067257)) (node (lf 95118293082253) (lf 4094124061) (lf 105784551419033653416149022) (lf 3260743)) (node (lf 414364153013239820) (lf 56630151028807) (lf 127008828350631) (lf 15771861020)) (node (lf 26391030841352) (lf 15906513101) (lf 17248919729) (lf 125356405981236))) (node (node (lf 4630585349) (lf 12550824083) (lf 999917328870719638) (lf 3227913)) (node (lf 1812111379) (lf 103915929829532) (lf 6510329936) (lf 3162463)) (node (lf 319523) (lf 127008023044231) (lf 128108608430249) (lf 1925150)) (node (lf 876589) (lf 4058707078566841466894) (lf 2056419) (lf 15435874371))) (node (node (lf 2617434119) (lf 12416606375) (lf 14698569883) (lf 3309861)) (node (lf 1946329093) (lf 507964) (lf 1859683) (lf 3187075)) (node (lf 99517413531813) (lf 128107668906121) (lf 1007723) (lf 14362632278)) (node (lf 4094042157) (lf 15101206735) (lf 1007707) (lf 15772221512))) (node (node (lf 2751537157) (lf 4228358203) (lf 53332690034775) (lf 3227955)) (node (lf 5838725143) (lf 55531042054213) (lf 1044961022799544484) (lf 136349106503696)) (node (lf 10847144907794593103878) (lf 1925325) (lf 13503516619794991923246) (lf 109962437656616)) (node (lf 7449468967) (lf 6107619411) (lf 2089087) (lf 136353804124246)))) (node (node (node (node (lf 1204357) (lf 139654620758136) (lf 1204357) (lf 1204357)) (lf 11879653521) (lf 122610110882003) (lf 141304291852512)) (node (lf 43432789811215) (lf 4094074925) (lf 140202833862875) (lf 3195211)) (node (lf 8117288054694580748428) (lf 56630687948871) (lf 1044962122311188646) (lf 1335326)) (node (lf 97318121824393) (lf 14832738445) (lf 1153052362330144944) (lf 136351522422836))) (node (node (lf 10000343173) (lf 32988906012708) (lf 136904298930377) (lf 3178773)) (node (lf 5570224147) (lf 4228243487) (lf 141302345490641) (lf 3342691)) (node (lf 1368227) (lf 8486466157489704943750) (lf 136904835899593) (lf 11275624488)) (node (lf 10994736881380318609442) (lf 13893165199) (lf 1859763) (lf 1597547))) (node (node (lf 10134560903) (lf 12819259559) (lf 6510321755) (lf 3260711)) (node (lf 5704425477) (lf 1597507) (lf 8634112179769926238370) (lf 9663963152)) (node (lf 125906229469349) (lf 8560262138234951729288) (lf 2056427) (lf 15302156388)) (node (lf 7315365933) (lf 15101206733) (lf 17114816731) (lf 15033172052))) (node (node (lf 4899282953) (lf 4228341811) (lf 69825498701911) (lf 3211583)) (node (lf 14429642887) (lf 55531042021381) (lf 61029808365639) (lf 10940022812)) (node (lf 15503532199) (lf 1794243) (lf 16040911023) (lf 125355600674856)) (node (lf 11879702671) (lf 14430134419) (lf 69827176546366) (lf 15033262176)))) (node (node (node (lf 1335431) (lf 3557187603) (lf 122610110881943) (lf 3227907)) (node (lf 97317584773257) (lf 499757) (lf 140202699612375) (lf 3178833)) (node (lf 423355409148067854) (lf 98531217821735768159698950) (lf 136904835916005) (lf 1597470)) (node (lf 6789194545579406164104) (lf 6376005711) (lf 1153051262549885104) (lf 688195))) (node (node (lf 11074183301) (lf 103916265447589) (lf 136354476007624) (lf 3227927)) (node (lf 14161207443) (lf 69823216607263) (lf 141302345441489) (lf 3342701)) (node (lf 55528357437477) (lf 44535120437257) (lf 16712016041) (lf 1597475)) (node (lf 1925293) (lf 44535523123217) (lf 141303956185273) (lf 17046683715))) (node (node (lf 11208351879) (lf 101167016493206) (lf 6510321741) (lf 3195179)) (node (lf 83418980840616371454885892) (lf 811075) (lf 55531981545509) (lf 9664225296)) (node (lf 6641602578041397330052) (lf 745549) (lf 13429720636300764741676) (lf 1335403)) (node (lf 12684992677) (lf 123709085524113) (lf 8255283293) (lf 1925204))) (node (node (lf 92918464454789) (lf 16845873339) (lf 69825498701855) (lf 3195205)) (node (lf 180244) (lf 125907840344261) (lf 60480052543558) (lf 13087506460)) (node (lf 8486285992611741450374) (lf 5436448837) (lf 140203773452463) (lf 136350717116456)) (node (lf 16040583343) (lf 51132995624981) (lf 141304358756543) (lf 126459138850916))))) (node (node (node (node (node (lf 286725) (lf 15435915366) (lf 286725) (lf 286725)) (lf 3288702993) (lf 50583239688212) (lf 1153061709118423230)) (node (lf 9887797121270329483268) (lf 9224227824150620029082) (lf 52232641437727) (lf 3162439)) (node (lf 102814874558611) (lf 1026932878448541828) (lf 495452590436827174) (lf 125354795368476)) (node (lf 26940786647049) (lf 7315497029) (lf 16040927409) (lf 12080283700))) (node (node (lf 1089541) (lf 12148170899) (lf 999917878962176150) (lf 3326211)) (node (lf 7674638256168252833928) (lf 103915996946589) (lf 53332622934096) (lf 3342673)) (node (lf 10805805200) (lf 127007083520135) (lf 15638257833) (lf 15301640222)) (node (lf 8560118009301034107016) (lf 5302181903) (lf 811059) (lf 15033983072))) (node (node (lf 1543577607) (lf 828761849185206420) (lf 14967087323) (lf 3195173)) (node (lf 3556941843) (lf 4228358193) (lf 9445746397716005126304) (lf 3309935)) (node (lf 88253503491431971867082756) (lf 119311039013063) (lf 893035) (lf 688163)) (node (lf 1053944579064430754) (lf 12396576851988690042896) (lf 1153058409375531192) (lf 125357748158536))) (node (node (lf 1140924423) (lf 16711622825) (lf 123709890863261) (lf 3178801)) (node (lf 2080563219) (lf 1613893) (lf 59380406452260) (lf 123154966773776)) (node (lf 56628003282983) (lf 1695949) (lf 1957999) (lf 98967321215016)) (node (lf 4228259887) (lf 5839167571) (lf 8188166204) (lf 126458199326806)))) (node (node (node (node (lf 548883) (lf 16644923512) (lf 548883) (lf 548883)) (lf 11879702673) (lf 51682885648406) (lf 141304358969569)) (node (lf 112710479126669) (lf 499771) (lf 105785658228184424664121374) (lf 3293511)) (node (lf 121506572230797) (lf 56630687899719) (lf 131407143297191) (lf 136349911810076)) (node (lf 26391030824968) (lf 14832738501) (lf 17248886961) (lf 126455917625396))) (node (node (lf 2483200005) (lf 1482805) (lf 123709622509769) (lf 3326221)) (node (lf 3422724115) (lf 1564735) (lf 6510313552) (lf 3211615)) (node (lf 417827) (lf 7896134315035445444742) (lf 16712016101) (lf 16643981342)) (node (lf 385059) (lf 14027448519) (lf 2056403) (lf 15436636262))) (node (node (lf 4764917767) (lf 12819308711) (lf 16846119067) (lf 3326245)) (node (lf 3557007381) (lf 4161241136) (lf 6913040483) (lf 3219847)) (node (lf 95119098552453) (lf 8560262142083443769540) (lf 1941739) (lf 15033172003)) (node (lf 7315267629) (lf 123709085573265) (lf 1007675) (lf 136352864600136))) (node (node (lf 4899020805) (lf 4094124083) (lf 69825498701915) (lf 3277107)) (node (lf 5838659591) (lf 46734143692805) (lf 1062975421309026468) (lf 139647641436176)) (node (lf 11745435815) (lf 1695939) (lf 13503584176538449985582) (lf 11274977320)) (node (lf 7449600047) (lf 5839151123) (lf 69827243532351) (lf 139652339056726)))) (node (node (node (lf 1335429) (lf 797232803100295312) (lf 119311441748167) (lf 3162371)) (node (lf 9961593105863934074886) (lf 4094074909) (lf 123710025162959) (lf 3244363)) (node (lf 8117414157133615890572) (lf 56630687883271) (lf 1071984270166769830) (lf 11274616862)) (node (lf 128104984289447) (lf 8707854109071898083468) (lf 1071986469257216176) (lf 139650057355316))) (node (node (lf 11074084997) (lf 32988906012692) (lf 123159866687688) (lf 3227925)) (node (lf 10134659219) (lf 8523341871) (lf 123709890961617) (lf 3178861)) (node (lf 1466531) (lf 1646665) (lf 136904835899561) (lf 12080021539)) (node (lf 1433773) (lf 16040845519) (lf 1728691) (lf 1925315))) (node (node (lf 11208302727) (lf 12819161239) (lf 6241869909) (lf 3309863)) (node (lf 5704687637) (lf 565315) (lf 1876069) (lf 10939924496)) (node (lf 99517413499013) (lf 8560262142083443769480) (lf 1941613) (lf 15435874339)) (node (lf 11879686309) (lf 123709085556881) (lf 17114816699) (lf 15301640276))) (node (node (lf 79791760605864921497911300) (lf 8254906427) (lf 53332690001951) (lf 3277119)) (node (lf 117657878806662) (lf 97926090784102505085681668) (lf 61029808365607) (lf 92369446043676)) (node (lf 127004935774343) (lf 1925339) (lf 17114718415) (lf 126455112319016)) (node (lf 16040468655) (lf 14698569875) (lf 69827176415294) (lf 15772418144)))) (node (node (node (lf 1597575) (lf 3959840787) (lf 119311441649815) (lf 3252619)) (node (lf 7674566190327676371080) (lf 499741) (lf 140202699579599) (lf 3211601)) (node (lf 423372451913875478) (lf 118211393167559) (lf 128108608659657) (lf 13422362654)) (node (lf 8560118009301034123428) (lf 7449747535) (lf 1007715) (lf 1597524))) (node (node (lf 13221666949) (lf 101716973625493) (lf 6376104027) (lf 3277079)) (node (lf 14161240211) (lf 11732696719070832476190) (lf 123709622460577) (lf 3162479)) (node (lf 55528894308389) (lf 43985364631620) (lf 15638012073) (lf 1335363)) (node (lf 1433763) (lf 53331750412305) (lf 140754200363224) (lf 17047249022))) (node (node (lf 11208417415) (lf 104465954029718) (lf 6510321693) (lf 3244331)) (node (lf 99516339626131) (lf 1614019) (lf 59930162274341) (lf 13087408144)) (node (lf 8412526040113757855906) (lf 876621) (lf 15906676941) (lf 1925283)) (node (lf 15906218149) (lf 14027399313) (lf 8255283261) (lf 16643981396))) (node (node (lf 110510650499205) (lf 12819325083) (lf 69825364451415) (lf 3227973)) (node (lf 1476558856) (lf 125907571875973) (lf 60480052543526) (lf 109961632350236)) (node (lf 1384489) (lf 6241787981) (lf 140203773255855) (lf 139649252048936)) (node (lf 1450033) (lf 51132995510293) (lf 140204578693311) (lf 15301697636))))) (node (node (node (node (node (lf 155655) (lf 15772467302) (lf 155655) (lf 155655)) (lf 3288670225) (lf 1761367) (lf 1153061708313116862)) (node (lf 86321394720901) (lf 1548349) (lf 69825364418591) (lf 3211591)) (node (lf 119859250946194) (lf 1630279) (lf 131407277777095) (lf 126454307012636)) (node (lf 26391030841380) (lf 7315628109) (lf 17248936145) (lf 117659824472116))) (node (node (lf 1409359877) (lf 1532083) (lf 972895731106496662) (lf 3350935)) (node (lf 1204243) (lf 103916332548252) (lf 6510329948) (lf 3162451)) (node (lf 1335331) (lf 127008023109831) (lf 136904835915977) (lf 15435874334)) (node (lf 385069) (lf 7449862223) (lf 679987) (lf 15301640259))) (node (node (lf 2617319431) (lf 846776247694688404) (lf 14832853147) (lf 3227941)) (node (lf 5704425491) (lf 4161241136) (lf 9445746397715736690848) (lf 3342703)) (node (lf 88255274378863047984037892) (lf 119310502125705) (lf 909419) (lf 1335380)) (node (lf 1417261) (lf 12396644407632502292496) (lf 2056315) (lf 126457259802696))) (node (node (lf 2751537159) (lf 136901614280873) (lf 121510666272924) (lf 3211569)) (node (lf 5838659603) (lf 46734412161093) (lf 1062977070778040516) (lf 126453501706256)) (node (lf 56627600613383) (lf 1679555) (lf 69826438291535) (lf 11274838056)) (node (lf 7449485359) (lf 6107603027) (lf 8188035132) (lf 14362173526)))) (node (node (node (node (lf 9518817198302440767492) (lf 17046683755) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879686313) (lf 47834259308566) (lf 17249067233)) (node (lf 112710479093893) (lf 4094124085) (lf 105785658223678075989245982) (lf 3342663)) (node (lf 88521223348365) (lf 47833655336967) (lf 1071984270166999238) (lf 139648446742556)) (node (lf 97318121824421) (lf 15906480325) (lf 17248690353) (lf 12080472116))) (node (node (lf 4630683653) (lf 33538661834789) (lf 136904298930391) (lf 3244303)) (node (lf 1812127763) (lf 4228341791) (lf 123710025212121) (lf 3318163)) (node (lf 811043) (lf 8486430125394151096454) (lf 15638241481) (lf 17046683678)) (node (lf 876591) (lf 14966972615) (lf 2056371) (lf 876611))) (node (node (lf 4765048839) (lf 12819308695) (lf 1810525) (lf 3211559)) (node (lf 5704491029) (lf 507952) (lf 106993846205060452603936802) (lf 85771570872336)) (node (lf 125905692598437) (lf 7969930299079227113608) (lf 1958123) (lf 15033720928)) (node (lf 4094009381) (lf 123709085556937) (lf 8523833435) (lf 139651399532616))) (node (node (lf 2751602697) (lf 4094124059) (lf 53332690034719) (lf 3309875)) (node (lf 10256777031044682629126) (lf 55530236715013) (lf 1062977070777794724) (lf 10469228572)) (node (lf 127005338443943) (lf 1794255) (lf 17114718439) (lf 117659019165736)) (node (lf 11879702695) (lf 102157552558725185994768402) (lf 69826438225983) (lf 125359358771296)))) (node (node (node (lf 1597573) (lf 1466419) (lf 119311441748119) (lf 3187075)) (node (lf 113261375774854) (lf 499765) (lf 140202833862871) (lf 3293515)) (node (lf 52231030431767) (lf 98530627489893313900199942) (lf 1071983720075411622) (lf 12080021534)) (node (lf 101716705222821) (lf 1695823) (lf 1153052362329948336) (lf 13422362691))) (node (node (lf 13221568645) (lf 29140413874196) (lf 136354476007638) (lf 3277077)) (node (lf 14161191059) (lf 8523341855) (lf 141302345474265) (lf 3244397)) (node (lf 1859747) (lf 40136939708425) (lf 128108474212521) (lf 12080930868)) (node (lf 1417379) (lf 1712209) (lf 137454121795762) (lf 16643981379))) (node (node (lf 13355786375) (lf 104465954128038) (lf 53332555767885) (lf 3326247)) (node (lf 46732801187861) (lf 581699) (lf 59930162520133) (lf 92368640737296)) (node (lf 125906229502117) (lf 8560262142083443753096) (lf 7315693645) (lf 15436374118)) (node (lf 12685025453) (lf 14027432081) (lf 16846119099) (lf 15435874388))) (node (node (lf 110510650499207) (lf 12819341499) (lf 69825498701903) (lf 3350935)) (node (lf 1543675913) (lf 97926681079912863791333380) (lf 56631493189671) (lf 98966515908636)) (node (lf 15503581351) (lf 1053962173398220994) (lf 17114718383) (lf 11275165736)) (node (lf 12819226791) (lf 981902380672499858) (lf 69826371108926) (lf 136354475212896)))) (node (node (node (lf 1335443) (lf 11289668610479358230546) (lf 118211661586583) (lf 3260675)) (node (lf 7674638247921714299016) (lf 4094074925) (lf 1144036915530088654) (lf 3244369)) (node (lf 423372451913875470) (lf 127007486189767) (lf 128108608659625) (lf 688158)) (node (lf 8560081976655523119240) (lf 5436465167) (lf 1007699) (lf 14362001475))) (node (node (lf 13221798021) (lf 103915996881045) (lf 8255152219) (lf 3293463)) (node (lf 7748434236364146507923) (lf 17114325179) (lf 9445746397716005191888) (lf 3211631)) (node (lf 55528088969221) (lf 40136872591368) (lf 136904835670185) (lf 1597603)) (node (lf 1925295) (lf 53331750395977) (lf 140754200363192) (lf 13422461000))) (node (node (lf 13355901063) (lf 104465551376534) (lf 6241820749) (lf 3260715)) (node (lf 99516339626117) (lf 1630403) (lf 59380406698052) (lf 109960827043856)) (node (lf 8412490009117514285188) (lf 745551) (lf 15906676909) (lf 16644333688)) (node (lf 15906349229) (lf 15101206673) (lf 8255152189) (lf 17046683732))) (node (node (lf 110512261111941) (lf 16845889723) (lf 52232909938719) (lf 3260741)) (node (lf 180232) (lf 125907840311429) (lf 495452590436827174) (lf 10469670940)) (node (lf 26940786663461) (lf 7315529805) (lf 9372022478413690945710) (lf 12080144436)) (node (lf 3288719401) (lf 50583239802948) (lf 140203773386943) (lf 15772450916))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ea40ac30d0815 0xa94124481781aa 0x96240cc0df02aa 0x544124481b8442) (w 0x17242fa481d81be 0x20861f2840c903f 0x208e2f1859f07fd 0x1042412c59f0be9)) (q (w 0x35411a482788ea 0x20ae24e84229053 0x1442416c45b094d 0x16b4300482f8b66) (w 0x45413c81069063 0x1c407f41138226 0x20ce2d3840c84f3 0x179a41ac3e50801))) (q (q (w 0xc7421448378b92 0x3ac4134839892a 0x194e3618652904f 0x171241dc4cd09f5) (w 0x1b34349483d8a7e 0x21062d184e2907f 0x17c2421c321084d 0x712422c40b0b3e)) (q (w 0x4c40a581530ffe 0x212629c85c4908f 0x18fa425c14b0389 0x1abc34b46238c46) (w 0x18fe0d983630cc2 0x2112426c17104b5 0x9221d2c3a50752 0x189c33143a98296)))) (q (q (q (w 0x169427146638366 0x18ee364863a908b 0x8a427c1d50389 0x12aa3dcc75f0f72) (w 0x5cc28a485188e6 0x215615f81c490a7 0x96a42bc5cf0be9 0x169c20145b58b6a)) (q (w 0x198633081b290b3 0xdda2bfc3b10afd 0x13241d78445071a 0x1c6c0114445898e) (w 0x1174085471b8e26 0x4cc09a825a8217 0x217609e823890b7 0x1b4242fc1fd05a1))) (q (q (w 0xa5c41b4861840e 0x21962eb85b690c7 0x170a433c5a10bcd 0x169c11a486984c6) (w 0x21b6239840a90d7 0x179a437c473094d 0x20fc35f4871852e 0x21d62b5887386c6)) (q (w 0xb4243bc139030d 0x182c2de4879853a 0x21f615b82ce90f7 0x197443fc6c90c35) (w 0x21fc34a4881801e 0x179243fc363001e 0x9fc2ec48838aaa 0x221611485b704b2))))) (q (q (q (q (w 0x1a52425c84b0489 0x167427048878d92 0x222e11082449113 0x90a446c3e510d9) (w 0x4f4271488f850e 0x224e23d84aa9123 0x2fa312c6270c49 0x168c26f4627844a)) (q (w 0x15542f1489587fe 0x226606e8022912f 0x71244dc2270b6d 0x17242f1489d844e) (w 0x228620c85bc913f 0x129a451c0d50801 0x229e23488a588b2 0xd14454c5610b21))) (q (q (w 0x16f40e28419086a 0x154c2e985d506ee 0x9343038603075e 0x106609984a105be) (w 0x22ae2cc81d90b21 0x14240bb84190b7d 0x228430344198a1a 0x164445585629143)) (q (w 0x22be2ea81c4915b 0x3fa458c29705a1 0x22d603988b381d6 0x166245bc7650e2e) (w 0x164a45cc8b103fa 0xa5c45881fd1106 0x143428482630f0a 0x22ee20c87df0b92)))) (q (q (q (w 0x3fa45ec0730681 0x22ec2df48bf81c6 0xbac1ff48bb8a12 0x230e06786f69183) (w 0x13a2462c3b70959 0x186c00748c7912e 0x231c401461b8c3a 0x8e42d08139027a)) (q (w 0x1df422c8297046a 0x10640b9850b0a12 0x101230ec8bb01aa 0x169c20048c785d6) (w 0x116443848c9846e 0x187630e85c91176 0x1e2a465c0730201 0x98c3b248cd84c6))) (q (q (w 0x2346039833e919f 0x233646682eb119e 0x56c1b481b90bb1 0x98c18085b70f22) (w 0x13a4273803f0496 0x4cc2e485e30aaa 0x234e1318794919f 0x1c5a467c459119e)) (q (w 0x233a46ac4a708f6 0xb7c2de8435082a 0x233419a850b0942 0x106445d81730c3a) (w 0x14242df83070a12 0xc844468786919b 0x16fc13183070f06 0x142445d861d119a)))))) (q (q (q (q (q (w 0x106430e85bf11a6 0x1bc07f44198a12 0x22ee44b84e68c3b 0x165401f83890601) (w 0xfc443248cd89d2 0x15740e2837710cb 0x139a467c54d0abe 0x92c46788cd919a)) (q (w 0x56a125c13302ee 0x139c13181d5007e 0x4cc125858b09d2 0x1e0c175878a8497) (w 0x234e3c188d10b17 0x116443883070eca 0x236633186c691af 0xedc46dc5550b29))) (q (q (w 0x237e07180fa91bb 0xb7c125826311ad 0x1724285850d0a12 0x5cc20c83270642) (w 0x235e1c285e28497 0x1652470c1fd059d 0x7f444b88c5918a 0x238e2e48459059e)) (q (w 0x4cc0bb889d04b1 0x142c28488ba91cb 0x170a45dc2e508b2 0x22ec2c5881b083a) (w 0x142443888e3055a 0x116419085c90a1a 0x239412988ce9177 0x15342af813302ee)))) (q (q (q (w 0xda41b5888484a7 0x13a401f80230602 0x1054129888589ce 0x4cc16f85c3083a) (w 0xc84285850900c2 0x2312129c5eb064e 0x9fc0e248c588b2 0x8842db881b0aa6)) (q (w 0x9020aec1d502ba 0x116420248cf8442 0x239e039818a91c7 0x238c06a87830eca) (w 0x238e0fe81d7119e 0x89c474c27f0b6d 0x5dc09981c511ca 0x21c4110879091cb))) (q (q (w 0x238c47285530b6e 0x107420a88c502ba 0x143428481630266 0x5cc22c83210a16) (w 0x894011415d82ee 0x14240ae85c291c7 0x57612988bb0b92 0x572129c16f0389)) (q (w 0x11642e4824b112e 0x107420a888482bb 0x17ca125c2df0b86 0x22040d94885855a) (w 0x22ee0ab88ce9103 0x18409982630495 0x2396131888a8497 0x178a125c60b0495))))) (q (q (q (q (w 0xfcc11285b70b8e 0x4cc16f81590046 0x2392475c55500c2 0x13ac1c78301007a) (w 0x92e16f824b11d6 0xa5c06a85a10469 0x23ae3b2887190e2 0x1e52476c45910e1)) (q (w 0x92c47688ef8c16 0xc84285850902ba 0x6ca125c41908b2 0xab4304465d8cba) (w 0x10042cf85e291e3 0x23d62ce84de91e7 0x182c3e788c71005 0xd8a463c4590642))) (q (q (w 0x57446346958d2a 0x712463c24b0832 0x238a47bc2a50546 0x238e124824302a2) (w 0x1c3a47cc60b1021 0x23e647c88f70c16 0x154c2d7827b1095 0x99c47c88e29097)) (q (w 0x18409982df02de 0x23e62cf85e691c7 0xbac46848fb87fe 0x1f3c401877d11fb) (w 0xc8418388e30c16 0x57447780cf0182 0x106412588ed118e 0x92e031810082bb)))) (q (q (q (w 0x90a463c0cf0df9 0xd404148e38076 0x23fe0ed824291df 0x230a480c0d5046d) (w 0x25c04f48c381aa 0x241613188ce9207 0x241e03980710dad 0x1012484c2631035)) (q (w 0x16842fa490b819e 0x243e22b83fe921b 0x185630b8615001d 0x40230bc0730311) (w 0xec44c491181aa 0x98c47b89050486 0x2ec2db48998442 0x245607184109227))) (q (q (w 0x22ba48bc4750e2d 0x33c20048af8aa6 0x1e540bb88990e1e 0x4cc16f860b1022) (w 0x22341f2845900c2 0xb2a446c8ed060e 0xa742f34919853a 0x2476200859f1237)) (q (w 0xb7c0bb88990e02 0x1fa422c80610266 0x106444688ed0f0e 0x5dc44c491f82ba) (w 0x33c38088998266 0x1fa44768787123e 0x57403082df111a 0x89c142415d8832))))))) (q (q (q (q (q (q (w 0xb3c15b8716911b 0x248606080fa923f 0xa1c168492381c6 0x249e1f2840e924b) (w 0x7b42b582b111b1 0x62246cc5f10bea 0x20dc3ef4929827a 0xa7422e84190c16)) (q (w 0x226437f492b82ba 0xb7c03087db1256 0xa5c2f2489982ba 0x24b606881009257) (w 0x80c46c839d0955 0x1d1427885f11162 0x182c3ef85c90fb2 0x1db430587df08e6))) (q (q (w 0x106444c878502e6 0x24a43ea492f82ba 0x220a466c2df119a 0x1f7c2e48883852e) (w 0x217c46649318c16 0x58c03982971262 0x1e14285850d0a12 0xc843df84191132)) (q (w 0x10660ae892f0fa2 0x57420c81730ed9 0x1066433823482bb 0x1c72285c07301fd) (w 0x2174382485f81d6 0x1c74039871490cf 0x2336175833c9133 0x17d2497c2970465)))) (q (q (q (w 0xa042db4931856e 0x172449842818506 0xd8c41f86ac8507 0x1822499c48f107f) (w 0xb4249ac5d5057e 0x167c2054937840e 0x76e0ed82a89273 0xaaa49dc0bb07ed)) (q (w 0x16f2153c2a70372 0xd1445542ab8866 0x22bc1d785bd065a 0x93445086030c0e) (w 0x18416f813302ee 0x14242df850d0a12 0x143613185be868b 0x1f3c03989110fbd))) (q (q (w 0x1e542de84330efa 0xd143fc81730a1a 0x1fe21a2c15d0a12 0x14261a2815d0c22) (w 0x2286275838f09d1 0x142249ec55509d1 0x24c21a2c3450c16 0x11842f34509890e)) (q (w 0x8dc2d284e09263 0x25062308834927f 0x250e2cc838b0b25 0x15443da893b0b6d) (w 0x3d21bac55306ea 0x13ea49dc01f0036 0x25024a2c40f0b46 0x10bc2e04947819e))))) (q (q (q (q (w 0x252e23084009293 0x253621683d9069d 0x253e29086110b7d 0x25460da81b90585) (w 0x254e28d84d10a25 0x2556009801101e9 0x24124abc2770551 0x108a471c22111c6)) (q (w 0x109a4acc3f10922 0x1ee2213c0f107e6 0x1bc36f495b81e2 0x1b3433d495d80e6) (w 0x24c24afc69d0cf7 0x57c12049618b92 0x96a4b1c1b90446 0x18fa4b2c05f00c2))) (q (q (w 0x14424b3c5670ad2 0x149c2e1496989a2 0x25b629c87ca92d7 0xcd41f2858b0805) (w 0x25c629c87be92df 0x96a4b9c2ad103d 0x76a4bac16301c6 0x76e122824304ee)) (q (w 0x103a4bbc17704ad 0x7c44274979861a 0x25ee2d58602909f 0x3a4bec5b30489) (w 0x125c21446258c4a 0x26060bc825a92ff 0xb0a4c1c3e512f1 0xb0442a498584ee)))) (q (q (q (w 0x261e0ac824490ab 0x96a0fcc1f904ad 0x2626110881b03ee 0x26124c5c4cd09f9) (w 0x9124c2c81b1312 0x125c21248ff91fe 0x263e13d85b6931b 0x206a4c8c29d12c1)) (q (w 0xf7c052499390aa 0x265e2668500932b 0x17242844999861a 0x8844c282429337) (w 0x267e05b85b6933b 0x139a4d0c05d04ad 0x143a4d1c55d05f6 0x17242f949a589a2))) (q (q (w 0x21262198848934f 0x181c3028577115d 0x26ae14e87069353 0x19f24d6c29d0df9) (w 0x221e17b8363110e 0xcca2ecc5530bb1 0xb7c197433385be 0x134e17184d2865f)) (q (w 0xfda196c2df0659 0xb7418243f785c2 0xc0616e8300860b 0x20e2181c2dd0605) (w 0x4cc0bd4839885a 0xcc616f833082f7 0x57a2b1c54d0ac5 0x4c40ad415f8262)))))) (q (q (q (q (q (w 0x586098816082b7 0x213a2bfc54f0afd 0x1844424484f8262 0x156e2a2855a9093) (w 0x5aa0b4c12b02d1 0x4b410f416b8256 0xfbe16c83ee843f 0xbda17cc2d505f1)) (q (w 0xb5c18b42f785aa 0xc6e16b831a862f 0x51218cc2d70631 0x151c2b641458252) (w 0xbd616a82f48adb 0x133a2b5c5470ad5 0x4a40a344cf8a92 0x5260948148828f))) (q (q (w 0x1112471c26311c5 0x7044b1444585ba 0xe9624183a492c7 0x259a4d7c45d094d) (w 0x188400749678a8e 0x186630c800e8c43 0x6ca007c61f001d 0x196c0d9461f8cb2)) (q (w 0x6ce32f81b28cb3 0x87a32dc66b043d 0x19bc10f465f8cda 0x19a6334821e8cd7) (w 0xd8a10fc671043d 0x1a4c1b1466d8d22 0x19c634b83628cdf 0xfba1b1c69906c5)))) (q (q (q (w 0x1a9c1f746918d52 0x133e35984ce87df 0x1aaa342c6cb0d09 0x1b2c35e46938d96) (w 0x187e365861e8d2f 0x19b2334c6cb0cd1 0x1b2c1f7466d8d96 0x1916366864487df)) (q (w 0x196230cc6cd0c31 0x1b3433746598d9a 0x18ae364862a8cdf 0x191a31ac6c90c69) (w 0x1b2432846478d92 0x19f6364867c8ca3 0x196a344c6c90d11 0x1b0c324465b8d92))) (q (q (w 0x19fe361867e8c93 0x1a82345c6c30d15 0x1b0c00746998d86 0x6ce36181b2801f) (w 0x18e2318c6af0c61 0x1abc32046398d5e 0x1a0635786808c83 0x1a8a346c6af0d19)) (q (w 0x1abc31046a18d5e 0x19c635786708c43 0x195a326c6770c99 0x19dc31646578cee) (w 0x87e33b821e8c5b 0x8a33bc7b50045 0xb84011436d86da 0xb7616e802285c3))))) (q (q (q (q (w 0x8a351c73b0045 0xb4c01146a78f66 0xb7e16f802285a7 0x8a171c2e30045) (w 0xdcc011436786ce 0x1aa63b4802286e7 0x8a355c7a90045 0x1e7401146af8f32)) (q (w 0x1af63de80228d67 0x8a361c7a10045 0x1e9401146c98f5a 0x1b363c080228d97) (w 0x8a36ec6dd0045 0x841bb40238df6 0x1bee39f83768043 0xdda00bc01706ed))) (q (q (w 0x1d7437d401d803a 0x19de3ae867686ef 0x1a8a269c13709a5 0x1d6c35346a3824e) (w 0xb4e39e82d28d4f 0x133a171c13705c5 0x1ccc35444cf825e 0x1aae3a986aa8d53)) (q (w 0x1aca357c7430d5d 0x1d8c35e46b38e8e 0x1b0e3a586c28d7b 0x1b2a364c7570d91) (w 0x1cdc36646cb8e9e 0x1b5636a86dc8d9b 0x24fa011c6f30045 0x155427646dd827a)))) (q (q (q (w 0x8ca39dc5e90df7 0x1d7609e873f908a 0x1da610d82191101 0x5c00e80210f71) (w 0xbf41ab4781901a 0x144a3ccc52f07b2 0x76c12b479d82e6 0x15741e985908f43)) (q (w 0x23fc15482428f4b 0x9623d4c5af0baa 0xadc16547ad90aa 0xf6429e83548f67) (w 0x7341c2863e8f6b 0x1ef627084e30a8a 0x10441f6830f0c35 0xbac3e74845881a))) (q (q (w 0x544122493f9006 0xa7437b49b18442 0x5c417049b3852e 0xafc42749b58b6a) (w 0x20bc0d181a104ae 0x26de0b9856f0a4a 0x15bc4dcc1730a21 0xee01d82409377)) (q (w 0x178a111c9630446 0x21fa4b1c4e10b3a 0x138a4dec3e907ce 0x3042d182490272) (w 0x8d24dfc40507fe 0x59c44049c190b2 0x11b442b49c382ca 0x271606e86b290af)))))))) (q (q (q (q (q (q (q (w 0x129a4e3c0cb0201 0x4a40c349c988de 0x3c31e49cb8256 0x11441ff463d81de) (w 0x114423684a6939b 0x274622889c8939f 0x274e06380e501f5 0x91a4eac4d70b51)) (q (w 0x275e11080c10272 0x18da4ecc2b70e59 0x4fc17a49db801e 0x18824eec4df09c2) (w 0xbac1a149df8186 0x7435e49e180e6 0x2924f1c811002e 0x17d24f2c08700fa))) (q (q (w 0x3a407f42b98572 0xfe42d449e780ce 0x4bc270875087f3 0x4e446749e98252) (w 0x27b607986bc93d7 0x17924f7c4590959 0x178a4f8c5450a96 0x172c49949f38a96)) (q (w 0xbd24fac8370bce 0x27de0c684e500d6 0xa444fcc5cd0bcd 0x256e079895a8523) (w 0x27ee0f281e70be5 0x27f616c82d507fd 0x27fe0f281e70bed 0x91a500c0e910fd)))) (q (q (q (w 0x12c0c44a038442 0x1a6a502c06701fe 0x28261e28a078cda 0x19ec33782db13b9) (w 0x1a0a33dc3c50d3a 0xb5401782f50c4a 0x282e017810093bb 0x283616b82d511a1)) (q (w 0x1972507c54909c1 0x284e1398a118cb6 0x140250ac56b0be5 0x28044994a178b4a) (w 0x27ce2a289f29403 0x184c2f985650b2d 0x17242f581fd058a 0x4ac09481889433))) (q (q (w 0x178c2aa8a189437 0xedc25085c9106e 0x72c2f44a19895a 0x225250fc559143b) (w 0xf12510c55705e2 0xffc33082eb0d42 0x24cc4fa83e7051a 0x288e4fe839b13e6)) (q (w 0x18fa4fcc28d13f1 0xe6c4f98a2313a2 0x288e4fc89fd095a 0x1d542b785230b29) (w 0x1a5c18b856d09fe 0xf143a0869b0d0a 0x27a450d855500e6 0x4ac004812f0ec2))))) (q (q (q (q (w 0x287c0fe81ff1446 0x2884256839b076e 0x407744ff840e 0xdec47a85e28d0b) (w 0x1a1406d46978aae 0x172c23785e7053a 0x40407f863f0152 0x1a841e28073141a)) (q (w 0x27cc33086390c46 0x27e425686970736 0xbd44af83c48d0b 0x4bc50d84e300e6) (w 0x7fc34280050252 0x1a5c1cd8a1f045a 0x276c06d4005895a 0x13fc10380048d37))) (q (q (w 0x1402002c4a71432 0x78c4c544ff809a 0x34c080495f83ce 0x133427049db80d6) (w 0x101417889bc9433 0x13ea511c9fd0802 0x289e1d08a25874e 0x13fa505c06b1415)) (q (w 0xbc27144ff8096 0x15bc2cc4a29827e 0x28b626684de9457 0x28be1c1838709c9) (w 0x19bc15886bf1429 0x28642ce85490c7e 0x17c250aca2f09c2 0x17d2517c54b0a8e)))) (q (q (q (w 0x137a518c2b10ba2 0xc842874a33870e 0x28de2b78523146b 0x47a51cc4cd09fd) (w 0x197415782cb04de 0xb2a51dc9e70c36 0x28fe1568a3d850e 0x11dc255839d0be1)) (q (w 0x283e2a28a0e9483 0x290e2ac81cb0bc9 0x6c42a486690b51 0x36c31983ef0cda) (w 0x4fc07f81010152 0xac41654669830a 0x285431f85e1148b 0x8b45208669141e))) (q (q (w 0x1174229845b08b2 0x19a62e48a4313f6 0x28562ed84d90b51 0x12aa47ac8f50bc9) (w 0x2852247c48f078a 0xa3416588f504e6 0xbd424783610c3e 0x11643a2845308b6)) (q (w 0x1f6433642f58d26 0x1a6417a83410772 0x3a402683ef0cfe 0x36c34d86330c6e) (w 0x7fc07f81010152 0x7240c2813f040e 0x19a4229845b045a 0x116422e879b0e8a)))))) (q (q (q (q (q (w 0xfbe054869a85eb 0x11e451d839f0955 0x123e312863d06c6 0x139231bc03f05b9) (w 0x39438f46698bc2 0x1e6c229845b091e 0x281450784590e8a 0x188c15780ee891f)) (q (w 0xb2c32786550cb2 0x139426685e102d6 0x1ac505818909c6 0x1d142478a0f0006) (w 0x1c7a247ca0508b2 0xabc165462388b2 0xe7c08d466d851a 0x19b431f84790956))) (q (q (w 0x1a6c05586230237 0x123c07f80fb00d6 0x1e6c229845b045a 0x283c22c845d0e8a) (w 0xbd40ff8203140a 0x22245214005800a 0x11643ea42f58ab2 0x304123448f800a)) (q (w 0x19fe01681888c47 0x1a4e06380b30801 0x188432381491409 0x27e434cc6610cba) (w 0x1ff41168693140b 0x1a4e4ed87a70ea2 0x1a4c07d80c71409 0x1e9c3a887fd045a)))) (q (q (q (w 0x1f544ed820303fe 0x8400e86aa8d27 0x156c2f14a05802e 0x28760e68a1c9417) (w 0x16002848f0d25 0x123e23b81170579 0x290415e80e51475 0xee41cf89f7027e)) (q (w 0x19e4339848f0956 0x272c31f861f0cb2 0xe7e16882cf04d6 0x1c7a247c56f0c11) (w 0xb3c1cf86938566 0x19cc52082bc873f 0x1a4c31f86590236 0x1ac033869b0156))) (q (q (w 0x8b41cf80ff01f6 0xa6c167826b1396 0x17842ef87d905a2 0xb4422d845308ba) (w 0x4fc035818c8237 0x11643cd811a873f 0x15bc28a411b800a 0x4044eb818c8d27)) (q (w 0x18de098863693af 0x27de1b185590cc5 0xf14063861b0d3d 0x27f4033806f1446) (w 0x179c2e58a008d3f 0x3fc14380a9106e 0x27cc34f89d70202 0xe6c4fe89db1442))))) (q (q (q (q (w 0xdec1bf88948d3f 0x12b434f84a693af 0x12c4de469f9396 0x62c4fe83ff0a8a) (w 0x275c1dc889501fe 0x4a408080d30686 0x225603982eb031a 0xb3a51dc5c70c11)) (q (w 0x15643428a438566 0x1bc38f846f0cf6 0xe6c00289cb045a 0x12b434b89f3094e) (w 0x18ec077467b8236 0xb3c4fc81e90cba 0x62c02589f31396 0x1a1607f81010152))) (q (q (w 0x4ec3428117059d 0x1a1625380ff031a 0x1434280730cf5 0x19440b5467b8236) (w 0xf1431686a48d0b 0x137a042c381010a 0x17ca1c0c5450a92 0x225434f462d8ba2)) (q (w 0x46e33d811b000a 0x1a6233dc5651109 0x1c944ed89d30566 0x1d443fe822d0536) (w 0xb44167826b0f4e 0x8416f46998faa 0x46c00286988d3f 0xdec1bf8822800b)))) (q (q (q (w 0x19c435c855a8237 0x208e363856a8d33 0x276c4f389d31101 0x221610181ff0cda) (w 0x225630482550855 0x18fa440c29b1101 0x172c2f34a4786fe 0x292e2b785109493)) (q (w 0x1982522c28d1489 0xb3a526c1ff0406 0x5dc2884a4f856a 0x743614a518ae6) (w 0x294e3f48021002e 0x36a52ac3b90955 0x27e431f4a578152 0xaf252dc2b314b3))) (q (q (w 0x16c42874a5d8cea 0x148c190856f0856 0x2986039834294bf 0x954531c5ab0c11) (w 0x15bc3498a5f0a1e 0x28c431f4a5f8642 0x299e1f383fe94cb 0x138a534c2b70bed)) (q (w 0x148c52f4a6b899a 0x29b6347831694bf 0xd52537c3070851 0x2292538c5230642) (w 0x3045114a7388f6 0x8843e487410486 0x11e449287c504c6 0x1ac22c8885114a))))))) (q (q (q (q (q (q (w 0x1e5c3e4874100ce 0x1efc0be889900e6 0xe6c253488580e6 0x221644280049133) (w 0x95c2bb80f302f5 0x249611086071036 0x288e13188bf1035 0x4040608a3d0485)) (q (w 0x88c1614a75855a 0x24244c4899d130a 0x238c0af4223917e 0x145253bc263119e) (w 0x14842e1841d0ae6 0x254451e8a7694f3 0x182c51eca23055a 0x29d44924a7b82fa))) (q (q (w 0x14342908a3d0442 0x2496131817d14f6 0x279c4e989db0c35 0x14442892493cf) (w 0x28f623d84a6924b 0x134c48485fd0b6d 0x170429084130836 0x98c110860b0a1a)) (q (w 0x26144a88a768bfb 0x154420985b6930b 0x182c2fe85c10aa6 0x2612209c2630442) (w 0x29ec2e08a230836 0x2494209826302fa 0x144220dc885000a 0x182c2b786010b56)))) (q (q (q (w 0x16ac28745fd8a42 0x17f42b7815d0c02 0x246a2fec60b0a42 0xf9c4e6488588ba) (w 0x115c1df84ac9237 0x204401089e2924b 0x27360bf84e2930b 0x12b24f1c8bf04b5)) (q (w 0x180440843c18782 0x4c41204a238aa6 0x153c5114a75826a 0x10ac2d885129447) (w 0x26fc14388fa94f7 0xc74191869e94fb 0x29fe13180048d3f 0x134a540c4690955))) (q (q (w 0xdc1a644d38aa2 0xc141a6403786aa 0xee01d82429507 0x10c453f85390b85) (w 0x10a220dc41b000a 0xc8e1918a7f81e6 0xd3a542c3f305c1 0x17242f84a87860a)) (q (w 0x2a2e2ba88ac9513 0x1702546c60b0a19 0x182c2508263086a 0x88a547c0050836) (w 0x2a3c3e0807302fa 0x88e00282630836 0x1c82546c5391519 0x2a343f687d114e6))))) (q (q (q (q (w 0x88e002841b0446 0x106e19e83a10955 0x1db2546c2610ee5 0x28ea547c45904c2) (w 0x23dc2f388550aee 0x51251dc287054a 0x137c1b182ef0c9a 0x17a42ce85cb039e)) (q (w 0x106a4b1c5e312c6 0x794104441b8772 0x15642f082d10596 0x2a4e22c876c9523) (w 0xcec0808a5701fd 0x1a407f4a5785de 0xf9c4de8a01152b 0x10141ff80c701a6))) (q (q (w 0xefc3b68a0185d6 0x2a4c25384ad0772 0x1cc43b3876b152f 0x98411185eb0eee) (w 0x88c54684a10c26 0x8061008a429533 0xe6c504893314b2 0x2a6e14d82d09487)) (q (w 0x11bc38a4a1f943e 0x129c34b8a43153b 0xcd42f58a1f095a 0x2a7e3b387310eee) (w 0x2a34250861304c2 0x88c5478a990446 0x2a664af82ce951f 0xba6174855709bd)))) (q (q (q (w 0x27de4f989f712c5 0x1b42550c9fd0f35 0x1c72551c5950426 0x84c46d4aa588de) (w 0x2a4452b84de954f 0x19bc34a86670c6a 0x114c22d845d08b2 0x1b40a24aa98786)) (q (w 0x23d4272833f0536 0x143c5488a57060e 0x132c33386350c8e 0x1164554866f0d2a) (w 0xf0c229845b08ba 0x1b6c55384de89cb 0x15bc27282d505b6 0xc6a272c3c3076e))) (q (q (w 0xcf252bc33d00d2 0x295c1a14a918616 0x289e51384aa94af 0x156c17b86810d71) (w 0x226644c84ac954f 0x2aae1ce839909f5 0x1ddc54b4a27944e 0x2a7a54bc7670e62)) (q (w 0x17ac54b876b1526 0x88c3b984a10c26 0x155c1dc89f69527 0x17a425681e50b96) (w 0x21e416582910bce 0x296a148c45d053a 0x7f410982cf0da6 0x27cc4b185550b2a)))))) (q (q (q (q (q (w 0xcfc03189b693ef 0x27dc16b87b105aa 0x149434b83b70786 0x290a4fbc46f0ade) (w 0x11bc4fb87410f2e 0x27de34b89f30bd6 0x296e16a82db09bd 0xf0c551855512c6)) (q (w 0x258e34b89f3076e 0x1d043cb8aa51485 0x14942b789f712c6 0x258e34b89f30bd6) (w 0x79c0f1898b0fad 0x296450082b3059e 0x15b44c549f793e6 0x4ac0d687551403))) (q (q (w 0x27cc33886c513ee 0x138c51d89ea93ef 0x1cf43d882d505b6 0x27dc3a08a4293d7) (w 0x1a5c4f98a1f08de 0xbac38e49f7894e 0x27d4143871f137e 0x11a44b189eb13ee)) (q (w 0x287c4f98697094e 0xe6c2f58223045a 0x4024b1c4a7095a 0x1afc2b649f58676) (w 0x30446f899293ef 0x28ec46782430296 0x28ee11084a708d2 0x258c52cc7ff0ea6)))) (q (q (q (w 0x139629284e492c7 0x8b455484cd0fad 0xb0412b4a9788b2 0x139454b4a9f82da) (w 0x11643cd822d0772 0x5cc03189e289cb 0x26de3ed8221136e 0x5a254bc2b31531)) (q (w 0x15b44c584fb0622 0x26dc3eb84cd152e 0x19c449986570d8a 0x1e6c3ec85eb06c6) (w 0x1b1423c871e8d8b 0x1f643df84e50956 0x114c22d84590446 0xb5419e879689cb))) (q (q (w 0x13944b146c585ae 0x13964b184590faa 0x290a4b1c2eb14f9 0x49c38989b788de) (w 0x1d644db872a8e27 0x11a44f587131476 0x287c34b89f3094e 0xb42389c3350bd6)) (q (w 0x27ae14d8205840a 0x28ee1cd8a091486 0x1c4e52c87130959 0x23dc121881d1389) (w 0x143c0b781750b66 0x14f4190856f0d26 0x18fa0b7c7db0e8e 0x5d65558a0913d6))))) (q (q (q (q (w 0x156416881c91431 0x11e4255481d8536 0x19b431f81751487 0x1c7c40e84cd152e) (w 0x1e6c3ec816f0fae 0x116c22987450faa 0x5be19a871308b2 0x13920bac16d04ad)) (q (w 0x248c40d416f82de 0xa42272c5f90f52 0x2a843df86ff0e8a 0x291a148c223045a) (w 0x12b450e81e50b96 0xb2c4fc85e70bd2 0x1c1414e889905a2 0xa443fe87510f4e))) (q (q (w 0x17e62378a3a8523 0x27cc17587410e3a 0x17ac5108a7d13fa 0x23ea389c4a7095a) (w 0xa7425680cf13ea 0xa4438987c50e0a 0x116422e86fe8523 0x2a4c0b782910e27)) (q (w 0xa462508613151e 0x14f419081730d25 0x1d144db871e903b 0x27cc34b84a70f36) (w 0x226619a85eb143e 0x33c37885f90ddd 0x129c2db83e30802 0x288427289fd13e6)))) (q (q (q (w 0x207426982210bd6 0x13962568899066a 0xac50e80990109 0x23ec16881010216) (w 0xa7425383350736 0x1c143ea80cf0e26 0xa4438984e5095a 0x184c5478a9302de)) (q (w 0x7440a240858942 0x5be29289ba8217 0xa4617980d30809 0x17ac28783450a21) (w 0x13961d8832e868b 0x108419645078a0e 0x12aa2fcc05f075e 0x18342e0481d8786))) (q (q (w 0x26de1d783329133 0xcfa4ddc5070c01 0x15742cd49f585d6 0x28ee23a84a6943f) (w 0x19e630a867905ed 0x57e12288ff02bd 0x291e2af815709d1 0x144252cc5210b7d)) (q (w 0x12aa0aec50f02ba 0x14b42df4a8f88ea 0x139a54bc60b1527 0x7e2551c51b09a2) (w 0x37435441f983f6 0x8844d08908954b 0x242e175890a9343 0x211407380ed0c49))))))))) (q (q (q (q (q (q (q (q (w 0xeaa422c69506c6 0x191c34a43a5874a 0x10c42e143ab828a 0x22ba556c5331553) (w 0x2154303860503f2 0x25ae218896a83f3 0x1334557c2eb09c5 0x2ace1ec859a9563)) (q (w 0x2a9245dc2a51175 0x11ac2534aa581be 0x28741684ab588a6 0xf642634a1d8536) (w 0x11042004ab7885a 0x3542014441887a 0x16da55cc2d505b2 0x17242d44abb89a2))) (q (q (w 0x2afe06780fa957b 0x141a560c207059d 0x11644fe45078a72 0xb5416b833e9587) (w 0x2b1e30884be958b 0x2b261ec842d097d 0x1b12565c3df0989 0x143a362c3b707b2)) (q (w 0x15bc300431f863e 0xb6416b886c959b 0x2b4614b82ca959f 0x103a047c08f0225) (w 0x181a569c2d905ae 0x224256ac5750932 0x2a0a56bc2db05aa 0xf342634a83806e)))) (q (q (q (w 0x2b6e29c887a95b3 0x16f256ec20f1285 0x18342de4adf8a42 0x108c02f842495c3) (w 0x10bc30885bc95c7 0x2b9e18084ea95cb 0x12fa574c5ad15c5 0xb6455e4aeb892e)) (q (w 0xc8428a4abd85b6 0x2bbe14b85e895db 0x1e5a578c4750e31 0x5f42a04af3941a) (w 0x2bde15682ca95eb 0xd5a57cc3f10849 0x2bc42054afb87b2 0x15b2578c2d905ae))) (q (q (w 0x182c2df4afd83d6 0x2c060b9825a95ff 0x1802581c2ad11c1 0x1a8432a4b05892e) (w 0x7f4292819e960f 0x9b45084b0982e6 0x1ebc39c8a130596 0x9841214739801a)) (q (w 0x1c64075840e9423 0x284e16c82d70f3e 0x2c2e13081531115 0x1e5c2168ac30f45) (w 0x2c365858767141a 0xb5420180c11426 0x1e6c55c877f05b2 0x7ac39c8a14961f))))) (q (q (q (q (w 0x296c27184fb03a2 0xb5c58787a7132e 0xb545508ab905b6 0xb4239cc79b05b2) (w 0x2b143b380631612 0x1e8c2168797141a 0x137c09c8ac30bc2 0x2a8450982db09c6)) (q (w 0x1ce43d5879b05aa 0x1ce458687a68e73 0x2ae43bf84030182 0xb5416c8a130f36) (w 0xd941e58a8a8e73 0x8435947978c1e 0x284e3ed801d002e 0x10a4212832b1509))) (q (q (w 0xec402b8332950b 0xd8a02bc34d06ae 0x56a545c387087a 0x7ac0b44ac5807e) (w 0x20f2584c4fb0a02 0x13443ce4b0d84ca 0x2c4622c88fa961f 0x179a3b4c7690469)) (q (w 0x147c5874b13853e 0x8cc0e885e8961f 0x182c3b0429f853e 0x4a4096892e962b) (w 0x2c5e2398820925f 0x252239ac92f0e69 0x88c3a6892f8c22 0x1a8c4c381510e62)))) (q (q (q (w 0x23943a480f301e2 0x1d1258cc2630442 0x25cc4844b17962e 0x2c5e2398b1701c6) (w 0x9fc4cf4b1b8446 0x71435184d3133f 0x49c0a5817102e6 0x226258ec2210eb2)) (q (w 0x1cc50d4b1f8866 0x14a4590c7311437 0x1d5418685009647 0x10cc3a487411646) (w 0x184428685c11292 0x2c8e131812f0256 0x2c8c21a84071631 0x14e413185c11246))) (q (q (w 0x2bdc12b4b198a1a 0x2c9614382630442 0x212c489c4d31225 0x1740b681730d46) (w 0x1cc45858151164a 0x239412181271436 0x248e11082631246 0x10c43a48b171629)) (q (w 0x248c3a085390b86 0x98c591874d1632 0xcc29d81a49247 0x248c51f8908962b) (w 0x2c5e06088ca947f 0x1cc458b85390e81 0x54c58e4b198322 0x12ec449874c963b)))))) (q (q (q (q (q (w 0x43c04f4893876e 0x224c47080a38146 0x374351805500b6 0x170c2df8ac10da6) (w 0x96c58e87311632 0x28fc12188e30482 0x264c3b082ad0442 0x98c4c481270e22)) (q (w 0x16e49189090eb2 0x55c02d89190de1 0x88451f8241055a 0x16e491890904c6) (w 0x182c3a68b1b0ec1 0x2c642df805b0c22 0x90412d8b1d0e62 0x88451f824311c6))) (q (q (w 0x248c48482631312 0x286c298873080b7 0x2532087c52f0e82 0xc1c3a6806305ca) (w 0x1d5428082230312 0x1d0429e85230e62 0x43c3a884e305d6 0x4ac2d483e50e92)) (q (w 0x17240978129025a 0x2136079884c821f 0x12087c10f0e89 0x183c3a68437080e) (w 0x1594183834f0b2e 0x155427e850105ca 0x1d444f4875509c6 0x1b4c297852307ba)))) (q (q (q (w 0x6240fe820700c6 0x286c3a080059396 0x4a409582610e62 0x43c3b0805b025e) (w 0x4a409580049127 0x16c0878761025e 0x1429e8730800b 0x4bc0948aae800b)) (q (w 0x38c1568258821f 0xa1c491c0fb0596 0x54c58582410182 0x224c110810f0ea2) (w 0x2c843a280050e82 0x23a2002c0050e82 0x52c0a981c509a6 0x902087c759024e))) (q (q (w 0x224e130822104ee 0x9040eb824b0349 0x2dc0878893038a 0x3040028759024e) (w 0x96c0b9881b1312 0xea087c2610442 0x69444981c503ae 0x43c35181510066)) (q (w 0x96c4c4881b02e2 0x141108759024e 0xcc0d0403b84c2 0x237c01d403382a2) (w 0x244c07a403b8182 0x96412b805d02e6 0xa1c42582cb055a 0x2c2c1308221024e))))) (q (q (q (q (w 0x88412184070076 0x1d8454f803b04c2 0x98411087111336 0x1a8c0a8819c80bb) (w 0x262412b80f103e2 0x984426800502da 0x33c378410f8442 0x1d1412488f701f6)) (q (w 0x38c07886a302a2 0x9844268759024e 0x1743a4810f0442 0xec4d8424b8076) (w 0x23fc0e2471184c2 0x1a8c1f980bf04fa 0x43c125881b0e22 0x49c02e8749109a))) (q (q (w 0xec13082210eb2 0x1760bb89688077 0x16543a8855509c1 0x1b4c2b983dd00ba) (w 0x286c0fe82070e82 0x43e09781291396 0x14087424b8eaa 0x1b02087c03b0e62)) (q (w 0xe8c2b683170d12 0x17ac50d850109fa 0x6b409780090256 0x263aa803b0e62) (w 0x10b430941ad821e 0xf742cc835504fb 0x18c18385650da6 0x140427e81fd040e)))) (q (q (q (w 0x286c3a089cb0312 0x6b409781290256 0x1cc43a4810f0eaa 0x43e02d80050076) (w 0x183c2d485c90ec1 0xd543a2843707ca 0x159436983dd0b32 0x7f41038063060e)) (q (w 0x272c0c4850109fa 0x4bc094812d0256 0x286c3a081ad880e 0x43c01d8731000a) (w 0x1cc4002824b00b6 0xf943a2410f8076 0x1d842e485a90497 0x4bc09683178ade))) (q (q (w 0xf7418b85948d47 0x4bc09681ad0eaa 0x1d044e581fd000a 0x62403786d31436) (w 0xec39881290256 0x24d43b0431780b6 0x16a420585c908d2 0x1a8c28783070496)) (q (w 0x27a42af84d1038a 0xc5c2aa81ad0eaa 0x4bc3ac8127025a 0x286c3a0810f000a) (w 0x43e01d873100b6 0x24096c4d1146d 0x286c3a085c90ec2 0x43c3a4803b0e62))))))) (q (q (q (q (q (q (w 0x1a7a004c55513d2 0x1e641aa84c10922 0x11643a6842d0246 0x113c14e86f10e8a) (w 0x27a42ae85e30bca 0x49c2aa800907ba 0x1d0403180050eb2 0x62403786d31436)) (q (w 0xec39881290256 0x9f2004c10f0e92 0x49e2688a71146e 0x159409384fd0ea9) (w 0x4ac1ee859b0b2a 0x1402d81fd025e 0xf6c216835680b7 0x88c271874d05ca))) (q (q (w 0x1d24004805b0ea2 0x1bc3a086d3021e 0x272c0c480631436 0x1409781290256) (w 0x402002c03b0e62 0x134451a400980de 0x16e1c2833c8077 0xc02087c53b15fd)) (q (w 0x10bc44c4127871e 0x4ae30685be8253 0x4be2e484730be1 0x17920d6c4591069) (w 0xec4196424b8ab6 0x1439a427d8a22 0xc5e2b78344800b 0x170a1a2c22704ad)))) (q (q (q (w 0x99409546a384ca 0x173c2d446d38a76 0x1c463058a588de3 0xc0218bc521062d) (w 0xb6c2674731807e 0x1cd613189a0899f 0x28823a0c5451515 0xdc43cb474588be)) (q (w 0xbd60e482f48e93 0x1a5a3a6c37d13ad 0x117c08d469786fa 0x114422b83628237) (w 0x1d5626688908ea3 0x1d6600280cb13bd 0x23023b0c143046d 0x19c0c4479787ca))) (q (q (w 0x1433c479982ce 0x22463078aca8cf3 0x166a449c2650b7d 0x98c2e048998422) (w 0xfb4073840e9227 0x224a4a6c30d126b 0xc3427d49698a76 0x28124d8c4cd1343)) (q (w 0x11c0b449cb8ffe 0x3fc05489dc93af 0x10324efc0050202 0xc4c43f49e981ce) (w 0x14410840b01ce 0x19bc356848c90ff 0x117c46b83fe940b 0x179c01788809437))))) (q (q (q (q (w 0x2206002840107fe 0x1fb2510c1c90291 0x1cba51ac47b08ea 0x28d651a872108e6) (w 0x131251fc4970855 0x1b72538c3d308ca 0x88450846dd81aa 0x2a2e14d85e69423)) (q (w 0x2a1a54fc32112b1 0x1032543c01100ee 0xc62565c0eb08fe 0x120c31f4b198d1e) (w 0x20a258dc00508fa 0x1446c48298432 0x259e002896691b3 0x1ef24e1c0051385))) (q (q (w 0x1430a47bd800a 0x3e002800e8c2b 0x26f230cc0050c31 0x1431249bd800a) (w 0x186e002861a8c4b 0x1982310c0050c41 0x143314661800a 0x1976002865c8cc7)) (q (w 0x196230fc0050c3d 0x140d94659800a 0x18f6002863c8367 0x18fa532c00514c9) (w 0x14526463f800a 0x279e00289e6949b 0xfba34dc0050d35 0x144ee43ef800a)))) (q (q (q (w 0x2116002884493bb 0x18fa002c0050ed1 0x14d435147698772 0xee28e803a963b) (w 0x47228ec6210cc1 0x140208ec0a90156 0x20bc12d4b218622 0x2c9609e82329647)) (q (w 0x13440b9851f0a21 0x197432881688a3f 0x5c00e86ca964f 0x2292594c7f50042) (w 0x18941b14b2b88e6 0xfcc0788424965b 0x172c2ab863e965f 0x2cc62f385e90b9a))) (q (q (w 0x354599c0cd0dfd 0x94e0998252966b 0x2cde24183090815 0xaf259cc0eb01f5) (w 0x6cc30d867501d2 0x98446746758cba 0x11c423586949677 0x15ae0f3856a967b)) (q (w 0x9743d6816d1139 0x118406b8418913b 0x2cfe42a860881af 0x10325a0c2e71659) (w 0x13a25a1c48701d6 0x15341b584e70e62 0x13bc3ff47318aa2 0x2d1e28c8510968b)))))) (q (q (q (q (q (w 0xc625a4c13d0319 0x259a5a5c6950d12 0x2d362f9881f0902 0x5cc5a7c8e70ef1) (w 0x15442a7851102c6 0x2d4e111879096a3 0x245258cc6251631 0x26e248ac25f060e)) (q (w 0x139a4dcc54f0aa2 0x6ec562c4e9158a 0x91a5aac5510a9a 0xadc3954b57850e) (w 0x2d6e3d9872a96b3 0x20445aec99b0e55 0x15341ef85910c1e 0x6fc0dd82150a9e))) (q (q (w 0xc845a887ca96bf 0x2d460fe8b5f0fd2 0x143a5aecb5d0fd1 0x2d445afc54f0aa2) (w 0xb941758b4496a3 0x239c3e54b458a9a 0x11d43954b618642 0x2d9643e872a96c7)) (q (w 0x2da60fe8b679022 0x2d8c20583e50fb5 0x2d843f44b63860e 0x2d7c288816316c6) (w 0x15442a78b510fea 0x1e425a8c77903fa 0x1ffc0fe82231692 0x7f424b8b669693)))) (q (q (q (w 0x2d7c5b28a2296bf 0x7f40398b490fea 0x148c3e5858d0ef2 0x2d262038b510a32) (w 0x1cc5b0c8b30e55 0x1fa429187cb0ef2 0x14945a4cb511692 0x1ffc42384e896a3)) (q (w 0x15442a681c3037e 0x2d245a889b88387 0x10bc219832c908f 0x2d460fe8b649693) (w 0x22c25b1c5b50849 0x54433b4b6583fa 0x984110825696cf 0x8841ba825a96d7))) (q (q (w 0xdd65b2879104c2 0x2db60e781d309c1 0x8844268b670341 0x88412d80f104c2) (w 0xdd45b2879104c2 0x66411089e286eb 0x2d943c8837500c6 0x153c2a98b048333)) (q (w 0x213630887f486eb 0x278e10c821b1385 0x201c27c8b59134d 0x2d143ed4b05908e) (w 0x63409c8b05067e 0x1f2c0fe80730316 0x2d96161825e960b 0x1d525b3c29b0c7d))))) (q (q (q (q (w 0x38c12f4b6f85d6 0xf7c307859096e3 0xb425b9c54d0a9e 0x22943ed4b75839e) (w 0x2c0c304846916ef 0x2dcc3fa854f0aa6 0x66410a8b511022 0x180a0ccc1bf0376)) (q (w 0x2d462a785531606 0x5145b9c6470cb9 0x172c22a85e296f3 0x6662c6819896f7) (w 0x153c2a982ad0c05 0x6660cc8b508b1b 0x88c03989110f21 0x6660cc8b6896fb))) (q (q (w 0x15602a819302f5 0x15340ca818f09d1 0x2d420c9c1990aa2 0x198c3634b518c1e) (w 0xa5c59d879096d3 0x63c0fe82d1050e 0x854543817a96ff 0x13544cb83070f6a)) (q (w 0x58c403836b0376 0x6fc423819900aa 0x3543c847b587b2 0x5ec2d181c30806) (w 0xb9418380610a02 0x1ffc2978afb06aa 0x1540b183d90f6a 0x211c40381bf0332)))) (q (q (q (w 0x18419740558fb6 0x6540c784ee8f6b 0xdac0088301169e 0x6640b181fd0a9a) (w 0x64c0bd4a878f96 0x6640df87ff150e 0x10a2543c055108e 0x1ba45af8071117e)) (q (w 0x15045824b4f8426 0x26643f48b4f0ef2 0x1f2c3da8a8709aa 0x211c403837100aa) (w 0x1562dc819902c6 0x2d72543cb7f0331 0x62c03987cb085a 0x1540fe81630ef2))) (q (q (w 0x204202ac199150e 0x1563fa805516a2 0x4409c830109d9 0x6543bc817b030e) (w 0x15442a6836b037e 0x211c0cc816303fa 0x21dc27441958e62 0x15442a681c30ef2)) (q (w 0x13540cc816303fa 0x70c0c98b548387 0x129a0c9c1950a5e 0x1b1c3a8856d0bde) (w 0xb3c0f6826b0cc6 0x1de40c3813b05a2 0x7f43d88543150e 0x265c4c583a30fb6)))))))) (q (q (q (q (q (q (q (w 0x201c0c987ff00aa 0x1560cc8163108e 0x14b44b68b6f0ffd 0x1544068847100e) (w 0x10120c9ca870ef2 0x1fd43e58459168a 0x153c2c883df07ba 0x8b40ad82150a9a)) (q (w 0x6640df817b0022 0x64c0dd8a87108e 0x23b43fa419381aa 0x15440681930c22) (w 0x1e4458187348327 0x5ec02a880d0326 0x211c0cc81bf150e 0x153c2c980558fb6))) (q (q (w 0x17242f241938a9a 0x66614b8b5a832b 0x23120ddc6210ca9 0x1f6c02a854d0a9e) (w 0x64e0c9884d037f 0x26820e1c1990f21 0x27022c8c8150b46 0x11ec39545ef81aa)) (q (w 0x64c29d87788cab 0xc3446687da8e63 0x1484403896d0fd2 0xedc0c9852d0ffe) (w 0x1542a6854f0b2e 0x101c5be896c901b 0x14b440687db0e62 0x25243fa47318326)))) (q (q (q (w 0x2042398c80d0e62 0x18443fa8b770caa 0x288a32ac7310c16 0x15342cb83b71502) (w 0x153c32a85bb00aa 0x2d843f447318326 0x1cc39887f506ea 0x204429d877912da)) (q (w 0x1cc60c986550b76 0xedc42882230385 0x19542dd854f0b2e 0x1de429680550a9a) (w 0x70e39881930a76 0x81c13188b10f21 0x70c3fa83df0dd2 0x153c29d85970ef2))) (q (q (w 0x19542dd80550a9a 0xbac20141938326 0xd0418687e88387 0x1ba41f0807106ea) (w 0x1f2c1db837106d6 0xdc621487e886d7 0x262a1bac45912c5 0x2cc2d443e182c6)) (q (w 0x186c062821b01fa 0x1a42059c34305de 0x42c26f46558c4a 0x864119410b89c6) (w 0x1cc62b385f08d23 0x23c4165480d88ee 0x211e2a78553052e 0x2160c980850fd1))))) (q (q (q (q (w 0x12b4426c4590fb5 0xc4401783ee90a3 0x199c40e820887df 0x114c423866f08d2) (w 0xbd41748a271662 0x5f429887ff099a 0xb2c0f287b10a86 0x1caa17ac29705a2)) (q (w 0x1ec42a18675055e 0x3fc08080a90bd6 0x1de40398203125a 0xb4416581e505ea) (w 0x2ad433742f5852e 0x26c40f5856d0d7e 0xba451380851332 0x150c29887ff099a))) (q (q (w 0x128430985eb0f62 0xfba042c7910326 0x22f41a1845908ba 0xfbe03987b1095a) (w 0x198c2e586bb1415 0xab416781ff0c7e 0x28744fc84690c12 0x153c2a9884d094e)) (q (w 0xefc1dc87b10a86 0x135407f810107de 0x2143bc854100e6 0xcd427881bf05ea) (w 0x2160c984a10c26 0x22f20dfc5251371 0x165428783b7060e 0x1542a8854d0a9e)))) (q (q (q (w 0x80c10c867485eb 0xb4416581e30466 0xa5c4968929027a 0x3fc05487b10a86) (w 0x88a1f7c0730202 0xfbc22ec79116c2 0x1cc17a85190ffe 0x21440381bf0ef2)) (q (w 0x64c25086130bd6 0xc1c1868370810b 0x26e440341bf8682 0x1c407f80e3037e) (w 0x12cc25d83df0dd2 0x15342a78595076e 0x28e405941bf80aa 0x199c104807101fe))) (q (q (w 0xb444fd865d0cb2 0x13343d88543148a 0x172414b85e50ab2 0x35417589c08167) (w 0xdc617587da85eb 0x15641d543ef8686 0xcf426f84e30616 0x1f6c1758a7d08aa)) (q (w 0x150c1f7806d04c2 0x1334174817d0f62 0x192c0a243ab8f22 0x138c310855907df) (w 0x1f6c17580d309be 0x3fc08080a91472 0x12ce3ff84cd0f62 0xce41e38b071611)))))) (q (q (q (q (q (w 0x2aac174807100d2 0xba63ff84b3099a 0xbac19cc45514cd 0x66417483aa8967) (w 0x149429888070ffe 0x183c408817d037e 0x2a428e41998fea 0xa6c02782b5005a)) (q (w 0x63452280ff0202 0x81c16888e7059e 0xedc1ef88bd0dd2 0x6fe03987b10a86) (w 0x27ec174c61f0d69 0xb441c381cd0ab6 0x17242a188370bca 0x13e419f4553948a))) (q (q (w 0x270c162802f134e 0x280c09c8189031a 0xa1c14b829b0f22 0x40405480c10aa6) (w 0x1ec42a18a4501fe 0x150426a877900e6 0x16540c9833509e2 0x1fd44088779037e)) (q (w 0x15062a6854f00aa 0xb4402586211499 0x150c14b8929125a 0x40407f80a90f62) (w 0x2934168455380e6 0xbbc34d8621053a 0x22f41a189e1009a 0x2a403987b10a86)))) (q (q (q (w 0x19d652688e685df 0xc6c28b868d02c6 0x15442a1854f080e 0x632346c307100e) (w 0x1fa23c8c13b0406 0xe6434688d90812 0x2342346c543009a 0x154c177868d06e2)) (q (w 0x172452280ff0202 0x201c28c87ff0f22 0x153c02a81bf0b2a 0xf1a177c0730a9a) (w 0x15041774371940e 0x183c40881990ef2 0x1fd2042c0850fea 0xbbe1ec819990a2))) (q (q (w 0x153c29e8595076e 0x15063e580550a9a 0x1d522a9ca8f0e55 0x3fc51c88ed13be) (w 0x2d4a22ec7ff08ba 0x129c2f3846b052e 0x1bc50485cb08a6 0x133434b8a2708ba)) (q (w 0xedc2ca852f0ffe 0x15342a1854f10a2 0x11763e580550f62 0x16543f483b70aa5) (w 0x11744038523146e 0x15342a784a10c26 0x1f2c0c980550aa2 0x62a0c9c5410ef2))))) (q (q (q (q (w 0x150c31089c3149a 0x28e40548a290f62 0x133407f81010f22 0x48c4f2867688bb) (w 0x11a43858b2f0646 0x10b45ac881f1232 0x117403786e900aa 0x2d744038779148a)) (q (w 0x39c06380fc88bb 0x59c18a89968aa3 0x1ffc22e87f48aa7 0x1654408852f0a46) (w 0x64c3fa83d90c1e 0x153c04287cb0a82 0x1f2a042c0550a9a 0x153c2cb83b705de))) (q (q (w 0xb3a0c9c0550a9a 0x1ba440882070b1a 0x153c2cb83df037e 0x6fe0c980550a9a) (w 0x114c22d83a10d29 0x6fc3fa84ad0956 0x134054802f0c36 0x1cc1a180ff0202)) (q (w 0x1ec42a18193117a 0x15342a78597076e 0x2cc1d5419380aa 0xedc1ef836b1022) (w 0x1494403853d0f96 0x64c3bc85310ffe 0x153c02a85930b2e 0x165c1db81990a9a)))) (q (q (q (w 0x1542a6854f010a 0x1a430c866680ab 0x18b2042c20900da 0xf6c26040b38562) (w 0x39c07686248327 0x6fe130881a8333 0x1982177c0270c35 0x286a1b5c2b50562)) (q (w 0x156431f43ab87ca 0x11762ce84fc87b7 0xf022a0c39d0c7d 0x7b427e43c188b6) (w 0x59c590454383d2 0x230417588408a9b 0x163606c861a8a9f 0x184e03380ed01f9))) (q (q (w 0x19de024804f0315 0x73c330468d8632 0x63431081e904d6 0x3b416782d10316) (w 0x2dd40a4469781ee 0xc5420746e9830e 0x299a385c1990c4a 0x1a0c1b182f7087a)) (q (w 0x62c02289268e57 0xb223aac167062a 0x1de6335827304da 0xbc41ff874109bd) (w 0x103c1d084430d2a 0x34c1f286971042 0x1de42d4854b018e 0xf9438586210c36))))))) (q (q (q (q (q (q (w 0x13343aa80c701a6 0x296c2f082d08eab 0xffa3aac75513fa 0x16a23d8c2f11466) (w 0x197e2a581b10cbe 0x21fc0bf83a71315 0xff422a84e30d2a 0x80c1f2866113f2)) (q (w 0x186c31084cd03fe 0x3c32f80c701a6 0x133406380d307ca 0xb544e6899682ff) (w 0x154c3d8817f05ae 0x1f2e11683e5099a 0xa342d482730595 0xf9431086610b9a))) (q (q (w 0x262a3edc0c701a6 0x1fa62a38a0f0302 0x1fd643f83131449 0x1de42d4854b06c6) (w 0x1ffe1f2870b0c42 0x60431f85591431 0x4ec4b3480782ca 0x201a09dc98b030e)) (q (w 0x87409d8181141e 0x4ee26685c90b52 0x123435687e90cdd 0x208420783a10276) (w 0x11543ff80e70aa2 0x8b42a984cd07ca 0x10041c182d51672 0x4ee1f2840305e6)))) (q (q (q (w 0x1a523f4c3a31511 0x3c30d865f0fea 0x8742d447f587ca 0xe8450c87bd0bb6) (w 0x1544410840f030a 0x154c22a87f501ce 0x10041c182d5099a 0x7fc1f2840305e6)) (q (w 0x2ce409d8726843b 0x4ec10e87268277 0x10da09dcb39045a 0x8761a9835107b2) (w 0x16a40f485df0591 0x1884327877902d6 0x63407684db0c32 0xf942a880fd0316))) (q (q (w 0x61a21bc2f305aa 0x152426d866103d2 0x9ac2ef829b0b52 0x188416782d10ef2) (w 0x874183840f01ce 0x148c21b806300ce 0xb9420084070b72 0xf9420182f305aa)) (q (w 0x16a221bc22d09e2 0x179416584d704e6 0x188433085cd051a 0x283c183840f01ce) (w 0x18c0338185043a 0x101c2dc85230202 0x100c17982d505ca 0x10dc0ff820307ca))))) (q (q (q (q (w 0x2ce438e413b8276 0xf9420182eb086f 0x1164200413b8276 0x4ee0d6813a89af) (w 0x4ec0d6cb390e29 0x1f2c11687550277 0x19dc20745518276 0x1a322edc1990c4a)) (q (w 0xf94410840f0742 0x5ac0d786968cef 0x3b40c586190c9e 0x176c347867701ee) (w 0x19de06380d307ca 0x1c62260c7390981 0xd8a346cad301d6 0xe04468830908aa))) (q (q (w 0x278417588c10e9a 0xf9434685db0cee 0x197a33bc0c701a6 0x19c07f465f8a92) (w 0x17923e5c0ed0d1b 0x6242ce84d9051a 0x197c0b587db0cba 0x186c30c800f0c9e)) (q (w 0x34c1f280f701da 0x13660ff8203018e 0x2c623fac4551491 0x208420783a10d1a) (w 0x34c11683e509b2 0xf1a26cc677018e 0xc3c18486250d4a 0x2784175874d11a2)))) (q (q (q (w 0x81c06380d309b2 0x11a426044d98cee 0x102c22786c50246 0x27f43d186f90db6) (w 0x19dc10384d905ae 0x186a260c0cf07ca 0x154426044d98d1a 0x1ec40bf44c18276)) (q (w 0x2bc426685530eaa 0x114434a417f87ca 0x102c41684a70732 0x12b2228c3e50956) (w 0x11c459e87510e9a 0x186c007865f08a2 0x11461f280ed0332 0x11c403380731631))) (q (q (w 0x1144410840f01fe 0x13040bf8ac307ca 0x4ec06380d3045a 0x1146075871482ff) (w 0xc4c1b18acb0e29 0x1c2c3d88451081e 0x1ddc3b383e5099a 0xd8c25983188983)) (q (w 0x5fc22845518d1e 0x19de4cd87148aa7 0x17922a8c6250aa1 0x22cc38a45598ab2) (w 0xe843a285510092 0x13042a98821081e 0x1d9c06380d307ca 0x4ee0bf813b0eee)))))) (q (q (q (q (w 0xbac3a683810aa1 0x34c1d08b1913c2 0x9cc335417f818e 0x6340f1816a84e7) (w 0x1bc0c644c18312 0x103c02781888aa3 0x19aa027c0ed00ce 0x13042d481490352)) (q (w 0x2114327864b087e 0x188426780730612 0x39c0cc86790c32 0xe0c20582d701da) (w 0xc344ed8678887f 0x197c21f455385ae 0xb5c07680e7001e 0x1a964ed843f8816))) (q (q (w 0x154a125c5cd0495 0x17342f245538706 0x100c2a986a48d8b 0xf94205822d0802) (w 0x154e41080ed01ce 0x5240c581a702d5 0x1a5a0b5c4c11442 0x3b43108a31149a)) (q (w 0xaf416346a581ce 0x5240d481a7039e 0x80c3ed41a99442 0x6240c6816509ee) (w 0x197c0b586a50352 0x3c32786730c96 0x34c07b86190c42 0x39c09d822d0aa6)))) (q (q (q (w 0xb5c41080eb01da 0x19e215ec3e50816 0x3b4073843f061a 0xb1e1c1840b05ae) (w 0x197c45e839b06c5 0xb540cc800f0cf2 0x16a221fc40901ce 0x13d6136862d09ea)) (q (w 0x10041c189db087d 0x4ec15e84410c26 0x3ec1f28403045a 0x80c146824a8aa7) (w 0x197c35c8697149a 0x31c31083e5001e 0x92e11680ed01a6 0xac42e884f50595))) (q (w 0x1a5c5108a4d0312 0xd6422b84f5891a 0x3ac15e843d0496 0xf94007865f0d5a) (w 0x193c310864b02d6 0x34c07b80c70c32 0x8b409d80ed0aa6 0x497))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2150098844208105591415719610859524),(4,2751627281),(7,1805979735667294212),(11,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,702641815212294172),(25,70124486754712069675851909),(27,8560262142083443769477),(29,1071983720276877513),(39,391858250309730311),(42,235),(43,591805464962424588981524570308),(45,490936345016475718),(46,1071984270167023791),(66,1480779323962796200058799742124041),(71,544759511306622050728527675525),(81,62870636581021727692275848),(89,8523726907),(107,46733271146525),(133,88255311515560969450618884),(135,140204444156073),(137,66498963579883003948712076),(141,5704917069),(142,423372451913834515),(147,130305551278212),(148,1148554809278390456),(149,1148554809748234424),(150,1148544913942175945),(151,69826371133527),(157,6678478025947488116821),(162,10773132750418941878276),(163,10773348923201055662084),(164,10773348927599370608644),(173,810742502202318980),(174,9187550532977523703905),(175,68915560935102388437680260),(176,1026919682362613892),(180,1324083581899038726),(181,5963751411287831749918539980521476),(183,140203236540585),(186,855785096216961193),(189,1035923583082487942),(191,2069055872175530512189982955970566),(201,68010268698602296885641361),(202,8523710524),(204,1842020080779714564),(212,787418121219363617892926210052),(214,92364815532052),(217,1806001728584532012),(221,1328598175166021636),(223,104465752727702),(225,454910297112125460),(237,7047484998006233858196),(252,633902377769191260138602070178),(256,3154370577),(258,4026900497),(270,74961961069238044528771208),(271,1842004136921817106),(273,1026920227353051177),(293,3671532122687589764106962354905111),(297,8634116660276118233255),(313,1819488887564034066),(316,4899127313),(318,574474002033391393989526339718),(320,124258908332187),(321,8523595807),(328,55531511914501),(335,50581092057133),(339,12685050012),(341,1153058409375604937),(348,572024229194063903),(350,54710091988557974362300457),(355,16617256724097336137551593663621160964),(361,80273342496835),(366,887298196832829572),(367,896305396087570564),(368,950348591616016516),(369,124804368744580),(372,1643872141999194156),(375,14647012043646870560774),(378,454910296508039221),(379,11953940561512800755716),(380,11953940565911115702276),(384,112163609419908),(385,125357748953220),(386,125358017388676),(395,140204444541154),(396,12027736546106405347334),(397,12027736550504854511622),(399,8781695141208057831625),(401,999917878962102407),(406,963883583378350214),(407,1035941177416278150),(408,1035945575462789254),(409,1035945575865442438),(412,6107603012),(418,104466155503782),(433,15053020595190753755202),(435,923326993851793540),(437,1819524075560099884),(438,932334193106534532),(440,262472305868950137102397882384),(441,986377388634980484),(442,6789217026189516513353),(443,119860593524899),(448,7181475908),(463,55528558764037),(466,38387453479846891496267846),(468,6936804533563641110676),(469,67076048461901),(480,6510190609),(493,2211045120615058287353740191547438),(496,91816603738213),(503,14905203422929881440260),(507,119861130453138),(508,4501446957881608413234),(521,9408960999258379182261),(524,50581561843732),(525,53331616145476),(531,118761685827731),(539,109957001838612),(543,1115166582181540838953861840737889918084235268),(544,52232909922324),(546,633896030576569881606447734944),(552,92364815532055),(558,67627347927078),(583,1148555359436914878),(601,55531444805705),(608,10847144905045612494854),(615,224307217989731),(617,15436906723),(619,53332018872340),(620,14647012054642255347716),(626,1076486768202145926),(634,748559227640110953557411049484014388362040828706287694654295984214675046877167620),(639,56631425687559),(643,1121527714492768390),(644,69827176357919),(645,4899282966),(646,140754200363189),(654,262463237744553761983627837444),(655,130857387729065),(672,2251609936497483573855380341899308),(673,56631426015279),(678,463924642588205063),(679,454914145604149284),(680,26391030824977),(681,54710091988554125937025044),(684,67076987781165),(685,1639370194458083372),(689,130307430383788),(693,1648378493358686257),(694,1648386740299874350),(703,1144045712428294318),(709,8412616116498780954676),(710,119989023840511190087385094),(712,495452590168531017),(730,116010826121366),(748,139654822838458),(749,1012661249297580975106837069828),(759,46733808074805),(764,122608969900183),(766,1148554809681100897),(777,47831507435527),(778,1751936540138848260),(779,40134926188580),(780,1769950938648330244),(781,1787965337157812228),(782,2751643665),(783,1751958533056086060),(784,1823994134176776196),(785,846776247694688277),(786,1842008532686258180),(787,7748447747163028619411),(789,3252489),(790,69826370846779),(792,3318031),(794,3252501),(795,108312969494662),(796,3318037),(797,3252503),(798,25994340227052891329839108),(799,262470492037476332793191841836),(800,3318043),(802,3219749),(803,3252517),(804,3285285),(806,3350821),(808,3252519),(809,3285287),(810,222855202075917003446466691076),(811,3350823),(812,1769972931565568044),(813,1787960941393371154),(814,1783483730447679532),(815,1801498680323637266),(816,1819512527466643500),(817,1842030525603495980),(820,454914694219014180),(821,1819486138784964626),(822,483359),(823,14499618272979467206722),(824,14942340130748496445506),(826,14905446633253886042150),(827,92367500271656),(828,247610980104290664207699984388),(829,131404458352762),(830,3252549),(831,184668476852469765),(832,3318085),(834,1787985130246430726),(836,3252551),(837,3285319),(838,2751643655),(840,32989308690468),(841,1148545463832068262),(842,14610298737421724516418),(844,269902968788186869195566759980),(845,207993875794555023565875363844),(847,579421832775745762476176982148),(848,3318097),(849,136904768684201),(851,80273342496875),(852,756685010740740136),(853,1026900988382969956),(855,900800198816596040),(857,80273342496852),(862,1143994578694602878),(865,963850593599782998),(866,7248248891),(868,1035908187637710950),(869,1008886589873487968),(870,810728206269186100),(873,140204444491945),(874,657604719426961424),(878,486444290797903913),(884,88255274414896243317981188),(888,572011034853392434),(893,1031448572636463213),(901,123616465476733269268643844),(904,140204444541112),(905,10469777501),(909,80273342496798),(917,67792777968065419576748815993490915332),(920,572024229798330447),(922,136901949825159),(924,1777731),(925,8449626707037906501692),(927,454900949786730532),(928,15053034108739421585474),(930,6778691661),(932,1148545463630962895),(934,55531042119757),(940,1823994134915096582),(942,454900949786730537),(944,454892702778163205),(948,17614238560735380151456110419145769004),(956,1819482840182947858),(960,1117012568181407864),(968,55528357437448),(971,454914145738465353),(972,56627600588807),(974,1044962122311188649),(976,6789217068525345276052),(978,9445804950009323200717),(980,9408969982265559056532),(982,77077654905419305472770198),(984,454917444139106381),(985,8523317279),(986,1035941177416278183),(988,1116972980930379896),(990,2048766033420227578026672261546020),(997,5838807047),(1012,69825297244231),(1018,6107603004),(1030,572024229798355023),(1034,463922444504809545),(1035,5704687638),(1036,828761848849604741),(1037,104465954152598),(1038,53332622778385),(1039,8523595838),(1040,51682885672982),(1041,1837529677708247086),(1042,69825297276990),(1043,53332152991775),(1044,46733271195701),(1045,9408812373322977894598),(1046,6510329933),(1047,1071984270166614182),(1048,1153061708313116883),(1049,51682885394454),(1050,50583374045204),(1051,8523579452),(1052,1013428127551529110),(1053,60480052568134),(1054,9445854480807251869865),(1055,12950091770787864870978),(1057,8523368657784919367830),(1058,2150168177918503742550628840783876),(1060,136904298799288),(1061,621503028255454755554388623508),(1063,1053947328648847525),(1065,1071984270166769833),(1066,1148546560659128482),(1067,69825498669118),(1068,46733808001044),(1069,12349366422),(1070,454896551270359060),(1071,109957001838615),(1072,79168125870110),(1073,8523579445),(1074,1017933926738911410),(1075,68914527372429977790414868),(1076,136904768684213),(1077,45633759518740),(1078,572010484829143110),(1079,69825498677335),(1080,6174711861),(1081,13540387581146570522690),(1082,274854729019115366590001463342),(1084,393245),(1085,140204444549336),(1086,8523218975),(1088,20272877098944614066588075082010214406),(1089,15905800245),(1090,8188076061),(1091,2150183033198643116711202311913476),(1092,67627213692964),(1093,101167217803412),(1094,1126004373065261210),(1095,828761849185075261),(1096,9408852909568585629841),(1097,140754200363177),(1098,631424986680919950936589779111),(1099,15905800284),(1100,9445795942808658747537),(1101,137454121795771),(1102,631420149206582900915682164886),(1103,8523710556),(1104,1044961022799618212),(1105,50583239802933),(1106,6510329941),(1107,14966071381),(1108,9445804950007913750701),(1109,1153052362061512877),(1110,77380034159485224383807692),(1111,1148555905367113890),(1112,434224),(1113,5838725128),(1114,47833655091231),(1115,810740297742491700),(1116,1153052362061512757),(1117,1031425481885720733),(1118,43985364631593),(1119,1237000),(1121,98966516178965),(1123,900805693085909013),(1124,414377898519330836),(1125,4899282964),(1127,103366442524836),(1128,40136872591401),(1129,68916151226358013647814697),(1130,810717758425366580),(1131,67076383940677),(1133,1071984268623085677),(1134,1071984266475053137),(1135,1237012),(1136,1450046),(1137,136901815607429),(1138,136901345706132),(1140,1017928977325973682),(1141,810740298078134312),(1142,6510256181),(1143,900812295524917382),(1145,59379802611732),(1146,59380406452284),(1147,8633927506343123763357),(1148,6174695484),(1149,50583239688252),(1150,454910296508121129),(1151,828761849185280148),(1152,46732801359908),(1153,515045322516465967765447049350),(1154,136901815607460),(1155,92368641007625),(1156,136901949825174),(1157,454914145604149277),(1158,69825297104947),(1159,436895898602676292),(1160,5704687624),(1161,140754200232117),(1162,7342659923133277651031),(1163,810701265616691252),(1164,507933),(1165,53332421550148),(1166,50583239368724),(1167,98964569751600),(1168,1220630),(1169,101167015624724),(1170,53332018831433),(1171,47834460635158),(1172,454892702174330888),(1173,8188166197),(1174,3556835333),(1175,136904298913976),(1176,67075914039325),(1177,2555846082063747991168796903096350),(1178,5839044627),(1179,4026867729),(1180,67626274054214),(1181,14362632343),(1182,1044961022799282285),(1183,9371972920119111884869),(1184,47834460299284),(1185,1153052362061488304),(1186,495452589698629654),(1187,5839167517),(1189,46734747344916),(1190,56630687899667),(1191,136904701649080),(1192,17047216301),(1193,1121523316177813670),(1194,14362534021),(1195,105016045437084),(1196,1013430327178879174),(1197,1117010915222388856),(1198,109960826789897),(1199,56631627227183),(1200,69824693108765),(1201,6789217026189180969033),(1202,109413756452999),(1203,314470321470415540720478142508),(1204,17181909161),(1205,1121523315238314168),(1207,68915412937760300121620500),(1208,136904834711624),(1209,12818833502),(1210,101167015452695),(1211,1040435979876712623),(1212,463918595878494230),(1213,1153061708313157822),(1214,1022418282630906004),(1215,9408852906269715513494),(1216,1040432680938946695),(1217,463918596079820822),(1218,1144034165945630846),(1219,8449437547608159715461),(1220,101167217893526),(1221,60480052568102),(1222,9408852906269715611798),(1223,1017928977191755954),(1224,8523522077),(1225,77077654905420954740211862),(1226,8301827554674377588872),(1227,56631627399206),(1228,463926292795432998),(1229,8523538463),(1230,1144015472569794708),(1231,8338788611661828890771),(1232,495452590436966473),(1233,1044961022799618249),(1234,1071984270167023814),(1235,8523726910),(1236,9445881505702812680354),(1237,126454307012669),(1238,109961632350269),(1239,6510329885),(1240,495452590638293065),(1241,12080873533),(1242,63777626147688221615734916),(1243,1035950524204638342),(1245,633902378359536630985406341254),(1246,262468981064678267941168398340),(1247,56826302738913760392159300),(1248,382843355748802580),(1249,2150190453584585897409895756611588),(1250,6678428501746964791380),(1251,1946222597),(1252,53332488708127),(1253,1026940575633997924),(1255,69825498669141),(1256,53332421550111),(1257,5704507411),(1258,4501496501875354673202),(1259,1324083581899038729),(1260,136347965653055),(1261,5704589317),(1262,25390246441303524251942918),(1264,454910296977907753),(1265,2150190453584401461496005454520324),(1267,1787975785739788319),(1268,51682885648403),(1269,368657),(1270,9371914346387263750270),(1271,6510256208),(1272,876604),(1273,876636),(1274,454910296508121096),(1275,1765480330611507246),(1276,753723),(1277,69827176046639),(1278,6174711875),(1279,69825296998447),(1280,110621361538171436483854374),(1281,103366241058964),(1282,2555846082366163931527589801771038),(1284,262470492148165809933201719312),(1286,4899495977),(1287,7181475876),(1288,103366241099924),(1289,119860593524820),(1290,4021845122763840700453),(1291,56629546868774),(1294,753709),(1295,9445777926760882086064),(1296,10773348927599706152964),(1299,56631426293839),(1301,9445881511203122577584),(1302,59380540940356),(1303,8523702366),(1304,8523595835),(1306,139652338819167),(1307,1148544913740849353),(1308,56631627014151),(1309,53332488675359),(1310,69825498677279),(1311,9408852905719624155286),(1312,69827176439887),(1313,53331683303455),(1314,1040443),(1315,1044961022799421613),(1317,1148545463832297638),(1318,1819512527466668073),(1319,8523218991),(1320,127558852821167),(1321,981902380337037398),(1322,53332622827593),(1323,98531217821736868141146180),(1324,140754200355000),(1326,14757962747159198941214),(1327,1148544913472413897),(1328,43985364615209),(1329,1148548762098712766),(1330,2576128491365168170659189658861612),(1332,69826371108895),(1333,56631627382820),(1334,15052930516600733884422),(1335,999917878961684551),(1336,9445746397714998100125),(1337,69825498619935),(1338,103366442524835),(1339,9187505472788638302376),(1340,75264155635147806638129303),(1341,70126220933327874010955926),(1343,999917878962077831),(1345,70126110225837986101665990),(1346,69823657410009289765077124),(1348,8523726942),(1349,8188035117),(1350,1026922432013565992),(1352,463914747386470468),(1353,140754200338616),(1354,4899127303),(1355,140204444524728),(1356,56631627333679),(1357,393261),(1358,756658070088278056),(1359,8523409192380991725769),(1360,753731),(1361,1121526065091354820),(1362,6678478045741919027240),(1363,32946918275626545650696196),(1364,1121523864994128056),(1365,56631426162767),(1366,1121522215726686392),(1367,454917444139032612),(1368,463926292661215268),(1369,9445795942809799827632),(1370,6510305367),(1371,9445746397715669524640),(1372,5704802357),(1373,1126026915805282482),(1374,8523374642),(1375,5704491030),(1376,4161085457),(1377,6510256195),(1378,71335183677961894102401192),(1379,9187491980684071469264),(1380,9445746397716005183689),(1381,50033618206751),(1382,1153061709118496990),(1383,69825498636355),(1384,507957),(1385,5839020054),(1386,1153061707440578750),(1387,55529833930793),(1388,77379554490087314904318097),(1389,140204444418249),(1390,9445804950007712161961),(1391,140754200355032),(1392,1148554809748234456),(1393,999917878962176135),(1394,136904768757975),(1395,70126147164359930502480004),(1396,1130525566757953671),(1397,77380661308244735987212496),(1398,8781695141207319584934),(1399,7248511029),(1401,13422321705),(1402,9150634525732254580777),(1403,1564732),(1404,999919528296767638),(1405,8560302678878136598664),(1406,1648386740299874343),(1407,140204444549304),(1408,1040432680939102358),(1412,10847149439983603220486),(1413,125906229469332),(1414,1153058408301666473),(1415,127008962560169),(1416,53332018757692),(1417,67076383744045),(1418,75262421465556245397282949),(1419,9999818793),(1420,252563344724350999821138575364),(1421,2576128491667288936085707345477676),(1422,136904567357609),(1423,1148554809278275768),(1425,8781695141205238923414),(1426,454896551270432809),(1427,32038674249289998237229062),(1428,1008926177124515936),(1429,69825498636373),(1430,262470492037476332790507159556),(1431,122060287959187),(1433,85767544545301),(1434,10469416981),(1435,572004986935435337),(1436,5838725140),(1437,103366241099940),(1438,119687567288493311217205314),(1439,77078245444454833737531554),(1440,17614096571487847391846150224063021060),(1441,69824827506719),(1443,1071983720276967590),(1444,9187491977934352736390),(1445,2150187984958800258232302042628102),(1446,2576168108165991834075945559752735),(1451,815249400095998013),(1457,8191327264456402321558),(1458,9371783756843356307606),(1459,262470492037476332793393266734),(1460,1652879341253935148),(1461,104465752727718),(1462,55531914371117),(1464,104465551376407),(1465,1319612968828518444),(1468,262460819671553603842240454660),(1469,7248502869)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753263,get4 s2753263 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753263 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6a40c68207078d 0x19e41af847d117a 0x1024075843f167a 0x197c34e86730c36) (w 0x1864310864b001e 0x13d20d4c22d01da 0x3c32f86ad01d6 0x193c310864b02d6)) (q (w 0x8b407680f70c32 0xd641ad837b095a 0xf9412583ff0352 0x31c06982bd0276) (w 0x3ac38c855301ee 0x1894510804e8353 0x13a125c64d0bb6 0x197c324800f0292))) (q (q (w 0x9b42d4400f8356 0x174431682cb09e6 0x9b61018a4d06d6 0x1de42f684f70b51) (w 0x192c13682cf0dd2 0x3fc03386211632 0xb2c137811884db 0x7fc5268095055e)) (q (w 0x3c22f836284df 0x34c0638ad30496 0xe8421e83e5045a 0x154c0d482bd081e) (w 0x5aa1afc3e50276 0x1864310864f0c96 0x1cac039830d061e 0x9b20b5c48d06b6)))) (q (q (q (w 0xe8423e836305ce 0x2b4c007824b081e 0x5ac1f280d3018e 0x1ac420783a1001e) (w 0x34c0638ad30496 0x154c0d482bd07ca 0xd7c1ff822d0276 0xdec17b400f87ca)) (q (w 0x3c07f84ad00e6 0x6a4569824b0d06 0x4ec2a980d3018e 0xf941af83ff045a) (w 0x5ae297821c801f 0x1ba41358a1d1385 0x1bc13782d1059e 0xbdc1ae89e70c5e))) (q (q (w 0x192c125868307fe 0x103c0338b190c42 0x2b4c06380d307ca 0x3c4598073045a) (w 0xe842a9813b06be 0xaf41f281a9081e 0xac19b8678801f 0xac19b88868353)) (q (w 0x87620780fd0742 0x6b2136c02b0201 0x110410e42bd801e 0x100420183831042) (w 0x3c228435d87ca 0xcdc0b5876a86bf 0xb9438a88b300c6 0x4ec3b984070b72))))) (q (q (q (q (w 0xf941af840f060e 0x12407f413b801e 0x1ddc3b383630c4a 0x117c21e840f0742) (w 0x31c069813b07fe 0xf941af8821057a 0xdec256400f801e 0x8e20b5c3ff0277)) (q (w 0x1b7409e82bd8bc2 0x10040758717066f 0x24aa1afc82107ca 0x2114204c5450a96) (w 0xb1c33c830908aa 0x208407680e706be 0x100c1c1840b05ae 0x8e2163c3e50802))) (q (q (w 0xb1a14ac13d052a 0x35438b42c793b6 0x208407582c706bf 0x2ce438b42c7801e) (w 0x1e3c21f821c88af 0x19e221fc2d50c26 0xb5430980e71196 0xf9420084030706)) (q (w 0x152410d85a889eb 0x3f41ae81a90a96 0x6a621f84f5081e 0xf94200833708ad) (w 0x184c0d44337801e 0x100c1c182d50882 0x1c5a0d4c3e50802 0xcdc0d4435d81d6)))) (q (q (q (w 0xd720d4c2c7001e 0x2b2c38b433781aa 0x19c4598716887f 0x1e3c3bf83630c4a) (w 0x1a340bf443f887e 0xe8421f87b1099a 0x31c1f28337081e 0x19aa0bfc0d50efe)) (q (w 0xeac1b143378c42 0x10fe23e84830b92 0x6a406a800f0e2d 0x192c4e186e88883) (w 0x188418c826f143a 0x19c037845f0c5e 0x103c1b189e700e6 0x121456588b30cda))) (q (q (w 0x354125868f01d6 0x1e3c22083e5018e 0x3543bf82c702fe 0x5fe4ed81a9001e) (w 0x50614981410471 0x6b20d4c19901f5 0x3c0bf876501aa 0x6b614d8558801f)) (q (w 0x148c125c3d90699 0xb1e14686c484df 0xc2617683091659 0x144a220c6850cb9) (w 0x9c33f445782f2 0x9c016818c89eb 0x154e110825a89ef 0x15662a585490b51)))))) (q (q (q (q (q (w 0x13022edc5230d25 0x174415c45ed8c9e 0x9cc1d186708573 0x28bc2d0890d0be2) (w 0x174413585f484e7 0x14642b789a484d7 0x117c22a86948ba3 0x18b614786908c27)) (q (w 0x18be15782b30cb9 0xc26173830f0611 0x95a335ca350ff1 0x156a339c1350266) (w 0x15bc5a3467f870a 0x1a04325468589a2 0x1ff4342880e8d03 0x1a143c6468d900a))) (q (q (w 0x1540e246918f2a 0x111602a8444838b 0x22b234bc05511ed 0x15442746a580aa) (w 0x1b1602a88548d5b 0x1eb236dc0551325 0x15400b46dd80aa 0x7602a801c802f)) (q (w 0x1a7a010c0550041 0x1540fc469f80aa 0x1ba602a8b3e83f3 0x2272129c05504a5) (w 0x1a143ab405580aa 0x1cae09987530ec6 0xb423a8c0170d99 0x5f40bf47558406)))) (q (q (q (w 0x227c10f89d482ff 0x8400e86c8843f 0xe9c41d4779802e 0x27f41788a050742) (w 0x1a4a3d6c3e507fe 0x743a847b18a4a 0x157c27447518042 0x1ffe298814f0fb7)) (q (w 0x91609a81310489 0x14c40a7855f09dd 0x1cee143873a900f 0x12361ac835b0919) (w 0x204600b80210d51 0xf943c680c70e15 0x211e130800e9083 0x10227fc4ff1611))) (q (q (w 0x13740a34041810e 0x1894024840e810f 0x31c0cc80ff109b 0x11c409d836307ca) (w 0xffc01789fd08d6 0x8ca09dc83507ca 0x2134459484f8b42 0x21361f280c701d6)) (q (w 0xb42428c4850e2d 0xa4c33048558392 0x21341b148778512 0x1eb4393487f940a) (w 0x2c04341834105ee 0x103c071819901ee 0x21fc1d0839b090a 0xffc01789fd0276))))) (q (q (q (q (w 0x211c110883507ca 0x52c30781f88f5b 0x1fbc2f482870492 0xbc41c282451006) (w 0x11a40078b0b0f5a 0xffc41a80c10276 0x1eb6423822107ca 0x179a44ec29d0de9)) (q (w 0x211c3d68443111e 0x1eb641a80c10442 0xd7a447c0d50f11 0x4ec178887f090a) (w 0x20d41ff802f13fa 0x19e2178c3e50f5a 0x103c07b80ed0682 0x31c43f83a10736))) (q (q (w 0xffc01789fd0276 0x3de178883507ca 0x1974314820100e9 0x123430d86151166) (w 0x21043c686b1062a 0x18a60638307161e 0x3ac0cc86b10919 0x1e2c14d8629081e)) (q (w 0xb9c1c28aef0bd2 0x4ec0bf82f101ee 0xffc01789f913fa 0x3c3d6883507ca) (w 0x3dc23f835e81ef 0x179a07bc7ad106a 0x14f4559413b909e 0x11fe22c80f685e3)))) (q (q (q (w 0x2132246c28d0595 0xd8c314cb3901a6 0x1ac659c87228cf3 0x2c040b185030e4d) (w 0xe9c49380e304b6 0x10f438c8a050742 0x211c00780f708be 0x1b140ba47ad8442)) (q (w 0x5d650882a50d2e 0x24ec12d48418442 0x30459c484d8266 0x1eb4426800f1082) (w 0x101c110884708fe 0x19e637c86789083 0xb0436286970751 0x121442086788753))) (q (q (w 0x117c23f843d0f5a 0x1e2223fc0f708c2 0x11fc48b4679922e 0x19603280fe8df3) (w 0x10f41b186291409 0x1dfc428862981ee 0x11fc07b845f0df2 0x10f459c8a0488ff)) (q (w 0x1c8a37cc45f08b2 0x8b444786f9090a 0x3dc22c87a308fe 0x82c10781c48f5b) (w 0x51a420c53d033e 0x185426e81d10c86 0x8e42d080310bca 0x3b407385ef046a))))))) (q (q (q (q (q (q (w 0x249c426c17f01aa 0x10f450283a1052e 0x117c3d684a108fe 0x1eb623f8ab901ee) (w 0x3540758ad30df1 0x1eb4242847f01ee 0x1be60a98b3a88ff 0x1eec31484850e5d)) (q (w 0x11fc07b845908be 0x156362805481ef 0x3ac37783a9037d 0x20d4060882101c6) (w 0xb364af82cc837f 0x20d400780cf037d 0x3dc41080e310b6 0xea406e871a837f))) (q (q (w 0x5c407586ef1032 0x88402a881b04b6 0x38c42d800f08c2 0x6fe07b81bf1042) (w 0x3dc0df835d1041 0x2084423835c837f 0x66a0dfc0f7037e 0xa5c426435d83fa)) (q (w 0x11fe029819a8753 0x3dc4108ab90751 0x184c1ff41bf837e 0x18a600e88108753) (w 0x3dc41080eb0e5d 0x88458040f7837e 0x1eb60718820837f 0x2d02408c199087d)))) (q (q (q (w 0x121c38a484d85da 0xff417981a890a3 0x31c069862490ff 0x20d443f821c915b) (w 0x103c16b843f08fa 0x3dc2e483ab07ca 0x221c4fc821e843b 0x87406380d307fa)) (q (w 0xb5c21f848308fa 0x17241d583e5081e 0x22b40e1421d81ee 0x95c33d8514843f) (w 0xc5439381730a56 0x1c7410e8403115a 0xb5c21f85c9060e 0x3dc24383e5081e))) (q (q (w 0x874187821e843b 0x8844238b0b0e4a 0xb5c243800f087e 0x8761f280f7081e) (w 0x20420d4c26d0351 0x3dc24380d30e32 0x2c2c392421f843a 0x100c16a881105e6)) (q (w 0x3dc24383e5043e 0xd8a007c00f043a 0x11f441a83830352 0x30420182d50906) (w 0x3e00780f707ca 0x11541b180d30331 0x102c16b85c90756 0x20841f2840307fe))))) (q (q (q (q (w 0xf9459b81a981ee 0x133c378421d81ee 0xbac1848199066e 0xc3410e80e705da) (w 0x102c02682d71462 0x3dc007882107ca 0x2a241d181a8843b 0x3c07b83e50816)) (q (w 0x2a41fe88808353 0x16a40588272843f 0x20d422a8b4b09e6 0xeac15a83a3043e) (w 0x28c42e4881f1512 0xf94205804d05ae 0x8740d480f71042 0x266c38b400f801e))) (q (q (w 0x3e00780f70163 0x8b41f2835f0805 0x6a607b8487001e 0x8762f9856b0591) (w 0xb2210fc3cb0989 0x7442ad426d93f6 0xa5c2f2823909ba 0x19c435c800f07fa)) (q (w 0x11f424185c90756 0x6a60d482d501ee 0x8e40e88031010d 0x228a043c2970bca) (w 0x6a61f2800f0352 0x32406c861b0c25 0x21a139c40307fe 0x17241fe86130c8e)))) (q (q (q (w 0x13454483a304e6 0x21e1f28ab90816 0x9ac06480d90a39 0x21c41b84011626) (w 0x102c544804d03da 0x172440f8ab91042 0x3c07b817f07ca 0xdf419e400f8352)) (q (w 0x1ff45878804810f 0x103c5078307062a 0x5cc27e880481ef 0x6a62a4854702c6) (w 0x2c3c3fe82eb09bd 0x151c2a289a1100a 0x5fc00787770a92 0x5a427e831884d7))) (q (q (w 0x2ce20b4c6530d16 0x9ac0b4865f015a 0x38c394840f060e 0xf942d481a904b6) (w 0x151c0d783610a96 0x8840bf87770a92 0x5a6007878f108e 0x96c0a280e301ed)) (q (w 0x432f81a90c92 0x6ac1f28169000e 0x211c110817f0eee 0x3c204800f0f1e) (w 0x3de11087a0801f 0x4c439b88e50ebd 0x5fe4bc878c82d3 0x170a0d4c27d0a25)))))) (q (q (q (q (q (w 0x1c9a0d5c53f0866 0x38c38e8983129e 0x1cb438b899d0356 0x33c386426b8bd6) (w 0x304243826a84e7 0x121c2398723001e 0x8840ba881284fb 0x260c4a7880a82eb)) (q (w 0x95c07182c10f9e 0x6ac34b816d1312 0x3c11081750486 0xc3e219883c8613) (w 0xd7e00786d30f25 0x1e521b0c5350255 0x3c0b4830906be 0x95c160866a86bf))) (q (q (w 0x884121869702da 0x5a4203835f0cf2 0x3c139435f801e 0x16dc05d86bc86fb) (w 0x64413d84d30256 0xaa4484873502e6 0x90c58581db01ee 0x23940a8822111fe)) (q (w 0x1cb20c8c0c106fa 0x1c3a154c7f708ea 0x182c0fc437d819e 0x64415488ff06fa) (w 0x11a4060800f0442 0x5a413e835f1186 0x9aa0c8c00f0182 0x33c377427d9336)))) (q (q (q (w 0x3043d6899c8553 0x9f21d1c5eb0322 0x1e2213ec0c1001e 0x64413e83ab914a) (w 0x22943fc427d8746 0x5b412b82c10612 0xc2611082430d2e 0x134c2db80bb05c1)) (q (w 0x1cd412b81730747 0xdf43d486db0d8a 0x9cc47288ff02a2 0x3c1108b0b0612) (w 0x6ec4eb437d8182 0x14a4075817e8377 0xc3c38b87830256 0x3c3c983e50c1a))) (q (q (w 0x9f41be83ab0f2a 0x3c06081690322 0x5fe4cd872c8257 0x52c1204191801e) (w 0x95c16086c50d2e 0x37406f87b902e2 0x204c3af822102ea 0x1c320bac00f0322)) (q (w 0x4ac0ba800f1282 0x646595872282eb 0x906007899b04d6 0x95c0f8847f01e9) (w 0x9ae110869702da 0x6ac3ab89830d5d 0x6c59586cb129e 0x38c203823f04d6))))) (q (q (q (q (w 0x144a13ec0df01ba 0x1c9c27185290996 0x6ac38e8ab105d6 0x5c44b28b2b0e46) (w 0x101c4cd80f50e4a 0x241437c81390442 0x5d412080dd04fa 0x26d417188e88483)) (q (w 0x267406e80df0586 0x262412d813302e2 0x8842f582411212 0xd7c184424182ea) (w 0x9aa13ec00f02d2 0x68a135c0dd047e 0x14fc1a888930b1e 0x2ac427187cf05ca))) (q (q (w 0x162428a4309899a 0x202c29488930346 0x14c36288030612 0x3d439a817112ca) (w 0x241437c81390296 0x374110840704d6 0x1b6a135c4071276 0x1a5c35e89050296)) (q (w 0x262412d813302e2 0x9f406e80df04d6 0x9060ba82210482 0x5b40b9884b0745) (w 0x9f6308896884d7 0x5d44c88b2b0e06 0x9ac07b43098482 0x54411082431616)))) (q (q (q (w 0x2ac43e740f791ca 0x68c294853f1016 0x9dc36286ad1006 0x3dc39a817100a6) (w 0x239412188ff0272 0x88400781691616 0x5a64a0802281ef 0x5a2135c9790df9)) (q (w 0x4ac07b80b512aa 0x101c0ba82410612 0x2d400880e0861f 0x9040ba80f7061e) (w 0x252c38340e18612 0x11d445240f787ca 0x9ac0d58703061f 0x9ae1f286ef01d6))) (q (q (w 0x170c0d283490869 0xd2629a836109de 0x171c07b893104d5 0x25441a484d30b6e) (w 0x3de1108407016e 0x2c5412d817102d1 0x7140eb81df01ee 0x6fc143823f04ee)) (q (w 0x262412d813303b6 0x1af207bc2211212 0x134c02a81c5133e 0x238c48286f90296) (w 0x4cc0b881db01ee 0x6fc484898904b6 0x5d4120830901c2 0x2c402ac2210256)))))))) (q (q (q (q (q (q (q (w 0x3de26b878881c3 0xf943c1896f06c2 0x3da0b4c00f0f26 0x3843ca81690356) (w 0x1543c9812b07ca 0x14a42df4055801e 0x994130879281c3 0x144202ac00f00aa)) (q (w 0x118c3c040f78ae6 0x116451d872c8257 0x5d6139894a82d3 0x6ae29d86110b89) (w 0x49a0edc3e50385 0x49e27584e9007a 0x8211fc2b5103d 0x204a120c46308ca))) (q (q (w 0x3c396426b82fe 0xd265ab82ca8613 0x4aa1afc0eb0e59 0xbec277412b88ca) (w 0x12643c043618aba 0x183c135437d8926 0xad4136426b801e 0x9ae308826a84db)) (q (w 0x27021d1c99b0e39 0x5a43fb40318062 0x1c8a0b4c00f04d6 0x11f63fc843f9336) (w 0x116451d88370e5d 0x15414b860b08fa 0xb7a0b4c16904d6 0x115431f426b92ca)))) (q (q (q (w 0x136c201447d88be 0xba6174855a88ff 0x18ba267c3d30601 0xd7c40b44d38c36) (w 0x166a02ac00f00aa 0x5a44b4435f87a2 0x14d4449405580aa 0x38613280e082d3)) (q (w 0x136e09881330339 0x5cc3ce83470345 0xc541898b2c868f 0x13ce5b98146862b) (w 0x13121e1c3c30681 0xaaa29ac3af075a 0xb5442645278a4e 0x15ce29982aa8ad7))) (q (q (w 0x163e17e815909d5 0x1aba2bdc57b0a21 0x19260108017003a 0x94e0e282530af5) (w 0x15ee2b785711309 0x194e09e80d50471 0x10da32fcb390e49 0x15c418f443781aa)) (q (w 0x8de10d8236863f 0x2b1427481d50b35 0x17c4158896683ab 0x29440e2466b8bea) (w 0xef61de84aa8cf3 0xfda33dc08d0729 0xa1405ec0bd0896 0x2a7a225c2271136))))) (q (q (q (q (w 0x9840df468b885a 0xd862978360837f 0x26f218fc523063d 0xfac56546d385b2) (w 0x1e7616b8b188de3 0xd1a16ac2d5110d 0xb5c18a43478a56 0x35e15080d6862b)) (q (w 0x1c523d0ca3b0e5d 0x10d435147a99476 0x204603881008f5b 0x20f61e783c9002d) (w 0x1bd2379c0cf0de5 0xab42fb4847819e 0x14542d9856504be 0x103418380e30a26))) (q (q (w 0x1d8a425c47310da 0x1d8e09981371496 0x21362d9822704a5 0x3ea436c8cb0f99) (w 0xadc38a487f81ce 0x8e40a180049103 0x6cc52e41418282 0x6ce0f881c48287)) (q (w 0x159428a882f1229 0x167c41285f1055a 0x1982412c4731096 0x2092145c28b0532) (w 0x8d214cc1730a4a 0x215411c48258432 0x1cb242ac2931097 0x17b2443c0731166)))) (q (q (q (w 0xdec19f45ed8c32 0x226e0768a949127 0x2932451c8b50e3d 0xac616882cb0562) (w 0x21863d9886105a1 0x1c8a411c6631045 0x86c4ee48c18f66 0xc5c3ab48c58472)) (q (w 0x124c56648cd826e 0x239e45a87cc91b3 0x12fa474c9751331 0x11a420848f18792) (w 0x24160ff82ce91ef 0x2412484c4cd144d 0x29d439b4905856a 0x85c0718258921b))) (q (q (w 0x2c94462875c842f 0x1ac4e3475d827a 0x2456035892c918b 0xc342d184ff0821) (w 0x5e428a4917902a 0xaee15d85f6924f 0x24c62a389b11009 0x266433781eb13ed)) (q (w 0xbe20f5c9311362 0x24c61a0833d0056 0x1e52496c92d0c41 0xe2427340b18162) (w 0xc3446843898716 0xa2e3ac828a8717 0x27a243fc0c510fd 0x48c0c9493b87da)))))) (q (q (q (q (q (w 0x25060b98b6a8327 0x2526104861f0cc9 0x1f62205c3eb0815 0x1f624aac9f308b2) (w 0x22ea1c0c38105d6 0xe043fe868d049a 0xa743e4878f0e12 0x27c43628a371256)) (q (w 0x183c56686070b56 0x152c3ad85450ade 0xe064078497100a 0x1fca262c1230989) (w 0xe063f3838112aa 0x17fe53d85ff0a29 0x2b82346c13d155d 0x24844c34805885e))) (q (q (w 0x38c07880f30d4e 0x151c27d49218442 0x25b618389698a92 0x14124b7c4970846) (w 0xc1c20f8b6302c6 0x107e24b85490a8e 0x3fc06a8049066d 0x25a42d489d301f6)) (q (w 0x38c07986a7004a 0x1f64394841f12fe 0x152c597896f07c6 0x125c3d785490362) (w 0x105e20b85b4883f 0x3fc06980730375 0x105c21580e301f6 0xc440b1872913a6)))) (q (q (q (w 0x6bc27d84fd060e 0x1f243d785490a8e 0x125c20f842d0fb2 0xb3c0aa835c835f) (w 0x88c15686c50eee 0x1e3c110892104ae 0x1d6c27e81630812 0x3cc35385490a8e)) (q (w 0x38c07f806301e2 0x203c1c081af0fe6 0x221438441bb8fce 0x152c3ad86db1176) (w 0xd74204878e86bb 0xf8412d435d901e 0x1ff4204878f0442 0x1fcc2a381bb06ba))) (q (q (w 0x1f9c4078381035e 0x6ee22c85e6835f 0x1dda1aec0d51195 0x1e3c19b826113b6) (w 0x24ac0d8c7af0362 0xf8c2d4872913a6 0x13ec1838311147e 0x152c2a2842d0f92)) (q (w 0x1fcc3ec85490a8e 0xcdc4b6897e866f 0x1240d843378fe6 0x35406380ff09f6) (w 0x108c1f180fb0b52 0x38c2a485470a96 0x6c624b896d0fb2 0x3fc13080730eed))))) (q (q (q (q (w 0x1f2407d80d50f1e 0x38c3ec81b1085a 0x6bc4aa87f3066e 0x6be1c0880f0fce) (w 0x152c2f982b70e51 0x26920d7c1af0a8e 0xadc4d341b18ae2 0xe0615b8ad0866f)) (q (w 0x10021f0c47b14d1 0x151c41d440990d6 0x107e23c84a8882f 0xcb2254c4750e3d) (w 0x96c2b8841d12ca 0x28b227ec5110a26 0x1c4488450585d6 0x152e18e84228a93))) (q (q (w 0x165a2dac49511e1 0x10b42a546db8762 0xdc170454b892a 0xc742a58323165e) (w 0x152e24a842d0792 0x404483895d0ed5 0xb7434f826e8e13 0x7401080170ef2)) (q (w 0x125456c4779885a 0xcc620e83308f5f 0x10762bc83270a1d 0x1f2607980f105b9) (w 0x9e07f802701f5 0x1972435c2031535 0x292442ca1d13f2 0x143a1eec3dd0422)))) (q (q (q (w 0xd8a45dc4d10a36 0xac36948f188a6 0x4042028401008a 0x124280404581f6) (w 0x28e407f8047808e 0x23ec4fc8b66920f 0x24863088ade91f7 0x10bc2de85070845)) (q (w 0x255622c86b28a0f 0x1c7a4b4c51b09d5 0x1f7a4b6c2970f66 0x2d407a496f952e) (w 0x25e629d86a281eb 0x10d44bc88a30ed9 0x261620383350942 0x1f4a4c4c99b0e3d))) (q (q (w 0x228c3b6898504fa 0x168444184ee9147 0xa5c11c82350272 0x264e51a84a6930b) (w 0x267e34685a30385 0x268609981370a25 0xdda4d2c74b0642 0x4cc28b49b188c6)) (q (w 0x11944d849b5826e 0x4cc00d81a89363 0xe0c04341a9826e 0x122e41f848a810f) (w 0x2a4241fc5231349 0xe8431f49a59556 0x326064858c9373 0x10aa2c6c3e90801))))))) (q (q (q (q (q (q (w 0x16b42ba89bd865e 0x10024e3c6050c0e 0x4c445049cd91f2 0x3544cf48a1826e) (w 0x16842ef823493ab 0x118447c894a8bbf 0x14d629a832c93bb 0x277e06380d30c41)) (q (w 0x33615080cd0831 0x1862150c49115c5 0x150c1664619818a 0x7245bc42cd899a) (w 0xb2c13a87bd030a 0xc00682cd05a2 0x6045004275899a 0x17243638643028a))) (q (q (w 0x9c400186630c3e 0x13342a18a988007 0xc2ee84e08303 0x110c13a8b6d0302) (w 0x31405685a90ab2 0xe26680ff01f6 0x2b61df845b0959 0x10a20d8c3270361)) (q (w 0x3fa138c3b1076a 0x142a025c0690096 0x3c44f6427581c6 0x74c0e682d0859b) (w 0x2d405c811083a7 0x41e2238106876b 0xe8409d87410bc9 0x20cc068840f0e16)))) (q (q (q (w 0x8e42d085a70436 0xe6c1e2421b8466 0x2dc21e2c4ad094e 0xdec17c444382c6) (w 0x111e2488af885f3 0x25a22acc3cb158d 0xc8413745dd89a2 0x1b1e3078a2a84df)) (q (w 0x181a385c2650251 0x2ba44c6824f0a0e 0x125c217860d0b5a 0x230c08045078252) (w 0x12fc3c1846500e6 0x1d441e985390f0a 0x18041278271088e 0x183409485070c0a))) (q (q (w 0x1c2c3b28497085e 0x2a2c2ad4271900a 0x12cc2e585078bc6 0x11641df83b90d2a) (w 0x18bc16746b78d6e 0x116435b84ac8e17 0x46c25646b793ce 0x15841af474188b2)) (q (w 0x1a7c18e801686bf 0xf541e687508d3f 0xda4232808e879b 0x20ce4568810811f) (w 0x25a61e583d30ea1 0x130c26484910799 0x1ebc2328750879b 0xf3609183cd08c6))))) (q (q (q (q (w 0x81c3b2853b15c9 0x1e541e686d9123e 0x11843c243cd84e2 0xf344d988370dee) (w 0x1b32138c2710f2a 0xc4419f43cd806e 0x5764bd815c8987 0x2b6a05ec0bd0501)) (q (w 0xc8446946d98862 0x18429a46f7860e 0x146c26888bb0a22 0x11342ec40618ae6) (w 0x2a22226c2810b6e 0x287a29ac9a7022e 0x8ac05f43d187a2 0x8ae45f842a817f))) (q (q (w 0x1ebe03680690c35 0xf261e4868b0ea1 0x21f2415c8311055 0xc1c27d48bb83fa) (w 0xf8e1f185a30846 0x6c227dc2e7121d 0x13407f41b18a32 0x34c36983fe917f)) (q (w 0x8a4078825a91a7 0x247e237863e921f 0x1d424d9c8d50f11 0x290a4f2c491092a) (w 0x241c28e49e98772 0xc0228ec4cd12be 0x186201cc0390722 0x75c0d9439181a2)))) (q (q (q (w 0xcc47241b384ee 0x5440b982610a52 0x14542fc825e8067 0x75e2928173105e) (w 0x134a0f5c4f103d5 0x80c269c0e501d2 0x14a616582d101fe 0x39607280e90c35)) (q (w 0x17e615982af0c3d 0x189a30cc32508ad 0x20be110824304a2 0x5dc02e81fb04bd) (w 0x844d1832c83f7 0x134428983b111cb 0x257e1fa83f30032 0x88413b824d0485))) (q (q (w 0xc7e18f802084ef 0x13ac274838f0602 0x1344225881b0476 0x2ec1f985ad0026) (w 0x257c28840bb87ea 0x134405b80bb04ee 0xec407888e4816f 0x64289851104be)) (q (w 0x2dc2db827f0bae 0xc7a05dc4d10442 0x49c27584e9071e 0x20bc05a881b047a) (w 0x9ec2eb827f0176 0x134405b85b70502 0xa7437f40b78442 0x5dc52381c48177)))))) (q (q (q (q (q (w 0x8ee05b801f09a2 0x96c0e2823d0fb5 0x7c11080b503f6 0x7ee268823b016e) (w 0x55c27481df048d 0x8f621f87e083bf 0x7ec0ef80f70389 0x134400f80b70476)) (q (w 0x49c4c340b78442 0x263a07bc1590b1e 0xdbc12381c507ee 0x13a419681270abe) (w 0x7ee00881590b1e 0x8ee3f683370e41 0x9de3ef800f1025 0x9dc4cd83090e3d))) (q (q (w 0x7ec16f423b8476 0x143c02e813302f2 0x2dc11084d10a22 0xb720fdc56f00bb) (w 0x13ac01e81270c32 0x884268815703be 0x98c11d403d816e 0x5e42898965024f)) (q (w 0x1742b2822109a2 0x17c4243871a83bf 0x77c36186bd0b92 0x7ec02e8565016e) (w 0x77c09380f683bf 0x159411084d103f6 0x185c354405d80ba 0x49e195845681ef)))) (q (q (q (w 0xb7417f8571002d 0x1b2c4aa889e83bf 0x15ec07b86af0ef2 0x5642aa836706da) (w 0x77c27584e70272 0x5dc01e81c510ca 0x2c3c28789a102c6 0x2dc11084f10a26)) (q (w 0x3de268805d024e 0xbfc00b88650cf1 0xf416f815909d6 0x134409380b70442) (w 0xf602e80f7064e 0x5409888a115cd 0x17407b8321007a 0x260201ec51909a2))) (q (q (w 0x1b744ce405d81e6 0x247205bc22111fe 0x3c3c340f788c2 0x244a0efc7850f26) (w 0x89c35641fb8c1a 0x7941bf863e8477 0x27e416882cb0bd2 0x1f2c30d427f943a)) (q (w 0xe1c4394281918a 0x172441b85e5043a 0xe9c2e485e7087a 0x94a10ec9a7103e) (w 0x20aa129c5ab0baa 0x12fc4d88575063a 0x183c1ec8497085a 0xe6c3118044863f))))) (q (q (q (q (w 0x116445289ef0e82 0x3c361831f0e9e 0xa5c14e87370046 0x5409a801f050e) (w 0x2bdc3ad81310036 0x2344399432b8e8e 0x26d41758525060e 0x1d5c39587630ade)) (q (w 0x2bf441d432d8bd6 0xf1c1a143f5932e 0x10141f484590f5e 0xc4445688110386) (w 0x19bc34e86bf07ea 0x13344d2869506c6 0x112e17587450966 0x113c22bc3df0989))) (q (q (w 0x3dc20286d50046 0x11643a784971022 0x6c00a801f080a 0x3541a48736890f) (w 0x4c409a84870182 0x1cdc39d82468693 0x4d406080d507fa 0x121e17281370262)) (q (w 0x4dc09886fb11e5 0x13160918890826f 0x11643a7857b892e 0x1b540118137089e) (w 0xb94243881101ee 0x1d4c00d8015003e 0x1cf43ad832d0896 0x79c1f140f78bd6)))) (q (q (q (w 0x246c3a083ff11f6 0x10ec16784590836 0xd2430785fb0e9e 0xab42dc832d01ee) (w 0x1d1c3a1875b0e7a 0x1d2c007874681ef 0x3de19580f7026f 0x1b1c56681f1115d)) (q (w 0x12ac229876883e3 0x70a195c82d094e 0x192c30a89df07d2 0xcb6034806d0c86) (w 0x17921a4c8d30809 0xb2614d82c9039a 0x21c44f837f00b5 0x21e02f833080b7))) (q (q (w 0xa82198c42d0b69 0x14bc1e842a187e2 0x9be216826e87a3 0xf22047c013011d) (w 0x127441543c9879e 0xf8e2a38822879f 0x8da05bc245016d 0x27cc4424237818a)) (q (w 0x112e03985288837 0x25a13fc9f304fd 0x7ce052809d03e6 0x2362294c3d90d8d) (w 0x26a22c7c60f0ba6 0x1b141a245b58d8a 0x16de07b86c4868b 0x16ac45781ef0a21))))))))) (q (q (q (q (q (q (q (q (w 0x172c21e85e683df 0xf4c1e589ca8b97 0x2442b083948bab 0x17c60e484e08bd3) (w 0x185600c80f11379 0x20d230bc52d15c9 0x18660848461118e 0x2422784c50dbd)) (q (w 0x16d447f80c10802 0x57a311c2210e86 0x3ec32480c1011e 0x188c25884930932) (w 0x1dac54b82211226 0x3ac30687bf07ca 0xa5c42e44b18e3a 0x12c43c1862381aa))) (q (q (w 0x2a5c3e286190dfa 0x1e0a258c76b0f7e 0x12c40758263102e 0x1f3c00787cd0e3a) (w 0x186624a85588963 0x2a22324c3a10fd1 0x7121cec39d0736 0x3cc12f46798ffe)) (q (w 0x16cc11386788d5b 0x7a40f685028cf3 0xd0417c833e83db 0x1b4c3d784c285f3) (w 0xf9c1f489a50d2a 0xd341c68a828987 0x5cc1a384fc8da7 0xf7604583dc868f)))) (q (q (q (w 0x576305856f02b9 0x15aa27ec4790ce1 0x101420083e707d2 0x115422f83708ad7) (w 0x3fc02688ac8df7 0xe641b183710012 0x23443a284b313c2 0x1e7c1b8c07305d6)) (q (w 0x27543c382230fce 0xf940b5472b89aa 0x129a0b5c7850f0e 0x1e3c3e5861b167a) (w 0x34c063816b0efe 0x1e1c3c283e50802 0xfd40c08b6882d7 0x8fe239823e87eb))) (q (q (w 0x19bc3d788930681 0x15b62b686bf0d82 0x181c4b488ab03e1 0x183c39b856f0b1e) (w 0x1d44197895883e3 0x5ae22c816a8d7f 0x18ba360c9e70e15 0x5ac3c4470b93ce)) (q (w 0x1e0c21884330f0a 0x1cee22c878482d7 0x22da39ec30f0e2d 0x5ac2de475184fa) (w 0x14e413e86110eca 0x9c20b5c7510f06 0x5ac3c38611085e 0x9c623c863e82d7))))) (q (q (q (q (w 0x1e2213ec5bb1375 0x26ca2ddc16b0e76 0x16ee3ca85bb02d6 0x1adc38b45bd95b6) (w 0x1dfc3c787850e77 0x16f43c189790eca 0x23522dec16b0f12 0x1cf43c4475188b2)) (q (w 0x14b443d473d82d6 0x1d5e1db88aa8ea7 0x12aa3adc9350d35 0x57423486c50eae) (w 0x250a0aec5fd0ade 0x102a2fec2ad11c2 0x1ebc07f440b88d6 0x11c62388a5488d7))) (q (q (w 0x43a3b4c73b0ec9 0x2262087c5bb04ca 0x43c3b445bb8abe 0x1e243c1877f0f1e) (w 0x2dea087c78502d6 0x5ae35d83630ab6 0x10c43c3873d0f09 0x652087c5bd021e)) (q (w 0x236c26f45bd83a6 0x21f419e81fd076e 0xc843c1858b0e2e 0x144442984cb060e) (w 0x135429281730f0a 0x159419b87168e7b 0x147a39ec73d066f 0x1e1c39e878b066e)))) (q (q (q (w 0x1e5239ec7950162 0xe740b54337866e 0xb9c17681490c9a 0x62c45e833f0392) (w 0x143c0b183070312 0x1e0c03985190a22 0x1e2c26883370076 0x1e1c3c2877f0f1e)) (q (w 0x1cf43b287950162 0x1a2445f831a8077 0x12cc46883990d2a 0x1d14175807313c2) (w 0xbb63a887848313 0xf2421383230799 0xbb61768789085a 0x10b41e484270799))) (q (q (w 0x159428a81790756 0x148c17684691512 0x1dfc3c781890f06 0x1e1c3c286f709e2) (w 0x1cf43b2803b09aa 0x77a01dc7950162 0x62607880b1821e 0x97c05883210bfd)) (q (w 0x5cc01d82290312 0xc942ed41898a56 0x2102176c1730076 0xbb4366814d00fe) (w 0x5cc39b81b90312 0xc1c2088786829b 0x1ba442984690842 0x213412f80e304a6)))))) (q (q (q (q (q (w 0x53436281730a56 0xec2b7803b0e6e 0xcb42d1810a829b 0x1b608081c300da) (w 0x62626f88dd0679 0x83c0c4858b0f09 0x132c3c587830b6e 0x18220c4c10f0f26)) (q (w 0x16ac183818903ae 0x5bc2b787b10a4a 0x1a440a681730076 0x13c40b9803b0bd6) (w 0x125c4538788829b 0x1e1401d8a5f0313 0x1e22176c78304a7 0x1e3c303860f0e76))) (q (q (w 0x1e1417687650efe 0xec2b7814d0162 0x2c401d87850312 0x1d0413888a48163) (w 0x7fc0c4c9d10cda 0x71c3bf878f059e 0x16dc38b87850eca 0xec0a680b1055a)) (q (w 0x1e2a058c10f0f26 0x7c43c1851906e2 0x1d943bf878f04a6 0x1e140078787092e) (w 0xec0a6810f0f26 0x2c9a01dc0b10f12 0x2c6266898b120e 0x15942d587ff0f16)))) (q (q (q (w 0xacc30386050eca 0x1dfc3c782ad0e16 0x1e3439b85b5038e 0x1784516414d8076) (w 0x7c628e829105e6 0x53c178803903c1 0x197201cc55f100e 0x94e4f3814f83fe)) (q (w 0x7c43c580390eca 0xb3c16581fd050e 0x1e3c33689d3029a 0x71c01d878d0efe) (w 0xe639b860f0b6a 0xf2c25d80430d7d 0x164c2ca89df07b2 0x155433f8531080a))) (q (q (w 0x279c44f83790eca 0x11f43c589670d76 0x120433186610cba 0x27ec2b2856703e2) (w 0x17244d3866d103e 0x7f43d989d30396 0xe43ca82b710fa 0xec3c6877f0f1e)) (q (w 0x72c2e789668073 0x1ecc2fa82b90bee 0xde415b877f10fa 0x11a424b89e50f2a) (w 0xe601d878d0072 0x27bc23c82011411 0x1d044e888a50312 0xcd40a6c459143a))))) (q (q (q (q (w 0xe43c4877f0f1e 0x3fc07488ac8313 0xd8c34a87af0202 0x11742f141f193a6) (w 0xb3c2ad81e303ce 0x287431f82b30302 0x9c633886b90cda 0x274449289e908b2)) (q (w 0xe43c481890f06 0xec3c6877f0f1e 0x7c201cc10f03be 0xee4e8892513d2) (w 0x12b201cc0390e2d 0x79c281410f84fe 0x6260f682cf03c6 0x1e120efc0270629))) (q (q (w 0xdfc2f140398072 0x77a0f1c45b094a 0x11d441380eb1276 0x7c6075841083db) (w 0x20b425581cb0a81 0xf844ff88570572 0x72e15b82cf0f66 0x235a10fc499043d)) (q (w 0x126452942b98706 0x13d434d42ed8926 0x9ee13d81c485e3 0x1374192c385154d) (w 0x1240f6879c866f 0x209c255882d0732 0x9c07f8475156a 0xd8c59e83bc86e3)))) (q (q (q (w 0xe1624b85b48707 0xd941b784670661 0xe44618b328663 0xef606a88c88757) (w 0xf26380800f0dfd 0x284a1e6c52f1565 0xd321f0ca53001e 0x3cc07887c905be)) (q (w 0x8416e834c88bb 0x1174223869f003a 0xdda233c42d0a96 0x12445644447888e) (w 0x1f9400787d6894b 0x8b41d582388977 0x133e01f84ce8757 0x150648288770561))) (q (q (w 0x162426d8679068d 0x146c528826502d2 0x25b43ef416989a2 0xe447684d1062e) (w 0xe0439044db807a 0x112622485d88b17 0x18dc11483f31575 0x164e28d84d1024e)) (q (w 0x220b4c1691639 0xbfc00b45cf81aa 0x17662d0892a85ff 0x8ca1d8c3b11691) (w 0x4e401c82970bb2 0xf455185dd0aaa 0x13a426781d48bb7 0x12f42c1806083ab))))))) (q (q (q (q (q (q (w 0x186308842f096a 0x17bc3e889890fbd 0x22e225ec039050e 0x146c2eb82ff0ae2) (w 0x254a17fc03d0072 0xfdc126836f1692 0x12f417f8abb050a 0x89c4a782e5062e)) (q (w 0x157418080110026 0x157c0e280bd00c2 0x294401e861103aa 0x10bc28d84330352) (w 0x223c4e0401389a2 0xb9400987d3052e 0x4e01e80390bb6 0x164c3e484491509))) (q (q (w 0x157c27384e9007e 0x134418b851b0372 0x89c4328b28807f 0xfc56281c50aba) (w 0x146c528803d0362 0x4c490874f09a2 0x4c49087f9047a 0x4e26d84d1062e)) (q (w 0x4e00981690a3d 0x200c01fc99b0e49 0x228c3df40618fc6 0x5a61ea84c8817b) (w 0x8d20d4c29b0cc5 0x255c53b41d58bb2 0x90a142c73512a2 0x7fc19542ff8d2e)))) (q (q (q (w 0x11d433682d10406 0xfde111803887ab 0x442224c22d11d5 0x188c3e94107820e) (w 0x1f4a088c0130fde 0x1f0a25ec7ef13aa 0xa5c3e982f512d6 0x4c3f7823d04ca)) (q (w 0x1dc413287110ff2 0x16241a341118222 0x9aa1a3c1730a22 0x6cc4298a11016a) (w 0x6fc4a082210b12 0x3c44cd87e0899f 0x133c0d1805305c6 0xcc0df8723068e))) (q (q (w 0x170c110874f02e6 0x143413187110ff2 0x28c37241bf8a42 0x16428a8ac10b0e) (w 0xadc0bc828500a6 0x2d439186cb04d6 0x8843a7801302be 0x143413187110ff2)) (q (w 0xe40df87710a42 0x33c3e940538222 0x8f202cc70311be 0x16434b817714f2) (w 0x1fe43a7805311c6 0x44401c82630e22 0x1c0c4b087d280a7 0x28e47180df050e))))) (q (q (q (q (w 0x37438189910fa5 0x2dc4c080a30d96 0x249a051c22104c6 0x57c05a86cb04d6) (w 0x16205ac2210e9e 0x238c0d989770d2e 0x28c0298589016a 0x143438887f9037e)) (q (w 0x44401c82630442 0x14e29080130e9e 0x2d241b283cb0d49 0x28e05e87d080b3) (w 0x2d63f189d50f81 0x16630883b100b1 0x2de2328463002d 0x1df440189d50f9d))) (q (q (w 0xc5c2b7897a817b 0x38412780a3017a 0xe452c8ae50a4e 0x148430880130a1a) (w 0x16602f80588223 0x1844cd868d0e39 0x1dba0afc5eb016a 0x144c265815f0cee)) (q (w 0x143401c811100b2 0x28c56f825104ca 0x14843088ae50a4e 0x166029894f0026) (w 0x1daa088c94f00a5 0x57e14b877305ea 0x272c2ea88a90d89 0x1d244ea85ab0c06)))) (q (q (q (w 0x12c418b856f0b1e 0x143401c8013017a 0x18205ec5210c22 0x57c05a80bd0bd6) (w 0x44413280a30072 0x4c29086110a1a 0xa5c0af885d00a6 0xe400980a301aa)) (q (w 0x148402986110a1a 0x1844293811104ca 0x14840298ae500a6 0x7044668b6480a7) (w 0x14c09a8133037a 0x502029c05909e2 0x16614b82cb056a 0x314310836b15a1))) (q (q (w 0x6b444d805901a2 0x24a402585ec80b3 0x314068804b80e6 0x1f42030c0730202) (w 0xe402980b591da 0x18205ec5210a1a 0x1e6c3b687bf027a 0x2f421888ed0faa)) (q (w 0x384029801309e2 0x1484286803915be 0x18b452083e280c3 0x241409e812f035a) (w 0x1f5405ec0390b92 0x184476801309e2 0x1484029850d0072 0x2a4496854080c3)))))) (q (q (q (q (q (w 0x1e9c3fe80ff1196 0x1cc01c80bd1136 0x23b4070876c817b 0x1484029850d0072) (w 0x23b43ef406180c2 0x184290850d0072 0x1843b1815d00a6 0x1eb2030c0530a42)) (q (w 0x38602984a10a42 0x3843e0872b0edd 0xfda070c0130fc6 0x14c009811191da) (w 0x57e51e871482bb 0x576029845902ba 0x1a8c02e82e3068d 0x18429082210066))) (q (q (w 0xce1328173121e 0x14c01988ed0071 0x1efc02ec0e102ba 0x34456b804a81c3) (w 0x1cc09e8101018a 0x88c01c83810e4a 0x1db4029801309e2 0x28a025c0e100ba)) (q (w 0x1744b680390066 0x14c14c804b8096 0x1ddc02c877280bb 0x2f402e87670b92) (w 0x12c116801309e2 0x1661c0871d00a6 0x170c02984a10869 0x12c203852104c6)))) (q (q (q (w 0x26ba025c0590072 0x1843058053146a 0x1bfc06f89c480b3 0x2f622c899280bb) (w 0x1cd44bb805d05fd 0x1bfc3a3822104c6 0x2f43e8847312e6 0x14c131896b00b2)) (q (w 0x12e02580610c16 0x12c01c88ed00a5 0x12e025803912da 0x1df202cc45d1085) (w 0x23b408880390066 0x182c02580530026 0x1f7a009c40700c2 0xce030860b0096))) (q (q (w 0x182c01980130179 0x1e82009c05300c2 0x12e3f6803388b2 0x2c42019c0330ff1) (w 0x22244954053850e 0x116402989be80c3 0x1dac175876c817b 0x2dc12082de81c3)) (q (w 0xde41e803682bb 0x5a20bbc8a50ed9 0x11640af41698246 0x2d43f0415f8eda) (w 0x1efc02a87c0816b 0x5e6133803880ab 0x2c3202ac42f00a9 0x2aca0dfc6110866))))) (q (q (q (q (w 0x15fc0fa81b50ac6 0x7d61ec8a830d4a 0x6aa111c2e51309 0x1560df826500aa) (w 0x1df20d5c22f07f1 0x103a0dfc77115c2 0x1dd418683e508a2 0x11940b4422f8026)) (q (w 0x165c2e3889682d3 0x3ac1b8423d8c02 0x3c3b642419276 0x99e2918aec84a3) (w 0x240201bc68b006d 0x3542d285a308fe 0xa66007876e850b 0xdaa0e5c47b0395))) (q (q (w 0xec38a42ff8b7a 0x9fe2e5827e862f 0x822120c4750481 0x187c31f86650782) (w 0x1d9c23c846f0312 0xd1e3ba866d0eee 0x94621982510ef5 0xe21b8c5230a51)) (q (w 0x1d9c18b43b19226 0x1b6418bc76b0eee 0x57c3be43f98eda 0x71c4d4415f87f2) (w 0x114622c87a887f3 0x57e0af876f0eda 0xe222ec2970831 0x114c2534225844a)))) (q (q (q (w 0x24ac0e4884e88ff 0x72614981d305a2 0xe20e9c2a50071 0x52c01c415582aa) (w 0xa4e40c80388297 0xe2121c2430071 0x91c01c426384c6 0x9261248038848f)) (q (w 0xe206fc0df0071 0x54401c40dd81ba 0x986130803882a3 0xe2110c2210071) (w 0x54c01c42a38546 0x55e0ab803882a7 0x9a20acc1590071 0x8b40ad4269845a))) (q (q (w 0x586116816082b7 0xe2152c22d054d 0x1a5c01c42a7919e 0x133e28680388963) (w 0xe2268c8ff0071 0x25f401c44db930e 0x1436501803889d3 0xe2209c4130071)) (q (w 0x2a9401c4513951a 0x147e31380388a37 0xe2290c88b0071 0x2cec01c452792c6) (w 0xdd61ba80388a53 0x230a2a0c22d111d 0x1be401c422d845a 0x91612280388ac7)))))))) (q (q (q (q (q (q (q (w 0xe20fdc1fb0071 0xf401c4571948e 0x154e2a98038807b 0xe22bfc8690071) (w 0x2f401c405d80ba 0xbcc42c87608073 0x207c1d3848a817b 0xd02179c5c90be6)) (q (w 0x8e22c1c39d0c92 0xe52018c0d90062 0x14521cac08d05f6 0x15e42d585b1112a) (w 0x15e6193849d083a 0x13aa2c3c497156d 0xa340d444e989d2 0x124c23184c48353))) (q (q (w 0x164e2e48b4c8b13 0xfda0e6c1cd0be1 0x14ac42945a5807a 0xf24386452b8642) (w 0x41e08381148b7b 0x153e17586690a9d 0x179c49583870ab5 0x175635d85c3852e)) (q (w 0x632245c48b0cd5 0x26c2cc406780ce 0x1b14301418d898e 0x75614b81d48baf) (w 0xb2a0f6c6f103d9 0x183c56a42ff85fe 0x74c0aa82468bb3 0x176e0ab824682ab)))) (q (q (q (w 0x1c522eec46d08fd 0xa2441245ed8506 0x34c072865c8513 0x19b44f5820104f2) (w 0x131438a86d70e12 0x1db43b587670eee 0x227442389dc8be3 0x2b242f885f78dea)) (q (w 0x1db22f8c4970eda 0x183c2f845f78bee 0x17b42ffc77d0be3 0x17ba304c1770ee2) (w 0x88e14b80d50446 0x18342b988150ed5 0x1dbc1f2800f0ef6 0x1df40bb87710c12))) (q (q (w 0xf2304c76d0bda 0x18a230fc76d0446 0x15bc2c7860f0f4a 0x3c3b781b10a32) (w 0x6c6009877b0eda 0x1dc230fc5190c3d 0x17b43be81b102ee 0xef20d8c6090eea)) (q (w 0xcba15ec0d5057a 0xa8621789590542 0xcbe2b482b5134d 0xbba1dec61f0eea) (w 0x16c1f483430622 0x156c20283ff0236 0xd0202dc89f0cfe 0xe841cd850313ae))))) (q (q (q (q (w 0x117c21e847d12ce 0x197435d864f00b6 0xa3414d81a90cb2 0x172444082c880b7) (w 0xba41d380b285df 0x20dc22f82ef0d32 0xef402d81950b96 0x13543b687670eee)) (q (w 0x16e30f87750362 0x122410089eb08f9 0x1d9c3bb8a450e2a 0x1dc423481930dae) (w 0x1db423086f508b2 0x6c422c8771085a 0x2ce3b6805b0ed6 0xbbe240848906c5))) (q (q (w 0xf642b288bb0b29 0x11ec15b8771134e 0x227c2aa852f0e2a 0x16c3b581b10166) (w 0xd5c1c4869e80b7 0x16c4275803506a6 0x1ccc29782fd07e2 0xd419182e0806b)) (q (w 0x6c4234873307e6 0x17c41a38770806b 0xa1c36b82d1040a 0x18c0ac850d0082) (w 0x3fc37a80c101aa 0x6c438a8abf01f6 0x187c3b6805b0efa 0xbf4211830701c6)))) (q (q (q (w 0x2b8c2128b2f0d52 0xd60d88469006a 0x1db2059c4790e29 0xd4216877113de) (w 0x3fc2d18046840b 0x22b416a80e507fe 0xd8c34a804501a6 0x814251811b008f)) (q (w 0x1d9c3bb871508de 0x1dc419a81b109aa 0x1dd401a876d085a 0x2cc3b8411b8c3e) (w 0x46c0d88035085a 0x2a741388932806b 0x1db422c87670eee 0x1dd420381b1124a))) (q (q (w 0xd43b5805b0c3e 0xd60d880b30eda 0xd43b8805b0bfd 0x16e3b68299006b) (w 0x15cc059c22f0ed5 0x1dc43b6876f0c1a 0xd402d877b02be 0x16c428877c80b7)) (q (w 0xd60d880350ede 0x16e009836f0541 0x113c3b6891d0de9 0x46e3b68847006a) (w 0x1df42e3857d0c01 0xa1c25888370bce 0x55c1c2415f8e66 0x146c021856a82af)))))) (q (q (q (q (q (w 0x6c63b687770182 0xdac3308569134d 0xfcc078842a840b 0x10c4ef856a8533) (w 0x2a2c10282990d52 0x5640ab877d0b92 0x1ccc3bb815f0a1a 0x3c3b784950ece)) (q (w 0x187c3ba81b113f2 0x18a41cb84490ef6 0x113c3b6846508c6 0x9e2102c035096e) (w 0x1b5c32784cb09fe 0x55c04e8659089a 0x147c0868a1d0312 0x56447786a9044a))) (q (q (w 0xca41d9815f0a1a 0x8141838087082a 0x1ddc25c84b7096a 0x3c3b784950e66) (w 0x187c3ba81b113f2 0x18a41cb84490ef6 0x46c3b6846508c6 0x21e01a844f0ed6)) (q (w 0x1df42e3857d0dd1 0x12c40e988370bce 0x1aa40ac850d050e 0x113c2248733165e) (w 0x29fa04ec76d006a 0x6c4043809d0652 0x1dec007876f092a 0x11942318629072e)))) (q (q (q (w 0xd4227811b0892 0x1db2043c76d0ed6 0x1dac043876f045e 0x156a043c0870c2e) (w 0x2bbc0a3864d0d76 0x6ec2cf813b09f6 0x117406c829709aa 0x2742d0829e813b)) (q (w 0x113c3b682970376 0x21c3b8876b006a 0x11e4138409d807a 0x1c54492810d88de) (w 0x113c3b687670eee 0xd404e877502ee 0x21e04387710ed6 0x116202837b0089))) (q (q (w 0x1d9c1cd829704fd 0xd422784ad094e 0x1c542378046813b 0x113c26a87670eee) (w 0x1db40438335006a 0x1d0401e87750736 0x113c25384ad013a 0x6fa023c76d006a)) (q (w 0x9443bd85330cee 0x1dc4043876d001e 0x1194233409d808e 0x20dc2a5889d016e) (w 0x113c399852f07b2 0x11c3b88087006a 0x21a08dc09d0ede 0x211c479413b8a5e))))) (q (q (q (q (w 0x152c27780b70aaa 0x1aa417e81590276 0x1df424b8323165e 0x113c3b687330236) (w 0x2743b7842d006a 0x11e0238771010e 0xd422784490ed9 0x4344524035808e)) (q (w 0x2aac4e88a08808f 0x1d9c3bb84ad0e9a 0x1dcc3ba84cd0eda 0xf040864087806a) (w 0x11a452f8775010e 0x1df419a8459114a 0x1ddc3b3876d0396 0x6a417740878e2a))) (q (q (w 0x79c3a282cb0bea 0xadc2e4887d134e 0x1dcc3b38777013b 0x1c543be876d006a) (w 0x1a7c2ba83ce8237 0x119423186290277 0x46c24b860f097e 0x21c3b8842d07b2)) (q (w 0x30412340878e66 0x2f606c80bc8237 0x3663b68087062d 0xd43b987450ed9) (w 0x34c4ef83ee82af 0x1b65358a3900da 0x100c07e80290985 0x130c32383a881fb)))) (q (q (q (w 0x1b407e80d3028a 0x26940ab87670eee 0x29ac0e8876b099a 0x21c0708a2d0eda) (w 0x100a036c0350ee6 0x1b406a80bd0986 0x1dac3b687670eee 0x1dcc266815701c2)) (q (w 0x23e2036c087006a 0x28541ff40bd87f6 0x27d205ec231017a 0x42c00080290636) (w 0xd8c337864d0d0e 0x3f62d18aaf07ce 0x57e1a1839913e9 0xa40bbc32d0289))) (q (q (w 0x137c0e880fd02be 0x1d9c3bb85a3155e 0x3843b584070eda 0x1b40ab80350ee6) (w 0xcb408540fd810e 0x70c01680e10ece 0x1dac3b680350ee6 0x6b40bb41b1810e)) (q (w 0xb43b381b10b3a 0xd43b980fd0386 0x5de043876b0eda 0x42c0a2859d0359) (w 0x5dc0af83630c9a 0x1d9c3bb802d0672 0x3f40e1815701c2 0x1dac3b680350ee6))))))) (q (q (q (q (w 0x13413c4145810e 0x184c37d86890636 0x26604c82d082ef 0xf1c04c817713e9) (w 0x19bc344869d14ae 0x28fa04cc3390c26 0x20c4303851704aa 0x1df424b860f0ade)) (q (w 0x1df20bbc3070c92 0xeec1ce86d70af6 0x153c04c8177067a 0x113c0a284e30996) (w 0x1d9c3bb80fd07fe 0x3843b584070eda 0x3643b880350ee6 0x21c036877502ae))) (q (q (w 0x1cfc05e89c080db 0x3843b6829711ea 0x1b404380350ee6 0x21e2f0840480db) (w 0x184429c874903e9 0x124c25f40998026 0xf641b4846303ea 0xd404c8628817b)) (q (w 0x12fc56d849e8133 0x2f404c836508ca 0xd412883d90a72 0x3c3bd86110026) (w 0xd6036876f0eda 0x1db400780b30ef5 0xd601a806d0ede 0x1dbc01a84510ee1)))) (q (q (q (w 0xd62fb876d00da 0xe742b384830749 0x2662b1803480db 0xa344fc83fd1049) (w 0x2f6227823c8167 0x36619589e9123d 0x47a070c45911e5 0x293a07ec4890126)) (q (w 0xd8c17f81a913f6 0x17241e085dd0ce2 0x5160d28034823f 0x90a0a9c1530069) (w 0x12a43e941578b5e 0x6962af859682ef 0x16da0d0c1a10069 0x75c59485fb15ba))) (w 0x14ac00987f70936 0x6c629285790ade 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,31133566525266640389718035),(2,2150098844208105591415719610859524),(4,2751627281),(7,8120885333),(9,2040039),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(19,180229),(24,46733271146501),(25,1144037459110846549),(26,1376296),(27,574474001996506921287833665669),(28,6788856736019498172468),(29,3911146639524423548959),(30,15504023604),(31,125352849211479),(32,59243416400319521383055493),(34,3911124121526823665684),(35,262474421747438423179579113503),(37,1144031961552789589),(39,391858250309730311),(41,103910359081028),(42,136904298537032),(43,591805464962424588981524570308),(44,4706091021635264689054720682377348),(45,1121520016971981000),(46,671110017394835484),(48,59380406329380),(50,1476534279),(51,26391030824967),(54,572013783364001862),(66,1480779323962796200058799742124041),(67,490939093191467028),(71,8301958159064376705157),(76,125906698272808),(78,4685950431813769379871),(81,136903560593492),(86,6510190665),(88,272378848977487622786393669672),(89,46733875175477),(90,123159664312373),(91,1013431426018943109),(93,10469670973),(94,77380661366792630990143664),(95,7748474768760792842387),(100,14647097636781151133702),(102,6174449693),(107,5704687645),(108,2150175601326982523293919311396895),(110,86321663205428),(111,86321663090740),(112,59380138156052),(114,1787965338030366724),(122,117657878831238),(123,140200551669881),(126,4685828813179729428497),(131,56826376431345253139759244),(133,88255311515560969450618884),(134,262474421747451937826751922207),(135,3579082730948629381180),(136,1026874047126478889),(137,66498963579883003948712076),(141,846774597486805013),(142,423372451913834515),(143,4685950429614276362257),(147,1044962122311327879),(148,1148554809278390456),(149,9150598491985956544632),(150,1148544913942175945),(151,69826371133527),(155,14362632313),(157,5192928273849290303295560460345506),(160,262473816140686350512724017158),(161,38085074311363110877102110),(162,8560118009300698333224),(163,10773348923201055662084),(164,10773348927599370608644),(165,95119098552372),(166,3911146639524356440095),(167,14610298719827592052777),(168,92919806599220),(169,125905154768936),(170,6567820099297731452980),(171,1130506872912248884),(172,125905155432500),(173,774711505958502453),(174,68010231742054406217244806),(175,3726625152293264719880),(176,1026913085091250229),(180,9445746394416463192209),(181,1010191112280821755587106193452),(183,140203236540585),(186,9150287688078209990685),(187,123151678365780),(188,136901614182452),(189,1035923583082487942),(191,136347965653079),(192,6913040431),(196,6912786479),(198,5192886188119527041940888235417737),(200,1008876141358522398),(201,68010268698602296885616785),(202,8523710524),(204,1842020080779714564),(208,8560118003803140194344),(210,9445804948358646071469),(212,224857241919534),(213,302086991699690587105714937893),(214,8188108845),(215,876630),(216,77077544405123590207643744),(217,105016045478050),(226,102266259734690),(228,434221),(229,572015433302425631),(230,55531914272813),(233,103915459944500),(234,7248191508),(237,454911396825079828),(239,262474421489161483201370308626),(241,67076719624269),(245,2555838656236901012812690897838146),(246,3911173667720197144607),(247,631425288912419899384035377314),(248,51682885550111),(249,62871743399174749788635270),(252,77380661294714143345311906),(253,1148554809278398516),(256,3154370577),(267,104465953087511),(269,31133049885816091023015958),(270,4685950432362250092604),(271,9445881507354093674656),(272,1466420),(273,127558717448245),(277,999917328870719496),(278,85767611654165),(283,3557064723),(285,105015374389413),(287,69825498636335),(288,477434892654280735),(290,101166009712692),(291,846774597487591476),(292,846777896022474804),(293,8560302678878136615108),(297,262468980437398882597613150239),(304,12416524340),(305,16711622708),(307,1071983719337238694),(308,136351858360373),(309,7342632901535245418628),(310,69827176136751),(311,1040455223410761924),(313,1116978477548609557),(314,10134036521),(315,139654620758103),(316,4899127313),(317,1130507421997170850),(318,5172633494215048101902095211765894),(320,14647106643979600633874),(321,8523595807),(322,55531981676597),(324,3959857172),(325,32038969464750270773895174),(328,55531511914501),(329,828757449729155124),(330,454892702174257172),(337,103916399468596),(338,12684853301),(339,103366442385460),(340,85767611465749),(341,1153058409375604937),(344,1819524075560075305),(348,8187912261),(349,572017632124198943),(350,59929088401444),(355,884795),(356,8187789357),(358,1144032512986611838),(361,80273342496835),(366,887298196832829572),(367,896305396087570564),(368,950348591616016516),(369,124804368744580),(372,32947139744644019507281964),(374,9408852910117939150934),(375,123315119551120690450546719),(376,1703885830509474444964259659137030),(377,2576128491969631116495301265309726),(378,454910296508039221),(379,11953940561512800755716),(380,97926681115942210632744964),(384,112163609419908),(385,125357748953220),(386,125358017388676),(388,136345281011742),(391,53332153114655),(394,262474421489161483201370275844),(396,12027736546106405347334),(399,9408852905719019888797),(401,999917878962102407),(402,4021840607618468773892),(407,8523669551),(408,9445746393866841956508),(409,1035945575865442438),(411,4021714505177957179396),(412,6107603012),(418,9408681751888803446946),(420,32039928803546090068017158),(430,46734143561769),(431,9445777913566272553133),(432,125907840344228),(433,15053020595190753755202),(435,923326993851793540),(437,1819524075560099884),(438,932334193106534532),(440,1148544913673625776),(441,986377388634980484),(442,6788856736019498213428),(443,119860593524899),(446,9408956494009484279928),(448,8523259935),(449,8276203598841108847657971733774353),(450,9445881507353757843618),(453,463918595274473513),(456,1769950940997263366),(458,584376917663376681140766351505),(462,8523489359),(463,55528558764037),(465,109959686316104),(469,85765933932580),(472,140754200231988),(474,6936696433976968110220),(481,436889300727111688),(482,12396648917279309365264),(484,117658214146076),(486,9445795941160532385968),(488,1153047412447191216),(490,262472607989688540922271571999),(493,2211045120615058287353740191547438),(494,7416370328338242347144),(496,981902380337037433),(497,4095636594410358423596),(506,311992930234619802579892650028),(507,1026874047126208553),(508,9445881505702812598317),(516,414377898989232148),(517,53332421566534),(521,9408960999258379182132),(523,58830785126470),(524,50581561843732),(525,26575863854),(526,9408884439714182652111),(527,436899746759172127),(531,118761685827731),(539,900767759934750773),(543,123153825923159),(544,32040297616812779986280454),(545,104465550336023),(546,77379554463061318557016224),(547,68010047315149916877381782),(549,32039227741692998231252996),(555,9445746397716004708497),(558,6174449684),(565,1787969188669866002),(568,53332153065545),(574,262471398990104467996261335084),(575,6510329947),(579,1031413930570326037),(581,1416263395516112257508691222076352946025889822),(582,507963),(583,1148555359436914878),(594,9445746396616426447049),(600,851275997957562420),(601,55531444805705),(605,126458199482470),(606,8412724156709544042537),(608,10847144905045612494854),(610,9408852909568585605265),(615,140754200363060),(616,828760199582089268),(617,32038969473756370651242500),(619,53332018872340),(620,14647012054642255347716),(621,8449437545956878884916),(626,1076486768202145926),(628,70126147029240944149037108),(633,262473513614020486333089488900),(634,22542538678277),(635,26391030702085),(638,1002763471934474052088797610015),(642,486445391383535689),(643,1639377341283795020),(644,69827176357919),(645,4899282966),(649,1026922426577354792),(654,2150190464162982029997873553358852),(656,101166076821556),(659,6788856733270719143988),(660,103365435752500),(666,69826370592791),(672,1008859098793811989),(673,56631426015279),(676,46734143561745),(678,463924642588205063),(680,26391030824977),(681,101166211055668),(684,9187491980684071469263),(685,1639370194458083372),(694,20937592543548922371114843538178031634),(696,1044961022799355956),(697,1153058409174278345),(703,136904768684084),(705,69824290562056),(707,9445881507353758081184),(708,1148541614735728785),(709,117656267702325),(710,50583239294995),(711,140203236532443),(712,495452590168531017),(713,314467902622544037393637670943),(722,1040384846008320041),(730,1153061707238965410),(731,140200551743609),(733,9445777926760881823889),(734,136353804419100),(737,1639377341283475500),(741,6376087612),(743,46732801286161),(744,140203236565190),(746,1837535724887777324),(747,9445881521099196694690),(748,140202833731774),(749,8449455560357066211380),(750,8523620443),(751,67626206666772),(756,8117504253867792375965),(759,46733808074805),(764,1751958533391613983),(766,1153052362061488319),(778,69521425950599287018160275),(779,136904567431383),(780,9187491979584291397839),(781,1787965337157812228),(782,2751643665),(784,1823994134176776196),(785,55531041890345),(786,1842008532686258180),(789,3252489),(790,3959857188),(791,1783483730783207455),(792,3318031),(794,3252501),(795,108312969494662),(796,3318037),(797,3252503),(798,25994340227052891329839108),(799,262470492037476332793191841836),(800,3318043),(802,3219749),(803,3252517),(804,8523472967),(806,3350821),(808,3252519),(809,454910295635566633),(810,222855202075917003446466691076),(811,3350823),(812,1769972931565568044),(813,1787960941393371154),(814,1783483730447679532),(815,125351037165588),(816,1819512527466643500),(817,1842030525603495980),(822,483359),(823,14499618272979467206722),(824,14942340130748496445506),(825,12752191651),(826,14905446633253886042150),(829,71334740861516989099909265),(830,3252549),(832,2662693),(834,140203236565158),(841,1148545463832068262),(842,14610298737421724516418),(844,269902968788186869195566759980),(845,207993875794555023565875363844),(848,3318097),(851,80273342496875),(853,1026900988382969956),(854,968378385436033159),(855,900800198816596040),(856,123151745474580),(857,80273342496852),(859,32040113270984077713154079),(862,1143994578694602878),(864,32039670463544170392133663),(865,963850593599782998),(866,140200551743650),(867,9408884439714115485872),(868,1035908187637710950),(869,1008886589873487968),(873,70126110248360382553465030),(874,657604719426961424),(876,140204444410057),(877,9445795929614452318384),(878,9408668237791386419350),(884,9408965508355497230498),(888,6107619359),(889,89620667342869),(893,262472305979648617592566333456),(901,32039670463552416729341983),(905,10469777501),(909,80273342496798),(917,7895661374394757357609),(920,572024229798330447),(924,1777731),(928,6510256205),(930,6778691661),(932,1148545463630962895),(937,140204444524760),(938,4026900521),(939,1153052362061226065),(940,1823994134915096582),(941,1764777630602932318445909328314372),(942,250089278182088114108220383238),(945,127558852305022),(960,1117012568181407864),(968,55528357437448),(971,454914145738465353),(972,56627600588807),(978,9445804950009323200717),(983,1787969188669833225),(985,8523317279),(986,1035941177416278183),(988,1116972980930379896),(990,2048766033420227578026672261546020),(997,5838807047),(1018,6107603004),(1026,1148554809748234455),(1030,572024229798355023),(1038,53332622778385),(1039,8523595838),(1040,51682885672982),(1043,53332152991775),(1044,46733271195701),(1046,6510329933),(1048,1153061708313116883),(1049,15089819498399343452166),(1051,8523579452),(1052,1013428127551529110),(1053,60480052568134),(1055,127007083225174),(1058,2150168177918503742550628840783876),(1060,136904298799288),(1061,32988905971732),(1065,1071984270166769833),(1066,3557138452),(1069,12349366422),(1070,454896551270359060),(1071,109957001838615),(1072,79173360517161),(1073,8523579445),(1075,68914527372429977790414868),(1077,368681),(1078,1117002666804060180),(1079,69825498677335),(1080,6174711861),(1082,274854729019115366590001463342),(1083,1819512527668027438),(1084,393245),(1086,8523218975),(1087,5838905363),(1089,15905800245),(1091,1116958684124618793),(1094,1126004373065261210),(1096,9408852909568585629841),(1103,8523710556),(1104,127558718431395),(1106,6510329941),(1109,1153052362061512877),(1112,434224),(1113,5838725128),(1114,47833655091231),(1118,43985364631593),(1120,123153825923132),(1122,2751700997),(1123,900805693085909013),(1125,4899282964),(1128,40136872591401),(1135,1237012),(1139,9150485846461948174367),(1140,55617155207089475432292375),(1142,6510256181),(1144,123314344747336098625716290),(1147,122601385541654),(1148,6174695484),(1150,454910296508121129),(1153,515045322516465967765447049350),(1154,8523210793),(1155,56631627628551),(1156,56631627620431),(1157,454914145604149277),(1158,103366442377268),(1159,118209849376915),(1160,5704687624),(1162,3557105669),(1163,10847149437785721085992),(1164,507933),(1165,53332421550148),(1169,101167015624724),(1175,136904298913976),(1176,97926681115946059326627910),(1177,2555846082063747991168796903096350),(1178,5839044627),(1179,4026867729),(1180,67626274054214),(1181,6308945939),(1182,1044961022799282285),(1183,9371972920119111884869),(1186,495452589698629654),(1187,5839167517),(1188,32038674262801896899411984),(1189,46734747344916),(1190,56630687899667),(1194,657599221734318173),(1197,1117010915222388856),(1198,109960826789897),(1203,314470321470415540720478142508),(1206,8523513909),(1207,1121522213645697108),(1208,136904834711624),(1210,101167015452695),(1215,9408852906269715513494),(1217,463918596079820822),(1220,8523538516),(1221,60480052568102),(1222,9408852906269715611798),(1226,8301827554674377588872),(1227,56631627399206),(1228,463926292795432998),(1229,8523538463),(1231,3726625148993387438100),(1234,463924642991120452),(1235,8523726910),(1236,9445881505702812680354),(1237,126454307012669),(1238,109961632350269),(1240,1013431426018992285),(1243,1035950524204638342),(1244,2150170653798176453410861072367660),(1248,382843355748802580),(1249,2150190453584585897409895756611588),(1251,5192928277476289123064483268444294),(1252,53332488708127),(1254,50583239622676),(1255,69825498669141),(1257,5704507411),(1258,454910296507981865),(1259,1324083581899038729),(1260,136347965653055),(1261,5704589317),(1262,46733270949908),(1263,1824004582758588422),(1264,454910296977907753),(1265,2150190453584401461496005454520324),(1267,1787975785739788319),(1268,53331616145439),(1269,368657),(1271,6510256208),(1274,454910296508121096),(1276,753723),(1277,69827176046639),(1284,262470492148165809933201719312),(1286,4899495977),(1290,4021845122763840700453),(1291,56629546868774),(1294,753709),(1299,56631426293839),(1302,59380540940356),(1303,8523702366),(1307,1148544913740849353),(1309,53332488675359),(1310,69825498677279),(1311,9408852905719624155286),(1312,69827176439887),(1314,1040443),(1318,1819512527466668073),(1328,43985364615209),(1329,1148548762098712766),(1330,2576128491365168170659189658861612),(1333,56631627382820),(1334,15052930516600733884422),(1335,999917878961684551),(1336,9445746397714998100125),(1337,69825498619935),(1348,8523726942),(1349,8188035117),(1353,140754200338616),(1355,140204444524728),(1357,393261),(1360,753731),(1364,1121523864994128056),(1366,1121522215726686392),(1369,9445795942809799827632),(1370,6510305367),(1372,5704802357),(1374,8523374642),(1376,4161085457),(1377,6510256195),(1380,9445746397716005183689),(1382,1153061709118496990),(1383,69825498636355),(1384,507957),(1389,140204444418249),(1392,1148554809748234456),(1394,136904768757975),(1396,1130525566757953671),(1397,77380661308244735987212496),(1401,13422321705),(1402,9150634525732254580777),(1405,8560302678878136598664),(1407,140204444549304),(1412,10847149439983603220486),(1416,53332018757692),(1419,9999818793),(1421,2576128491667288936085707345477676),(1423,1148554809278275768),(1425,8781695141205238923414),(1426,454896551270432809),(1428,1008926177124515936),(1429,69825498636373),(1431,122060287959187),(1434,10469416981),(1436,5838725140),(1441,69824827506719),(1458,9371783756843356307606),(1469,7248502869)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753263 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa1c14b814b0a51 0x1ba453182ad0596 0x15bc3a781b10377 0x6ea0d8c16f0b56) (w 0x5bc2d5856f0e9e 0x11a40f8872282df 0xc1c0d887e102de 0x5be2b7852510a6)) (q (w 0x22f42fd87570b6d 0x99c21087c304be 0xd439181f10fc2 0x5bc00987f70b66) (w 0x15bc28a830708d2 0x6ee2fe86028363 0xb440e7870b0fa5 0x1e8c3f98187059e))) (q (q (w 0x19744f387d2837f 0x6fc0ff82030387 0x1e8c3f987230cda 0x6c40b1816f006a) (w 0xb3c0ff81c28363 0x71c15682cb051a 0x6c43748a630e46 0x1e8c3a787f30b56)) (q (w 0x5be0b780350ade 0xf8a030c13d00c1 0x33c4ee41b1874e 0x22c1da8106837f) (w 0x1f02083c1b903a6 0x3c37041b98e56 0x28b20e1c6e30dd6 0xb0a0e7c5570572)))) (q (q (q (w 0x3de0de867301ee 0xdda0ebc9e70cb9 0x111a0f3c491092a 0x1af20fac42d1072) (w 0x1a9c24b871b013a 0x192441d420585a6 0x274522848b12ce 0x2b2430786bd0b92)) (q (w 0x137c0e88339040a 0xb9416986a714d6 0xde435584cd0942 0x1acc3648305071a) (w 0x89616e8407107e 0xc7c0fa86f311bd 0x8be49e889e83eb 0x1b5415b89eb0b25))) (q (q (w 0x8c0c98a450e36 0x8bc227846108be 0x14bc0f381f50d7a 0x1b24359822505f6) (w 0xb4c171883f085a 0x79e20382dd0c6e 0x7d616e88a10602 0xce437d883306c5)) (q (w 0xe6418882258692 0xc041bc8a61067e 0xd436480730d66 0x1a9c0fa85310a32) (w 0x1abc25082e505a6 0x183c57541f583ce 0x79c0fa8302845f 0x22842b9830083cf))))) (q (q (q (q (w 0x3c3af86110a5a 0xb740f386c30d66 0x85404d835483eb 0x1542cd83330992) (w 0x14e41b2838d071e 0xc1419a83d90866 0x4c30881f50606 0x1b0c359800f0ebe)) (q (w 0xb740de81b703ce 0x26e2e5847e80ab 0x6de52085dd14c9 0x11d437880271089) (w 0xa1c08d41e781d6 0x116458884050237 0x7d406a840483eb 0x1acc09ac13508b2))) (q (q (w 0x154365863705ca 0x14f401a405585ba 0x8c61fb86ca83eb 0x87a11ec49705d9) (w 0x26c40ae421f8c1e 0x90e1f9861482bb 0xba2128c60f0709 0x70407b42558a8a)) (q (w 0x9c62a3887481ef 0x9b213fc5450d31 0xf7c0c6426d8b92 0x1b6189806c831b) (w 0x1b7214cc4cd120d 0x55a14fc22110b6 0x55e2d784d104f6 0xd213dc53b0069)))) (q (q (q (w 0x52c01a420f841e 0xa8629f80348297 0xd216ac5310069 0x149401a42dd8a6e) (w 0x996132803485d3 0xd2109c2130069 0x82c01a418f831e 0x1ee03d80348417)) (q (w 0xd203cc0790069 0x98401a415182a2 0x5b60b6803484c3 0xd20b9c1730069) (w 0x65c01a407f80fe 0x5c60b88034832f 0xd20bcc1790069 0x66c01a419d833a))) (q (q (w 0x68e0d180348337 0x5ea01ac19f0069 0x5f40ad417b82fa 0x5860be816082b7) (w 0x2020cfc17d0429 0x5f4041408182fa 0x5f60be82688107 0x1aba10ac5470ad9)) (q (w 0xa0c35e426984ea 0x22943658a3f04eb 0x10ac23482e105be 0x1acc17082df04d2) (w 0x9a638d852f05aa 0x92a176c4531391 0x54c275424b885a 0xefc08684a685f7)))))) (q (q (q (q (q (w 0x1af42e886c9095a 0xb7c16986a7147a 0x1b2217fc9550e36 0x1acc22f8593007a) (w 0x227c0ca828d0536 0x1b2c12886bd056e 0x15c438d82d305fe 0xb8c02a84e70aaa)) (q (w 0x7740ad42ff84d2 0xbfc0adc4e709d6 0xbfe134805505c6 0x9a417d82230d65) (w 0xbfe17f82e300aa 0x17443648741008d 0x2ca453984590d7a 0xbfc357824b0d66))) (q (q (w 0x15416986a70e36 0xdb41b9836705be 0xb84115404784d2 0x1acc452846905be) (w 0x12b41db835100c6 0xdb41b9824b1652 0xb7c35781f506ce 0x92c594895500aa)) (q (w 0xb7c02a86af03ea 0x8ae1b6837306ce 0xbea134ca3d0e35 0x3c36142fb85aa) (w 0x56e296815a85ff 0x56c3dc817d01ed 0x15431186ab008e 0x4c4275430185c6)))) (q (q (q (w 0x15416a8047060b 0x143a188c30105c6 0xb8c2b7876305be 0x21c17a43178d7a) (w 0xc6e06a82eb0a0a 0xaf426e80870bdd 0x6ac0ca408781aa 0xc7c35e85c9113e)) (q (w 0xbac36586af0456 0x35c26f802301c2 0x354142808709c2 0x6ae18886ab0602) (w 0x1aca142c2e9062d 0x27a40f341ab8356 0x169c02741e78482 0xe0a027c2330eba))) (q (q (w 0x199c20d820908b6 0x3141c8861b0c4a 0xa5c04d814101a2 0x1aba0a0cad103ca) (w 0x2a4c42486ab03b6 0x23b4365861104ca 0x6ac36186b301aa 0x1acc0d582fe83b7)) (q (w 0x6364db818c8483 0x10cc1ab8057069a 0x1b2c36a861107b2 0x1abc29c88ed0012) (w 0x76c0ad86ab13aa 0x35412087b90026 0xb8c02a81ab0d66 0xd340c6808082b7))))) (q (q (q (q (w 0x10cc0bc835700ae 0x15429c884907b2 0x15e308801302b6 0x1aac4c18975132d) (w 0x56c11082631526 0x15c357830d0c22 0x15e00986c9080e 0x1e5c355852d0afd)) (q (w 0x101c0ad8335086a 0x20602b86cb08b2 0x98c57f8b2b0d79 0x204357853902b6) (w 0x1ee435980570d96 0x1af44aa826880af 0x5e45728aff0d96 0x15c361815b04f6))) (q (q (w 0x14b418240818f72 0x1ee41718055008e 0x8c20bcc0570d86 0x56c3dc8263125e) (w 0x5e404080570d86 0x206216898c80af 0x6f40e0831f16c9 0x56c11082df0266)) (q (w 0x14bc10286aa82f3 0x8c0bc824b0852 0x3fc0718101019e 0x33e02a842d0d66) (w 0x11a424b82750e35 0x232c08d82ca82f3 0x216c12f8261055a 0x10ac17081310266)))) (q (q (q (w 0x1abc0ad822102f2 0x121c468411b819e 0x27d442d86ab04c2 0x46c18382df0d66) (w 0x1abc08080ff01c6 0x2522067c15b019e 0x21f438d411b93f6 0x172452281ad0236)) (q (w 0xb8c17d86ab0d4e 0x3ea099c15b00aa 0x38c359866113be 0xb7c1288a3f038e) (w 0x3dc0c0866d05c2 0x1af414286c90e36 0x1a9c16982610266 0xbec355807100d2))) (q (q (w 0x15c02a82e302b6 0x64a034c0cf00e6 0x81443c80231362 0x1b5426685010306) (w 0x7d4297806f0d56 0xd5c18382df063a 0x10b41a786b30d92 0x1a4357826f07b2)) (q (w 0x8e067806300aa 0x12b41cd85cb021d 0xbac07b822a80d3 0x15417d86ab0072) (w 0x8c365815b05c6 0x2732067c6b300ae 0x2434099c0c1050e 0x33c1fb8047048a))))))) (q (q (q (q (q (q (w 0x1b2c0ad8955080e 0x382067c6b30046 0x4d42768555090e 0x9841fb80470262) (w 0x56c1718055019e 0x1acc01186cb080e 0x15630d841a808f 0x129a067c2990302)) (q (w 0x3c02b40e180d2 0x1acc023c0470d86 0x4c6091899480af 0x4d62d780df02a9) (w 0x5564ef858d0c41 0x5e6107820b0389 0x18620c1c27b15c9 0x1a0c17c418d885e))) (q (q (w 0x29402880a08327 0x8d4016814680a3 0x196414782190c5a 0x41405f40a18c8a) (w 0x2fe1098144814b 0x5ea082c3af0f69 0x3c4487825903ee 0x8ec0d1417b8452)) (q (w 0x7120d5c25d04b6 0x89c12e81bd82da 0x5120e0c6dd0d8a 0x54c29041db841e) (w 0x5cc17481a283ef 0x103c1d0840c8347 0x82e50b8232840b 0x2c8a109c1730a21)))) (q (q (q (w 0x8c6174856f02e6 0x1792119c38704a9 0x6ac0d0423b8b3a 0x2bfa0d0c17100f2) (w 0x6cc0ce41ab84f6 0x1ec05f41b384ae 0x1c062800480f7 0x2a242a189b8800f)) (q (w 0x13344b385f31076 0xeb436d40bf8b92 0x6760a5819c8483 0x4162138105165d) (w 0xb542af820f0b35 0x92e28c87a4848b 0x15bc36388ab03dd 0x8400e815a83df))) (q (q (w 0x176430285d3002e 0x69457a425f892e 0x6961e585750b32 0x15a134c831147d) (w 0x5e010801d002e 0x861e985610b2d 0x7c00a801b02b5 0x7640ee814482b7)) (q (w 0x1f5c01d872683b3 0x154a01dc7ab0f8e 0x3ce130817101e6 0x9be33682b301b1) (w 0x1c7c0568ad10392 0x2ba4272842284eb 0xa3e30286070b5a 0xaf63e3810d0e39))))) (q (q (q (q (w 0x13a412482e500a5 0x1c92029c2d502a6 0x26401d810d0a4e 0x1d0400781af04c2) (w 0x11642538069050e 0x1d0425382bd1586 0x2b0c22c800f035e 0x2ec070403b91da)) (q (w 0xf0a034c79b0e26 0x1c423480e314de 0x282070c81d04f2 0x824333866f1212) (w 0x22c40e4809b03ca 0xb42050c29715a2 0x36414d82bd839a 0x19b43ea84cd0302))) (q (q (w 0x98402e871f03ee 0x2b43cd87d901e6 0x1a408480e10142 0x10ec3cd87d9015a) (w 0xec3df87d70b72 0x43c25189308143 0x8540d4867d0b22 0x102c0f583630d2a)) (q (w 0x25342388189015a 0x1f5c05087d1061a 0xec3df87d90f36 0xa940f0403b8bd6) (w 0x3861dc841e8143 0x98404c813300a5 0xb54111405388b2 0x1c0a099c31b0fde)))) (q (q (q (w 0x6cc4ee816d0962 0x54c04c80c1050e 0x9843a782d503ee 0x26941ed41eb8442) (w 0x12cc26685050302 0x7ac3f782eb0e8a 0x1fcc3d187230cda 0x1f0c09987d30f86)) (q (w 0xee01d87d30fe2 0x4ce0a3864d0ba9 0x40407f80e913bd 0x2c22111c9d30f5e) (w 0x88c16b800b05b6 0xacc31786610ca2 0x8e42ef81328017 0xc406a82f510e2))) (q (q (w 0x9440e38223852e 0xc92152c03b02b6 0x17bc01881d5010e 0xa9412881c701aa) (w 0x21e14b815b0076 0x1f0406a884b0445 0x21e0078297010e 0xfe4005c2af0015)) (q (w 0x7820adc2cb055a 0x174c00b85610122 0x17644d486050296 0xab40e984970c1e) (w 0x56c16586ef0123 0x6bc24b860f037e 0xa9a0f0c20f001e 0x52c13081e1050e)))))) (q (q (q (q (q (w 0x24438341e184a2 0x88e10781bf0596 0x92414980dd0045 0x88c14389ab0527) (w 0x3dc128814b03c2 0x21c01d80f304c2 0xb2c04886fc81ef 0x2461078743037e)) (q (w 0x24414382931359 0x94407982610296 0x21c01d80f70e86 0x5400d80228123) (w 0x27ac0e14023803e 0xb2c11e800b02d2 0x1d2c30785b902b6 0x149a005c00f0fce))) (q (q (w 0x2643f185050bc2 0x1c8207bc261050e 0x3dc0df83c90016 0x12ec3e08439001e) (w 0x16e400780870122 0x2c42e1400b8076 0x181c35a85c70aca 0x79415685f90c0a)) (q (w 0xa5c33688b10596 0x38c13c8208810f 0x17e415989c70cca 0x24616582d1055a) (w 0xa1c14e805d0491 0x3cc130814b0122 0x9440e3871f010e 0x1efc3ec87470c1e)))) (q (q (q (w 0xec24b800b0fae 0x62424282148077 0x3ac0f886f1128a 0x1f4438f894d061a) (w 0x1efc3cd87d70076 0x51a005c5eb0016 0x74426e82f70d02 0xc411c89c108be)) (q (w 0x35414b887103aa 0x1d201dc00b066a 0x8e407d802901d2 0x12410540758202) (w 0x147407f814713ae 0x314068862101ca 0x18ac323865100ea 0x794157862f0cc2))) (q (q (w 0x50c01480e48093 0xa2411c80fb0cba 0x19430d40758202 0x126317804909a6) (w 0x4cc50a82990ca9 0x86416389f90c5a 0x34402481430b9a 0x26c0f28075018a)) (q (w 0xa5c56888b10392 0x1f643cd84070bd6 0x9540ea4065866a 0x1943e940758512) (w 0x19601d87d70016 0x1bfc156846504bd 0x113c30780cd0596 0x10b41ec822f052e))))) (q (q (q (q (w 0x196005803b00ca 0x122020c2fd0081 0x22c401382cb018a 0xa5c0758b390392) (w 0x1e6c3ec83350e3e 0xec00587d70fa2 0x63c1a2403b80ca 0xf441b08179032e)) (q (w 0x16d42ec849307c2 0xf6430782450b6e 0x19614e81be8093 0xa6414880c700a9) (w 0xe6c39280450302 0x1d0425684a7021a 0x116561845900a6 0x38c14f814b03b5))) (q (q (w 0x98408080fb00c6 0x192c1fe810a80a7 0x34c02ac9df019e 0x274c266829900a6) (w 0x1e8c0f587230fde 0xec00581f5008a 0x1c9a022c00f035e 0x1143f887ab029a)) (q (w 0x3c0d7800b066a 0x57403d8124808b 0x7d43a486d304d6 0x2cbc0a5824507b2) (w 0x3cc110825104c2 0xf643078ac90b0e 0xec2168023092e 0x4ec00b40878016)))) (q (q (q (w 0x10b4011846508c6 0x24624b860f1592 0x4940a5807b0455 0x3cc1288261165e) (w 0x161c0488023092e 0x21c02240238c1e 0x6cc0b684b080f7 0x88416e81530132)) (q (w 0x133402a408784c2 0x1f8c14c80c701a6 0x1e7c09b804900a6 0x1ec3f281f5001e) (w 0xec005800f008a 0x5400d8046808b 0x18c0a24015803e 0x304168810103fa))) (q (q (w 0x54c04c81f7050e 0x23e426b401b84c2 0x29b41fa401f88b2 0x116c08740498352) (w 0x26c0e6863f00ab 0xa6c024407b85a2 0x60414c8a2700f6 0x1c7c3ea866d099a)) (q (w 0x1f6419a85eb010e 0x1d1c20387d70f36 0x1a4022800b0076 0x12602287d3008a) (w 0x7d4024842d0045 0x8e01d800b066a 0x1a6c1f680031275 0xa640758b39004e)))))))) (q (q (q (q (q (q (q (w 0x6e0fa801a8007 0xc01383130eb5 0x1e6c084871f01d6 0x1263ea87d10532) (w 0xb2c38f81cd0c5d 0x32c145861b05a2 0x60402486ff0186 0x1f5426680530532)) (q (w 0x1f5c01181f50036 0xec02287d90f36 0x85c07d400b8016 0x20b40f6401b846a) (w 0x1f4c3ec871f02ee 0x5600a87468047 0x15bc476816f0425 0x5a01dc00b05d2))) (q (q (w 0x7bc20e804587a6 0x183c24b8acd0b56 0x83c01040498b1e 0x16ac30085d7047a) (w 0xba42b781730a22 0x2c01d800f0c1e 0x6cc1534021802a 0x243c079828502a2)) (q (w 0xba4110826102e6 0x8400580150bd6 0x17c07a84d08077 0x8c412b86930d8a) (w 0x54110826102e6 0xec00582e90042 0x99c13a87be8043 0x1f4c3cd87d902e6)))) (q (q (q (w 0xee010800b0ade 0x50453180ed11ed 0xa5c16581c9055a 0x14443ea83071162) (w 0x1f640b986850d26 0xba42b787d30f36 0x8401d87d10016 0x16ac0dd83e08043)) (q (w 0x5cc34285110e92 0xba4024858f0ade 0x5400580210c1e 0x1b140bc819c8043) (w 0x9840b98257057e 0x8401dc2e90442 0x12005c0150016 0x20c0f940058192))) (q (q (w 0x14e0e985da8043 0x10202fc32704d1 0x19d2020c15900fa 0x3a414d89c313be) (w 0x3fc4ed844b0cda 0x1ee46580c700e6 0x27d40af804d0449 0x1cc17589e101fe)) (q (w 0x20e05680d8809b 0x13f2043c2f70805 0x2b0c3a088a505da 0x2c6168829b0cc2) (w 0x101c0d782af0566 0xa419d83368193 0x61c0c5891b16f6 0x50c1cd81e91266))))) (q (q (q (q (w 0x12b450e8741094e 0x2c2f58ac313f2 0x32420381af08b2 0x28ec0d780b08193) (w 0x2c622c82af0566 0x324058800f0e41 0xb4414d86c08163 0x1c8c3f987a30193)) (q (w 0x952058c00b0162 0x32e2f385e508be 0x113c25f873913cd 0x18bc12a85e3019b) (w 0xf4c1bc82af0566 0x257426286ee819f 0x156c2f1844f1592 0xa40a4864d0d76))) (q (q (w 0x50c0f481870316 0xb4414b829d051a 0x6bc00585eb019e 0x5c1bc85c7001e) (w 0x183c24b86050ba6 0xa605882ad0bb2 0x18bc0668aa113cd 0x1c9a066c00f035e)) (q (w 0x3340a181e91316 0x3c0d782d1051a 0x15bc00b802907a6 0x181430385d30aca) (w 0x2c30785eb092e 0xa615680b10bb2 0x2c007879f0e15 0x6bc014800f0e42)))) (q (q (q (w 0xa61678a9b001e 0x176430285d3002d 0xcfa058c4970c1e 0xe1c13f81850616) (w 0xb1c4fc80b30c5a 0xa5c3fa8ab90406 0x142ce854c8167 0x7fc059865d0196)) (q (w 0xa5c0188ab90406 0xf141dc816a800b 0x198c3508741095a 0x2b0c22c89f90cc2) (w 0x33633681d68167 0x2cc3d180cf8e46 0x81c26a81ff0406 0x3c0d780290016))) (q (q (w 0x3a600781108167 0x1e8c10181ff019d 0x2c07480290016 0x2ce059800f035e) (w 0x82067c0c100a5 0x115c0458051016e 0x1bf4028c3df0246 0x2c2dc86df034a)) (q (w 0x125c307802903fa 0x144383408b8166 0x69404580050dce 0x81c30781fd0b72) (w 0x2c05984970052 0x157c1e6400581ae 0x14048870500a3 0x7f400a80d704a2)))))) (q (q (q (q (q (w 0x3c0d7860f0052 0x2c5c02940058166 0x3a603286ce816f 0x2dc465807b0551) (w 0x2bcc110800f035e 0x14128855f079a 0xa40fe860f002a 0x22a03dc00b0166)) (q (w 0xa4005820700ca 0x26ac0df87068117 0xf3404580b700f6 0x54128860f0abe) (w 0x7f4059800b0442 0x1c92002c0050052 0x143d3807b819a 0x2c014820303fe))) (q (q (w 0x132002c00f035e 0x2cc3a284a1141a 0x1f4481404d8016 0x3a459780470112) (w 0xf6421683230662 0x6d4026808b0122 0x183c0fe801504a2 0x125c014800b040e)) (q (w 0x14059800f035e 0x134066871c800b 0x80c0ff8af300f6 0xdc400781af0016) (w 0x12428c802903fa 0x1600280150166 0x80c0ff80cd0e41 0x3c3cf87e70052)))) (q (q (q (w 0x18ba002c00b000a 0x1c7c014c4d309b2 0x2b440e4801b018a 0x16e414b891502fa) (w 0x14005879b0fb2 0x3ec03584d28037 0x58c35640478202 0x564053818700ae)) (q (w 0x13dc12380db0292 0x135411082d1050e 0x8ec51340498182 0x152026c63f04aa) (w 0x124162804d06b2 0x17e43198643008e 0xabc20383f709aa 0x1f6438f82b305da))) (q (q (w 0x21ac03481090f36 0x392024c00b000a 0x13608080fb00d6 0x2ac08c84790129) (w 0x15606d80e5023a 0x15427a8443004d 0x30412381390f32 0x18e438f8221009a)) (q (w 0x2934143865d0c62 0x2b04165848d03fe 0x1f6400d8049059e 0x21ac03481090f36) (w 0x13200dc00b000a 0xfdc110865d019e 0x2b44246871f03fe 0x6c15686c5059e))))) (q (q (q (q (w 0x1f6400a806910d6 0x101c3eb87d30f36 0x1f5a00dc00b000a 0x1400d87d10046) (w 0x1c7c15780d88037 0x28dc2f387bf08b6 0x7fc2478a630b8e 0x72416582d1055a)) (q (w 0xa5c2b7879b0fb2 0x1400587d30036 0x1f4c00d87d10b4a 0x13a011c0050016) (w 0x20b40f34049827a 0x1e6c3ec871f02ee 0x8e01180050fa6 0x1f542ca855500c1))) (q (q (w 0x20c3df812d0a46 0xb441eb82b303fa 0x19b400b81c90596 0x1f6438f849d0936) (w 0x1b8400d856f0f36 0x2c3e98297126e 0x24e42e1404d800a 0x18fc02486b50732)) (q (w 0x12ac33683d50bf2 0x1c7c14b809b105a 0x72416582d103fe 0xa5c234879b0fb2) (w 0x1343e880050016 0x13600280230fa6 0x79a027c5a50015 0x1f4c027879b0fb2)))) (q (q (q (w 0x134416871f000a 0x6c3e9802308d2 0x1c014401b800a 0x22c4165891503fe) (w 0x2c002879b0fb2 0x9440e3871f052e 0x1e002801b002a 0x22cc10d81851161)) (q (w 0x2c3cd829701d6 0x1c38f80050fa2 0x134a003c0050fae 0x2b04004861d09ee) (w 0x69400b4009840e 0x244091858914e2 0x11a011c2110c1e 0x246446280290186))) (q (q (w 0x2437080230dfe 0x1e6c3ec85b90e3e 0x16d4005800510d6 0x11e00d860f002a) (w 0x143cd87d90011 0x81400140098016 0x198430d875907da 0x1443ea81810cba)) (q (w 0x2ce43e587bf004e 0x1b8410888b501d6 0x1e6c3ec866d0012 0x1f5c435801b0c1e) (w 0x1c7c00287d10016 0x1c30785b5008e 0xe00280150036 0x1bc449d81df03e1))))))) (q (q (q (q (q (q (w 0x1c7c1f0837901d6 0x126424b84930fa2 0x1f643eb800308d2 0x165a001c01b000a) (w 0x2b3410885c71106 0x122003c56f0b6a 0xde412587d5116a 0x126424b80170fa2)) (q (w 0x24dc37083df000e 0x15bc005860f052e 0x6c001871f0b1e 0x1312003c005002a) (w 0x2ec0fe83df017a 0x2b0416582cf0dc2 0x2c3078607055a 0x1400d80030ade))) (q (q (w 0xa448c869a8007 0x2ce43e5893b004e 0x125c3e8886b01d6 0x1c7c003800308d2) (w 0x6c002879b0fb2 0x1c404240038016 0x1e0578102800b 0x264b382bb0c7d)) (q (w 0x9740e382270379 0x994554400b84b2 0x1c090401b8542 0x260d38008800f) (w 0x1cb2013c4590fb9 0x9940d540298702 0x9c22c87df008f 0xab4005836a804f)))) (q (q (q (w 0x25b4013400b802a 0x9942e2402788b2 0x1d541378ad08093 0x1e6c3df871f052e) (w 0x9c22c845b0fb2 0xe0436c87de804f 0x1f74013871f08b2 0xa5c460402788b2)) (q (w 0x1fe43a987ee809b 0x1844252805a809f 0x1b84103855080ab 0x4f402a801702d2) (w 0x10bc0c686110faa 0x112030c7d30c2e 0x1844024404580aa 0x18413d87d3085e))) (q (q (w 0x13a024c027089e 0x150414b804d10ba 0x4c00c817a809f 0x1a646587c280c3) (w 0x13e2a0804f0862 0x1fbc218831b0f85 0x182c1328a970b8a 0x13c13d804d0ff2)) (q (w 0x9c02480130fe2 0x13e14b8860809b 0x8bc02785cf0dd9 0x15400b83d302d2) (w 0x10bc227818d0c22 0x1340c1804d0092 0x11a4141871e8093 0x185c14a87d4809b))))) (q (q (q (q (w 0x1f4c37f8b350306 0x1562308702809f 0x118414b861710cd 0x12fc2ac804480e3) (w 0x116217860d092e 0x60c02a822d00e1 0x124013804f00aa 0x1f72014c0290093)) (q (w 0x1524375404f8092 0x125c04884c50f9a 0x113c02780291026 0x9e02480270fee) (w 0x9c38684610fb9 0x6408940278092 0xa626982ca8033 0x2b4434a811708d5))) (q (q (w 0x129c05680e105da 0xf9c173827e8093 0x13e20084050bc6 0x12c202ac0150389) (w 0x543624071802a 0x20e00a81f880f7 0x162042c0150b69 0x541284059802a)) (q (w 0x25600a81568117 0x70204dc01502f1 0x5401d40a7802a 0x51431b8afa802b) (w 0xee0fa805700fe 0x2ae01388710fb9 0xda057c90b0f99 0x84404f40378642)))) (q (q (q (w 0x2ce43887de813f 0x1fe205bc8710fa5 0x25b405940bd90c6 0x23b43df40b391da) (w 0x185c05980b68187 0x9ec57280bc819b 0x275440140bd8166 0x33443187cf0fbe)) (q (w 0x33601380ab017a 0x122067c8ed0fad 0x1e6c38f845d018a 0x6bc06180731222) (w 0x2ac0668047080e 0x185c05b4049804e 0x1f4c2a084088187 0x36613d8297100a))) (q (q (w 0x282070c4bd0f85 0x740b084650726 0x16042ba85850022 0x25fc2d6883104fa) (w 0x1704045824f131a 0x11424b8805051e 0x364070842f00b6 0x4c01380490186)) (q (w 0x7605580cd0c16 0x218c40186530fbd 0x2cc14b80b70c2e 0x2b6c0558027017a) (w 0x76055801d0862 0x1cb400e8b390fd5 0x174c1268604804f 0x7740ec8781006a)))))) (q (q (q (q (q (w 0x914559835f0e92 0x2141ec81f5041e 0xac20140358c1e 0x35448880fb0332) (w 0x21c422f836307ca 0x1162ae83948057 0x9e01380d50fb9 0x2b82024c99b0e4d)) (q (w 0x3ac393405b8a66 0x1f7c47687f88143 0x2ce06787f08157 0x10cc3ea805b0fbd) (w 0x2f600e858a80b7 0x7405e80470fd9 0x743e840bd804e 0x30c1ae80bc8187))) (q (q (w 0x1f0429c82aa817b 0x7405a8611017a 0x9942df40b5804e 0x30e01380bd84f6) (w 0x1042059c0130165 0x3ec06880c5062a 0x11cc437845b08fe 0x8a40128056818b)) (q (w 0x68400582590c42 0x31407180e701da 0xab405187d90f36 0x9ec00e88ed15a2) (w 0x184405980b504ca 0xaa005c0270186 0x1f4c05b845500da 0x2cc00587a30fe6)))) (q (q (q (w 0x2d401380c30c22 0x30c30586110156 0x284285400b804e 0x4c05a800b003b) (w 0x4c02440a1804e 0x2d2024c0b5004e 0x120c39840ab9312 0x106422a802a8167)) (q (w 0x12405980d5052e 0x1c6405a80ab0b92 0x2d42e485090e52 0x24540cc81928057) (w 0x28418680730a16 0x2c92024c0b50016 0x188443b879113c6 0x8dc0b2816701a2))) (q (q (w 0x4f44cc84171196 0xc3400580730092 0x22d438c80b50142 0x1cba024c00b016a) (w 0x2d44c180eb0056 0x15d4455807a8157 0x157433d40b38bb2 0x1624059801708ca)) (q (w 0x152429686d107be 0x182c39186ef0e4a 0xe2c07582e50156 0x23b406b80a11306) (w 0x9c02480d5133e 0x1f5a024c00b016a 0xc5441340a18026 0x5dc43f84a708b6))))) (q (q (q (q (w 0x1f6455a89150e3e 0x9c050800b0942 0x48c22240a1816a 0x1bc57d83550dc2) (w 0x1c7c1d588b300c6 0xf6402d813d052e 0x1efc3e9860b0866 0x2d405087df12e2)) (q (w 0x12401580270016 0x18442b9880280b7 0x2c3fc87cf10ba 0x354024802b004e) (w 0xae02d88ed052e 0x1be47680d50d61 0x35403785730cbd 0xac305843710ba))) (q (q (w 0x12402d80d5052e 0x2e013800b016a 0x8e2013c6110179 0x95a015c82909e6) (w 0x64010404982da 0x202a00cc08d011e 0x4bc3f940218006 0x2b3c3d1405b8a8e)) (q (w 0x23e001872e80df 0x203a050c0030ff1 0xc3dd40ab8006 0x2de0938056816b) (w 0x1f7a05ec90503ad 0xc38740c38006 0x33622d88f0818b 0x33e005800f1311)))) (q (q (q (w 0x33c005800f0185 0x30c06a896c819f 0xaa068c0d50016 0x270411c84dd04da) (w 0xc442a81af03aa 0x344067896d052e 0x215401880288057 0x1cbc014c29701f6)) (q (w 0x2ac05a80030fbe 0xae00580d10056 0x8e4136813d00e9 0x35422e845f10aa) (w 0xae015896d052e 0x1f7a018c00b011e 0x2d405580030052 0x35406140298016))) (q (q (w 0x2c01580310052 0x19241ce833c8017 0x9640b682c28053 0x8a41f9890f014a) (w 0xc61bf827e8057 0x9fc1bf82b914c1 0x1d62e4889f1516 0x9c2052c00b05e1)) (q (w 0x3342298657122e 0x129c238823f00b6 0x1284239812f03c6 0x13e429a40ab8b92) (w 0x13d407788d10982 0x36c000802f005a 0x2a431a863b0ca2 0x241452280ff0cba))))))))) (q (q (q (q (q (q (q (w 0x1cc0d788cb10d6 0x8cc0ca40018016 0x240d4402d906e 0x116c22980cd051a) (w 0x2623d8a3d0f66 0x19c41b181a90561 0x203420580ad0ad2 0x28bc2e4830d025e)) (q (w 0x1f1a017c473159e 0x11b4018401d803a 0xc652084a7095a 0x1c7a00fc29d003d) (w 0x18f428540098012 0x31c069802f0d6e 0x2c020402f9196 0x1dc03e80568083))) (q (q (w 0x1f6005824880ef 0xa8a054c00b0441 0x2c0a440ad8016 0x1c60058070818f) (w 0x1342067c00b099d 0x2c26d40d18016 0x35e005865a81ab 0xfda06cc00b0825)) (q (w 0x2c28940db8016 0x3a6005837481c3 0x7ea076c00b0761 0x2c01e40ef8016) (w 0x3de0058552807b 0x172081c00b0afd 0x2c06e405d8016 0xe6005803881bb)))) (q (q (q (w 0x37a084c00b04c5 0x2c04a40df8016 0x41e0058106812b 0xa7a085c00b02a1) (w 0x2c130410d8016 0x446005814a821f 0x7da04cc00b0131 0x2c07941138016)) (q (w 0x45e005813481e7 0x52029c00b00a5 0x1c07e400b8016 0x11f417786410126) (w 0xa3410081a90cc2 0x1e22a845f0536 0x269c146829b0361 0x15a00ac21d103e))) (q (q (w 0x19b405e409381be 0x2f62e482b70592 0x1d61ad845f00e9 0x1aec1b184550a0d) (w 0x30e06187dc81bf 0x1fb2050c0a10fed 0x16f207ec7eb0006 0x4663f583e502ea)) (q (w 0x26414380a91245 0x26608781130182 0x198c0668031113d 0x13543e9880d10d6) (w 0x291448285c90f36 0xc604c803d0fae 0x17402b80410dc1 0xc8c59782b71582))))) (q (q (q (q (w 0x43df842d0e3e 0x21ac01680bb053a 0x6bc26a8031009a 0x30c5228905080e) (w 0x203400440018132 0x185c3ef87d30b92 0x1e6c20381af152e 0x4084803d0fae)) (q (w 0xfa422f80868003 0x277c31081551196 0x52004c09909aa 0x243cc8067058a) (w 0x191c063867d0cc2 0x276c20381af0cba 0x21ac2e484d50196 0x2640008905148a))) (q (q (w 0x3406b8abc8013 0x241432e8009001b 0x6bc04c8a4510d6 0x53c1674009880e) (w 0x1cbc38589e70cda 0x405a802d90d6 0xc04c8407035e 0x12342c940098012)) (q (w 0x2401e88090f6e 0x422f80990406 0x262018c0090e5a 0x1cb4020c65d13ce) (w 0x80c0188837051a 0x420381af03fe 0xb3c00480990f6e 0x94a018c00913b2)))) (q (q (q (w 0x13622c89f90406 0x101c0d780990e5a 0x1fdc00487b70002 0x324396405d8012) (w 0x101c0d7809900ba 0x17600487b70002 0xf642c385bb0249 0x22c30780910a5e)) (q (w 0x304029827280cf 0x19c43640538152 0x26402e808b00a6 0x2401888130002) (w 0x7fc02080008013 0x26420381af0406 0x1e8c53987ba8063 0xadc24680308083))) (q (q (w 0x101c0d7804d0ff2 0x42454b80410132 0x1fe2018c0010012 0xc443e87cf0d6e) (w 0x101c0d78a970082 0x40048109155a 0x35402b40318132 0x232c01780c10086)) (q (w 0x1c9c38e8a970e5e 0x2a401887190e46 0x420381af007a 0x240848061155a) (w 0x600486170132 0x2604c81af0179 0x22017c99b0fa1 0x266c000802f0f3e)))))) (q (q (q (q (q (w 0xf441be80848013 0xbe307800300a2 0x1e940228577033d 0x4ac04c808506fa) (w 0x14bc30783d90166 0x2ce2017c02f0006 0x464473802f00a6 0x9dc001830f0fee)) (q (w 0x400480c301fa 0x4244b7402f8132 0x42454b87ec8063 0x1fe43088a92807b) (w 0x4241878a970212 0x240188001007a 0x43904009805e 0x2438f40018012))) (q (q (w 0xbc0048308805f 0x18440c840318002 0xc408480091526 0x1cba000c001005e) (w 0xc40848009152e 0x1e6c0e540018002 0x263e981af0e3e 0xb2c33680070235)) (q (w 0xbca003c5c910fa 0x2822017c4b30e8a 0x27bc3a0811f01d2 0x11ec23b87190e4a) (w 0x43c00089cf114a 0x400481af01b6 0x1fbc04e87228063 0xc40d780010f46)))) (q (q (q (w 0x37404940098012 0x47c2298a088063 0x290443784ab0156 0x11cc0f1806f00b6) (w 0x6da01ec5c90012 0x17240f1823f10d6 0x24037805b08e6 0x14e4081403d807a)) (q (w 0x10e29c80ce8083 0x26004803d087d 0xe7c2d483eb0f79 0xf631080d7027e) (w 0x3fc10280730631 0x1f2c07383ed126a 0x136084892e808b 0x7f42348b2f0075))) (q (q (w 0x10b415b887d103e 0x38439280f30012 0x1c92028c0010fc6 0x1f540288053817a) (w 0x16e00087fd0f4e 0x39202ec0010fa9 0x197402780ff01a6 0xb2400380050ace)) (q (w 0xadc43e89d3134e 0x17243fe87a70e4a 0x174032832f148a 0x16000805b0f8a) (w 0x198c2c1807501bd 0x174002886b00e6 0x2914197805b0f8a 0x42e487fd0f4e))))) (q (q (q (q (w 0xb3c164811a800b 0x1f1407182ad04f2 0x5cc02880f704ae 0x2a42e487fd01c2) (w 0x452280050ff6 0x1ff43d387d500a6 0x16000803f0002 0x120400a81cf0c7d)) (q (w 0x269c40f89fb074e 0x6b452282b710fa 0x1c84003c0050b92 0x27ec006865c802b) (w 0x6b443e866d000e 0x1f2003c0050b92 0x15c04d810b015a 0xaa006c0310076))) (q (q (w 0x1bbc018800d01e2 0x43c004842d0bd6 0x3638f806501e6 0x18fa01dc0070e3d) (w 0xbac25982b50052 0x128438e8719005e 0x1d142e481ad0012 0x34014c03b148a)) (q (w 0x360d78007000a 0xa6405f845502a9 0x16c405b402f8e8a 0xdc1908059084e) (w 0xde1ec842d0a46 0xdc38c802f0e4d 0x291448289db0cc2 0x6b40d780090e3e)))) (q (q (q (w 0x1c00680290b92 0x52003c1af000a 0x1e00387e70f3e 0xb3c03181fd0345) (w 0xab412d80e301fe 0x2a4087817304ae 0x560158056801b 0x40200cc1230031)) (q (w 0x1a014c7dd04e6 0x35c2d4402b82fe 0x2c6c32e83eb1276 0x73c197806d0c7e) (w 0x345228727099a 0x6b44cd87190e52 0x3600280070b92 0xbe16c8b430e31))) (q (q (w 0x1b458d893b0079 0x172400284cd039e 0xde330865d000e 0x1ac08082810149) (w 0xdc02284410c36 0x1ca4331865d0d1e 0x1c3e5800f005e 0x17240d68905148a)) (q (w 0x3400380051336 0x21241d1402b8056 0x1c01580090212 0xbac1c58006805f) (w 0x266c0178727000a 0x2124051800d0026 0xac20380090212 0xb040244005800e))))))) (q (q (q (q (q (q (w 0x52003c10f0152 0x3cc018810f059a 0xa1c15e4009800a 0x42c30d807d0cba) (w 0x274c3368009004a 0x1940628031011e 0x1fb407982990302 0x1eec40184cd001e)) (q (w 0x43c0618003101e 0x29a004c001000a 0x43c088810b12b6 0x1f2006c0051026) (w 0x28200ac03100e2 0x96002801f0102 0x183c10782410485 0x10ec2aa8497147e))) (q (q (w 0x943e681050a0a 0x15c07b810d07e6 0x1c34139880112b6 0x43c079800d002a) (w 0x204c061800701fa 0x400284f10012 0x28424b8034804b 0x30c139807f003e)) (q (w 0x3cc00680150e1a 0x43c012800701fa 0x2bc00280091026 0x5438684611002) (w 0x3f408780f3001a 0x2440980c3000e 0x52006c001000a 0x43412d811102e2)))) (q (q (q (w 0x7e003810f0152 0x1ec088809b0335 0x5c403c8257057e 0x260c3e6810f0152) (w 0x2440980c3001a 0x223402a4025800a 0x25405c811100f6 0x9407a8057002a)) (q (w 0x101c0038071003e 0x43c409872d01d6 0x7e002800d0012 0x3e423480630069) (w 0x1f3400f82731042 0xc3c07587f71306 0x2440980c30e5a 0x1c3200fc005001a))) (q (q (w 0x440858015128e 0x1c061800d003e 0x1408780091026 0x260028020800f) (w 0x42c060828700f9 0x1fb416680fb0596 0x3600280e3021e 0xab4006800f0fbd)) (q (w 0x2a40b9825b04ae 0x140038009021e 0x2c40440098006 0x1400380091026) (w 0x2600d804a800f 0x6ac005c0050fbd 0x1f3a006c00704ca 0x14003800d0012))))) (q (q (q (q (w 0x2600382650356 0xcd449f82650071 0x244018007001a 0x1c0238001000a) (w 0x1fe401380068013 0x1c02380050012 0x25c430580ce800f 0x2600280c30fbe)) (q (w 0x28c006c40701b5 0x2419a80c30fa6 0x3e00280070002 0x28c008c1090251) (w 0x2419a800b0186 0x282004c005001e 0x1c000800501b6 0x1eec407802c8017))) (q (q (w 0x3e0028009000e 0x2c396830f0011 0x2e00780030fee 0x25c0448077013d) (w 0xcc40da8587024a 0xf64048808b0c1e 0x125c1918b2f00ae 0x1f34005842d001e)) (q (w 0x131a00ac00f0006 0xc091816906fa 0x1c075861c8037 0xf741a58748803f) (w 0xc26280850256 0xf64307801b0246 0x83403840218002 0x18c0608131022a)))) (q (q (q (w 0x12bc07f80fb011a 0x48c00d802106fa 0x183c1ec801f0386 0xc07e872d01d6) (w 0x464004401b800a 0x2c3e680150036 0x1a00ac00f0006 0x11942f4401b9582)) (q (w 0x18141e981170606 0x430784970162 0x4ac2b7805e803f 0x48c4488023020e) (w 0x6c08086eb0182 0x1cc014801f055a 0x5419a860f0116 0x3c00584970006))) (q (q (w 0xc443400b800e 0x3c002800701fa 0x1a001c0150016 0x1fe2005c001001a) (w 0xc002800b009a 0x30406d80688017 0x1c054810901a2 0x1b6406c80850002)) (q (w 0x2c20380030c16 0xc00580110002 0x2c01987ec8017 0x10a006c0050012) (w 0x3e001800d0c16 0x182c005843501d9 0x360078003001a 0x6e4007c43315b5)))))) (q (q (q (w 0xc00587ed0fc6 0x40048007001a 0x3c001400b800a 0x22d4392400f801a) (w 0x2c401800f0f8a 0x60028001000e 0x3400184330081 0x4244748982801f)) (q (w 0x1400487cf0152 0x418688fc8023 0x217c00480070016 0x6200ac00b001e) (w 0x87c00b80fb0182 0x1c2c4812307be 0x20c06080d0802f 0x2a422784af0802))) (q (q (w 0xc00680ef0212 0x257407f40198012 0x18440078019002e 0x2c1f2800d0006) (w 0x252a00bc009000e 0x260c00b86fd118e 0x40078011002a 0x2400583e50006)) (q (w 0x42458f801c8003 0x4c00580011016 0x14003800d0006 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h16 h28 h32 h44 h52 h56 h58 h59 h62 h64 h79 h91 h106 h120 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753263 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4145,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u32 Z1190 32),(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z3258 u123 123)⟩,⟨(R Z188 u76 76),(R u85 Z1490 85),Z2398,Z3639⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R Z1760 u106 106),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3951⟩,⟨Z992,(R u37 Z1909 37),(R u120 Z2886 120),Z4037⟩⟩,⟨⟨(R u65 Z32 65),(R u121 (R u91 Z1265 91) 121),Z2214,Z3325⟩,⟨Z403,(R u62 Z1519 62),Z2435,Z3692⟩,⟨(R (R Z749 u16 16) u143 143),Z1799,(R u120 Z2678 120),(R Z3971 u79 79)⟩,⟨Z1039,(R u37 Z1969 37),(R u57 Z2925 57),Z4084⟩⟩,⟨⟨Z87,(R Z1336 u122 122),(R u37 Z2287 37),Z3447⟩,⟨Z459,(R u91 Z1597 91),Z2483,Z3821⟩,⟨Z901,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2697,Z3993⟩,⟨(R u85 Z1069 85),Z2026,(R (R Z3101 u122 122) u123 123),Z4104⟩⟩,⟨⟨(R u65 Z130 65),(R u91 Z1422 91),(R u62 Z2348 62),Z3524⟩,⟨(R (R Z507 u76 76) u106 106),(R u101 (R u65 Z1703 65) 101),(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z3907 u106 106)⟩,⟨Z933,(R u37 Z1880 37),(R u120 Z2795 120),Z4015⟩,⟨Z1128,Z2059,(R u62 Z3178 62),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4151,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1205 u56 56),Z2188,(R Z3263 u123 123)⟩,⟨Z285,(R u32 Z1501 32),Z2402,Z3645⟩,⟨Z671,Z1770,Z2630,Z3955⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1932 101),(R u120 Z2894 120),Z4041⟩⟩,⟨⟨(R u1 Z38 1),(R u121 (R u91 Z1277 91) 121),(R Z2221 u123 123),Z3351⟩,⟨(R u1 Z408 1),(R (R Z1550 u96 96) u126 126),(R (R (R Z2459 u16 16) u64 64) u176 176),Z3706⟩,⟨(R u21 (R u1 Z836 1) 21),Z1809,Z2682,(R Z3975 u79 79)⟩,⟨(R u21 Z1046 21),(R u37 Z1974 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4088⟩⟩,⟨⟨(R u1 Z92 1),(R Z1340 u122 122),(R u101 Z2316 101),Z3493⟩,⟨Z469,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2487,Z3854⟩,⟨Z908,Z1859,(R u37 (R u21 Z2719 21) 37),Z3997⟩,⟨(R u21 Z1077 21),Z2042,(R u62 (R u57 Z3106 57) 62),Z4108⟩⟩,⟨⟨(R u12 Z150 12),(R (R Z1446 u76 76) u96 96),Z2382,Z3553⟩,⟨(R u12 Z517 12),Z1724,(R Z2589 u122 122),Z3913⟩,⟨(R Z957 u27 27),(R u101 Z1891 101),Z2824,Z4021⟩,⟨(R u21 Z1140 21),(R u57 Z2074 57),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4161,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u120 Z1224 120),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u120 Z3307 120)⟩,⟨Z293,(R u62 Z1510 62),Z2409,Z3661⟩,⟨Z718,Z1775,(R Z2642 u123 123),(R Z3961 u79 79)⟩,⟨Z1019,(R u101 Z1938 101),(R u120 Z2906 120),Z4045⟩⟩,⟨⟨(R u1 Z45 1),Z1296,Z2257,Z3388⟩,⟨(R u1 Z420 1),(R u32 Z1557 32),Z2468,Z3757⟩,⟨(R u85 (R u65 Z862 65) 85),Z1815,(R u120 Z2686 120),Z3981⟩,⟨(R u21 Z1057 21),(R u101 Z1996 101),(R u121 Z2942 121),Z4092⟩⟩,⟨⟨(R u65 Z115 65),(R u91 Z1375 91),Z2330,Z3501⟩,⟨(R u12 Z473 12),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),(R u121 Z2516 121),(R Z3897 u79 79)⟩,⟨Z923,Z1867,(R u101 (R u85 Z2745 85) 101),Z4001⟩,⟨(R u21 Z1083 21),(R u120 Z2049 120),(R u57 Z3118 57),(R Z4114 u106 106)⟩⟩,⟨⟨(R u12 Z159 12),(R u21 Z1456 21),Z2387,Z3561⟩,⟨(R u91 Z554 91),Z1729,Z2594,Z3941⟩,⟨(R u91 Z970 91),(R u101 Z1896 101),(R u120 Z2838 120),Z4025⟩,⟨(R u85 Z1157 85),(R u121 Z2102 121),(R (R (R Z3232 u59 59) u64 64) u191 191),Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1242 57),Z2201,Z3319⟩,⟨Z372,(R u32 Z1514 32),Z2416,Z3670⟩,⟨(R (R Z745 u16 16) u143 143),Z1788,(R u120 Z2674 120),(R Z3967 u79 79)⟩,⟨Z1032,(R u37 Z1959 37),(R u120 Z2910 120),Z4080⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2273 u76 76) u106 106),Z3418⟩,⟨(R u65 Z443 65),Z1569,Z2474,Z3816⟩,⟨Z883,Z1825,(R u120 Z2690 120),Z3989⟩,⟨(R u85 Z1062 85),Z2016,Z3052,Z4098⟩⟩,⟨⟨(R u65 Z125 65),(R (R u91 Z1390 91) u123 123),(R u62 Z2341 62),Z3517⟩,⟨Z479,(R u37 (R u1 Z1677 1) 37),Z2548,Z3901⟩,⟨Z929,(R u37 Z1873 37),(R u62 Z2771 62),Z4006⟩,⟨(R u85 Z1106 85),(R u120 Z2054 120),(R Z3155 u126 126),(R Z4118 u106 106)⟩⟩,⟨⟨Z177,(R u85 Z1481 85),Z2391,Z3632⟩,⟨(R (R (R (R u12 Z587 12) u16 16) u44 44) u140 140),Z1737,Z2613,Z3947⟩,⟨(R u91 Z982 91),Z1905,Z2849,Z4029⟩,⟨(R u85 Z1168 85),Z2122,Z3241,Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4147,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u32 Z1193 32),(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3259 u123 123)⟩,⟨(R Z191 u76 76),(R u85 Z1493 85),Z2399,Z3641⟩,⟨(R Z643 u5 5),(R Z1762 u106 106),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3952⟩,⟨Z995,(R u37 Z1910 37),(R u120 Z2888 120),Z4038⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z1268 121),(R Z2217 u123 123),Z3326⟩,⟨Z404,Z1532,Z2437,Z3694⟩,⟨Z818,Z1800,(R u120 Z2679 120),(R Z3972 u79 79)⟩,⟨Z1040,(R u37 Z1970 37),(R u57 Z2926 57),Z4085⟩⟩,⟨⟨Z88,(R Z1337 u122 122),(R u37 Z2290 37),Z3488⟩,⟨(R u12 Z460 12),(R (R Z1603 u79 79) u96 96),Z2484,Z3823⟩,⟨Z903,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2700,Z3994⟩,⟨(R u85 Z1073 85),Z2029,(R (R Z3102 u122 122) u123 123),Z4105⟩⟩,⟨⟨Z141,(R u91 Z1424 91),Z2359,Z3525⟩,⟨Z512,(R u101 (R u65 Z1704 65) 101),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3908⟩,⟨Z936,(R u37 (R Z1888 u5 5) 37),(R Z2804 u126 126),Z4016⟩,⟨(R u21 Z1130 21),Z2064,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4153,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u120 Z1215 120),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u120 Z3295 120)⟩,⟨Z287,(R u32 Z1503 32),Z2404,Z3647⟩,⟨(R (R Z697 u16 16) u142 142),Z1771,Z2636,Z3956⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1934 101),(R u120 Z2900 120),Z4042⟩⟩,⟨⟨(R u1 Z39 1),(R u121 Z1280 121),(R Z2222 u123 123),Z3353⟩,⟨(R u1 Z411 1),(R (R Z1552 u96 96) u126 126),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3750⟩,⟨(R u21 (R u1 Z842 1) 21),Z1811,Z2683,(R Z3976 u79 79)⟩,⟨(R u21 Z1048 21),(R Z1983 u167 167),(R u121 Z2939 121),Z4089⟩⟩,⟨⟨(R u1 Z102 1),(R u91 Z1369 91),(R u101 Z2320 101),Z3495⟩,⟨(R u12 Z470 12),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z2488,Z3866⟩,⟨Z920,Z1864,(R u37 (R u21 Z2720 21) 37),Z3998⟩,⟨(R u21 Z1078 21),(R u120 Z2045 120),(R u62 (R u57 Z3111 57) 62),Z4109⟩⟩,⟨⟨(R u12 Z155 12),(R u21 Z1449 21),Z2383,Z3557⟩,⟨(R u12 Z519 12),Z1726,(R Z2591 u122 122),Z3915⟩,⟨(R Z962 u27 27),(R u101 Z1892 101),(R Z2829 u56 56),Z4022⟩,⟨(R u21 Z1142 21),(R u57 Z2076 57),Z3211,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4166,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u120 Z1227 120),Z2197,(R (R Z3313 u96 96) u126 126)⟩,⟨Z309,(R u32 Z1511 32),Z2411,Z3663⟩,⟨Z719,Z1782,(R Z2644 u123 123),(R Z3962 u79 79)⟩,⟨Z1021,(R u101 Z1940 101),(R u120 Z2907 120),Z4047⟩⟩,⟨⟨(R u65 Z63 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2266,Z3412⟩,⟨(R u1 Z421 1),(R u32 Z1561 32),Z2469,Z3774⟩,⟨(R u85 (R u65 Z868 65) 85),Z1817,Z2687,Z3982⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1997 101),(R u121 Z2943 121),Z4093⟩⟩,⟨⟨(R u65 Z116 65),(R u91 Z1378 91),(R u62 Z2332 62),Z3503⟩,⟨(R u12 Z474 12),Z1659,Z2537,Z3898⟩,⟨Z924,Z1868,(R u101 (R u85 Z2746 85) 101),Z4002⟩,⟨(R u21 Z1085 21),(R u120 Z2051 120),(R u121 Z3143 121),(R Z4115 u106 106)⟩⟩,⟨⟨(R u12 Z161 12),(R u21 Z1458 21),Z2388,Z3608⟩,⟨(R u91 Z558 91),Z1732,Z2606,Z3942⟩,⟨(R u91 Z971 91),(R u101 Z1898 101),(R u120 Z2839 120),Z4026⟩,⟨(R u85 Z1158 85),(R u121 Z2106 121),(R (R (R Z3233 u59 59) u64 64) u191 191),Z4135⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z1245 57),Z2203,Z3321⟩,⟨Z396,(R u62 (R u32 Z1515 32) 62),Z2420,Z3689⟩,⟨(R (R Z746 u16 16) u143 143),Z1791,Z2675,(R Z3968 u79 79)⟩,⟨Z1036,(R u37 Z1960 37),(R u120 Z2911 120),(R Z4081 u106 106)⟩⟩,⟨⟨(R u65 Z69 65),Z1325,(R (R Z2275 u76 76) u106 106),Z3425⟩,⟨(R u65 Z447 65),Z1573,Z2478,Z3817⟩,⟨Z896,Z1831,(R u120 Z2691 120),Z3990⟩,⟨(R u85 Z1064 85),Z2018,Z3096,Z4101⟩⟩,⟨⟨(R u65 Z126 65),(R (R u91 Z1391 91) u123 123),(R u62 Z2343 62),Z3519⟩,⟨Z484,(R u37 (R u1 Z1678 1) 37),Z2551,Z3904⟩,⟨Z930,(R u37 Z1875 37),(R Z2776 u56 56),Z4007⟩,⟨(R u85 Z1107 85),Z2055,(R u62 Z3166 62),(R Z4119 u106 106)⟩⟩,⟨⟨Z179,(R u85 Z1482 85),Z2392,Z3633⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),Z1750,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3948⟩,⟨Z985,(R u37 Z1906 37),Z2850,Z4031⟩,⟨(R u85 Z1170 85),Z2124,Z3247,Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4148,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u32 Z1196 32),(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z3260 u123 123)⟩,⟨(R Z270 u5 5),Z1496,Z2400,Z3642⟩,⟨Z650,(R Z1763 u106 106),(R (R Z2620 u59 59) u179 179),Z3953⟩,⟨Z1001,(R u37 Z1911 37),(R u120 Z2892 120),(R Z4039 u106 106)⟩⟩,⟨⟨Z35,(R u121 Z1271 121),(R Z2219 u123 123),Z3327⟩,⟨Z405,Z1543,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3696⟩,⟨(R (R (R Z824 u76 76) u79 79) u96 96),Z1801,(R u120 Z2680 120),(R Z3973 u79 79)⟩,⟨Z1041,(R u37 Z1971 37),(R u57 Z2927 57),Z4086⟩⟩,⟨⟨(R u1 Z90 1),(R Z1338 u122 122),(R u101 Z2304 101),Z3489⟩,⟨(R u12 Z462 12),(R u32 Z1608 32),Z2485,Z3824⟩,⟨Z904,Z1849,(R u37 (R u21 Z2710 21) 37),(R Z3995 u106 106)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2034 u56 56),(R Z3104 u122 122),Z4106⟩⟩,⟨⟨(R u12 Z146 12),(R u91 Z1429 91),Z2370,Z3545⟩,⟨(R u12 Z513 12),Z1712,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3909⟩,⟨Z943,(R u101 Z1889 101),Z2806,Z4017⟩,⟨(R u21 Z1131 21),(R u57 Z2067 57),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4157,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u120 Z1218 120),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3296⟩,⟨Z288,(R u62 (R u32 Z1504 32) 62),Z2406,Z3649⟩,⟨Z706,Z1773,Z2639,Z3958⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1936 101),(R u120 Z2903 120),Z4043⟩⟩,⟨⟨(R u1 Z43 1),Z1288,Z2254,Z3380⟩,⟨(R u1 Z414 1),Z1553,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3752⟩,⟨(R u21 (R u1 Z847 1) 21),Z1813,(R u120 Z2684 120),(R Z3978 u79 79)⟩,⟨(R u21 Z1049 21),(R u101 Z1985 101),(R u121 Z2940 121),Z4090⟩⟩,⟨⟨(R u1 Z103 1),(R u91 Z1372 91),(R u101 Z2322 101),Z3496⟩,⟨(R u12 Z471 12),(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),(R u57 Z2490 57),Z3868⟩,⟨Z921,Z1865,(R u101 (R u85 Z2736 85) 101),Z3999⟩,⟨(R u21 Z1080 21),Z2046,(R u62 (R u57 Z3112 57) 62),Z4111⟩⟩,⟨⟨(R u12 Z156 12),(R u21 Z1452 21),Z2385,Z3559⟩,⟨(R u12 Z521 12),Z1727,(R Z2592 u122 122),Z3917⟩,⟨(R u91 Z967 91),(R u101 Z1894 101),(R Z2830 u56 56),(R Z4023 u106 106)⟩,⟨(R u21 Z1144 21),(R u57 Z2080 57),Z3227,Z4132⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1229 u96 96),Z2198,Z3317⟩,⟨(R Z323 u5 5),(R u32 Z1512 32),Z2413,Z3665⟩,⟨Z723,Z1785,(R Z2645 u123 123),(R Z3963 u79 79)⟩,⟨Z1022,Z1957,(R u120 Z2908 120),Z4049⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2271 u76 76) u106 106),Z3415⟩,⟨(R u65 Z434 65),(R u32 Z1562 32),Z2472,Z3810⟩,⟨(R u85 (R u65 Z873 65) 85),Z1818,Z2688,Z3983⟩,⟨(R u85 Z1060 85),(R u101 Z1998 101),(R u121 Z2944 121),Z4094⟩⟩,⟨⟨(R u65 Z117 65),(R u91 Z1384 91),(R u62 Z2335 62),Z3505⟩,⟨(R u12 Z475 12),(R u37 (R u1 Z1666 1) 37),Z2541,Z3899⟩,⟨Z926,Z1869,Z2753,Z4003⟩,⟨(R u85 Z1103 85),Z2052,(R u121 Z3144 121),(R Z4116 u106 106)⟩⟩,⟨⟨Z164,(R u21 Z1462 21),Z2389,Z3610⟩,⟨(R (R Z560 u76 76) u79 79),Z1734,Z2607,Z3943⟩,⟨Z972,(R u101 Z1901 101),(R u120 Z2840 120),Z4027⟩,⟨(R u85 Z1159 85),(R u121 Z2109 121),(R (R (R Z3234 u59 59) u64 64) u191 191),Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z1254 57),Z2205,Z3322⟩,⟨Z401,(R u62 (R u32 Z1516 32) 62),Z2425,Z3690⟩,⟨(R (R Z747 u16 16) u143 143),Z1796,Z2676,(R Z3969 u79 79)⟩,⟨Z1037,(R u37 Z1961 37),(R u57 Z2923 57),(R Z4082 u106 106)⟩⟩,⟨⟨(R u65 Z70 65),Z1328,(R u37 Z2278 37),Z3427⟩,⟨(R u65 Z450 65),(R Z1579 u27 27),Z2479,Z3818⟩,⟨Z898,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u120 Z2692 120),Z3991⟩,⟨(R u85 Z1065 85),Z2020,(R (R Z3099 u122 122) u123 123),Z4102⟩⟩,⟨⟨(R u65 Z128 65),(R (R u91 Z1392 91) u123 123),(R u62 Z2345 62),Z3521⟩,⟨Z491,(R u101 (R u65 Z1692 65) 101),Z2560,Z3905⟩,⟨Z931,(R u37 Z1876 37),(R u120 Z2791 120),Z4008⟩,⟨(R u85 Z1109 85),(R u120 Z2056 120),(R u62 Z3167 62),(R Z4121 u106 106)⟩⟩,⟨⟨Z180,(R u85 Z1487 85),Z2394,Z3635⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1754,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3949⟩,⟨Z989,(R u37 Z1907 37),Z2852,Z4033⟩,⟨Z1182,Z2135,Z3253,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4149,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u32 Z1199 32),Z2170,(R Z3262 u123 123)⟩,⟨Z284,Z1500,Z2401,Z3644⟩,⟨(R (R Z670 u69 69) u79 79),Z1765,Z2626,Z3954⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1913 37),(R u120 Z2893 120),Z4040⟩⟩,⟨⟨(R u1 Z37 1),(R u121 (R u91 Z1274 91) 121),(R Z2220 u123 123),Z3328⟩,⟨Z406,(R (R Z1549 u96 96) u126 126),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3697⟩,⟨Z830,Z1808,Z2681,(R Z3974 u79 79)⟩,⟨(R u21 Z1044 21),(R u37 Z1972 37),(R u57 Z2928 57),Z4087⟩⟩,⟨⟨(R u1 Z91 1),(R Z1339 u122 122),(R u101 Z2311 101),Z3491⟩,⟨(R u12 Z463 12),(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),Z2486,Z3825⟩,⟨Z906,Z1853,(R u37 (R u21 Z2716 21) 37),(R Z3996 u106 106)⟩,⟨Z1076,(R Z2035 u56 56),Z3105,Z4107⟩⟩,⟨⟨(R u12 Z149 12),Z1435,(R (R Z2380 u106 106) u126 126),Z3546⟩,⟨(R u12 Z516 12),Z1723,(R Z2588 u122 122),Z3911⟩,⟨Z946,(R u101 Z1890 101),Z2823,Z4020⟩,⟨(R u21 Z1133 21),(R u57 Z2070 57),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),Z4127⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4160,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u120 Z1221 120),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u120 Z3298 120)⟩,⟨Z291,(R u62 Z1507 62),Z2408,Z3651⟩,⟨Z708,Z1774,(R Z2641 u123 123),Z3960⟩,⟨Z1016,(R u101 Z1937 101),(R u120 Z2905 120),Z4044⟩⟩,⟨⟨(R u1 Z44 1),Z1293,Z2255,Z3385⟩,⟨(R u1 Z417 1),(R u32 Z1556 32),Z2462,Z3756⟩,⟨(R u21 (R u1 Z849 1) 21),Z1814,(R u120 Z2685 120),(R Z3980 u79 79)⟩,⟨(R u21 Z1052 21),(R u101 Z1995 101),(R u121 Z2941 121),Z4091⟩⟩,⟨⟨(R u1 Z104 1),(R u91 Z1373 91),Z2329,Z3500⟩,⟨(R u12 Z472 12),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),Z2511,Z3896⟩,⟨Z922,Z1866,(R u101 (R u85 Z2742 85) 101),Z4000⟩,⟨(R u21 Z1081 21),Z2048,(R u57 Z3117 57),Z4113⟩⟩,⟨⟨(R u12 Z158 12),(R u21 Z1455 21),Z2386,Z3560⟩,⟨(R Z538 u27 27),Z1728,(R Z2593 u122 122),(R Z3940 u79 79)⟩,⟨Z969,(R u101 Z1895 101),(R u120 Z2837 120),Z4024⟩,⟨(R u85 Z1156 85),Z2086,Z3231,Z4133⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1235,Z2200,Z3318⟩,⟨(R (R Z352 u69 69) u79 79),(R u62 (R u32 Z1513 32) 62),Z2414,Z3668⟩,⟨Z743,Z1787,(R Z2646 u123 123),(R Z3964 u79 79)⟩,⟨Z1026,Z1958,(R u120 Z2909 120),Z4079⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2272 u76 76) u106 106),Z3417⟩,⟨(R u65 Z441 65),(R u32 Z1563 32),Z2473,Z3813⟩,⟨(R u85 (R u65 Z875 65) 85),Z1822,Z2689,Z3984⟩,⟨(R u85 Z1061 85),Z2011,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4097⟩⟩,⟨⟨(R u65 Z118 65),(R (R u91 Z1389 91) u123 123),Z2340,Z3506⟩,⟨Z478,(R u37 (R u1 Z1672 1) 37),Z2547,Z3900⟩,⟨Z927,Z1870,(R u62 Z2770 62),Z4004⟩,⟨(R u85 Z1104 85),(R u120 Z2053 120),(R u121 Z3150 121),(R Z4117 u106 106)⟩⟩,⟨⟨Z174,(R u85 Z1475 85),Z2390,Z3613⟩,⟨(R u12 Z567 12),Z1735,Z2610,Z3944⟩,⟨(R u91 Z980 91),(R u101 (R Z1904 u69 69) 101),(R u120 Z2841 120),Z4028⟩,⟨(R u85 Z1166 85),(R Z2112 u106 106),(R (R (R Z3236 u59 59) u64 64) u191 191),Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1256 u27 27),Z2211,Z3323⟩,⟨Z402,(R u62 Z1518 62),(R Z2434 u79 79),Z3691⟩,⟨(R (R Z748 u16 16) u143 143),Z1797,Z2677,(R (R Z3970 u79 79) u106 106)⟩,⟨Z1038,(R u37 Z1962 37),(R u57 Z2924 57),Z4083⟩⟩,⟨⟨(R u65 Z71 65),Z1331,(R u37 Z2284 37),Z3428⟩,⟨Z455,(R u91 Z1592 91),Z2482,Z3820⟩,⟨Z899,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2693,Z3992⟩,⟨(R u85 Z1068 85),Z2022,(R (R Z3100 u122 122) u123 123),(R Z4103 u106 106)⟩⟩,⟨⟨(R u65 Z129 65),(R (R u91 Z1393 91) u123 123),(R u62 Z2346 62),Z3522⟩,⟨Z502,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3906⟩,⟨Z932,(R u37 Z1879 37),(R u120 Z2792 120),Z4012⟩,⟨(R u85 Z1111 85),(R u120 Z2057 120),(R u62 Z3168 62),(R Z4123 u106 106)⟩⟩,⟨⟨Z183,(R u85 Z1488 85),Z2395,Z3637⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),Z1757,(R (R Z2617 u52 52) u179 179),(R Z3950 u106 106)⟩,⟨Z990,(R u37 Z1908 37),Z2858,Z4036⟩,⟨(R u32 Z1187 32),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3257,Z4143⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
