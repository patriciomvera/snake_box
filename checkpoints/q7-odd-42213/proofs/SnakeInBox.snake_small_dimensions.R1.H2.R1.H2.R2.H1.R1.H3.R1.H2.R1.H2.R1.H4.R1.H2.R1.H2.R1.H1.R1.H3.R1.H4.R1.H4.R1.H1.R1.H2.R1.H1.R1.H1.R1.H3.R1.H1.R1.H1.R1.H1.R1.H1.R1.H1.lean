import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100065759117336) (lf 57349) (lf 57349)) (lf 26391030824968) (lf 954875284611965060) (lf 1044962122311188646)) (node (node (lf 110512261111943) (lf 126457259802696) (lf 110512261111943) (lf 110512261111943)) (lf 62125695688745) (lf 13758931085) (lf 508967238280806448)) (node (lf 10256777027746147745798) (lf 34088551759894) (lf 14698602707) (lf 16846282943)) (node (lf 10805780625) (lf 11732417495893935570990) (lf 139103053717709) (lf 3244349))) (node (node (node (lf 13221568645) (lf 1753174) (lf 13221568645) (lf 13221568645)) (lf 483375) (lf 113812943986823) (lf 1080992019110232232)) (node (node (lf 112709673787525) (lf 131956428636256) (lf 112709673787525) (lf 112709673787525)) (lf 132503030849705) (lf 16040714383) (lf 9445818464107210014896)) (node (lf 14429905047) (lf 106115288703145) (lf 990910679573217476) (lf 1157563658807279808)) (node (lf 55528894341157) (lf 12819292335) (lf 141302345474265) (lf 3227975))) (node (node (node (lf 10134560903) (lf 138549740404776) (lf 10134560903) (lf 10134560903)) (lf 15906250925) (lf 43985364631620) (lf 139104396091597)) (node (lf 7674638247921714299016) (lf 1466419) (lf 123709085573321) (lf 1859763)) (node (lf 119309428072601) (lf 12685107355) (lf 118761685926038) (lf 3211543)) (node (lf 1026915284316102788) (lf 106115557105825) (lf 1876069) (lf 3318163))) (node (node (node (lf 40133315338245) (lf 125356540198966) (lf 40133315338245) (lf 40133315338245)) (lf 7449600047) (lf 745551) (lf 16175194343)) (node (lf 117110136283283) (lf 3557179428) (lf 8855446076609906966728) (lf 8389607484)) (node (lf 10805764239) (lf 11658900734477227950124) (lf 1008925627905540248) (lf 3211559)) (node (lf 100616656707719) (lf 55530236715013) (lf 1892455) (lf 1179664)))) (node (node (node (node (lf 1106053) (lf 117657945423896) (lf 1106053) (lf 1106053)) (lf 101716705222823) (lf 47834058006599) (lf 128108608659657)) (node (node (lf 92919001325701) (lf 123159530176596) (lf 92919001325701) (lf 92919001325701)) (lf 62125695672361) (lf 8707854109071898083468) (lf 141303419363565)) (node (lf 118207768879251) (lf 105015642742935) (lf 1744981) (lf 17181819070)) (node (lf 15100813457) (lf 1432179320012849198) (lf 1135028616763703500) (lf 3162431))) (node (node (node (lf 11074183301) (lf 1966192) (lf 11074183301) (lf 11074183301)) (lf 1532079) (lf 127008023109831) (lf 62129722662989)) (node (node (lf 9731956871) (lf 138553766936676) (lf 9731956871) (lf 9731956871)) (lf 106114751766697) (lf 62127843434569) (lf 9445818463007429755056)) (node (lf 2147688470) (lf 864792845495992488) (lf 990910679573102740) (lf 3227907)) (node (lf 10773348927599370608644) (lf 35738356260913) (lf 141302345441441) (lf 3195211))) (node (node (node (lf 11208351879) (lf 116560312827956) (lf 11208351879) (lf 11208351879)) (lf 12684992653) (lf 114912455614661) (lf 139104127590573)) (node (lf 369322658980085779) (lf 3959873587) (lf 123709085573265) (lf 8389615707)) (node (lf 7969822190145161576596) (lf 16845856923) (lf 123709622509781) (lf 3277083)) (node (lf 56628003282983) (lf 7121298999747529801888) (lf 59930162274341) (lf 3260781))) (node (node (node (lf 22541666230281) (lf 109964048269376) (lf 22541666230281) (lf 22541666230281)) (lf 11879702671) (lf 1794255) (lf 16175194287)) (node (lf 117110136283269) (lf 103915996881045) (lf 8855446076609772716176) (lf 139105067180221)) (node (lf 104464343318678) (lf 139100906021045) (lf 549490837693284378) (lf 3162411)) (node (lf 127005875298439) (lf 11953940561512800755716) (lf 60480052543558) (lf 105562780467216)))) (node (node (node (node (lf 1089541) (lf 131951596797976) (lf 1089541) (lf 1089541)) (lf 6789194545579406164104) (lf 56629748359175) (lf 128108608430249)) (node (node (lf 110511187435657) (lf 138552693194836) (lf 110511187435657) (lf 110511187435657)) (lf 62126769446953) (lf 7449747535) (lf 132507192074417)) (node (lf 100615582834823) (lf 855785096552431766) (lf 696388) (lf 17249050817)) (node (lf 123708011454617) (lf 12953575607) (lf 1576312652513886286) (lf 3326271))) (node (node (node (lf 1105927) (lf 105564391079976) (lf 1105927) (lf 1105927)) (lf 4094042157) (lf 963883583378350214) (lf 68726792429645)) (node (lf 13892706439) (lf 132504104607917) (lf 62127843418185) (lf 811091)) (node (lf 88520954929301) (lf 864792845361676440) (lf 51682885648454) (lf 3318163)) (node (lf 99517145063557) (lf 35738289143856) (lf 1153045214430625952) (lf 3211601))) (node (node (node (lf 13356032135) (lf 126455917625396) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 8560262142083443769540) (lf 1135039063399170220)) (node (lf 14161191059) (lf 12148170899) (lf 114912724066449) (lf 16980599003)) (node (lf 155035032051730) (lf 68723839311931) (lf 123709622509721) (lf 3244321)) (node (lf 56628540203047) (lf 9445602264933327044768) (lf 59380406452260) (lf 3244399))) (node (node (node (lf 79790579942186610048679940) (lf 125357211287616) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16040452263) (lf 7315529805) (lf 131407143362735)) (node (lf 1237015) (lf 846776247694688404) (lf 5704933395) (lf 1153060609606910172)) (node (lf 1318945) (lf 139100905971885) (lf 16846119067) (lf 3309867)) (node (lf 1384489) (lf 112713432342661) (lf 128108608643271) (lf 123154966773776)))) (node (node (node (node (lf 306264566675865605) (lf 1490998) (lf 306264566675865605) (lf 306264566675865605)) (lf 8560118009301034123400) (lf 12027736546106405347334) (lf 132506789159081)) (node (node (lf 7379454313395251101828) (lf 131955757547606) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 91882494582086001678942224) (lf 14027448519) (lf 132507057660081)) (node (lf 14429642899) (lf 101717107974297) (lf 117112149942421) (lf 141304224686305)) (node (lf 55528357437477) (lf 12819325111) (lf 6510329936) (lf 3227973))) (node (node (node (lf 2617434119) (lf 123156577386536) (lf 2617434119) (lf 2617434119)) (lf 7315365933) (lf 1646665) (lf 13429788191944442740780)) (node (lf 26940249612297) (lf 132503030800529) (lf 53331750363153) (lf 2056419)) (node (lf 101715631349909) (lf 8254890043) (lf 119311441748167) (lf 3211529)) (node (lf 125906229502117) (lf 106115691421873) (lf 6913040483) (lf 3162451))) (node (node (node (lf 22541666164743) (lf 109963377180726) (lf 22541666164743) (lf 22541666164743)) (lf 4228243495) (lf 8560262142083443769480) (lf 62129856897071)) (node (lf 14161240211) (lf 837769598330101906) (lf 132506252353737) (lf 16846119099)) (node (lf 14698111123) (lf 68723839311917) (lf 119311307448473) (lf 3227941)) (node (lf 10847144912193109417990) (lf 55530505183301) (lf 1062977070778040484) (lf 3252619))) (node (node (node (lf 92918464454791) (lf 116561655005256) (lf 92918464454791) (lf 92918464454791)) (lf 8781505959783715618958) (lf 15906513101) (lf 62129856716849)) (node (lf 47830433718279) (lf 34638307581975) (lf 12470404365078758055954) (lf 1153060608667254972)) (node (lf 53330676293649) (lf 1135012671898681516) (lf 139103053766869) (lf 3244337)) (node (lf 26940786647049) (lf 125908377247941) (lf 131407143526599) (lf 138548129792016))))) (node (node (node (node (node (lf 155653) (lf 105563317338136) (lf 155653) (lf 155653)) (lf 97318121824421) (lf 1026932878649892996) (lf 1071984270166769830)) (node (node (lf 84122371432581) (lf 131954818023496) (lf 84122371432581) (lf 84122371432581)) (lf 62126769446959) (lf 15906611405) (lf 62129789599792)) (node (lf 10256777044238822162438) (lf 105015777091751) (lf 14430134419) (lf 17181917422)) (node (lf 12953329817) (lf 1432179870104240182) (lf 1008927827197329612) (lf 3277117))) (node (node (node (lf 10000375941) (lf 1835104) (lf 10000375941) (lf 10000375941)) (lf 163831125229612) (lf 127008023060679) (lf 1080992018976014504)) (node (node (lf 112711552868493) (lf 138553498501216) (lf 112711552868493) (lf 112711552868493)) (lf 106114751783057) (lf 1071971074416623758) (lf 8892402629997261095088)) (node (lf 118209782145159) (lf 106115288703129) (lf 990910679573217428) (lf 3162371)) (node (lf 55528894275589) (lf 1564855) (lf 141302345474257) (lf 3293511))) (node (node (node (lf 11208302727) (lf 100067638165556) (lf 11208302727) (lf 11208302727)) (lf 12684992677) (lf 40136872591368) (lf 139104396091565)) (node (lf 7674638256168252850316) (lf 3691421747) (lf 132505178595529) (lf 1728691)) (node (lf 119309428007049) (lf 16845873339) (lf 972895731106496662) (lf 3277079)) (node (lf 1026919682631049348) (lf 141300197728433) (lf 59930162520133) (lf 3162467))) (node (node (node (lf 22541666164741) (lf 126456051843126) (lf 22541666164741) (lf 22541666164741)) (lf 4058562945784431820814) (lf 181425459019852) (lf 132507192058063)) (node (lf 99516071190661) (lf 4026966052) (lf 8855378520966094717072) (lf 8389492796)) (node (lf 12819112087) (lf 11658900736126696718380) (lf 1008925627771322520) (lf 3227943)) (node (lf 127005875314855) (lf 55531042086981) (lf 61029808365639) (lf 92368640737296)))) (node (node (node (node (lf 1204357) (lf 123155503644696) (lf 1204357) (lf 1204357)) (lf 97318121808009) (lf 56630151028807) (lf 128108608659625)) (node (node (lf 110511187370117) (lf 125358553464916) (lf 110511187370117) (lf 110511187370117)) (lf 35737416605713) (lf 1695823) (lf 132507192107217)) (node (lf 10268893319) (lf 855785096552530086) (lf 5704925252) (lf 16779165886)) (node (lf 15101075617) (lf 106115691405495) (lf 1135030266232471756) (lf 3211583))) (node (node (node (lf 13221666949) (lf 2064508) (lf 13221666949) (lf 13221666949)) (lf 12483674284) (lf 118211393151111) (lf 62129722662957)) (node (node (lf 11745239183) (lf 131956831289446) (lf 11745239183) (lf 11745239183)) (lf 97318390276241) (lf 62128917192783) (lf 1007715)) (node (lf 1677901832) (lf 864792845495992472) (lf 1761367) (lf 3252619)) (node (lf 99517413531813) (lf 35738356260897) (lf 1153045214430691536) (lf 3244363))) (node (node (node (lf 13355835527) (lf 117659824472116) (lf 13355835527) (lf 13355835527)) (lf 15906349229) (lf 119310502125765) (lf 130307497500845)) (node (lf 10134659219) (lf 3691405331) (lf 132505178595473) (lf 8389615675)) (node (lf 7969822186296669536392) (lf 9224227824150620029082) (lf 119311441764553) (lf 3326235)) (node (lf 30239321546759) (lf 9445602264933595545776) (lf 59380406698052) (lf 3309933))) (node (node (node (lf 40133852274697) (lf 116561118134336) (lf 40133852274697) (lf 40133852274697)) (lf 16040468655) (lf 14631420108) (lf 132507191861423)) (node (lf 810731505810817156) (lf 846777897163571364) (lf 1728595) (lf 141304224653501)) (node (lf 104464343318670) (lf 106115557138605) (lf 16846135515) (lf 3195179)) (node (lf 819750800968704134) (lf 11953940565911115702276) (lf 60480052543526) (lf 109960827043856)))) (node (node (node (node (lf 2483101701) (lf 138548666662936) (lf 2483101701) (lf 2483101701)) (lf 8560118009301034123428) (lf 56630687948871) (lf 132506789388489)) (node (node (lf 110512261177481) (lf 123159664394326) (lf 110512261177481) (lf 110512261177481)) (lf 62125695639569) (lf 6375989319) (lf 141303419363537)) (node (lf 118207768879239) (lf 855784546461073558) (lf 121510599237843) (lf 17248952545)) (node (lf 123708011454609) (lf 12953575607) (lf 1576312102422495310) (lf 3350935))) (node (node (node (lf 1543577607) (lf 109962437656616) (lf 1543577607) (lf 1543577607)) (lf 7315267629) (lf 1035941177416278150) (lf 68726792429613)) (node (lf 13892968591) (lf 132503030833297) (lf 62128917192781) (lf 811059)) (node (lf 101715631349911) (lf 1531963) (lf 51682885648406) (lf 3326211)) (node (lf 125906229469349) (lf 35738289143840) (lf 1153045214162190496) (lf 3260753))) (node (node (node (lf 7305658333200028598407) (lf 131953475846196) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719399) (lf 7969930299079227113608) (lf 1135037413527748780)) (node (lf 12013723795) (lf 12550856883) (lf 132506252353741) (lf 16980598971)) (node (lf 155037179535378) (lf 68723570860085) (lf 119311441666201) (lf 3326241)) (node (lf 56628540137479) (lf 9445602263833815416992) (lf 130307497681061) (lf 3285391))) (node (node (node (lf 79791760533807327459983364) (lf 126456722931776) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12819226767) (lf 7315497029) (lf 16040714415)) (node (lf 30238247673875) (lf 846777897163456660) (lf 6107619411) (lf 1153060609606910140)) (node (lf 35736342700049) (lf 864795044787683500) (lf 1126020867820241050) (lf 3326251)) (node (lf 26940786663461) (lf 125908377215173) (lf 131407277777095) (lf 125353990062096)))) (node (node (node (node (lf 9463472261) (lf 1572928) (lf 9463472261) (lf 9463472261)) (lf 8560118009301034107016) (lf 12027736550504854511622) (lf 1080992019110461640)) (node (node (lf 7379454317793297612932) (lf 138552827412566) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 91882494649641645491191824) (lf 16040730831) (lf 141303419314385)) (node (lf 118209782145171) (lf 106115288719529) (lf 121510599237829) (lf 141304224686273)) (node (lf 29139809902597) (lf 12819325111) (lf 6510329888) (lf 3293509))) (node (node (node (lf 4764917767) (lf 125355600674856) (lf 4764917767) (lf 4764917767)) (lf 11879686309) (lf 40136939708425) (lf 139104396091621)) (node (lf 114910844690577) (lf 132504104607889) (lf 62127843385361) (lf 2056403)) (node (lf 119307817394325) (lf 8254906427) (lf 119311441649815) (lf 3227913)) (node (lf 125905692565637) (lf 141300197744829) (lf 194620404039779) (lf 3162463))) (node (node (node (lf 40133852209159) (lf 116560447045686) (lf 40133852209159) (lf 40133852209159)) (lf 3154436111) (lf 8560262142083443753096) (lf 62129856700463)) (node (lf 7748434236364146507923) (lf 1482805) (lf 123709085524113) (lf 2072701)) (node (lf 14698373275) (lf 68723570810925) (lf 123709622395033) (lf 3309861)) (node (lf 100617059377319) (lf 42336097181701) (lf 1044961022799544484) (lf 3187075))) (node (node (node (lf 110510650499207) (lf 117661166649416) (lf 110510650499207) (lf 110510650499207)) (lf 1450033) (lf 14027432077) (lf 62129722499121)) (node (lf 47832447000599) (lf 34088551858214) (lf 14430150867) (lf 17249034479)) (node (lf 1297071879269580816) (lf 1564735) (lf 123709890928845) (lf 3309873)) (node (lf 26391030841380) (lf 117111747289221) (lf 131407143297191) (lf 1245208))))) (node (node (node (node (node (lf 155655) (lf 109961363914776) (lf 155655) (lf 155655)) (lf 101716168335525) (lf 1026937276696404100) (lf 1071983720075411622)) (node (node (lf 92918464454789) (lf 138551887888456) (lf 92918464454789) (lf 92918464454789)) (lf 62125695688721) (lf 14832738445) (lf 62129655382064)) (node (lf 10268893331) (lf 105015777091735) (lf 14698569875) (lf 140754267521214)) (node (lf 15100813465) (lf 1432179870104240174) (lf 1135030266232520916) (lf 3309885))) (node (node (node (lf 11074117765) (lf 1867876) (lf 11074117765) (lf 11074117765)) (lf 1433773) (lf 118210990497927) (lf 1941613)) (node (node (lf 94567664820356) (lf 126459138850916) (lf 94567664820356) (lf 94567664820356)) (lf 132504104607919) (lf 1712209) (lf 9445818464107209818288)) (node (lf 1253401) (lf 101716973658265) (lf 972894631594852500) (lf 3187075)) (node (lf 10773132750418941878276) (lf 1564847) (lf 141302345474209) (lf 3342663))) (node (node (node (lf 13355786375) (lf 105565196386356) (lf 13355786375) (lf 13355786375)) (lf 11611185293) (lf 43985364631560) (lf 132507057627309)) (node (lf 7674638256168252850312) (lf 3959857203) (lf 114912858284177) (lf 137454121795762)) (node (lf 6789122479188201341064) (lf 12819325083) (lf 118761685827734) (lf 3293463)) (node (lf 1368103) (lf 141300197728417) (lf 59930162520101) (lf 3178861))) (node (node (node (lf 40133852209157) (lf 131953610063926) (lf 40133852209157) (lf 40133852209157)) (lf 11879702695) (lf 1695949) (lf 132507192058031)) (node (lf 117108257235077) (lf 103916265447589) (lf 8855446076609906966672) (lf 141304224768221)) (node (lf 855771900466610318) (lf 106115557187765) (lf 6376087635) (lf 3309863)) (node (lf 127004935774343) (lf 55531042021381) (lf 56631493189671) (lf 98965710602256)))) (node (node (node (node (lf 1204359) (lf 125354526933016) (lf 1204359) (lf 1204359)) (lf 128104984289445) (lf 56630687899719) (lf 132506789404873)) (node (node (lf 110512261111941) (lf 126458065109076) (lf 110512261111941) (lf 110512261111941)) (lf 62126769446957) (lf 5436465223) (lf 132507192107185)) (node (lf 12282175639) (lf 855785096552530070) (lf 696402) (lf 17249050865)) (node (lf 106113677861009) (lf 12953575611) (lf 53332690034775) (lf 3277119))) (node (node (node (lf 13221798021) (lf 98967321215016) (lf 13221798021) (lf 13221798021)) (lf 1417261) (lf 127008023044231) (lf 68727060930637)) (node (node (lf 13892722831) (lf 138553901154406) (lf 13892722831) (lf 13892722831)) (lf 132503030833321) (lf 53331750412305) (lf 1007699)) (node (lf 17593863946248) (lf 833265998702641304) (lf 52232641470535) (lf 3260675)) (node (lf 95119098552453) (lf 35738356162593) (lf 1013430876934635680) (lf 3293515))) (node (node (node (lf 11208417415) (lf 123157382692916) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 119310502125705) (lf 1135039063399366828)) (node (lf 10403094675) (lf 12282405043) (lf 123709085556937) (lf 8255135803)) (node (lf 7969822190145161576584) (lf 1548349) (lf 119311441764505) (lf 3178785)) (node (lf 56628540153895) (lf 9445602264933595545760) (lf 59380406698020) (lf 3342701))) (node (node (node (lf 40134926016521) (lf 117660629778496) (lf 40134926016521) (lf 40134926016521)) (lf 12819226791) (lf 1679437) (lf 16040911055)) (node (lf 954846693886673028) (lf 846777897163571348) (lf 5839167571) (lf 141304224522429)) (node (lf 104464343285902) (lf 139101174472885) (lf 14832853147) (lf 3244331)) (node (lf 1035923583082487942) (lf 117111747322053) (lf 56631426072614) (lf 116557896908816)))) (node (node (node (node (lf 4630585349) (lf 1376296) (lf 4630585349) (lf 4630585349)) (lf 8560081976655523119240) (lf 56630687883271) (lf 132506789388457)) (node (node (lf 110512261243017) (lf 125358687682646) (lf 110512261243017) (lf 110512261243017)) (lf 62126769446929) (lf 7449731143) (lf 141303419347153)) (node (lf 118209782161559) (lf 106115288719541) (lf 119311307530389) (lf 17248952513)) (node (lf 1351717) (lf 12953575599) (lf 1843297) (lf 3178821))) (node (node (node (lf 2617319431) (lf 116559507521576) (lf 2617319431) (lf 2617319431)) (lf 4094009381) (lf 1035945575462789254) (lf 13429734148748914294828)) (node (lf 927837190414786694) (lf 106114751733905) (lf 53331750395921) (lf 679987)) (node (lf 119307280507017) (lf 4228358203) (lf 47834259308566) (lf 3350935)) (node (lf 125905424130181) (lf 35738289045536) (lf 9445746396616225063072) (lf 3293521))) (node (node (node (lf 1122313) (lf 138550545711156) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 8560226109437932765320) (lf 1957999)) (node (lf 14161207443) (lf 12282388627) (lf 123709085556881) (lf 2056411)) (node (lf 155037179789339) (lf 35738221977645) (lf 123709622493385) (lf 3178789)) (node (lf 10846928735012546469894) (lf 1613893) (lf 130307497435301) (lf 3309935))) (node (node (node (lf 79791760605864921497911300) (lf 131954281152576) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040583343) (lf 14027432133) (lf 1080995317645164718)) (node (lf 47830433718291) (lf 1499191) (lf 5839151123) (lf 1153060609606779068)) (node (lf 53328528744465) (lf 1135012671898730676) (lf 123709890978005) (lf 3178801)) (node (lf 22542605918217) (lf 117111478853765) (lf 131407277777063) (lf 126453501706256)))) (node (node (node (node (lf 10000343173) (lf 1638472) (lf 10000343173) (lf 10000343173)) (lf 385069) (lf 118211393167559) (lf 1080992019110461608)) (node (node (lf 1207006484530069517) (lf 125359358771296) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 106114751783081) (lf 16040714439) (lf 141303419314353)) (node (lf 12282159239) (lf 106115288719513) (lf 121510599237781) (lf 141304224555201)) (node (lf 55528894308389) (lf 1564859) (lf 53332622835744) (lf 3342661))) (node (node (node (lf 4765048839) (lf 126455112319016) (lf 4765048839) (lf 4765048839)) (lf 12685025453) (lf 44535120453641) (lf 132507057823949)) (node (lf 6493974569610265067656) (lf 8855301943827497320616) (lf 62128917192721) (lf 2056371)) (node (lf 119307280490633) (lf 4501284810151336230938) (lf 118211661586583) (lf 3326217)) (node (lf 125906229436549) (lf 141300197744817) (lf 15504023779) (lf 3211615))) (node (node (node (lf 40134925950983) (lf 117659958689846) (lf 40134925950983) (lf 40134925950983)) (lf 7449468967) (lf 647245) (lf 1648379043718479918)) (node (lf 99516071190675) (lf 32988906012708) (lf 132505178546321) (lf 8389607532)) (node (lf 119859250946194) (lf 11658630518499585720364) (lf 1008925627905638600) (lf 3326245)) (node (lf 96218610196615) (lf 55531042054213) (lf 1062975421309026468) (lf 3219847))) (node (node (node (lf 92919001325703) (lf 123158724870216) (lf 92919001325703) (lf 92919001325703)) (lf 35737416622121) (lf 14832738501) (lf 62129789829200)) (node (lf 47832446984211) (lf 34088551858198) (lf 14698586323) (lf 17249034431)) (node (lf 1297089471455625232) (lf 35738356244535) (lf 139103322218709) (lf 3178813)) (node (lf 22542538801160) (lf 125907840311429) (lf 1071984270166999238) (lf 92369177608216))))) (node (node (node (node (node (lf 141838207991812) (lf 116558433779736) (lf 141838207991812) (lf 141838207991812)) (lf 92919941079177) (lf 1630279) (lf 132506789404901)) (node (node (lf 110510650499205) (lf 117661971955796) (lf 110510650499205) (lf 110510650499205)) (lf 35737416605737) (lf 15906480269) (lf 132507192107241)) (node (lf 100615582834835) (lf 100617327796375) (lf 981902380739747986) (lf 17181917374)) (node (lf 12953329809) (lf 1432179870104207406) (lf 1135030266232520908) (lf 3326269))) (node (node (node (lf 13221601413) (lf 1884262) (lf 13221601413) (lf 13221601413)) (lf 1532077) (lf 127007083520135) (lf 68727060930661)) (node (node (lf 112161729912964) (lf 131956697071716) (lf 112161729912964) (lf 112161729912964)) (lf 132503030849681) (lf 53331750412361) (lf 9445818464106941382832)) (node (lf 18143619768329) (lf 106115288604825) (lf 990909030104334484) (lf 3195139)) (node (lf 10773348923201055662084) (lf 1581121) (lf 141302345441489) (lf 3162443))) (node (node (node (lf 10134610055) (lf 109963242962996) (lf 10134610055) (lf 10134610055)) (lf 15906218149) (lf 43985364615176) (lf 139104127590605)) (node (lf 7674638256168252833928) (lf 3557187603) (lf 132506252353743) (lf 2056315)) (node (lf 7969714099905612644488) (lf 12550824091) (lf 118211594469526) (lf 3195163)) (node (lf 30239724216359) (lf 141300197695649) (lf 55531981545509) (lf 3195245))) (node (node (node (lf 40134925950981) (lf 138550679928886) (lf 40134925950981) (lf 40134925950981)) (lf 12819243183) (lf 1794253) (lf 16175194319)) (node (lf 117110136316053) (lf 101716973625493) (lf 8855446076609906933904) (lf 139105067180253)) (node (lf 87971266216078) (lf 139101174472891) (lf 8255168603) (lf 3326247)) (node (lf 127005875364007) (lf 11953868503918762827780) (lf 61029808136231) (lf 100065222246416)))) (node (node (node (node (lf 9798992004) (lf 126454038577176) (lf 9798992004) (lf 9798992004)) (lf 128104447385737) (lf 47833655336967) (lf 132506789404841)) (node (node (lf 92919001391241) (lf 131955623329876) (lf 92919001391241) (lf 92919001391241)) (lf 35737416572945) (lf 6376005711) (lf 141303419363561)) (node (lf 14429659287) (lf 828762948696850582) (lf 5704925252) (lf 17249050849)) (node (lf 123705863905425) (lf 106115691372719) (lf 53332690001999) (lf 3309887))) (node (node (node (lf 7231862348606289805445) (lf 100066832859176) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288703013) (lf 1035945575865450695) (lf 68727060930605)) (node (node (lf 11745222791) (lf 138554572243056) (lf 11745222791) (lf 11745222791)) (lf 106114751766673) (lf 53331750395977) (lf 1007667)) (node (lf 2147688456) (lf 864792845495894168) (lf 52232641372183) (lf 3293443)) (node (lf 125905692598437) (lf 35738221944865) (lf 1153045214430691488) (lf 3342667))) (node (node (node (lf 13355901063) (lf 125356405981236) (lf 13355901063) (lf 13355901063)) (lf 8707709976289488437388) (lf 119310502109321) (lf 1080994217999302828)) (node (lf 12013707411) (lf 12550840499) (lf 132505178579145) (lf 2072827)) (node (lf 7969822190145161560200) (lf 35738222026805) (lf 123709622509769) (lf 3211553)) (node (lf 56627600613383) (lf 9445602264933595480224) (lf 55531914428452) (lf 3211631))) (node (node (node (lf 40134926082057) (lf 123158187999296) (lf 40134926082057) (lf 40134926082057)) (lf 11745419407) (lf 5436448837) (lf 16040911023)) (node (lf 954862087049461892) (lf 828761849185206420) (lf 6107603027) (lf 139104127525053)) (node (lf 104463940632718) (lf 139101174472877) (lf 14698569883) (lf 3260715)) (node (lf 1035927981531652230) (lf 125907840344261) (lf 60480052314150) (lf 117657408552976)))) (node (node (node (node (lf 4630814725) (lf 1474612) (lf 4630814725) (lf 4630814725)) (lf 8560118005452542083208) (lf 12027664488512367419398) (lf 128108474212521)) (node (node (lf 6198790635083801870468) (lf 126458199326806) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 91880723694654925561987088) (lf 7449862223) (lf 141303419347121)) (node (lf 12282159251) (lf 101717107974313) (lf 121510330785941) (lf 17248821441)) (node (lf 29140078370853) (lf 1581247) (lf 53332689952801) (lf 3195205))) (node (node (node (lf 4764803079) (lf 117659019165736) (lf 4764803079) (lf 4764803079)) (lf 7315234853) (lf 1035945575865442438) (lf 13429788193594314162220)) (node (lf 1187857) (lf 132504104607913) (lf 62128917192777) (lf 67076786634802)) (node (lf 88520954912905) (lf 4094124083) (lf 51682885550102) (lf 3178761)) (node (lf 99517413499013) (lf 35738154827808) (lf 1859683) (lf 3342673))) (node (node (node (lf 40133315338247) (lf 105565330604086) (lf 40133315338247) (lf 40133315338247)) (lf 7449485359) (lf 8560262138234951729288) (lf 62129856897103)) (node (lf 12013756563) (lf 12550824083) (lf 132505178579089) (lf 2056379)) (node (lf 12550627475) (lf 68723839311925) (lf 123709622493337) (lf 3195173)) (node (lf 10847144907794660253702) (lf 46734412161093) (lf 1062977070778040516) (lf 3342703))) (node (node (node (lf 84122371432583) (lf 138551351017536) (lf 84122371432583) (lf 84122371432583)) (lf 16040452239) (lf 14832771277) (lf 1974385)) (node (lf 30238247673863) (lf 34638307680279) (lf 6107586579) (lf 1139548160517701820)) (node (lf 53330676293657) (lf 1135012671898730668) (lf 139103322218715) (lf 3211569)) (node (lf 26940786663433) (lf 125907571875973) (lf 128108608413863) (lf 131951059927056)))) (node (node (node (node (lf 11074084997) (lf 1736788) (lf 11074084997) (lf 11074084997)) (lf 483373) (lf 127007486189767) (lf 1049465172316979368)) (node (node (lf 95117487743109) (lf 126458870415456) (lf 95117487743109) (lf 95117487743109)) (lf 97318524493969) (lf 13893165199) (lf 9445818464107210014928)) (node (lf 14429642887) (lf 101717107875993) (lf 121510330671253) (lf 141303419248833)) (node (lf 55528088969221) (lf 12819292335) (lf 6510215200) (lf 3211591))) (node (node (node (lf 9597689991) (lf 131952670539816) (lf 9597689991) (lf 9597689991)) (lf 11879686285) (lf 44535120437257) (lf 132507057823917)) (node (lf 7674566190327676371080) (lf 8855234388183685070992) (lf 101553901283135817486237712) (lf 1859795)) (node (lf 119307817394313) (lf 12819341499) (lf 118761685926086) (lf 3195149)) (node (lf 810742502202318980) (lf 141300197744801) (lf 15436906723) (lf 3293535))) (node (node (node (lf 13745036271621) (lf 123157516910646) (lf 13745036271621) (lf 13745036271621)) (lf 4228243471) (lf 745549) (lf 1648378493358686254)) (node (lf 117108257235091) (lf 4026966066) (lf 132506252353681) (lf 68727664902204)) (node (lf 10805797015) (lf 11658900736126696767532) (lf 977398781112287384) (lf 3162407)) (node (lf 127005338443943) (lf 46734143692805) (lf 1062977070777794724) (lf 83572547584016))) (node (node (node (lf 110511187370119) (lf 125357748158536) (lf 110511187370119) (lf 110511187370119)) (lf 26941189333009) (lf 15906480325) (lf 62129789829168)) (node (lf 47832446984199) (lf 30239925518358) (lf 14295916691) (lf 17248936127)) (node (lf 1297089473536073744) (lf 35738356211759) (lf 139103322218701) (lf 3195197)) (node (lf 26391030841352) (lf 125908377182341) (lf 1071984270166999206) (lf 98966247473176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14c2458c40d0a61 0xc32459c4130b1e 0x1ab428548b5859a 0xe5411548b78dba) (w 0x1c5c2da48b9871a 0x22f616182de9177 0x22fe2f686b305fd 0x17fa460c40d0a6d)) (q (w 0x3ec09448c38d82 0x231e35d8702918b 0x14ca464c6af05f9 0x1aec29148cb8d6a) (w 0xb0c17e48cd8de2 0x234636786f0919f 0x1502276c4ed0a19 0x42c00748d3821e))) (q (q (w 0x10742a248d5820a 0x3a41fa852491af 0xb54169815c91b3 0xc94191883091b7) (w 0x237e0c1814c91bb 0x237a470c5b90bd1 0x1c4437a48e3864e 0x39c29148e58d9e)) (q (w 0x23a631d88d091cf 0x23ae43b887510e2 0x1f22476c7dd0f51 0x1b3c37a47c98fa6) (w 0x23c61b688e491df 0x62c479c7170b5d 0x1b3c1b886f491eb 0xe9411548f78e1e)))) (q (q (q (w 0x21f42ac888891f3 0x156c2ab887891f7 0x154c44948fb91f6 0x156c43d48fd90fa) (w 0x21ba47ec8fd0aa2 0x5340c2883911c6 0x23fe1d1831091c7 0x173a0b2c3a302c9)) (q (w 0xe8c18649018d62 0x21a430b88709207 0x156443549059062 0x185c2eb490790d2) (w 0x20c418f88569213 0xc74193882e9217 0xc6c401490b9216 0x243648588010ffa))) (q (q (w 0x215a487c4230c01 0x108c2a149119206 0x245616182e09227 0x1bca48bc3ed0a41) (w 0x10942a249198d9e 0x247638788ee9237 0x206a3a3c7dd0e8d 0x6ac115491f91be)) (q (w 0x205c073881e9243 0x24963a081009247 0x2052493c2a90455 0x4c48a4929864e) (w 0x97c12d82fa9257 0x97e1f6852884b7 0x1be2496c37b0769 0x1cc43a2492f8c76))))) (q (q (q (q (w 0x2114193882c8e63 0x39c447474591ba 0x1f043d648dd90a6 0x24c611184630ee2) (w 0xdbc499c6690455 0xb44176493586ce 0x1094007493781c2 0x24ee1bd830c9273)) (q (w 0x24f60c1839707a1 0x1dce11187350ee5 0xc4249fc4fb0a45 0x250e1c8894183c2) (w 0xf2a4a2c39702d9 0x251e1b681ab1172 0x20624a4c6b30b9d 0x11624a5c815063e))) (q (q (w 0x8aa4a6c45708ea 0x190437c494f8476 0x254e1cd822a92a3 0x21124aac3910619) (w 0x173a4abc84d0322 0x189437c49598b72 0x2576361830e92b7 0x5124afc6d10ae5)) (q (w 0x1ad428749618306 0x1dc63b8822292c7 0x16ca4b2c57d1239 0x11f42354967830a) (w 0x25160c5894492d3 0x25ae0888107001d 0x51a4b6c56b0d89 0x5c41db496f8122)))) (q (q (q (w 0x129402a845a92e3 0x25d614a83b692e7 0x1b124bbc3f30bb5 0x1ad416f46d98db2) (w 0x118c47687ce92f3 0x25f6367870292f7 0x1ca24bfc06d0fbd 0x1c3b689818fb2)) (q (w 0x176c12386509307 0xdc411549858bae 0x1b0c3768526930f 0x261a376c2ef05e6) (w 0x26043d5498786d2 0x1c2a4c0c463000e 0x1f643d549898d7a 0x263635585cc9317))) (q (q (w 0x17624c7c6470bad 0x1b4c36249918c8e 0xb0c17d42d785ae 0x1cce39a87329327) (w 0x172a39ac2d101b5 0x8aa4cac50b0d62 0xbbc17683990486 0x1b121ccc2cd116a)) (q (w 0x6740fd499785a6 0x266e169822a9333 0x1b124cec6b10a1d 0x6742e7499f8da2) (w 0x21c41ee88689343 0x218431388649347 0x269e25b859e934b 0x1a8424c864508d5)))))) (q (q (q (q (q (w 0x90434f49a98d4e 0x1a7c32989ab8d4e 0x99410481ea8ca7 0x26b636b822a8413) (w 0x1b7a4d7c357076d 0x9ec1db49b18c5e 0x26d6078812c9367 0x167a4dbc3dd0a15)) (q (w 0x1ab428649b9894a 0x1cac39480069377 0xb8435a850c8e53 0x26f625286a68e57) (w 0x26fe43f86271105 0x1b624e0c0690259 0x1bc22146d98a02 0x27161ab86e09387))) (q (q (w 0x4a24e3c7730fad 0xf7442c49c981e2 0x11cc36e49cb90c2 0x273e13d83b4939b) (w 0xc324e8c06f1039 0xbaa4e9c1e71336 0x77c11549d5859a 0x276625b844493af)) (q (w 0x260c11149db80de 0x277625c859e9307 0xd5c4efc6af05bd 0x12dc22049c5938a) (w 0x1db63b6822293c3 0x1b724f1c6b305f5 0x172a4f2c50d0d5a 0x5c409749e78d56)))) (q (q (q (w 0x1eae3d5846293d3 0x1b824f5c3650455 0x27be28589ed8d5a 0x17624f8c3dd0881) (w 0xa444cc49f38c96 0x27de4b182e093eb 0xb624fcc24305d9 0x12f43f540d781ae)) (q (w 0x1ac3f149fb896e 0x19242ec47e380de 0x27fe0bb881a93fb 0x1c8e3928723000d) (w 0x1c2a392c3910791 0x3dc0964a018daa 0x2816169834a9407 0xc02503c6cf0e09))) (q (q (w 0xb0c17f4a0986f6 0x283635a82fe9417 0xffc2ed4a0f8a6a 0x284e35a85349423) (w 0x2856125834306ed 0x1c2a50bc6270db9 0x6740fe4a198746 0x287607885409437)) (q (w 0x1b1250dc06f1435 0x1c2a50fc4ff05aa 0x78c4184a21873a 0x23c0624a2390ae) (w 0x289e27d8540944b 0xd261a483470d89 0x28a6317835b0dbd 0x164c23188ed0f79))))) (q (q (q (q (w 0x288636b8a2091db 0xeda515c26f0169 0x4140ae4a2d851e 0xdac4f54a2f82d6) (w 0x28c6121837693d7 0xde2512c2b91449 0x14921bac375044e 0x1acc2e6437989f6)) (q (w 0x11e43504a3385c2 0x1bc0ff4a358d4e 0x28e635885e8946f 0xa8c4f54a3b8a6a) (w 0x22e251ec3d1079a 0x28fe1e683d3055e 0x312520c4bb0889 0x1a1c1274a438156))) (q (q (w 0x19bc11546878562 0x9ac11e82be948b 0x14fa523c3d1079a 0x8ec1794a498a02) (w 0xe4c3834a4b87a6 0x1bc03487ea949b 0x29461ea85dc949f 0x1e5a529c5b90bd5)) (q (w 0x3c448847978fba 0xb3c0e082ea9223 0x1441874a55844e 0x6541794a57809e) (w 0x296e2c485aa94b3 0x17fa52ec6b10bd9 0x15b40ae4a5f8b7a 0x298e15283d094c3)))) (q (q (q (w 0x29962bf84cd0b69 0xf341e982b11171 0x29a626385b294cf 0x1812535c6270dbd) (w 0x29be32a8a6d880e 0x29c60a6801d0291 0xbbc176833f1461 0x29ce25d84469463)) (q (w 0x27ac45c826507a1 0x2ac13c4a7586d6 0x27ac53a88b90546 0x8aa53aca3f06d6) (w 0xf4c1c5838f0562 0x79c1854a77879a 0x16e420685ec94f3 0x29f632a85e894f7))) (q (q (w 0x17b253fca5d0a69 0xe4c1854a81880e 0x2a162a48a269507 0x2a1e00e801f05e5) (w 0x14c2544c7171499 0x7aa545c40d14ba 0x2a361368309009a 0x14d2547c63b0de5)) (q (w 0x99c4a74a91881a 0x2a4e0228600929f 0x290a54ac0e70a49 0x1b041754a978786) (w 0x2a6e36082ee9533 0x29a54ec4fb1529 0x1ccc0034a9f890e 0x2a8612085dc8e67))))))) (q (q (q (q (q (q (w 0x27aa551c06d088d 0x12ec3424aa5854a 0x2aa60f4830e954f 0xf4c1e8838f13d5) (w 0x2ab620685ee9557 0xdda4a9c3a112a5 0x6f41774aaf8452 0x2ace138830a9563)) (q (w 0x2ad636783a10e0a 0xb3445a826d061d 0x27e64fc82ee956f 0x1c2a52cc34d14b1) (w 0xd0c3624ab98caa 0x2af64a988b49577 0xe6255fc5b90bd9 0xe4c45a4399956e))) (q (q (w 0x2b0e05684a29583 0x2ad61668ab5130d 0x702562c9ad0e09 0xa4c3f54ac787e6) (w 0x22e41e84ac99106 0x240764acb8316 0x12ec3ef4acd801a 0x2b462be8522959f)) (q (w 0x8aa569c26b1359 0x281a56ac36f06ce 0x17f256bcad504d6 0x842924ad98b7a) (w 0x2b761c8831095b7 0x1c2438386691359 0x118c4c5879895bf 0x189c31683e91317)))) (q (q (q (w 0xb34086890295c3 0x2b9647c8ade95c7 0x29da573c6611442 0xf4a555caab154a) (w 0x1772574c36b0562 0x2bb63788aeb8d72 0x26b4115839d0e0d 0x22141ee88a895df)) (q (w 0x28ae0248a2a95e3 0x35a46bc54f11ad 0x1ba450a40d7868e 0x285618a8ac0868f) (w 0x2a72560c31915c5 0x4744a14a9d8a9a 0x2b8e08f891a9287 0x28fa488c0fb1221))) (q (q (w 0xf0c56b4af3830e 0x29d60c38a7495af 0x1a397c72f000d 0x1cb400347278e4e) (w 0x1cb63b48222800f 0x88a3b4c76b0445 0x1e9c23142238ede 0x1dbe3d484628ed7)) (q (w 0x118a3d3c7ad08c5 0x1ee427c44638f5e 0x16ee3e185ba89f3 0x1d7a3c4c7db0f11) (w 0x1f6c3dd475f8fb6 0x1cb63ed872c8f53 0x13e23b5c7db0ed5 0x1f6c2dd44f98fb6))))) (q (q (q (q (w 0x1cfe3ee873e8b77 0x1dfa3abc7dd0ead 0x1f743e3477f8fba 0x1c9e3ee87268f5b) (w 0x1dba3b4c7dd0ed1 0x1f6439d476f8fba 0x1d663ec87588e77 0x1e623b1c7d90ec5)) (q (w 0x1f643d047998fb2 0x1ebe3e987b28f43 0x88a003c7d3000d 0x1f043cd42238fa6) (w 0x1e8e3e087a28f37 0x1efa3d9c7c10f69 0x1f0439747b58f82 0x1e9e3e087a68e5f))) (q (q (w 0x1d723c8c7930f21 0x1e4c3a5475d8f26 0x1d9e3c987668e97 0x1e1a39ec7930e79) (w 0x1e4c3a947878f26 0x1e4e18d89428ea7 0x2b5a3dcc9d30621 0xc844a343b98772)) (q (w 0x1efe35982e08f77 0x3a3e0c19d1465 0x148c29484ff07ea 0xd5c41547c38afa) (w 0xb1c16289828f8f 0xb8c16f819b0fa7 0x184c1f9845a8fb3 0x7c0e047db89b2)))) (q (q (q (w 0x116a3eec2ef13f2 0x250e30984d907ee 0x1a7a4a3c1e30c01 0x1bd234fc63d09a6) (w 0x28ce32789d38496 0x148c294847f0d76 0x2bd62be8ad7919a 0x1b5c4fc837705d9)) (q (w 0xb441774af78d7a 0x254c1864af98366 0x2bf6072800e95f7 0x10344284aff81be) (w 0x19843504b01908e 0x103c3944b038c1e 0x2c16299853709ea 0xb34583c1b105dd))) (q (q (w 0x2c2e1ab88169613 0x1bc2586c1e1001d 0x131c2d54a339466 0x2c4627f800e961f) (w 0x78c2ff4b1391ce 0x2c5630a85bd0cc2 0x2b4e384823d15a5 0xe5c1e883cd0e0e)) (q (w 0x2c660ce82dc962f 0x2b541dc839507a1 0x2c6e1c783d08773 0xf3258ec3d50a4d) (w 0x1abc58c43b98772 0x5dc4d34b1f94d6 0x2c8e25280c69643 0x2c9613382730179)))))) (q (q (q (q (q (w 0xb3c593c02905d5 0x1e541f34a5594aa 0x173435586dc9653 0x13c427789809657) (w 0x2cbe25b8446965b 0x193a598c4b30b3d 0xb7a599c483048e 0x277c3704b3592c6)) (q (w 0x7240e7898293bf 0x2ce63678706966f 0x281c31286550cfd 0x91c0e04b3b9232) (w 0x1af417582ed0052 0x7ea59ec6f90dea 0xd8259fc195038a 0xbb25a0c72d0efa))) (q (q (w 0x8aa52ac2cf14aa 0x1ca25a1c2af0546 0x12cc2314b4581e6 0xbe40954b478956) (w 0x2d1a5a5c1ff1693 0x18a433e4b4d8e66 0x4ac0fb8300969f 0x2d4e0e68a5296a3)) (q (w 0x2d5600387430205 0x2d5e3b4878b0711 0x2d6609682f903fd 0xeda5adc2c91305) (w 0x2cb42864b5d8522 0x2d8625584b316bf 0x2d2c5b1c06300b2 0x1e9c3e586389697)))) (q (q (q (w 0x2d9e239851096cb 0x4a25b4c4ef0a19 0x1643994b6b81e6 0x2dac0978b6d80c6) (w 0xb2407982fc96df 0x72c0e387730e66 0x8040ff819f0332 0x2dce16582fc96e3)) (q (w 0x2db45b84b7581e6 0x4844aa4b6d96ea 0xcf25b8c2cd062a 0x1ad4356836302a6) (w 0x1e143b8874908c2 0x1cbc003865f0a1e 0x17240e681cb038e 0xb6c10081ff033e))) (q (q (w 0x2db43eb8b750db6 0xe0c110838686c7 0x2d8400b85108707 0x2d8c10081ff0396) (w 0x1e161cb8b3a870f 0x1e125b0c31513a9 0x195434147858e22 0xdec5a58b778e16)) (q (w 0x2de635a82fc9697 0x18ac1b181270a1a 0x2d2c1c386850d06 0x1a0a1b1c1770d9e) (w 0x71432a81ff16c6 0x4841d183130e16 0x21c41b18857059a 0xd8e367817710da))))) (q (q (q (q (w 0x4bc031805916bd 0xd8c2cf84b30956 0x1bd21b1c81f0f0a 0x2a400743878da6) (w 0x2d7e08c800e9697 0xe5c59c4b63823e 0x27fc5bec71116f7 0x150408f800e96ff)) (q (w 0x17340cf83e69703 0xb42014b838b96 0x19fc11c8b40970b 0xdfc1bd870b0caa) (w 0x206c1da83b706fa 0x2e1e36786db05b6 0x20642a581210a81 0x12dc5c384fb103a))) (q (q (w 0x7342f64b878b3e 0x2dfc3c28b869713 0xe5c384436386c6 0xd8e1b188208f0b) (w 0x1bd25bfc42108a5 0x107429f4b878906 0x2e362c089169717 0x111c10085c90d09)) (q (w 0x206a5c7c06f096e 0xdb44ff834d076e 0x108c413436386c6 0x2e4e0e582fe9723) (w 0x2ce25cac711079d 0x2e544ff4b978e22 0x2e564ff839702e2 0x1c445ccc397079d)))) (q (q (q (w 0x27fc5b888189737 0x61c5b887e6973b 0x2e865be881a973f 0x206a1b1c3630522) (w 0x3dc5a24ba386da 0x4aa5d2c2ff168b 0x7f40cf8ba505ee 0x2e96037812e85ef)) (q (w 0x15025c8cb911039 0x14fa5d3c4fb1392 0x152c5d34ba98846 0x2eae31385ca974f) (w 0x1cb45d6c77d06b9 0x1b8c36e8339175f 0x21845d9c6271763 0xe5c1e4831510ce))) (q (q (w 0x2d1a5dac2db02e2 0x167c36483390ee6 0x189c5dbc6e30dba 0x2caa5dcc86710c2) (w 0x2e7c3924bbb8c4e 0x2ed41498bb9062a 0x9ec14882810512 0x19ec3714b9f86c6)) (q (w 0x2e741a6882b0b3e 0x27925cfc363173e 0xcd45d74bb58c4e 0x26ee5a889bb0dc2) (w 0x20ac5a8cbb51049 0x1db417b82fa9773 0xce417bc1f903e6 0x1b8c36e8b2b0d5e)))))))) (q (q (q (q (q (q (q (w 0x222c31382890502 0x1b2c17b85cc977b 0x224217bc6af0d56 0xd8c5cf8bb9177a) (w 0x21dc5d98870973f 0xa441408289173e 0x2eb25cfc36305b6 0x12cc36483390ed6)) (q (w 0x1a1437186dd0956 0xce65dd86270332 0xe143c6c2230f19 0x20925dec335175b) (w 0xe9c16d882b0672 0x2e0a5dfcb9f06c6 0x1b7435586c91316 0x2e3c34284ab0966))) (q (q (w 0xce4438498b8c4e 0x9845db4b8f82ee 0xce40cc867f076a 0x2e3c4128bbb0c4e) (w 0x2e7c5df82db1056 0xa245d9433986c6 0x20ac16d82910502 0x1b8436488ec971f)) (q (w 0xd8c5c78824973f 0x2ece36586e0971f 0x20925dbc72f0eb5 0x14245c7882b1316) (w 0xce641083630672 0x72632c81c90bd5 0x2e521b1c7111231 0x9ec4c5c9ff06da)))) (q (q (q (w 0x1f145b4876a971f 0x166c238848f0c6e 0x2e3c4154b698b3e 0x2efe1198b69172b) (w 0xd8c32188b91671 0xb341974bc18e36 0x20a25e1c2f305e2 0x1ec25e2c36d1782)) (q (w 0x206a5e3c4bf0ede 0xe8c59c4bc9851e 0x20645e6c70d1797 0x1edc5b78829179f) (w 0x123c5e28bc9097e 0x9ec4c5859f0b36 0x2efc4ca83e30872 0x14424c5c82b0672))) (q (q (w 0x18da5b7cb8f15e2 0x2da25c7c76b0f8a 0xf7440e4b698466 0x262c5b78b69132a) (w 0x6540fe498b8672 0x2dbe38a8b9896d3 0xa6c5ccc72d0ee9 0x1acc0f982fa977f)) (q (w 0x18da5e2c5cb0ba2 0xdb45cd4bc98466 0x1c6c5bd4b9b84f6 0x2e6e5cd81870fee) (w 0xbb25e8c41d08d5 0x4ba5e9c2cd062a 0x2e6e5cd8bd580d2 0x2f5e27d854b0a81))))) (q (q (q (q (w 0x19845ecc70d12f9 0x2f76432886317b7 0x4845eb8bcd111d 0x2e0c5eec5b917ba) (w 0x1ec43cb87ad1792 0x2f7e21c848f097e 0x11bc2388bdd0b95 0x7dc17f4bdd97be)) (q (w 0x18c0974bdf825a 0x3cc07b872717c3 0x2f245c186b317be 0x12fc3d887970f5a) (w 0x1c9c3de85928f2f 0x67c5ef80f301ee 0x11c42e585d10d66 0x2f743cb845f08de))) (q (q (w 0x2f5a22fc439091e 0xa3c096886b01e2 0xce45cd845f00d2 0x2e542cd859f1316) (w 0x1eb65e0886488bf 0x1e5a5c1c36d16e2 0x2ce25cdc48f174a 0x2f14441837b0e36)) (q (w 0x2e6c2378471095e 0x2f045644b839706 0xdb45c180b70972 0x21a2564c59b0b3e) (w 0x16fa5c1c28f0972 0x25f416686c50cc2 0x216427d86cf0e1a 0x2ce25cdc88310f2)))) (q (q (q (w 0x9c44c34bc18e1a 0xce45d28b9a9793 0x1c1c1bd8bc49737 0x1c34367846f08e2) (w 0x1c9a3cbc8830f2e 0x2e943cb4bc587c2 0x117c5648b831736 0x166c247898b0672)) (q (w 0x221222fcb950b3e 0xdac56f4797974a 0x1c5418a83930796 0x7dc35985ec9593) (w 0x108c0968bdf115a 0x2f5c29f80f1080e 0x3a5c1c4fb0a96 0x23645cdc1230236))) (q (q (w 0x1e5c27d854b17ae 0x2e0c3cb4bdd90ce 0x2e5422f889117ba 0x94c180445f9316) (w 0x262e4dd879784aa 0x7f43bb82530535 0x14441f285c90e4e 0x262c09380f301ee)) (q (w 0xb6c5ce89e50466 0x1ca24c5c17502ee 0x171409380f70032 0x1adc17e809d0b86) (w 0x1ddc3bc83370e7e 0x2ef414d8bbf16ea 0x67c0fe40198466 0x1e0c09380f7000e)))))) (q (q (q (q (q (w 0x94c1ae8b750602 0x159400c822104aa 0x18c44768b9f0d92 0x95417d409d8466) (w 0x1abc17b81f30b87 0x1b8c36e8b2b0462 0x2ef45ba84f885ef 0x1dd436586e10032)) (q (w 0x18c4119829b177e 0xd74394878089f3 0x1abc0fe86e1033e 0xc0417d812701ee) (w 0x88412a825316ea 0x27423084f90b8b 0x262c5ce82f70466 0x27616d817702ea))) (q (q (w 0x18c427789b7097d 0x1ea43d986dd0b26 0x2efc3ba877b0d96 0x1b8a17bc48f0536) (w 0x1cfe31985938462 0x1e0c1ee87af097d 0x2e7c277835d0a16 0x1de62cf848f11da)) (q (w 0x1ea631883e31329 0x1cfc17b82210ef1 0x12fa17bc7a90b3e 0x142c3b883dd0f66) (w 0x23b45cf84ef06a2 0xd445d94779891e 0x9f43bc859e8f5f 0x2f543d4873f05ee)))) (q (q (q (w 0x1de65d284be85ef 0x1b2c3d986dd0c62 0x1cfc14d8bbf0ef6 0xd724ddc59f091e) (w 0x1bc25f87b10efe 0x123c16d8b9f025e 0x2e0e0c38b6e8eff 0x1b723bfc77f0b3d)) (q (w 0x2e56318846f13ce 0x1cfc4dd82210efd 0x1dfe04e859f172a 0x123c3b887b30ef1) (w 0x9f43d7859f172a 0x1de604e873f0efe 0x3c440f8bd71039 0x1de403484b9025a))) (q (q (w 0xb6c04e859f05ee 0x13e204ec45f0672 0x1dec3d984bf08c2 0xbde39f829b1762) (w 0x173a230c73f0b89 0xbec0f981cb178a 0x1dbc5de86b109ee 0xb2425386e10032)) (q (w 0x2efc17b87770d96 0x1cfc230829b1762 0x2e745ca817502ee 0x2742cd85991316) (w 0x6619c82db08be 0x294a04ec03b0bd9 0x173214dc25704a6 0xf8c59642f78b72))))) (q (q (q (q (w 0x17a21f1c50d0a22 0x20aa22fc493092e 0xe404e446186da 0x13de5e58856813b) (w 0x11bc1f344f990ee 0x1de61bd82fa8b8b 0x172a3bdc6610d4d 0xdb44ea477f8b72)) (q (w 0xdb43d6498b862a 0xf2a3d6c86710ae 0x48418949bb8726 0x1c343888874973f) (w 0x22bc38a8876978b 0x2dc427c4bc5978a 0x1c223d6cbc50f5a 0x2f7e4568bdd8cc2))) (q (q (w 0x19545a94be3915e 0xe5c5f18be58e12 0x2f9e386882897c7 0x18345f4c4230bf9) (w 0x13ec2934beb8cc2 0x2fbe037844497db 0x11125f8c9e70dbd 0xb40074bf3894e)) (q (w 0x2fde25c844697eb 0x280a00cc0191049 0x8cc2c94bf980b2 0x1c2c33087208b27) (w 0xf545f64bfb8e0e 0x67c031820097fb 0x30060fa82fe97ff 0x207a601c0e9001d)))) (q (q (q (w 0x4bc037881d174e 0x4ac0788546980b 0x4bc02c83e2980f 0x167c2cd848f17c2) (w 0x1b345de86e09813 0x1e943b7876916da 0x111c253841b0f3e 0x2ec42e486310886)) (q (w 0x5dc0e681c70396 0x1bc100819903fe 0xcd417e8b9c8837 0x1ca411c878106ba) (w 0x1ab427886dd0dc2 0x164093850d0d6a 0x1b365ff817705b6 0x2ec45b6c5c90a21))) (q (q (w 0x8040cc81ff038e 0x161a366c6cd173a 0x30362928c0b88fa 0x2462607c66712f9) (w 0x3012608c3710c86 0x30264ff8c059812 0x150446c8ae316bd 0x207c27d881d0a96)) (q (w 0x1b3416d8b9d0836 0x64602817705b6 0x1eb45bd8be28033 0x5dc19c8019178a) (w 0x23ba00ccc09180a 0x6441243398e1a 0x11bc23888b68033 0x1e9c3e586348837))))))) (q (q (q (q (q (q (w 0x1eb623889308d9b 0x173a5cec6c90dc1 0xa1c3b84be3833e 0x79c2ff4c0584fa) (w 0x644104c098cca 0x304e3868c108033 0xe4c56482b115bd 0xe3c1e54ac98e2a)) (q (w 0x1afc2fe4c15862a 0x183421186610a8e 0x306635c870a982f 0x304460dc9530e0d) (w 0x151a60ec6cf0e1a 0x13bc2854c1f89f6 0x1c5445c8ade9843 0xa9445c8ac49847))) (q (q (w 0x110a562c7150562 0x12542f64c2587c2 0x309e0e685b916a6 0x2b1430686611469) (w 0x2ea2614c7150cc2 0x3025d4c54b09f6 0x100a0b0c0c702c2 0x30ae291852508fa)) (q (w 0x161a616c00b01c2 0x1b4c3794c2f88d2 0x30ce247859a9863 0x2ce44be827515dd) (w 0x190c3794c359822 0x110a61bc22b130e 0x6642e84c3987aa 0x148c4b485249877)))) (q (q (q (w 0x1c0c35c85fc92d3 0x30fe1d28ade987b 0x240a540ca810a8d 0x189c3424c418242) (w 0x311624e870a9887 0x29d451e827513d5 0x29d60c38a3d95e6 0x8aa25ac4b50b3d)) (q (w 0x1672579c2b1054a 0x304445c4c478972 0x312635e82ee9823 0x312e07884070a8d) (w 0x31362a386bf0c01 0x1fb24cac6271329 0x13ec46c4c4f94ea 0x314e36486dc98a3))) (q (q (w 0x151262ac359076d 0x3846014c578846 0x116401084509807 0x316e070852498b3) (w 0x19d2593cb2705d9 0x2ce44be8c5d84ea 0x3186281800e98bf 0x194a631c2cd1881)) (q (w 0x160446846538cce 0xe943824c658c82 0xe7c53c4c678cd2 0x29e60358bf6873f) (w 0x129c22084930b39 0xa6e14d83b497ef 0x31a61ec86310b95 0x31ae15682a10455))))) (q (q (q (q (w 0x1672636c47f0805 0xf420b445f88be 0x31c63cd87ca98df 0x31d631a8c7387d2) (w 0x852619cc330b3d 0x74417d4c7780aa 0x74c17f4c7986fe 0x1db43978b4518f7)) (q (w 0x12342f44c7d8ee2 0x117e22f8c7f8922 0x30a640c7cf0cb9 0xeda641c0c50036) (w 0x76c185428b8516 0x321e1f28510990b 0x1aac38586550bd5 0x1b7a644c6e10d8e))) (q (q (w 0x12742194c8b86ae 0x11aa647c5f3191b 0x324e2bd8c918aea 0x119c2c24c958a42) (w 0x1f1431a45858b16 0x6c053458b8e5a 0x16ca00dc0c3018a 0x9cc05a4c978982)) (q (w 0x29a139c16902ce 0x31411f8023090a 0x1fc0074023817e 0x22c071814e9933) (w 0x22e41b58a4a9937 0x1c643784a4b8e2e 0x327e2be8528993b 0xee2650c63b0de1)))) (q (q (q (w 0xf7428843b98726 0x32963138bf09947 0x19845624ca787ba 0x32a62a888d2958b) (w 0x1aa2549c0431525 0x10c0a54cab8c7a 0x4542a04cad861e 0x32c60788532995f)) (q (w 0x2b541e5868d06c5 0xee2346ca070cd2 0x1c4450343b98e22 0x32d625b859c9967) (w 0x1a1265bc083029d 0x12f42cf4cb9897a 0x32f6085814c9977 0x17a265fc0770302))) (q (q (w 0x3a660c6570816 0x9ac15f4cc3820a 0x331645c83cc857f 0x10342204cc795d2) (w 0x524020814e9993 0x2b1e1fa8ac69997 0xfa6391879507d1 0x5b2666c4fd0a4d)) (q (w 0x19545104ccf816a 0x18fc0dc85d899a3 0x335625b859899a7 0x2aca66bc5bd0bb1) (w 0x4740074ab384ea 0x336e27d854299b3 0x1a32563cac70a51 0x1340f6468d9822)))))) (q (q (q (q (q (w 0x195413d867e9823 0x2e3e11b8b8e99bb 0x337e07a80f90e65 0x33863d58463160a) (w 0xf22671c7590f55 0x5ba672c1871686 0xfcc2904ce782ba 0x15545634ce98aaa)) (q (w 0x29ce0358a72958f 0x7b2563cac705dd 0x13643544ceb84ca 0x29060358a4099db) (w 0xeda677c58d0b35 0x16ca678c3590b26 0x1432679c54f09b2 0x3ec29a45658aca))) (q (q (w 0x33de2de86c499eb 0x148a58fc357163d 0x2fd267cc5210056 0x33ee17982ed05a2) (w 0x149a67ec1770251 0x19a43844cff99f6 0x1c2413b816c9a03 0x239e2ab88e69a07)) (q (w 0x341626c854f0b55 0x19b4683c41f0bf9 0x342e33087029a13 0x343627d854d11a5) (w 0x1c22687c4c708d5 0x1c4c4b34d118cce 0x345612381be9a27 0x52268bc2b71279)))) (q (q (q (w 0x60c0a74d198306 0x347604a814a9a37 0x1bca68fc3f30a49 0x348632486cf06de) (w 0x5124b7c18112dd 0x1492691c181011e 0x148a692c52308fa 0x10a429f4c0d981a)) (q (w 0x34a614783b49a4f 0x16ca695c57b0a51 0x13c2a04d2d8312 0x11fc3274d2f8a7e) (w 0x34ce21585449a63 0x151a69ac3571179 0x1342a14d37823e 0x34ee035812c9a73))) (q (q (w 0x31763818c5d0e0d 0x34f603e83270431 0x34fe27d854b1719 0x52a6a0c42b0a8d) (w 0xf221e3c147078e 0x109c22b4d439172 0x351e35d8d2e9a8b 0x1c746a4c1910b5d)) (q (w 0x51c19180ee9a97 0xadc3544d4d829a 0x39c1f985289a9f 0xb4428180da9aa3) (w 0x30c206dc10901ba 0x99c3524c318c76 0x34ce0898d329aa7 0x246a4a1c08b1285))))) (q (q (q (q (w 0x934328491b8226 0x355e27f8d1e9aab 0x51a6acc5bd0bb5 0x1b542b94d5b80aa) (w 0x357e24d87089abb 0x11e429086bb0de1 0x108c3014d6188ea 0x35960c885b29ac7)) (q (w 0x1a0a4d8c3591361 0x19426b3c2950976 0x14046974d698496 0x35b614886829ad7) (w 0x244a6b7c35705b9 0x2543ee49138a06 0x35ce26186a69ae3 0x167a61ac70d1869))) (q (q (w 0x11424b9c12f12e6 0x1074261861307e6 0x35de0ca85de9aeb 0x187a6bcc66b0d41) (w 0x107c22c4d7b83e2 0x35fe219853e9afb 0x24fa6a8c5591aa1 0x150249fc0e70a9a)) (q (w 0x1afc2eb4d818a02 0x176c68a85d69b07 0x136422d4d158d7e 0x361e06f8d569b0b) (w 0x4446c4c07f0299 0x32b60888cac9b17 0x24ba6c6c3a30625 0x1c343784d8f8e32)))) (q (q (q (w 0x19726c8c6cf0c76 0x15f42904d9384ba 0x15f438788d09b2b 0x36660f1830e9b2f) (w 0xbba6cdc0e705dd 0x3741774d9d859a 0x2540a64d9f8366 0x35c66b8814a9b43)) (q (w 0x6fa6d1c655140d 0x6cc6ce4245848a 0x62c2d84da5862e 0x36a64c48d8c9b4f) (w 0x17b42f481c50caa 0x36b61ab83b29b57 0x194a043c08708a5 0x194e3898465098e))) (q (q (w 0x36be06e80e3001d 0x15142a0842d18c1 0x6cc16782ea98c3 0x249e14e89269b63) (w 0x116c24e8045086d 0x19843014db388a2 0x36de01681be9b6b 0x17a42f6825d03a9)) (q (w 0x36ee2de89469b73 0x1672561c4c51585 0x2dba6dec445024e 0x62c58b4dbf8316) (w 0x9340614b178e2e 0x38439a4dc18482 0x14044af473589fe 0xd140ae495f8aee))))))))) (q (q (q (q (q (q (q (q (w 0x1304266846a9b87 0x371e4a98a069b8b 0x372607d88cb05f9 0x1bc4125833f0455) (w 0x4341884dcb8dea 0x1f4e3e982de9b9b 0x53a6e7cdc302cd 0x8526e8c0950ab2)) (q (w 0x374e04281ad0556 0x375608a85510a89 0x36ea6ebc64b0bb9 0x15ec48b4dbb8c16) (w 0x3fc5c981a6922f 0x1dc43b6872f0eb2 0x376e11b86e29bb3 0x9de13b84a10ce9))) (q (q (w 0x37761ad8ddb05b9 0x1a8a6efc48d0831 0x3a45834de188ea 0x31462a58c50960f) (w 0x297a6f1c55911b1 0x1b0c1774a5f83ce 0x379e0dc89fc9bcb 0x37a627d854b1a3d)) (q (w 0x281a6f5c37b1671 0x5e42cf4ded8cc2 0x17e42a34def897a 0x16f45f445f98d8a) (w 0x37ce32a87089be3 0x151a6fac47f0801 0x37e63858df78d76 0x350a6fdc36b1171)))) (q (q (q (w 0xd946d84dfd8306 0x22e45314dff8642 0x298e6638ae913d6 0x19f2663c97b0cb9) (w 0xfcc2934e018caa 0x35ce3338d729c07 0xc2a702c4790bad 0xd344ad4e0785a6)) (q (w 0x3826086814492b7 0x5240a280950ab9 0x38361a683ca9c17 0x149a707c40d13b5) (w 0x15542da4e118d76 0x9043274e1389b2 0x385e0bb83b69c2b 0x1002489c1091225))) (q (q (w 0x137c2d94e19805a 0x1b1c38344df831e 0x121e2438d549c37 0x34826aac54f15c5) (w 0x1c346f64d218e22 0x361e2ac8d869bdb 0x1f6a489c5531225 0xc5c58447db8aaa)) (q (w 0x2e0e15d8b829613 0x250a6b0c4771ac1 0x152c6ba49438ab6 0x367e1928d9e9aeb) (w 0x2bda3e1c5550f85 0x154c48d4af78d9e 0x23ae5e288ea9c3b 0x2aaa3ddc7110f75))))) (q (q (q (q (w 0x1c545314aab862a 0x30be2328c2e94c7 0x2b1a346c7150d19 0x11942734ac793f2) (w 0xb446cf44e789d2 0x30b627f8c2c89d3 0x20126cfc19d1229 0x215a4bfca4f12fe)) (q (w 0x68c1704a4f8242 0x3886387897c9c3f 0x1f2a711c1cd05fd 0x19544de4e258f66) (w 0x386623e8e18937b 0x389e27a80f50a69 0xcdc17d4e29881a 0x278c2f54e2b866a))) (q (q (w 0x38b612b825513c7 0x17a2717c07d001d 0x38ce2dc8e31881a 0x14c422084eb1639) (w 0x38d607d812a963b 0x1be271bc6cf0d89 0x11aa71cc64306e2 0x38f62bb8e3b8afe)) (q (w 0x38fe26c85550b55 0x143226fc55109bd 0xd40ea4e418d62 0x391607a85329c87) (w 0x391e03e81e1042d 0x1642724c4131301 0x172a725c76f0f7a 0x393635883d90c52)))) (q (q (q (w 0x300c293844b0a45 0x393e28085468897 0x394607e82cb05fd 0x197a729c9cd0a15) (w 0x1d540d44e5584ba 0x32de0718cb69caf 0x396608480dd0291 0x396e2ab8191029d)) (q (w 0x84272ec92707a1 0x27ac4938e5f84e2 0x2c1c45c82cf1312 0x2240d882f306d6) (w 0x149a4c4c32301ce 0x262446a4e618b0e 0x3c03e89609cc7 0x262419180e709d2))) (q (q (w 0x7744f54e659cc6 0x1f40a283c10422 0x39c17782d1001e 0x2582733c9890646) (w 0x2586731832301ce 0x180a730c4031cc1 0x1bec3624e698cde 0x209c31382f68df7)) (q (w 0x39a441284611052 0x398423284310e2a 0x1cd40ac88b907a2 0x81c03e800f09fe) (w 0x249c4b0813f041e 0x3994733819513d6 0xdac1b683651cc6 0x15644c4832301ce)))))) (q (q (q (q (q (w 0x19bc38544618a9a 0x6ac14e8dfc92c3 0xc8c073846105e6 0x398608581449bfb) (w 0xbb41678dfd0455 0x118419182f30356 0x774108446181ce 0x26364c68a6a9bfb)) (q (w 0x34f64c48d3d001d 0x398e1e0820b029d 0x86469e80951859 0xc8c2308e630366) (w 0x37f41154d3d81ce 0xb44007807d124e 0xbcc177836b06ca 0x37f64c4832301ce))) (q (q (w 0xc8c07382071a35 0x332a103cdfd08c2 0xbb4168800f0306 0x11844c4832301ce) (w 0x34f41078d1a9313 0x11846fe82071312 0x1812103c32301ce 0x12e44414461948a)) (q (w 0x8dc31b4989897a 0x18de35885cf0b96 0x143428883df1659 0x9743414a458c5a) (w 0xe5c3834d1b84a6 0x1a0c1198b649a7b 0xd643704dfd8cfa 0xa2e0b9828a9cc7)))) (q (q (q (w 0x39960708af91859 0x399e02680510a89 0x39a602080450a89 0x21a735c4231491) (w 0xb1416f408787ea 0x1354264846a9cdb 0x13563878bca8993 0x75a737c6bf0a4d)) (q (w 0x37c2738c72f0eca 0x10442f64df18c12 0x39d625b887a9ce7 0x16f40f1860b0bfd) (w 0x221425c87f89cef 0x91c11d86a29cf3 0x1cde39187369cf7 0x1d8c0ea4e7d80ea))) (q (q (w 0x12dc34141d58eda 0x129c20484409cff 0xbfc35985ea9d03 0x46c2a04e83839a) (w 0x6741704e858a06 0x24d649a8cb29d0f 0x2b3e4088acf1009 0x3a2606c856f02b9)) (q (w 0x1b0c08a831d0619 0x289e08a8a269d17 0x3a3663084330a89 0xb72747c3231935) (w 0xc5c4ea4e918342 0x79421686009d27 0x163c2c687aa9d2b 0x2bec0ed899a9d2f))))) (q (q (q (q (w 0xc64558499b8622 0x254c3854e9981c6 0x3a761eb89809d37 0x39474fc5590a51) (w 0xc5c5834ea187ea 0x3a8e0748526960f 0xbf2536c1c514d9 0x1812752c2c301f6)) (q (w 0x181c2ff4ea7838a 0x3aae0378e349d53 0x29ea69bc42d1a6d 0x4541874ead839a) (w 0x3ac60e682fa9d5f 0x3ac2759c1cd03fd 0x5d465d4eb18586 0x3ade0ba859e9d6b))) (q (q (w 0xc3275cc62f1261 0x7fa608c30b1822 0x39472d4ebb80d2 0x32e63138cb89d7b) (w 0x3afe024804d02d9 0x3b0617f86b519e9 0x36dc2eb4ec381f6 0x13d435b4db78bb2)) (q (w 0x3b1e07e85329d8b 0x3a764c1150299 0x33d2765c02b019a 0x33e2766c0fb16f2) (w 0x1da2767c57d09f6 0x3a42768c761046a 0xc7c6e64e9186aa 0x3b4e166830a9b9b)))) (q (q (q (w 0x3b5611a82390b99 0xc4276bc10f0289 0xb1c59b4ed98242 0x4842a24edb858a) (w 0x249639389249dbb 0x29fa39bc73700e5 0xed253fc41501fe 0x1d643b64edf82ee)) (q (w 0xc42771c1a51dc3 0x43c2a24ee5822a 0x3ba60e683009dcf 0x34e2775c06f0401) (w 0x271c32e4d3980a2 0x3bbe02884329ddb 0xbda778c6591261 0x3bd63138ef3833a))) (q (q (w 0x12dc2068dbd0a6d 0x36e439787649b7b 0x3bde0ca82e28ecb 0x3be631586291261) (w 0x6140878a7118c1 0x3bf6275850c9df7 0x2d1277fc04b0865 0xa40df4f0180ca)) (q (w 0x3c1616282dc9e07 0x3082783c3dd1669 0xb1c5aa4f0987ba 0x67c1f285ce9e17) (w 0x73c20a8abe9e1b 0x16c39387769e1f 0x39b2788c29900ca 0x1bc0954f1386a6))))))) (q (q (q (q (q (q (w 0x3c5e03784469e2b 0x1ca278cc4db0b59 0xec278dc76d0396 0xd4c36f4f1d8522) (w 0xc5c45a4f1f8d96 0xd6414683b09e43 0x1a0c119867c9e47 0x36b60bb8dac9e4b)) (q (w 0x3b02793c3d90881 0x3ca607d8037006a 0xeca795c7690ec1 0x124c2204f2d86f6) (w 0x4845424f2f891e 0x3cae79581d69e63 0x346a799ca2b02d9 0xd3445e4f358976))) (q (q (w 0x3ce60e285ee9e6f 0x3cee396877d06bd 0x1a0a79ec58d1261 0x16342314f3f84c2) (w 0x3d0e07f87289e83 0x17aa53fc1d314fd 0x52a7a2c25904c2 0x73c7394f4781ca)) (q (w 0x3d2602a8c389ce7 0x268268ec5531a39 0x26860ce83dd0f7e 0x24027a5c2390d09) (w 0x10ec285490187ba 0x34a60bc8d289e9b 0x4aa7a7c04b02cd 0x1a0a7a8c05901f2)))) (q (q (q (w 0x392a7a9c497091e 0x13544094f5598a6 0x3d6600b82009eaf 0x2ce27adc0ff0e65) (w 0x105429a4f5d8e1e 0x1a127afccdf0e66 0x363440c4f618c5a 0x377e6ef85309ec7)) (q (w 0x19841d187130e11 0x3d9e1d18dec9ecb 0x3da640c8a151035 0x3dae43784d510ad) (w 0x7f4100825303b1 0x3dbe0e28d8c9edb 0x219c7b8c2cd1b19 0x3dd636586de9ee7))) (q (q (w 0x215a7b4c3a71ed1 0x6f40074f719ee2 0x3806700870a9eef 0x10ee00a843b07d1) (w 0x210c42a84d51099 0x3dee26a88229ef3 0x3df61aa81a105c5 0x3dfe33783a5140d)) (q (w 0x11427c0c4d510b1 0x25f27c1c60d09b2 0x2b0442c4f858cc2 0x3e260d481fa9f0f) (w 0x2b727bac3511ee9 0x3da440b4f8b863a 0xf4c6fd83d09ed3 0x3e362de86009bf7))))) (q (q (q (q (w 0x20627acc0151eb1 0xc744aa4f8f9582 0x3e460f4860092ab 0xe3e1c5838f0455) (w 0x3e4e054807700a5 0x19f27cac7611ed9 0xb8a7cbc48d092a 0x1ee27ccc19706aa)) (q (w 0x2a40294f9b92a6 0x7fc12e86809f3b 0x198456c46818502 0x134c2354f9f8c0e) (w 0x5227d1c4c71f43 0xa043b64fa5863a 0x184c2ef4fa78512 0xd4c7824fa98c76))) (q (q (w 0x179e2f3867c9e0b 0x1034231876703b1 0x3da440d4fab8812 0x204c56a88e49ed3) (w 0x3ebe37785dc9f5b 0x1b8a7d8c19b1229 0xcec35b4fb388e6 0x1abc36e433b85f6)) (q (w 0x3ede19182f29f6b 0x7b27dcc9531671 0x3bdc5764fbb8092 0x3ef631d892f069a) (w 0x2b7c4be833f1265 0x1b3c5478fa90486 0x3f06368846a9f7f 0x3f0e38c871b10dd)))) (q (q (q (w 0x9127e2c4d51031 0x3f1e2ee8245804a 0x21c47e4c393172d 0x2cdc2f54fcb90c2) (w 0x1c44387886e9f9b 0x3f46388881a9f9f 0x1ada7e9c0fd0a69 0x198475445678ace)) (q (w 0x7342f746b78b7a 0x21143678a4c9d53 0x1ae42eb4fd59086 0x3f6656088029faf) (w 0x3f5642287111fa9 0x175a7edc66f1c41 0x3f45b94fdd8c0e 0x5c00a81fc96e7))) (q (q (w 0xf327efce510e66 0x292e19181911496 0x1a127f0c649037d 0x73420c4fe38522) (w 0x1acc3bc87089fcb 0x73475485ed0caa 0x3f762de8fdc9fcf 0x6a219dc2c90675)) (q (w 0xa043424fe9846e 0x5227f5c67d0cbe 0x3f6442b4fed9986 0x60c0c5880a9fb3) (w 0x3fc638f8aaa9fdf 0x1b8a7f9c37f0ee1 0x29663138b2b14b2 0x1b7a595c03303fd)))))) (q (q (q (q (q (w 0x23dc60d4ff58d5e 0x1f747044ff78d9e 0x1f823eec319059a 0x2b2a704c81b030e) (w 0x3fe638f82b715d2 0xa7415489eb1989 0x62c4114cc59bf6 0x3fee31f88b89bf7)) (q (w 0xf341e982a91171 0x15e02b84449ffb 0x177a7ffc28502f5 0x400630a81af0c7e) (w 0x1c1a801c3a31335 0xe8c48190058d7a 0x3ffc3b65007821a 0x254c56f4fff8ea2))) (q (q (w 0x1eec1678926a013 0x1eee1b682f305da 0x24f47fe8367124d 0xc9c388900b8306) (w 0xd9c45c8e5ca01b 0x39763888ffd06de 0xf4c1e6838b124d 0x2b544938b1a8717)) (q (w 0x2bba1c5c38b06ce 0xe946804b1b98ce 0x5b2807c98718cf 0x2c608580b11b9e) (w 0x1af416789330e15 0xb4c0af834a9b9f 0x36e24cdc99b0456 0x18cc3715011813a)))) (q (q (q (w 0x404e1ab86e28c67 0x356280ac6af05b9 0xd543b84d598c16 0x45c0075017869e) (w 0x406e80a86e0a033 0x38ec6e5501d8b92 0x388459c866f0cda 0x1f8271dc70f0d9e)) (q (w 0x191c235501f82e6 0x408e2078534a043 0x40964c383a51671 0x340a813c27702d9) (w 0x1c347df4d03874a 0x25861d289609f7f 0x1a1433e82830cbd 0x340e6818aeea053))) (q (q (w 0x208a811c0ff2045 0x6043f0502b830a 0x1c348078338a05b 0x40be1a883b2a01f) (w 0x2502642c9531909 0x11a467349418222 0x200a818c2770cea 0x40ce40088131f92)) (q (w 0x20ba81ac4d51055 0x219a81bc84109aa 0x3a4a81cc8571cba 0x2854488503b8366) (w 0xa74154899a9223 0x1c0a4cdc3930796 0x1fa281ec437093a 0x6ac749503f897a))))) (q (q (q (q (w 0x14a749cabd06e2 0x254a057c1dd015e 0xb3448850419356 0x3c450a880301e2) (w 0x3f167e2882a9223 0x24b2821c40d104d 0x1c4c457504584f6 0x186435350478e1e)) (q (w 0x1f4057504989b2 0x412e0c787e0815f 0x3662826c6590d05 0xa0c1da4d99859a) (w 0x9640eb504f86fe 0x414e7288b7320a3 0x412282ac0cb001d 0x36ce15b86191b66))) (q (q (w 0xe2a824c34b0455 0x398282bc71d0316 0x1f41084e6180fa 0xf7c74e505983ba) (w 0x416e11783b69d3b 0x16c282ec9531b99 0x3f5a82fc719098e 0x3f5e65086150c76)) (q (w 0x69a830c2370d09 0x6140a45063846a 0x8e45d75065821a 0x419e0d789fc975f) (w 0x2772332c6650bfd 0x19ac35249dd82f2 0x41a638c8ca08cd7 0x281a4fec9fd0455)))) (q (q (q (w 0x2a644fe4a078e1e 0x86c13289871b62 0x409417949fd842e 0x279e4f38a169533) (w 0x37d24fec1b313f9 0x36c62ed85d90056 0xbb417982cf1241 0x19640e885ea9243)) (q (w 0x3ae63168eb89beb 0x39c27a7c04f1e9d 0x124433f50259a36 0x19cc38544918d0a) (w 0x41b60b98d3aa0d7 0x388261fcc3f15dd 0xfbc2ef506f8cda 0xe7463550718c7a))) (q (q (w 0x1eec09d8ffca0e7 0x1084235413b86da 0x41d602d812a9ffb 0x115c22d8499086d) (w 0x41e632a8602a0ef 0x1c2a83dc66d0861 0xc4283ec16d04ee 0x41fe0f18e770dfe)) (q (w 0x3a840c0171669 0x9940f74a5794ae 0x421610d82172107 0x143a843c1c505fd) (w 0x9645de50898b8e 0x3a94846c2ff2117 0x377e6ef8598a11f 0x16d24bac17312e9)))))))) (q (q (q (q (q (q (q (w 0x133c354509189a6 0x1542038454a127 0x425e083830ea12b 0x260a724c4151c91) (w 0x101c83c509983a6 0x6bc1558210a0f3 0x1a0a82ec08f20ba 0xd540d3509b897a)) (q (w 0x69a84ec2df05c2 0x1d5c39c509f9dc2 0x428e2528440a143 0x42961be837f1305) (w 0x24627f9c37d1fe5 0x8d479d50a78c92 0xe2c367899a9e77 0x12e4222438b8636))) (q (q (w 0x3f6c2bb8dca9337 0x38ee3678b391c76 0x2a8a768ced103ad 0x348445c50a98972) (w 0x27060ba89c0a157 0x427a5eac17517a9 0xd3417150ad846a 0x42c61388310a15f)) (q (w 0x1f027e0cfc11465 0x2bba4adc2e312b6 0x2ce41d28987214e 0x42ce32188b8a14f) (w 0x176a85ac243037d 0x1a827f0c5d71fc2 0x2b143308ded2166 0xfdc0de85daa167)))) (q (q (q (w 0x402e193900aa16f 0x17fa659c66f1965 0x22e465950b98cde 0x415a659cad506de) (w 0x418c45e50578636 0x30c45795063922a 0x8ac4eb90b89863 0x263e1f7898e93af)) (q (w 0x1a8285cc6430455 0x290a85dc643047a 0x198c6834a43854e 0x1ce0bc80729a0f) (w 0x41e285ec2430bb1 0xe7447c5079838a 0x335e3038cd691f3 0xaf285fc4c10b55))) (q (q (w 0x9a606380bf04d2 0x532860c4ad0b39 0x16409650c3821a 0x431e23c8a32a18b) (w 0x1bc2864c33f06e5 0x132464150c7a18e 0x433602e89d8a197 0x297a867c283202d)) (q (w 0x195c77850d18cde 0x4348138a189de3 0x65c16e50278746 0x3642b78506a1a7) (w 0xb4c4cb834b01b3 0x435602e81fe8adf 0x2c1a735c54f1cd5 0x15345134b07859a))))) (q (q (q (q (w 0x3a661668e98944f 0x2502767c5491d9d 0xc5c6cc4941863e 0x41c630990709b33) (w 0x303a723c31f1c8d 0x1c4c26f4c0f8e1e 0x34f638b8d3c89bf 0x341a3ddc3210f75)) (q (w 0xc846624d078c1a 0x42ce38a90b2998b 0x2c2525c7171495 0xc847fc40b1801a) (w 0x417618f905c9ff3 0x414a716c1d11c59 0xc9c09d5053800a 0xe2e388838a8277))) (q (q (w 0x10ea7d5c40f1f55 0x154477d443b806e 0x2c623480b09df7 0x4ea7fcc18b1ff1) (w 0x1c3c71d413b8e22 0x2ce47ed8dca9c77 0xe941ce8c369fb7 0x16aa86cc6cf21af)) (q (w 0x1b4c85c50db8aee 0x115285cc6f50df2 0xdec75850dd8842 0x1bcc70a83d2a1bf) (w 0x438635e83129c2b 0x199c6b990730e11 0x2e1e5c38918a0e7 0xd2a871c66d1585)))) (q (q (q (w 0x271c32f434b82b6 0x43960cd82e0938f 0x20a2873c1770ff5 0x15422a50e9896e) (w 0xda452a50eb825a 0x41ae1d2906aa1db 0x1c22877c083028d 0x261c49050f184ce)) (q (w 0x436e86d846a9243 0x1002683cd0708d5 0xc32224c44908ea 0x90c6db50f38d82) (w 0x400a6dbc5bd19ae 0x80c5815003863e 0x18ec66b870d0d6e 0x43418f90f29607))) (q (q (w 0x9ec4dc86a8a1eb 0x303c23550f7876e 0x43e62bb857f181f 0xe1e4c383870455) (w 0xb7a87dc9530625 0x25444150fd869e 0x6744ad50ff9022 0x440616382e092b7)) (q (w 0x3df417181a30fa5 0x15f40b885ae9efb 0x15e42c0846aa207 0x441e65988e4a20b) (w 0x2844884c0290a51 0x3d9c447510b87fe 0x44365e588189ecf 0x274e36789d311a1)))))) (q (q (q (q (q (w 0x3d47b3858d1699 0x4a42cd859f00c6 0x2d362768f51025e 0x11ac1d1866d0e15) (w 0x2d34887c5810af2 0x1f0441246e58dca 0x2d363128649102e 0xb7c4228b5d10a5)) (q (w 0x2d3437b834d0e1a 0xe8c18682c10d7a 0x3c488686e51f36 0x1c4440a83310252) (w 0x2d1a372c819221a 0x2d362cc8ddf09e6 0x27fa6efce971195 0x1b96372910d0e22))) (q (q (w 0x1fea7cdc1e70455 0x433c1da46e58dca 0x66c7b650cf8766 0x1b963728f7aa223) (w 0x2062889c19b0e5d 0x2b40b646e58dca 0x16f43048976a22b 0x191c1fc85dca22f)) (q (w 0x8dc1178684a233 0x99e133822aa237 0xedc097827b18ed 0x44760bb882298ef) (w 0x1fb263bcef718ed 0x65410a82ab1bde 0x1b0416982e113ae 0x78c7b38d8d0582)))) (q (q (q (w 0x90488286f69def 0x275c3368195042a 0x1b0416988c305c2 0x363436781e30582) (w 0xd3463b4f6783c6 0x3c402a8ef71ece 0x78c0bb8129025e 0x1bda63bc4ed1046)) (q (w 0x91c2b089690af2 0x3c0758215084e 0x1543f28dd30556 0x275c336812f1bde) (w 0xb4c16a88c3128e 0x78c29586c10d86 0x214c27688490d9e 0x854121884d02ee))) (q (q (w 0x37bc02a87e50556 0x1b0416989d7025e 0x214c0bb89c91b1a 0x78c3868c77109a) (w 0x167a4a3c6e51796 0x65410a82ab207e 0x1b0416982e113ae 0x3c402a8d8d0582)) (q (w 0x1b6c5e28129025e 0x211443789ff03c6 0x251e3728bcb128e 0x251a4b4c57d103d) (w 0xf6474b494789aa 0x14bc03287290882 0x4a409780f501f2 0x31de0bb84b7196a))))) (q (q (q (q (w 0x2224445888f10f2 0x33e463686f69ba7 0xb7c1a6910f0a42 0x1b3c6c682c10d86) (w 0x3c488e812898db 0x213a636c1e318da 0x2134429884718ee 0x14ac2b08dd318da)) (q (w 0x405c7be4c6d89da 0x183c26a8c6c98ef 0x251c372860b0c22 0x387c1f08948928f) (w 0x39343d549498346 0x2c162998b0509e6 0xe2a4a3c9471035 0xe2e37289471966))) (q (q (w 0x19045c686bb1939 0x1b3c3878fda8dcb 0xe2e1c58818928f 0x1fea636c74702a9) (w 0xb4c189438b8716 0x16c7684c9d92a6 0x38d445e833504b2 0xb0c48a82fd05fe)) (q (w 0x25a44a34dd381f6 0x13b407d8cfd109a 0x374c768c84512d3 0x116a6e9c1f10bc2) (w 0x18444344ef789b6 0x71402a83ab042e 0xbfc71a8129117a 0xb0c48a81951d4a)))) (q (q (q (w 0xcac6e98ed101f6 0x3caa6e9c38b05ea 0x9647948235066a 0x3a9417f8e35117a) (w 0x3b4607d82c3122a 0x3b426e9cb7d1ba5 0x3ec16189151802 0x1c446598a3e9803)) (q (w 0x1a43f28969108a 0x4a40b88c01105a 0x17846e9832d1c6a 0xe2e1c580fb05ea) (w 0x1f961aa905b05c5 0x1fea4b4c57d220d 0xf429b438b8716 0x16ba51fc0ff05fe))) (q (q (w 0x30062be85951fde 0x11aa271c4c909c5 0xfe42354cb38932 0x3ca60bb83b29ba7) (w 0x4b27b3c7271f29 0x1e541f54f7d82e2 0x3f6e23784429f2b 0x37627f7c0f92189)) (q (w 0x208a6ecc19d032e 0x3dec40c496992d2 0x251e2be89469ef7 0x374a6ecc2c31bb1) (w 0x195450c503f8cda 0x43161a08372a0b7 0x443e0138021017d 0x12ec02b511d8806))))))) (q (q (q (q (q (q (w 0x447e279853280af 0x3f8a763c4f51d8d 0x1bc42da8625094a 0x448605480be8b6b) (w 0x448e23a849b08d5 0x39825c9c0ff1725 0x15f42d74e61864e 0x614892c7190aae)) (q (w 0x44a60ce82e2a24f 0x3652895c1e31b99 0x23ec0a74d958806 0x294247dc05500da) (w 0x360c68f4a518c4a 0x360e31d83f30c26 0x44b62bc84fd0a41 0x3a897c10d11fd))) (q (q (w 0x37cc51d513181be 0x388e1618e22a267 0x2b54235857911c9 0xe5c38486690cce) (w 0x3cdc48c513598ca 0x2ce41ce822b0c86 0x44d427b513798ce 0x36da89cd13709ef)) (q (w 0x2a2a6dbc63b0c0e 0x3f7c3eb513b839a 0x3ec711513d8cba 0xadc19083caa27f) (w 0x450e07d89c0a283 0x30dc235839d1a21 0xdbc45c8934873b 0x451627e86c4926b)))) (q (q (q (w 0x451e36783a51b95 0x374a8a4c253177d 0x3f5e6508fd70da2 0x266a843d0870c01) (w 0x644892499b80d6 0x45362be895aa297 0x26f45f7514f904a 0x187c4288b011c66)) (q (w 0x26f6423884f105a 0x3c0e2ee8f030a4d 0x19aa82fc18b20bd 0x19ae1b38ad515e6) (w 0x417e781905f1ba5 0x13f42be90c51ab9 0x303e3208c0f0c86 0x303e607857d11a1))) (q (q (w 0x7028a8c57d1b21 0xb344c58315164e 0x5c4094498b86da 0x45562be8e1322a7) (w 0xbba8abc57d201d 0x1b0c3208ac7170a 0x15f456888cd193e 0x2e1656a90b8958f)) (q (w 0x344285cc4f31161 0x44147eb5159872e 0x31ac6bc822aa2b7 0x18ec35c86d320ce) (w 0x35e456a4c6b8c2a 0xe543844d79856e 0x203c7198804a2bb 0x35741a08ae4a2bf))))) (q (q (q (q (w 0x24744e9846b09fa 0x3572572c57d18ca 0x11ac1b984fd0682 0x15f4632891d13a6) (w 0xdce73882fe8683 0x1c22738ce3310e5 0x43243845161a28e 0x15f448e866713a6)) (q (w 0x36528b1c57d201e 0x3f5a6cac57d19f2 0x15645c64c6b98d6 0x29fc6fa8b5a971b) (w 0xbdc0cf82ff1ca2 0x22ea0cfc1cd0b72 0x203245dc5570322 0x20525adc7fd1de6))) (q (q (w 0x3bcc4125165a27e 0x1b6c5ad9165206e 0x25a64b4882696b7 0x2d6e6cb862516b6) (w 0x3de40cfc0fb033d 0x441c42882f70332 0x20b442788530ff6 0x365c31286db16b6)) (q (w 0x1b3c86388bb11e2 0x39c56b48bb8afa 0x3daa56bc57d0aae 0x67e17b8199033e) (w 0x2d6e2be85571a95 0xe9c36d88bd2065 0x20648b289689a97 0x15f448e834d1a96)))) (q (q (q (w 0x73476149699f92 0x441c4288b011a97 0x25a43fd882d1faa 0x408427e8ce9074e) (w 0x15f44788d9716b6 0x357447390c492d3 0x35762be891d09fa 0x3bce0e6840d1d85)) (q (w 0x45726a4c5571a91 0x40ce56a8fd58ce6 0x4322862c57d123a 0x126c6af88c711ce) (w 0x26028aec5570b56 0x2a447148cc109e6 0x15548a98a64a2cb 0x172c00b9165108e))) (q (q (w 0x21442dc82f714fe 0x20a445e884f220e 0x24741a6862501f6 0x15f4519846d11e2) (w 0x2062532cd970d9e 0x29963fd8a6520ae 0x9dc51d80f11289 0x251620687090caa)) (q (w 0x38ec4028395101e 0x44ca7d6c6db1f5a 0x441c45c88511602 0x23c44e980fb117a) (w 0x33a47d68fc91032 0x2d6c532902109fa 0x15f46cb891d069a 0x3eb62ab89669603)))))) (q (q (q (q (q (w 0x28ec810c37b1be5 0x42fa82bc0fb1d9a 0x457423551338aaa 0x182c4eb4d5d9aba) (w 0x35262be8d48a2a7 0x45762aa84cd0b55 0x431c6b086bb1b29 0x432459c4d618afa)) (q (w 0x36562be891d13a6 0xadc49a831b1375 0x459671c83869377 0xbdc31290af1231) (w 0x368c71950af833a 0x20cc4178da38746 0x2f2c43050afa15e 0x42be89b90af22cf))) (q (q (w 0x1b3c89bcd0b104d 0x435c38450afa15e 0x2d4c423865522d3 0x45ae36788151d5a) (w 0x403c63385790739 0xe7663286cf10a2 0x45ae8b5916d97b6 0x34442358579201d)) (q (w 0x45ac42790d9a1b2 0x368c421516b98ca 0x1b3c8b44da3908e 0xb4c1cd834aa2d3) (w 0x30dc4c3846b10b2 0x195433486671c66 0x31946d186cf22d2 0x42bc8b690af22d6)))) (q (q (q (w 0x213c6098fb88697 0x42bc8b5834b10c2 0xe6e6cf88148697 0x1f7607381810fb9) (w 0x326261bcba50ff5 0x368e291814709fe 0x3ee689c8b7b1089 0x3ee4857cc6521b1)) (q (w 0x15647508da29f73 0x436675088d51b47 0x44328b4c4fd08d5 0x435c688439b8736) (w 0x42bc41650d78d9e 0x451c5f28850a15f 0x44f42e54bdb97b6 0x3c3c0e68b53184e))) (q (q (w 0xdfc6f6839d0b72 0x43622e5c67706f6 0x3ca40b887fb01ce 0x18941a685cb0766) (w 0x42bc5ed88d10672 0x205c86b91048b97 0xe6c88685cb17b7 0xd2e4128fb90696)) (q (w 0x208a1cdc3f51d45 0x1034851434b8696 0xfcc6e988330cd6 0x36dc781883d07aa) (w 0x1aec368836f06da 0x18ec650892f0d72 0x30c124801a8b97 0x2bb417485268cd7))))) (q (q (q (q (w 0x443486f8d10925f 0x36dc40a9105104e 0x18ec48c88e905b6 0x2bb45ed88e895db) (w 0xa9c115434b8696 0xe5c0c183ce854f 0x23a419683ca91d3 0x2bb60ba87e091d3)) (q (w 0x2f96453895b10a5 0xec2650cb53104d 0x205441482911bd6 0x36de1a6834b1742) (w 0x2d9449882610cfd 0xed41bd8b3a9bdb 0x20544148b3b8522 0x2b42528dc09e07))) (q (q (w 0x1f848828fe30c9e 0x246437a86250906 0x5c40bc88290d9e 0x2e846db88151e06) (w 0xd2c414464f8696 0x2e8e5d188169b6f 0x274c3678c1b1031 0x44126e0cba31e6e)) (q (w 0x2b40b54f03a066 0x3704781881a9f73 0x19fc13d88e89b83 0xb6c1cb87090caa) (w 0x1b3c60d88291036 0x306e8558b3891d3 0x1924312834b11d1 0x23a66e0864f1232)))) (q (q (q (w 0x23a45bd90a71089 0x24422d48e98c9e 0xc741e84b7b8ab2 0x43456e43d1831a) (w 0x32c62758cb095bb 0x37061f985590a41 0x2072781c1e90615 0x27fc40150338c12)) (q (w 0x28fc88982dca147 0x42ae7f98ec70586 0x20527fecffd08a5 0x36dc1a688e916ba) (w 0x42ac16190d2a15f 0x205c14883b1221a 0x165c6f98d6ca157 0xa441d8837b2156))) (q (q (w 0x12dc83050ab869a 0x4c39487370eda 0x3acc53f81fb1ca2 0x3dfc1be8827039a) (w 0x1fec1158f8f04a2 0x5e4855837106d2 0xa441a683b102ee 0x23a46db90af102a)) (q (w 0xaf413590f09eff 0x41861308b569f1f 0x3e3c7f184a50035 0x2b448c86250c92) (w 0xe9c2c091050fc2 0x2cec0b8817911de 0x23a4327834b102a 0x6e4118db71efe)))))))))) (q (q (q (q (q (q (q (w 0xedc1d9828d1fe5 0x23a62758de28c9f 0x15642918cb11b45 0x2c661628b1891df) (w 0x3f7c7288be31c91 0x16e478781cd0bda 0x16547e8801a9677 0x32c60318cde97c7)) (q (w 0x28fa6d1cec71eb5 0x3b1c3998da31196 0x28fe66f81289197 0x368e32b841311c1) (w 0x205c3f087dd1031 0x36de386801a8fbb 0x23bc40e4de38b2a 0x18943e048ef9246))) (q (q (w 0x23bc894834d0dee 0xca2477c6cf09da 0x434053853311d2 0x25bc0a7823f01e2) (w 0x2b401180c5017e 0x207488280910ab2 0x40b447785810fc2 0x129441484b7097a)) (q (w 0x2f8c6f183a70b32 0x12cc41448e9902a 0x3be480b8b1891df 0x2c667f189f51a36) (w 0x197c1d8822106c1 0x118c3d38b3b1fe6 0x1dbc3e7876b0efa 0x3f8c3158b190fba)))) (q (q (q (w 0x5e441482911ada 0x163c36d87a70b3e 0x6c474870d0b1a 0x88640a8be30b2a) (w 0x20a43eec6291fc5 0x2f8c40a870d0442 0x405a110c5950036 0x19fa4fac9f504b2)) (q (w 0xd843158b199572 0xed419a837b13ea 0x1df4414829116ba 0x163c36d876b0f4e) (w 0x205438686cf0b1a 0x165c2ca801b17c6 0x88447788e90442 0x8862ca801b0e1a))) (q (q (w 0x14d2474ca3f08c5 0x2f8447448ef89ea 0x28fe6f1882891d3 0x2f8c11090e70b35) (w 0x1f7625987dc9677 0x23a6408817711d1 0x17141b0862b1875 0x1e9c3cc877d13ea)) (q (w 0x16342c78e970ed6 0x1fec5ff84b7066a 0xa445ae83b50b3e 0x378c2c7822111d2) (w 0x2cec2c6881517c6 0x88487386db09da 0x1f74414422197c6 0x2f8c40a8de30442))))) (q (q (q (q (w 0x5dc5d24221904a 0x110403383ea8b8b 0x2d92315c4b713b2 0x10347f5865f043a) (w 0x1dbc3ca87cf0c56 0x18ae25b8dfd0ed6 0x17742ef85bd0c41 0x8041ea8625032a)) (q (w 0xa4c0368aa30d0a 0x3344115477d8872 0x258431286490cfa 0xca465f47dd8d9e) (w 0x18243f0800f204e 0x3a846e08d511a2a 0x40b46c3855907e6 0x101c29790ea91d3))) (q (q (w 0x19fc0e68e5493eb 0x1e443ea838903f6 0x1e9c10e82350472 0x12cc19a8ded168e) (w 0xa445ae83b50b3e 0x163c2c6881517ce 0x165400d86db0b36 0xe265f182210b82)) (q (w 0x2072551c083001d 0x3a7a59dc6cf11d2 0x5e459d4be787e6 0x28fc1d3867719aa) (w 0x2cee1108be30712 0x2fc11f906b0579 0x2b42628091018a 0x2cec88287e1103a)))) (q (q (q (w 0x28fc33b86cf19aa 0xe240bc8171074e 0xe240bb87fb17c6 0x714504409197c6) (w 0x209c2de86050e16 0x2064203852f081a 0x19542398a190882 0x20a46b68fe30c56)) (q (w 0x16342c785c1102a 0x1c3436784ed0db6 0x8841c480910b2e 0x18ae2ca801b17c6) (w 0x3acc0e68e510e6d 0x2064008882714fe 0x2864058800f083e 0x23a432a91051586))) (q (q (w 0x1f841488d6d1b0e 0xe9c40a8829103a 0x6c386862b0d9e 0x5dc0b882210b2a) (w 0x2442cb8be302f2 0xe240bb87fb0712 0xc641cc401b97c6 0x13cc6638e308123)) (q (w 0x2a2c45881d10d62 0x1c44805801a8443 0x1b3c79b86f48713 0x23a680788468c57) (w 0x289251fc3251241 0x44143f08a25815a 0x18ac2cc84a50972 0x1c342cd81710036)))))) (q (q (q (q (q (w 0x12bc25382209517 0x248c8b6840d163a 0x2a2c33b84ed17b6 0x130c51242218e1a) (w 0x18ac88287e1103a 0x18ae0bc81710036 0x2a2e110859b2272 0x2b0e40b83251ba1)) (q (w 0x13b45ed892311d2 0x1c3454581710036 0x8865e7859b0442 0x3682474cf87108d) (w 0xc7c086881d0ab2 0x237451f4a8b9032 0xe2440d4a3f90a6 0x273e7f989ce963b))) (q (q (w 0xc94589810b0295 0x214c46e85591d42 0x2c4e09290ff1106 0x2c1259dc10d1a45) (w 0x33544144b058812 0x2cec3f04bdb8442 0xfd446a4b3b9032 0x3c429984eb0a4a)) (q (w 0x20742ac8095028e 0x31e45a64be38036 0x232c39787a518ee 0x209416180311c3e) (w 0x39406f8923001e 0x3b1c414881b17c6 0x5c4110838909da 0x2f6c5458bdb0b36)))) (q (q (q (w 0x88600d859b02e2 0x27f21c4c71b1a9d 0x209c04783250c16 0x2c323d2c7e1102e) (w 0x2cec82e80e501be 0x7c440c894b0fc2 0x25430b845a9197 0x20744a5c3f30ab2)) (q (w 0x11aa4fec599094a 0x13448968b0d898a 0x1f841f985591296 0x27f400d4b3b903a) (w 0x2ce2110cbdb0442 0x2d3638689fda28e 0x1ca25edc0fd1e85 0x2f148054be3806a))) (q (q (w 0x37ac1d94bff8db6 0xce63868339069a 0x40b45124c3b963a 0x129425c87e1220a) (w 0x289600d8c3b0b3e 0x289461dd0e90b3d 0x1dbc12e8c80944b 0x44e2640ce3314f6)) (q (w 0x331e33b86db178a 0x43da668c27b0d51 0x21d2691ca8f069a 0x1c443c24bff97fe) (w 0x110400a83ea9a9f 0x395417f4da1888a 0x37f46d0852f081a 0x3a5c3b787990f9e))))) (q (q (q (q (w 0x368625b858d0b1e 0x3c21788d5015d 0x1bb44b0906b07fe 0x13a43678a991242) (w 0x1d1442281b301ce 0x1c3427b40af83e2 0x19545118e70885f 0x215c1d18a191b9a)) (q (w 0x7c43678fcb201a 0x416c40c44f78036 0x10347938c808ddb 0x342c41388251b9b) (w 0x16342c786770e1a 0x1b3c1108a250b2e 0x1ca45ed88ee9ba3 0x11041f083d91d2e))) (q (q (w 0x21ca477c40d14fe 0x2d3c3b74de3a01a 0x75c38587610caa 0xbfc17e825906f6) (w 0xbfa5a7c52f081e 0x1d8c5ed905317c6 0x11141f083d91d2e 0x2ffc4778b4f0882)) (q (w 0x1b3c2c6858f03e2 0x2f6c7f988ce97c7 0xf841ec8e970f4e 0x20a44778b4f0882) (w 0x6c0f88be31d22 0x28942cb858d0b1e 0x374416186cf0442 0x25846f14be3904a)))) (q (q (q (w 0x211407388ef1242 0x165c0f8874510e2 0x28945f1900d0d9e 0xe723a2c01b0442) (w 0x19dc3868d0b1b9a 0x4c2e7439d8d9e 0x1ca435983e1088e 0x1d8c829840f169e)) (q (w 0x408c01a8a0c8b9f 0x11141f0807117b6 0x173e39d85cf0882 0x1f4474b86292051) (w 0xe7441488ef0b9e 0x16342c7812503e2 0x6c11086cf0b2e 0x1d145f18a2502f2))) (q (q (w 0x13d47e9439d904a 0x173e03887390e4e 0x368423986850172 0x111400a8cc717fe) (w 0x1b6c2068a7f0882 0x49400d81f109da 0x17041108a250b2e 0x421a314c2c3073a)) (q (w 0x175a39dc4070a5e 0x1cec22083d50fba 0x16f43058b0317fe 0x165c00d86291bc6) (w 0xb0c1ce8221144a 0x1c4850909c8c53 0x29fc2208445002a 0x44da038c2c3081a))))))) (q (q (w 0x20a23a2c6cf0e1a 0x11041ea85d70fba 0x209c2de860b0e76 0x18a40bc80710e8a) (w 0x49400d81f10586 0x17041108a250b2e 0x542e74071873a 0x103453f8441088a)) (w 0x2bc0bc87a50b9f 0x14ac1ce8071201a 0x10e4092801b03e2 0x1c61108a250b2e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(12,8412530502476195242009),(13,1139527814988177495),(17,66800826099900788803485832),(43,508946894765039623),(56,76472417092704770709856311),(57,5354796317494725334120294602817540),(67,65289853509024612403519621),(72,824258247879999636),(78,56631425687559),(88,113810192146567),(107,100067639189659),(108,117661972979867),(109,968373436022988947),(157,9335029888531192684697),(176,7674638251220450508936),(178,824246703075016846),(207,344397659088068274400575723908801621205017),(228,508963389318750249),(234,17531416839961858464342022),(259,8265100717857529208985),(260,833265998501306502),(272,9335011852136812888151),(273,220455974060076),(290,98967322140813),(301,30239925592079),(303,8117540287063462060180),(307,105015844151468),(308,4868293345967529398097962876371080),(313,7600779218981177393286),(315,131957436235919),(325,292766964148019217),(333,3800484178484821090336),(339,1085469776657350801),(351,8855513613009849483408),(363,1139534964633067667),(379,59380540940324),(412,1139543211640365088),(413,441397847418920998),(416,633901773564549396599628366004),(419,138004615659709),(420,124258908332187),(421,77380587593328234008477783),(433,139104060186812),(441,2068941968090061800866585428148228),(442,138551351550132),(444,972895731307806868),(449,174826644299830),(451,9445872497403442348204),(452,76473450484245892672528553),(453,1139537711398584407),(455,106115691372716),(460,828762948898046100),(461,8117526774615043907717),(463,1040432681274720431),(476,1139516820946346144),(483,77681453772958617790742664),(488,77378373754333265394868369),(497,454910296843141124),(500,30225949719762040749342724),(525,68725181653069),(535,1139543211170594870),(541,3689691127350883926025),(548,954878033323925636),(549,66498779337646440900370566),(559,463924644199129120),(560,8523413684433733386406),(561,224306412503116),(579,138554573168781),(584,62129655373872),(602,53331481591825),(612,123709689569425),(618,16980385975),(623,1085491219684073617),(625,72543851193610551338565832),(627,1080987069898621072),(628,1031423831812808851),(630,712789),(635,5132014194762731785726564762124342),(636,1153027066045136950),(690,6376087637),(691,441404996392206386),(695,619038331847659695132846284983),(706,138553499295956),(709,33853944789819433645621292),(713,8389009453),(730,42540427933785061643122802844414517289),(733,213861857525859),(737,247725470584791078),(738,436889300391763993),(741,42540427911503349861792079872155901992),(743,255041945181172799619350069264),(755,4169450606048332800039),(764,75566682310031282101698710),(789,2854839791214557656946737033538982290735407137),(793,68726255222829),(795,110016824881920224040419396),(807,14905478154053365456928),(809,9298244508218461790415),(818,8892375605650314879142),(821,62871669742819887916654734),(832,4169450593401734242312),(835,596759340850327303037004316812),(838,1139543209829400757),(847,77380144857964065217847501),(859,132506655170726),(870,33853944789827131569438764),(876,1017933926738911410),(882,626470505961059944355604308169),(886,16778125366),(893,1157556511042060466),(913,213856219611140),(914,7121289990349184696480),(915,216055242866692),(916,218254266122244),(917,5704687652),(918,213858904293420),(919,222652312633348),(920,3318039),(921,224851335888900),(922,959366236768223379),(923,21761550277852453192908804),(926,3350793),(927,68726255132717),(931,3219739),(933,3350811),(937,3350817),(939,3219749),(940,3252517),(942,3350821),(943,3186983),(945,3252519),(946,255045269358156281734655688708),(947,3350823),(948,216057927548972),(949,213861052039244),(950,217707194990636),(951,216060075294796),(952,222105241501740),(953,224854020571180),(956,105007051849766),(957,9445818460808339390640),(958,594280436058770428981498159121),(959,59380540940356),(962,17181819073),(963,3350845),(964,3187007),(966,175375997321260),(968,3350847),(969,106115154387079),(971,30239858483222),(972,3252549),(973,3318085),(976,3252551),(977,3318087),(979,222657145061452),(980,68726255427661),(981,217709342736460),(982,32946549363266367393218604),(983,8389140539),(985,3318097),(986,3318111),(988,8523251547150365327510),(989,1139516820744904852),(991,6644211748),(992,59380406329385),(993,9335065928324669931654),(995,138542827675701),(996,3285357),(1001,2213848004917117108228),(1004,2213848004917117394950),(1005,8892362091552025682056),(1009,756683907134595081),(1010,35737685041184),(1112,463922444504809545),(1113,463924093772251215),(1114,855785096552554646),(1115,68726725189700),(1116,12953575596),(1117,42540427909027167736233856402159566935),(1118,4026982453),(1119,463909248217432086),(1120,463922444504735766),(1121,1071984270166614182),(1122,47832447057945),(1123,17181819091),(1124,67624126308374),(1125,8449568145398605201424),(1126,77380587570808037050065044),(1127,34088551882774),(1128,140754468831452),(1129,118761685926041),(1130,10268893316),(1131,1013428127551529110),(1132,7969952822025367494789),(1133,119859049816219),(1134,8855126288044705611828),(1135,7969862735735947444360),(1136,60480052568134),(1137,534845713204365852970920181800),(1138,139102986444988),(1139,8302025742199402438809),(1140,900804042945904692),(1141,8117432151737895780416),(1142,427891448395448396),(1144,139102986444981),(1145,1013430876934512800),(1146,123709823844545),(1147,1139534415548293293),(1148,1564844),(1149,3732359554131351948591392383705097),(1150,977365238222078024),(1151,101167352037526),(1152,454910297179234340),(1153,101167352135830),(1154,8597047484457519939624),(1155,8006751703236677795904),(1156,8707894651363880632489),(1157,833250047998476328),(1158,833201119059836952),(1159,8560329705974398525606),(1160,55617340025839021009141783),(1161,1040449724912705683),(1162,3691421732),(1163,8302007727800893153481),(1164,140754468831420),(1165,972895730502148231),(1166,139103322210492),(1167,7969822186296669438016),(1168,9334881263145949929620),(1169,84122639433780),(1170,3172948079714691497988),(1171,106115355779241),(1172,106115288473640),(1173,30240126607365),(1174,105007722922016),(1175,42540427899123949468938286470893379765),(1176,3320765255823988736044),(1177,132507191689388),(1178,139104395731133),(1179,959370087072440467),(1180,968384434159108228),(1181,828762948696719423),(1182,1153027619828400281),(1183,990910129817165977),(1184,855784545856987271),(1185,8892362091551219982469),(1186,5192891139275221143035983352750153),(1187,139103724904661),(1188,55530236583941),(1189,8449568166842304110745),(1190,8560262140434176327816),(1191,105015844151461),(1192,9445872508950931939516),(1193,12819292332),(1194,869295345343078550),(1195,6641553030194527731764),(1196,56631627382820),(1197,9445872497398072647721),(1198,950360688727212182),(1199,1139534415481462938),(1200,16779108527),(1201,5704810547),(1202,139103322153148),(1203,1153045214162190489),(1204,5132016674271801915570487105945687),(1205,100615582834820),(1206,1017935026519163058),(1207,7969898747490334834833),(1208,88515048603696),(1209,70125667436419618410070041),(1210,508942496047505425),(1211,8560320698775009566884),(1212,5570527285),(1213,201766424133708),(1214,17181941998),(1215,900803498021822473),(1216,3320765255821304053764),(1217,2140029502323630850052),(1218,76171182117838041390874820),(1219,139100905971886),(1220,1080973868241920017),(1221,76472970675218252400263336),(1222,4612194984565687156772),(1223,9335097462319832735945),(1224,9335097462319832735908),(1225,34088551882790),(1226,563012082606972996),(1227,1126024165750956215),(1228,454892702644117542),(1229,436889300727177233),(1230,6644473924),(1231,1139534965237235890),(1232,454910296507981865),(1233,8412616123095850721344),(1234,8855464076159572877366),(1235,62128917127200),(1236,633898146676441616215547707565),(1237,9445818464106941382829),(1238,16845750444),(1239,562985691106377760),(1240,563017031214440493),(1241,97311141625888),(1242,83015275585544),(1243,55531042127945),(1244,14026547232),(1245,9445872508949119819945),(1246,348489191385932777127897757434936797069337),(1247,8855464086055177527368),(1248,436871705521209361),(1249,328801260268757017),(1250,8389140533),(1251,4095636594410358423596),(1252,10133700633),(1253,8412616117598292582454),(1254,68727664648261),(1255,14905766384429181534240),(1256,109953914445833),(1257,140754468700333),(1258,846777897297813668),(1259,8560329705972452130985),(1260,508960089106333704),(1261,4169401049959085973529),(1262,53331213426705),(1263,8389099573),(1264,508960089106333764),(1265,495452588020785190),(1266,8389492821),(1267,563012083076866116),(1268,10804731912),(1269,106115557138606),(1270,8389287996),(1271,68725181546556),(1272,454910296977907782),(1273,8560320698774472466596),(1274,4706034071859284243751928628248601),(1275,46733808017444),(1276,828761849185280148),(1277,900799097895395409),(1278,17181941980),(1279,105559626096665),(1280,15973703870),(1281,247715573369208839),(1282,9224227824150620070042),(1283,139104194666686),(1284,105007051751446),(1285,30240126844950),(1287,391851654179504150),(1288,8560320698775009263749),(1289,47833453846550),(1290,106115154485398),(1291,68727664943205),(1292,16779165879),(1293,3726571094801937383449),(1294,118761685925911),(1295,1126024165952250003),(1296,1949883),(1297,8523260544995784310824),(1298,76472417092704770709856288),(1299,118211795673241),(1300,563017031214342189),(1301,113260906021007),(1302,292766963879641105),(1303,65893467769502801541128334),(1304,76169411045734638519992468),(1305,77380587633869427754893516),(1306,9445818464106941358256),(1307,328789163828887577),(1308,60480052420678),(1309,495452589698629654),(1310,9445602261634590703761),(1311,626470201847807426957545209908),(1312,508946894765105169),(1313,8892267488468502978696),(1314,37783101318056913930887174),(1315,5192891141994123632034088530215056),(1316,120411020517574),(1317,8301904131263621701780),(1318,140754267152567),(1319,968379483134885942),(1320,1031448570488528965),(1321,60480052568102),(1322,8412562077158187901096),(1323,7342632904285098229892),(1324,6789217052029919043685),(1325,633901470742767159035907670220),(1326,56630419439654),(1327,8781695141208258961583),(1328,121508518387858),(1329,1085473625417883808),(1330,42540427909027167736233856402227134551),(1331,9445818439364976771232),(1332,9445818456959042052256),(1333,563017031214735420),(1334,1071983720074371111),(1335,1040455769877504071),(1336,7969822190145161576581),(1337,508946894630887441),(1338,1153027619828441233),(1339,77380144655277889710121120),(1340,436889300592959505),(1341,463926292795432998),(1342,131398552535110),(1343,56630687752199),(1344,7933045790087140098086),(1345,869295895434641574),(1346,123709488275606),(1347,846777897163235461),(1348,137454054547639),(1349,7859074171708493070390),(1350,105014636109975),(1351,9445872513900143747260),(1352,463918595878494230),(1353,1044962122310688903),(1354,7969952822025031950489),(1355,636364051456599911014700556424),(1356,9445872477612232966292),(1357,1022418282630906004),(1358,968391031027835033),(1359,130303671771268),(1360,8449626707038779580580),(1361,689131017068421254),(1362,1085473625753428145),(1363,508966136420106257),(1364,8523224525002509566087),(1365,9445818439364641202336),(1366,495452589698654246),(1367,1135012671898640556),(1368,8449437547608159715461),(1369,1076461478293684399),(1370,9445872480361213518005),(1371,828762948898250902),(1372,16778772591),(1373,1017928977191755954),(1374,828762948898226326),(1375,56631627399206),(1376,12282405017),(1377,64382716246792943017558068),(1378,132506654875825),(1379,348491185451032967698990192615675026276500),(1380,132504104657077),(1381,9445746381770670342316),(1382,116558434312327),(1383,8855337958878606925848),(1384,9335065929974743187604),(1385,1153059506068365489),(1386,139101174472878),(1387,633901773527669425848630812825),(1388,1071984270167023814),(1389,7969952822021810364549),(1390,869295895434543257),(1391,140753663148204),(1392,309519165997544756919897989124),(1393,118761685852295),(1394,9445872508951267549390),(1395,140753663484076),(1396,77380144655275690485457056),(1397,1130533264211607716),(1398,79171347030041),(1399,17181294764),(1400,9298185943824139460677),(1401,132504104681649),(1402,633901773527669425848832401556),(1403,1130509071935774868),(1404,8449437547607555735699),(1405,828762948696899734),(1406,959350843269857414),(1407,117108257235078),(1408,5192923328738557202040498347647063),(1410,279804977723820950675779665924),(1411,959367338091946117),(1412,824258248953725061),(1413,98964435640381),(1414,981899631423725713),(1415,9445818456959310561487),(1416,117112149426308),(1417,4868323062875222052156534581428276),(1418,1085494519158726825),(1419,15101075640),(1420,1126004368031449136),(1421,140754267545772),(1422,9335011852136812830784),(1423,4612194980714980483113),(1424,508960089106292761),(1425,6493974569610130817105),(1426,7047444454062500708488),(1427,846777897163571333),(1428,14315051745353585434628),(1429,216195324652478471),(1430,3136320334185749331972),(1431,508960089106317320),(1432,62128917159968),(1433,1080994217999442085),(1434,46733808074805),(1435,31131979875570177766735876),(1436,17181941950),(1437,76473007658770693905514512),(1438,633901773084911518939671339176),(1439,91820294275113),(1440,4575067281746565644332),(1441,106115355779217),(1442,1787959290313760772),(1443,1837530776884428881),(1444,283757015711555592),(1445,80274080784516),(1446,16980517084),(1448,125352715100245),(1449,495452590638030889),(1450,3173083187703512612868),(1451,283758665985802284),(1452,19042611016973841802141704),(1453,1139534415078629529),(1454,508942496047636512),(1455,118207634522244),(1456,869298094457921700),(1457,14429642884),(1458,37480722248671019093557292),(1459,7315562573),(1460,90712461066248),(1461,30238717452307),(1462,59930162405413),(1463,1085473625686278304),(1464,118210453495989),(1465,47832917008403),(1466,34088551653395),(1467,1126004368031219760),(1468,45633893752854),(1469,70125556787483128968192145),(1470,2072769),(1471,65289669037080275546341511),(1472,972895731106070660),(1473,132504104698001),(1474,9445872508950931841198),(1475,1153060609606656188),(1476,463924642386993193),(1477,972895731106570441),(1478,9335011883480142913689),(1479,37480832969667857997201445),(1480,118210855485512),(1481,391843407506776071),(1482,68726255394893),(1483,16980123838),(1484,167679415926828),(1485,118209782145156),(1486,8389353532),(1487,968378385771675814),(1488,2072640),(1489,139100905013300),(1490,40134926139417),(1491,968391031362158617),(1492,127008023158985),(1493,563012082607079492),(1494,288265014660677676),(1495,4021678471983831351342),(1496,4612172442375006044204),(1497,8389099579),(1498,68727060865109),(1499,161079661477892),(1500,138553766846549),(1501,68727060865060),(1502,288265014862004268),(1503,33852284393686771224117264),(1504,16980517054),(1505,58035376132517817715196052),(1506,141295566585920),(1507,33853243727977340482420752),(1508,1139542110049312935),(1509,17181941943),(1510,16980517047),(1511,16980516918),(1512,981902929958609095),(1513,869298094457921684),(1514,53329065615377),(1515,118211795820694),(1516,16980517102),(1517,1787976884513071108),(1518,140753663484094),(1519,9445868005349290639462),(1520,22542136057861),(1522,633901773527669423097636585513),(1523,8449599694788474642580),(1524,8781695141208057897161),(1525,1085494518957662409),(1526,990910129817288852),(1527,360328107062009881),(1528,563009333827764284),(1529,436892599463755784),(1530,108312969494662),(1531,436892599463739424),(1532,247720521641435143),(1533,9298285040065083605182),(1534,990910129816895557),(1536,77380587521266241924243480),(1537,117110136283270),(1538,1819489987478298665),(1539,968389381893333000),(1540,8892375605650314944687),(1541,1135030266232520901),(1542,76170591758970140204089492),(1543,633901773564549396598688817332),(1544,69520245219352135872135336),(1545,139104395632813),(1546,77378373745326066475860143),(1547,1085494518219350166),(1548,15973769406),(1549,140754468774081),(1550,139104395649205),(1551,118211795796118),(1552,6107603012),(1553,16174817452),(1554,454903699236519941),(1555,463926292258414633),(1556,1085494517548261569),(1557,68916741670855888258367620),(1558,8412688192242479177875),(1559,138553499295951),(1560,77380587593330981445533873),(1561,6510207008),(1562,16980517045),(1563,83567782993952),(1564,108306794856456),(1565,131947905490976),(1566,1153052362061701318),(1567,17181843628),(1568,118209849516210),(1569,563012082606932016),(1570,137452846637246),(1571,436900845800652817),(1572,1130504673687797908),(1573,118211593429015),(1574,8560329699925943435414),(1575,77379074744119415330734096),(1576,968391031363379333),(1577,8389492827),(1578,562985690770808864),(1579,1040450275608436886),(1580,8560262142083443769477),(1581,7969952822025031950483),(1582,1153058959668330702),(1583,1153060608935772366),(1584,1040450275608019076),(1585,118209849516213),(1586,1153060609002741965),(1587,17181843631),(1588,563005485335814217),(1589,633901773933556344464890044585),(1590,216060075130907),(1591,12027664488512367419431),(1592,2990405),(1593,13466573575556983988228),(1594,277331515718200808123054522372),(1595,14905424110857367175174),(1596,463906499438460975),(1597,463901001544548359),(1598,2089231806845254059076751080964100),(1599,56631426162767),(1600,277329702366427932968436203593),(1601,7674638256168252850309),(1602,6789226075725204127913),(1603,6778691589),(1604,855752655589834790),(1605,563017030878896181),(1606,1076486768202145926),(1607,1076488417469587590),(1608,1013431426489106636),(1609,123709890928846),(1610,8302007727800893161668),(1611,9445746394416597770400),(1612,905307647540011140),(1613,65289410679069454651039877),(1614,842273747176308886),(1615,9335065929974743072916),(1616,1035888394213187625),(1617,6778691657),(1618,563012082606833724),(1619,4612194980716322824252),(1620,123709488251033),(1621,77380144830940816776732848),(1622,65288783485265699161669767),(1623,972895731106373785),(1624,15089828488003660734473),(1625,119860794851527),(1626,508960090515644448),(1627,65288783476248604302254213),(1628,4612194980717127925777),(1629,62128916791313),(1630,7969822190145161461895),(1631,972878684850626695),(1632,508963389319012425),(1633,84122774061188),(1634,1153027619627016352),(1636,463918595744276548),(1637,7969822190145161560199),(1638,990912328840544404),(1639,62266690256615718287179910),(1640,9445818463007429754929),(1641,8892375604550803300525),(1642,62128917299273),(1643,1085497268072390820),(1644,100615448576132),(1645,972895731307823254),(1646,131403518713964),(1647,1842020078028251140),(1648,232759931426677612220204130308),(1649,161084493905996),(1650,7121298999747664085137),(1651,8043636202331213807758),(1652,8449622216635707965641),(1653,1035925232349929606),(1654,77380144848956865694474416),(1655,53332421566496),(1656,68723839180832),(1657,9445818456958974894240),(1658,391858252256043033),(1659,1126026915805282482),(1660,990910679573217413),(1661,7268863942938726662278),(1662,53330676228118),(1663,544758000333941088814342766726),(1664,140753663148207),(1665,140749032390806),(1666,9445818456959310553289),(1667,8892371099301371805897),(1668,1044962122311262409),(1669,140754267545831),(1670,14430150809),(1671,1085491219885859020),(1672,140753663287486),(1673,1085491219751633049),(1674,70126147096801536703266948),(1675,9445818439364708212889),(1676,7969862735735947444372),(1677,62127776063527),(1678,64987179224159199817810068),(1679,8449581680390569533588),(1680,139103590424749),(1681,42540427933789897936769167245934338080),(1682,972894631594926228),(1683,1040450275608510671),(1684,436884902143926289),(1685,8302007727800557535380),(1686,1153045214162190481),(1687,118761685926023),(1688,1080994217999245484),(1689,972895730904801415),(1690,68723839262773),(1691,127008023134343),(1692,972895731106242695),(1693,328780366661992465),(1694,16779059393),(1695,1139528917520589001),(1696,968389382498336903),(1697,7121289990348714901664),(1698,70126220906298579530875015),(1699,138003206561927),(1700,9445872500154369056921),(1701,3800421130838347161625),(1702,4381525419301992256451824401318020),(1703,16980492481),(1704,8449599694788474871961),(1705,77380144857966262831538351),(1706,123709488177287),(1707,8449581680389965119635),(1708,1040457421158686884),(1709,7969714099905612644361),(1710,42540427871886548263270828182814949529),(1711,140751515803838),(1712,5192923328738667936553635034046664),(1713,8781695141207319584934),(1714,9445746394416664813721),(1715,508967235931873297),(1716,1135039063399170237),(1717,120411020517511),(1718,508967236401635369),(1719,562985691106394148),(1720,4624924240484863793642370216673428),(1721,9445818460806728720560),(1722,8892362086054467592393),(1723,1062977070777794597),(1724,5192923329041194570882719927476393),(1725,1049465172316979241),(1726,70126220906302428560302216),(1727,69521204589670402503540870),(1728,120411020517526),(1729,76473450452711899523522708),(1730,72846340934460285912645768),(1731,1031441426146336915),(1732,65289410679057909309161607),(1733,65289410679070554162667655),(1734,100617260679318),(1735,9335137994716412084412),(1736,139104396026076),(1737,1648379043718479911),(1738,9445872500154369048756),(1739,139104060448981),(1740,1040432131384615062),(1741,7859141737249454194841),(1742,828762948898160788),(1743,55529028624425),(1745,508963389520404559),(1746,1031424932129874068),(1747,1153045214430625985),(1748,1071961177201098902),(1749,7010586989211723513926),(1750,4612122903329531928601),(1751,99516071190662),(1752,70126147164364328548991125),(1753,348489191385925354324619846342153684394153),(1754,1085495069048881318),(1755,9335137991966827282519),(1756,88859848212345678522023942),(1757,1040457421293019305),(1758,34155954870293305093595161),(1759,1085491218207965360),(1760,8449599694789079015577),(1761,119859586490514),(1762,123709689569481),(1763,1153060608801169580),(1764,423386197889835033),(1765,9445872513898734149806),(1767,1085471975949099180),(1769,1031444175731146949),(1770,1013428126947401881),(1771,8449626711987856973988),(1772,1764713253186938012756388855562244),(1773,68723503636517),(1774,68723033915437),(1775,14610258203375676317718),(1776,72846562344937562689806512),(1778,950360688592978068),(1779,9335097462319832539309),(1780,1031442526463664276),(1781,17181941823),(1783,62128917061649),(1784,1071983720276877513),(1785,17181425775),(1786,508963389318815791),(1787,138003139313814),(1788,1071974922103275670),(1789,12953329760),(1791,1031430430090764457),(1792,1126004368031449168),(1793,8449599694789079015572),(1794,8560320698774741164228),(1795,855786745887121574),(1796,10805051408),(1797,4543789653634645920312620712378516),(1798,9445602264933327044669),(1799,34155954870289455863111705),(1800,1130524467044843668),(1801,77380144799410671918325920),(1802,42540427933789595410040237834620043424),(1803,436884902009765913),(1804,995412079304810661),(1805,17181425787),(1806,118210990121095),(1807,55528894382085),(1808,16980492513),(1809,463901001746030614),(1810,2990417),(1811,47833453633555),(1812,463918595274121235),(1813,33539064520742),(1814,56628540219439),(1815,761192459464155268),(1816,495452590436966473),(1817,495452590638293065),(1818,47832447000584),(1819,139103389237426),(1820,9445872508950931742893),(1821,16980435169),(1822,139103322218702),(1823,9445818456959310536905),(1824,811093),(1825,10846928735012546469897),(1826,423386199231766547),(1827,8560113501852780404871),(1828,31133160660864922755940356),(1829,432397797070323788),(1830,508962288800735305),(1831,120410953269398),(1832,47832447107091),(1833,563017029335531597),(1834,1648378493358686247),(1835,14315123789751604518916),(1836,65289927187903518518485139),(1837,68009936535594184767340680),(1838,1139516820946231456),(1839,72240106916522971331068040),(1840,7121204408760111628423),(1841,68727664549933),(1842,65289853472986468395065491),(1843,118761685573767),(1844,118761685328007),(1845,1040455223679312073),(1846,4027015221),(1847,1022438075987951764),(1849,463924642588205063),(1850,7896107245602079424593),(1851,1071983720276615337),(1852,9298059812248247607377),(1853,8892402627796626940069),(1854,21762140573662811898560516),(1855,508967237542551600),(1856,436896997912944708),(1857,495452587550908438),(1858,118761685704851),(1859,55528894382121),(1860,14161494171),(1861,7933050317332106633369),(1862,65289927286993155009855620),(1863,65289410719601851297374341),(1865,9334881264245931319446),(1866,8560329705974398263431),(1867,1783478785128718412),(1868,1031424932129742981),(1869,137454926880940),(1870,27203967239142594794635270),(1872,990909029500002437),(1873,8117526774614708363397),(1874,391847256133115929),(1875,1071983720075411495),(1876,495452588557656105),(1877,391853303446970393),(1878,3800484190580187258921),(1879,7932928714643804045465),(1880,463904850171043881),(1881,463901001410486280),(1882,62128916733969),(1883,53331682861073),(1884,37783101318059662709833774),(1885,216195324652494865),(1886,68009936535594184767242373),(1887,104464813129863),(1888,3210048751038498021398),(1889,391851654179504153),(1890,549493036447842323),(1891,51682885427219),(1892,65289927187904618030112904),(1893,108312298430598),(1894,391851654649405465),(1895,1139534415213011077),(1896,3763527634444456624153),(1897,855785096552554662),(1898,55531914371117),(1899,7932928701997742456968),(1900,968378385838825638),(1901,31131795439656287464644612),(1902,118761685827767),(1903,436884902143983641),(1904,161082346160172),(1905,17531343052985563626119172),(1906,7932955736791659626649),(1907,118761685827737),(1908,463904850170945558),(1909,328789163828871193),(1910,4132570614954423861292),(1911,1035941177416278183),(1912,34156250045217882449068076),(1913,3800421132487614603289),(1914,4612194981816908029993),(1915,70125999545369695016329352),(1916,34156176249234388490338350),(1917,1040455223410622617),(1918,1728597),(1919,1035941177416278159),(1920,14647043587536429703177),(1921,8523251547150365376647),(1922,68723436593188),(1923,454910296508039221),(1924,55531444805705),(1925,25993897608793307228454916),(1926,454917444138770437),(1928,18610672678221916912980718385530798089),(1929,8389091381),(1930,40134926082070),(1931,360328106927792153),(1932,8302025743848065728657),(1933,143617668984422448746939432964),(1934,508942496182009897),(1935,68726724976693),(1936,855784546662424726),(1937,563012080190865453),(1938,62129789599789),(1940,436884902144081945),(1941,30829748429675369062522886),(1942,105007723020320),(1943,52232104517700),(1944,123709488275639),(1945,7600914334117495226512),(1946,508946893221715985),(1947,12684025909),(1948,91816603738182),(1949,4575080794195117850661),(1950,240189082819664412155060797484),(1951,508950742586228783),(1952,15052980065543490486348),(1954,56631426015279),(1955,65289853400911829846261893),(1956,108311089848390),(1957,508950742452011053),(1958,382851053202759689),(1959,109412145643655),(1960,47831507476487),(1961,62128782958640),(1962,4612172459970078031948),(1963,1013410531673866264),(1964,37936372719621),(1966,16980385982),(1967,123616465476733266517180420),(1968,563012081197621296),(1969,97867676172342),(1970,132506655137975),(1971,252556090025577527100190015492),(1972,82467667492916),(1973,1139516265283977270),(1974,88859811120683203371794438),(1975,100617260548135),(1976,7084364967106553839670),(1977,9297974255951700525110),(1978,68726725025851),(1979,1031423831544316038),(1980,810716109090504756),(1981,16979329078),(1982,88512363937800),(1984,1139534414205222966),(1985,72846304040972138493558980),(1986,140754468872423),(1988,722987208006830026910370938884),(1989,869295344537772182),(1990,1044962122512515238),(1992,8560329705973257527431),(1993,7305658334849832984711),(1994,14315123807345938309124),(1995,62129655373895),(1996,35737685041193),(1997,1040433780786299047),(1998,7305658333200229924999),(1999,132506655170758),(2000,1085491219885859022),(2001,132506252427473),(2002,65289115526649130328965268),(2003,1783487578738401321),(2004,9335137994714801275044),(2005,222855504012178968679329153063),(2006,1153045213960863897),(2007,76473007717346079250292900),(2008,30240126869509),(2009,68724644683836),(2010,8389492787),(2011,7121289988698641997972),(2012,932349587209011345),(2013,1035923583082487951),(2014,77380587593330983257538613),(2015,1139543212245459140),(2016,77380587588826833874436300),(2017,1157564208629153856),(2018,15100510262),(2019,71335072983970160288530573),(2020,16980123831),(2022,272377942098461808596523040772),(2023,141304223498304),(2026,140751381471407),(2027,633901773564567414846898421929),(2028,864790638552858648),(2029,364833905914200072),(2030,1085497268072390852),(2032,626467786025566774630070681732),(2033,508966136890007593),(2034,807160482324201356930176049158),(2035,1152978134153748521),(2036,10773389486384832880644),(2037,110620881945344068062658601),(2038,65288783381669163501142148),(2039,391835709717291015),(2040,8892344059559316725920),(2041,1819489987813892140),(2042,68726724984883),(2043,9445872500154838737077),(2044,1085491218207908009),(2045,1085497817693692095),(2046,539807146797449369332682391687),(2047,980482665629869768148489871384),(2048,1085493417432424617),(2049,824253301151441046),(2050,17181425843),(2051,140749837885593),(2052,140753663090860),(2054,139101174309017),(2056,88859848212345678522023959),(2057,68726725025845),(2058,67623992074276),(2059,1819489987679658030),(2060,100615448477828),(2061,68723503702052),(2062,4612176966316739493941),(2063,79169199546393),(2064,17180778559),(2066,279805279438555332391464910852),(2067,9224453027221464154265),(2069,10805780576),(2070,10805780496),(2071,562985691710447648),(2072,594283460661062566146622013586),(2073,128108608659528),(2074,15100993660),(2075,1013402283457036328),(2076,55617303078312078591131702),(2077,1031427681043259561),(2078,9445858992104333172870),(2079,8818584124655801114821),(2080,77380144857964063808282807),(2081,126449676263495),(2082,105015239254048),(2083,141302344679536),(2084,75564874335436931207626906),(2085,123705863905296),(2086,508963388110798895),(2087,508942495712141344),(2088,10847144917140509089798),(2090,83023128215684),(2091,9445196884334363467801),(2092,55617081744409742328144007),(2093,16778715247),(2095,189339092593507806767606039671483070933141869823361192),(2096,499934197147156524),(2097,10773348929249242054660),(2098,8302007711856162185364),(2099,9335097462319832473769),(2100,9335178533710396661980),(2101,16778911919),(2102,328798508603850769),(2103,139103724904655),(2104,1085493418036633764),(2105,9445818460806728720553),(2106,40133852315655),(2107,574473699433001609407595872390),(2108,1044962114592628775),(2109,8818584116408255832198),(2110,9224453027221933916310),(2111,77682007337427460307624086),(2112,382838957232398341),(2113,1035927981732978822),(2114,574473698252265855907775185030),(2116,454917993894920229),(2117,288265014861987879),(2118,19345137678337171393970198),(2119,1764728110280871985248071909056534),(2120,77380144799410672119685280),(2121,77380144848956864352297136),(2122,8560226109437797523465),(2123,6789226075724599992467),(2124,255033179546521786635035754500),(2125,508967237542346769),(2126,88255274473445787856863236),(2127,30225285519868054475153412),(2129,864774697848930337),(2130,19647369106213181461676036),(2131,140754468774069),(2132,436889300593090577),(2134,30225396254376791772536836),(2136,8818399452329718177942),(2137,1139543212447031489),(2138,851279296895164548),(2139,8560320698774204096645),(2140,463922444773285961),(2141,77380587593335931865112749),(2142,8707908163813707849901),(2143,9445746396616225054921),(2144,436900846203306001),(2145,7969822202790015082632),(2146,9445872500154369171649),(2147,77380587633869427754893521),(2148,864796144500637868),(2149,68010120926460533521105029),(2150,4169401049959085973511),(2151,14905478154053499658272),(2152,1044962122512392367),(2153,270245118056177705),(2154,328789163828887559),(2157,77380587521266241588805836),(2158,70125372315538792245166215),(2160,1130507972356915350),(2161,1040445326866563217),(2162,29140413915141),(2163,83569393803297),(2166,9335079424828760301736),(2167,65287897906426778783719557),(2169,1022421581367271574),(2170,1022421581300048025),(2172,139104395993309),(2173,824256599887757462),(2174,35738087759922),(2176,3557064723),(2177,9445872500154570547233),(2178,139103053717710),(2179,139103724863681),(2180,8117540287062857785477),(2181,70126147164368727669645445),(2182,17181941814),(2183,7674732831760427630725),(2184,727939572700690847966047551493),(2186,932349587208978577),(2187,1040457422299799716),(2188,9335083949870810767524),(2189,62127776047141),(2190,564563529583925776382690467982),(2191,51683154124822),(2192,7674566190327542120583),(2193,131406270963909),(2194,9335137992516583030937),(2195,1139543211977121945),(2196,55529364168745),(2197,1040435979809530009),(2198,1139531116745236676),(2199,101167352037529),(2200,959350843269759108),(2201,9445746396616023728329),(2202,1153060609002741953),(2205,3800452665382795665449),(2207,3800421122591875735577),(2208,77380144655278989490167977),(2209,3579060193706555678737),(2210,1126024166355148978),(2212,33852284393686771089858576),(2213,9335137992516583301273),(2214,77380587521264585139462185),(2215,77380587534781988607533097),(2216,1139543212245655765),(2217,8523427210625778286761),(2218,633901773564549396599291453462),(2219,1139543211977121973),(2220,140753663287489),(2221,77380587593330982787858601),(2222,9445746396616023711945),(2223,69520614010078284644802584),(2224,140754468847836),(2225,77380587593328783764611264),(2226,9445872508950931742894),(2227,1153060608129400886),(2228,117112150016204)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x41fa057c6b90c09 0x40e48138bcb021a 0x1b6c48584f7085e 0x28940b8801b03e2) (w 0x390a1cec6cf00e2 0x29ec74b86590ec6 0x111443083d91c66 0x178420690270882)) (q (w 0x20641d1912a885f 0x2f3c414842f104e 0x1b3c2cb817103e2 0x6c1ce81791196) (w 0x1c60388a250442 0x263a1cec4c51af9 0x1864839442f8d7e 0x1c3419c881d220a))) (q (q (w 0x13de58e80710036 0x413c3d390170c9d 0x167c27b88290966 0x2c74110858d0b1e) (w 0x1c4386862a89ef 0x1a12314cb1d09ee 0xeb41bf837d1df2 0x31dc70f872e8c57)) (q (w 0xbf45b98d1b01fe 0xb0c412862b1326 0x5e43148b3b1052 0x163c00d84f70b2e) (w 0x2c7403882210b1a 0x88661a884681ff 0x1864386907308d5 0x319411083390af2)))) (q (q (q (w 0x41ac23542218e1a 0x2c4c51f85790b02 0xc9440b43398d9e 0x248c8168ac289ef) (w 0x88440e83391bde 0x2c74038801b09da 0x2b0c40e422181fe 0x3fc11081711246)) (q (w 0x3fe038801b09da 0x43d450f8afd0295 0x2541d1810d1282 0x4034434890710ae) (w 0x88636781f11216 0x8aa19cc0711039 0x13f42b9815b13a6 0x319c839846b0af2))) (q (q (w 0x1b3c3868c650c32 0x37bc8168a8a8c53 0x88419c86291052 0x13b400d807101fe) (w 0x3fe206905680e3 0x206c38887fb104e 0x88603882db0716 0x44d44018deb1d49)) (q (w 0xce636d8bc51052 0x18a603888c50ff5 0x234441386250bcd 0xcd445e45e78e22) (w 0x16645a38791070a 0x96419c853309e6 0x3a9416180fb05fe 0x4412315c0710ff6))))) (q (q (q (q (w 0x24c06285e7098a 0x1f8413b9057056a 0x1c446a7881d104e 0x18ac2cb881b0cee) (w 0x1fec0ba80fb05fe 0x88419c862902e2 0x6c16d82c30716 0x1eec40b422180e2)) (q (w 0xf3c15a87e08673 0x2e8c40d83970e22 0x1fec462817102ea 0x886038801b0442) (w 0x33f22f3c0710ff5 0x8842f3862981f6 0x185c1f984548443 0xdc464289868c57))) (q (q (w 0xee239dc2cd062e 0x20621dcc81b0636 0x1efc80847458442 0x4bc2978cdf0026) (w 0x167a3c8c7670252 0x1e443d2c58d168e 0x20a41108bce8f23 0x8842f3859b0f22)) (q (w 0x209c40b801b03e2 0x3a4a038c0710716 0x4a40788745062e 0x1c62f3801b00e2) (w 0x1742110c61712ed 0x6a3c8c013002a 0x1c40bb81710772 0x348a00dc7450bce)))) (q (q (q (w 0x2e32038c6cf0c76 0x115c24c846b085e 0x156404a894b225a 0x81418943b987e6) (w 0x21c2102c6c121e6 0x452c4ab8831229a 0x1ffa217cfc3224a 0x10bc3fe880d229a)) (q (w 0x4534422442f9f86 0x367c42645e790e2 0x1d1641c885f113a 0x21444278ead108d) (w 0x20323ddc82d1086 0x1efe38c87fd229a 0x1c64419914d10fd 0x20f407f882e8fbb))) (q (q (w 0x229489f88609073 0x449c3df8839229a 0x1d1438c87bb0fba 0x3ab440647bb8036) (w 0x20143fe8801101e 0x1eec8ab8db68fbb 0xd2c2be8e3e8f77 0xd2e3dd801b1f86)) (q (w 0x20bc430914d1085 0x61470948438e32 0x4552427c57d0e32 0x1ffa428c71901f6) (w 0x210c42788510f7e 0x1a9a3a2c01b0e8a 0x26cc26c87190cd2 0x213c1978b3d069a)))))) (q (q (q (q (q (w 0x1c64709916502e2 0xe9c3a28db70afa 0x1d121a5c7bb0696 0x36dc1a5861f22ae) (w 0x20c21a5cdb722a2 0xf544e145cb8b96 0x1d1620689c28c3f 0x417a3ddc01b1045)) (q (w 0xdbc35c86bb0da2 0xdbe31d8d8f20d2 0x15f400d842f1006 0x453c57989bc885f) (w 0xd9e38c83670f7f 0x1efa2f3c7190bcd 0x179c1b386f50da6 0x10bc40a87190afa))) (q (q (w 0xdba1b3c7bb224e 0x30e47de436f8afa 0x21a4422840d00de 0x10bc40a836706de) (w 0x1eec38c857d224e 0x2b1c2ea88cc885f 0x39c2ab8d9b193e 0xb3438c857d0632)) (q (w 0x38e44c5881a8bab 0xd2c217857d0e32 0x103430f45e78f76 0x1aec4348803125e) (w 0x363c83485cb06da 0x10bc2ea85e70c76 0x1eec38c857d0696 0x21cc1b78366885f)))) (q (q (q (w 0x30521b3c7bb085e 0x2e14152836706da 0x15f41a5842f10e6 0x303a1a5c7bb0e32) (w 0x1eec1a583a70e32 0x455c3dd857d123a 0x15f4372434b8f76 0x2c3c86d43678aaa)) (q (w 0xd2c2aa84d906ce 0xd2e3dd857d0e32 0xd9e36d9057206d 0x10345ad87fd0e3a) (w 0x1eec41e88331062 0x21c44ad884486df 0xd2c2be801b1176 0x25a2217c36f0f76))) (q (q (w 0x35722e5c01b218a 0x365c48e89d30c8e 0x3bcc7b545d58afa 0x172c43485d51006) (w 0x1eec21788270036 0xdbe00d8fcf06de 0x1eec1b7857d11e1 0x195447b8dc6885f)) (q (w 0x3ab471988570b97 0x187e2be8ff68bcf 0x215a369c1890b61 0x17544018ef30c3e) (w 0x21cc43485e710e2 0x1eec2be842f1062 0xdbe00d8fcf06de 0x371c41c8fad0ff9))))) (q (q (q (q (w 0x195436789d3218e 0x15f4419883b1c66 0x16aa217c7bb0696 0x179e2be85571ac2) (w 0x179c406895b0ffd 0x256c43f45e78afa 0x6747bc461f908e 0x5c399879d07d6)) (q (w 0xa440ff8201039e 0x1d145f7846f17ca 0x1034779806f1c52 0x187c00d84ed0db6) (w 0x15f41a5842f0bce 0x20ba217c36f0f76 0x2b5c6e387fd20ae 0x1034719865511ee))) (q (q (w 0x179e2be88331076 0x20343ee85cb22bd 0x187e7798f7a8b97 0x179c56b85cb103a) (w 0x15f41a5801b085e 0x17543fe442f8f76 0xd344b845cb874e 0xa44367891d0b6a)) (q (w 0xd9e20683668b6b 0x179e1d385d51021 0xd3433f90210761 0x15f46cb891d0c4a) (w 0x172e2e585e70522 0x6c2e5861f06cd 0x1eec1a5842f103a 0x39468a436786de)))) (q (q (q (w 0x1eec387836686df 0x2b5c6ca4367904e 0x1acc7a2442f8e1e 0x21c46a4880c8b97) (w 0x200c56b88448bcf 0x15f42f3895b1802 0x179e00d8fcf0aaa 0x229c408895b11b9)) (q (w 0x155457a85b509da 0x20543dd85e70afa 0x1eea2f3c34b06ce 0x67a2f3c5e70e1e) (w 0x6c6cb88bb0c4a 0x1eec2f388151052 0x22ec438419f8696 0xd2c3dd801b033e))) (q (q (w 0x11420cfc01b1f9e 0x3c2f3c45b008a 0x38407484cd07da 0x256c85f88531f82) (w 0x155457a857d114e 0x1c3c2aa857d0b6a 0xd2c1b3861d033e 0x200a0cfc7bb102a)) (q (w 0x44cc235434b8baa 0x191c2aa83f3225a 0x15f467486bb0de2 0x67e1b387bb033e) (w 0x67a1b3c11d0625 0x67e41387bb0e1e 0x201471986550f09 0x2034401801b1f86))))))) (q (q (q (q (q (q (w 0x62c70944cda24e 0x449c40184cd0b6b 0x1eec2be801b1f86 0x1eec5ad881a899b) (w 0x187e38e8a648bab 0x1eec26685d51006 0x3cdc47244cd833e 0x26ec40c45d58afa)) (q (w 0x3fe440b45d58baa 0x3f0c3dd819f0baa 0x1eea2eac81b0036 0x13340cf81250c3e) (w 0x22f47b544cd8baa 0x21bc2be891d069a 0x133440d45d58036 0x187e5bc8a90899b))) (q (q (w 0x13341d39127085d 0x458c1a0442f8f76 0xd061d382db0e32 0xd061a091570ffd) (w 0x45848ae865522bd 0x15f4367870f1466 0x1eec2178341101a 0x44c40a44341899a)) (q (w 0x133c235442f94e2 0x458c57246e58986 0x13343dd8719074e 0x1bd60328c24899b) (w 0x1d9238ec4f51c89 0x392a3b2c40d1c52 0x13d476382cb0ace 0x5c1f387950e46)))) (q (q (q (w 0xbdc3bf840d08da 0x1c3c31290571466 0x16e400d84ed1b2e 0x20a46d18a7f0afa) (w 0x13341a087bb0d9e 0xd0400d8f7a8683 0x35e44754341904a 0x1b6c2be8d8f1fae)) (q (w 0x19dc31d86150b82 0x456c6bc836287cf 0x18ec30a83e710de 0x34448ad43e78e1a) (w 0x31ac83444cd8e1a 0x42ec86445678afa 0x456c26689190cce 0x18ec38683e7074e))) (q (q (w 0x2c021f3c2db0c2a 0xd2e1a584cda18a 0x6c7e783e70f76 0x15f479b891c87cf) (w 0x24743878d5c8f7f 0x365c32486470afa 0x3d744a988008fbb 0x365c3ee86490f7e)) (q (w 0xd041f387bb074e 0xbe42f743e7833e 0x1c642b347bf9476 0x3c13590588acf) (w 0x441429383ff0e16 0x1af436183a520d6 0x39c19282ef1242 0x202c42684e90366))))) (q (q (q (q (w 0x6c0cf834107ce 0x6c7e7834a84d7 0x67c1a0826b0ace 0xc941d387dc864b) (w 0x2b3a192c34104d6 0x195433e84a50da6 0x204421c83a50e12 0x33a435f82208697)) (q (w 0x18941a583868443 0x15f46cb870f11ee 0x6cc11088050ffe 0x15f42b383250ffe) (w 0xd040cf83e704d6 0x22f41d588c484d7 0x1cec81d43259d4a 0x159c26685d48697))) (q (q (w 0xe1e3dd801b1f9e 0x21a21f3c5670999 0xd2c110885701fe 0x3f3c1f388450366) (w 0xe1c3dd857d0036 0xd2e0cf834104d6 0x43f2110c1b30441 0xc947bd42c5858a)) (q (w 0xc961a5826b0036 0x1c9c1ed80650885 0x125c2c88e4b0f7a 0x33d451d853709e6) (w 0x38a420680fb14fe 0xe1e00d8f7b0697 0x1554462870f2205 0xf6e3dd8387103a)))) (q (q (q (w 0xf6c7bc82211f01 0x15f400d86db070e 0x67c1a083250f76 0x67e413801b84d6) (w 0x67a110cb050a6d 0xd9a0cfc7bb128e 0xc5c769426b83d2 0xffc2ee432583c6)) (q (w 0x5e46234341837a 0xe1e0bc87e086cf 0x17ec1edc49d0ce9 0x1aec870854704e2) (w 0x26521f3c7070e12 0x153c29f44cd87ba 0x17f44d4822a89d3 0x1ae436a86d71812))) (q (q (w 0x1c543308ac50e0a 0x1aec27445378726 0x17560458f468acf 0x372a369c0e91561) (w 0x152429f473b8e1e 0x5e451647bb89f6 0x1f763318ad88f7b 0x151a3ffcc59001d)) (q (w 0x25e4286482f89d6 0x20ee00981fa9073 0x322a41ec1c71e35 0x15d42d648438c4a) (w 0x14a41b78520909f 0x214608a831286df 0x14c245dc4730c69 0x232e63f848f0d62)))))) (q (q (q (q (q (w 0x7aa466c6270cfd 0x23462ff85fd00a2 0x2ba45338aa51595 0x23963878c5e91bb) (w 0x23ae276819f103d 0x23ac0af8d811041 0x20820afc5770b5e 0x57e475815f12be)) (q (w 0x15de435819f10d9 0x23be0968c4b0889 0xcc03282c31e15 0x241e094812f05be) (w 0x4ba485c4ed1041 0x484410491d8066 0x144189492189da 0x2124276884a925f))) (q (q (w 0x25061ee877e9093 0x2e2a4a3c49d0d49 0x67439549578a9e 0x16f47cd860492b7) (w 0x1f8c4bf883292d3 0x20ce77e89568fc7 0x14fc4abc6bf0c09 0x14ee29d843492e3)) (q (w 0x25e633684290bf9 0x262e0e984151d85 0x26ee67887af0ed9 0x4a4097803307c5) (w 0x22c66149bd990e 0x1fac0828aa293a7 0x53c0a48ccb13a6 0x3e7c02886b693a7)))) (q (q (q (w 0x28961ad90d2941b 0xdda519c6c31a49 0x545964a3b82ae 0x4bc288850d0066) (w 0x1b0c29f4a3f8252 0x2174276885a94cb 0x2a2e276886c94cf 0x12ec3be4aa38aee)) (q (w 0x1dcc3e68638954b 0xd3449182ec9587 0x1b2475c4ac785b6 0x5cc5164acb8d96) (w 0x1abc42185de945b 0xd5c17182df032a 0x13b40cf88889087 0x154c69c87fe959f))) (q (q (w 0x1da23ffc4231226 0x105c596879f0676 0xbdc11981fa8677 0xb243b444178332) (w 0x197404e87cf05fe 0xec219dc4ed0676 0x18ec66b479f86ae 0x2b662a885b295af)) (q (w 0x1b8a572c2911199 0x102c2204ae98b92 0x191c2ee440b98fe 0x1b3c3868a8e95fb) (w 0x127c2508df8951f 0x13c428644a182da 0x9cc24f81669603 0x10cc2a342738a8a))))) (q (q (q (q (w 0x2c1624c84329607 0x2b624f6c9ed0a19 0x3c040974ad98e2e 0xd40eb4b0f8252) (w 0xf5c31688b683af 0x17ac63785e89627 0x2cee3908704963b 0x16ba59ec18b0b65)) (q (w 0x15d42d74b4f88ee 0x2dce0908d8c96b7 0xc4a5bcc7171b4d 0x3b9a1c8c1210722) (w 0x189c3e04b858aa2 0xd6c0d090148f83 0x8ec55041a19452 0x2e362c685989543))) (q (q (w 0x6140584ba3896e 0x23ce0c888f29797 0x11aa5f1c6ad0a69 0x16f421486c50ae2) (w 0x176c3038d6897cb 0x6f41a083151786 0x36941668ab107fe 0xd1c2ee4bc38b7a)) (q (w 0x13fc1a4434785ca 0x1b548a24bff8e6a 0x8941ca83769803 0x1c3c0af4395867e) (w 0x3026702898482bf 0x2a0a607c0e50a49 0xb3418a8a15009a 0x305607382ec942b)))) (q (q (q (w 0xa6e2dc8f450535 0x1d92480c9010a15 0x167a3b2c06500b6 0x10a43ee4c25895e) (w 0x30e61488e7e8fbb 0x3452016c02d2211 0x132c05f4c4787e6 0x311c68f4c65815a)) (q (w 0x319e14881fa988f 0x29aa635c2910f3d 0xb0c6b74c6f8d5e 0x15d42bd8cb298ef) (w 0x1512642c5af0b66 0x1bc4774c87893a 0x331e649802c993f 0x17b4470825d1dd9))) (q (q (w 0x15ec8484d238b72 0x34e45ad846a9a73 0x8cc1db4a6994d2 0x16c5014d498472) (w 0x353e7a0859a9407 0x115262dc4ff18b5 0x2e6203dc42700f6 0x2d5a5ccc29906fa)) (q (w 0x123c25f4d5d84b2 0xbf26b0c59f0b36 0x11bc1f54d79a11a 0x303e1fa8c0e9afb) (w 0x363e27f80e10a45 0xb8a6cac36d1ad1 0x3a6d0c231045e 0x1dea067c029019e)))))))) (q (q (q (q (q (q (q (w 0x106c2cf4da58e26 0x36de32290929b4f 0x1c12695c3f91a55 0x58c2d94a47948e) (w 0x372e5b18c609b8f 0x29a26e6c00901d5 0x25ec7f54dd18a92 0x378e164883c92f7)) (q (w 0x3aea6f6cd5f0b65 0xa243424dfd8526 0x17fc02882089c0b 0x133c65542098bfa) (w 0xa9456a8c309957 0x2b561f6846a854b 0x10ca618c63d1fb9 0x151a6b5ca491ad6))) (q (q (w 0x16c3944e138242 0x155c4244e3380ca 0x153429f48498aa2 0x154c6574e3989f6) (w 0x3e7c50684309c87 0x39c623b85869c8b 0x11dc23584c10b0d 0x13c441e82fe8983)) (q (w 0x1c546854e918d6a 0x3a7e05481669d27 0x126c24c88c70a7d 0x3aee31f8fdc9d4b) (w 0x31ea761c5b91755 0x1c6c1524c7b813a 0x2cfe59f85d8854b 0xa8c0c380ab0cd5)))) (q (q (q (w 0x306e3888c1a8cd7 0xc1e36183070a8d 0x1ac429f84070bd1 0xa4476f4ed389d6) (w 0x3be60458c989ddb 0x33e219ec2c90679 0x199c5ec4f01a20a 0x142e1eb850a9e17)) (q (w 0x44823eec6070fb9 0x1a6c0634f0f80ee 0x3c6e38a86a88d37 0x3c9e16a811b061d) (w 0x18ae04084210c55 0x3b8a56dc0e515b5 0x8d42e84ee39daa 0x37360068dcc8ba3))) (q (q (w 0x3b2e2908ecb0ae5 0x317269dc1751a75 0xe5c7004f418daa 0x3d0e1ff8bec9c03) (w 0x3a6a5eec71517b9 0x47c6a049339266 0x3d1e71987aa9a83 0xc9e19381831c15)) (q (w 0x382e2de860b20cd 0x9e01384810801 0x232a46fc10f11bd 0x8f4133448d891a) (w 0x232e1088267867e 0x3d6e4d886af1449 0x3a9a7b5c92b025d 0xa446b681ff0caa))))) (q (q (q (q (w 0x3de67e384889d4f 0x20423f1c7e30255 0x1a9a7bdc7fd154a 0x71424c81ff04f6) (w 0x1adc33087130862 0x25fc3038f9f141a 0x1ff43ef880d1ef6 0x155c2aa88050a92)) (q (w 0x22ec6388d7c9ef7 0x31c600b82370b92 0x1b0c2038f39173d 0x3ce609085410a8a) (w 0xba622cc450861 0x109c7c84f7f8286 0x25b6282896c9f03 0xc4a7c3c9530add))) (q (q (w 0x79c52f8f8f84ea 0xc4c19f8f869f37 0x1aec11382cd0b7a 0x3e1e06a850309fe) (w 0xb3419f830305d9 0x100468386508607 0xb942ed85d908fe 0x16f42b788b506d2)) (q (w 0x13fc35d82270016 0x35628280d50a06 0x34406a83031f0d 0x3544d686c481ab) (w 0x89c11485bd059a 0x342436a846a81ab 0x3840688db10d8a 0x176423f824b05e2)))) (q (q (q (w 0x79c11581b90bb6 0xc0e06a82cd0b7a 0xcfe18987010d89 0x17fc16680cb01a2) (w 0xbc2068c5bd0606 0xc0e0dc85d90496 0xc0c11581171f35 0xb342de80d501a2)) (q (w 0x8ac2838aba81a3 0x36c431f846905e2 0x6f485b85d90862 0x13b444440d58012) (w 0x19441b4822a8a0b 0x36c41fe830305e2 0x42dc06a85db0bb2 0x297c0f4800f037a))) (q (q (w 0xb342de85ff0bfa 0x261c82440d581a2 0x1b3c337895301b2 0xb342de8de71c6e) (w 0x3e0420040d981aa 0x26142ec81bd17ea 0x1b1428384670ca2 0x34416685bd135a)) (q (w 0x36606a866101b2 0xac6d88f81001d 0x16f40dc83030bb6 0x364233c0d1059a) (w 0x3c85b843081b3 0x19c47cd8601009e 0xb342de80d903ce 0x3dda06ac0d501a2)))))) (q (q (q (q (q (w 0x284400740d983d2 0x3660f480d90adf 0x15be00781bd0add 0x3442de80d90bfd) (w 0x14642ed40d981aa 0x254c36281b90606 0x180402783130e02 0xb342de856f03d2)) (q (w 0x35606c80d501a2 0x3662de80d10add 0x1942181c42d1f21 0x176423583690cc6) (w 0xac5fa83fd05e2 0x176a015c5bd001e 0x8ac36c802b1eee 0x18042fe81e708ce))) (q (q (w 0xc0c06c80d1059a 0x1942015c5bd01aa 0x1b140f386650dd2 0x11ac36c85010456) (w 0x17646d883fd05e2 0x119c00781bd0bb6 0xc0c06c80d1059a 0xac21484230b7a)) (q (w 0x181c414402b81aa 0x192c4a940d18056 0x366280846a81ab 0x2bf2233c501133d) (w 0x14660de846b07fa 0x198e3fe8aa50fbd 0x3c36cc5031c6d 0xb342de84670a32)))) (q (q (q (w 0x1fea374c429085a 0x2012380c1710252 0x9a43f186638cc6 0x11e4178801d0e02) (w 0x17741a384870c96 0x3c36281bd07fa 0xc54078811b0a7a 0xb342de830b0626)) (q (w 0x17dc303860b0c12 0x344374842d0056 0x1772374c0d504d3 0x3632380c1bd07fa) (w 0x3c79382cd060a 0x17dc2de86e90e02 0x9a6134842d0056 0x1ba64348a730fd1))) (q (q (w 0x11ac28086d50d89 0x9a421482cd0b7a 0x10fc4f485b084d3 0x3c9c0074701894a) (w 0x9a474c83190fc7 0x9a601585f7085a 0x1ff616683151505 0x1dac66f84f30a69)) (q (w 0x12c425487950f3a 0x3bac5f780171afa 0x21aa3cec2911386 0x101c403879d0ffa) (w 0x25ac1874889910e 0x21e44448e990632 0x182416685c1106a 0x9a401585f70c16))))) (q (q (q (q (w 0xc6484b8a569113 0x242a4cfc2cd1d32 0x21ea444c88904d2 0x297e41b88091386) (w 0x223c55dc4ed1131 0xac30382691112 0xc4c027901884d3 0xb340de81b912a6)) (q (w 0x20743ce87fa9113 0x182c30485c1102a 0xac2fb899f080e 0x1e7606882690a12) (w 0x9740ec80390255 0x1e54312875f0cfe 0x65400b8d7d0bba 0xf5451b8eeb17de))) (q (q (w 0x21ec52f829100de 0xbd43ce88371012 0x18242de85e10b82 0x9a428484070c16) (w 0x34401585f7133e 0x400b8f6c83b3 0x1dac3b0879507d6 0x22242ee479d8ede)) (q (w 0x1e7462986251113 0xf545f784b10952 0x21a443b806f1386 0x76440188310aee) (w 0x170417a87fd01a2 0x182c30485bd0bc2 0xac2fb899f080e 0x11aa0ecc2690a12)))) (q (q (q (w 0x3d0c1a0856b0906 0xfe406a88888aef 0x46c39a831317ca 0x300c3628577001e) (w 0x764216842909f6 0xb342de85f704d2 0x46c2a340d58056 0x35a20ecc4fb01aa)) (q (w 0xd0417886e70906 0x151a134cf43037a 0x3a413445778246 0x9a40ec800e84d3) (w 0x16f427d86c50aee 0x3540158607059a 0x6e41b882f083b3 0x25a40f38f8e84d3))) (q (q (w 0x15de06a82cd0456 0x198e33189750fc1 0x22ba373c6e110ed 0x31c37386630dc2) (w 0x1b9e39085a30b4a 0x20fc43a8a2d0fed 0x1e7433186e88f3b 0x169c2d480c71ef6)) (q (w 0x1c2439086e71b1e 0xf546e983a30cda 0x8f4124809b0bba 0xc5418c834d0496) (w 0x6e44fc826905e2 0x1cd45ff85710aee 0x181c30482cd0b82 0x34005802b0c16))))))) (q (q (q (q (q (q (w 0x16f450f86c701c2 0x26e55989688017 0x2f4c4fc836513d6 0x92606a82cd062a) (w 0x198e1a1809b0455 0x1182005c1170015 0x1b5481f46e78dae 0xd0400781e90c0a)) (q (w 0x6e4178824b068e 0x2c06a82cd0b7a 0x1ba60de8cd8868f 0xb3436280d50dcd) (w 0x3ddc17846e78b7a 0x17d40f489690686 0x35401583470dce 0x16f416686c50016))) (q (q (w 0x27e433182ec868f 0xb342de86c5068e 0x4464235434781aa 0xb9627e82e506ee) (w 0xbc2331c5810ded 0x2acc33882e50dd2 0x16f44b485770456 0xd1c00580d5059a)) (q (w 0x1894371882a85cb 0x16f417885dd069a 0x375a1a3c19f07f2 0x254c13545778372) (w 0xfe42bb8671859a 0xd1c41046e78b7a 0xb34373800f037a 0x3a0ecc00b03b2)))) (q (q (q (w 0x2c0ec80e90ce2 0x7662de83f90aee 0xe3c4f581b916c1 0x19b4600846a868f) (w 0x76406a81e90c0a 0x2aa21fcc5bd059a 0xda417246718222 0x2f0c12482f10c92)) (q (w 0x3a474c81bd0682 0x16f40ec83f9001e 0xd1a005c00b059a 0xb3418a8f031566) (w 0x3542de81e90c0a 0x22d455b834683b3 0xdac04d42e5862a 0x3c593836513d6))) (q (q (w 0x9240ec82e50196 0x26e06a82cd062a 0x20840ecc5030a8d 0x92606a811709da) (w 0x3a6418c8671001d 0x28dc3fd42e5859a 0xec41bd8313038a 0xa4416682f1069a)) (q (w 0x7ec0e290fa868f 0xd1c16681950372 0xa4412482e51242 0x40cc015424981a2) (w 0x182c40a42498492 0x207c124802b068f 0x3dbc51b42498016 0xda61488879100e))))) (q (q (q (q (w 0x195433f8a451ee5 0xe40e284a90c0a 0x1bc0958a371d4e 0x20743fd829105ea) (w 0xb921b4c2cd06d2 0xda440a42e581ba 0x2c06a86090b7a 0xb94015860b01a2)) (q (w 0x48441b40d18492 0x21ea1b4c83509da 0x3c4095806f0242 0x201a1fcc4ed0ff6) (w 0xda41fc88791e2a 0x92417280d101e2 0x2c015860b0c12 0x34404d881a81a3))) (q (q (w 0xc6417283988137 0x201c276880881a3 0xb96485881e8493 0x3441b4c00b0242) (w 0xda40ec82e481a3 0x1bda1fcc0d50016 0x9a22d0c6f30b42 0x41bc4a9851901da)) (q (w 0xfe42a285631eba 0xda406882e508ce 0x182406a800b0136 0x2e2de82cd0056) (w 0x1bcc23e90b51f5d 0x191c36786ff13fa 0x446485a86628057 0xac302842d0a0e)))) (q (q (q (w 0x38dc18989531c16 0x1b3c0f4800b0b7a 0x198c2ae409b8c8e 0x11f439d40d18b42) (w 0x42d488c85dd0aba 0xe844a98e0b01a2 0x191c367800b0b7a 0x17cc503855c81ab)) (q (w 0x191c2de85d92232 0x34636780d081db 0x34485a824322a5 0x10b421380d501da) (w 0x346323800b0b7a 0xcc40a0815d02d1 0x11840158d210622 0xb4c0688dbb0c0a))) (q (q (w 0x7a400585bd0136 0x365c2b0402b88d6 0x48c30086090abe 0x191c015804f0222) (w 0xae23581e90b7a 0x169c6c683a32009 0x158204dc57b0912 0x1804304809b183e)) (q (w 0x16f42ee824503d2 0x206a04dcdbb0016 0x2d72068c2dd0f8e 0x2114429882d1616) (w 0xe4c06ac0d110aa 0x50455483110582 0x1c92076c1e902e2 0x34440b4243863a)))))) (q (q (q (q (q (w 0x3b4121833f0582 0x90e0f486050a26 0x90c2448f9309cd 0x6fc550809b0aae) (w 0x17740ca90b5048a 0x36ec235800b1ba6 0x7a42de86010c12 0x26e007802b023a)) (q (w 0x1b0c18e85470abd 0x90e1c983130622 0x157c198895d0a8d 0x226c635886c84d3) (w 0x212c1b4c899106e 0xc444ae837b0a8e 0x1fba1fcc1e90486 0x22644368d671f3a))) (q (q (w 0x13b42ca8dd511fa 0x198e1ab89ec8b43 0x228a338c7cd1175 0x22bc42088851872) (w 0x20b461c884c8dcf 0x1b9c3318853108e 0xfe40a185a11036 0x9a4302865509da)) (q (w 0x16f430086090486 0x2c00781e91b76 0x359c7c987ec87f3 0xfe443c888f10d6) (w 0x47404d824304d2 0x18246dd802b0016 0x16f430286550c02 0x9aa04dc00f03d2)))) (q (q (q (w 0x192c115895305a6 0x16f4302866f0136 0x26e007846b03d2 0x192c121cdd30bad) (w 0x19bc115855f04d3 0xc4c38282d30be6 0x16f41c9871721c2 0x168664e822a87f3)) (q (w 0x182c6ac90d1035e 0x198c19888fe8cc7 0xfe4005855f1ba6 0x11ac2168427009e) (w 0x1584007809b03d2 0x3c04d8427085a 0x574076816487f3 0x2c0ca81bf044e))) (q (q (w 0x26c025804f0056 0x2cea2b0c3f9001e 0x254c3dc90e1063a 0x17742ed864b0be6) (w 0x16f46e985570ac2 0x13c015846b03d2 0x15861fc800f0136 0x11f40ca80ed0b61)) (q (w 0x192c2eb85d90892 0x2c18889530dfe 0x10b4213855d009e 0x3b62de81e90bfe) (w 0x17640ca80d11091 0xb04169822b0c96 0xc7419f800b0b7a 0x16f486885ff01da))))) (q (q (q (q (w 0x13c015846b03d2 0x10b42b0855d0a0e 0x3c04d842707f2 0x21ac635889081db) (w 0xda2373c835111e 0x157442486e709da 0x36a41bd83930016 0x7a42b080ed0be6)) (q (w 0x13c213842d0056 0xae007809b07f2 0x182c80181af1c8d 0x13c1fc802b01db) (w 0x339a015c00f0136 0x5c406a409b8746 0x363416088db02ca 0x2c0ca81e90096))) (q (q (w 0x356007804f01da 0x1b3c7f0847d0ded 0x2c2de90b501aa 0x7a40278f8b01da) (w 0x1764007846b0c96 0x16842de846b0c96 0x3c02781e921a2 0x13c4a98da881ab)) (q (w 0x3542f9800f03d2 0x3b6122848881ab 0x89c027804b0135 0xb9204dc00f01aa) (w 0x28ca06ac00f085a 0xe4c19841659b9a 0x3540b2831314ae 0xac23581e90016)))) (q (q (q (w 0xae04d800f009e 0x275a04dcdd30cc5 0x11fc16985d9035e 0x182c2de8663067e) (w 0xac04d85071cee 0x11ac0f4842d009e 0x3734292402b801e 0xb4c4a7409b89fa)) (q (w 0x5962ac85d481ab 0x116a0f4c3f31d75 0x1eb219fc3ed099e 0xedc1d986e304aa) (w 0x2eba1b4ccf10f5e 0xd450743f9866a 0xc8c1e44037806e 0x386456b44278306))) (q (q (w 0x2382283c63b1fba 0xbfa2aecabf1b26 0x150a2b0c2fd20a2 0x29f438545a18866) (w 0x19f22eac6c70d56 0x1c548ac45f39586 0x198e38b8fd48c17 0x14ea00dc5e10035)) (q (w 0x62488a453b809e 0x1ba60c18e608dcf 0x245a37bc57b22b9 0x64456c473b8aaa) (w 0x1eb636a8a4c8f3b 0x23723dcc6131955 0xf7448047ed8e3e 0x1d9603787648ffb))))))))) (q (q (q (q (q (q (q (q (w 0x41c2416c1f11549 0x30c2076c63d01da 0x994468483187de 0x342a41ac6a30bfe) (w 0x381a41bc7130daa 0x35cc235483f92a6 0xa2e1ac828a908b 0x1ae44d682650bfd)) (q (w 0x21261128aae908f 0x1cca425c4ed1115 0x4bc032805b16d6 0x214e11785cc909b) (w 0x46e006811b1605 0x215618a838f0615 0x7ea444ca8b10d5 0xfdc2ed45c38b86))) (q (q (w 0x44c007488b8c12 0xcdc19a82fc916b 0x16f4304890e866f 0x23760718fb691b7) (w 0x6f40d984491069 0x3f7466b85bd0bfa 0x2d3c2d944498c0e 0x5340228e8c906b)) (q (w 0x2e142a8818514e2 0x67c44648e1821e 0x20aa480c89709da 0x1ca00dc81f0036) (w 0x9842f7407382ee 0x35f4221490f84b2 0x19bc4d64917888a 0x257635e89029243)))) (q (q (q (w 0x33a245fc1cd117d 0x1fe24b4c4fd0aea 0x154c62b49d782ea 0x1c1a507c10f140f) (w 0x12140614a2d8daa 0x291630684369467 0x1dea01bc033006d 0x371462c477b8e2a)) (q (w 0x13f42ba88e694bf 0x2b6c00f8de491cf 0x37452b4a7181ce 0x3a7252bc2cd01c6) (w 0x144428684ef09e2 0x1544734814c94fb 0x44c2a98d889517 0x2a96166830e9543))) (q (q (w 0x2a865508e59001d 0x2aa62a983231d1e 0x154408485030a81 0x4a4658812e955f) (w 0x2ade1438c549567 0x344a3d2c7a50b35 0x153c59e4ad789b2 0x2f7256cc71f09b2)) (q (w 0x3f6c2224adb872e 0x1f3c3e8876f1c66 0x1c4c71f47d18cba 0x2c0e3b58b2895fb) (w 0x14c2585c1770b3d 0x314c5a34b299f2e 0x314c4c04b3b8c4e 0xf645ca84469303))))) (q (q (q (q (w 0x2cf62048bf2888f 0x14a2509ca1305f9 0xacc1534b4f87f6 0x345400f8976854f) (w 0x1dcc3384b618d7e 0x2dae253859c8ce3 0x19d633a89ad0e15 0x1f34231863518a5)) (q (w 0x16d638f85b4975f 0x1eb25e1c4231899 0x26b44cb47ad8e2e 0x9a423549978456) (w 0x4841f342698daa 0x151c2fd870a97a7 0x2fce367872097cb 0x2f5a5ffc027049d))) (q (q (w 0xda42cf4c018242 0x2d34785910486d3 0x94c12b85ee969b 0x380a2f7c90f076a) (w 0x6d43104c5589fe 0x383262bc5d70bba 0x1b1c36b86e1124e 0x17b264ec393149a)) (q (w 0x13ac35882ff1896 0xdfc3964cab8d6a 0x339e3178e049963 0x11aa674c60b1c89) (w 0x2e414b4d13945a 0xa5e2c785988173 0x101c4174d218956 0x2a7a417c9f1136e)))) (q (q (q (w 0xe5c2504a9f849a 0x3c245d74d59821e 0x35f607b90749acf 0x1ad401b806506e5) (w 0x389c5f784450f2e 0x3ec2048f530a6a 0x36262348f4086e7 0x3bfa6c7c2cb0ac1)) (q (w 0x2a5c4f54d93893e 0x11ec05884e0952f 0x2a403b80c5017a 0xa9452a8af28163) (w 0x32ca152c2b706da 0x185c484845708f2 0x170e0e385c288f3 0x242640b832314c5))) (q (q (w 0x19842de860711a1 0x27ae4f5881691a3 0x36ca52acdff102d 0xdb440b4a6389b2) (w 0x36a62ba8d0e9967 0x31f26d9c19f1055 0x181c6694dbb81e6 0xabc1e74dd78b7a)) (q (w 0x67c42542af86d6 0xd0e1a1822a9097 0x29be2208a6f0d05 0x13ec5688ecf2261) (w 0x2d3e2bd8b4e9bcf 0x378a57bcaf7102d 0xc646cd42cb8596 0x33e40074de3859a)))))) (q (q (q (q (q (w 0x32f603f8cbc9bff 0xa941e94e059986 0x3fec35442a586da 0x381e15d84dd079e) (w 0x7ba705c8bb0a21 0x355400741ef84da 0x38660ca89149c1b 0x223a71bcf6b1689)) (q (w 0x151a447c19f09da 0x96479d4e3f9dfa 0x391e17f82fd066e 0x39862e4847318e9) (w 0x31d2057c0af0e15 0x279428880170b92 0x96484c4c75922a 0x39de16188cf05fe))) (q (q (w 0x39c12fc57b04bd 0x326c5504e9d8ab6 0x326e08c88d69543 0x330a753c42108a1) (w 0x3edc0d883270dd2 0x154c0c18aa0864f 0x30cc4de46e98646 0x3740848d1c937b)) (q (w 0x23c459982f29867 0x205a1b6c36d06c6 0xb1c7624315862a 0x14402184529667) (w 0x3aee56c82e49987 0x3aee75d857b0b69 0x35da762c41f1f05 0x33b26bbc62507aa)))) (q (q (q (w 0x2aac40b4ced8c26 0x155438f8c969557 0x10c0208310992f 0x11ac0c58c969dff) (w 0x15d42da4c9785ca 0x2b6441482e5192e 0x155412f45b59052 0x2b66564881684bf)) (q (w 0x20744148ebb0b69 0x325e12590bc8b6b 0xb8a5b8cb71102d 0x1c5464e4ebb846e) (w 0x389431a4c9d8636 0x1f82712c471097e 0x6dc46e4f0397aa 0x45045628cea9e77))) (q (q (w 0x14144494ac58796 0x205c56488288a0b 0x33ae00e800e9593 0x22527a0cacf1125) (w 0x23ac410484b9096 0x138624d84e091d7 0x11aa134c2691359 0x11ec2704f6d87fa)) (q (w 0x13861ac877288f7 0x20927b7cab30f49 0x6440b49a19342 0x2636313898c8033) (w 0x15827bbc9c50031 0x106c4984f7b81e2 0xb4407082f08837 0x3e0e2c6911e9f03))))) (q (q (q (q (w 0x2e624f3c62713cd 0xdf48174b9986fe 0x180c89184589f0f 0xdfc4e34f8f88ae) (w 0xbf416583009f23 0x3e4e33687088597 0x318245ac8b518c1 0x255a45ac8b50212)) (q (w 0x107c87149578086 0x2fc4574898c883f 0x6047874ae98c4e 0x32fc65b8fec98c3) (w 0xe940b54cb78302 0x1347c7416b8156 0x8fc0534cbf8082 0x25f2053c0c5017e))) (q (q (w 0x32e43f040bf8cda 0x1fda11fc829104a 0x441488347f79312 0x32e60c588349313) (w 0x233a787ca4908d5 0x1ac7044f8f968a 0x3e6e1d38171025e 0x3e527cec1c51b69)) (q (w 0x371c6434f958ed6 0x321e4728e211d4a 0x296a6e3c3d51085 0xb7a52dc46908ca) (w 0x3c6480f4c6f98de 0x7346334f1982e2 0x32c61be8cb098cf 0x148a7d6c3f520ed)))) (q (q (q (w 0x15e636885791d96 0x10da368c2a71905 0x12744be4ecb9e9e 0x43c68c4f4f8a7e) (w 0x1e5e3cb8f3e9a33 0x1492593cb27102d 0x1940954f3f8d76 0x10742a98ee69f5f)) (q (w 0x358e3068d62883b 0x1acc358908905c1 0x16465ce85909f7b 0xdbe2ac83f306dd) (w 0x1c12599c6cb1665 0x3d1a6a9c6691aa6 0x163c5b54f479c52 0x3f060c090ee96d7))) (q (q (w 0x205a6b5c4691ad5 0x3945a742d185a2 0xe8c5164b4f8aae 0xc8e19188169f87) (w 0x4ba636cc6d0e71 0x8bc80a4fc78026 0xd546a483b71916 0x1e7438b8ea49a93)) (q (w 0x3f3e4ff81289f97 0x205a0dbc1b7102d 0xb6c16c41ab8356 0xbae175881685b3) (w 0x205a177c2ef102d 0xd9440b42ed85da 0xdae1b5881686cb 0x205a073c0e7102d))))))) (q (q (q (q (q (q (w 0xbcc40b42f185e2 0x3ae16d80ea85e7 0x205a077c2db01dd 0x38440b40dd81ba) (w 0x38e071881681c3 0x205a074c0e9102d 0xc8440b42e785ce 0x6c60d888168643)) (q (w 0x205a18bc317102d 0xb3440b43198632 0xb3e1678816859b 0x205a0d9c1b3102d) (w 0x6f440b41b98372 0xcc616d8330837b 0xcaa196c2db0659 0xb6c194432b85b6))) (q (q (w 0x6fe16d81be8653 0xdd20e1c2db0385 0xba440b437585b6 0xdc61b8881685d3) (w 0x205a47bc8f7102d 0xe6440b49d593aa 0x35e16d80d68733 0x205a543ca87102d)) (q (w 0x2a5440b4ac19582 0x2a7654e8816952b 0x205a4fcc9f9102d 0x261c40b4a319462) (w 0x2ad655a8816930f 0x205a55ecabd102d 0x2a6c40b4ab19562 0x2c2658488169537)))) (q (q (q (w 0x205a57ccaf9102d 0x304c40b4c1d983a 0x30d661a88169827 0x205a616cc2d102d) (w 0x23c440b48d991b2 0x2f265e4881691e3 0x205a601cc03102d 0x1a3440b4c4f989e)) (q (w 0x29d653a88168d1b 0x205a631cc63102d 0x33fc40b4d519aa2 0x33ee67d881699ff) (w 0x205a06dc0db102d 0x366c40b4daf9b5e 0x35c66b888169b37 0x345239ac735102d))) (q (q (w 0x314440b4d1585b6 0x36766ce881698a3 0x205a49fc93f102d 0x81c40b444b8896) (w 0x396672c8816840f 0x205a732ce65102d 0x2c1c40b4e8f9d1e 0x3a8e7518816960f)) (q (w 0x205a74cce99102d 0x3dcc40b4f219e42 0x3dc67b888169ee7 0x205a525ca4b102d) (w 0x3f6440b4a5994b2 0x373e6e788169fa3 0x205a488c911102d 0x40ec40b4d999b32))))) (q (q (q (q (w 0x331666288169fa7 0x205a7eacff1102d 0x2a6440b413b8276 0x3f5e85388169533) (w 0x205a7ecd0ed102d 0xc9440b4fdba16e 0xd061a08816864b 0x205a563cac7102d)) (q (w 0xb6c1c547ed8fda 0x3ede7db88168717 0x205a60acc15102d 0x316c40b4d959b2a) (w 0x24de49b881698b7 0x205a122c2db0489 0x109c40b4a15942a 0x3b616d80ec884f))) (q (q (w 0x205a2b7c56f102d 0x146440b45778aee 0x334e66988168a33 0x26a7bcc2db1ef1) (w 0xb6c6e6409b85b6 0x267e4cf88169b9b 0x205a369c6d3102d 0x239c40b400b8016)) (q (w 0x215642a881691cf 0x205a224c449102d 0x312440b4aa5954a 0x2d8616d8b609893) (w 0x205a6f2cde5102d 0x295c40b48dd91ba 0x29c6538881694af 0x205a6f1cde3102d)))) (q (q (q (w 0x2aa440b4327864e 0xa9615288169553 0x205a550caa1102d 0x2a5c40b46e98dd2) (w 0xabe1578816952f 0x205a048c091102d 0x3cec40b4f819f02 0xe6e1cd88169e77)) (q (w 0x311a562cac5102d 0x30cc40b4c4785b6 0x3a7674e88169867 0x205a6ebcdd7102d) (w 0x28f440b436d86da 0x205e65b8816947b 0x387a16dc2db06dd 0x27da1b7c3e512c6))) (q (q (w 0x35aa4b1c0150026 0xa4c1004cb78aa2 0x222e2de888a9fbf 0xb8a570cf5915c1) (w 0x19dc4164fe1a102 0x7fc5368444905b 0x3fb60cb82e29fd7 0x37b61c987171bd9)) (q (w 0x2fce3858bf30e11 0x3d74472830511ad 0x1c3c2a78c869fe3 0xb3c3624c879eba) (w 0xd344c64ff78dae 0x3bc40cd8fcc9ff3 0x37147358d889de3 0x347a679c5b319e6)))))) (q (q (q (q (q (w 0x114601856f0d7e 0x3f3662d845108b6 0x2e02335c66b13d5 0x13ec7678ad10196) (w 0x1382568c549150a 0x2a3438544e186a2 0x3424336861112e2 0x14fc35f86bb0a8a)) (q (w 0x17d462c49718846 0x399c546800f0e16 0x14fc28186bb0a8a 0x3b847f44a8d8846) (w 0x3a3a5c0c6270c5e 0x152c5c54c598322 0x13ec39d4b8b89f6 0x399e6c0846a8e77))) (q (q (w 0x1cec2a780cb11ae 0x13ec2a78dfe8e77 0x153c291873b1aaa 0x326c235473b89f6) (w 0x235e39d857b0aea 0x147c2298e6919d5 0x14941fa8e0c8a3f 0x153c6e28bd10a3e)) (q (w 0x1cec2bd857509f6 0x1acc5c4451f91ae 0x8cc429452585f6 0x1cee0c182a48467) (w 0xefe38183bf0e15 0x219a429c6d50e05 0x2244451889b1e62 0x326e005801891af)))) (q (q (q (w 0x268e43889a31755 0x31d2675c1150121 0x24925b3c9e516ce 0x1ad427882ff18f6) (w 0x14960e6852498eb 0x1e763ce847711e5 0x175a479c10f0a8d 0x35561f7863d0c26)) (q (w 0x30aa3c3c7870f99 0x1ac463a4dff89fe 0x97413089929c1b 0x3a3e14086831cd3) (w 0x167a523cc49148d 0x1bbc3284e759cea 0x3b3e16882ec8ddf 0xca23f6c18b0fd9))) (q (q (w 0x53a1e3c14b078e 0xf1c1cb81630652 0x1774126802e878f 0x3a6c1e3424d8376) (w 0x20821e3d03d0e16 0x13ec1e34ee1833e 0x3c35f824d0d76 0x114c24e842115fe)) (q (w 0x252c2ac845b0c12 0xf1e1f98d871df2 0x6f41a086ef05e1 0x3c5f3824d078e) (w 0x1b0c232842115fe 0x116c30984530d7e 0xfcc6c38ef90ab2 0x209c63388188683))))) (q (q (q (q (w 0x7ea1e3c8151052 0x734754859f0cf2 0x21cc437887510ae 0xc8c0ca83c7120a) (w 0x51c0a585dd02e2 0x35440738e9d0906 0x1afc21c85c1133e 0x11ac20386131296)) (q (w 0x10dc0278cc309fa 0x116c30484fb0682 0x3be42ac83f308a6 0x60c19443c79b0e) (w 0x156428b814b028e 0x19e418e881a8cf3 0x19e62ac85170296 0x1f1c1948f2d0625))) (q (q (w 0x52c0b88679074e 0x1b0c28b8581028e 0x13ec21b804f1986 0xfcc229845b0c12) (w 0x11ac1e38ef90ab2 0x252c6c384fd0682 0xb7c7fa88668a2f 0x243c6ec4581917a)) (q (w 0x209c0e685251ca2 0x66c415882106a6 0x13ec40c8815122a 0x191c36190fb0b02) (w 0x145c7bc86250c96 0x10dc661804f078e 0x1824203834108d6 0xfcc4a5845b08a6)))) (q (q (q (w 0x13ec27e86bf0ab2 0x13041a0cd871df2 0x7243e943c789fa 0xb7c0cb819b0d66) (w 0xa0482644c185c6 0x16065c68eb88a2f 0x24c43f0846d1619 0x16043428b8d0526)) (q (w 0xd6c41088b30a2e 0x129427584c106a6 0x208c41388151052 0x184c30480311056) (w 0xf1c75082db001e 0x13f41a08dc509f6 0xfcc23c42db9b0e 0x3be427e86bf0ab2))) (q (q (w 0x3b821e3c3411b0e 0xb6e1e382db09f6 0x3544410819f1ce1 0x13ec1a08dc505b6) (w 0x3b8461742db89fa 0x1a121a0c47709ca 0x12f414985170b02 0x205441487e11a42)) (q (w 0x20ac4ef8353104e 0x108488288211046 0x3ff21a0c34108a6 0xfcc4b4857b1b8a) (w 0x361c007807f1b82 0xf1e2ac82db181e 0x8a210c4c516fd 0x3a7a011c4530096)))))))) (q (q (q (q (q (q (q (w 0x8c738856d0216 0xd0421091050302 0x3512011c07f0ab2 0x156448d43418c12) (w 0x2ec10c40238046 0x4e40b340bb829a 0x12c272856d0176 0x11dc738804f00a2)) (q (w 0xee44a58457185e 0x347c54a80230c2e 0x3c1e3807f0682 0x37042ac8c0f1b0e) (w 0x116a011c3f305b6 0x5c4765404b9932 0x109405dc8230b3e 0x11ac1a084570ada))) (q (q (w 0x370423b84a500fe 0x184c02584c309b2 0xb6c0118d87181e 0x303c00783f30ab2) (w 0x8e6c3855905b6 0x208c3fd8eb70fc1 0x114425284d909ba 0x12e309802307e6)) (q (w 0x15ac68f80cf19ed 0x445c418858709fa 0x14ac0cf8c2f086e 0x219a067c5950096) (w 0x381c3f042db922a 0x1c544b9817102ea 0x210c4ef881b069a 0xfcc3fd91051056)))) (q (q (q (w 0x20846ba86130046 0x15f47a040cf819e 0xee606788228683 0x298a1e3c5a502cd) (w 0x7404b44218e3e 0x16cc5b081931a3e 0x184c01183f30842 0x25e38f87db09b2)) (q (w 0x16ca210c5bd1a0d 0x15426c83c713d2 0x3c6ab80cd0196 0x15ec2108437093e) (w 0x12c1dc87db12d2 0x745b08d1e8097 0x200a1e3c3f3011a 0x204c76280971086))) (q (q (w 0x15ec1e3804b08d6 0xd041dc87db12d2 0x33c309802307e6 0x12c28f88228097) (w 0x20c421b404b819e 0x1f6c2c3409788ca 0x311c35f80811aaa 0x373404d8d1f1b06)) (q (w 0x8c1f9804b0012 0x442c075404b8c26 0x148429486bf09fe 0x184c01183f30096) (w 0x3c261862a8097 0xfcc27f846b1a2a 0x130c753409b8c26 0x316c00740cf88d6))))) (q (q (q (q (w 0x179a075c3f30096 0x2362067c0cf099e 0x3aa1a0cfdb0d7e 0x12c1a083f3019e) (w 0x129405d40cf8c26 0x179c2b6896908d2 0xd040078d2f0b7a 0x12c2908c5b0c26)) (q (w 0x2ee06784fd07e6 0x1fec097817102cd 0x13f4290856d0046 0x115c01f804100aa) (w 0xd04067800f0176 0xfcc0258c5b0c26 0x5c41e989fe807f 0x1a543fd88230b3e))) (q (q (w 0x175c17382e90d32 0x179c252803f12ee 0x25a427e800f1a3e 0x12c62d8341019e) (w 0xfe309802307e6 0x2bb4025c0230ff5 0x1a43f040bb89ba 0x2ec3fd8815025e)) (q (w 0x308a05dc02309ba 0x184c421881b2002 0x2ee05d81b307e6 0x1c0a067c8c51031) (w 0x177c35c868b0d2a 0xfcc30980bb12ee 0x3ae4eb88128177 0x67c40481750fdd)))) (q (q (q (w 0x137405d89b901d6 0x208c011803f0a96 0x208a05dc03f0aaa 0x4372075c03f0aaa) (w 0xcac84242e78102 0x199c1738c231d36 0xadc38a87b885cf 0xee61ab82e28683)) (q (w 0x28b41e3c6890e15 0x10c02083128843 0x2cc115445188aa 0x2ce33384a31442) (w 0x1b1223cc04f125d 0x6e42ef44c185a2 0x152c41044c38c7e 0x42542f644c5807e))) (q (q (w 0xfcc41381cd03fa 0x133e40a80bb0c26 0xbfc2f286dd1159 0x1aac35980fb19ea) (w 0x1b7440944e58d62 0x16dc2eb862509ca 0x184c1f984cf0d56 0xbfa267c19f0046)) (q (w 0x2c6a272c0fb1f6a 0x18fc1e3c8f9078e 0x6544bb85df0d72 0x133e30983f3099e) (w 0x35bc3638dcf0d89 0x13947da86dd1006 0x714132826d0ef6 0x342446886b722d2)))))) (q (q (q (q (q (w 0x7a441581950c4a 0x16f488b88311fba 0x2ec30983f3099e 0x9960cf802305ea) (w 0x1312267c3f31f7d 0x199c60c426584ca 0x99480088f8898b 0x11aa272c4c507e6)) (q (w 0x41c42ef84e50842 0x400447c86b90c26 0x6ca210c3f304ca 0x1084272c195122a) (w 0x13f404d442184ca 0x184c27289768137 0x2812132c42104ca 0x15b4611893306ea))) (q (q (w 0x210a1bac9530daa 0x67c409861307e6 0x8c01f854b1012 0x1c541a088448843) (w 0xfcc800861306ea 0x67c2108803056e 0x152c01188091002 0x2062210c265007e)) (q (w 0xdd423544e5993a 0xd046b984e510ce 0x400413286130e2a 0xe221a0c2b707e6) (w 0x2ec30983410c76 0x219c1dc88568683 0x8140788fce8713 0x177c0ca838912a6)))) (q (q (q (w 0x400413286130bae 0x3ac267842107e6 0x15ac2c343898682 0x1b1416080d08773) (w 0x144c0ca83b90ba6 0x133c1a083890c7a 0x2ca068c03f0aaa 0xdd423582e7089a)) (q (w 0x404c42b42e78d72 0x445c4bb82e710ce 0xe24312863d01a2 0xfcc8008341099e) (w 0x2ec01f86130046 0x199c74d40d184ca 0x206435c837508d6 0x3ea44bb85df0c7e))) (q (q (w 0x99430983f320e2 0x21044e087f885cf 0x1a5c07881610dba 0x1b1c2eb830d0c4a) (w 0x1c2c60c83310d7a 0x11ac24e8c232012 0x115404b895306ea 0xfcc0df8009003e)) (q (w 0x3ac05d854b0c26 0xb9c122803f0046 0x3042025c04b01a2 0x25e38a86ff0662) (w 0x39ec2eb86a90d82 0x8940f4863f0476 0x2ec30983f30096 0x3b8406882e70046))))) (q (q (q (q (w 0x99440c803f0a96 0x166c4fa85d48097 0x1b743fd89ff104e 0x11c42c686cc81a3) (w 0x167c2cd8cf1091e 0x19dc068881b21ce 0x254c2e088211056 0x2c1f986130986)) (q (w 0x19dc56480230a96 0x2ec26780eb0096 0x12e1328819007e 0x206a068c2651031) (w 0x3340b740eb8f26 0x10dc007849f022e 0x3ae1d18b1501d6 0x177c0b0c6b9078d))) (q (q (w 0x210c07581bf12ee 0xfc2a5861307e6 0x133c41540eb81a2 0x56c49940eb81d6) (w 0x11aa0adc6d50ae6 0x56c05d80eb0166 0x344025803f0a2a 0x8140658cd88167)) (q (w 0x2cc6aa907101da 0xe8c02580bb07e6 0x131423540b381a2 0x2cc014907112ee) (w 0x1454025861302b6 0xfe06883a3007e 0x8ec73d80970d51 0x18fc2eb85df0d82)))) (q (q (q (w 0xfcc112900103d2 0x34405d86130046 0x11e4228403f807e 0x2ce0078953012f) (w 0x7c22a849d1d35 0x1aec8b4809b0c7e 0x380c4bb85d71aaa 0x184c1f9803f1cde)) (q (w 0xfe068804b0176 0x380c7ed84ff0165 0x130c02580bb1cde 0xfc16683f30c26) (w 0x25c601404b81a2 0x184c26180bb12a6 0xfc02582cd07e6 0x2a7c060403f81a2))) (q (q (w 0x167425a8e968097 0x2ac51940978e52 0x61c4f5866b0546 0x3144070800e8137) (w 0x28e429840b39bd2 0x2ee2c786570826 0x2ba2060c7131a21 0x8dc33f40cb869a)) (q (w 0x3461aa828d05ba 0x2c62075c4b71a35 0x18bc14688f90d8e 0x2cd2076c22d1362) (w 0x2a320adc3571b8e 0x7a6735854f1b8a 0x32ba102c48f175d 0xf5c67142458aa2))))))) (q (q (q (q (q (q (w 0x144400b81a709de 0x233a132c72b0a1a 0x28fa146c9930072 0x27ba151c51108de) (w 0xb761ab9013203a 0x1742173c65d1639 0x15fc4a843418472 0xc840d882f286eb)) (q (w 0xee632a84a28713 0x39c016896b0121 0x604058402d9bc6 0x22bc0bb89ae8123) (w 0xf1e43a88111142 0xc2a209c1f10ef9 0x741bc44219196 0x11361ab8c6e886f))) (q (q (w 0x2dda228cfd31029 0x14f41894455935a 0x3cc07b8722898b 0x4ac01a8560899f) (w 0x1d543af84cf1416 0x41ec3004035a0c6 0x108c27444e58bfe 0x13f6161803489d3)) (q (w 0x144e55881bd1efd 0x11a623284690b05 0x445228ac55b15ad 0x11466d45178302) (w 0x39c19181130296 0x1a341b645298a9a 0x86e10d881486db 0x38c41185511a31)))) (q (q (q (w 0x3a298c8210646 0xc8c0c8853d9cb2 0x32cc17645618aa2 0x14c42b088228ad7) (w 0x120c1b145319042 0x20521b1ccb311e2 0x64454541b38366 0xc8c29881131046)) (q (w 0x4240ec45319042 0x7664ec800f080e 0x7642b0c9091051 0x76602a80770106) (w 0x7642b082930fc1 0x76640a8183103a 0x154c03f81830a79 0x208419181d90116))) (q (q (w 0xb4417741d98a62 0x654191853d81ba 0x24244b0907c8aff 0x31241b589eb1172) (w 0x60c19180e3150e 0x37942a34581821e 0x3b9a2c3c10f0646 0x2640228587027a)) (q (w 0x15fc00745878b02 0x1ba42c0858700ee 0x20840ec8201032a 0x3a0ecc81500aa) (w 0x2dc440c457f9226 0x161e1b58f3a8b03 0x237a2e8c9390a89 0x76441083230aa6))))) (q (q (q (q (w 0xc8c52b8e3e8ba7 0x36bc41088190226 0x10b45c488808bab 0x3a422f2c547080e) (w 0x1c3a18101066e 0xc408985e507be 0x1ac42758511024a 0x3c11c850d09e2)) (q (w 0x143435686e11042 0x37407185d513ca 0x2c41de816c800f 0x1c49140318152) (w 0x1fda003c5d3102a 0x60c76b433793f6 0xc8c0ec8007077b 0x42a43f040079042))) (q (q (w 0x205440e882507ba 0x104c41441d98a62 0x76440a881d0fc2 0x3f7a0ecc531066e) (w 0xf7e3f0882900da 0xc8c0ec871b0e75 0xa920ecc0071056 0xc8c53a42a58e36)) (q (w 0xc60c680308827 0xc8c06e82d10ad5 0x174e0de88dc8ad7 0x3c2ca810f0061) (w 0xa942b58cb30ba6 0x764209818d0646 0x208429880071056 0x2c60c680b08063)))) (q (q (q (w 0x23740128b250455 0x2c40078a870b0e 0xc47ec8b430792 0x15ac65985310b2a) (w 0x20ac0ec818d054a 0xef2018c323000e 0x14a440f40b1950e 0x3a018c8210062)) (q (w 0xc8c0188daf0162 0x20ac2b58cb31042 0x1e41086e9000e 0xd8c09884691ccd) (w 0xce472e813b11e2 0x1c2a018c2070646 0x31244f583c31cbe 0x6c404483891172))) (q (q (w 0x424089800f0b0e 0x10ca058ccc50646 0x1c2c2a3866f0ce6 0x15c46ac846a8277) (w 0x29432684890276 0x139c1b589eb0776 0x3c06d85030b2a 0x82c6a140a59552)) (q (w 0x101405282f30356 0x224047800f15f2 0xc8c058814500fa 0x2aa466280310b0a) (w 0x16fa018c595040e 0x1b5c1678ff70bf2 0x3a5413b8052814b 0x1c2c05286bf0a72)))))) (q (q (q (w 0xbac101820d0dae 0xf244938a55059e 0xba41e1905880a7 0x35341cb805313d6) (w 0x374007811300fa 0xc8c662803101c6 0x167a018c595040e 0x2960b88053866e)) (q (w 0x30cc07181310ba1 0x1c12058c5530646 0x27ac1e283c11cbe 0x3c0d883891892) (w 0xe5c0588d1d0226 0x6340528c33012a 0x345a018c3230062 0x14c401887150646))) (q (q (w 0x2092003c821000e 0x37476740319946 0x2c649c8542814b 0x7c0458de50b41) (w 0x36e07180090296 0x34cc45a8d4718b9 0x3094476859a8277 0x14ac103832683b3)) (q (w 0x1af41764203800e 0x82e0c18908840f 0x1c2a106c32305d9 0xa961cb8323040e) (w 0x109c672823b057d 0x292c1918203072e 0x82c10682cf1f6e 0x203854a))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,106113140441140),(5,127008962437172),(12,8412152194057900466201),(13,68176633847892),(17,125908377215129),(19,116561655931021),(21,4868350302393597628638938247872644),(22,8117540287061985271860),(24,15301517385),(26,252569993189088508187565563908),(27,47832446869511),(31,132506520821961),(37,71636529450414700315607172),(41,1080973871396167712),(43,508946894765039623),(56,633901773564580930585797074976),(57,653661659850430338636724617220),(61,70126220870269782511984775),(67,65289853509024612403519621),(72,72543814219039465127682183),(75,240186664709563568393329623044),(77,8154397735417671721012),(78,56631425687559),(82,846777895284269108),(83,62871669612198455084646532),(87,1071983718196297894),(88,65289927305008103275249796),(89,8449577176790337634356),(92,752686888506613150203798364169),(93,508963389251969103),(95,140754468790479),(96,132506252337342),(101,103912238358629),(103,100061396860953),(104,4169459592355054501933),(106,860288146155643045),(107,100067571884085),(108,118211661643980),(109,4665489063924219173377764836286516),(110,84122639949876),(112,117107988783156),(113,84122639835188),(115,117108257234996),(116,117107988668468),(117,508960089106145319),(118,68727060570157),(119,954845044417790005),(127,9445196884334564794393),(141,69521167673662057521537171),(157,77380107865387375046746244),(173,8560320643241081315381),(175,139103322202328),(176,132507057807532),(178,7859218300090709098629),(181,96218006110353),(207,16980287575),(208,563012082606710829),(213,95119098552372),(216,92919806599220),(217,125905154768936),(219,95118829854772),(220,125905692565556),(222,125905155432500),(223,774711505958502453),(225,1026915284114505781),(228,508963389318750249),(234,17531416839961858464342022),(235,10847144907794660253705),(236,3579073721550351441952),(244,8523409190180961452199),(247,1035932929870848134),(257,869298092444385332),(258,1010196855121254346185310306348),(259,1130506872912248884),(260,71939646596776408280121521),(269,8560118009300698333224),(272,34155881069802362142638084),(273,220455974060076),(281,55531914272813),(287,8855464055268851851312),(289,71335183677961896652873934),(290,1013428127752708249),(292,117661972496408),(294,69219341984059481622904965),(301,30239925592079),(303,1013427027905683604),(306,30226281788179166657871912),(307,12819341489),(308,75868655501516755722420398),(309,1040435979809603719),(313,65289927079802283383455878),(315,131957436235919),(325,562985690569318417),(326,34088551882759),(331,53332153073743),(333,463926291318824992),(337,382850503782170649),(339,132503634845841),(343,77378373754327766762922036),(354,4362559541),(357,2287643987311497232388),(358,12282388532),(359,12550823988),(360,12013690932),(363,1139534964633067667),(364,837769598262722613),(365,1135007169977425956),(366,563005484463300661),(370,1753300),(371,7424169085695848862992776976465966),(373,846777896962129972),(374,846777896961998900),(375,828760198978109492),(376,846774597487591476),(377,846777896022474804),(379,59380540940324),(385,8560329705974398378119),(387,968382783818195111),(394,106115288719412),(395,101717107875892),(396,101717107744820),(400,106115288604724),(401,106115288473652),(402,1040435979809529908),(404,864792845495894069),(405,864792845495762997),(406,833265997897203765),(408,864792844556238901),(411,1080973871396167761),(413,83818490207334062617256912130041872292367278346125316),(414,4501284810151336271898),(415,72846340893926240267346056),(416,55529901105197),(417,138001394286764),(419,128108608659496),(420,124258908332187),(421,3800461672582050406425),(433,139101979811892),(434,106115557187636),(435,436900845800923153),(436,37782510936674313141977120),(437,106115557072948),(438,9335079428127294914612),(439,55531041890309),(440,139100905906228),(441,2292164853695851285129792976248857),(442,9445872508951267483836),(444,972895731307806868),(449,174826644299830),(451,79171347292193),(453,1139537709519003701),(455,106115691372716),(456,968380035039117478),(458,138551284441263),(460,828762946817654836),(461,8117526774615043514420),(462,70126220906301878401376392),(463,1040432681274720431),(476,936862535235256431),(479,137454926962849),(483,623994323614014656020375576624),(488,77378373754333265394868369),(493,1080995317645107374),(495,1080943080305401892),(497,454910296843141124),(499,9445813947860111515798),(500,30225949719762040749342724),(508,4021678473083544305710),(517,463924642991120452),(523,463926289976598566),(525,309512213788597724866498904108),(526,118211393167513),(527,127007486189713),(528,467996952189886081485147242632),(535,65289853400915678338400390),(539,7969961830873553772677),(541,3689691127350883926025),(547,563005483926495240),(548,596759038729724023150413791284),(549,66498779337646440899985460),(550,563012082606809141),(552,1031427681042202664),(554,7010546468910376026160),(559,463924644199129120),(560,8523413684433733386406),(561,224306412503116),(563,1139534965237276850),(572,896320791733747847),(573,8855513638850856026253),(579,138554573168781),(582,56630687965263),(584,62129655373872),(592,968387732090126486),(602,53331481591825),(608,1126024165750628404),(609,8892375604548789968948),(610,64987548226606215304986790),(612,123709689569425),(614,563012082606973001),(615,1751930493294796804),(618,16980385975),(623,1085491219684073617),(624,1842040971433844782),(625,72543851193610551338565832),(626,70126220951341722898841734),(627,1080987069898621072),(628,1040455223410835657),(630,712789),(635,101716168220724),(636,1153027066045136950),(638,30831297996714905113403396),(642,123159665344608),(643,76473450461726246140805320),(645,46734747738185),(649,4645209124457215273262413169860660),(650,132506252288153),(651,932349586739216529),(652,76473007717344430653481012),(655,123709488275657),(658,463909248687333417),(667,1085495069048840375),(669,1035947224730230935),(670,828752501658509364),(686,13503521121745284743238),(688,869282699281301556),(690,6376087637),(691,1130527215958171846),(695,70126147164364874680680500),(699,8449626711987856973876),(700,9335038908376978964614),(703,8523364146484884848772),(704,118210452439092),(709,33853944789819433645621292),(712,12913283854333041557564),(713,8389009453),(730,123708011053128),(733,213861857525859),(737,247725470450524196),(738,436889300391763993),(741,56629077106735),(743,255041945181172799619350069264),(755,8560262142083443753095),(759,463909248888594464),(761,2515298598550835377058386100469804),(773,16174932161),(783,3800421132488084480022),(788,436896996973273113),(793,68726255222829),(795,110016824881920224040419396),(807,14905478154053365456928),(809,9298244508218461790415),(817,123708951240879),(818,8892375605650314879142),(824,33853944789815585354924076),(826,8855473096557329760428),(832,4169450593401734242312),(835,596759340850327303037004316812),(845,636374026570292702559656312968),(847,77380144857964065217847501),(859,132506655170726),(870,33853944789827131569438764),(872,72845455315073572302602373),(873,8449568153646620778548),(876,1139534964968538259),(882,132505782591689),(883,1013423728363749521),(886,16778125366),(890,454903699236659205),(891,1153045213960839369),(893,1157556511042060466),(896,77379554481005889621368857),(910,51682885181459),(913,213856219611140),(914,7121289990349184696480),(915,216055242866692),(916,218254266122244),(917,5704687652),(918,213858904293420),(919,222652312633348),(920,3318039),(921,224851335888900),(922,959351393092788276),(923,21761550277852453192908804),(926,3350793),(927,68726255132717),(930,3800421132488487018521),(931,3219739),(933,3350811),(937,3350817),(939,3219749),(940,3252517),(942,3350821),(945,3252519),(946,31133455808768451700531209),(947,3350823),(948,216057927548972),(949,213861052039244),(950,217707194990636),(951,216060075294796),(952,222105241501740),(953,224854020571180),(956,105007051849766),(957,8892375605649107067056),(959,59380540940356),(962,17181819073),(963,2990397),(964,3187007),(966,175375997321260),(968,59380405968901),(971,4169324483266855952406),(972,3252549),(973,3318085),(974,8302007728900069138585),(975,562985691710398512),(976,3252551),(977,3318087),(978,1837530776884404256),(979,222657145061452),(980,68726255427661),(981,217709342736460),(982,123709756547255),(983,8389140539),(985,3318097),(986,3318111),(989,123709488275654),(990,436884902009708561),(991,4058747614811174461495),(992,563012082606710825),(993,9335065928324669931654),(995,138542827675701),(996,3285357),(1000,2271904725501417404109033662783506),(1001,2213848004917117108228),(1004,2213848004917117394950),(1006,1085494519158989007),(1009,7932928714642998476932),(1010,35737685041184),(1014,1085491218207932468),(1022,55531042054180),(1023,574474001627545014367587459225),(1035,7969822186296535294004),(1046,1031386441974095889),(1047,7932775547170254880841),(1049,1013428127551529045),(1050,1153045214162165920),(1051,132506655138011),(1052,5704745013),(1053,216195324652363781),(1054,17531453724441157293981700),(1055,842274297670369446),(1059,9261337509272361509036),(1060,138551351550127),(1061,139103523487844),(1062,1842012383460196377),(1063,8302021240249244057760),(1064,7932955736241568268441),(1065,17181819099),(1066,7121267469051774681140),(1092,117661972824128),(1093,1040457421494190213),(1095,139104327958615),(1112,463922444504809545),(1114,1040450275608043652),(1115,68726725189700),(1116,12953575596),(1117,13429734148748914237484),(1118,4026982453),(1119,463909248217456662),(1120,463922444504735766),(1121,1071984270166614182),(1122,47832447057945),(1123,17181819091),(1124,67624126308374),(1126,563012083211083824),(1127,34088551882774),(1129,118761685926041),(1130,10268893316),(1131,9297717512285738139702),(1133,1040457422434017446),(1136,8302003220352303825049),(1137,534845713204365852970920181800),(1138,1139542662556950734),(1139,1013430326977044532),(1140,900804042945904692),(1141,2072790),(1142,427891448395448396),(1143,64987510797125380663877640),(1144,139102986444852),(1145,118211594469529),(1146,123709823844545),(1147,1139534415548227636),(1148,1564844),(1149,3732359554131351948591392383705097),(1150,977365238222078024),(1151,101167352037526),(1152,139103657705574),(1153,101167352135830),(1155,3173168776439746789401),(1157,1753173),(1158,833201119059836952),(1159,56629546967087),(1160,55617339895198896143892503),(1161,1040449724912705683),(1162,3691421732),(1163,97926681115942210632744964),(1164,140754468831420),(1166,17593863954439),(1167,7969822186296669438016),(1168,138004750196908),(1169,84122639433780),(1170,3172948079714691497988),(1171,106115355779241),(1172,106115288473640),(1173,30240126607365),(1174,105007722922016),(1176,3320765255823988736044),(1177,1126032410477519020),(1178,139104395731133),(1179,959370087072161844),(1180,968384434159108228),(1181,828762948696719423),(1182,1153027619828400281),(1183,990910129816936500),(1184,486445391383535689),(1185,8892362091551219982469),(1186,5192891139275221143035983352750153),(1187,77380144848943670346965168),(1188,55530236583941),(1190,8560262140434176327816),(1191,105015844151461),(1193,12819292332),(1194,869295345343078550),(1195,8781690626611434561671),(1196,56631627382820),(1197,55531041890345),(1198,138001058816150),(1199,1139534415481462938),(1200,16779108527),(1201,46732801024005),(1202,139103322153148),(1203,1153045214162190489),(1204,1031448024424554697),(1205,100615582834820),(1206,1017935026518900883),(1207,7969898747490334834833),(1208,1040450275608486089),(1210,508942496047505425),(1212,1044962122311327951),(1213,279807093639166696103831240745),(1214,17181941998),(1215,900803498021822473),(1216,37782916710999636557479940),(1217,2140029502323630850052),(1218,76171182117838041390874820),(1219,139100905914420),(1220,1139537713613619393),(1221,463918594066161671),(1222,563012082606768164),(1223,9335097462319832735945),(1224,9335097462319832735908),(1225,34088551882790),(1226,563012082606972996),(1227,1017928976788996268),(1228,454892702644117542),(1229,436889300727177233),(1230,6644473924),(1232,1026867449184034857),(1233,564561111289226873199609421888),(1234,8855464076159572877366),(1235,62128917127200),(1236,633898146676441616215547707565),(1237,9445818464106941382829),(1238,16845750444),(1239,562985691106377760),(1241,97311141625888),(1242,83015275585544),(1243,55531042127945),(1245,1783494176277905440),(1246,454916894382882841),(1247,8855464086055177527368),(1249,328801260268757017),(1250,8389140533),(1251,4095636594410358423596),(1252,10133700633),(1253,8412616117598292582454),(1254,68727664648261),(1255,14905766384429181534240),(1256,109953914445833),(1257,65288783381669163500634128),(1258,846777897297674292),(1261,4169401049959085973529),(1262,53331213426705),(1263,8389099573),(1264,508960089106333764),(1265,495452588020785190),(1266,8389492821),(1267,68727060865092),(1269,106115557081140),(1270,8389304380),(1271,68725181546556),(1272,454910296977907782),(1273,8560320698774472466596),(1275,46733808017444),(1276,828760199582089268),(1278,17181941980),(1279,105559626096665),(1280,15973703870),(1281,328793011515498503),(1283,1040449724912705686),(1284,105007051751446),(1285,30240126844950),(1286,132506655170695),(1287,127008023060633),(1288,8560320698775009263749),(1289,391851654649405462),(1290,106115154108468),(1291,68727664943205),(1292,16779165879),(1293,3726571094801937383449),(1294,118761685925911),(1295,1126024165952250003),(1296,1949883),(1297,8523260544995784310824),(1298,562979093835259945),(1299,118211795673241),(1300,563017031214342189),(1301,113260906021007),(1302,17181663422),(1303,65893467769502801541128334),(1304,76169411045734638318420020),(1306,9445818464106941358256),(1307,328789163828887577),(1309,9298023808193461969043),(1310,9445602261633181294644),(1311,382848854380511257),(1312,508946894765105169),(1313,8892267488468502978696),(1314,72846377778403339872559238),(1315,348489024481890060399170095508238422376500),(1316,120411020517574),(1318,140754267152567),(1319,968379483134885942),(1320,1031448570488528965),(1321,60480052568102),(1323,7342632904283420532788),(1324,6789068420597026693172),(1325,77380550627778094438154447),(1326,56630419439654),(1327,70125999554385140944257157),(1328,121508518387858),(1330,118761685827763),(1331,117661972742198),(1332,9445818456959042101408),(1333,563017031214735420),(1334,1071983720074371111),(1335,571996608583481896766594908208),(1336,65289853400911828973822004),(1337,508946894630887441),(1338,1153027619828146228),(1339,77380144655277889710121120),(1340,436889300592959505),(1341,463926292795432998),(1342,46734479269894),(1343,56630687752199),(1344,7933045790087140098086),(1345,869295895434641574),(1346,123709488275606),(1348,137454054547639),(1351,139104396026044),(1352,463918595878494230),(1353,1044962122310688903),(1354,7969952822025031721012),(1355,636364051456599902767356641332),(1356,9445872477611091984436),(1357,1022418281489924148),(1358,968391031027605556),(1359,15905955972),(1360,65289927264466361451225140),(1361,139102583783488),(1362,828762947891413044),(1363,508966136420106257),(1365,9445818439364641030196),(1366,495452589698654246),(1367,123709487784083),(1369,1842020079102066713),(1370,9445872480361213517876),(1371,562985690569449504),(1372,16778772591),(1373,131955757547605),(1374,828762948294066228),(1375,56631627399206),(1376,12282175540),(1377,37480722248663321169739820),(1378,5192893603971444587754761239969844),(1379,6789203543977064112180),(1380,106115153920052),(1381,4612240023311276949550),(1382,116558434312327),(1383,139103254085719),(1384,139103322169557),(1385,1153059506068365489),(1386,981901830581199045),(1388,132504104656948),(1389,16175128769),(1390,869295895434543257),(1391,140753663148204),(1392,2535581007851886648687804327264297),(1393,118761685852295),(1394,4612194985665198825513),(1395,140753663484076),(1396,68727060865084),(1397,1130533264211607716),(1399,17181294764),(1400,9298185943824139460677),(1401,132504104681649),(1402,633901773527669425848832401556),(1403,1130509071935504436),(1405,828762948696899734),(1406,1085491220020109513),(1407,117108257235078),(1408,696339),(1409,27203930345656096844718084),(1410,1035942826683719814),(1411,959367337286344756),(1412,824251650474549300),(1413,53331683188761),(1415,1787969187931750425),(1416,117112149426308),(1417,563012081533165641),(1419,15101075640),(1423,4612194980714980483113),(1424,508960089106292761),(1425,6493974569610130817105),(1427,846777896961876020),(1428,4169450601101000327247),(1429,216195324652478471),(1430,3136320334185749331972),(1431,508960089106317320),(1432,62128917159968),(1433,4612127419023585878035),(1434,46733808074805),(1435,31131979875570177766735876),(1436,17181941950),(1437,15053106176229601189969),(1438,436896997912944648),(1439,71335183677961893228970025),(1440,4575067281746565644332),(1441,106115355779217),(1442,1787959290313760772),(1443,1837530776884428881),(1444,283757015711555592),(1445,80274080784516),(1446,16980517077),(1447,1013427027905290373),(1448,125352715100245),(1449,495452590638030889),(1450,3173083187703512612868),(1451,283758665985802284),(1452,19042611016973841802141704),(1453,9445746396066469290144),(1454,508942496047636512),(1455,118207634522244),(1457,14429642884),(1458,37480722248671019093557292),(1459,37783064316475227085643820),(1460,90712461066248),(1461,436896997912944672),(1462,59930162405413),(1463,1085473625686278304),(1464,118210453495860),(1465,118209782366374),(1466,34088551653395),(1468,123709823779009),(1469,70125556787483128968192145),(1470,2072769),(1472,309519165997400627436425879556),(1473,132504104698001),(1474,123709488152729),(1475,1153060609606656188),(1476,463924642386993193),(1477,118211795869897),(1478,53332421566544),(1479,37480832969667857997201445),(1480,118210855485512),(1481,391843407506776071),(1482,68726255394893),(1483,16980123838),(1484,277318216169031397509389680656),(1485,118209782145156),(1486,8389353532),(1487,968378385771675814),(1488,2072640),(1489,508960090314432585),(1490,40134926139417),(1491,968391031362158617),(1492,127008023158985),(1493,563012082607079492),(1494,288265014660677676),(1495,123315045791168742289932332),(1496,4612172442375006044204),(1497,8389099579),(1498,68727060865109),(1499,161079661477892),(1500,138553766846549),(1501,68727060865060),(1502,288265014862004268),(1503,33852284393686771224117264),(1504,16980517054),(1505,8560329699926144762006),(1506,141295566585920),(1507,33853243727977340482420752),(1508,1139542110049198132),(1509,123708950913159),(1510,16980517047),(1511,16980516918),(1512,981902929958609095),(1513,1153053460432142519),(1514,53329065615377),(1515,118211795820694),(1516,16980517102),(1517,1787976884513071108),(1518,132506654875838),(1519,9445868005349290639462),(1520,22542136057861),(1521,67625804152854),(1522,75566387090065758589608086),(1524,8781695141208057897161),(1525,1085494518957662409),(1526,990910129817288852),(1527,360328107062009881),(1528,563009333827764284),(1529,1080994767486582974),(1530,108312969494662),(1531,436892599463739424),(1532,247720521641435143),(1533,9298285040065083605182),(1534,990910129816895557),(1535,584371778990724007074964283556),(1536,118211795820727),(1537,117107988676660),(1538,1819489987478298665),(1539,968389381893333000),(1540,76171182117838041390915780),(1541,1135030266232520901),(1542,76170591758970140204089492),(1545,139104395567156),(1546,7859159753297231028276),(1547,1085494518219350166),(1548,15973769406),(1549,16980418753),(1550,139104395649076),(1551,118211795796118),(1552,6107603012),(1553,16174817452),(1554,53331481927712),(1555,463926292258414633),(1556,1085494517548261569),(1557,68916741670855888258367620),(1558,8412688192242478899252),(1559,138553499295951),(1560,1085494519158907076),(1562,16980516916),(1563,83567782993952),(1564,4169459609948582846505),(1565,131947905490976),(1566,1153052362061701318),(1567,17181843628),(1568,118209849516210),(1569,563012082606932016),(1570,9224335917139552092294),(1572,1130504672546816052),(1573,118211593429015),(1574,8560329699925943435414),(1575,77379074744119408820912144),(1576,968391031362986036),(1577,8389492827),(1578,8449599694788474601619),(1579,594282553966873517552186196101),(1580,68010047252092371845816372),(1581,972894630654926900),(1582,1153058959668330702),(1583,1153060608935772366),(1584,936832844864520327),(1585,118209849516084),(1586,8892262976621531725960),(1587,4169428067157797052452),(1588,563005485335814217),(1589,4612194960923569856553),(1590,145691330953243),(1592,4132561611055247695909),(1593,13466573575556983988228),(1594,2089330851418863430236513182613508),(1595,562985691240636452),(1596,463906499438460975),(1597,463924641380319239),(1598,2089231806845254059076751080964100),(1599,56631426162767),(1600,277329702366427932968436203593),(1601,7674638256168252850309),(1602,9445746394417000407200),(1603,9335133491666540486857),(1604,855752655589834790),(1605,563017030878896181),(1606,1076486768202145926),(1607,1076488417469587590),(1608,1013431426489106636),(1609,123709890928846),(1610,8302007727800893161668),(1611,1044961022799487149),(1613,69822218027972258880102425),(1615,64987510797125381267914777),(1616,1035888394213187625),(1617,6778691657),(1618,563012082606833724),(1619,4612194980716322824252),(1620,123709488251033),(1621,968330550303973414),(1622,65288783485265699161669767),(1624,1751935993403334700),(1625,139101174472756),(1626,508960090515644448),(1627,8486515704233505390745),(1628,1153045214162165953),(1629,62128916791313),(1630,7969898764533436194951),(1631,574474001738252496559116836999),(1632,508963389319012425),(1635,8302007727800624390277),(1636,463918595744276548),(1637,7969822190145161560199),(1638,990912328840544404),(1639,62266690256615718287179910),(1640,9445818463007429754929),(1641,8892375604550803234868),(1642,62128917299273),(1643,1085497268072390820),(1646,131403518713964),(1647,1842020078028251140),(1648,232759931426677612220204130308),(1650,7121298999747664085137),(1651,563012081197359145),(1652,8892371100950370779329),(1653,968374535467466804),(1654,77380144848955216427032752),(1655,53332421566496),(1656,68723839180832),(1657,9445746394417134641312),(1659,1126026915805282482),(1660,990910679573217413),(1661,7268863942936511954996),(1662,53330676228118),(1663,544758000333941088812128059444),(1664,140753663148207),(1665,140749032390806),(1666,9445818456959310553289),(1668,1044962122311262409),(1669,140754267545831),(1670,14430150809),(1671,1085491219885859020),(1673,140751314452670),(1677,62127776063527),(1680,62128917241935),(1681,33853723433395249075404844),(1682,972894631594926228),(1683,1040450275608510671),(1684,436884902143926289),(1685,8449622214436684669076),(1686,1153045214162190481),(1687,118761685926023),(1688,1080994217999245484),(1690,68723839262773),(1691,127008023134343),(1692,77380144799408472895103136),(1693,436889297707253777),(1694,16779059393),(1695,1139528917520589001),(1696,118211594543239),(1699,138003206561927),(1700,562985691106353184),(1701,3800421130838347161625),(1703,15052980061144839979040),(1705,9445858998153123594415),(1706,1085493419445952713),(1709,7969714099905612644361),(1710,283758665985785895),(1711,140751515803838),(1712,101553901355192311743774736),(1713,8892402627247341117606),(1714,9445746394416664813721),(1715,8275532637152983517519089716764716),(1716,1135039063399170237),(1717,1035948325315731656),(1718,508967236401635369),(1720,4624924240484863780117827237871668),(1721,9445818460806728720560),(1723,1044961014946766885),(1724,2361457991252017774614),(1725,1049465172316979241),(1726,40135865606151),(1727,69521204589670402503540870),(1728,120411020517526),(1730,72846340934460285912645768),(1732,140753596367067),(1733,65289410679070554162667655),(1734,100617260679318),(1735,88859811125186252303917062),(1736,139104396026076),(1737,126457260597391),(1738,8855504620655411175476),(1739,139104060448981),(1740,1040432130579152948),(1741,7859141735599247138868),(1742,828762947757178932),(1743,55529028624425),(1744,3557171245),(1745,508963389520404559),(1746,8892375605650248040624),(1747,563003285440143392),(1748,8892344074954493010124),(1749,7010586989211723513926),(1750,4612122903329531928601),(1752,70126147164364328548991125),(1753,14295203927),(1754,1085495069048881318),(1755,77380144830927622167199917),(1756,88859848212345678522023942),(1757,2089231806845254059076751081005060),(1758,34155954870293305093595161),(1759,1085491218207965360),(1761,119859586490514),(1762,123709689569481),(1764,423386197889835033),(1765,127008090284164),(1766,83572884037685),(1768,9445818456958974992544),(1769,1031444175731146949),(1770,1013428126947401881),(1771,1085494519158644788),(1772,1764713253186938012756388855562244),(1773,68723503636517),(1774,68723033915437),(1775,14610258203375676317718),(1776,72846562344937562689806512),(1777,959367336950964276),(1778,950360687451996212),(1779,76472860098354195905847430),(1781,17181941823),(1782,8302007724501217239200),(1783,62128917061649),(1784,1071983720276877513),(1785,17181425775),(1786,508963389318815791),(1787,138003139313814),(1788,1071974922103275670),(1789,12953329760),(1790,508929300431577105),(1791,68916741670850387210559620),(1792,1126006017298890832),(1794,65289410679057909309169796),(1796,10805051408),(1797,13429734148748914368556),(1798,255041643134230372695291396100),(1799,34155954870289455863111705),(1800,1130524467044843668),(1801,118211594469559),(1802,42540427933789595410040237834620043424),(1803,436884902009765913),(1804,11073413173),(1805,17181425787),(1806,118210990121095),(1807,55528894382085),(1808,16980492513),(1809,463901001746030614),(1810,277331515718223329419927584784),(1811,47833453633555),(1812,463918595274121235),(1813,33539064520742),(1814,56628540219439),(1815,761192459464155268),(1816,495452590436966473),(1817,1787969185918369801),(1818,47832447000584),(1819,14646962521644095184919),(1820,118211795796121),(1821,16980435169),(1822,139103322218702),(1823,118210788769877),(1824,811093),(1825,968389382095954073),(1826,8892371100950370828488),(1827,37479061866044756433608726),(1828,31133160660864922755940356),(1829,432397797070323788),(1830,508962288800735305),(1831,120410953269398),(1832,47832447107091),(1833,563017029335531597),(1834,1648378493358686247),(1835,14315123789751604518916),(1837,68009936535594184767340680),(1840,33853944663714794848952324),(1841,68727664549933),(1842,65289853472986467589578804),(1844,61026586763311),(1845,1040455223679312073),(1846,4027015221),(1847,1022438075987951764),(1848,1135030266232520913),(1849,463924642588205063),(1850,7896107245602079424544),(1851,255033179546553311831286497284),(1852,9298059812248247607377),(1854,21762140573662811898560516),(1855,508967237542551600),(1856,436896997912944708),(1857,495452587550908438),(1858,118761685704851),(1859,55528894382121),(1860,14161494171),(1861,7933050317332106633369),(1862,65289927286993155009855620),(1863,4169324478868675223593),(1865,137455128600769),(1867,1783478785128718412),(1868,1031424930250530868),(1869,137454926880940),(1870,8301994212603360124980),(1872,990909029500002437),(1873,8117526774614707970100),(1874,1153040266292764879),(1876,495452588557656105),(1877,391853303446970393),(1878,3800484190580187258921),(1879,7932928714643804045465),(1880,463904850171043881),(1881,463901001410486280),(1882,62128916733969),(1884,37783101318059662709833774),(1885,59927410679853),(1886,68009936535594184767242373),(1887,104464813129863),(1888,3210048751038498021398),(1889,563012082741321796),(1891,51682885427219),(1892,65289927187904618030112904),(1894,391851654649405465),(1896,3763527634444456624153),(1897,972895724394831955),(1898,55531914371117),(1900,968378385838825638),(1901,31131795439656287464644612),(1902,118761685827767),(1903,436884902143983641),(1904,16980295893),(1905,2048766024654777453000669905854468),(1906,7932955736791659626649),(1907,118761685827737),(1908,463904850170945558),(1909,328789163828871193),(1910,4169401045560502591513),(1911,1035941177416278183),(1912,153824745646608909613974662776849695023122),(1913,3800421132487614603289),(1914,4612194981816908029993),(1915,70125999545369695016329352),(1916,110511187443849),(1917,1040455223410622617),(1918,1728597),(1919,855785096552194183),(1920,9335025395928628052101),(1921,79171347095577),(1922,68723436593188),(1923,454910296508039221),(1924,55531444805705),(1925,16980517071),(1926,454917444138770437),(1927,972895730838110406),(1928,18610672678221916912980718385530798089),(1929,8389091381),(1930,40134926082070),(1931,360328106927792153),(1932,68010194893603348072898585),(1933,8892393620597372362928),(1934,508942496182009897),(1935,68726724976693),(1936,855784545856962612),(1937,563012080190865453),(1938,62129789599789),(1939,968375087236694163),(1940,436884902144081945),(1941,30829748429675369062522886),(1943,52232104517700),(1944,123709488275639),(1945,7600914334117495226512),(1946,508946893221715985),(1947,12684025909),(1948,7969961818228297416807),(1950,240189082819664412155060797484),(1951,1130522268021588116),(1952,139103255052384),(1953,8449599695888791535749),(1954,56631426015279),(1955,255042852133814457168388366345),(1956,108311089848390),(1957,508950742452011053),(1958,382851053202759689),(1959,9445872495206701088975),(1960,47831507476487),(1961,62128782958640),(1962,4612172459970078031948),(1963,1013410531673866264),(1964,37936372719621),(1965,4612194960922965811241),(1966,16980385982),(1967,123616465476733266517180420),(1968,563012081197621296),(1969,97867676172342),(1970,132506655137975),(1971,252556090025577527100190015492),(1972,82467667492916),(1973,247727118711201797),(1974,1031444175261311109),(1975,4169401057653721137177),(1976,7084297404310278815796),(1977,9297906693159451541556),(1978,68726725025851),(1979,68913383840948737563500569),(1981,88861619117782906542817286),(1982,88512363937800),(1984,959370085729984564),(1985,53332421566486),(1986,140754468872423),(1987,562985691509088288),(1988,722987208006830026910370938884),(1989,869295344537772182),(1990,1044962122512515238),(1991,14646994047942407692292),(1992,274853519207739438184538759212),(1993,140752992198846),(1994,30226466282644251840389124),(1995,62129655373895),(1996,35737685041193),(1997,106113677205529),(1998,1085495069048881191),(1999,132506655170758),(2000,1085491219885859022),(2001,132506252427473),(2002,65289115526649130328965268),(2003,1783487578738401321),(2005,222855504012178968679329153063),(2006,4706088545755149238312969694134405),(2007,40133852315653),(2008,30240126869509),(2009,68724644683836),(2010,8389492787),(2012,932349587209011345),(2013,1035923583082487951),(2014,55531981676597),(2016,7969682573058819367045),(2017,17181663415),(2018,15100510262),(2019,20343112802309),(2020,16980123831),(2021,8302007728900203356313),(2022,574473397201542205999301558324),(2023,105559626031126),(2024,864726316451528728),(2026,8892344059559316553780),(2027,140754468773940),(2031,508929300297293832),(2032,46733271146501),(2033,508966136890007593),(2034,807160482324201356930176049158),(2035,1152978134153748521),(2037,589329282504212405109125357576),(2038,32988905971753),(2039,391835709717291015),(2040,626470203914094998882981716151),(2041,1819489987813892140),(2042,68726724984883),(2043,124258908332084),(2044,851249056633888804),(2047,980482665629869768148489871384),(2051,140749837885593),(2052,140753663090860),(2057,68726725025845),(2059,1819489987679658030),(2060,100615448477828),(2061,68723503702052),(2063,79169199546393),(2064,17180778559),(2066,279805279438555332391464910852),(2067,9224453027221464154265),(2069,10805780576),(2070,10805780496),(2072,594283460661062566146622013586),(2074,15100993660),(2080,77380144857964063808282807),(2081,126449676263495),(2082,105015239254048),(2083,141302344679536),(2085,123705863905296),(2087,508942495712141344),(2090,83023128215684),(2091,9445196884334363467801),(2093,16778715247),(2096,499934197147156524),(2097,10773348929249242054660),(2098,8302007711856162185364),(2101,16778911919),(2102,328798508603850769),(2108,1044962114592628775),(2110,9224453027221933916310),(2113,1035927981732978822),(2117,288265014861987879),(2118,19345137678337171393970198),(2119,1764728110280871985248071909056534),(2125,508967237542346769),(2126,88255274473445787856863236),(2127,30225285519868054475153412),(2129,864774697848930337),(2130,19647369106213181461676036),(2132,436889300593090577),(2134,30225396254376791772536836),(2136,8818399452329718177942),(2137,1139543212447031489),(2140,463922444773285961),(2144,436900846203306001),(2145,7969822202790015082632),(2147,77380587633869427754893521),(2149,68010120926460533521105029),(2150,4169401049959085973511),(2151,14905478154053499658272),(2152,1044962122512392367),(2154,328789163828887559),(2160,1130507972356915350),(2162,29140413915141),(2163,83569393803297),(2169,1022421581367271574),(2172,139104395993309),(2176,3557064723),(2178,139103053717710),(2182,17181941814),(2183,7674732831760427630725),(2184,727939572700690847966047551493),(2186,932349587208978577),(2187,1040457422299799716),(2189,62127776047141),(2190,564563529583925776382690467982),(2196,55529364168745),(2199,101167352037529),(2205,3800452665382795665449),(2209,3579060193706555678737),(2212,33852284393686771089858576),(2227,1153060608129400886)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x332c0a7801f001d 0x316470281488417 0x8362ad83230322 0x313a11dc323102d) (w 0x8ec2ab80b709da 0x26205bc0070646 0x396c2ab8a711996 0x26617281910646)) (q (w 0x1c295820d016e 0x1c2958098816f 0x4d454b4099841a 0x205c05585a702da) (w 0x27ac1dd81910646 0x26605b80990406 0x155c7328a711c5d 0x14ac17283231cb6))) (q (q (w 0x26604c820d000e 0x24f205bc4ed000d 0xd9457981358646 0x23ec7ef420d8406) (w 0x8c11f423b8fe2 0x20a411d83df103a 0x264659882b0646 0x65440a827b0406)) (q (w 0x2d0c10683c1148e 0x4d41918365124e 0x80c1b580b71172 0x2b2a09ac0b7103e) (w 0x158437086e31a42 0xf14659882b069a 0x27ac1288007026a 0x1e04c88230406)))) (q (q (q (w 0x205204cc1831979 0x2dc491407d80fa 0x85c40a4007800e 0x4d621e81fe816f) (w 0x80e4bc86b91d25 0x17fc20381c51d81 0x3e72106c0fb0bfa 0xdec7668301080e)) (q (w 0x198407d820d1832 0x1c148228a34842f 0x8fe18e8ee48477 0xa9608a83191579) (w 0x13ec69f857917a1 0x3dc73e42bf884a 0xba6094812f01e6 0x3f2a127c2b1049d))) (q (q (w 0x76c21043238aa2 0x2c24593801d130e 0xc9e0d88317059a 0x1fea19ccac121cd) (w 0x2ac7dd43659582 0x3d8c1d1816d1e42 0x5c416682f5203e 0x2c1c15e438986ca)) (q (w 0x168c13b82e51906 0x8ac5778a210e26 0x11ac0ae8fb8857b 0x89c172857b0aea) (w 0x8a4530816a8777 0x5ac1dd82bc82d7 0x3c620b5c00f0746 0x3c5440e42bd8aaa))))) (q (q (q (q (w 0xb945838815057a 0x47408b800f02d6 0x3c4411901f0242 0xe9c1b281770712) (w 0xe6c40e411d82e2 0x8ac35d8a370776 0x288450c825104ba 0x2b942488655138e)) (q (w 0x189c14880ed1eea 0x209441582e51052 0x2c2f08171203e 0x3d94166826b001e) (w 0xe8c192881509aa 0x4184572416b823a 0x5ae0b587fa84a3 0x45e0868121022e))) (q (q (w 0x2b04135d0e71045 0x27440ff4117822e 0x334235825f057b 0x7140b582e502b2) (w 0x5c40b482cd1b1a 0x20547b288290522 0x407c373811d1b32 0x45c1d1826b0ff6)) (q (w 0x3340f482bc819b 0x3d943fd88290522 0xb346c681c504d6 0x47408b8d99102a) (w 0x5dc3f840cd9582 0x5e440541178fbe 0x27343bf415982e6 0x2bc446b416b8c62)))) (q (q (q (w 0x246412389d483d3 0x1c3c7ae8953156a 0xc9c5cd8d9884bf 0xaf62958c9b102a) (w 0x2e1a192c71906e9 0x67c53343278d9e 0x27478a436590ba 0x8d4660826514fa)) (q (w 0x1cac41c8ca31c82 0xdd604e812a84cb 0xf5c3d58a7d1c66 0x14442b28cc109e2) (w 0x17ca1c4ce410a1a 0x2fdc24b828307ba 0x241c476834f1ea6 0x12dc0bb859d0fca))) (q (q (w 0x1c4c2d5439b89da 0xef630c88148777 0x1e9c3e586370a1d 0xf746108c2517ee) (w 0xf0e00387fa8783 0x45a1ebcc03103d 0x13b400d411782b2 0x5662a78cf28037)) (q (w 0x21521efc5510f39 0x140c08d4405859a 0x104e18c8a568237 0x4022210c5531541) (w 0x155c6f344278e26 0x12263878fd688d3 0x2a5a294c357158d 0x66c6ec43c5878a)))))) (q (q (q (q (q (w 0x27e41a182068a63 0xaa440a42078d7a 0xaae15588148553 0x2052156c2ad1029) (w 0x6ac40a41ad835a 0xa7614e88148357 0x205215ac2b51029 0x185440a42b7856e)) (q (w 0x14e630b88148687 0x20522a1c60f1029 0xc6c40a455b8c22 0xc8619088148637) (w 0x205215cc2b91029 0xa7c40a42a18542 0x23e0478814853f 0x2052049c0931029))) (q (q (w 0x22440a4095812a 0x21604288148113 0x205203cc0791029 0x6c440a40818102) (w 0xc7e18f88148363 0x205218bc3171029 0x77440a41db83b6 0x77e0ef881483bb)) (q (w 0x20520f2c1e51029 0x6bc40a41e383c6 0x6d60da8814835f 0x2052046c08d1029) (w 0x78440a420f841e 0x13de27b881483c3 0x2052109c2131029 0x86440a42118422)))) (q (q (q (w 0x85610a88148433 0x7b20f5c1f103d5 0x7c40e041ed83e2 0x6fe0f881be8383) (w 0x188a197c1f1065d 0x7c4310456183e2 0x15c60f8861c8ad7 0xcb2198c1f10661)) (q (w 0x7c4194432d83e2 0xca60d985da83e3 0x176c2eb8247037d 0x15e60f18600837f) (w 0x115a2c2ce190bb5 0x3a22bc553012a 0x168642b858783c2 0x4de09b81390435))) (q (q (w 0x305209cc26d03d5 0xca22d1c2cd0632 0x2db439545d18686 0x7f439f91488ba7) (w 0x3fbc3ec45d58402 0x2e741b445e586ae 0x23b22f9c59f091e 0x17cc2cd45f998a6)) (q (w 0x13cc7af87d68c1f 0x38a42068c810aba 0x4bc0b88aaa8abb 0x294c45446118e2a) (w 0x4ac00982e08c27 0xc7c04487e28c2b 0x45e08b812e8c2f 0x254c18281ad016d))))) (q (q (q (q (w 0xe3a182c08d1786 0xc6c05b830b035a 0x186618f8eae871f 0x1d5c39382c72139) (w 0x18862678e468c3b 0xb34066892d173d 0x21dc43381250662 0xe8c2508f328c47)) (q (w 0x31a315c1211b1a 0x18c604f82ab010a 0x3e2c4aa86bd17c9 0x18c405a46379d16) (w 0x169c216800f02da 0x384c2d4849d0662 0x1c2c4cb82450a82 0xb544b08bfb0e0e))) (q (q (w 0x3dcc87086c10d86 0xe8c17a88ff0626 0x326c00581e8816b 0x221418689c30662) (w 0x2f9420384230d7a 0xe8c29582f51c26 0x7a640980b503c6 0x15142a78a371109)) (q (w 0x1c2c82385fb0522 0x7a435d8bfb0e0e 0x78c0e283a31026 0x37520f4c877016a) (w 0x10b65fd870b0bf6 0xacc32284d70d45 0x5045f9846b0c56 0xc342fd85f70852)))) (q (q (q (w 0x26b412285411c26 0x10b435d86bd0daa 0xe8c05a81e703d2 0x18140f58542816b) (w 0x342c33086b90bfa 0xe943378bf28283 0x7a6580872e83cf 0xf2a2d3c3430d45)) (q (w 0xa8411545f78642 0xc0d3462b855a 0x1cc439681010eaa 0xb8480b834f06aa) (w 0xbec17e81d305be 0x364c47940038586 0x40683e816d0d76 0x5240a381f10129))) (q (q (w 0x242ac8fac83a7 0x264c01d90a485fb 0xef422c403b85fe 0xc6c541463b812a) (w 0xd0c354464783c6 0x134c31e82b70e3e 0x193605481ec8c7b 0x19ae38489210e0d)) (q (w 0x3af206fc0df1f49 0x41c06f46738112 0x430c77f800e81bf 0x1a2652e8a908cf3) (w 0x1a2e409819f100d 0xe2e295838b1201 0x1da2346c19f10f1 0x6b410846959e26))))))) (q (q (q (q (q (q (w 0x78409183108d2f 0x3b6c01c8f668d33 0x3a1c4a4812b058e 0x1ba650d806f033a) (w 0x1bbe44e8ca51141 0x7b237fc3572251 0xb54793830d0742 0x25403f800f1226)) (q (w 0x1fe08a814b0116 0x362381cd5b03fd 0x186206cc8d3083a 0x6547fc471983c6) (w 0x16602c81fe8e37 0x28c442481ed0615 0xc6416685a3195a 0x2fea398c0e7000e))) (q (q (w 0x1de4385473b86f6 0x3aa45c486550d66 0x9ec10a4743839a 0x4c436180b08ebf) (w 0x29417982eb01c6 0x4440f08f8a8163 0x1c5415b893c8223 0x6d450841319252)) (q (w 0x1df61a385bd0ef3 0x1e4e03e892911c5 0x70c11582d3071d 0x86405b82a9053a) (w 0x2a720e1c55b03c6 0x6c4179438f87fe 0x140c49c479d81c6 0x10de01084368f73)))) (q (q (q (w 0xbba30bc1e30c2d 0x13dc61682d10366 0x1f6e56788a28f97 0x5343f1c07d15fd) (w 0x420c05b47f78292 0x35410c47f98436 0x8aa06ac311061e 0x254c169831103b6)) (q (w 0xab410d480795f6 0x205e0d98d9c902b 0x2662418c29d0455 0x20e614088cd04ba) (w 0x1a5a420c2d512a9 0x265c00782a90112 0x78c36086c305aa 0x1a5e49486470222))) (q (q (w 0x2eb2421c0171229 0x68631381a11e3e 0x245445e83530a61 0x14d424985328a63) (w 0x339c4e3867c8927 0x17fc2ad8c448a67 0x19bc35e86c108c2 0x4440f182250452)) (q (w 0x11861c986970c8e 0x210234bc62d0db9 0x14f40074841820e 0x83e03e8089041e) (w 0x1a46348869d0e09 0x1a761a883591079 0x181c0e28b690bb5 0x5f2382c6b70b7a))))) (q (q (q (q (w 0x2d720bec7690e9e 0x33418c82cd0a52 0x5f61a8817c8a53 0x84a3a7c0d5016d) (w 0x1f4a422c30b04ce 0x38a47194005800a 0x21bc56d889e9093 0x12644a348559142)) (q (w 0x22e61cb85f69167 0x2b1418548cb856e 0xe4c18a82cd142a 0x27ac0ed840491a3) (w 0x11dc6a9440586d6 0x190419386f1130e 0x24d440d43278d9e 0x158c2a24477951e))) (q (q (w 0x2e3a320c433183e 0x16e44a089590816 0x4542198e4e8817 0x13e2378c5011c86) (w 0x6ac10d44f985ea 0x10e0ee80430456 0x3a0eec85308d5 0x1f4044813f1d0a)) (q (w 0x150c0ef8664827f 0x235e05f89888ccb 0x33aa46cc1cd13c5 0x1ac404e44138826) (w 0x21ae5be886a813b 0x29f246ece3d13f9 0x1bc095850d013a 0x18fc15686a8813b)))) (q (q (q (w 0x131c52d48df8686 0xd0c0d985de91c7 0x24166978d7e91f7 0x241e4a18e1d001d) (w 0x1bc46c081330ff1 0x36145fa83f10b12 0x18ec04a84251272 0x2abc26c854f077a)) (q (w 0xfc616a85a08267 0x1bd4222848d0ab9 0x16e4206876518d2 0x1576303869e884b) (w 0x19846d289ab108d 0x36241ef846a8b13 0x19bc154822a8b43 0x1c1c38483cf0dae))) (q (q (w 0x1a7e0c98a3c8c77 0x19bc11581af13e5 0x28b438486d708d6 0x28b2378c5bd0e0e) (w 0xc8c1ef846b072e 0xabe0c982ae8deb 0x192c0dd83fd15d5 0xc8e19185a08377)) (q (w 0x32143318207077d 0x2414697849d1806 0x81e27d85490f76 0x1eec384849d1209) (w 0x11aa1dfc4fb0a92 0x21046f68679169e 0xe4c2ab831d0322 0x349464843fd8f5a)))))) (q (q (q (q (q (w 0x344a2d0cc030a46 0x1af469e464b9f26 0x328c43046638c8e 0x207a3b2c85b0cf3) (w 0xd3412749098062 0x177c1ea8027166a 0x1d941a181af0c7e 0x304689476590b6)) (q (w 0x3c4463854690b7 0x236418084070caa 0x84a489c1cd1fce 0x28d468740438086) (w 0x20dc2a182b70ef6 0x1342a3477b8cc2 0x231c0a086051233 0x50668586b90cc2))) (q (q (w 0x231e26986450d49 0x246e0a0842908d6 0x151a490c5571ac9 0x6ec007812308f2) (w 0x109c3228f1b1af6 0x2a2408d86bb0d7a 0xe4c060846b09a6 0x36a42d7411b8f5a)) (q (w 0x155c0c889211a72 0x1936055864c8f5b 0x1ad427990e519c1 0x18fc66b48b19162) (w 0x15d46e24921835e 0x16be2aa85b30b5e 0x1a1c36a848508d5 0x2f2343c7090e0e)))) (q (q (q (w 0x1a0c13d80c508f6 0x2a0205ec65504ee 0x1afc2db8619038a 0x176223dc1150d82) (w 0x24b63248927835e 0x3a36cc2d50db1 0x86a497c07d0112 0x409a49ac241048e)) (q (w 0x250e40c87210d9e 0x286434c8c8f060d 0x1b3c1d188ff1882 0x1a6618f81150e42) (w 0x35606a81ad0b0d 0x35410d82ab00a5 0x1c8423d88070db2 0x1a64411831f022a))) (q (q (w 0x250c413813f02e2 0x275209fc2e51032 0x3741cc447b8356 0x24ec1d940dd820e) (w 0x78403c82108b0f 0x1b661d1907c8d33 0xe6a49dc72f219d 0x11e4320439b8aca)) (q (w 0x28642a286c3093a 0x158c36783a30a82 0x4fc40c87210242 0x32d4598839a9287) (w 0x5dc44c887b110e 0x223c59088788737 0x92436d839b09da 0x250c7a08aa30493))))) (q (q (q (q (w 0x2a9209fc13f0e42 0x48e18b81e10246 0xe6e18b837108f5 0x784593905505d9) (w 0x254c18581db130e 0xc5c166839b100e 0x4fe3908819027e 0x271443342eda21a)) (q (w 0x401a447c85708f7 0xbb409f888f063e 0x1d64359909c85db 0x223e498876d1982) (w 0xbb44a1cac11031 0x13b473a889885db 0x25261d18bd2928f 0x20aa09fc819027e))) (q (q (w 0x2224124894b938a 0x926176813f0a0a 0x1a22176c31718c5 0xc2c078840d038a) (w 0x240c43c888d110e 0x33428289470746 0xc5c166813f1112 0x85209fc8190492)) (q (w 0x30ec40e42498c36 0x31e465180028a0b 0x3ac79546898586 0x922075c6891156) (w 0xc04782ab0b82 0x3ac44087eb18f2 0x22f448a834f032a 0x264c146822d038a)))) (q (q (q (w 0x5e483e837b11f2 0x494087850502e2 0x207c367852b0586 0x8c61188f4a81d7) (w 0x3ae09f80eb1035 0x3ae075894b1035 0x208a124c8430a21 0x186a075c2e501d6)) (q (w 0x141610882190366 0x29400780910fc1 0x41f447c83710f3a 0xdc636784f7021e) (w 0x41f447c82ab070d 0x269c0b8810f06e2 0x20a441586cf1bde 0x141404881ee86e3))) (q (q (w 0x23c05e82ab0e12 0x5c40878d03070e 0x20a427b84b70b3e 0xbd41b886db0e42) (w 0x207c40e84ed1042 0x208c40d813f01d6 0x4a41aa8dba8123 0x22f40bb82c51ed6)) (q (w 0xb0c440880518f2 0x3ae5ba893a817b 0x4fe83186210ea9 0x2440f7c26b134d) (w 0x1b1c37040919052 0xdec1d583718e0e 0x206c048881c8c43 0x351c646853e8123)))))))) (q (q (q (q (q (q (q (w 0x1a2638387090d76 0x86a048c0911045 0xd0c0d982b9011e 0x102a43cc8610fce) (w 0xd34379440b9842 0x190c5e0837b0766 0x1b3c18f8115100e 0x221e17288190e1a)) (q (w 0x20ac307c3570c1d 0x11444124887910e 0x277465184f710f2 0x166c2f9834d11d2) (w 0x2444438c351056 0x23a46518878910f 0x2f3c4a584f70672 0xce6048888702f2))) (q (q (w 0x1b6c33b83c11049 0x1c341a180708783 0x102a1e0c3c100e3 0x328c40e440b87ba) (w 0x31e46f5800290f3 0x2a3a001c2c3114a 0x328c00148879e6e 0xe27688870e1a)) (q (w 0x30d419c81250122 0x252c19cc091103a 0x18941ea88fa910f 0x27942888825111b) (w 0xce4443882b10f2 0x5dc00143398122 0x2445e780bd0782 0xc9c23540038672)))) (q (q (q (w 0xf063868f0b1ad6 0x1c4612840b1095 0x202444b887b02ee 0x19dc36d80030782) (w 0xce427685630122 0x1c63f28dba8007 0x219a1e0c0031295 0x2234430440b85da)) (q (w 0x23b47848c2118a6 0x166c2478da709da 0x2162425c2ed0b3e 0x2002425c84b05da) (w 0x212c43cc177019a 0x2234406440b8816 0x23b47848c2118a6 0x359c0ec484b89da))) (q (q (w 0x13b433b884b109a 0x166c2478cf11b4e 0x28fc402484b8b3e 0x167c2cd848f1096) (w 0x130c0b048879b4e 0x5861a1832911f6 0x102c415826b110d 0x114478488948817)) (q (w 0x17cc53381d9069a 0x166c585884b091e 0x202443d882b02ee 0x13b400183c10816) (w 0xe40f83390122 0x95414c86950eed 0x5dc6d689af1a92 0xe001881a8123))))) (q (q (q (q (w 0x1cac4f28d770a21 0xce61ea816083b3 0x259a001c0031045 0x154438788e51d4a) (w 0xc7c76443c19056 0x409c086895c8817 0x212e7e280028987 0x42b2443c4d51159)) (q (w 0x22f41628ca30492 0x209c1618c79122a 0x23ac415484b9096 0x1acc7a2888e911b) (w 0x3c4c80982df0c5e 0x1a0a47dc357173a 0x1cb425482830cb6 0x8dc0d387550ed6))) (q (q (w 0x2c4c162901305c6 0xd5c5ce88ab194e 0x223c141879e8cb7 0xb8c589823711f6) (w 0x20a47899013099a 0xd5c7f08357173a 0x212c1ab8fe10cb6 0xe063c683808cb7)) (q (w 0x206a3c6ce411981 0x2a7a32dc81d0cb6 0x9ec37980c31906 0xec44c38171203e) (w 0x9dc13a849b0766 0x23947ae8e2106f6 0x1fec415870f0d9e 0x250424488248187)))) (q (q (q (w 0x1c3c36786f30c4a 0xf04061834d1056 0x196c001888d104e 0x2f2c58285ac8187) (w 0x16548158b8511c2 0x16940a642758aa2 0x3c089807d0276 0x27b41a6879d04ea)) (q (w 0x196c55784f70aa2 0x151a061c0030186 0x41f40b686bb1b26 0x9d617688188277) (w 0xdfc1d58b0f0ed9 0x35f43c68a7c8783 0x1fec4148275104e 0x206c172865b0186))) (q (q (w 0x5c42c340c3903a 0x454122840b0d86 0x207a244c551063e 0x61426140c38186) (w 0x2abc49784888937 0x1c8c02d83748913 0x1acc16381a70eaa 0x3d5c78382df05c6)) (q (w 0x109c1168fe10912 0x43e44fe4375910e 0xdd445e88188913 0x22121bac0030186) (w 0x30c38983750912 0xdd627688210006 0x3c2c3218e3d0df1 0xd144af44c38e26)))))) (q (q (q (q (q (w 0x130c334846b0456 0x3d747108f0b064a 0xdd41a687c7064b 0x13b441080030186) (w 0x1c4c42d4345938a 0x130e61a882a86eb 0x20722c3c3450186 0x11f42e886438062)) (q (w 0x11ac35f84d30776 0x154465b88e3120a 0xc1a280c30e26 0x5821ddc5870db6) (w 0x6ac156863f17fe 0x196e1a282748ba3 0xcf21ddc3bb0ff5 0x1d1c3b481530d96))) (q (q (w 0xdc20a9c2990eee 0x38b40a9433d8e26 0x2dd41d983b102e6 0x8b4413833d06f6) (w 0x1c4c33b8b9d187e 0x161c32d80030186 0x174401841538776 0x1c4c0a9834d187e)) (q (w 0x20741a280030186 0x1c4c244400385ca 0xe001881e8187 0x206a0a9c25d03a9) (w 0xa7422a40038006 0x7561e4827b0552 0x60c1cb810f0201 0x2df441541018006)))) (q (q (q (w 0x20a41c48cd484bb 0x209c40e88230ff6 0xc09881018202 0xd161cb8688867b) (w 0x40438a833d0ac6 0x252443341018006 0xcf638b83971eba 0x1c5c1b8c9491031)) (q (w 0x22f4161813e8713 0x20c209fc249122a 0x1c1c1e786d70552 0xeee1a68f9b072e) (w 0x115638b87fb117a 0xd3437083971c35 0x11541908b168913 0x40438b83230712))) (q (q (w 0x2422191c81d0006 0x1d941c9885b0c7a 0x4041918c230e2e 0xd346df43898006) (w 0xadc1c488bd08ab 0xe2600181010646 0xadc38b836b1171 0xe242da45878006)) (q (w 0xc8c33b8c230b0e 0x2ae2001c0030202 0xaa414e8e7f135a 0x2cba080c3c904f6) (w 0x14fa191c8431256 0xc40f43898d76 0x161e38b89488007 0xe40f80031215))))) (q (q (q (q (w 0x332422289cd1e8d 0x174620684b70176 0x102c31ecdef2059 0xc4148553012a) (w 0x310232dc81b1046 0xab409b80d505aa 0x1fc403865b077a 0x206418f81150816)) (q (w 0x1fe0018553012a 0x3bc13984d10c61 0x2f442818dc311f2 0x234c0e98d8120fa) (w 0x1b3c571810f1dce 0xc2a989c51056 0x18f441440d585ea 0x208c03f881b01aa))) (q (q (w 0xb0c6ee8b6680ff 0x2f441568db681ab 0x43c7738c3f1b02 0x20ac38683bd0aa6) (w 0x1fc40d8003138a 0x3662a980d880ff 0x11ea077c2952135 0x2d5209bc7211292)) (q (w 0x4bc4b180331602 0x14ac3fd8fcf04d6 0x74e411807f1036 0x13e2205cbcd1055) (w 0xf8a23dc677178a 0x42742dc8c7b08be 0x413c45543e38586 0x1d543f2876d07c6)))) (q (q (q (w 0xb1409484cf168a 0xf8e3fd81771ed6 0x3cc10d872f139d 0x1f940ca80550066) (w 0x3dac48a812f0252 0xf8c1de87fb02ee 0xc40d82f50656 0x133e71b812887c7)) (q (w 0x1fc0e983e31045 0x74e3e388bc80ff 0xf8e4a5883311c9 0x1c4c68290f91295) (w 0x206c001807f07c6 0x16cc52d813280ff 0x341487c854f09b2 0x1c844a441338e26))) (q (q (w 0x1fe03f881e87c7 0x12d4789858b2025 0x95434a87770532 0x5dc6a48e170766) (w 0x1f5c17344d186ae 0x207c03f890a85cf 0xb7c2e58b5680ff 0x1dd414c44f99e26)) (q (w 0x2c9c0ed89868b97 0x2bec4a98b9b0616 0xe6e16683170736 0x28fc3fd463d9032) (w 0x2cc42cd859f091e 0x6c4007465b819a 0x13dc08981090ff2 0x1a560d588148213))))))) (q (q (q (q (q (q (w 0x1ee2379c07f04e9 0x43c77388d301b6 0x36e27b8553083a 0x117a37cc07f0006) (w 0xba451f8015133a 0x2cc43fd8439025e 0x1be40018def04d6 0x544ac46f98de6)) (q (w 0x209c37c88228ecb 0x5c6fa8ee28df3 0x20a23c6c5b91756 0x26ca3e3c82b186a) (w 0x2c410d8171069a 0x2542a984f70842 0x229c40885390366 0x123c2b286cc8163))) (q (q (w 0x166c2cf8cf113ca 0x4240a681711b4e 0xbd404a855309ee 0x23b419c8c208d9b) (w 0x369c2cd859f091e 0x1b34406826b09da 0xa8a058c0b1077a 0x5dc585859b091e)) (q (w 0x36c40840b18162 0x15143dc854081b7 0x154c27b81090f3a 0x1e841734339812a) (w 0x16e414d89bb0ee6 0x17cc1a68339101e 0x166c2cf8cf1091e 0xef43d784ed0872)))) (q (q (q (w 0x532173c2f501b6 0x2542a984f70212 0xef417381710ff6 0x42605882f501b6) (w 0x4240a6c1771379 0x2d12058c7c70162 0x4bc094829900be 0x8cc3b6872d0eea)) (q (w 0x4261d983b706fa 0x2d1400a801312b1 0xd443b6812f0252 0x16e414d810906b2) (w 0x1be405888228213 0x206c379807f0006 0x321c00140b19216 0xa662098dd48467))) (q (q (w 0x1fec27b81850841 0xb9e03f80b10006 0x314c248841b0d09 0x104e1ea85108673) (w 0xce4312841b8bbe 0x25d414a828b06a2 0x24c209845a8517 0xa2a14ac54f09b6)) (q (w 0xa5480f87e1209e 0x1b8a145c5390366 0x189c17b8f750f1a 0x20ac1458827104a) (w 0x8cc00182e704ea 0x206c03f80b10cee 0x1fc61a823284eb 0x36c09987fa8467))))) (q (q (q (q (w 0x209206dc00300fe 0x209c0848c3f11be 0xbb440c882b1036 0x1364389815902e2) (w 0x9d411980db1052 0x1fe058807f0006 0xfbc22789350ca1 0x6cc29c83290bb2)) (q (w 0x207c03f82e48163 0xc24133821080ff 0x4260ec886681b7 0x31ec5db413396fa) (w 0x2c0442186b1034e 0x245411a85110a1a 0x1fc09982c3117a 0x209c00185390b82))) (q (q (w 0x219c4d289e48267 0x2ed4406423396fa 0x2df45dc42759026 0x4ce099807f1052) (w 0x177c31289e51055 0x1cac0ca851107aa 0xc03f853916fa 0xa2c7e48bb88517)) (q (w 0x4ce099807f1052 0xa2e15a80930435 0x208c3fd8eb50fc1 0x20a429c81b30516) (w 0x4cc19080070006 0x36242c1429580fe 0xb9e388836311e2 0xa541738bb91051)))) (q (q (q (w 0xc8458b807f0266 0x4ce40f807f0266 0x2454789835b213d 0x24a43fd4295917a) (w 0x28b46db846a85cf 0x1c546b98397187e 0x4cc15b8003077a 0x1c54465400380fe)) (q (w 0x27ac1ca8d0080ff 0x1fc099ccb30e2a 0xbb633c885880ff 0x209425b810f105d) (w 0x208c40e88290613 0xfbe35f88f2872b 0x20ba1cac3470729 0x328c4384413896e))) (q (q (w 0x2032227c8690843 0xe542c1c8051946 0xa0c5614395868e 0x34473f867d0a16) (w 0xccc1a4865509d6 0x8ac0b8816917e6 0xb0c49689a711f2 0x27140f385bd0b82)) (q (w 0x206c4a5881d096e 0xc1ca8819021e 0x160a0b4c8290ff6 0x5a4414881d0612) (w 0x25e421483ee82d3 0x5a60b488228613 0x13f21a4c0111b95 0x4942b18349029a)))))) (q (q (q (q (q (w 0x233a1cac0030bc2 0x26dc1e084eb143a 0x8d4162839510fa 0xd2427e8915117a) (w 0xc2f081250ac6 0x391c078882e872b 0x21d443789a3096e 0x17047de839510d2)) (q (w 0xb0c45e834909fa 0x4942b18819122a 0x242c00185e102d2 0xc7c30b874e82d3) (w 0x16f418181e3022a 0x23fa181c7fb068e 0x3b721cac115063e 0x203425b89f1080e))) (q (q (w 0xe5440285631022 0xc0e00181e30606 0x78c18183951015 0x1d7a181c1690006) (w 0x1d48808e7f032a 0xcc02a80ef0206 0x1ce43a0882912c6 0x4a401989630c3a)) (q (w 0x170429582f5025e 0x78c1a385ff0caa 0x3be0bb80030b7a 0x254c4cb86c30989) (w 0x3e3486885bd125a 0x228a081c1e3068e 0xd1c08180ef02b6 0x1b0c2a040ef8006)))) (q (q (q (w 0x78c081c3a3173e 0x3c409285630006 0x22721cac1770252 0x3bc1ca887d1946) (w 0x3bc527810281df 0xbd418181250ac6 0x242c001816903c6 0x36047b685da81df)) (q (w 0x154445a81b5021e 0xd1c4bc80ef0ff6 0x20aa081c0030b7a 0x5a671d8825089a) (w 0x38ec181cd35115d 0xc081816910ca 0x328c27e410381de 0x178440c881d0492))) (q (q (w 0xb9440d80030206 0x5a609080b48207 0xd5c16f82c116e5 0xc0f184d502d2) (w 0x92640d80ef0206 0x157c0af815b1055 0x13c015874f063e 0x19b400680091526)) (q (w 0xd1c7c685ff09ca 0xae00181e30b7a 0xac44a844d1119 0x40c12488891132) (w 0x2002015c0ef09da 0x154c16080f105fe 0x11ac52484671c9e 0xfdc2bf40ef931e))))) (q (q (q (q (w 0x794211855b08ae 0x3bc409410391b6 0x6d444540ef938a 0x8ac28082d7001e) (w 0x156c4c7892d08d6 0x236c0ef81e50b7a 0x13f40bb8fc682b7 0x271443388a305b6)) (q (w 0x71408180ef02b6 0x17042de88db1a12 0x3be211855b0bc2 0x29244b8894d08d5) (w 0x108c2ad80950aa6 0x33720afc7fb0207 0x143c5f4821b0b92 0x440427886bf032a))) (q (q (w 0xcc0788b550a8e 0xdbc097812900aa 0x219442f886102ee 0x6d6211852b0ab6) (w 0x45e02a8093022d 0xdfc1d584cf0ed9 0x45c05b81c51326 0x22f448a8235032a)) (q (w 0x57c2ad82c5036a 0x3be08180ef0656 0x78c2bc86c116e5 0x108c2ad80ef022f) (w 0x34240ad887681df 0x57e2ad85bd03b2 0x2dc626808d16c5 0x19fa0dac4230ab6)))) (q (q (q (w 0x2ef473482550ba6 0x21c40da81c51326 0x245411a819502be 0x21d41958857117a) (w 0x108c07781170206 0x242c001802b0ab6 0x140c65f800e81df 0x108c274854514be)) (q (w 0xb9408bc54f1cd6 0xc015855b01de 0x252c2838d908057 0x1862077c0030056) (w 0x20aa0afc1e31186 0xc0dac66117b2 0x9264e589ee83b3 0x34d4124815f0ff5))) (q (q (w 0x198407781d906ae 0x3be001802b0a86 0x2dca0afcbd910cd 0x57c124c1e31186) (w 0x228a16bc5430cc2 0xd2427e8bd9029a 0x271433085e105ae 0xac07781250ac6)) (q (w 0x24844d640ef8006 0xb0c17d837b0e16 0x1adc33281c51446 0xc01586610b7a) (w 0x21dc5e28f84829b 0x53421042d78cee 0x305a077c0ef10d2 0x7140af8a0b01e2))))))))) (q (q (q (q (q (q (q (q (w 0x19840778d6303c6 0x1b920a6c0030056 0x5320afc7ff1492 0x35416b414d938a) (w 0x10e46b1814d1446 0xac330867701de 0x27140ec40ef8006 0x3be07788890056)) (q (w 0x1ae42c489791f41 0x53641b87131a16 0xac2a180ef1216 0x78c76c402b8006) (w 0x2064077c3930636 0x40920ecc02b0006 0xaa16dc323096e 0xd344f6425d84ba))) (q (q (w 0x12dc2cf81710202 0xa3458082da8693 0xb9c1a443959326 0xc8c27e839506f6) (w 0xac00185e1099a 0x207412e81d91052 0x15e443341d99046 0x15e212ec5bd1836)) (q (w 0x8ca173c6470d82 0x156c21182e704ba 0x976001802b03b2 0xac1a4cc1b1055) (w 0x714715835e872b 0x3c45a28c4d0f02 0xb841b78e47046a 0xb0c40988a9117a)))) (q (q (q (w 0xe9c12e839516fa 0x40c015855b0846 0x206212ec00303b2 0xac2ad842305ce) (w 0x210c01a42e78006 0xbfc0788e3e806b 0xb0c21188db038a 0x1444313803486bf)) (q (w 0xd7c13a82c313ca 0x178412e86db05ce 0xc0ec81031052 0x414497403585ca) (w 0x11aa082c149029e 0x198438a88530406 0x1b743638e928293 0x1a8485986251056))) (q (q (w 0xadc38a86610a86 0xd60158003006a 0x20620ecc7170de9 0xc01580350cc6) (w 0x1d847bd882e8407 0x393459687270952 0x22a42878e1f09e2 0x97644282c315e2)) (q (w 0x35f412e85c1027d 0x45a09fc8af110a 0x4fc409425d8ab6 0x2014266880c827f) (w 0xeec40e42759022 0xd1c13a82e7917a 0x1dec1018b7d027e 0x9742f083a70e2e))))) (q (q (q (q (w 0xac01a82e503b2 0xe5c378435f8006 0x4fc13a85bd12f2 0x1c5c3bd81d916fa) (w 0x80c17385e1074e 0xd4172825d0e2e 0xae1af80030056 0x17646d886eb05e5)) (q (w 0x20aa01ac5bd0366 0x56a09fc02b0c7a 0x56e2ad85bd1a12 0xbca101c2cd0e31) (w 0x176c6d8847f1ad2 0x16f41a381b30bb2 0x1b6c27b820305da 0x21a426688708407))) (q (q (w 0x2c41188290cb6 0xac00182031032 0xf5445b4203827e 0x6cc2ec85db0c4a) (w 0x17e42cd42758b7a 0x26942cf84ab0966 0x217c400817704ea 0x3a173c86510ae)) (q (w 0x3c9c091830b060a 0xb9c166831703c6 0x4fc101855b0206 0x4fe295802b0006) (w 0x3c2c386832703b9 0x6c442289d483bb 0x78c7938123001e 0x150c40c82cd062e)))) (q (q (q (w 0x4fe0158003027e 0x6cc01a8db11531 0x207201ac5bd068e 0xd441281950ffa) (w 0x40c01584f71056 0xf7453742038006 0xb3c17542e7896e 0xaac14f89870456)) (q (w 0x84413d82e70fd6 0x3c4c3879c8557 0x14f415581e503be 0x20941078def0406) (w 0xac27b882b006a 0x23ca101c0030206 0x20a410186bf0be2 0x80e411881b0006))) (q (q (w 0x2f243ce80a5001d 0x13dc2fe860103ca 0x12dc4f8840707de 0x20a440e80030056) (w 0x13dc0818035104a 0x80c41180030056 0x2c8440640359056 0x269a052c87f114e)) (q (w 0x118a101c81d21ce 0x30845fb884d184a 0x220c40883dd02ee 0xd1c052c0a50406) (w 0x8aa101c8231036 0x11ac2808ff703ce 0x6cc49689791322 0x29440d420f8b7a)))))) (q (q (q (q (q (w 0xd4101820f1046 0x20ac001802b027e 0x204046800e814b 0x75e0eb8e2a8407) (w 0x10e41f282e90ff5 0xd040eb8930841f 0x1e9c3b3812f0c9e 0x1fec2cf84ab168e)) (q (w 0x413c598820f1842 0x37bc41285e121ce 0xd4052800302b6 0x208c40d8829027e) (w 0xd1c13a40359056 0x1cb41418490814b 0x3b540d287550ed6 0x171c00b8c530dc6))) (q (q (w 0x1ea45dd89950c4e 0xa8a0adc7af101a 0x56c0bb8b0b0956 0x29432181031052) (w 0x1e02081c02b0006 0x21c20adc35d0eb2 0x40c43a80a5176a 0x208c01a802b0006)) (q (w 0x19840ee882a806b 0x199435c89608207 0xbcc1a685f283af 0x3a341c3813d0b36) (w 0x1a54021808f0112 0x75c315822b0356 0x13dc08783091442 0x1cea047c6610a86)))) (q (q (q (w 0xab41508edf135a 0x314c31286a304f6 0x369c252848f11da 0x19840bb8b0b0b36) (w 0x23c2c1413d8a86 0x3c4504408f814a 0x2fac0e28c171832 0x14ac09e808f1ac6)) (q (w 0x206c081866103ba 0xc01a813f0056 0xa840ef8218806b 0xd4411408f8a86) (w 0x83442f40359216 0xd2052c5bd0016 0x4fe321813d8692 0x36c423f8d9505e5))) (q (q (w 0xd1c0d985d90bb6 0x220a107c3210b7a 0x8664128ca3176a 0xac01a813f041e) (w 0x2724727413f8006 0x385405f846b02e2 0x1c4436783631966 0xc841e1813d1056)) (q (w 0x4fc00184230056 0x11fc78740bf806a 0x17642ed80b11a12 0x108c2ad85bd0366) (w 0x20a405f86db16a2 0xac01a8321027e 0x28d40a440b18006 0xadc38a86610a86))))) (q (q (q (q (w 0xc01a80b1017f 0x1c3c46e40359216 0xd471d882a8163 0x2c40c413d8006) (w 0x86209fc0030056 0xd409f820f84ba 0x2f9209fc13d0006 0xbec17f837b01e2)) (q (w 0xb0435e86c3038a 0x100401082f1042a 0x11fc32882410496 0x6cc2ec85db1b62) (w 0x83c00185bd068e 0x97471d813d027e 0xb9401a802b0006 0x150c0a682e48057))) (q (q (w 0x207c01a80030056 0x78c11f84608007 0x103c02b402b8726 0x309474b8cb4806b) (w 0x69c7ff8c4280af 0x22f4789875b046a 0x4f6763872f122a 0x1e5c09fc1a10529)) (q (w 0x83e5ed81a1919e 0x8662a186610491 0x1394022804f0e9d 0x78c2de83471f1a) (w 0x24f4569863a847f 0x24a438b83971a7a 0x30f431589a88493 0x150c3308a2115ce)))) (q (q (q (w 0x2c8a125c713106e 0x97633f867d04f6 0xe94055829f04f1 0x35a2055c66f03be) (w 0x5cc094427588fe 0x42c474d417381f6 0xc1a13cc2250742 0xc44186870b07b6)) (q (w 0x73e0e790d4852b 0x39fc0e7865714f9 0x286443141cf8522 0x39fc32a86cf039e) (w 0x208c414881d0522 0x195479c41cf8006 0x154c36783a30e16 0x73e41381cf1032))) (q (q (w 0x48414ac2790529 0x73c19888190746 0x208436783a70006 0x1c841b841cf89da) (w 0x3d145ab429f874e 0x2aec2768c6b112e 0x1b840cb86ab0d96 0xa7c41583572036)) (q (w 0x271a0e7c1cf0006 0xea14fcac308ba 0x1d0c0cb819b1602 0x1b3c16181cd18ce) (w 0x3e64827876c8077 0x5dc0948be1168a 0xec41342a1858a 0xee4148003039e))))))) (q (q (q (q (q (q (w 0x3c42038df70e0d 0x3ac47118fe706f6 0xee01d894a839f 0x4332151cd351145) (w 0xec5d042ab8822 0xba65be887285cf 0x21b4176c3e310ad 0xc1627682e70076)) (q (w 0x3bc214ac6bd0529 0x18bc31686b109de 0x3c4c286872b1602 0x28aa183c86713ca) (w 0x12840b690e10c9a 0x3822184c1210db2 0xe5c18481711976 0xb9c01d83070006))) (q (q (w 0x13b441083050006 0x32ac286403b904e 0x101c3a14305839a 0xc1e2a085450d76) (w 0x209c01d83050005 0x14340cd8e0c8623 0xc9e27681cd122a 0x3dc288862d07d1)) (q (w 0xc9c4f2826521ca 0x225c77a8e231602 0xec16183111056 0x20a4173800309da) (w 0x3de5be886e8077 0xc2201dc03b1045 0x1aec36c42658746 0x40ac40c8245022a)))) (q (q (q (w 0xea173c03b0b2a 0x13e463543099f8a 0xc2440d83571eb6 0xcf401d43098006) (w 0x201441687de8623 0xc9e4bf812b101a 0xd760c98b432195 0xc9c2a78ed30a19)) (q (w 0x2e6c32a827706ba 0x1b5c1f3870901e2 0x1c5c6c48a890726 0xc241888ef50076) (w 0x2c5a13bc00305ce 0xb9c1848277065a 0x4ea13bc03b0006 0x3c4183854f0b52))) (q (q (w 0x3ac471181cf06f6 0xee001803b04ee 0x388c13bc0f1060d 0x209c01d882885cf) (w 0x9be13781ec8077 0x208a01dc03b05c9 0xdec5f986551cfe 0x39fa184c2911e3a)) (q (w 0xc14886cf20b6 0x206c40e88191046 0x45450388191f92 0x2d2188c03b1032) (w 0xe4c31b40b5874e 0x45405a8877064f 0x2d640c803b0622 0x1b6c1f18115064d))))) (q (q (q (q (w 0x2d601d8819016a 0xd3c747829f1fc5 0xc2425b8e7f06aa 0x2d401d85e10826) (w 0x20740018291074e 0x208c087803b140e 0xa7e3908620822b 0x45436d8c6b135e)) (q (w 0x4560018291074e 0xc40d8c1b1341 0xc24507881c8613 0x2ef2184c1150076) (w 0xc2441543118462 0x24941408b2a8613 0x20f44c98a0b175a 0xc245128b011e26))) (q (q (w 0x45416181250a56 0x2d600180b51f62 0xc14886ed1cfd 0x31043618e12822b) (w 0x4542f088191722 0xe9c198803b0d9e 0xe9c09b8003016a 0x23fc3618be4822b)) (q (w 0x293c1d18c410613 0x1b3c5be88570662 0xc01d81151056 0xe9c09b4115816a) (w 0x17ec1c841378db6 0x150435d86c30e16 0x158c40c81210a8a 0x8cc3048108864f)))) (q (q (q (w 0x4dc1768397064e 0xec05a81150db6 0x42477e8e128213 0xbb41cb83270846) (w 0xec08a86db026e 0x1fea084c823016a 0x42405a80030542 0x183a05ac82b1742)) (q (w 0x45636d83a7053e 0xcc39b8127147d 0x7fc25584b3097a 0x39a41408e8f1cfe) (w 0x264c5058115175a 0x3c4c5128b01107a 0x4247d882c3016a 0x3cc41e40b58006))) (q (q (w 0x208a084ca371e2a 0x214205ac829016a 0x182408b4115885a 0x4de4308859022f) (w 0x4520f8c1f11df5 0x91435d86c30746 0xec71d81d903e2 0xea08ac003016a)) (q (w 0x5a20ecc0b51c76 0xec0ec8867067a 0x357451b4169816a 0x4de40081371cda) (w 0x310409086bd0611 0x31ac1bd813703e3 0x2c7c1ab83311eb6 0x4de00183a70522)))))) (q (q (q (q (q (w 0x8ce1968b1710ad 0x4dc11985871035 0xc05a803b02d2 0x45c4424137822a) (w 0x21dc14882c50212 0x367c58b81971152 0x764409891521ca 0xcb416180b50076)) (q (w 0xc09b811505ea 0x206a01dc1371a6a 0xbd4196803b162e 0x2d40018115026e) (w 0xee27688211052 0x19645a040b59286 0xdec83e41099c56 0x4565ae8f1d02e2))) (q (q (w 0x41f44d381810fd5 0x45e367837b0756 0x23e40dc86490835 0x45c1da817120fa) (w 0xa442b5810f022a 0x20ac36780031bde 0x146400741378076 0x2b8c6c086bf0a06)) (q (w 0x154c087841d11a6 0x4de01d882b026e 0x7343a18cab1e99 0x328c45241699d66) (w 0x76614886cf02d2 0x22040e6810911b1 0x41f447c822d03b2 0x45408b83b502e2)))) (q (q (q (w 0x37bc14880b5021e 0xec41586cf0006 0x38c7e04109826e 0xc1c281800f0fea) (w 0x154c08788d315c6 0xec05a8def0212 0x5a447e41098006 0x42444f810f060e)) (q (w 0x20ac367852b016a 0x29f2084c0030522 0xc42de8feb00ba 0x39fc32a85991ea6) (w 0xc0848291096e 0x4240878a07103a 0xdec55c40319046 0x1760e683011d06))) (q (q (w 0xec00380311035 0x4267fb822a8063 0x8e431c878706c1 0xcd438586550cfe) (w 0x2d7459883b506f6 0x643fd41158522 0x14ac13581150b82 0x1b3c01d80030062)) (q (w 0x1e0c3e48638822b 0x8e45a083610536 0x1954341867f08e2 0xed41bd83350e16) (w 0x208a08bc29116ba 0x31cc6104115822a 0x12ac11c8b650c72 0x37cc3418e7f0cfe))))) (q (q (q (q (w 0x2f842e08b3106f6 0x640bb8e171dbe 0x45445188130e42 0x14ac01d83a70522) (w 0x206a08ac0310006 0x1fec29580191836 0x45401d80030062 0xc6415811501ee)) (q (w 0x236c3378ebf03d5 0x159447640f79be2 0x166c2cf848f022b 0xce209bc52b1b4e) (w 0x3acc32c80131702 0x3c8c14888d918ce 0x18843d78819104e 0xe9c3908137019a))) (q (q (w 0xc01d80310db6 0x21cc18282ec82d3 0xec2c041d98db6 0xc40b481d90467) (w 0xc1441341698006 0xc20b4c00302d2 0x19ec5704137826e 0x76625b89e50a22)) (q (w 0x45214fc0cd1031 0x3f8c2cc84970c5a 0x13bc0ec41159ada 0x4540ecc4ab0a1a) (w 0x294462941158a56 0x294433e42a19842 0xa8447684971e5e 0x21c42de81b90543)))) (q (q (q (w 0x281c43484cd1626 0x14ac2cc810f1a06 0x76408a800702e2 0xc01d80070e42) (w 0x4dc0b480310db6 0x200c64d885685db 0x14ac43c82330613 0xec0b4813705da)) (q (w 0x6f415042338006 0x10e458985631b96 0x1fea0dec5bd0a56 0x3dc40e42a185da) (w 0x5c42cc8397037a 0xbd401881152146 0x4dc0b482ed0466 0xc29582a10032))) (q (q (w 0xc400181d90076 0xd640f48ff28063 0x2fe41488b5d076a 0xc441140f797c2) (w 0x1b54693846a8063 0x101c2b341158d76 0xc1c07888bf00ba 0x43c1838826826f)) (q (w 0x258466741698aa2 0x10a435d85011b86 0x32a40878fc104e6 0x22d400480e3170a) (w 0x2d4557800302d2 0x61401d80310aa2 0xe5c33540b58062 0x2064132800282d3)))))))) (q (q (q (q (q (q (w 0x28dc0e28b72837b 0x7661668291103a 0x20640ec8b711035 0xec05a80030ff6) (w 0x8ce0668b5c83b3 0xbbc178832f069a 0x104007801d003e 0x206c2d6847d08a6)) (q (w 0x15142818dc508d6 0x39ac4b8871714ca 0x153c0ac842309d2 0xec00181bd03b2) (w 0x3aca0dec0b50062 0xa44413881d00de 0x3a0a0ecc7fb1036 0x1c2432a813b01e2))) (q (q (w 0x1c5c413891306f6 0xc40de80b503b2 0x4dc413413b8006 0x6f409d81d98a9e) (w 0xaba09dc0030062 0x158483c4265872e 0x20b451b8bef0d06 0x3c72139c2930976)) (q (w 0x3cc17c80110d3a 0x2b34168812b001e 0x3c72150c2f305d6 0x654150834d1692) (w 0x206c1488a371dd6 0x1fec71d806f1056 0xcbc01d80310276 0xc0de82f5016a)))) (q (q (q (w 0x9943f042a1903a 0x5a440e82730e2e 0x2d43fd82a10e2e 0xec018813b0006) (w 0x7400f8de482d3 0x11f42298041001e 0x3714235832f0b5a 0x25c438b85450a06)) (q (w 0x56421184e91cd6 0xbd409d81690a9e 0xc401d8003037a 0x2e9440e401d816a) (w 0x2d400e87fb02e2 0x3fc412f413b8006 0x2d605a87fa82b3 0xed41bd8f5d1055))) (q (q (w 0x56442b41698522 0x4ec0b8816910ee 0xc01d8031003a 0x2d5c32c8f388077) (w 0xd441ac882706f6 0xa445ae83b51032 0x740b8803b1036 0xc018813b0a9e)) (q (w 0x108c4e485448077 0x740b8803b02b3 0xc405a813b0a9e 0x21cc07b88ac8077) (w 0x4dc00e8171190e 0xc405a813b0a9e 0x2d40ac803b0006 0x4ec2a7801d02e2))))) (q (q (q (q (w 0xc400e818b0062 0x9dc02e401d9052 0xc420383888063 0x125404e403b9fce) (w 0x2e941d688d90a4a 0x4da02ec1cd146e 0x74485409d8a9e 0x111424a8d6c803b)) (q (w 0x207a05ac06f0952 0x2e347d5401d803a 0x1c8a07bc4b71a36 0x1e5439685bb1666) (w 0x7f4140819b07d6 0x1bc07b8a1b146e 0x103c20684b719ce 0x3c7c340853281ef))) (q (q (w 0x2cf420680f70c5a 0x12dc03789db1e2e 0x3f8c2398e9681ef 0x1ca425b913b1992) (w 0x3acc72880130e6e 0xa440e68a7f18ce 0x5e425e8096826f 0x3acc09b8e510026)) (q (w 0xa440e68a7f18ce 0x4de0bb8f6e812f 0x18c72486af0d2d 0x3acc6a58e5105fe) (w 0x4ee07d8f83039a 0xc0417f82c91759 0x4384024826e82b3 0x126086816d204e)))) (q (q (q (w 0x7fa0b4c39307a1 0x6f617c8bdb1076 0x38d20fecf530b21 0x1bc5ac425f80c6) (w 0x3d4c0fe84190756 0x72c41e8ec71c4e 0x1e8c1be8291039a 0x7f60768ff30f6a)) (q (w 0x39440ff80370e5d 0x97c0768ff303fa 0x3b412f82cb0522 0xd6411940ed81f6) (w 0x3341da41fd9eb6 0x3d644fb423398d6 0x2f0441542658336 0xdec139c01d04df))) (q (q (w 0xa8623d885684ef 0x144a157c9c504ed 0x11ac07180a11eda 0x393c3618503001e) (w 0x364c05488f31dce 0x1f9c28b818102da 0x38e087843913ba 0x36446986bf1aa9)) (q (w 0x36607188590aa6 0x2d5c071c3590c65 0x36443085b91e8a 0x3661bd801d10c6) (w 0x1b7443086250891 0x2fec47486c71946 0x43c06c8661182e 0x1b6c1bd801d1002)))))) (q (q (q (q (q (w 0x3e2206cc7af074e 0x2d5c5d782590eba 0x17041ac8da7091e 0x5dc5f0859f0b36) (w 0x43e3d78f771c2e 0x314c009843f1cc1 0x23b40fd81ff1842 0x166c5ab848f04b2)) (q (w 0x3342cf8cf11b4e 0x19dc3d7810f01b2 0xabc2958003003a 0x2b0440440d984ee) (w 0x7433b84ed021e 0x9dc06c800314ce 0xe0206cc823055e 0x406c35581971e8a))) (q (q (w 0x39047a2410f8dc2 0x3c4c087835b0702 0x215c0038800821f 0xabe56c801c8303) (w 0x43c4138bdd1035 0xc06c837b003a 0x18c0d4410f84ee 0x7ec0ff8c89046a)) (q (w 0x3dc443985c1038a 0x3f445278c9b0032 0x14ac0018819055e 0x1e2c3ab810f05db) (w 0x9dc06c837b0706 0x19c206cc8231216 0xb7480989ef144a 0x395a087c3570586)))) (q (q (q (w 0xd646ed42f99962 0x7340fd801305f2 0x22ec37142f99d66 0x8142cf430793de) (w 0xc1c1d58da70b36 0xdf465887730f8a 0x2fec413420586fe 0xbe41028e630d8e)) (q (w 0x43c36d83a706f6 0x3641be837f04ee 0x816001801d0cee 0x2afc20b8f0d0675) (w 0x7345a98c270b72 0x123c2b2893085f3 0x27b41d5859b0b3e 0x38c3d4837f06fa))) (q (q (w 0x38e06c8277040a 0xcc492806f01a9 0x282c0ff8b011f62 0x3c4c5808a25107a) (w 0x2792019cfb10586 0x56c0d440d59c16 0x27b419a908b03f6 0x8167ac851082b7)) (q (w 0x1b2c2e485c31759 0x1b844f786e30d5e 0x7ec5b689e4864f 0xcc0ad83272116) (w 0x7a43c74033840a 0x8dc0fd81cb070a 0x87410f82050dc6 0x56c11c89e482b7))))) (q (q (q (w 0x7433b852b0066 0x9dc07180d90006 0xc4a019c8231216 0x22145cd8a37038a) (w 0x1af435c8d550376 0x714311830a81b3 0x22b440980d90c26 0x1954330824508d6)) (q (w 0x1c2435d86bd0daa 0x3d7438388672012 0x7406080030e26 0x3661d3803306f6) (w 0x13b406c903510b9 0x18d436e40d98066 0x4c0d4875d0f9a 0x2d5c12c81fb03fe))) (q (q (w 0x19dc370835706a2 0x11b436380d90006 0x1c4c38386d508d6 0x74019837b0182) (w 0x964529882681c7 0x38c370835116ae 0x1c2436386550cc2 0x7401987130e0e)) (w 0x6cc0d906f6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1736744),(2,2213848004917117214724),(3,12953264180),(5,127008962437172),(12,8412152194057900466201),(13,8322342999),(14,1966292),(17,125908377215129),(19,116561655931021),(21,1040437629076840488),(22,8117540287061985271860),(24,9224344932578700484649),(25,1008922870468304944),(26,508954591547760647),(27,47832446869511),(29,9445705861463215104041),(31,132506520821961),(33,574460400068223070638363279400),(36,72544035534936202129121321),(37,71636529450414700315607172),(41,1080973871396167712),(43,14610330266468010762272),(44,216195324652494855),(46,31132976130367742489731097),(56,140207136325408345824607949597817002188804),(57,653661659850430338636724617220),(60,79723788034088),(61,70126220870269782511984775),(62,84121834545192),(63,132504103583784),(64,110510113611816),(66,79723788017704),(67,65289853509024612403519621),(68,84121834528808),(70,110510113595432),(71,8892371076208741384232),(72,309518863323255391756847620112),(73,110510650499112),(74,110511187370024),(75,279805582297411218033504231448),(76,7969898769482849132679),(77,8154397735417671721012),(78,8302003217597014138921),(82,4827787959671241677736691741655065),(83,62871669612198455084646532),(85,127005338247208),(87,1071983718196297894),(88,16980385998),(89,8449577176790337634356),(90,4169319985165457760281),(91,8560118003803140194344),(92,752686888506613150203798364169),(93,508963389251969103),(94,569512869970502745070672207925),(95,1085494518219284520),(96,132506252337342),(97,16980517089),(101,103912238358629),(102,100609676443681),(103,100061396860953),(104,4169459592355054501933),(106,13429792697193337626668),(107,100067571884085),(108,64076204678836490902831148),(109,472950223541218124266982146088),(110,828762947018973236),(111,65289853441460719838240915),(112,117107988783156),(115,117108257234996),(116,117107988668468),(117,2292073236158125441925010654543876),(118,309519165517915893056600875033),(119,1040449724376080424),(123,20771479586611188010202079717629435929),(127,9445196884334564794393),(128,3914975527546003480671046787997736),(129,132506654310452),(130,7969822190145161560104),(132,1017928976184999988),(135,2535578524717330732954454533193769),(136,869295343665209384),(138,1130530514560278732),(139,619007500512526258111573729312),(141,4888630234908134201198367970033705),(142,1035928523971657761),(145,968374534258720808),(152,132504104411176),(153,132504104706100),(154,2988701341749629755430),(155,4169401057655331823641),(156,860287595594170409),(157,2535581006038756214205941887082521),(158,296333799213776940494601659251879687565625307613413380),(159,2535580994250474950250007462477828),(160,77380144826429519896690862),(164,8892375605649576919233),(166,1085495069049102551),(169,33549831559837081724575750),(172,2361430964706048524310),(175,40047699464042225935916238563135774873),(176,1085493417431433256),(178,7859218300090709098629),(180,9445602261084499288209),(181,563017030543646797),(185,391848905400328209),(190,2535538904591296874710678026518544),(192,819690320177823768),(207,16980287575),(208,2535580999086215122196671177605124),(213,95118829191208),(214,95118829854760),(215,125905692565544),(216,90718635196456),(217,125905154768936),(218,16175128700),(219,95118829854772),(220,125905692565556),(222,119989097613977787367235607),(223,70126147164355527891656745),(224,1026915284114505769),(225,4685801179857093708947682840977448),(228,508963389318750249),(231,9445701296287715336233),(233,138542827626549),(234,477902286077393003011602251816),(235,132506654728232),(236,8486515702033541423145),(237,100617059360808),(238,139104396099636),(239,127005338427432),(240,100616522227752),(241,127005875298344),(242,127004801294376),(243,1080990919195885743),(244,222656808927236),(245,819750800901324841),(246,1035923583015108649),(247,8264825954294156566593),(248,1040449724174762167),(254,6752071343057886617641),(257,110510717607976),(258,46732465741829),(259,5192866378962909316108220856991796),(260,71939646596776408280121521),(261,65288783404191010264350866),(262,71939646596776401702412313),(263,65965474871827652618494291494381617156),(264,6789194543930004275240),(265,8560118009300832780328),(266,8560081975006121230376),(267,8892375605640985763865),(268,1085494518219202600),(269,8560118009300698333224),(272,34155881069802362142638084),(273,220455974060076),(280,62127776178221),(281,55312968442330208312623145),(285,633900866870243242868195467296),(287,69823915655410877583515688),(289,71335183677961896652873934),(290,1013428127752708249),(292,8523409178083581960232),(293,132506655137832),(294,69219341984059481622904965),(295,72846488364282292471103628),(296,2535581005433112604693168501653545),(301,30239925592079),(302,48362382970945264964976748),(303,391843406902665221),(306,382835108606189573),(307,12819341489),(308,75868655501516755722420398),(309,123155503390753),(311,16174792828),(313,14228635772),(314,1135039063399112893),(316,1126001074194735254),(325,70125113998062017532010536),(326,34088551882759),(330,594280740024566109920784965782),(331,53332153073743),(332,1013428125940523060),(333,463926291318824992),(334,106114751782952),(335,35737752207393),(336,1085473071634579510),(337,9298167872247065665589),(338,968374536742576180),(339,132503634845841),(340,106114751766568),(341,4169428084751191056391),(342,132503030833192),(343,116561186054196),(346,106114751537192),(347,132504104607784),(348,132503030603816),(350,76473081454761880821596185),(351,9335025397028340965575),(354,4362559541),(357,2287643987311497232388),(358,12282388532),(359,12550823988),(360,12013690932),(363,1085494516675215424),(364,837769598262722613),(365,18777414486423941722101818540110790662),(366,563005484463300661),(370,1753300),(371,7969961770390951206953),(372,139103656788032),(373,846777896962129972),(374,48521183089158219715685940581525520432),(375,828760198978109492),(376,846774597487591476),(377,846777896022474804),(379,59380540940324),(380,2271884921785593109893796438851625),(382,574473699359210129510244614277),(385,9298239938637196615733),(386,968330550438191145),(387,110016861775407821837795372),(388,4685712033361381655008340552876073),(392,4169324483817148751918),(394,106115288719412),(395,101717106917416),(396,101717107744820),(397,106115288719400),(399,101717107744808),(400,106115287646248),(401,4169401049958079438853),(402,1139543211977138364),(404,8560320698773867495464),(405,864792845495762997),(406,833265996822650921),(407,864792845495762985),(408,864792843481686057),(411,1080973871396167761),(415,72846340893926240267346056),(416,55529901105197),(417,132506789388328),(418,9445768912415271485633),(419,128108608659496),(420,15369511036),(421,3800461672582050406425),(434,139102583701558),(435,436900845800923153),(436,37782510936674313141977120),(437,106115557072948),(438,9335079428127294914612),(439,55531041890309),(441,2292164853695851285129792976248857),(442,132506252312766),(444,972895731307806868),(448,2361467000100808409132),(449,174826644299830),(453,1139494275454263349),(455,8449577176787116400692),(460,828762946817654836),(461,1139528915506069544),(462,70126220906301878401376392),(463,1040432681274720431),(476,936862535235256431),(478,132506789158952),(479,77379738971038301529112766),(481,12952436760),(482,77681158625073229311574068),(483,623994323614014656020375576624),(491,81922609545268),(495,1013428127417245849),(497,9298240000219915223223),(504,475424290046519946943859703848),(508,4021678473083544305710),(510,1013427027100229785),(514,869298644212678696),(517,16174735484),(523,463926289976598566),(527,127007486189713),(530,309518863544778468921860079641),(531,132506252140716),(535,65289853400915678338400390),(539,972895731307323525),(541,3689691127350883926025),(547,563005483926495240),(548,596759038729724023150413791284),(549,66498779337646440899985460),(550,563012082606809141),(551,1026930679088848960),(552,1031427681042202664),(554,1085491218207866941),(559,463924644199129120),(560,8523359638489224388648),(561,224306412503116),(564,9335065929424986906758),(571,139104396025920),(572,896320791733747847),(579,138554573168781),(580,140750441914493),(582,56630687965263),(584,62129655373872),(585,47834259382294),(589,8855473107002287644825),(602,53331481591825),(608,1126024165750628404),(609,16174252084),(612,123709689569425),(616,309518863434079977985123090457),(623,1085491219684073617),(624,1842040971433844782),(625,72543851193610551338565832),(627,1080987069898621072),(630,712789),(635,101715093651496),(642,4868347817747552351949180765634600),(650,132506252288153),(655,123709488275657),(658,463909248687333417),(660,453132300403244411548143616041),(664,37782141844153106822406162),(665,2535581007550097924652413114236969),(667,1085495069048840375),(668,128108474212392),(669,1035947224730230935),(670,828752501658509364),(673,132506789404712),(685,128108608430120),(686,77380144857963515462033613),(693,1080992019110232105),(695,70126147164364874680680500),(696,1080992019110461481),(699,8449626711987856973876),(706,8560320698773867520053),(708,77380513806356338425209040),(709,33853944789819433645621292),(713,8389009453),(720,68010047306144916779876404),(721,959370087005102132),(723,72846562344935913623519272),(727,1153045213960806560),(730,123708011053128),(737,247725470450524196),(738,436889300391763993),(741,117269936793993214347771920),(743,255041945181172799619350069264),(744,2535603291981999306071587867402265),(746,2535578529552997117917126090424328),(754,2535516621670294589960551026393113),(755,8560262142083443753095),(759,463909248888594464),(763,77378373754336014173110312),(773,16174932161),(776,8892199938864890191880),(778,238718269719232517),(783,3800421132488084480022),(788,436896996973273113),(789,132503634845736),(792,7674624745369370665000),(800,569520125850201148867090759814),(801,15302459477),(803,1040437629077045288),(805,140752992174270),(809,9298244508218461790415),(817,1040455221934219304),(825,68009936535594184767217704),(826,8855473096557329760428),(835,42540184502778647044942771144065654948),(836,9445768912415271485630),(837,684615318920396824),(838,1139520662726672456),(840,1126032413631692977),(842,72846340749789057327202344),(843,68727664943181),(844,55617340003327623834951720),(845,636374026570292702559656312968),(847,9445746381770670088244),(859,132506655170726),(872,72845455315073572302602373),(873,8449568153646620778548),(882,132505782591689),(883,1013423728363749521),(884,30528070413127668145135641),(887,72543961901050404488642620),(891,1153045213960839369),(893,1157556511042060466),(895,563005483121025065),(896,77379554481005889621368857),(897,534838459649448171789720297510),(898,8892371100949161517064),(909,851271047671849061),(910,51682885181459),(913,213856219611140),(914,7121289990349184696480),(916,218254266122244),(918,213858904293420),(919,222652312633348),(920,623991301004412306905442451497),(921,224851335888900),(922,959351393092788276),(925,9298285040065083605055),(926,3350793),(927,68726255132717),(929,1125956536389525545),(930,3800421132488487018521),(931,3219739),(933,3350811),(937,3350817),(945,3252519),(946,463926289372356613),(947,3350823),(948,216057927548972),(949,213861052039244),(950,217707194990636),(951,216060075294796),(952,222105241501740),(953,224854020571180),(956,8560320698775009009704),(958,1040457422299242536),(959,59380540940356),(962,17181819073),(964,3187007),(968,59380405968901),(969,534848433287459985336807456808),(972,3252549),(973,3318085),(974,6936804518167793008680),(975,562985691710398512),(976,3252551),(978,1837530776884404256),(979,222657145061452),(980,68726255427661),(981,217709342736460),(982,9445818456958840610969),(983,8389140539),(985,3318097),(989,123709488275654),(990,436884902009708561),(991,4058747614811174461495),(992,563012082606710825),(993,9335065928324669931654),(997,534854479650565519360508985384),(1000,2271904725501417404109033662783506),(1001,2213848004917117108228),(1004,2213848004917117394950),(1005,123153624596567),(1006,1085494519158989007),(1009,959350843269783592),(1014,1085491218207932468),(1019,65289853400915678338400296),(1020,574473698252265853157117050920),(1022,55531042054180),(1027,828762948294066216),(1035,8449437548705657290792),(1046,1031386441974095889),(1050,1153045214162165920),(1051,132506655138011),(1052,4612194980714175127593),(1054,17531453724441157293981700),(1055,842274297670369446),(1056,106115154256019),(1057,37936842579973),(1058,574461306762619314506298589224),(1059,9261337509272361509036),(1060,14647178713120658104329),(1063,8302021240249244057760),(1066,1008867896028037184),(1077,139102448681024),(1094,1753212),(1112,2089320948200522316165638569402393),(1113,9445818463005751959728),(1114,1040450275608043652),(1117,13429734148748914237484),(1118,4026982453),(1119,463909248217456662),(1120,463922444504735766),(1121,1071984270166614182),(1122,47832447057945),(1123,77380144857960215316136109),(1124,67624126308374),(1126,563012083211083824),(1127,34088551882774),(1128,9445818439364976762932),(1130,10268893316),(1131,1153060608331653313),(1132,495452588020785193),(1139,1013430326977044532),(1141,2072790),(1142,427891448395448396),(1143,64987510797125380663877640),(1146,123709823844545),(1147,1139534415548227636),(1148,1564844),(1151,101167352037526),(1152,139103657705574),(1153,101167352135830),(1154,8486475169637500305608),(1155,72846230253995293899169938),(1157,1753173),(1158,833201119059836952),(1159,56629546967087),(1160,55617339895198896143892503),(1161,9445701296288185114665),(1162,3691421732),(1163,97926681115942210632744964),(1164,968389381894496391),(1165,348489191548199489154535333897286492471469),(1166,17593863954439),(1167,7969822186296669438016),(1169,84122639433780),(1171,8707908163813707718696),(1172,106115288473640),(1175,84122438541352),(1176,3320765255823988736044),(1177,1126032410477519020),(1179,959370087072161844),(1180,968384434159108228),(1183,990910129816936500),(1186,5192891139275221143035983352750153),(1191,105015844151461),(1193,12819292332),(1195,8781690626611434561671),(1197,55531041890345),(1200,16779108527),(1202,139103322153148),(1203,1153045214162190489),(1204,1031448024424554697),(1205,100615582834820),(1206,1017935026518900883),(1207,7969898747490334834833),(1213,279807093639166696103831240745),(1214,17181941998),(1216,37782916710999636557479940),(1217,2140029502323630850052),(1218,76171182117838041390874820),(1219,139100905914420),(1221,463918594066161671),(1222,563012082606768164),(1225,34088551882790),(1227,1017928976788996268),(1228,454892702644117542),(1229,436889300727177233),(1235,62128917127200),(1238,16845750444),(1239,562985691106377760),(1242,83015275585544),(1243,55531042127945),(1247,8855464086055177527368),(1249,328801260268757017),(1250,8389140533),(1251,4095636594410358423596),(1252,10133700633),(1254,68727664648261),(1257,65288783381669163500634128),(1258,846777897297674292),(1261,4169401049959085973529),(1263,8389099573),(1264,508960089106333764),(1267,68727060865092),(1269,106115557081140),(1270,8389304380),(1271,68725181546556),(1276,828760199582089268),(1278,17181941980),(1279,105559626096665),(1280,15973703870),(1281,328793011515498503),(1285,30240126844950),(1286,132506655170695),(1289,391851654649405462),(1290,106115154108468),(1291,68727664943205),(1292,16779165879),(1295,1126024165952250003),(1296,1949883),(1298,562979093835259945),(1299,118211795673241),(1300,563017031214342189),(1302,17181663422),(1303,65893467769502801541128334),(1307,328789163828887577),(1309,9298023808193461969043),(1312,508946894765105169),(1313,8892267488468502978696),(1314,72846377778403339872559238),(1318,140754267152567),(1319,968379483134885942),(1321,60480052568102),(1324,6789068420597026693172),(1332,9445818456959042101408),(1333,563017031214735420),(1334,1071983720074371111),(1337,508946894630887441),(1338,1153027619828146228),(1339,77380144655277889710121120),(1340,436889300592959505),(1341,463926292795432998),(1343,56630687752199),(1346,123709488275606),(1351,139104396026044),(1352,463918595878494230),(1354,7969952822025031721012),(1357,1022418281489924148),(1358,968391031027605556),(1363,508966136420106257),(1366,495452589698654246),(1367,123709487784083),(1369,1842020079102066713),(1370,9445872480361213517876),(1371,562985690569449504),(1375,56631627399206),(1376,12282175540),(1380,106115153920052),(1384,139103322169557),(1386,981901830581199045),(1389,16175128769),(1390,869295895434543257),(1391,140753663148204),(1394,4612194985665198825513),(1396,68727060865084),(1397,1130533264211607716),(1402,633901773527669425848832401556),(1403,1130509071935504436),(1405,828762948696899734),(1406,1085491220020109513),(1407,117108257235078),(1408,696339),(1409,27203930345656096844718084),(1416,117112149426308),(1424,508960089106292761),(1427,846777896961876020),(1428,4169450601101000327247),(1431,508960089106317320),(1435,31131979875570177766735876),(1436,17181941950),(1437,15053106176229601189969),(1439,71335183677961893228970025),(1442,1787959290313760772),(1443,1837530776884428881),(1445,80274080784516),(1446,16980517077),(1449,495452590638030889),(1451,283758665985802284),(1453,9445746396066469290144),(1454,508942496047636512),(1455,118207634522244),(1461,436896997912944672),(1463,1085473625686278304),(1466,34088551653395),(1468,123709823779009),(1469,70125556787483128968192145),(1470,2072769),(1473,132504104698001),(1476,463924642386993193),(1477,118211795869897),(1478,53332421566544),(1480,118210855485512),(1481,391843407506776071),(1482,68726255394893),(1483,16980123838),(1484,277318216169031397509389680656),(1485,118209782145156),(1486,8389353532),(1489,508960090314432585),(1490,40134926139417),(1491,968391031362158617),(1492,127008023158985),(1493,563012082607079492),(1494,288265014660677676),(1495,123315045791168742289932332),(1496,4612172442375006044204),(1497,8389099579),(1502,288265014862004268),(1503,33852284393686771224117264),(1504,16980517054),(1506,141295566585920),(1507,33853243727977340482420752),(1509,123708950913159),(1512,981902929958609095),(1514,53329065615377),(1515,118211795820694),(1516,16980517102),(1517,1787976884513071108),(1518,132506654875838),(1519,9445868005349290639462),(1521,67625804152854),(1525,1085494518957662409),(1526,990910129817288852),(1527,360328107062009881),(1528,563009333827764284),(1529,1080994767486582974),(1531,436892599463739424),(1533,9298285040065083605182),(1534,990910129816895557),(1536,118211795820727),(1537,117107988676660),(1538,1819489987478298665),(1539,968389381893333000),(1540,76171182117838041390915780),(1541,1135030266232520901),(1542,76170591758970140204089492),(1545,139104395567156),(1546,7859159753297231028276),(1547,1085494518219350166),(1548,15973769406),(1549,16980418753),(1550,139104395649076),(1551,118211795796118),(1553,16174817452),(1554,53331481927712),(1556,1085494517548261569),(1557,68916741670855888258367620),(1559,138553499295951),(1560,1085494519158907076),(1563,83567782993952),(1564,4169459609948582846505),(1567,17181843628),(1568,118209849516210),(1569,563012082606932016),(1570,9224335917139552092294),(1572,1130504672546816052),(1573,118211593429015),(1576,968391031362986036),(1577,8389492827),(1578,8449599694788474601619),(1579,594282553966873517552186196101),(1581,972894630654926900),(1582,1153058959668330702),(1583,1153060608935772366),(1584,936832844864520327),(1586,8892262976621531725960),(1588,563005485335814217),(1590,145691330953243),(1592,4132561611055247695909),(1594,2089330851418863430236513182613508),(1595,562985691240636452),(1596,463906499438460975),(1598,2089231806845254059076751080964100),(1599,56631426162767),(1600,277329702366427932968436203593),(1604,855752655589834790),(1605,563017030878896181),(1609,123709890928846),(1610,8302007727800893161668),(1611,1044961022799487149),(1615,64987510797125381267914777),(1616,1035888394213187625),(1617,6778691657),(1624,1751935993403334700),(1626,508960090515644448),(1628,1153045214162165953),(1635,8302007727800624390277),(1636,463918595744276548),(1638,990912328840544404),(1640,9445818463007429754929),(1641,8892375604550803234868),(1647,1842020078028251140),(1650,7121298999747664085137),(1651,563012081197359145),(1652,8892371100950370779329),(1654,77380144848955216427032752),(1655,53332421566496),(1656,68723839180832),(1659,1126026915805282482),(1660,990910679573217413),(1661,7268863942936511954996),(1662,53330676228118),(1663,544758000333941088812128059444),(1669,140754267545831),(1670,14430150809),(1680,62128917241935),(1681,33853723433395249075404844),(1682,972894631594926228),(1683,1040450275608510671),(1684,436884902143926289),(1685,8449622214436684669076),(1686,1153045214162190481),(1687,118761685926023),(1688,1080994217999245484),(1690,68723839262773),(1691,127008023134343),(1692,77380144799408472895103136),(1693,436889297707253777),(1696,118211594543239),(1700,562985691106353184),(1703,15052980061144839979040),(1706,1085493419445952713),(1711,140751515803838),(1712,101553901355192311743774736),(1713,8892402627247341117606),(1717,1035948325315731656),(1720,4624924240484863780117827237871668),(1724,2361457991252017774614),(1725,1049465172316979241),(1732,140753596367067),(1733,65289410679070554162667655),(1734,100617260679318),(1735,88859811125186252303917062),(1737,126457260597391),(1739,139104060448981),(1741,7859141735599247138868),(1743,55529028624425),(1744,3557171245),(1745,508963389520404559),(1747,563003285440143392),(1749,7010586989211723513926),(1750,4612122903329531928601),(1753,14295203927),(1754,1085495069048881318),(1755,77380144830927622167199917),(1756,88859848212345678522023942),(1758,34155954870293305093595161),(1762,123709689569481),(1764,423386197889835033),(1765,127008090284164),(1766,83572884037685),(1768,9445818456958974992544),(1769,1031444175731146949),(1771,1085494519158644788),(1774,68723033915437),(1775,14610258203375676317718),(1776,72846562344937562689806512),(1777,959367336950964276),(1778,950360687451996212),(1786,508963389318815791),(1788,1071974922103275670),(1789,12953329760),(1790,508929300431577105),(1791,68916741670850387210559620),(1792,1126006017298890832),(1796,10805051408),(1799,34155954870289455863111705),(1800,1130524467044843668),(1801,118211594469559),(1803,436884902009765913),(1808,16980492513),(1809,463901001746030614),(1810,277331515718223329419927584784),(1811,47833453633555),(1812,463918595274121235),(1813,33539064520742),(1814,56628540219439),(1816,495452590436966473),(1817,1787969185918369801),(1818,47832447000584),(1820,118211795796121),(1824,811093),(1826,8892371100950370828488),(1829,432397797070323788),(1832,47832447107091),(1833,563017029335531597),(1834,1648378493358686247),(1844,61026586763311),(1847,1022438075987951764),(1848,1135030266232520913),(1849,463924642588205063),(1851,255033179546553311831286497284),(1852,9298059812248247607377),(1854,21762140573662811898560516),(1855,508967237542551600),(1856,436896997912944708),(1857,495452587550908438),(1858,118761685704851),(1860,14161494171),(1863,4169324478868675223593),(1867,1783478785128718412),(1868,1031424930250530868),(1870,8301994212603360124980),(1872,990909029500002437),(1873,8117526774614707970100),(1877,391853303446970393),(1878,3800484190580187258921),(1880,463904850171043881),(1881,463901001410486280),(1884,37783101318059662709833774),(1885,59927410679853),(1889,563012082741321796),(1896,3763527634444456624153),(1904,16980295893),(1908,463904850170945558),(1909,328789163828871193),(1910,4169401045560502591513),(1911,1035941177416278183),(1913,3800421132487614603289),(1914,4612194981816908029993),(1915,70125999545369695016329352),(1916,110511187443849),(1919,855785096552194183),(1920,9335025395928628052101),(1921,79171347095577),(1922,68723436593188),(1926,454917444138770437),(1928,18610672678221916912980718385530798089),(1929,8389091381),(1930,40134926082070),(1934,508942496182009897),(1935,68726724976693),(1937,563012080190865453),(1938,62129789599789),(1940,436884902144081945),(1944,123709488275639),(1946,508946893221715985),(1950,240189082819664412155060797484),(1951,1130522268021588116),(1953,8449599695888791535749),(1954,56631426015279),(1956,108311089848390),(1959,9445872495206701088975),(1960,47831507476487),(1962,4612172459970078031948),(1964,37936372719621),(1966,16980385982),(1968,563012081197621296),(1970,132506655137975),(1971,252556090025577527100190015492),(1972,82467667492916),(1973,247727118711201797),(1975,4169401057653721137177),(1976,7084297404310278815796),(1978,68726725025851),(1982,88512363937800),(1984,959370085729984564),(1985,53332421566486),(1987,562985691509088288),(1991,14646994047942407692292),(1992,274853519207739438184538759212),(1993,140752992198846),(1994,30226466282644251840389124),(1995,62129655373895),(1999,132506655170758),(2001,132506252427473),(2003,1783487578738401321),(2007,40133852315653),(2008,30240126869509),(2009,68724644683836),(2010,8389492787),(2016,7969682573058819367045),(2017,17181663415),(2022,574473397201542205999301558324),(2024,864726316451528728),(2026,8892344059559316553780),(2032,46733271146501),(2033,508966136890007593),(2034,807160482324201356930176049158),(2038,32988905971753),(2039,391835709717291015),(2041,1819489987813892140),(2042,68726724984883),(2047,980482665629869768148489871384),(2051,140749837885593),(2052,140753663090860),(2057,68726725025845),(2060,100615448477828),(2061,68723503702052),(2064,17180778559),(2070,10805780496),(2072,594283460661062566146622013586),(2080,77380144857964063808282807),(2081,126449676263495),(2085,123705863905296),(2087,508942495712141344),(2091,9445196884334363467801),(2098,8302007711856162185364),(2101,16778911919),(2102,328798508603850769),(2117,288265014861987879),(2118,19345137678337171393970198),(2119,1764728110280871985248071909056534),(2132,436889300593090577),(2140,463922444773285961),(2144,436900846203306001),(2145,7969822202790015082632),(2147,77380587633869427754893521),(2152,1044962122512392367),(2160,1130507972356915350),(2162,29140413915141),(2169,1022421581367271574),(2176,3557064723),(2178,139103053717710),(2183,7674732831760427630725),(2184,727939572700690847966047551493),(2186,932349587208978577),(2187,1040457422299799716),(2189,62127776047141),(2190,564563529583925776382690467982),(2196,55529364168745),(2199,101167352037529),(2205,3800452665382795665449),(2209,3579060193706555678737),(2227,1153060608129400886)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xac4071c4390235 0xc43388770b6a 0xe0a08dc01d0cee 0x1b7c31a87c50f12) (w 0x93a0adc46d0cee 0x35545758027804e 0x191435c886110ae 0x21c46aa88688353)) (q (w 0x9143fd806f0b6a 0x7ec0ff81950352 0xd3419a838104b2 0x1b1c35d86b902b6) (w 0x30438386d508d6 0x2b7c38486610236 0x20841bd8f5d0e26 0x364276801d0cee))) (q (q (w 0x21ca0adc0030066 0x2664529886311a2 0xd3419a838104b2 0x1954001815b0dc2) (w 0x198408d87070d8e 0x3d743898adf0e12 0x13b400e882106f6 0x1b7206cc03301b2)) (q (w 0x328423686770b16 0x1b1c36a846b1056 0x1c2438386550cc2 0x7406087131eba) (w 0xdec1be837f0006 0x21c448386888237 0x19841ef8aaf0aa2 0x1c1c36a846b0e12)))) (q (q (q (w 0xbaa0adc0c10e26 0x21c419781cf0372 0x9a0d4c2f510e6 0x19146bd85770372) (w 0x2746aa88a4804f 0x1aa41e5832d004e 0xd340ad81a90562 0x1ae400182f50dc2)) (q (w 0x1c2433086c70d7a 0x1b54235864509a6 0x208456f80c10e0e 0x27600e871309da) (w 0x21cc37082b108a9 0x1b1c56f800316a6 0x1c1c38486610caa 0x27604e801d0e26))) (q (q (w 0x36408d8f5d1056 0x2b7a06cc37b0066 0x364116811b8e26 0xce00e837b0066) (w 0x9cc06cc357053d 0x56e01983b50762 0x19dc5e28b391055 0x10ec2f641a9803a)) (q (w 0x144435686b1139a 0x2cdc4cc81ff0a1a 0x6ee58082651e26 0x1d6c0e2805903d1) (w 0x3f4452782ed1ee2 0x16600181bb040a 0x181c35b8625167d 0x74001844f0dba))))) (q (q (q (q (w 0x2fec60c86c717d6 0x21bc02c88730cc2 0x56c0d486db003a 0xc0dd882680b3) (w 0x20620ddc01d17ba 0x6a402c81bb055e 0x1124321405982b6 0x305c36386dd0c4a)) (q (w 0xc14413866117f6 0x7410282cb01e2 0xd5c36d83a705ea 0xcc00183b104e6) (w 0x3c46fc415b80b2 0x14941808655080e 0x2f7c0ddc1cd11b2 0x19dc5e281cb9782))) (q (q (w 0x20f20f4c003003a 0x8764c98f131602 0x11ac6aa802719a5 0x199c35c86d50032) (w 0x1c3848707101e 0x21cc38a8c230912 0x113a013c01d0006 0x1b1c36e86250892)) (q (w 0x19845ee8bfb182e 0xb2c078821d004e 0x19dc0dd8855040a 0xc17a84ed003a) (w 0x1640ad81e90db6 0xdbc59b40598066 0x2c048b38999104e 0x1b3c3868a8f1a16)))) (q (q (q (w 0xec41a7834d003a 0x219a0adc0330006 0x56c60941bb8746 0x16400e88f90376) (w 0xe5c150801c82b7 0x56e02c815b043f 0x3661da80d90761 0xe5c11bc3a310ad)) (q (w 0xcc0ad80d9048b 0x283409c415b80b2 0x305c32181398d6e 0xbd400e8305104e) (w 0x81416580f10006 0x56c019800300b2 0x3ac417488ac80b3 0x2b6c16b415b8006))) (q (q (w 0x23620adc01d02b6 0x20ac4398bd90caa 0xe5c43b42058786 0xc102801908ee) (w 0x740ad8103003a 0xe5c439410389da 0x13b402c882082b7 0x743868c3e80b3)) (q (w 0xcc1d883591056 0x6a2102c059045a 0xd6c80d41a9843e 0x87e00181970352) (w 0x7140fd82351911 0xc2452788731ee2 0xc40c82a5055e 0x208441181a9043e)))))) (q (q (q (q (q (w 0x164116820509da 0x7a210fc205048a 0x40e27688210206 0x1b720f4c2c31449) (w 0x9a11cc6e10472 0x1b6c00e8c2317f6 0xbec0e688f9004f 0x7a411c86af0d8e)) (q (w 0x16411680330206 0x87c00184ed040a 0xc940dd40599046 0x7413983b1069a) (w 0x13b441080590066 0x20aa06cc03301b2 0xcc1d8834d064a 0x209a081c059003a))) (q (q (w 0x81638987090cc2 0x11aa08ac8350229 0x231c12381411166 0xbac4a781c1044a) (w 0x4542a8832f164e 0x4e468586bd0dae 0x209c3898661106e 0x244c081879f040a)) (q (w 0xbd41d3801d0e26 0xec41a683b502e2 0xcc001805901b2 0x38c2da40d99216) (w 0x19dc40d82b11032 0x1c24330811b0006 0x206a071c01d0e26 0x38c410410381b2)))) (q (q (q (w 0x45602c84ed01b2 0x4541cb80d9046e 0x208404e81ca822b 0x74389800309da) (w 0x46c1cb81028237 0xcc02c80d9022a 0x3ed4729858a8067 0x366003880c80b3)) (q (w 0x40e00e840b1031 0x1b843e986ab1ce5 0xd5c7f0828704fa 0x35842538bae822b) (w 0xc1c1d78da70b3e 0x1cb43b987b30f8a 0x208c08dc7af0ee2 0x19dc2e0827d050e))) (q (q (w 0xcc001828f003a 0x1f1406a41418206 0x164c00e86770e5a 0x17aa06acf130066) (w 0x209c12b82531c82 0x206a06ac03301aa 0x170406a8819055e 0x35820a0c1410352)) (q (w 0x328c60287b3053e 0x46c3d782dd0f52 0x72e143827d051e 0x19dc00181031046) (w 0x352081c033003a 0x3f4206ac00312b6 0x60600c8181055e 0x208c276800301aa))))) (q (q (q (q (w 0x3560a081030352 0x74758837b04dd 0x261a081c8270006 0x20ac54781dd0cd2) (w 0x2292081c01d0206 0x50600181cf1b3e 0x5043868d9f1151 0x40c2618003003a)) (q (w 0x40e06a890b003a 0x87412a810f1759 0x43e2c98fb11e26 0x1ea465182f9104d) (w 0x164c147827d0236 0xc00e86770066 0x1ad416480588283 0x2ef45d940598d5e))) (q (q (w 0x38b402c82fb175a 0x26da02cc593039a 0x6417c8f0d18ea 0x1642e087a90b72) (w 0x50441381cd1c5a 0xcc00e8677021e 0x40c41184ed0006 0x9f408d405981aa)) (q (w 0xbea06ac593051e 0x6d400e41039f6a 0x30c4235411b80b2 0x18fc6f041418daa) (w 0x1b544d6814108d6 0x206429b90d117f6 0x198430387dd0db6 0x74019827b00b2)))) (q (q (q (w 0x5041d181388283 0x13b4001811b1042 0x20920a0c01d00b2 0x6040a0800312b6) (w 0x19dc00181cb0282 0x46c2768033003a 0x35841d789ec8283 0x1dc43d487b31946)) (q (w 0xa3c13e80d50f5e 0x1b1c36e40d58b26 0x375c2248625004e 0x16433085e10272) (w 0x50408780d505ea 0x19dc00180330236 0x21c2013c4ed003a 0x9545df40d981b2))) (q (q (w 0x7cc35a8e2b05f6 0x1ff44db89ef2152 0x1afc0af418187ba 0x358c5f584230aa6) (w 0x198440188690c1a 0x30a4306814882bf 0x6040af8007100a 0x2084013801901b2)) (q (w 0x504087859301aa 0xcc00e86770006 0x208c08d84ed00b2 0x9c061801c804f) (w 0x20dc48d40599056 0x30e11287130cc2 0xcc40e8115104d 0x33b206ac0590006))))))) (q (q (q (q (q (q (w 0x109c06a88250c7e 0x1c4c019827b1032 0x30da06ac027003a 0x35440c811d0532) (w 0x33b440e8003004e 0x206421387130c7e 0x74019827b004e 0x34b43f040d5904a)) (q (w 0x328c40e84d90a9e 0xc147801d0e26 0x35606a80270066 0x740138f651031) (w 0xec3fa40d581aa 0x7438984df0aa2 0xea4644403b8006 0x203c0e6891306f6))) (q (q (w 0x36402e882681b3 0xec02c801d0e26 0xcc001828f01aa 0x3540ec881d004e) (w 0x70201dc003004e 0xd3419782eb164e 0x322c36f85b12096 0x134c35286250906)) (q (w 0x9b4302842908d6 0x1ae435e86c7135a 0x342c06187090c0e 0xec330814d106e) (w 0x16400e871304f6 0xcc001828f074e 0x242c06a82f5004e 0x208412280e28077)))) (q (q (q (w 0x176013803b09da 0x1c4c489837b0139 0x7401d882100b2 0xe001802709da) (w 0x164001815b0139 0xe02e80270076 0x1c241c980c31845 0x9ec40d87130cc2)) (q (w 0x7401d88210066 0x207c001802709da 0x2adc13e85e48007 0xce0bb8e17004f) (w 0x3e0c3d3858f2181 0xdfc7f9876d037a 0x1ef469484b506a2 0xee0bc8ab7051e))) (q (q (w 0x1c4c41b855d08d5 0x343400140598cc2 0x2164590880080bb 0x276432885f10ae) (w 0x33f2061c1ef1051 0x5dc1618c7900e2 0x356061882280e3 0x5dc1a78f6b00e1)) (q (w 0x2f443e4071917a 0x269c43440bd81aa 0x27fc06ac87510de 0x27405e886f1006) (w 0x2d146c740bd80ba 0x3fcc3b6872f0ec6 0xdfc38586551e4a 0x307a06cc37b06fa))))) (q (q (q (q (w 0x38e203843d136a 0x30a087c06b1e21 0x30e411881d00ba 0x21bc40189ff01aa) (w 0x3a061c05d0186 0x1fea03cc079010a 0x14397408580ba 0x39fc06883a91fe6)) (q (w 0x413c1bd87090caa 0x3460bb82c301d6 0x152c27d82bf0a7d 0x3cfc69a8c0281ab) (w 0x204c27d8d2f18ba 0xa08ac0031002 0x204229411b974e 0x316c7388939001e))) (q (q (w 0x152c27d8c510a42 0x46a040c46b07da 0x152c08a882302ee 0x1c846c4846b07da) (w 0x206c0018b8b01aa 0xa061c05d0186 0x278440e4115944e 0x19046e68bed07aa)) (q (w 0x2864203849d220a 0x1b3c27d81211c26 0x454414839b0006 0x208c06183e30186) (w 0x30e00180c31802 0x1744008d351025 0x45600180c3169a 0x2a7449f8d6b1815)))) (q (q (q (w 0x2d3408a87fb0a9a 0x200a08ac0030186 0x454001811b9a1a 0x54002810e822b) (w 0x162538bf711de 0x56456807110cd 0x3c7c2e48a790121 0x21645ab84d11e0a)) (q (w 0x26bc6d682551a92 0x19dc00a8d3502ee 0x30c0018b4d1046 0x2d340014015822a) (w 0x43e1ff81608123 0x30c08ec0911055 0x52677789188283 0x56e0d983430429))) (q (q (w 0x167c67880e31a45 0xc2dc845f0f5e 0x2d7c60f40e382ee 0x43c0ad8eef0292) (w 0x13ec3f088250572 0x2b402585a6821f 0x1f844128f430996 0x2884601862b185e)) (q (w 0x38c08786671a82 0x13ec097805500d6 0x5dc04886770006 0x30c0a08827103a) (w 0x564118015022a 0x1fea025cd0d1025 0x1c4462f4091944e 0xa741cb867481c7)))))) (q (q (q (q (q (w 0x114282410f8552 0x141208ac4331dde 0x4542a381490082 0x39fc27383b88283) (w 0x104282827b056a 0x10ac2a3804d008e 0x11e190800309f6 0x422a0a4c717040d)) (q (w 0x1b1c51488bd06ae 0x233c505837b0e16 0x20ac54280f11032 0x24143dd849d1c42) (w 0xc061854909f6 0x30c0018f311052 0x1fcc0c4911c82b7 0x279c08c800f07fe))) (q (q (w 0xde41ea8a731056 0x300c414881d0a92 0x126424e8e2102b6 0x34bc3dd84651b26) (w 0x30c5428549120a 0x56e042800309f6 0x61c411899b0fc1 0x10cc027839702da)) (q (w 0x22f2027c4071b26 0x208c0e884b70622 0x206441388cf1416 0x13ec027854701e2) (w 0x56c04283a70006 0xb62027c829103a 0x1274362854701a6 0x2e5c4be85bf071a)))) (q (q (q (w 0x13ec3678c1b0e22 0x56c027882b01a7 0x49c4d3404f8006 0x3c42a38407088a) (w 0x57e25b800309f6 0x57c19184b70341 0x208c0ad8085074e 0x2074414804f1032)) (q (w 0x152438b8344809f 0x13e0ad8003009e 0xc6c09082950619 0x13e027815b0726) (w 0x27f41b6851d1e9d 0x13ec60d871101c6 0x6cc4c6889c82c3 0x24dc177834d032a))) (q (q (w 0x20aa0c0c0e105a2 0x13c001832102c2 0x315c30d41a182b6 0x84410986250042) (w 0x1c2c32a82710cfa 0xbcc6248a9b13d6 0x46400780e90362 0x43c08a81410a8e)) (q (w 0xe5c190800309f6 0x300c5fe89e08043 0x41ac4f54115880e 0x3a40d88cff1892) (w 0x4542a38119001e 0x12dc0108047185e 0xc840b0814909f6 0x11e0ad804f0006))))) (q (q (q (q (w 0xbcc53a80790789 0x12ec07481b10fe2 0x504010800f094a 0xc840a484fb021e) (w 0xd3437740218006 0x3a41ea8cfb07fe 0x3504617800f1d46 0x68402381810042)) (q (w 0xc840b0814909f6 0x20a4001815b009e 0x243c09f4021903a 0x20ac40c88cf1722) (w 0x30c41483a701aa 0x101c21c80030a3e 0x34bc08c800f0022 0x3c427d854b0a7e))) (q (q (w 0x3004010800317ae 0x1302023c0030042 0x2cc49c86d50b7e 0x14fc0238c510102) (w 0x152c5c580d51a5e 0xc27d80210a3e 0x22d46938f008043 0x3aa023c4fb0a9a)) (q (w 0x12dc0bb8a0301b2 0x2074414881b0646 0x1fec36785e11032 0x840018ba9008e) (w 0x34d4401404f9046 0x2d5a040c8131002 0x385c6a48283058a 0x215c6d6835702ee)))) (q (q (q (w 0x174040886510ce 0x280c06840c3809e 0xb6a068c32302ee 0x3565ba8993051a) (w 0x189c438834704d1 0x1ae432a866d0cfa 0x3541bd8bfb17e6 0x12dc068887703ce)) (q (w 0x3662f087210006 0x30941be80051261 0xd5c12a822f173a 0xf1c0bb8c771b5a) (w 0x13ec06c8875115e 0x21a206cc0210006 0x36444280eb9a6a 0xc5d480810186))) (q (q (w 0x206027805d0042 0x20443782a310bd 0x1c4446b404f809e 0x5c45d480528103) (w 0x24a4044814f031a 0x153401088b501ca 0x14e02788230006 0x33dc12180d70ae5)) (q (w 0x189c40683470b7a 0x146c6e540c38c4a 0xd1c3be85bd0bae 0x189431380c3101a) (w 0x201425b84fb1c02 0x1612061c0031752 0x111206bc3471ba6 0x3e5c3bb8cb50172)))))))) (q (q (q (q (q (q (q (w 0x39a44e38769092e 0x189c6218f1f0cfa 0x35c40640b9896e 0x1b1c36a8a290172) (w 0xe9c2f080c30d72 0x2ea440280811026 0x30e40880030042 0x282c1bd81c5015d)) (q (w 0x10a42a380f1119e 0x2be00184fb0cda 0x8400180811055 0x95418882de8103) (w 0xe9c38586550d06 0x3541bd84b70586 0x2e406b882481ab 0x1ae436386d51452))) (q (q (w 0x2bc00183a701aa 0x207404080210bc2 0x20a401080031752 0x13c40c80af0186) (w 0x13e41180530042 0x2c4029c1d31035 0x8427d85491a4e 0x20640c8003009e)) (q (w 0x15ec64a84750b55 0xdec04087170c96 0x15246938819119e 0x2a14078802109f6) (w 0x244027c003009e 0x2c8440e40818006 0x8404080af9752 0x20a4411881b0006)))) (q (q (q (w 0x3cc4027802101de 0x1fea027c003009e 0x2bc0104047808e 0x20a404288230006) (w 0x2ac4f540819036 0x5c40ba81010fc2 0xe5c0278321134e 0x27ac1e440af8042)) (q (w 0xc8415a81870156 0x2bc40e40ab872e 0x208c01080031752 0x2064148081010a) (w 0x15246978d270b41 0x84027808109f6 0x5440d40218006 0x23e4349870a802b))) (q (q (w 0x1b940d686d5187e 0xfd4046845b0ff2 0x343408c832b1272 0x152c5eb8d2f0a7e) (w 0x8427d8015077a 0x340ae404f8006 0x364c29d843302de 0x382426b8630801b)) (q (w 0x46469d800f0fc2 0x342a380f1023e 0x28b4235881d0ff6 0x34341cb860b068a) (w 0x1c541d3800309f6 0x2060108c23044e 0x1c1c1bd88cf1031 0x14fc0788bd10daa))))) (q (q (q (q (w 0xef42a58bd71b6e 0x1c5461188230102 0x8427d804f056e 0x2d34415404f8006) (w 0x1dac1b385ca8103 0x309412a800511da 0x5dc6d68e17173a 0x216442b880106ae)) (q (w 0x8433b84fb0a56 0x34d440d40058006 0x2fc08e8005011b 0x8b40018d0d1752) (w 0x75c3308a210456 0x2152002c04f0042 0x1442f88a31a6a 0x2d3433b804f0bc2))) (q (q (w 0x3032002c0030042 0x112c168804f92da 0x14fc2df89391806 0x152c01f8c511a5e) (w 0x8400a8b4d09f6 0x8403f80050006 0x1cec17d4015800a 0x385a03fc2c10d7a)) (q (w 0xbc41a68f291732 0x1ac10a81c500fe 0x300c40e812f00aa 0x13ec69b867702ee) (w 0x2ea4042822d0c56 0x1984510822b0356 0x2d342a180bf03ae 0x206440d80030042)))) (q (q (q (w 0x840028015017e 0x77c08440059046 0x5635b85bd1bae 0x306487087791735) (w 0x8a433481db1266 0x16dc2f4406b8686 0x1c2c16986550df6 0x402403589ad0456)) (q (w 0xc01084fb12a6 0x1ac31f892680d7 0x16dc2dc88a90686 0x845a688ad1b56) (w 0x48470984070746 0x2d5a035c00309f6 0x9546a4807f9e26 0xbd41ab83b70766))) (q (q (w 0x266c40e40af82e2 0x289c05787fb1c12 0x384c6c9816d080e 0x4841d1800309f6) (w 0x3004002882300d6 0x8410c80050006 0x6c45cd406b800a 0xb34601839905de)) (q (w 0x140358123062e 0x58c1df40058006 0x1ac2a1814c80d7 0x1c4c28f8a851ba2) (w 0x160018021000a 0x867118c4b0e85 0x22ac4408c3910e5 0x27438586550042)))))) (q (q (q (q (q (w 0x1400184fb0d9e 0x1c84068406b80ba 0x219c457888510ee 0x3bb440740af9026) (w 0x841bd88ab10e6 0x2bc367809d00d6 0x1402e800309f6 0x227c367802080d7)) (q (w 0x38a010c8a310be 0x312c4ed409d81a6 0x22b445788851c46 0x1ac04e881310ce) (w 0x17400184fb0042 0x101c6034021800a 0x2764ed806f00d7 0x13ec43288591002))) (q (q (w 0x3a3c18887d8815f 0x201475882ab096e 0x2c60f48811101e 0x14711815f1039) (w 0x2e404e88808173 0x2e6002800309f6 0x3cc7168f1318f9 0x734711806f03fe)) (q (w 0x439405c88ab1106 0x2bc16181e90162 0x208c1d380050006 0x8602e8021017a) (w 0x17640c82e7104d 0x1400180210a96 0x13ec04e80848043 0x2ea440e80050006)))) (q (q (q (w 0x208c41480210006 0x1ae03589da8043 0x101c0bb8a4f0a8d 0x27625b89db193e) (w 0x2be4ed84071c25 0x2ba048c0910005 0x84048881d09f6 0x300441480050006)) (q (w 0x245a010c0210006 0x8441140918f2a 0x2be00180810043 0x206c058c5c50009) (w 0x2e407588588173 0x20640e78826817b 0x2f456d8715000a 0x2be01080af010a))) (q (q (w 0x152c5d4805d0009 0x7b202ec003015e 0x23fc35e805104f2 0x2c45278e131882) (w 0xcc417a84fb0ff6 0xc02e8a27000a 0x1441d181f080a3 0xc02e8a270662)) (q (w 0x384a028c81d000a 0x1b546118227001a 0x199c5ee8689149a 0x14438a83930e12) (w 0x174001802109f6 0x209437f881a801b 0x1a1c1a689de80a3 0x10dc5e88029067e))))) (q (q (q (q (w 0x293436a8f3f19f2 0x14438a8c230726 0x3a1400783f51056 0x2e2c01f8d2f0a7e) (w 0x13ec02e800d0a96 0xc0108b4d000a 0xc4455400d9046 0x101c1ea89e110ca)) (q (w 0xc2a68e39153a 0x20ac36787fb000a 0x2e940024021801a 0x8605c80208053) (w 0xc600180471055 0x21d425b89ff193d 0x8401880478162 0x204002800309f6))) (q (q (w 0x2e92010c81d0006 0x27443a8031819a 0x289c17a84fb0ff6 0xc04080050006) (w 0x220c08b888080a3 0x1b3c60e82bd019a 0x1444428869100a 0x140018021144e)) (q (w 0xd2400c4021801a 0x84002852b0786 0xafc4154021801a 0x13ec010854b0a7e) (w 0x13ec02340218006 0x21440e80050006 0x1aa023c00d0786 0x14037800309f6)))) (q (q (q (w 0x11e40e80471052 0xdac014817116dd 0x21405c8c230562 0xa640e8047001a) (w 0x112c16885bf009d 0x14fc49c80b31806 0x152c5d48c511a5e 0x3436d802909f6)) (q (w 0x3641180210006 0x34bc43384691001 0x12a010c54909f6 0x84467837b1eba) (w 0xc0068a8501e2 0x66c0fa80908043 0x142437f8c771962 0x7a43dd84070236))) (q (q (w 0x8440c88cf1416 0x340018a8501e2 0x32e42354021800a 0x1c5c1df8a2d1f26) (w 0x2064467837b0042 0x2a1407885490a3e 0x1478a8003001a 0xc0068a8501e2)) (q (w 0x63c887800e8043 0x22fc40787f5155e 0x3c4221806d1032 0x270c24c849f150a) (w 0x349c203837907aa 0x148c2ba8d2508d6 0x1eec69780211806 0x3400184fb0a92))))))) (q (q (q (q (q (q (w 0x3428f881d000a 0x340018f310006 0x361ab881a800b 0x1762010c1e311fd) (w 0xd6c7f64029868e 0xd4c1ad876c808f 0x3cc8468b748097 0x3c0898540809f)) (q (w 0x1760498ef680a3 0x2c0a035c17f1565 0xb0c8474081802e 0x2461ad808581f6) (w 0x70a04ec31b047d 0x191c16a831b0406 0xa62de8028815f 0x230c23c86b91889))) (q (q (w 0x78c1d18db50bfe 0x29e05680a68163 0x86a051c0a3018d 0x286481882ad0d1e) (w 0xb4c35e8807200e 0x78c1d1830d05aa 0x43418f88ff03b6 0x2e65ed82ca8167)) (q (w 0x2dea05ecaff029d 0xfd40438c2f148a 0x21e26e85591d42 0x16ba05fc793085d) (w 0x1f8c86140c38e2e 0x155c18f818520ca 0x34e083892e81a3 0xc7c08680210935)))) (q (q (q (w 0x30433390408043 0x35e6ff800e81ab 0x3662c6858f1901 0x38cc17f803d122d) (w 0x1db43cc8729168a 0x740028ee0807b 0x1441040e39056 0x206404888bc81cb)) (q (w 0x269c0bb80e301ca 0x1b8c31388248123 0x27418d81d5069a 0x5c400289ff0746) (w 0x38c25b8439104e 0x24641489a70122 0x20aa04ec9011159 0x13c01e40eb9dc2))) (q (q (w 0x3a3c19182c3117a 0x217201ec4b719ce 0x208201ec03d01ee 0x3c4c01e82f501ee) (w 0x38c3e08ba502ee 0x244002801d0a12 0x2eb47c7401d9052 0xb0c7898ddd0eda)) (q (w 0x15c0938be2807b 0x11142c688490ba2 0x13e20684b71b7a 0x20a2048c58f0fa1) (w 0x140718821009e 0x14075401d803a 0x7600e8822809f 0x3be20484a917dd))))) (q (q (q (q (w 0x1a1200ec01d0ff5 0x3c4c6ee862d1ffe 0x5ec01a813d1d2e 0xb0c191820f0ea2) (w 0x2df44364035896e 0x3de435889081e7 0x20aa079c0f31135 0x444439441018716)) (q (w 0x3cd451b41078ec6 0x1d443b68fa702fe 0x28dc12c879e8213 0x41c3b68fa70212) (w 0x3aac7a8812b01ea 0x1e12023cba5008e 0x198c41341078e2e 0x740728ed11032))) (q (q (w 0x218c01488608213 0x209c0148824821f 0x65453586df0c4a 0x3416f82e30d5e) (w 0x189c0ca810e801b 0xd5c80982e30c4a 0x3fd416f410f90ae 0x38c084800c8227)) (q (w 0x1bc7898046801b 0x39400e8595001a 0xe5c4a2400d81c6 0x1c5c072800d0bc2) (w 0x271440d400d803a 0x20a4071800d003b 0x23ac44d400d8ff6 0x38e002885c808f)))) (q (q (q (w 0x11e0808005008d 0x224a080c00510d9 0x2c440c4109800a 0x209c2a186611da2) (w 0x394295800d0872 0x4560ce85d48163 0x10e440d8ce91049 0x5d47898115001a)) (q (w 0x209c411806f174a 0x2c433b80e50a56 0x215a08ac00d008e 0x209c3308f65020e) (w 0x2c40068eab022a 0x11e02389c501ca 0x245a058c36510cd 0x1d6c391879b00b6))) (q (q (w 0xe40a9405b8eaa 0x1ad471885ed1522 0x10340d382e10d66 0x3ebc11a8e768073) (w 0x38a407d8915117a 0x54c2f641159e26 0xb841ad86b31c62 0x194221801705c6)) (q (w 0x6789840d0002 0x1961ad8ebb0225 0x1094000805b0072 0x13b42068f13022a) (w 0x39433b801b1c52 0x3baa000c047001a 0xdd201cc1971b42 0x1c040cf857b0376)))))) (q (q (q (q (q (w 0x19dc3ed8bc501ee 0x1d4c13f806a80b7 0x1f347758f130b16 0x16c62988bb18e2) (w 0xe423784ed0cee 0x16c4e2801a80b7 0xe42cb86e91c96 0x11bc4588ef3174a)) (q (w 0x10345f7848d0e8a 0x34023800101ca 0x8d448a40018ff6 0x1954556400d917a) (w 0x12bc7d984408037 0x3e4c06a81388073 0x1c4c7228607098e 0x16e48e8128808f))) (q (q (w 0x2252035c00501e5 0x434411540d5800a 0x156c18d80af107e 0x14446411383c6) (w 0x13b40cf80f6822b 0x1a3443d40f381e6 0x45e284800281ef 0x44c05781af222d)) (q (w 0x3b4440e88191036 0xc00080e5104e 0x1fe12a807e815f 0x3b440bb8d491b5a) (w 0x39405783571c2e 0x1c403f40af822a 0x5dc6d68e171a92 0x185401e407186ae)))) (q (q (q (w 0x3ec50581d10586 0x36e4297859a807b 0x337c00982e10d66 0x4a4097805b0ece) (w 0x1c740a8405b8f4a 0x163427986c90ad2 0xc6c15a872480ff 0xd3440c881b0fc2)) (q (w 0x16c0ba817113be 0x45405780e5007a 0x163c246859c807b 0x38947da82e080b7) (w 0x118a009c05f0026 0x4c66f8e7d096a 0x167c2c6852f1a46 0x4bc789805b0b36))) (q (q (w 0x4e09480f501f2 0x16e40e803f1049 0x32202fc1a30ec9 0x39f403a82c718da) (w 0x14bc296812b00be 0x1ec202fc4150b1a 0x2f1c25f807f0e8e 0x348c02f8599172a)) (q (w 0xa5a02fc0651e26 0x16c2dc805f18fe 0x4c0ba88290006 0x408a803d00ca) (w 0x2bc03880af01ca 0x62c2d74013822a 0x30a02dc717007b 0x208c40e881b1bf6))))) (q (q (q (q (w 0x4e00980010006 0x17e413824b1051 0x4e08a89c50025 0x324a032c51f1041) (w 0xef401f8afd0ca6 0x1bdc060846a80e3 0x1d63898fc30746 0x2be51286af1451)) (q (w 0x206a060c9c50229 0x16e060800300b6 0x3e60ca86250bb9 0x206c3f081930185) (w 0x402d881c8227 0xd5c019889c80b7 0xf1c0bb80268067 0x1bfc019803f1142))) (q (q (w 0x4c08a86db074e 0x3c0a013c05b01ca 0xd3440d88231706 0x20a402d80132252) (w 0x20a401f8825004e 0x9e0018001103a 0x377a019c9df0229 0x3d9c1708729024e)) (q (w 0x65423680112202 0x16f488b8985037e 0x3d441f988270c12 0x1b7403f8eb88023) (w 0x1acc0e482230e92 0x1fe05d80af0d5e 0x1ca459b8fa703fd 0x4667a8812b01ea)))) (q (q (q (w 0x46e2318b471ec1 0x1ccc0aa84f50191 0x49c7c1811b0e96 0x4394170811903f2) (w 0x3d4400880bb00fe 0x3dbc05786770db6 0xcc0428353104a 0xc3e080af1046)) (q (w 0x4c01380e500b6 0x440e80c1022a 0x13b434540018ff6 0x4e2c48d0a8023) (w 0x2013c71f0f59 0x131c00940338306 0x16e18f823e8027 0x203fc19f03a5))) (q (q (w 0x235405f408581a2 0x21442b81910ce6 0x4092890d0aae 0x16240b8823a810b) (w 0x194c23584d31a72 0x150c41b87130cc2 0x2be00080030aae 0x4057802110c9)) (q (w 0xc0c12588228043 0x208c001819f0042 0x1134430402181ca 0xa057c52b0162) (w 0x2ba05fc00101a2 0x67c01080bf03a6 0x8607288230006 0x2164118003010a))))))))) (q (q (q (q (q (q (q (q (w 0x922057c08d10ed 0x8404280af0322 0x44118003033e 0x4c02c402181ca) (w 0x2192009c3470e26 0x16c1d380b1021e 0x8401188230026 0x74c00080e50a56)) (q (w 0x2009c0e5033e 0x61400040598fee 0x21646a805880b7 0x4c02d881b1252) (w 0x4411877d0aae 0x4e41380030042 0x44ba010c6730109 0x78c02dc001063e))) (q (q (w 0x1fc07240859032 0x83c02b407f810a 0x409284b7006a 0x4e00983230026) (w 0xf4a01ac07f1035 0x207202bc2b70e2a 0x60c02b88290026 0x1fc07288bd069a)) (q (w 0xd4494804f0bc2 0x3c448f40138002 0x24a416180011af2 0x156445e835b1036) (w 0x4c4158001012a 0x4e03f80e5033e 0x4c01a84611031 0x40201ac52b0002)))) (q (q (q (w 0x4c01a80e30056 0x2f2009c07f0002 0xae2ac81830132 0x4c0014035812a) (w 0x39a448782628027 0xb0c0e8825b1c5a 0x14e0cf805280af 0x1c4c2ab818514d1)) (q (w 0x216009882680ff 0xad442183370881 0xf341e48bdb0e2a 0xb0c1a6804b1af2) (w 0xcc0008929074e 0x15c00688bd072e 0x3640e8085081a 0x8ac19183331305))) (q (q (w 0x3f414e82a9178a 0xd346bc83c9079a 0x449483a70586 0x60c02b8a7f117a) (w 0x12e20683970002 0xad45e28e790461 0xe9c1a683c9079a 0x60c1cb804b117a)) (q (w 0x67c042800d110a 0x3600080531252 0x208c0c885570041 0x40298929001a) (w 0x24a4015400d81ca 0x4006809500a6 0x34c02c400d9042 0x16a010c0012186))))) (q (q (q (q (w 0x2ca015ca7b038a 0x201c16a81af125e 0x418f810d1206 0xae0cf802b1152) (w 0x2212025c0d11045 0x7404e80b10056 0x760cf800d0026 0x44bc481816507e1)) (q (w 0x215c092890d021a 0xae000801d001a 0xda2006c00d1031 0x12b4816405386ae) (w 0x33bc029858f0b3a 0xc7c2ac802102e2 0x74015804b0002 0x766d98001001a))) (q (q (w 0x8600e81310001 0x932015c10d0001 0x6b410d861b07fe 0xac40390f30552) (w 0xe4c57f892f001e 0x24a400981111082 0x7400680210002 0x400e8929006a)) (q (w 0x3600282e501ca 0x138a009c0231049 0x259c5ad857b1abe 0x30c47a8027072e) (w 0x234027401d8e2e 0x9e894800c8043 0x2072010c0211031 0x2094000802b8046)))) (q (q (q (w 0x14c201ac00d1b3e 0x7a41618d7901fa 0x353a025c8bd001a 0x1b40bd8c2516d6) (w 0x1c8c12a874d03fe 0x39444c9819b0e66 0x49402581c70b86 0x341618b930002)) (q (w 0xd61d380e5006a 0x42ab81910039 0x13c01080351046 0x13a00ec0031032) (w 0x1c148214021938a 0x12e403683d5088a 0xd6072800d2152 0x14cc358858f1651))) (q (q (w 0x20e477a8f050b9a 0x394006819d0c4e 0x22c007404b896e 0xc7406f90c31b16) (w 0x7440e81830ab2 0x14e010881b0002 0x3441680351051 0xaec38a8168806b)) (q (w 0x206c00e80011052 0x33942fa8c9680af 0x1243858961132e 0x43cc35e86c305a6) (w 0xe4c0868add1206 0xd43f080570cee 0x14c019801d063a 0x206c0008823001a)))))) (q (q (q (q (q (w 0x1c5453b400d8042 0x9c025834d1052 0x14c019800d104a 0x208c075881b063a) (w 0x8400e80050002 0x341fe881a801b 0x207c00e80010042 0x274a000c0e509da)) (q (w 0x1f2c028400da05a 0x13ec2a6802301ce 0x5200ec001071e 0x4506877d1622) (w 0x18246048fcc802b 0x42de83f30aaa 0x48c60188168043 0x2112013c001062e))) (q (q (w 0xc5c16681b30a72 0x2072019c00108a2 0x3e433f4035807e 0x96432c85b703f6) (w 0xdda024cb570392 0x12e000834319a6 0x1f4108804d0295 0xddc1ff823d001e)) (q (w 0xbbc29e8a95059e 0x13dc2ab82f31bca 0x6cc02786db01ce 0x43f6404d8002) (w 0x15546e28fcc80a3 0x41f9853912d2 0x15e00083c280a7 0xd1c01482750bb5)))) (q (q (q (w 0x40d9804f0db6 0xb3c025882880b3 0x2a6c17986db1b36 0x1c27b80e70366) (w 0x3e5202dc001009e 0x173c01c844500c2 0x12dc20680bb1992 0xac02d8ba3104e)) (q (w 0xd3441085090b82 0x16400e804d1046 0x1c6cd82cf0096 0x2a6c179804f0db6) (w 0x427b80e70366 0x1dbc2708038803b 0xdfc32e87cf0fae 0x2ab42c7858d0a4a))) (q (q (w 0x12e0e6913b081a 0x211c35186250db9 0x198424c8c450d8e 0x39147cf8a0d0272) (w 0x4026c6071bae 0x8c17a804b104e 0x19dc02780e50a56 0xe41fc86dc80b7)) (q (w 0x1aac32e87cf0ede 0x16342928b89121e 0x44ec2068aad0b1e 0x21ca01cc001039a) (w 0x19dc02d8039009a 0x14ac011800705ea 0xe6000804f01ca 0x1e9c0338ff30171))))) (q (q (q (q (w 0x1367408b2f0f56 0x1347ac8d211f29 0x339c7f1804d8c5a 0x20a414884b71746) (w 0xac01c85090b82 0xe6027801d01ca 0x16e00080071035 0x28bc37340398072)) (q (w 0x26147a4814680c3 0x2e2445f85b701e2 0x1784206856b030a 0x3c40e3870280cf) (w 0x3c741da8a1302fa 0x208c0c282911e46 0x1b41bd806080db 0x132405684a3080e))) (q (q (w 0x28843f08823030a 0x209c3368829105a 0x11ac01186db00ce 0x239c07385571a56) (w 0x208c015807f009e 0x400e80e50072 0x284c536830080c3 0x73400d84a280cf)) (q (w 0x6e2958873086a 0x1bf474482d119ed 0x3f0488a8167001e 0x19b451080ad01ce) (w 0x13ac54a40858002 0x3c446a853507fe 0x19b42518407010a 0x16cc0568bcb0036)))) (q (q (q (w 0x20b43f4818f0992 0xac03f806110ea 0x155c4738d2b08d6 0x39c07280391046) (w 0x400e8023000e 0x38417740078ff6 0xd4414401b85a2 0x1efc4878090803b)) (q (w 0x1034714861f1182 0x3e0c43a801510e6 0x38d2011c62901f6 0xd0c15b821b00aa) (w 0x20a400083210366 0x1c072801d0046 0x541a5889e8047 0x8c450803f10fa))) (q (q (w 0x206a00ac0e5000e 0x5d446240238c52 0x207429c828b0fc2 0x8c00081b30642) (w 0x10345f185d08047 0x206c3f080ab104e 0x3e0c31480231a76 0x1c07280fb009e)) (q (w 0x564118001002a 0x8e01a80531105 0x1654011834b00bd 0x8e00a800701ca) (w 0x19547c0807904b9 0x83402c8625090e 0x6242de83470052 0x41b436d87e1104e))))))) (q (q (q (q (q (q (w 0x6cc40e834b01f6 0x394027867700a6 0x392a015c0010b2a 0x2f8c34b84f30cae) (w 0x230430f8a910f7e 0xc843f44039881a 0x79410a804300f2 0x15bc53982270482)) (q (w 0x11fc7c083d50ca2 0xd1c01480590652 0x6cc02786db0b7a 0x209a014c0010cee) (w 0xac40e80290072 0x8c02980e501f6 0x1c02780150b2a 0x6e000801a802b))) (q (q (w 0x394471384931fc9 0x3ec3d0872909ea 0xd407688288047 0xa64628177009e) (w 0x292015cef3104d 0x11c00086070cc2 0x23140bb852b0056 0x3b441480290872)) (q (w 0x13c07288c502ee 0x2072014c015000e 0x408474140218042 0x33a438a88811dd2) (w 0x14ac414803f10d2 0x33a440d402b81f6 0x10e441388290a56 0x54014802b1de6)))) (q (q (q (w 0x562015c00701ca 0x3a0c32c813b0512 0x15ba01ac0fb039a 0x1ec24183d718aa) (w 0x182460485d7130a 0x16f440e87e107e6 0x14248a18035104e 0x39401480150db6)) (q (w 0xac33b804f000e 0x8c3a840358002 0x2314095806302fe 0x3ec0e68a7f1bfa) (w 0x209c01088228047 0x19dc02786db0046 0x1c0728029006a 0x39475580150056))) (q (q (w 0x1a7a003c007002a 0x206200ac0010e2e 0x6e457d4021800e 0x378c74c896b0632) (w 0x843fd8001059a 0x1b6c2ab87308047 0x99c77f40298002 0x78418b8213016e)) (q (w 0x9c410402b8002 0x1a64133830a804f 0x209c2068a410fc2 0x40f08317059a) (w 0xcc40e80271052 0xac1a1800b03c2 0xc5c369801b001e 0x40d98451059a))))) (q (q (q (q (w 0xae0008030804f 0x209c1a883f30091 0xa445ae8233103a 0x2c0668ab7003a) (w 0x76000804f004e 0x3da43698a152031 0x4166881b062a 0x840118007003a)) (q (w 0x20a4308881a800f 0x1bc4138e0f0002 0x9c07280070056 0x401180210016) (w 0x2e940b88fd48017 0x4411881b1052 0x1f8418a8014803b 0x441688231036))) (q (q (w 0x1c015800b003a 0x1e0118021004e 0xbaa005c001036d 0x4177401d8002) (w 0x8e00083148043 0x3a2013c00105e5 0x4168402b8002 0xce00081a48063)) (q (w 0x248a01ac0010599 0x447b40398002 0x10e00089d4807f 0x2b02023c0010731) (w 0x44fc40498002 0x166000898680a7 0x2bda030c0011569 0x400c40798002)))) (q (q (q (w 0x1ee0008b268033 0x1cd2042c0011ae1 0x452c408b8002 0x2460008910811b) (w 0x2ec204ac0011fa9 0x460a40998002 0x2be0008936814b 0x300a058c0011429)) (q (w 0x46f140b38002 0x2e60008ac8816f 0x239a05dc0011d39 0x418c40bd8002) (w 0x3060008a74817f 0x26a061c00101cd 0x427b409b8002 0x34600083208193))) (q (q (w 0x332069c0010361 0x401640cd8002 0x37e0008316805b 0x168a070c0010355) (w 0x43ce40e78002 0x3e600085f681d3 0x184207ec0010a51 0x4099410f8002)) (q (w 0x37600080dc8223 0x1cc208cc0010d29 0x4202411b8002 0x600080aa823b) (w 0x3a028c0d100a1 0x1c00140ab8062 0x2bc03d800e800f 0xac069802080f7)))))) (q (q (q (q (q (w 0x4860038824823f 0x3c01580d3004d 0x67c43b4027815e 0x2be02981c08057) (w 0x2182069c6c31855 0x1c438880d01fa 0x48e05987c281fb 0x6142ab80c30209)) (q (w 0x3ce079882a820b 0x3c0298a3b0115 0x49e08f80270166 0x8202dc05b0ff5) (w 0x412057c007015e 0x1d5401941058192 0x47401340338e5a 0x4760028808804f))) (q (q (w 0x32405280e901a5 0x11bc58140a5800e 0x166c6788f3c81a7 0x3e1c14d845f096a) (w 0x12cc88d40e98b72 0x4ae00b8b030066 0x42e2074c17901d1 0x129c25b8c8101b2)) (q (w 0x16e463480e90b9e 0x1564074800c81b3 0x1fec40e80c90072 0x1fea006c4ed01b2) (w 0x4540068823020a 0x206409080e50006 0xcc1ac86e2801b 0x20a2019c6271eea)))) (q (q (q (w 0x5c019403980e2 0x189c5d582f71bea 0xe440e40338b72 0x18a41a588230066) (w 0xc00688190db6 0x360728121022a 0x2cc0078079143d 0x30c08680468067)) (q (w 0x3400180df0ff6 0x7844e4830e8073 0x16fc1d3811f0066 0x33406f80350bc2) (w 0xc0038039001a 0x38406d8042801b 0xc3c185804112a6 0xd408f803303c2))) (q (q (w 0x2884115403381be 0x150c064808f0232 0xc409340398cc2 0x22403e88d5001e) (w 0x23441440318192 0x209c41280310072 0x67c415800d074e 0xc06180c901ca)) (q (w 0x2b52018c7fb000e 0xe740c4805d109e 0x5cc3f0809309b6 0x156c31488230aaa) (w 0x3440c8003104e 0x85a01cc03101ca 0x12c47aa40438a86 0xeac34284911b92))))) (q (q (q (q (w 0x189c46286e3075e 0x3ac40e882500be 0x1400686291046 0xc407280390006) (w 0xa006c819000e 0xc600385bf0066 0x8406d80410165 0xc4a980e1003a)) (q (w 0xc40f1830f0616 0x3406f8035074e 0x3c02080da801b 0x37c01a801b003a) (w 0x368c04082f6803b 0x206a018c6271d86 0xe5c07c4039801a 0x10615b87150222))) (q (q (w 0x4aa023c8290072 0x1dfc17b816b0d96 0x16e46fa8da30062 0x4a2018c62718a6) (w 0x209c00087e102ea 0x48440c80fb0062 0x3940cf882b00ae 0x602380030072)) (q (w 0x10c07f80c10fe9 0x34ec41480d10e2a 0xe402d881901f6 0xc600680051042) (w 0x19f412b873f0131 0x20ac41286271886 0x12dc00680e5033e 0x1c00080030062)))) (q (q (q (w 0x21bc03888688003 0x44148041001a 0xc0028821033e 0x3fc02188728063) (w 0x41400688571006 0x208443788750e26 0x208a020c00d000a 0xc4020882900a2)) (q (w 0x208a018c0010006 0xf440e40418002 0xc01c80410e2e 0x31a41f089808073) (w 0x368c714877f1316 0x35e201ec6270b72 0x2fc45d583410d66 0x12a41b940418c4e))) (q (q (w 0x10c1ec8f548087 0xf402083e10442 0x32c052403d81f6 0x200a021c0c30aae) (w 0xac3138043007a 0x21bc436885710e2 0x140008003001a 0x1c01880390872)) (q (w 0x1cfc1428098807b 0x208c00a87e1154e 0x484068800d0c4e 0x1401c803d01e6) (w 0x60188001001a 0xc3c4a980e10039 0xd408f81e30616 0x2c4013400d81be)))))))) (q (q (q (q (q (w 0x37c00685bf0066 0x45c00380030002 0x67c5a688988003 0x562006c82b000a) (w 0x40e683011e8a 0x23540858086802b 0x1b6c01d87e112de 0x42ac80c30a56)) (q (w 0x208c40e88291036 0x343fd80e50006 0x12440c80570006 0x1454414400d8ff6) (w 0x1fc441401d801a 0x3e4a006c00d003a 0x343fd401d8b4a 0x18a400c400d8006))) (q (q (w 0x52013c0070002 0x3a0c2f18825082e 0x183441381cd20ae 0x1c000801901f6) (w 0xc65ea8000802b 0x1a9c41386551d05 0x5426e82bb042e 0x1c548a180fb0fc2)) (q (w 0x1c00080191036 0x208c40c800d004e 0x17bc3b840159052 0x166c3d7872f0a5e) (w 0x2adc7f7812f00c6 0x400c80f502ee 0x36cc00c4027800e 0xce0038001001a)))) (q (q (q (w 0x2804235846d1ac1 0x2acc330841f0f6e 0x1f841d18027104e 0x3400c81770062) (w 0xcc09480070002 0x206c00a800d02ee 0x208c41480150172 0x33c0324015903a)) (q (w 0x3438985af02e2 0x5403a8829002a 0x36001881d1052 0x20c03b801b001d) (w 0x2ac05740158286 0x40a1808300ee 0x30ac02289568037 0x822013c00701ae))) (q (q (w 0x3147088e6f0d22 0x30c63080a90902 0x31a018c4d70cc2 0x55c29382a70902) (w 0xc400784ff0116 0x135c06188d5028a 0xa9c0ab808a8063 0x121463080c7001e)) (q (w 0x280423584d70062 0x28a007c8d50cc2 0x59a018c2b309ae 0x33342b6808b1696) (w 0x23e4018840308d6 0x1c46a80c3001e 0x119426580a6801f 0x54013400f801e))))) (q (q (q (q (w 0x5633080c3001e 0xbe1fd80a1005d 0x7ac04f869b0c05 0x258468588f9054e) (w 0x11ac36a8a011442 0x400486610862 0x2b451086d08063 0x20c01780310996)) (q (w 0x5633080c3002a 0x30c007801b004d 0x1a44301400f8cc2 0x290c06381eb135a) (w 0x1984218803109ae 0x319400088f90012 0x3c00f80250016 0xec3f0902d002a))) (q (q (w 0x1402587fb104e 0x3940cf882b0872 0x2064000800d1046 0x2402487fa8013) (w 0x494135812e8013 0x24006800100de 0x2062005c05b0013 0x2084000800f9d56)) (q (w 0x56006800b000a 0x4037810f1035 0x3400480150016 0x1fea004c8290006) (w 0x2e004800300fe 0x1c2435c837b00cd 0x3bcc41386611a16 0x2064000871301f6)))) (q (q (w 0x24005800d01ca 0x191466881fe802b 0x40241ba8fa3038a 0x35ec1d18fc31b1a) (w 0x3c421c80350e26 0x403780cd025a 0x340058f65000e 0x21ca00dc009002a)) (w 0x1c438802b084a 0x3f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,40),(1,212),(2,215),(3,229),(4,1835120),(5,16174153752),(6,917576),(7,819702965836521497),(8,83571205922840),(9,117111478493284),(10,16174727280),(12,1026874047126118425),(13,16174153793),(14,8523409193479899168929),(15,4665481629329191573532990199218201),(16,101167016476820),(17,12953526455),(20,69521536622041683056369705),(22,990910679572996249),(26,1499315),(27,47832446869511),(29,37782510923156366763040785),(31,139103322210477),(32,37783101282018770123415574),(38,93546427860018178652298060600445748391404292930895913),(39,1745020),(41,101167016550548),(44,16980091054),(45,524312),(48,1153060605512843447),(53,8322203712),(54,161644366335531496941156584667959561628239491244425232),(57,653661659850430338636724617220),(61,959370087072415878),(66,564565947324812473158914457748),(72,6789226061425646501911),(74,1085491218207924384),(75,279805582297411218033504231448),(77,995409879811727505),(78,126458199507046),(87,828760197904236585),(88,12953510023),(89,14295408774),(90,4169319985165457760281),(91,117110270623897),(93,1013427027905683609),(94,123709756711065),(95,12416639129),(97,14295441557),(102,12281454625),(105,27203930359167995238457348),(106,15301640278),(110,101167351931027),(113,12214517814),(114,86),(115,117110606323865),(117,14363041916),(118,309519165517915893056600875033),(119,4169356017261548478489),(121,14362312768),(123,1139528366891368520),(126,475406758186863549527181565976),(128,12885606464),(129,563009331210412070),(131,15973753025),(132,15033172054),(137,1013427027636125712),(138,124),(141,76170813110890174182793257),(142,10201251864),(144,100),(145,1139534415078695046),(154,2988701341749629755430),(155,4169401057655331823641),(172,2361430964706048524310),(207,16980287575),(254,6752071343057886617641),(261,65288783404191010264350866),(281,55312968442330208312623145),(296,2535581005433112604693168501653545),(303,391843406902665221),(379,59380540940324),(382,574473699359210129510244614277),(463,1040432681274720431),(547,563005483926495240),(584,62129655373872),(655,123709488275657),(696,1080992019110461481),(755,8560262142083443753095),(909,851271047671849061),(926,3350793),(968,59380405968901),(979,222657145061452),(983,8389140539),(1005,123153624596567),(1124,67624126308374),(1126,563012083211083824),(1141,2072790),(1193,12819292332),(1202,139103322153148),(1205,100615582834820),(1207,7969898747490334834833),(1213,279807093639166696103831240745),(1247,8855464086055177527368),(1251,4095636594410358423596),(1261,4169401049959085973529),(1291,68727664943205),(1295,1126024165952250003),(1363,508966136420106257),(1371,562985690569449504),(1375,56631627399206),(1384,139103322169557),(1394,4612194985665198825513),(1396,68727060865084),(1402,633901773527669425848832401556),(1409,27203930345656096844718084),(1437,15053106176229601189969),(1451,283758665985802284),(1454,508942496047636512),(1468,123709823779009),(1478,53332421566544),(1489,508960090314432585),(1490,40134926139417),(1569,563012082606932016),(1577,8389492827),(1635,8302007727800624390277),(1651,563012081197359145),(1680,62128917241935),(1688,1080994217999245484),(1739,139104060448981),(1745,508963389520404559),(1753,14295203927),(1762,123709689569481),(1818,47832447000584),(1834,1648378493358686247),(1877,391853303446970393),(1878,3800484190580187258921),(1881,463901001410486280),(1889,563012082741321796),(1916,110511187443849),(1970,132506655137975),(1978,68726725025851),(1982,88512363937800),(1985,53332421566486),(1992,274853519207739438184538759212),(2087,508942495712141344),(2147,77380587633869427754893521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x8c04a80911ef9 0x3d9400f4025824a 0x1bc0028821004a 0x54001800105ea) (w 0x24006800b0036 0x331c4a9801c8013 0x14c057802d0416 0x2dc05f80dd0052)) (q (w 0x401a80c30aae 0x2600488288017 0x3c41ac8f911191 0x25bc5748ae5142e) (w 0x1ebc69087e1104a 0x1c00080c30ab2 0x20ac04b803b0ff6 0x360008823033e))) (q (q (w 0x7fc01b879100e5 0x1f5432f8e55209e 0x12cc59d87a70e7a 0x310c5728c530922) (w 0x25c006887f137e 0x67c41582910cee 0x1c000882301ca 0x62006c0091032)) (q (w 0x560008007026e 0x5408480ed0fb5 0x4dc07140158002 0x56000801510be) (w 0x156404282fd12d5 0x47477c80c3017e 0x1b3c0cf80f7143e 0x15c42df8005006a)))) (q (q (q (w 0x400380090cee 0x314c00b80d28037 0x189c76182f71886 0x39c406811d1b46) (w 0x6c41583b7069a 0x33400482910bc2 0x16200bc001000e 0x47405f80e7073e)) (q (w 0xd4415809d033e 0x9844e3401b800a 0xd4433f801d8922 0x2d7455b83b50c4e) (w 0xe9c00b801b01fa 0x33417a80090522 0x2006c001001a 0x3400140178236))) (q (q (w 0x431c69885e6801b 0x365c09186cf007e 0x1c2aa870f0afa 0x101c55f80128037) (w 0x734759805508b2 0x19dc2f085710522 0x405e8dc50aaa 0x4e3fd8819000e)) (q (w 0x6c00980170ff5 0x17842b8881d0aaa 0x400680090cee 0x30c08e4013800e) (w 0x1c387819f15ea 0x271c0e38102802f 0x20641ac83511f22 0x484574862715ca))))) (q (q (q (q (w 0x2f405d846b0916 0x5c41587fb0002 0x2b9200dc6770aaa 0x8cc4068627003a) (w 0x7f41a6835101ce 0x20ac00d80cd076e 0xa4433b8555002e 0x4009800d0012)) (q (w 0x36001881d000e 0x400380190211 0x7f4128889c8027 0xed419a82f5026e) (w 0x4c0668b5d0522 0x5402780070002 0x5e00680158012 0x23aa00cc51f01d5))) (q (q (w 0x64442801b95a2 0x3b440c4019802e 0x242ca80e5003b 0x5c00c800d0002) (w 0x9844668824801b 0xed41db833516ae 0x40038291156e 0x33417a80090032)) (q (w 0x352006c003001a 0xa446218017800e 0x660008823096e 0x310c342804d10c1) (w 0x12dc1488b8d19ce 0x1c000800d0012 0x24411804f0032 0x310c07e4019801a)))) (q (q (q (w 0x2425b8291074e 0x6417a8001001a 0xc00a804f1046 0x6600d882a802b) (w 0x271c03681c70269 0x155c57483591f22 0x3dd455385950186 0x189c248868515ca)) (q (w 0x1fec0008ead0522 0x39409088190032 0xc00a800d0012 0x2d44e38ae48033) (w 0x6640e681c71eea 0xa44071820103fe 0x5c000862700de 0x165400e401b822a))) (q (q (w 0x6408a801b0002 0x6600a800d0012 0x18405f80111011 0x20ac3878ad112ca) (w 0x4400587fa8023 0x2e00c8003002a 0x2c0668ba50001 0x16c005c00d0032)) (q (w 0x4c6d98002801b 0x2c40d4011801a 0x97c2598b02802b 0x243138c430922) (w 0x7dc71a40198002 0x64144828102b2 0x3ec7c1800b0082 0x6600680010012)))))) (q (q (q (w 0x6e00080691c69 0x3400980191045 0x6640c80110242 0x2cc03d871b0041) (w 0x5401a80230162 0x7600480158242 0x6600c80110006 0x40068eab10c1)) (q (w 0x111c4bd4007800e 0x276c20680070c4e 0x3bc0378ba3096e 0x1e0008009001a) (w 0x440038e3510bd 0x3400c801300de 0x5400140078002 0x1e0048011000e))) (q (q (w 0xc0058db300d5 0x1fbc04d8b788023 0x9ec14984a5079e 0xe5c32a88cd0cfa) (w 0x62c0028717020e 0x2408080170c4e 0x400880070016 0x207400d8112800b)) (q (w 0x1c001800b1032 0x340078005001a 0x3ca000c001000a 0x2c000852b003a) (w 0xc2848003000a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h10 h14 h15 h28 h44 h46 h52 h58 h59 h60 h63 h64 h78 h79 h111 h122 h123 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u127 := (R (R (R Z3960 u14 14) u63 63) u78 78)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3924,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R Z1760 u97 97),(R Z2644 u123 123)⟩,⟨⟨Z177,Z4107,Z177,Z177⟩,Z1189,(R u101 Z1938 101),(R (R Z2882 u52 52) u184 184)⟩,⟨(R Z534 u15 15),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u121 Z2102 121),(R u127 Z3252 127)⟩,⟨(R u79 Z808 79),(R Z1575 u63 63),Z2372,Z3601⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3951 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1050 21),Z1798,(R Z2698 u124 124)⟩,⟨⟨Z286,Z4137,Z286,Z286⟩,Z1215,(R u101 Z2000 101),Z2907⟩,⟨(R u79 Z557 79),Z1431,(R Z2164 u122 122),(R Z3316 u124 124)⟩,⟨Z901,(R u127 Z1597 127),Z2473,Z3645⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4032,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1106 85),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2793⟩,⟨Z402,Z1235,Z2042,(R u121 Z2943 121)⟩,⟨Z610,(R u85 Z1481 85),(R (R Z2219 u111 111) u123 123),Z3424⟩,⟨(R Z932 u81 81),Z1646,Z2541,Z3756⟩⟩,⟨⟨⟨Z154,Z4057,Z154,Z154⟩,(R u21 Z1144 21),(R u37 Z1879 37),(R u127 Z2837 127)⟩,⟨Z495,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2058,(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u79 Z755 79),(R Z1525 u14 14),(R Z2274 u124 124),Z3500⟩,⟨Z970,Z1728,Z2594,(R (R Z3896 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3930,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1020,Z1770,Z2676⟩,⟨⟨Z181,Z4115,Z181,Z181⟩,Z1195,Z1957,Z2887⟩,⟨Z542,Z1384,Z2117,(R u127 (R (R Z3262 u111 111) u123 123) 127)⟩,⟨(R u79 Z812 79),(R (R Z1579 u15 15) u63 63),(R Z2380 u78 78),Z3606⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3957 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1066 85),Z1808,Z2765⟩,⟨⟨(R u79 Z331 79),Z4146,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1219,Z2017,Z2911⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),(R Z1442 u124 124),(R Z2169 u122 122),Z3321⟩,⟨(R Z908 u17 17),Z1608,Z2480,Z3663⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4039,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1110 85),Z1845,Z2797⟩,⟨(R (R Z429 u10 10) u137 137),(R u57 Z1248 57),Z2046,(R u57 Z3111 57)⟩,⟨Z614,(R u85 Z1493 85),Z2250,Z3446⟩,⟨Z943,Z1653,Z2560,Z3814⟩⟩,⟨⟨⟨Z158,Z4067,Z158,Z158⟩,(R u85 Z1158 85),(R u101 Z1895 101),(R u127 Z2841 127)⟩,⟨Z505,Z1331,Z2063,Z3193⟩,⟨(R (R u79 Z773 79) u111 111),Z1533,(R (R Z2299 u46 46) u173 173),Z3517⟩,⟨Z982,(R Z1735 u33 33),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3903⟩⟩⟩,⟨⟨⟨⟨Z35,Z3936,Z35,Z35⟩,Z1036,Z1775,Z2683⟩,⟨⟨Z185,Z4122,Z185,Z185⟩,Z1200,(R u37 Z1961 37),Z2892⟩,⟨Z546,(R Z1392 u123 123),(R (R (R (R (R Z2143 u10 10) u44 44) u46 46) u58 58) u170 170),(R u127 Z3294 127)⟩,⟨Z822,(R u79 Z1585 79),(R (R Z2406 u15 15) u63 63),Z3612⟩⟩,⟨⟨⟨Z88,Z4019,Z88,Z88⟩,(R u21 Z1078 21),(R Z1813 u97 97),Z2770⟩,⟨(R u79 Z344 79),Z1223,Z2023,(R u57 Z2926 57)⟩,⟨Z592,(R Z1446 u124 124),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3326⟩,⟨Z923,(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2485 u111 111),Z3690⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4043,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,Z1865,(R Z2803 u117 117)⟩,⟨(R u65 Z441 65),(R u121 Z1271 121),Z2050,(R u121 Z3137 121)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1504,Z2256,Z3471⟩,⟨Z954,Z1657,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3821⟩⟩,⟨⟨⟨Z162,Z4071,Z162,Z162⟩,(R u85 Z1168 85),(R u37 Z1908 37),Z2851⟩,⟨Z512,(R Z1339 u122 122),(R u57 Z2074 57),(R Z3205 u122 122)⟩,⟨Z777,Z1544,(R u101 Z2322 101),Z3524⟩,⟨Z989,Z1751,Z2623,Z3909⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u130 130),(R (R Z3945 u14 14) u78 78),(R (R Z61 u10 10) u130 130),(R (R Z61 u10 10) u130 130)⟩,Z1040,(R Z1788 u33 33),Z2692⟩,⟨⟨Z190,Z4129,Z190,Z190⟩,Z1205,(R u101 Z1985 101),Z2901⟩,⟨(R u79 Z551 79),Z1423,Z2152,Z3304⟩,⟨Z896,(R u79 Z1591 79),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3635⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4025,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1085 21),Z1818,(R Z2778 u53 53)⟩,⟨Z370,Z1227,Z2029,(R u121 Z2939 121)⟩,⟨Z603,(R u21 Z1456 21),Z2198,Z3352⟩,⟨Z927,Z1634,(R u57 Z2490 57),Z3697⟩⟩,⟨⟨⟨Z149,Z4053,Z149,Z149⟩,(R u21 Z1140 21),Z1869,Z2813⟩,⟨(R u65 Z450 65),(R Z1282 u81 81),Z2054,(R u121 Z3150 121)⟩,⟨(R u79 Z657 79),Z1515,Z2264,Z3491⟩,⟨(R Z962 u17 17),Z1724,(R Z2589 u122 122),Z3854⟩⟩,⟨⟨⟨Z173,Z4103,Z173,Z173⟩,Z1180,(R u101 Z1934 101),Z2869⟩,⟨Z521,Z1358,(R Z2086 u33 33),(R Z3210 u122 122)⟩,⟨Z797,(R Z1552 u78 78),Z2361,Z3547⟩,⟨Z1001,Z1755,Z2632,Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3925,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1016,(R Z1761 u97 97),(R Z2645 u123 123)⟩,⟨⟨Z178,Z4110,Z178,Z178⟩,Z1191,(R u101 Z1939 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R Z538 u15 15),Z1372,(R u121 Z2106 121),(R u127 (R (R Z3258 u111 111) u123 123) 127)⟩,⟨(R u79 Z809 79),(R (R Z1576 u15 15) u63 63),(R Z2377 u78 78),Z3602⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3952 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1799,(R Z2699 u124 124)⟩,⟨⟨Z289,Z4139,Z289,Z289⟩,Z1216,(R Z2009 u111 111),Z2908⟩,⟨Z558,Z1432,(R Z2166 u122 122),Z3317⟩,⟨Z903,(R u127 (R u79 Z1598 79) 127),Z2475,Z3649⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4034,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1107 85),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2794⟩,⟨Z403,(R u57 Z1239 57),Z2043,(R u121 Z2944 121)⟩,⟨Z611,(R u85 Z1482 85),(R Z2220 u123 123),Z3427⟩,⟨(R Z934 u81 81),Z1647,Z2547,Z3765⟩⟩,⟨⟨⟨Z155,Z4058,Z155,Z155⟩,(R Z1154 u151 151),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2838⟩,⟨Z499,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2060,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u79 Z756 79),(R Z1526 u14 14),(R Z2275 u124 124),Z3501⟩,⟨Z971,Z1729,Z2606,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3931,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1027,Z1771,Z2677⟩,⟨⟨Z182,Z4116,Z182,Z182⟩,Z1196,Z1958,Z2888⟩,⟨(R u79 Z543 79),(R Z1389 u123 123),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩,⟨(R u79 Z813 79),Z1580,(R Z2381 u78 78),Z3608⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3959 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1809,Z2766⟩,⟨⟨(R u79 Z334 79),Z4150,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1220,Z2019,(R u57 Z2923 57)⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R Z1443 u124 124),Z2170,Z3322⟩,⟨Z920,Z1609,(R Z2482 u111 111),Z3665⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4040,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1111 85),Z1846,Z2798⟩,⟨(R u65 Z434 65),(R u57 Z1251 57),Z2047,(R u57 Z3112 57)⟩,⟨Z615,Z1496,Z2251,Z3449⟩,⟨Z944,Z1654,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3816⟩⟩,⟨⟨⟨Z159,Z4068,Z159,Z159⟩,(R u85 Z1159 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2842⟩,⟨(R Z506 u78 78),(R Z1336 u122 122),Z2064,Z3199⟩,⟨(R (R u79 Z774 79) u111 111),Z1537,(R u101 Z2310 101),Z3519⟩,⟨(R Z983 u81 81),(R Z1737 u33 33),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3938,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1037,Z1782,Z2685⟩,⟨⟨Z186,Z4124,Z186,Z186⟩,Z1201,(R u37 Z1969 37),Z2893⟩,⟨Z547,(R Z1393 u123 123),Z2144,(R u127 Z3298 127)⟩,⟨Z823,(R u127 Z1586 127),(R (R Z2408 u15 15) u63 63),Z3613⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4022,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1080 21),(R Z1814 u97 97),Z2771⟩,⟨(R u79 Z346 79),Z1224,Z2025,(R u57 Z2927 57)⟩,⟨Z597,Z1447,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3327⟩,⟨Z924,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2486 u111 111),Z3692⟩⟩,⟨⟨⟨Z139,Z4046,Z139,Z139⟩,(R u21 Z1130 21),Z1866,(R Z2804 u117 117)⟩,⟨(R u65 Z446 65),(R u121 Z1274 121),Z2051,(R u121 Z3138 121)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1507,Z2258,Z3475⟩,⟨Z956,Z1658,Z2574,Z3823⟩⟩,⟨⟨⟨Z163,Z4072,Z163,Z163⟩,(R u85 Z1169 85),(R u37 Z1911 37),(R u127 Z2852 127)⟩,⟨Z515,(R Z1340 u122 122),(R u57 Z2076 57),(R Z3206 u122 122)⟩,⟨Z794,(R Z1547 u78 78),(R Z2325 u111 111),Z3525⟩,⟨Z990,Z1752,Z2626,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z3946 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1041,(R Z1791 u33 33),(R Z2694 u124 124)⟩,⟨⟨Z191,Z4131,Z191,Z191⟩,Z1206,(R u101 Z1987 101),Z2902⟩,⟨Z554,Z1425,Z2154,Z3305⟩,⟨Z897,(R u127 Z1592 127),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3639⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4026,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1103 85),Z1822,Z2790⟩,⟨Z399,Z1228,Z2030,(R u121 Z2940 121)⟩,⟨Z604,(R u21 Z1462 21),Z2205,Z3353⟩,⟨Z928,Z1636,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3750⟩⟩,⟨⟨⟨Z150,Z4054,Z150,Z150⟩,(R u21 Z1141 21),Z1870,Z2816⟩,⟨Z455,Z1288,Z2055,Z3158⟩,⟨(R u79 Z660 79),Z1518,Z2267,Z3495⟩,⟨Z967,Z1725,(R Z2591 u122 122),Z3866⟩⟩,⟨⟨⟨Z174,Z4104,Z174,Z174⟩,Z1182,(R u101 Z1935 101),Z2875⟩,⟨Z522,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u121 Z2093 121),(R u127 Z3239 127)⟩,⟨(R (R Z798 u14 14) u15 15),Z1553,Z2366,Z3550⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1756,Z2639,(R (R Z3918 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3928,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1017,(R Z1762 u97 97),(R Z2646 u123 123)⟩,⟨⟨Z179,Z4112,Z179,Z179⟩,Z1192,(R u101 Z1940 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u79 Z539 79),Z1373,(R u121 Z2109 121),(R u127 (R Z3259 u123 123) 127)⟩,⟨(R u79 Z810 79),(R (R Z1577 u15 15) u63 63),(R Z2378 u78 78),Z3603⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3953 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1060 85),Z1800,Z2753⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z4141,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,Z1217,Z2011,Z2909⟩,⟨Z565,Z1434,(R Z2167 u122 122),Z3318⟩,⟨(R Z904 u17 17),(R u127 (R u79 Z1599 79) 127),Z2477,Z3651⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4035,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1108 85),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2795⟩,⟨Z404,(R u57 Z1242 57),Z2044,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z612,(R u85 Z1487 85),(R (R Z2221 u111 111) u123 123),Z3428⟩,⟨Z936,Z1648,Z2548,Z3810⟩⟩,⟨⟨⟨Z156,Z4061,Z156,Z156⟩,(R u85 Z1156 85),(R u101 Z1889 101),Z2839⟩,⟨Z500,Z1325,Z2061,Z3187⟩,⟨(R u79 Z771 79),Z1527,(R u37 Z2287 37),Z3505⟩,⟨Z972,Z1732,Z2610,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3932,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1028,Z1773,Z2679⟩,⟨⟨Z183,Z4117,Z183,Z183⟩,Z1197,(R u37 Z1959 37),Z2889⟩,⟨(R u79 Z544 79),(R Z1390 u123 123),(R (R (R (R (R Z2140 u10 10) u44 44) u46 46) u58 58) u170 170),(R u127 Z3292 127)⟩,⟨Z820,(R u127 Z1583 127),Z2383,Z3610⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4017,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1076,Z1811,Z2767⟩,⟨⟨(R u79 Z335 79),Z4152,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1221,Z2020,(R u57 Z2924 57)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1444 u124 124),Z2181,Z3323⟩,⟨Z921,Z1614,(R Z2483 u111 111),Z3668⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4041,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1112 85),Z1853,(R Z2801 u117 117)⟩,⟨(R u65 Z437 65),(R u121 Z1265 121),Z2048,(R u57 Z3124 57)⟩,⟨Z616,Z1500,Z2253,Z3469⟩,⟨Z945,Z1655,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3817⟩⟩,⟨⟨⟨Z160,Z4069,Z160,Z160⟩,(R u85 Z1166 85),Z1905,(R u127 Z2849 127)⟩,⟨(R Z507 u78 78),(R Z1337 u122 122),(R u57 Z2067 57),Z3200⟩,⟨(R (R u79 Z775 79) u111 111),Z1539,(R u101 Z2311 101),Z3521⟩,⟨(R Z985 u81 81),Z1749,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z3943 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1038,Z1785,Z2686⟩,⟨⟨Z187,Z4125,Z187,Z187⟩,Z1202,(R u37 Z1970 37),Z2899⟩,⟨Z548,Z1421,Z2147,(R u127 Z3299 127)⟩,⟨Z883,(R u127 Z1588 127),Z2435,Z3632⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4023,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1081 21),(R Z1815 u97 97),(R Z2776 u53 53)⟩,⟨(R Z349 u69 69),Z1225,Z2026,(R u57 Z2928 57)⟩,⟨Z600,(R u21 Z1449 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3328⟩,⟨Z925,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2487,Z3694⟩⟩,⟨⟨⟨Z141,Z4048,Z141,Z141⟩,(R u21 Z1131 21),Z1867,Z2806⟩,⟨(R u65 Z447 65),(R u121 Z1277 121),Z2052,(R u127 (R u121 Z3143 121) 127)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1511,Z2260,Z3488⟩,⟨(R Z957 u17 17),Z1712,Z2586,Z3824⟩⟩,⟨⟨⟨Z164,Z4075,Z164,Z164⟩,(R u85 Z1170 85),(R u101 Z1932 101),(R Z2855 u117 117)⟩,⟨Z516,Z1341,(R u57 Z2080 57),(R Z3207 u122 122)⟩,⟨Z795,(R Z1549 u78 78),Z2356,Z3545⟩,⟨Z992,Z1753,Z2627,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z3949 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1044 21),Z1796,(R Z2695 u124 124)⟩,⟨⟨(R (R Z271 u5 5) u14 14),Z4133,(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,Z1213,(R u101 Z1996 101),Z2903⟩,⟨(R u79 Z555 79),Z1426,Z2156,Z3306⟩,⟨Z898,(R u127 (R u79 Z1595 79) 127),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3641⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4027,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1104 85),Z1825,Z2791⟩,⟨Z400,Z1230,Z2031,(R u121 Z2941 121)⟩,⟨Z606,(R Z1470 u157 157),Z2211,Z3359⟩,⟨Z929,Z1641,(R u121 Z2516 121),Z3752⟩⟩,⟨⟨⟨Z151,Z4055,Z151,Z151⟩,(R u21 Z1142 21),(R u37 Z1873 37),(R (R Z2830 u53 53) u63 63)⟩,⟨Z488,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2056,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R (R Z669 u69 69) u78 78),(R Z1521 u14 14),(R Z2270 u124 124),Z3496⟩,⟨Z968,Z1726,(R Z2592 u122 122),Z3868⟩⟩,⟨⟨⟨Z175,Z4105,Z175,Z175⟩,Z1187,(R u101 Z1936 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z528,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u121 Z2096 121),(R u127 Z3241 127)⟩,⟨(R (R Z799 u14 14) u15 15),Z1554,Z2367,Z3598⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1757,(R Z2641 u123 123),Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3929,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1018,Z1765,Z2674⟩,⟨⟨Z180,Z4114,Z180,Z180⟩,Z1193,(R u101 Z1941 101),Z2886⟩,⟨Z541,Z1381,(R Z2112 u97 97),(R u127 (R (R Z3260 u111 111) u123 123) 127)⟩,⟨(R u79 Z811 79),(R (R Z1578 u15 15) u63 63),(R Z2379 u78 78),Z3604⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3954 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1062 85),Z1801,Z2764⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4144,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1218,Z2016,Z2910⟩,⟨Z570,Z1437,(R Z2168 u122 122),Z3319⟩,⟨(R Z906 u17 17),Z1606,Z2478,Z3661⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4038,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1109 85),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2796⟩,⟨Z405,(R u57 Z1245 57),Z2045,Z3105⟩,⟨Z613,(R u85 Z1490 85),(R (R Z2222 u111 111) u123 123),Z3443⟩,⟨Z941,Z1651,Z2551,Z3811⟩⟩,⟨⟨⟨Z157,Z4063,Z157,Z157⟩,(R u85 Z1157 85),(R u101 Z1891 101),(R u127 Z2840 127)⟩,⟨Z501,Z1328,Z2062,Z3192⟩,⟨(R (R u79 Z772 79) u111 111),Z1530,(R u37 Z2290 37),Z3506⟩,⟨Z980,(R Z1734 u33 33),Z2613,Z3902⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3933,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1031,Z1774,Z2680⟩,⟨⟨Z184,Z4120,Z184,Z184⟩,Z1199,(R u37 Z1960 37),Z2890⟩,⟨(R u79 Z545 79),(R Z1391 u123 123),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u127 Z3293 127)⟩,⟨Z821,Z1584,Z2387,Z3611⟩⟩,⟨⟨⟨Z87,Z4018,Z87,Z87⟩,(R u21 Z1077 21),(R Z1812 u97 97),Z2768⟩,⟨⟨(R u79 Z343 79),Z4163,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1222,Z2022,(R u57 Z2925 57)⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R Z1445 u124 124),Z2188,Z3325⟩,⟨Z922,Z1620,(R Z2484 u111 111),Z3670⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4042,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1128,Z1859,(R Z2802 u117 117)⟩,⟨(R u65 Z440 65),(R u121 Z1268 121),Z2049,(R u127 (R u121 Z3132 121) 127)⟩,⟨Z617,Z1501,Z2254,Z3470⟩,⟨Z946,Z1656,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3820⟩⟩,⟨⟨⟨Z161,Z4070,Z161,Z161⟩,(R u85 Z1167 85),(R u37 Z1906 37),(R u127 Z2850 127)⟩,⟨(R Z510 u78 78),(R Z1338 u122 122),(R u57 Z2070 57),Z3204⟩,⟨(R (R u79 Z776 79) u111 111),Z1541,(R u101 Z2320 101),Z3522⟩,⟨(R Z988 u81 81),Z1750,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z3944 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1039,(R Z1787 u33 33),Z2689⟩,⟨⟨Z188,Z4126,Z188,Z188⟩,Z1203,(R u37 Z1972 37),Z2900⟩,⟨(R u79 Z550 79),Z1422,Z2150,(R u127 Z3300 127)⟩,⟨Z894,(R u127 (R u79 Z1589 79) 127),Z2444,Z3633⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4024,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1083 21),(R Z1817 u97 97),(R Z2777 u53 53)⟩,⟨Z353,Z1226,Z2028,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z602,(R u21 Z1452 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3351⟩,⟨Z926,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2488,Z3696⟩⟩,⟨⟨⟨Z148,Z4050,Z148,Z148⟩,(R u21 Z1133 21),Z1868,Z2812⟩,⟨(R u65 Z449 65),(R u121 Z1280 121),Z2053,(R u127 (R u121 Z3144 121) 127)⟩,⟨(R u79 Z656 79),Z1513,Z2262,Z3489⟩,⟨(R Z959 u17 17),Z1723,(R Z2588 u122 122),Z3825⟩⟩,⟨⟨⟨Z172,Z4077,Z172,Z172⟩,(R u85 Z1171 85),(R u101 Z1933 101),Z2859⟩,⟨Z520,Z1353,(R u57 Z2083 57),(R Z3209 u122 122)⟩,⟨Z796,(R Z1550 u78 78),Z2358,Z3546⟩,⟨Z995,Z1754,Z2630,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z3950 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1046 21),Z1797,(R Z2697 u124 124)⟩,⟨⟨Z285,Z4134,Z285,Z285⟩,Z1214,(R u101 Z1997 101),Z2906⟩,⟨(R u79 Z556 79),Z1428,Z2161,Z3310⟩,⟨Z899,(R u79 Z1596 79),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3644⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4030,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1105 85),Z1831,Z2792⟩,⟨Z401,Z1231,Z2034,(R u121 Z2942 121)⟩,⟨Z609,(R u85 Z1475 85),(R (R Z2217 u111 111) u123 123),Z3373⟩,⟨(R Z930 u81 81),Z1642,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3755⟩⟩,⟨⟨⟨Z152,Z4056,Z152,Z152⟩,(R u21 Z1143 21),(R u37 Z1875 37),(R (R Z2832 u53 53) u63 63)⟩,⟨Z489,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2057,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z751 79),(R Z1524 u14 14),(R Z2273 u124 124),Z3498⟩,⟨Z969,Z1727,(R Z2593 u122 122),Z3895⟩⟩,⟨⟨⟨Z176,Z4106,Z176,Z176⟩,Z1188,(R u101 Z1937 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z532,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u121 Z2100 121),(R u127 Z3246 127)⟩,⟨(R (R Z801 u14 14) u15 15),Z1558,Z2369,Z3599⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1758,(R Z2642 u123 123),Z3923⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
