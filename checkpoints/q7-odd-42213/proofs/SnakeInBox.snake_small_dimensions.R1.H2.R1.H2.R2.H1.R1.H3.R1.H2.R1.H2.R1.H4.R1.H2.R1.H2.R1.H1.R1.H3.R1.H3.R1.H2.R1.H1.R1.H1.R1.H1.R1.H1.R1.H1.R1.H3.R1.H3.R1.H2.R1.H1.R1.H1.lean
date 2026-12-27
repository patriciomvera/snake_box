import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s2608124 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1376296) (lf 57349) (lf 57349)) (lf 483375) (lf 7449862223) (lf 1080995317645164718)) (node (node (lf 110510650499205) (lf 131956428636256) (lf 110510650499205) (lf 110510650499205)) (lf 3557187603) (lf 121510330785989) (lf 139105067180221)) (node (lf 1237015) (lf 103916399665309) (lf 123709890928845) (lf 3293467)) (node (lf 53328528744465) (lf 127007486189767) (lf 61029808136231) (lf 3318163))) (node (node (node (lf 10000375941) (lf 117659019165736) (lf 10000375941) (lf 10000375941)) (lf 12684992677) (lf 53331750395977) (lf 141303419363537)) (node (lf 918828891648401540) (lf 12685058227) (lf 122060220809414) (lf 69826371108926)) (node (lf 118209782161559) (lf 8523341879) (lf 53332690001999) (lf 3162411)) (node (lf 11611218085) (lf 57729796874311) (lf 66527500754985) (lf 3285391))) (node (node (node (lf 11208302727) (lf 139650057355316) (lf 11208302727) (lf 11208302727)) (lf 16040468655) (lf 132505178595473) (lf 679987)) (node (lf 1204243) (lf 34088551759894) (lf 16846151899) (lf 141304358904033)) (node (lf 1270064574820999186) (lf 393248) (lf 1144037465621479630) (lf 3326271)) (node (lf 10846928735012546469894) (lf 647245) (lf 139104396091597) (lf 123154966773776))) (node (node (node (lf 40133852209157) (lf 138551887888456) (lf 40133852209157) (lf 40133852209157)) (lf 3288670225) (lf 5704933395) (lf 8523833403)) (node (lf 117108257235091) (lf 16711491737) (lf 53332555702301) (lf 3293443)) (node (lf 103914654638221) (lf 14295801989) (lf 1153045214564843680) (lf 3260747)) (node (lf 26940786647049) (lf 14832771277) (lf 69826438291503) (lf 131951596797976)))) (node (node (node (node (lf 1204357) (lf 1736788) (lf 1204357) (lf 1204357)) (lf 1532079) (lf 14966989007) (lf 62129856946257)) (node (node (lf 110511187435657) (lf 131956831289446) (lf 110511187435657) (lf 110511187435657)) (lf 12282405043) (lf 117112082825364) (lf 139104127525053)) (node (lf 47830433718279) (lf 139100905971885) (lf 123709890863261) (lf 3326241)) (node (lf 88521223381137) (lf 127007083520135) (lf 495453140528185382) (lf 3309923))) (node (node (node (lf 13221666949) (lf 136350717116456) (lf 13221666949) (lf 13221666949)) (lf 15906218125) (lf 62128917192777) (lf 132507057660081)) (node (lf 113261375774854) (lf 12685058213) (lf 999917328870719638) (lf 141304358887615)) (node (lf 963853893275631750) (lf 11732696719070832541742) (lf 69825364418639) (lf 3309867)) (node (lf 11611185285) (lf 468418346611163204) (lf 62129453998121) (lf 3162491))) (node (node (node (lf 13355835527) (lf 123157516910646) (lf 13355835527) (lf 13355835527)) (lf 12819226767) (lf 132506252353741) (lf 2056371)) (node (lf 369322658980085779) (lf 12282290327) (lf 9224371956933029675162) (lf 141303956250849)) (node (lf 102265051635858) (lf 46734143692805) (lf 53332689952801) (lf 3227973)) (node (lf 127005875314855) (lf 1695949) (lf 16980484269) (lf 138548129792016))) (node (node (node (lf 40134926016521) (lf 126458065109076) (lf 40134926016521) (lf 40134926016521)) (lf 91882494582086001678942224) (lf 14698586323) (lf 16980598971)) (node (lf 86321931657349) (lf 136351522816152) (lf 68725718556701) (lf 3178761)) (node (lf 8117288054694580748428) (lf 56630151028807) (lf 1892579) (lf 3211601)) (node (lf 468400752277372936) (lf 13758931085) (lf 13503584176538181550126) (lf 1277980)))) (node (node (node (node (lf 872488965) (lf 1966192) (lf 872488965) (lf 872488965)) (lf 7315267629) (lf 13893165199) (lf 62129722499121)) (node (node (lf 7379454317793297612932) (lf 138554572243056) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12282388627) (lf 47834326425623) (lf 1139548160517701820)) (node (lf 10256632912558071889926) (lf 1135011022429913260) (lf 139103053717661) (lf 3309861)) (node (lf 123156108116120) (lf 127008023044231) (lf 130857387704486) (lf 3178861))) (node (node (node (lf 1543577607) (lf 109963242962996) (lf 1543577607) (lf 1543577607)) (lf 4228259887) (lf 101553310987325458780586000) (lf 9445818464107209818288)) (node (lf 114910844559501) (lf 846776247694688404) (lf 8255152219) (lf 1153061709118423230)) (node (lf 2147688470) (lf 139650796044470) (lf 123710025195735) (lf 3244337)) (node (lf 30239724216359) (lf 114912455614661) (lf 68727060930637) (lf 85771570872336))) (node (node (node (lf 7305658333200028598407) (lf 138550679928886) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719401) (lf 132505178546321) (lf 137454121795762)) (node (lf 14161191059) (lf 12282405017) (lf 53332555816989) (lf 1157563659344281824)) (node (lf 50579682598938) (lf 117111747322053) (lf 53332622835744) (lf 3162439)) (node (lf 127005875298439) (lf 1679437) (lf 1957999) (lf 92369177608216))) (node (node (node (lf 79791760605864921497911300) (lf 139652204838996) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 97318390276241) (lf 14698569875) (lf 1144052860663316666)) (node (lf 117108257235077) (lf 12819341499) (lf 105181121531399715726917660) (lf 3211543)) (node (lf 1318945) (lf 56629748359175) (lf 15168209060) (lf 3244381)) (node (lf 11879653543) (lf 8707854109071898083468) (lf 140203907735759) (lf 109961632350236)))) (node (node (node (node (lf 9463472261) (lf 98967321215016) (lf 9463472261) (lf 9463472261)) (lf 11879686309) (lf 1712209) (lf 508967238012370992)) (node (node (lf 95118293082253) (lf 139654889193596) (lf 95118293082253) (lf 95118293082253)) (lf 3557179428) (lf 47834259308566) (lf 69826438225983)) (node (lf 100615582834835) (lf 1564735) (lf 9298154428528259072156) (lf 3227943)) (node (lf 29140078338053) (lf 1646665) (lf 66528037642343) (lf 3309933))) (node (node (node (lf 4764917767) (lf 126455917625396) (lf 4764917767) (lf 4764917767)) (lf 7449600047) (lf 132505178595529) (lf 1007699)) (node (lf 7674638247921714299016) (lf 34638307581975) (lf 14832853203) (lf 141304359002353)) (node (lf 10805780631) (lf 4161142816) (lf 140202833862863) (lf 3162431)) (node (lf 56628540153895) (lf 936859236700815496) (lf 1639378441399271468) (lf 100065222246416))) (node (node (node (lf 40133852209159) (lf 123158724870216) (lf 40133852209159) (lf 40133852209159)) (lf 3288703017) (lf 8855446076609906966672) (lf 8523849851)) (node (lf 12013756563) (lf 16711606425) (lf 53332555767885) (lf 3219847)) (node (lf 103914654638235) (lf 117111478853765) (lf 1153045214564942032) (lf 3342663)) (node (lf 1384489) (lf 6241755205) (lf 69826572574799) (lf 116558433779736))) (node (node (node (lf 92919001325703) (lf 136353804124246) (lf 92919001325703) (lf 92919001325703)) (lf 1080961229026328744) (lf 50583239802948) (lf 8389607516)) (node (lf 117110136348821) (lf 16845889723) (lf 123709890977949) (lf 3326231)) (node (lf 2214830097) (lf 12027664488512367419398) (lf 61029942616135) (lf 3211615)) (node (lf 11342749833) (lf 7449747535) (lf 140203773452463) (lf 126454307012636))))) (node (node (node (node (node (lf 155653) (lf 1474612) (lf 155653) (lf 155653)) (lf 163831125229612) (lf 7449731087) (lf 1144046262788145326)) (node (node (lf 92919001325701) (lf 136354475212896) (lf 92919001325701) (lf 92919001325701)) (lf 3959873587) (lf 117112149942421) (lf 141304224653533)) (node (lf 30238247673875) (lf 139100906021045) (lf 139103322218709) (lf 3326235)) (node (lf 6509830169) (lf 113812943986823) (lf 495453140528414790) (lf 3162467))) (node (node (node (lf 11074117765) (lf 123156577386536) (lf 11074117765) (lf 11074117765)) (lf 11611185293) (lf 62127843418185) (lf 132507191877809)) (node (lf 918828892453707908) (lf 12148170917) (lf 122060220809366) (lf 141304358985967)) (node (lf 118209782145171) (lf 8523341871) (lf 69825498701911) (lf 3195179)) (node (lf 12148088997) (lf 44535120453641) (lf 57731273269289) (lf 3309935))) (node (node (node (lf 13355786375) (lf 109963377180726) (lf 13355786375) (lf 13355786375)) (lf 12819226791) (lf 123709085556937) (lf 67076786634802)) (node (lf 1812127763) (lf 12282388647) (lf 14967070875) (lf 141304224751857)) (node (lf 1270064576834273307) (lf 1613893) (lf 1843297) (lf 3350935)) (node (lf 10847144907794660253702) (lf 745549) (lf 139104396091565) (lf 126453501706256))) (node (node (node (lf 40134925950981) (lf 139651399532616) (lf 40134925950981) (lf 40134925950981)) (lf 7583703081) (lf 6107619411) (lf 13946306041455445753914)) (node (lf 99516339626131) (lf 100067639099544) (lf 68725987057693) (lf 3318163)) (node (lf 121506840682637) (lf 954875284611965060) (lf 1153045214430625952) (lf 3293515)) (node (lf 216195324652584968) (lf 15906513101) (lf 69826438094895) (lf 136349643374616)))) (node (node (node (node (lf 1204359) (lf 1753174) (lf 1204359) (lf 1204359)) (lf 12483674284) (lf 16040730831) (lf 62129856946225)) (node (node (lf 110512261177481) (lf 138553901154406) (lf 110512261177481) (lf 110512261177481)) (lf 12550840499) (lf 990909030104334484) (lf 1153060609606910172)) (node (lf 47832447000599) (lf 139100905971869) (lf 139103322218653) (lf 3178789)) (node (lf 123705863938201) (lf 127008023109831) (lf 127008828350631) (lf 3342691))) (node (node (node (lf 13221798021) (lf 138549740404776) (lf 13221798021) (lf 13221798021)) (lf 8707709976289488437388) (lf 53331750363153) (lf 1153054011731837136)) (node (lf 1187857) (lf 12685058197) (lf 1794139) (lf 140204578824383)) (node (lf 1253401) (lf 140200551866551) (lf 12913153249393756520526) (lf 3326251)) (node (lf 12148056197) (lf 468414498119122952) (lf 66527500509225) (lf 3187075))) (node (node (node (lf 11208417415) (lf 126456051843126) (lf 11208417415) (lf 11208417415)) (lf 16040583343) (lf 123709085556881) (lf 1859795)) (node (lf 10134659219) (lf 105015642742935) (lf 1810525) (lf 1157564759124410608)) (node (lf 119859250946194) (lf 46734412128261) (lf 53332555735073) (lf 3260741)) (node (lf 127004935774343) (lf 1794253) (lf 15906480301) (lf 139647641436176))) (node (node (node (lf 40134926082057) (lf 131955623329876) (lf 40134926082057) (lf 40134926082057)) (lf 97318524493969) (lf 14295916691) (lf 17114816731)) (node (lf 99516339658901) (lf 4228341811) (lf 68725718491165) (lf 3211529)) (node (lf 8117414157133615939724) (lf 43435608825863) (lf 15906414757) (lf 3293521)) (node (lf 468400752277356552) (lf 15906611405) (lf 140203907735783) (lf 92369446043676)))) (node (node (node (node (lf 2483101701) (lf 2031736) (lf 2483101701) (lf 2483101701)) (lf 3020201997) (lf 16040845519) (lf 508967238281003088)) (node (node (lf 1155085) (lf 139654083887216) (lf 1155085) (lf 1155085)) (lf 12550824083) (lf 52232641372183) (lf 1153060608667254972)) (node (lf 10256777027746147745798) (lf 1135011022429913244) (lf 139103053652125) (lf 3326245)) (node (lf 1351717) (lf 963883583378350214) (lf 127008761233574) (lf 3195245))) (node (node (node (lf 2617319431) (lf 116560312827956) (lf 2617319431) (lf 2617319431)) (lf 7449485359) (lf 101553901283135817486237712) (lf 1153054011731607728)) (node (lf 97317584773257) (lf 1499191) (lf 6376087635) (lf 1153061708313116862)) (node (lf 1677901832) (lf 139650796044462) (lf 140202833862875) (lf 3326257)) (node (lf 25841275035655) (lf 114912455614601) (lf 68727060930605) (lf 1179664))) (node (node (node (lf 1122313) (lf 139650191573046) (lf 1122313) (lf 1122313)) (lf 62125695688745) (lf 132506252353681) (lf 2039929)) (node (lf 10403111059) (lf 16711606453) (lf 68725718605909) (lf 3162371)) (node (lf 50579481247756) (lf 13758963909) (lf 53332488618016) (lf 3211591)) (node (lf 819750800968704134) (lf 5436448837) (lf 69826572574823) (lf 98966247473176))) (node (node (node (lf 84122371432583) (lf 123159664394326) (lf 84122371432583) (lf 84122371432583)) (lf 132503030833321) (lf 981902380739747986) (lf 2072701)) (node (lf 117110136316053) (lf 12685107355) (lf 105181121517887267174711324) (lf 3227927)) (node (lf 18143888220177) (lf 56630687948871) (lf 129757540286628) (lf 3277149)) (node (lf 11342766217) (lf 1695823) (lf 140203907735727) (lf 116558702215196)))) (node (node (node (node (lf 10000343173) (lf 100066832859176) (lf 10000343173) (lf 10000343173)) (lf 12685025453) (lf 53331750412361) (lf 508966138500743216)) (node (lf 112710479126669) (lf 434226) (lf 51682885550102) (lf 69827176546398)) (node (lf 118207768879251) (lf 4228341815) (lf 1826911) (lf 3260711)) (node (lf 1315075283132653572) (lf 44535120453701) (lf 62129454243913) (lf 3342701))) (node (node (node (lf 4765048839) (lf 131953475846196) (lf 4765048839) (lf 4765048839)) (lf 11879702695) (lf 114912858284177) (lf 1007667)) (node (lf 7674638256168252850316) (lf 34088551858214) (lf 16846135515) (lf 141304359002337)) (node (lf 10268893321) (lf 507952) (lf 140202699612375) (lf 3211583)) (node (lf 56627600613383) (lf 110514207752328) (lf 16980517101) (lf 109960827043856))) (node (node (node (lf 40134925950983) (lf 126457259802696) (lf 40134925950983) (lf 40134925950983)) (lf 62125695672361) (lf 1728595) (lf 8389615707)) (node (lf 14161240211) (lf 12148088985) (lf 68725987057749) (lf 3227907)) (node (lf 86322065875085) (lf 13490495621) (lf 1013431976714698912) (lf 3162443)) (node (lf 26940786663461) (lf 7315497029) (lf 69826572574767) (lf 117657945423896))) (node (node (node (lf 110511187370119) (lf 138552827412566) (lf 110511187370119) (lf 110511187370119)) (lf 1466419) (lf 6174711890) (lf 8389492828)) (node (lf 117110136283269) (lf 12550824091) (lf 139103053766869) (lf 3162395)) (node (lf 53328528777233) (lf 12027736546106405347334) (lf 57731273252903) (lf 3244383)) (node (lf 792726454291169416) (lf 6375989319) (lf 131407143362735) (lf 131951865233436))))) (node (node (node (node (node (lf 141838207991812) (lf 1490998) (lf 141838207991812) (lf 141838207991812)) (lf 1433773) (lf 4058707078566841466894) (lf 1144045712428351662)) (node (node (lf 110511187370117) (lf 138553498501216) (lf 110511187370117) (lf 110511187370117)) (lf 3691405331) (lf 120960574963908) (lf 141304224653501)) (node (lf 47830433718291) (lf 139100906021021) (lf 123709890928797) (lf 3211553)) (node (lf 6509830161) (lf 127008023060679) (lf 495453140528414758) (lf 3195235))) (node (node (node (lf 13221601413) (lf 126455112319016) (lf 13221601413) (lf 13221601413)) (lf 15906218149) (lf 62128917192781) (lf 141303419347153)) (node (lf 113809185431687) (lf 12148170901) (lf 118211594469526) (lf 141304358985951)) (node (lf 118209782145159) (lf 69823216705591) (lf 69825498701903) (lf 3244331)) (node (lf 11342749829) (lf 57729796874309) (lf 66528037642313) (lf 3342703))) (node (node (node (lf 10134610055) (lf 116560447045686) (lf 10134610055) (lf 10134610055)) (lf 11745419407) (lf 132505178579145) (lf 2056419)) (node (lf 3422740499) (lf 12282388631) (lf 14698569883) (lf 141304224751841)) (node (lf 1270064576834265106) (lf 46734412161093) (lf 53332690051153) (lf 3178821)) (node (lf 10847144912193109417990) (lf 745551) (lf 132507057627309) (lf 131951059927056))) (node (node (node (lf 22541666230281) (lf 117661971955796) (lf 22541666230281) (lf 22541666230281)) (lf 62125695639569) (lf 5839151123) (lf 17114833147)) (node (lf 117108525670547) (lf 136351657132200) (lf 68725718556749) (lf 3326211)) (node (lf 121506572181645) (lf 1630279) (lf 1859683) (lf 3342667)) (node (lf 468400752277372964) (lf 14832738501) (lf 13503521126143398363182) (lf 138548666662936)))) (node (node (node (node (lf 9798992004) (lf 1835104) (lf 9798992004) (lf 9798992004)) (lf 1417261) (lf 14966972615) (lf 62129856716849)) (node (node (lf 110512261243017) (lf 139653412798566) (lf 110512261243017) (lf 110512261243017)) (lf 12148170899) (lf 120960574849172) (lf 1153060609606910140)) (node (lf 47832446984211) (lf 139100905906333) (lf 139103053717709) (lf 3195173)) (node (lf 123705863938193) (lf 118211393151111) (lf 131407143297191) (lf 3211625))) (node (node (node (lf 7231862348606289805445) (lf 139649252048936) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433647) (lf 62127843385361) (lf 1153054011731837104)) (node (lf 44532435656713) (lf 12148056213) (lf 6376104027) (lf 1153061709118554334)) (node (lf 18143619768329) (lf 140200551833775) (lf 12913288357932669026382) (lf 3178801)) (node (lf 810742502202318980) (lf 468418346611163144) (lf 13282160193960348811304) (lf 3219847))) (node (node (node (lf 13355901063) (lf 131953610063926) (lf 13355901063) (lf 13355901063)) (lf 16040452239) (lf 132506252353737) (lf 1859763)) (node (lf 10403094675) (lf 855784546461073558) (lf 53332555817045) (lf 1157564759124345056)) (node (lf 1286173) (lf 1459208065542299652) (lf 53332622934096) (lf 3293509)) (node (lf 127005875364007) (lf 1794255) (lf 139104127393965) (lf 85772107743256))) (node (node (node (lf 79790579942186610048679940) (lf 136353669906516) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 132503030849705) (lf 14698602707) (lf 17114816699)) (node (lf 117108525703317) (lf 4228341787) (lf 105181121531399715726983244) (lf 3326217)) (node (lf 8117414155484147122316) (lf 56630687899719) (lf 15839543492) (lf 3178845)) (node (lf 97318121824421) (lf 14832738445) (lf 132507192058063) (lf 98966515908636)))) (node (node (node (node (lf 4630585349) (lf 2064508) (lf 4630585349) (lf 4630585349)) (lf 7315234853) (lf 16040714383) (lf 508967238281003056)) (node (node (lf 9887797121270329483268) (lf 138555109113976) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 837769598330101906) (lf 51682885648454) (lf 2089087)) (node (lf 10256777044238889312262) (lf 1135011022429847708) (lf 8265136760400524181660) (lf 3162407)) (node (lf 29140078370853) (lf 1035941177416278150) (lf 130857387475110) (lf 3244397))) (node (node (node (lf 4764803079) (lf 117659824472116) (lf 4764803079) (lf 4764803079)) (lf 4228243495) (lf 101553901350691461298487312) (lf 1153054011597390000)) (node (lf 6493974569610265067656) (lf 34638307680279) (lf 4501428942933745877018) (lf 1148555359906676926)) (node (lf 17593863946248) (lf 139650796011694) (lf 123710025162959) (lf 3227955)) (node (lf 56628003282983) (lf 114362699792580) (lf 62129722466349) (lf 92368640737296))) (node (node (node (lf 13745036271623) (lf 116561655005256) (lf 13745036271623) (lf 13745036271623)) (lf 3288719377) (lf 8855446076609906966728) (lf 2097401)) (node (lf 12013723795) (lf 12282306713) (lf 51133398294557) (lf 3187075)) (node (lf 50579682598924) (lf 112713432342661) (lf 141302345474257) (lf 3227975)) (node (lf 1035923583082487942) (lf 6241787981) (lf 62129856897103) (lf 100065759117336))) (node (node (node (lf 92918464454791) (lf 126458199326806) (lf 92918464454791) (lf 92918464454791)) (lf 132503030833297) (lf 1744981) (lf 68727664902236)) (node (lf 99516339626117) (lf 16845873339) (lf 123709890978005) (lf 3277079)) (node (lf 2214830105) (lf 56630151012359) (lf 15839297700) (lf 3293533)) (node (lf 11879653541) (lf 5436465223) (lf 132507191861423) (lf 117658213859356)))) (node (node (node (node (lf 11074084997) (lf 109962437656616) (lf 11074084997) (lf 11074084997)) (lf 11879686285) (lf 62127843434569) (lf 141303419363565)) (node (lf 112710479093893) (lf 3557179428) (lf 122609976631495) (lf 69827176546366)) (node (lf 100615582834823) (lf 8523341883) (lf 53332690034775) (lf 3309863)) (node (lf 1315079681447600132) (lf 57729259987013) (lf 62129454243881) (lf 3211631))) (node (node (node (lf 9597689991) (lf 136351522422836) (lf 9597689991) (lf 9597689991)) (lf 12819243183) (lf 132506252353743) (lf 811091)) (node (lf 7674638256168252850312) (lf 34088551858198) (lf 14832853147) (lf 141304358969585)) (node (lf 10805780629) (lf 507936) (lf 140202699579599) (lf 3277119)) (node (lf 56628540203047) (lf 114362699792520) (lf 16175177933) (lf 116557896908816))) (node (node (node (lf 13745036271621) (lf 131954818023496) (lf 13745036271621) (lf 13745036271621)) (lf 3288702993) (lf 5839167571) (lf 8389615675)) (node (lf 7748434236364146507923) (lf 16711590057) (lf 53332555767837) (lf 3252619)) (node (lf 88521223348365) (lf 14295867589) (lf 1153045214564941984) (lf 3195211)) (node (lf 22542605918217) (lf 7315628109) (lf 62129856700463) (lf 123155503644696))) (node (node (node (lf 110512261111943) (lf 139652339056726) (lf 110512261111943) (lf 110512261111943)) (lf 3691421747) (lf 5704925252) (lf 141304224768237)) (node (lf 6641530511650192507012) (lf 16845856923) (lf 121510733455517) (lf 3244315)) (node (lf 6509830173) (lf 12027736550504854511622) (lf 61029808365639) (lf 3277151)) (node (lf 385069) (lf 7449731143) (lf 140203773255855) (lf 138548935098396))))) (node (node (node (node (node (lf 1106053) (lf 1638472) (lf 1106053) (lf 1106053)) (lf 1532077) (lf 14027448519) (lf 1974385)) (node (node (lf 110512261111941) (lf 139653010145376) (lf 110512261111941) (lf 110512261111941)) (lf 11289668611578937106450) (lf 120960574963860) (lf 141304224522429)) (node (lf 30238247673863) (lf 103915996946589) (lf 139103322218701) (lf 3293473)) (node (lf 10625756950164750401552) (lf 118210990497927) (lf 468430992672604198) (lf 3228003))) (node (node (node (lf 11074183301) (lf 131952670539816) (lf 11074183301) (lf 11074183301)) (lf 15906349229) (lf 53331750395921) (lf 141303419347121)) (node (lf 113811198713999) (lf 99517816152213) (lf 122060220711062) (lf 141304358887647)) (node (lf 819738705199775878) (lf 69823216672815) (lf 69825364451415) (lf 3260715)) (node (lf 12148121765) (lf 44535120437257) (lf 66528037642281) (lf 3252619))) (node (node (node (lf 11208351879) (lf 117659958689846) (lf 11208351879) (lf 11208351879)) (lf 16040452263) (lf 114912724066449) (lf 2056403)) (node (lf 5570224147) (lf 12819292327) (lf 16846119067) (lf 141304224686305)) (node (lf 120407060603027) (lf 42336097181701) (lf 53332690051105) (lf 3195205)) (node (lf 127005338443943) (lf 181425459019852) (lf 16980484301) (lf 136349106503696))) (node (node (node (lf 40133852274697) (lf 123159530176596) (lf 40133852274697) (lf 40133852274697)) (lf 7583703057) (lf 14430150867) (lf 16980599003)) (node (lf 117110136283283) (lf 136351657033880) (lf 51132995575837) (lf 3350935)) (node (lf 6936696433977169445004) (lf 47834058006599) (lf 23757373539) (lf 3178833)) (node (lf 468396903785332744) (lf 15906480325) (lf 13503584177088541343790) (lf 139648178307096)))) (node (node (node (node (lf 1089541) (lf 1884262) (lf 1089541) (lf 1089541)) (lf 3288703013) (lf 16040714439) (lf 62129722695729)) (node (node (lf 6198790635083801870468) (lf 136355548954736) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12550856883) (lf 1761367) (lf 1153060609606779068)) (node (lf 47832446984199) (lf 851282596235411612) (lf 121510330736797) (lf 3227941)) (node (lf 123705863905425) (lf 127007486173319) (lf 130857387704518) (lf 3228009))) (node (node (node (lf 1105927) (lf 100067638165556) (lf 1105927) (lf 1105927)) (lf 3288719399) (lf 62128917192721) (lf 1085498367919390896)) (node (lf 44533509398537) (lf 103915996881045) (lf 6241869907) (lf 1153061709118554302)) (node (lf 17593863946248) (lf 105015844192430) (lf 12913288357382577635406) (lf 3211569)) (node (lf 1368103) (lf 468418346611146760) (lf 1941613) (lf 83572547584016))) (node (node (node (lf 13356032135) (lf 136351656640566) (lf 13356032135) (lf 13356032135)) (lf 1450033) (lf 123709085524113) (lf 1728691)) (node (lf 12013707411) (lf 12282405033) (lf 68725987057755) (lf 1157564758855909600)) (node (lf 17594132414476) (lf 1459212463857246212) (lf 53332622934048) (lf 3342661)) (node (lf 127005338427527) (lf 14631420108) (lf 1135039063399170220) (lf 1245208))) (node (node (node (lf 79791760533807327459983364) (lf 138552693194836) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 132503030849681) (lf 14430134419) (lf 16846119099)) (node (lf 99516071190661) (lf 549473243359494170) (lf 105180088500219139439820828) (lf 3244301)) (node (lf 8117414157133615890572) (lf 47833655336967) (lf 15839543460) (lf 3195229)) (node (lf 11342766245) (lf 15906480269) (lf 132507192058031) (lf 100066027552796)))) (node (node (node (node (lf 4630814725) (lf 2080894) (lf 4630814725) (lf 4630814725)) (lf 7315234829) (lf 8781650092566125265038) (lf 508967238280806448)) (node (node (lf 86321394720901) (lf 139654620758136) (lf 86321394720901) (lf 86321394720901)) (lf 1482805) (lf 51682885648406) (lf 69827243532351)) (node (lf 10256777044238822162438) (lf 1135011022027194524) (lf 9298167940976811278492) (lf 3211559)) (node (lf 29139809902597) (lf 1035945575865442438) (lf 1071983720075411622) (lf 3260781))) (node (node (node (lf 2617434119) (lf 123157382692916) (lf 2617434119) (lf 2617434119)) (lf 7449468967) (lf 123709085573321) (lf 1007715)) (node (lf 7674566190327676371080) (lf 30239992635415) (lf 14967087323) (lf 141304359002361)) (node (lf 2147688456) (lf 4228259873) (lf 140202833862871) (lf 3309875)) (node (lf 30239321546759) (lf 936859236700815496) (lf 1639371844329504812) (lf 98965710602256))) (node (node (node (lf 22541666164743) (lf 117661166649416) (lf 22541666164743) (lf 22541666164743)) (lf 7583703087) (lf 8855378520966094717072) (lf 2056315)) (node (lf 14161207443) (lf 16711606441) (lf 68725718605853) (lf 3195139)) (node (lf 88521223397525) (lf 14295834821) (lf 141302345474209) (lf 3293511)) (node (lf 1035927981531652230) (lf 7315529805) (lf 62129856897071) (lf 109961363914776))) (node (node (node (lf 110510650499207) (lf 131955757547606) (lf 110510650499207) (lf 110510650499207)) (lf 132503030800529) (lf 51132995625029) (lf 8389607532)) (node (lf 117108525670533) (lf 12819325083) (lf 139103322218715) (lf 3293463)) (node (lf 53328528777241) (lf 56630687883271) (lf 1892455) (lf 3342685)) (node (lf 97318121808009) (lf 6376005711) (lf 140203773452495) (lf 123155772080156)))) (node (node (node (node (lf 13221568645) (lf 116559507521576) (lf 13221568645) (lf 13221568645)) (lf 15906250925) (lf 62128917192783) (lf 132507192107217)) (node (lf 112711552966797) (lf 434212) (lf 118211661586583) (lf 69827176415294)) (node (lf 118207768879239) (lf 4228309039) (lf 69825498701915) (lf 3326247)) (node (lf 99517413531813) (lf 40136939708425) (lf 66527500755017) (lf 3244399))) (node (node (node (lf 10134560903) (lf 138550545711156) (lf 10134560903) (lf 10134560903)) (lf 11879702671) (lf 123709085573265) (lf 811059)) (node (lf 7674638256168252833928) (lf 30239925518358) (lf 14967070931) (lf 141304358969569)) (node (lf 720660063086346376) (lf 4161142816) (lf 1008928926708973774) (lf 3309887)) (node (lf 56628540137479) (lf 114362699776136) (lf 16175177901) (lf 117657408552976))) (node (node (node (lf 22541666164741) (lf 136352864600136) (lf 22541666164741) (lf 22541666164741)) (lf 7583703085) (lf 6107603027) (lf 8523833435)) (node (lf 86321931657363) (lf 16711590041) (lf 68725987057741) (lf 3260675)) (node (lf 103914654638229) (lf 13758931077) (lf 9445746397716005126304) (lf 3244363)) (node (lf 26940786663433) (lf 14027432133) (lf 69826438291535) (lf 126454038577176))) (node (node (node (lf 84122371432581) (lf 126458870415456) (lf 84122371432581) (lf 84122371432581)) (lf 3959857203) (lf 6174711876) (lf 141304224768221)) (node (lf 7822230218758660702340) (lf 9224227824150620029082) (lf 139103053766813) (lf 3277083)) (node (lf 2214797329) (lf 118211393167559) (lf 56631493189671) (lf 3293535)) (node (lf 483373) (lf 5302181903) (lf 1144046262788341966) (lf 139648446742556))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x125244dc36d0929 0x213244ec3730a42 0x1a7a44fc84b0b32 0x117424b48a18cb2) (w 0x19d431c84789147 0x229e31c869e914b 0x22a603d80850019 0xa6a050c3e90141)) (q (w 0x14f425048ab84fa 0x161c31f82be915b 0x22c61b6849a915f 0x22ce1f483e502d9) (w 0x4c245ac64d0b21 0x174c34e48b78216 0x120c0d182b09173 0x29405c48bb8c9e))) (q (q (w 0x1ab245ec3cf0146 0x16ec34548bf8c8e 0x522461c6671183 0x52a066c157019a) (w 0x55e0b4816f05e6 0x125a462c63b0579 0x39400648c78c82 0x121424380291193)) (q (w 0x233632384869197 0x9f415e48cf8d16 0x234e332868a91a3 0x129a46ac45d08f5) (w 0x122246bc53506fe 0xa6a46cc0fb06b2 0xb1c0eb48db8c82 0x1e8438d48dd8486)))) (q (q (q (w 0x237e35b88d28e37 0x238641d85bb107d 0x234a471c0f3090d 0x20b441588e58b76) (w 0x1eb43ae48e7904e 0x1e5e3d0879691d3 0x1952475c6650d1d 0xe1c02848ed8d6e)) (q (w 0x23be1c284a480a3 0x1254478c6390d35 0x23d61a8848491e7 0x129a47bc6650d19) (w 0xc8434f48f9870e 0x23f635d88ea91f7 0x1fca47fc6f10221 0x200a480c7ed01e6))) (q (q (w 0xd44246490381d6 0x241e2268562920b 0x1a42484c27d0539 0xca2485c4cb0b5e) (w 0x243631d827f0d36 0x1bda487c5bb0d25 0x3cc43846e38dc6 0x3cc43546f79082)) (q (w 0x1e043b149119076 0x244e10183c70e52 0x82a48ac0cf0019 0x39c00649178be6) (w 0xffc20188f29233 0x100e1c3800c87ff 0x1cae10186e70e55 0x1a3a479c467090d))))) (q (q (q (q (w 0xc6419f491b8616 0x1bce3d386f2923b 0x240407580ed1065 0x2406288848681d7) (w 0x247e27e850f079d 0x206640c82d5105d 0xb6c490c2d11035 0xf7c1de48199032)) (q (w 0x1b9c37c49238776 0x82a492c1110df3 0x170434949278432 0x1232495c5131253) (w 0x24b61a8850f01ca 0x1652497c2910019 0xcac10549318392 0x24d626d87e49267))) (q (q (w 0x11f249bc18b1019 0x14c447c493988ba 0x24ee0c5813e91f3 0x132249ec65f0d3d) (w 0x141c2ac493f8cce 0x250e2dd862c9283 0x11f24a2c4ff079d 0x1ca410149478c82)) (q (w 0x2526285891a8e53 0x252e25b83e5079d 0x51e23881470991 0x253608f811b0019) (w 0x464006494f9016 0xe0442b4119823a 0xd8400649518716 0x2556271867892a7)))) (q (q (q (w 0x24624abc91f1195 0xd741e7491981f6 0x11a41f583ce92b3 0x6b40138489091a) (w 0x15b42b881ef044a 0x74158495b86ae 0x14341f08315077e 0xf3c0068351091a)) (q (w 0x2576327846908d6 0xf3c14684bb0ca1 0x121c1ac8351001a 0x257648c895d0912) (w 0xb4c0e982050412 0x257e0a6895b05ba 0x143c1a880f70919 0x11a423583cf001a))) (q (q (w 0x257e4af87f512ae 0xf3c4b0c50f1209 0xd5c244496388d2 0x3c4070800c92cb) (w 0x25a6044813e92cf 0xc844b5c263067d 0x25be0b8834092db 0x10644b8c053077d)) (q (w 0x25d61b0848892e7 0x252e244894b090d 0x82426086a50ce1 0x25de32c86788d4b) (w 0xcfa4bcc3e30ad9 0xd74242497b8642 0x25fe33f83cf12fb 0x324c0c3210575)))))) (q (q (q (q (q (w 0x15c24c1c0e901be 0x11a41e7498586ae 0x26263378650930f 0x25744ab80f912c5) (w 0xb4c0e982050412 0x32c006495d85ba 0x121c251802912c7 0x119c25d84c1090a)) (q (w 0x263616182e29317 0x19c24c7c50d12f9 0x23a43ce49918412 0x26562f28993878e) (w 0x26044cbc63b11f5 0x266e33286ac9333 0x1b6a4cec0690f5d 0x14392899f8f4e))) (q (q (w 0x268e1a1856c9343 0x1d6c36a8745069d 0x8942e749a5878e 0x82a4d3c56d0ae2) (w 0x1d7a4d4c3030612 0x267e1e38005133e 0x79a4d5c5af0ced 0x1b6447f49ad802e)) (q (w 0x269a36cc0050dae 0x148c24a49af86c2 0x26ce2d7856c9363 0x15b24dac28b0415) (w 0x171c2b749b78b8e 0xa4c33486509373 0x684006820b0527 0x171c2b6856f06be)))) (q (q (q (w 0x26f613e82ba9377 0x82a4dfc09b016d 0x2512182c305061a 0x91405449458a26) (w 0x1b9637386e49383 0x1942373c28d01b9 0x81c36682950cd6 0x11b41b180090b9e)) (q (w 0x270e16e83cf134e 0x38e07a80e30019 0x11e24e2c28f0ca1 0x1d141a649a39346) (w 0xf1c3ad89c78daa 0x2636151898c9393 0x19d24e5c45d0929 0xc844de49cd8cb2))) (q (q (w 0x27463338650939f 0x82a4e9c4dd08f5 0x199c33483cf0b9a 0x251418286930d1e) (w 0x26ce4d9867493ab 0xf3a4ebc3430ae1 0x60c2a749d98b8e 0x2776320829c93b7)) (q (w 0x10a42a949df88f6 0x101c2e283ce93c3 0x18aa4f1c6330c5a 0x82a4f2c633043e) (w 0x60c1a049e78cda 0x16a413181e893d3 0xeb24f6c06b13d7 0x1ac4f7c5a90852))))) (q (q (q (q (w 0x27ce085880493e3 0xafa4fac10b0935 0x148c4fa49f784fa 0x27e62d9867693eb) (w 0x7a24fdc4290aa1 0x182c33b49fd8b52 0x2806080813493ff 0x154a501c42f0aa1)) (q (w 0x16bc33a4a058832 0x1b7436d8004940f 0x1b760c181368db7 0x15c4504c34308fd) (w 0x283610386709417 0x15c42d783431149 0xb4c4014a0f8ade 0x284e0c1896c9423))) (q (q (w 0x126250ac0650269 0x286622e8a178216 0xd8a50dc5231015 0x11b44c44a1d87be) (w 0x288601581ac943f 0x4c2511c72b0f49 0xf6c33a4a258202 0x28a63c885b6944f)) (q (w 0x28ae1e3875b0daa 0x1a72516c1c70415 0x19644d94a2f8632 0x136c23f49b389b6) (w 0x26cc519c3431463 0x26864d082029367 0xd8a4d9c58b1365 0xb4c0e94a3587ce)))) (q (q (q (w 0x19443388209146f 0xd8c237828d0796 0x15b42b7802b001a 0x6042a94a39809e) (w 0x1f1413081e29477 0x78a51ec06b13d6 0x21743dd826300ca 0x278441341e3947a)) (q (w 0x2e40c181e3103a 0x1af410582450476 0xfa43288a390cda 0x244237828d07be) (w 0x68c0d3800d06c6 0x15b42b7802b0326 0x19d251cc04f035e 0x11bc14686510cae))) (q (q (w 0x16bc02781ab001a 0x28fe2158552947b 0x218c05c81830f96 0x8ec2e786bd0c4a) (w 0xb4c0e98205048a 0xf9c1b1801f004a 0x28e416e8a3d0ae2 0xa6a51cc673009e)) (q (w 0x290633c8a3d8c76 0x278441d4a4389b6 0x20c442081830d7a 0x26cc51c84db1486) (w 0xe1423a87cf0b16 0xea24d9c65509b6 0x1c941014a398852 0x291631f82ba8e4b))))))) (q (q (q (q (q (q (w 0x291e23d86390ce9 0xf1a524c06b0755 0xc04105475f8ebe 0x18e433c4a4b860e) (w 0x1adc35e8890949b 0x22643618892949f 0x172c2b74a51949e 0x15c41f389c294a7)) (q (w 0x20ac0e481ef0ade 0x195452886bd13da 0x6bc2a188611132 0x270e1c583850b16) (w 0x34105846f0525 0x11fa52ac1a50342 0x5b43ff8a5789ba 0xa4012865105f6))) (q (q (w 0x82c1e7836308da 0x19f42e485c70686 0x15bc2b886850d06 0x27b441681c714aa) (w 0x6bc52886b710c6 0xe2c1c2858b009e 0xd8a342c4751386 0x1a1432a49c38056)) (q (w 0x294611081ac8d0b 0xa724c6c1ef1319 0x15042514a55928e 0x1a1434a85430592) (w 0x29661c587cf1366 0x207442e896d1085 0xfa404880b894b7 0x29762b6802b07be)))) (q (q (q (w 0x21344bd82610f8a 0x296e0c18a5b13da 0x25ec1338a5d0f69 0x8ec52d88271036) (w 0xf3c52c81d3048a 0x162c02786510cce 0x26344d986850716 0x195436181ef0306)) (q (w 0x7be3e781af070a 0x11bc006802b0ad9 0x7be2c5804f03de 0x19f4328846d13b1) (w 0xe2c2c5898d03de 0x7404841ef8caa 0x1b0c0f88942931b 0x2966385819a9287))) (q (q (w 0x296e00286d30daa 0x6bc4e789431099 0x1f3c4d986850392 0x250c41d4a5d8b1a) (w 0x250e16e858d14ba 0x82a06cc0d90529 0x1724264865105f6 0x15bc1e786830cfa)) (q (w 0x26e41e742959376 0xa5452ec46d1377 0x71c1c5858b009e 0x297e0c18550852b) (w 0x2986214842f0f75 0x115405480b914be 0x15c44dc8363004a 0x7c40f982950a36))))) (q (q (q (q (w 0x11d42c5804f0a86 0x71c0f7838b070a 0xa563e789430c0e 0x273c4eb8a570fd9) (w 0x1fbc26e8a0a9287 0xa5416e89d51286 0x162c0d781c9038e 0x1f3c4d986850716)) (q (w 0x1724348429583de 0xd944f888009287 0x26ea14ac2950f9e 0x17242b749bb8cce) (w 0x275e1a1847c93ab 0xa561c28295100d 0x162c16189bb0ca1 0xe2c2c58a5d0716))) (q (q (w 0x282e31d869e9377 0x146c25181010581 0x1b0c42683211332 0x1a144dd81af0caa) (w 0x1f3c0f782951366 0xe2c2c581ef14ba 0x1b54369800483df 0x26cc0f78814852b)) (q (w 0x144e386d283df 0x1b4e26e854e8d0b 0x126a36ac5231395 0x136c46a49b38202) (w 0x271e1a184789377 0x202a52ec51b0a9d 0x297e0f788151376 0x205a531c1070269)))) (q (q (q (w 0x11744d88a658d6e 0x7bc52f880b06ca 0x297e22e849883df 0x202a533c6650d5d) (w 0x7bc32a4a698216 0x29ae0c1813083df 0x288a536c4dd0fdd 0x1a7c11c85e5063a)) (q (w 0xe044034a6f8d36 0x29ce030813694e3 0x202253ac9fb1039 0x13ec1e74a7783de) (w 0x122424383e514f3 0x29f62868a7894f7 0x32c0068029090a 0xe2c23384a314f6))) (q (q (w 0x286e28d8a1b009e 0x27b44a8895f10ad 0x13c0d788771042 0x119c25149518b16) (w 0x724164895112bf 0x20844f6885694f7 0x27b45384a7f90ee 0x123c1c9818314ea)) (q (w 0x199c4bf4a719022 0x29fc206849d0ca2 0x13c0d78a7114f6 0x29dc50d86c30b16) (w 0xb0c0e487cf0caa 0x19fc47a83ce893b 0x26c422d86510cce 0x12741c2838112a2)))))) (q (q (q (q (q (w 0x162c1b281c90586 0x1f3c32a8a770d86 0x286c4cc8804893b 0x299424e8a77035e) (w 0xe044ae449d8caa 0x15424a8c58b009e 0x6ac006495d8a46 0x286e16e880092ff)) (q (w 0x29c624c8641057d 0x1af440889ed100d 0x16340d786710d66 0x10341e6849d0f9e) (w 0x15c24f6c04f0726 0x29ee0068a7586c2 0xaa44f6865108d6 0x82450d858b0542))) (q (q (w 0x27b602789510486 0x126253fc28d14f5 0x42c5384a818c82 0x119c4ab831494e3) (w 0x127402789ed0716 0x49a18ac209040a 0x12ec3288957851a 0x122425183e5079e)) (q (w 0xe2c233894b090e 0x73402789190b16 0x27b6015800c9297 0x1234327846b0562) (w 0xc540278919090e 0x29fe1518a7e9507 0x78c05e81630171 0x11ac244856b0c5e)))) (q (q (q (w 0x64c4c681ab001a 0x2a0c28b8a7f0562 0x1f3c2c5858d035e 0x150c24e82dd1232) (w 0xc5411d82451436 0xe4c20383cd0792 0x28dc02789511296 0x7bc404804f05ba)) (q (w 0x78e31d867882c7 0x20120f7c7ab0df5 0x10a440343159156 0x252e13a80ba8df7) (w 0x20524a8c3610919 0xd5c1df498d893a 0x153c265897c9437 0x194428d898b079e))) (q (q (w 0x119c16482c30946 0x29dc2c5804f0716 0x25f63e78183062a 0x12124c5c4cb0cf1) (w 0x232c3f44a3786ae 0x195c323898b009e 0x1ad2465ca77131a 0x262e2a186cd058e)) (q (w 0x93c4d5c9ab0c5d 0x205c32c81830682 0x101c2a1849d0d9a 0x29fe4c6858d0f9e) (w 0x262c32b89551195 0x12742c68a7f0d7a 0x12764c68315081a 0x232e41085231059))))) (q (q (q (q (w 0x255623582910ca1 0x200a4c5c5230a9d 0x127632a8163093a 0x58c1c9897d1005) (w 0x256a4bec04f093a 0x25f424e81630b16 0x1fc05b416394ee 0x162e510856c893b)) (q (w 0x19524adc46d079d 0x89c2e7497d94ca 0x29de26d8976931b 0x1942511ca230bc9) (w 0x1de253fc2fd05f6 0x14bc474c3c711d2 0x127604b849c8a5f 0x1eca188c2f30621))) (q (q (w 0x9841a04a83830a 0x2a1e16c8804950b 0x10a44084a899156 0x2a36214854c9517) (w 0x200a547ca8902c5 0x2a3c0b18a9185be 0x2a3e291881682c7 0xc4e1898207062d)) (q (w 0x157a18bc40d0725 0xa7a549c4cb02e2 0x28842b74a958326 0x203254bc5cf134e) (w 0x195440b86bf02c6 0x2a6e35f880c9533 0xd0254ec4670911 0x13a446a4a9f82ea)))) (q (q (q (w 0x27f603589fc9543 0x160a551c06b03d1 0xeb2552c4990c7a 0x13a423d4aa7885a) (w 0x2aae2e9869a9553 0x4a2556c5690b25 0x1282557c009000e 0x14c42504ab18a6a)) (q (w 0x11bc2524ab388da 0x48c0064ab58246 0x1ac03287ba956f 0x1d1e3d687469573) (w 0x5ba55dc40f0c05 0x17844894abd8446 0x18f42c34abf8bbe 0x2b0e2b485909583))) (q (q (w 0x160a562c1b90b11 0x110c2b14ac78c6e 0x196434d4ac98a0e 0x2b3621e85609597) (w 0x2b3e21e85350ac1 0x2b4629884f90ab9 0x1262569c3650b2d 0x23c1de4ad59582)) (q (w 0x16ac2d0885a95af 0xb2c02581d295b3 0x16ec34642cb8486 0x249e11e892695b7) (w 0x122256ec0430b25 0x174c5654adf81e6 0x2b8e32286ae95c3 0x28a572c46715bd)))))))) (q (q (q (q (q (q (q (w 0x1b940024ae787de 0x2ba629b84a68dcb 0x1f2a575c069075d 0x1262576c89304ca) (w 0x113c05e4aef86da 0x2bce1b6858895e3 0x24ca57ac44d0c69 0xd9424a4933865a)) (q (w 0x2be61c483bc95ef 0x185257dc5370945 0x174435a4afd8ba6 0x98c13087c495ff) (w 0x2c0617a86508f8b 0x9e2581c6570d21 0x11341de4b058432 0x2c2632b8650960f))) (q (q (w 0x15b2585c503090d 0x163a586c5bd06a6 0x196434e4b0f8ad2 0x2c4e1c48b069623) (w 0x279a58aca850f65 0x2c5e35986b10be6 0x217258cc5b11391 0x15ca58dc5ab0b4e)) (q (w 0x2c7e3458b1d8c8a 0x2702050c0250141 0xbec06c49c1808e 0xbee0c4849c81b3) (w 0x24321ffc52907fd 0x1b84002449d84fa 0x1b5e36b80048dc3 0x80a002c6df0009)))) (q (q (q (w 0x1c8c10146df8e42 0x80e39382028e43 0xa1a391c735050d 0x1d6c1e342878e6e) (w 0x1cd63ae83c68e4f 0xf1a39bc761078d 0x1d941e3475b8ec6 0x1d763c38566878f)) (q (w 0x159a3b0c78b0acd 0x1e242b347638f0a 0x159e3c185668ecb 0x1ce2331c7a90cc5) (w 0x1eac38a47398f56 0x1d463d587508e2b 0x1c9a36fc7ab0dbd 0x1eac2b347278f56))) (q (q (w 0x198e3d586628acf 0x1dba386c7ad0e19 0x1eb43c9476f8f5a 0x1b5e3d686d68f07) (w 0x1cd2390c7ad0e41 0x1eb43b147358f5a 0x1c3e3d3870e8ec7 0x1d2238cc7a70e31)) (q (w 0x1e9c3aa47498f4e 0x1e163d3878e8eab 0x1d72391c7a70e45 0x1e843a5475d8f4e) (w 0x163d080048e97 0x1cda101c7a10405 0x1e0438047378f42 0x1c1e3c087068e03))))) (q (q (q (q (w 0x1d5a3a6c7810e99 0x1e043b547578f02 0x1dd63c087748ed7 0x1b823bfc7810efd) (w 0x1e043ad46e18f02 0x1d063a187408eb7 0x1c0a389c7430e25 0x1d0c38f47038e86)) (q (w 0x1bb63a186ec8e3f 0x1cca384c7430e11 0x1c45e47338e86 0x1e0631f829c8e87) (w 0x123423583590019 0x26823c3c503090e 0x65c3c4c28104fe 0x286a3c5c29f0536))) (q (q (w 0xd6c1df478f889a 0x7242c94793889a 0x16f4224862a8f43 0x1ea629c83ce8f4f) (w 0x89c34747ab8a66 0x20c41b688388f5b 0x11941b786da917b 0xcfa486c4970936)) (q (w 0x10f42ac49a184ce 0x1642591c5391643 0x15a42f58b258392 0x2ca61a1848a964f) (w 0x2d2595c18313c1 0x267a124c23d0492 0xeba596c46108be 0x251c14d4b2f8852)))) (q (q (q (w 0x2cc633286b0928f 0x1b6a599c5d10c29 0x147c49e4b358206 0x107c21283c6927b) (w 0x2ce60618140966f 0x186a59dc6470949 0x7a2485c5531216 0x1ab259ec1350572)) (q (w 0xd0259fc5d10a36 0x1437a4b4184c6 0x1e642dc4b43822e 0xa1415e4b458eb6) (w 0x28925a4c103168f 0x133423c4b4b82e2 0x2d3e28f854e969b 0x7140f24b51899a))) (q (q (w 0x2d5629d83ce96a7 0xaf25abc14b02cd 0x19a43474b598c82 0x2d3e2688b4e96b7) (w 0xeda5aec1b90b0d 0x3e42434b5f8706 0xfac3474b618a22 0x2d961bf88ac96c7)) (q (w 0x11ea47ac50d11e9 0x10942a94b678996 0x2cd60838b3496d3 0x154a5b5c06b0269) (w 0x197433c4b6d89b6 0x2ade0928ab696df 0x2dc611882330d39 0x2dce11882330d41)))))) (q (q (q (q (q (w 0x2dd6158828905cd 0x1d9a396c6df0e59 0x2dde21987678e4e 0x266a5bcc3850941) (w 0x17ac4cd4b7b8d72 0x2dfe35c8b3096fb 0x161a5c0c2471351 0x1ccc1e34b838c7e)) (q (w 0x8c411782c08e67 0x2e1e01c8586970b 0x160a5c4c05f026d 0x2e1a5c5c3fb0802) (w 0x1b6c3984b87806e 0x2e3618c82ba8e63 0xac25c7c5eb0c65 0x19243474b919352))) (q (q (w 0x198434f4b938562 0xe142c74b95863a 0xeb25ccc5eb172f 0xfe434d4b9b80d6) (w 0xcf25cec5250aa2 0x1ac09b4b9f863a 0x2e8e063847a9743 0x23ba5d2c2110cf5)) (q (w 0x3e42454ba788ce 0x146c2534ba988ce 0x1e7c2f24bab86ca 0x2eb6330869c8f3f) (w 0x266a5d7c5110fd1 0x170c47b4bb18be2 0x6bc1664bb38612 0xf4c1eb88a4976b)))) (q (q (q (w 0x2ee63d285e4976f 0xb2e35a82cb0951 0x1ca25ddc65b0cf1 0x16425dec25104b2) (w 0x2eca5dfc5ef039a 0x1cf41944bc18d72 0x2f1632286b49787 0x2f1e1c381250949)) (q (w 0x1ae45d989330d61 0x119c2544bb38cca 0x2f2e5ca89129793 0xaf25e6c6690d21) (w 0x199c1e74997932e 0x2f4622d8478979f 0x129a5bcc46716f1 0xf3a5e9c10106ca))) (q (q (w 0x1a325eac439088a 0x6cc0f44bd78cd2 0x149428f875a97b3 0x149428f875e97b7) (w 0x2d3622f8b4c97bb 0x23da5efc5d10d41 0x103c35a4be18d6e 0x2f9626d854e97c7)) (q (w 0x153a213c4270aa5 0xd942544be789c6 0x192c2c94be98202 0x136c4284beb8952) (w 0x2fbe1bf83ce97db 0x129a5f8c46711b1 0x1dc1de4bf3870a 0xc844cb4bf5870e))))) (q (q (q (q (w 0x163c12381d2932f 0x7c1da4bf78b26 0x39c2444bf9877a 0x2ff60dc81e497f7) (w 0x266c5ffc24b0c01 0x2d8c5f04c019662 0x2f8601f83b696c7 0x2041aa8447076d)) (q (w 0x301625d86709807 0x301e1c38125094d 0x5ba604c46f0019 0x14344694c0b8136) (w 0xfcc1e74c0d8b82 0x304635e8654981f 0x9a2609c40b0c05 0xfec2a847338e66))) (q (q (w 0x4d260ac41b0752 0x2e2c2a84c1780b2 0x306601d83789717 0x16dc1a6874d0f31) (w 0x307602981fa9837 0x1b8459a81bf057d 0x160a60fc7290e4a 0x2e2c610c3f907ea)) (q (w 0x2f400c80ba9717 0x97612e83408033 0x1612611c53b0941 0x195c31b86b50ba2) (w 0x2a642c84c258cf2 0xe5254cc6950b1e 0x13d41e74c27881e 0x1b7c5144c298a02)))) (q (q (q (w 0x10ae21585509453 0x5f43694c2b8302 0x30be190833c985b 0xcd2618c4370ac1) (w 0x28a198c3310412 0x87401083ed02ca 0xe5a0b2c0b7017a 0x1ec006421d881a)) (q (w 0xfb61c28ab4866b 0x1232619c6c70d15 0x10456e4c358a06 0x30de2de863495bb) (w 0x75261cc1210945 0x30ee02782470b1a 0x30f6251840d0729 0x30fe2ea83690b05))) (q (q (w 0x2092620c5d30d41 0xdea621c81d0b3e 0x2b0444d4c4587fa 0x16fc0d3856e9583) (w 0x31262d28826988f 0x1642625c56b0915 0x15ba0b1c58f02c6 0x15a42b64c4d8ad2)) (q (w 0x314623384a4989f 0x2ab2629c3570919 0x15a40b14c5583a2 0x31662ec869a98af) (w 0x316e08281090dc9 0x31763af83c7121a 0xd9c1ffc3ff0809 0xd0c24244058bb2))))))) (q (q (q (q (q (q (w 0x3186233848498bf 0x1a4a631c23b03a9 0x4946284c658a06 0x133c28e854e98cf) (w 0x31ae26f89e098d3 0x1582636cba50681 0x12cc23d4c6f889a 0x15a432844b3895a)) (q (w 0x1214014848698e3 0x31d60bb813698e7 0x1a7263bc1770261 0x148c61649ff93fe) (w 0x31ee226855898f3 0x31f607b83590919 0x1b1c63fc4530abd 0x320e1c0858e9903))) (q (q (w 0x17ac3564c858bee 0x27604e8156990f 0x322629a84370ab5 0x17c4645c5390d65) (w 0x323e1ad83b6991b 0xeea648c2250359 0x14443484c93870a 0x325e387819a992b)) (q (w 0x261264cc6651291 0x171c3484c9b8ad2 0x327e21f8560993b 0x3286251840d0949) (w 0x328e24383e50911 0xcfa652c38b1159 0x17442c14ca784c2 0xbf417b86b09953)))) (q (q (q (w 0x32ae32c88fa85fb 0x190a656c6bf0ca9 0xc8445c4caf84fa 0x32ce280848c9963) (w 0x32d6250804d0945 0x104c3014cb788ce 0x32e62c9858f039e 0x1294253840912b5)) (q (w 0x10402583bd1246 0x32ee364865492b7 0x12c57484a71972 0x15ba65ec3910b26) (w 0xaa42b74cbf8b76 0x330e03381349983 0x2ffe3568bff0d61 0x32aa662c3570ad9))) (q (q (w 0x119c47a4cc78a46 0x332e07689009993 0x10e41df4ccd88ce 0x248e1c38922999f) (w 0x32d2668c3890775 0x5d419e4cd38c8e 0x335e221855a99ab 0x33662218353076d)) (q (w 0x314a66dc5d31621 0x23e41e74cdd81e6 0x14dc2ac48f991ae 0x3386235848699bf) (w 0x18c25ebc5bb17ad 0x336447c4ce3847a 0x23e603d811f070e 0x259266cc2290b9d))))) (q (q (q (q (w 0x15a42b84ce588d6 0x33a6298893e99cf 0x1322675c3210675 0x1aca676c5330cd6) (w 0xed2677c4090816 0x2146474cf186ae 0x33ce323868a991f 0x33d61ef83e3090a)) (q (w 0xaf267bc085076d 0x33ee13e8cf98642 0x10b430c4cfd8216 0x11b465a4cff84ce) (w 0x340e13186189a03 0x256e556895b17ed 0x256a477c46f11dd 0x243a4adc569070a))) (q (q (w 0xc2c56d4d058616 0x10e43194d078cca 0x342e1ab8c4e9a13 0x34361bf843919e1) (w 0xcf2687c5f50c59 0x10241db4d1182fa 0x344e08f84a700f6 0x25d268ac5f10c65)) (q (w 0xe54250497581e2 0x346607988f29a2f 0xb3268dc35718c1 0x11b42514d1d8632) (w 0x3486325856c9a3f 0x192c2b88c910ad9 0x349622683be9a47 0x186a693c0e119c9)))) (q (q (q (w 0xc6419d4d298b5e 0x34b6363890e9a57 0x19942dd86b90d15 0x34c628184849a5f) (w 0x140c699c6bb11a5 0x34de13d829a9a6b 0x1a4269cc51b0ab5 0x14e45d84d3b8996)) (q (w 0x34f638c81c49763 0x2e6269fc2230359 0x231c15f4b998ad2 0x128c1c88c089a83) (w 0x26c0b44c09894e 0x9043014d438a12 0x103c02183969a8b 0x16526a3c3b5077e))) (q (q (w 0x8845104d498bd6 0x19142b78a218ada 0x1b0c2dd890f0d16 0x161c11b81c09a97) (w 0x15a43d04d4d8b06 0x30fe2cd8c3e9a9f 0x2f326a8c1830f9d 0x33a25e6c20b060a)) (q (w 0xf3a674c4f708da 0x22226a9c4370886 0x299a6aac59f0b4a 0xbc41054d579266) (w 0x3566347868b044e 0x308a3c4c7890535 0x5c36c4c2388da 0xa6c14f827d0502)))))) (q (q (q (q (q (w 0x35761c28aac9ab7 0x18026afc121094d 0x12626b0c24d082a 0x358e08782bf0076) (w 0x2e247fc73511fd 0x357a0aec0bd02ba 0x7345614d658a6e 0x23c647884969587)) (q (w 0x27526b3c065026d 0x119c4b24d69834e 0x35b62f58a669ad7 0xd026b7c6ed00dd) (w 0x2e5a6b8c267030a 0xf6c1d44d738ad2 0x35de28d8aaa9aeb 0x35e632c85230d35))) (q (q (w 0x19da6bdc4e30aa5 0x5cc09b4d7d8b6e 0x360620783929aff 0x17443094d838b22) (w 0x361e1ab848a9b0b 0x34226c1cd830f41 0x17ac54c4d098be2 0x271e26589c69b13)) (q (w 0x2da26c5c6c71181 0x1ae456d4b6989b2 0x363e046813e9b1b 0x13ca6c8c4090ac5) (w 0x148c4ed4d9387aa 0xfd431c89b093b7 0xd941dd4d95973a 0x23be08d88ee9b2f)))) (q (q (q (w 0x36662e084490c69 0x366e0c784530ac1 0x121a6cec4671615 0xfbc66c4d9f8a0a) (w 0x336635c8d6c87df 0x33d2591c6c11645 0x1ae46834cf587c2 0x350e0c68d429a0f)) (q (w 0x2d8a461c4fb1185 0x97c1a04b638cca 0x101629484049adb 0x2eda5b1c6b716c5) (w 0x148c44d4bb789ca 0x101620e84049b43 0x368e26684d9078d 0x312a682c50b1a09))) (q (q (w 0x1a3c3498b930c8e 0x2e4e07c830b0a22 0x1f5a621cad91885 0x190a4cecab9133a) (w 0xad43728ab98ec2 0x22841b7836d021a 0x266a15ac495092e 0x1b0463f4c4b8d76)) (q (w 0x369608588a298ff 0x4ca6d3c76b0f31 0x36ae0858da980d6 0x12626d6c3e51385) (w 0xdb46d7c465020a 0x1cc639882689b63 0x8c4522ca450b09 0xdb42c14db38466))))) (q (q (q (q (w 0xea422d8b289b6b 0x9046094b29892a 0x36e633286509b6f 0x36ee2e183090d25) (w 0x7026dec5371b35 0x41424b4dbf8066 0x370e1b9899e9b83 0x371639a87790a59)) (q (w 0x12a26e3c919090d 0xa1415f4dc988da 0x289c23c4dcb821a 0x8dc2f44dcd89ca) (w 0x272c1fb83ac9b9f 0x83c0ce49cb86ce 0x374e547880a9ba3 0x1fa26eac6a30ca1))) (q (q (w 0x15726ebc7b302f6 0x1adc4cd4d919b22 0x376e29b84a89bb3 0x377611782370c31) (w 0x157a62cc63918b1 0x2d126efc4370a72 0x378630986190422 0x129a12ec17f04b9)) (q (w 0x129a6f1c04b009e 0x2aca6f2c03f0086 0x149c34d4de7870a 0x231434e4de98cbe) (w 0x149c2948912918b 0x37b613f829a9bd7 0x37be225843f079d 0x153a6f8c64b0915)))) (q (q (q (w 0x19526f9c55107aa 0x16ec3174df58d86 0x37e616a88509bef 0x364c6fdc7370ee5) (w 0x37fe25b85409bfb 0x2c92700c3710b0d 0x105405c4b258ad2 0x380e2e182230c5e)) (q (w 0x381611282190c5d 0x1c4374c2950dd1 0x1c9438c81c09c0f 0x382e29486a09c13) (w 0x18aa706c4290c31 0x2ef2707c5c1088a 0x384619e83410636 0x384e20d83670751))) (q (q (w 0x16125f3c17d17cd 0x38560dc82bf0c7e 0x385e23781230945 0x1f9270cc5bb0c69) (w 0x386e26584db0d22 0x1fa270ec0870019 0x89c0b7417382e6 0x379409f4e1f8452)) (q (w 0x37940284e21823e 0x257a028c11f1bc6 0x1db42774e238242 0xe542534e258e4e) (w 0xfdc3094e279812 0x1252714c5d90d36 0xc3a715c52906ce 0x2f0a716c2050412))))))))) (q (q (q (q (q (q (q (q (w 0xe442c94bc38406 0x148428e875e9c5f 0x38ce11985e49c63 0x1ad271ac4e91481) (w 0xd144cf4e379266 0xd64078848c9c73 0x2b4e0d78ad29c77 0x38f613e810b0579)) (q (w 0x163a71fc0430725 0xdea720c591009e 0x1d7a721c75f0eaa 0x6e44de4e458eba) (w 0x39260bd85529c8f 0x36d2725c5b31225 0x6e40f44e4d8c7e 0x394600b829e9c9f))) (q (q (w 0xd942ca4e539392 0x395e03281e89cab 0x26ce16683651365 0x396615f8641142d) (w 0x190a2c5c58b0add 0x42c4cb4e5b8eba 0x260c09f49978a46 0xfdc4cf4e5d8312)) (q (w 0x3986282855e9cbf 0x285a731ca0b0575 0x34c25acc10b16b2 0x119c6394e6588ce) (w 0x132c23c4e678a06 0x271e4e386909cd3 0xb02735c31f1225 0x229c44d4e6d8926)))) (q (q (q (w 0x39c60c1833e9cdf 0x39ce0dc8b831301 0xb3273ac19703d5 0x2b0273bc3190202) (w 0x1ba40374ac186da 0xddc0878ad48dd3 0x196c269867495ab 0x6e45c182ba9cf3)) (q (w 0x39ee28d8e629707 0x7aa73ec1b90581 0x39b47314e7f80d6 0x39b60dc83211ce6) (w 0x244a740c04f0729 0x196433b4e838bae 0x3a1e19086a09d0b 0x11ea744c32119b5))) (q (q (w 0x1241ca4e8b88b6 0x3a3e59a87249d1b 0x4c2748c0270359 0x9fc14c4e938206) (w 0x3a5e2ef869a9d2b 0x3a66372874f069d 0x2d0a74dc527133d 0x16040f34e9d8502)) (q (w 0x10d63b384349d3f 0x2eb23b3c58103d1 0x316424a4ea1863a 0x1942184c5987ea) (w 0x3a96227855a9d47 0x3a9e39281b70db5 0xc64754c2630675 0x196c25686749d57))))) (q (q (q (q (w 0x15442678b369d5b 0x197433b4eaf8a9e 0x3ace1eb85b89d63 0xcea75ac5db0e49) (w 0x8443094eb784be 0x24e275dc6191d73 0x60c19e4ebd8686 0x3b0626c85529d7f)) (q (w 0x1c5a761c2ed0285 0xf5430d4ec58e42 0x19d41ea86129d8f 0x3b140e14ec98b62) (w 0xc8c18e87289d8b 0x3b3656388b89d97 0xf1a6e6c45d1b99 0x3dc4a84ecf87fa))) (q (q (w 0x3b4e0d782c09da3 0x2aac76ac6370b09 0x1a41d64ed78ba6 0x3b6e0dc8ac09db3) (w 0x1b6a213c4df084d 0x325c3924edd821e 0x2b560df8ad4992f 0x3b7e11a82390b09)) (q (w 0xa62700c1bb1c01 0x76e19d89bd03b6 0x274a653c185194d 0x4ca770c29b0c82) (w 0x1862771c0570212 0x2682772c40107ee 0x5c0f54ee782fe 0x3bae35d8b309dd3)))) (q (q (q (w 0x2b2a776c4b10c85 0x3bbe294849507fa 0x3bc639b877309e1 0x316c259877709e1) (w 0x11f41ec8499092a 0x13c2779c45d08f6 0x38cc5d64ef5878a 0x2eea77bcecb0a52)) (q (w 0xbac1434ef989a6 0x7ac11781c485d7 0x14241e74efb83ce 0xfec3934efd89f2) (w 0x12cc2788ef30eda 0x117423d847d07b2 0x4c462d8da29de7 0x117423d85470a42))) (q (q (w 0x1b9402b81329dff 0x1db42784f0198b6 0x6740ff82869e07 0x1c442588efb0c86) (w 0x1ac1b38c5d0e2e 0x1a1436b86e10ec2 0x424082810b18b6 0x1a6a143c3d9092a)) (q (w 0x3412782c6910cae 0x221c4498d058d8e 0x3c1c47e880c9e0f 0x341c4294f078fd2) (w 0x1fa2784c7ef109a 0x1a847838f0b8616 0x5d42c08263066e 0x2e240f381eb0306)))))) (q (q (q (q (q (w 0xdb43428015002e 0xf140ba84f09e1b 0x1c743b7875706f6 0x2e2477d81830e2e) (w 0xa1c1a48015002e 0x125414b86731e1a 0x424082810b08ba 0x35f2786c3d90996)) (q (w 0x3c3e3c88d7d8cba 0x3c4626987271226 0x6d41318259102a 0x5400b81e703d6) (w 0xf641b683730d0a 0xf1475884f09e27 0x1d5c2db837b0e42 0x98c12c876f0f06))) (q (q (w 0x5d411787170e3a 0x79c77d81eb0306 0xd2400a80171712 0xf647868f13050e) (w 0x125414b847b08fa 0x424082810b08ba 0x7f40e2476f9146 0x3bec6e8819d03d2)) (q (w 0x7f419483389e1b 0xce66e8819d03fe 0xc2c783850b1019 0xdb43424f078fd2) (w 0x12540848105050e 0xfdc1e3428787b2 0x41462d86851736 0x14a43934f138926)))) (q (q (q (w 0x13c43b682631e0e 0x3c0a78ac5470ce6 0xbba781c7271e22 0x1e440f786df1672) (w 0x18fc31b86770b6e 0x3c0c2008583102a 0x3c541318259066e 0x5d411785470926)) (q (w 0x5400b81eb03ce 0x3b8c1ec8f131712 0x117423d847d0966 0x3c1c40a41ef8ede) (w 0x16dc3908eb102ea 0x1cd4294826304b2 0x7bc77d87170f06 0x8bc5c485470216))) (q (q (w 0x5400b81eb03ce 0x3b8c23d83d91e26 0x117423e876f0966 0x1ac02f89c883df) (w 0x7bc24c813307f6 0x11ec23e84b307b2 0x1a720f7c76f08ba 0x19943ff476f8642)) (q (w 0x2ce648788c10616 0x1b8438b87111e19 0x37440f44f078dae 0x36143594dd183ce) (w 0x541cf86849b0b 0x541cf89c89e2b 0x3c5e24c813307f6 0x151c78cc015026d))))) (q (q (q (q (w 0x117423e847b1dfe 0x7be0f788009dff 0xf6445184b31e2d 0x3c6e22e847b08fa) (w 0x3c7646285810581 0x2a8c78fc2350675 0x190c13f8729177a 0x3c043bb84f10962)) (q (w 0x6543708765029a 0x1c5c342836d1df6 0x4240828f150dae 0xa1c08583d9092a) (w 0x1174451847d08f6 0xa1c2698c5c850f 0x424082868506ce 0x11f41ec84951146))) (q (q (w 0xd02143c45d08f6 0x3172780cb95177a 0x117424a836709aa 0x41414386850fd2) (w 0x11f41ec88a30212 0x200a143c45d08f6 0xa1c00b8f21853e 0xa1e0f7845d08fa)) (q (w 0x3c5a791c3731225 0xf642598ee31e26 0xa1c22e847b08fa 0x19646e683c6850f) (w 0x200a789c5270a52 0x11f400b829f03de 0xf1a0f7c45d050e 0x41462d868506ce)))) (q (q (q (w 0x3c5436e42878212 0x42423d847d09b2 0x228c78bc495020a 0x7be0f78eff08ba) (w 0x1a7c35084b11d9d 0x2002767c6e11d96 0x1aec64c4f2583de 0x1f743f387cd0fca)) (q (w 0x11341da4c998fa6 0x252416887ee9e4f 0x3ca640b86bb0cca 0x201a795cf271125) (w 0x15f43214f2d9e4e 0xf142588de906f6 0x3c340bc806e9e5f 0x272427883731e02))) (q (q (w 0x1c4c37687711e5e 0x1d343a487150ea2 0xd3406287450e9e 0x125401c83d90d0a) (w 0x1c2c38c8f0c9e03 0x3c32798c7270ebe 0x1c4c38f86e5021a 0xd9c1cf836d078e)) (q (w 0x3cd629983ce9e67 0xe7c1b682b51e19 0x1c7c38986591392 0x3a7c72142b5878e) (w 0xad41a48015002e 0xad62698acb07fa 0x3a7e32182b71ba1 0x1d84385871f1e19))))))) (q (q (q (q (q (q (w 0xdb43218f378ace 0x1b6478080c5073e 0x3ce624a803911f6 0xf64342810d1e01) (w 0x12c479984950072 0x125401c83d91e72 0x1652780c45d1146 0x3cbc7914bdf97be)) (q (w 0x1c5c3928723038a 0x311435047238e42 0x1d5c39183211cda 0x8bc5ca8259177a) (w 0x5400b81eb03ce 0xf6478080030692 0x228c22e84950072 0x125401c83d9056a))) (q (q (w 0x23f215ac8a308ba 0x272426a88171e16 0x1c8e1ec84cb06e6 0x198c19c820116a5) (w 0x190c794826102f2 0x3c343b283c500de 0x31422e872306f6 0x43440a88030e9a)) (q (w 0x1c5439c80390d0a 0x1bb438987450ea2 0x20341ec834d0e9e 0x190c2588f3080df) (w 0x80678380c51e6e 0x1d8438884b11d3d 0x1b9437083c70673 0xe7c1b68201021a)))) (q (q (q (w 0xf6422e806f06ce 0x3c24428406f8072 0x1aec472466385a2 0x1c8e41f88411076) (w 0x20da3a8c4d50cc5 0x1b8c08847238e46 0xdcc77d871d106f 0x98c01c875111fe)) (q (w 0x3cac431475183d6 0x1aec460881091ff 0x3c9c4484b5384c6 0x19945a94c4590c2) (w 0x23fe13188ff188a 0x221c43f8d491101 0x1d440dc88ff16a7 0x79c0d782630e46))) (q (q (w 0xd2400a801703d6 0x132c451806f0006 0x12541b283d90686 0x792037c2b508ba) (w 0xca40fe8235033a 0x190c32e8bbd0676 0x1d3439c85670e26 0xdcc06287450e9e)) (q (w 0xf644e48685069a 0x134c78147238072 0x1e0c6be87208e73 0xdcc77d87170ea3) (w 0x8bc12c82630e72 0x5400b81eb03ce 0xdb4100473987b2 0x1ce43918367073e))))) (q (q (q (q (w 0x134c01c83d908ba 0x6e44d686848e47 0x267a47fcf1506da 0x20424d6c34906ce) (w 0x6bc6818b531e5a 0x5c1fa83fd03ce 0x23fc4d686851c86 0x134c391810d1e2a)) (q (w 0xd0c15a806f1542 0xd9423d847d07b2 0x228c22e84950072 0x3c32037cf250f9e) (w 0x1d143a787150e26 0x1b8419c42b5869a 0x11741a489ad0dca 0xe408688ff1e2a))) (q (q (w 0x1b94767433987b2 0x1b3c31283b48e47 0x150c2658e1b1236 0x1f9426e87cd0616) (w 0xcdc7054b5389b6 0x244c1fa83fd0aa2 0x1c92622cb9504a2 0x9646224d3d9a7a)) (q (w 0x1be40018110988b 0xff46becda31392 0x2d4c32b869b11f6 0xd941ec83430fae) (w 0x2d4e34a84cd0072 0xd9c1cf83390401 0xf6422e889b0692 0x194c5a942018072)))) (q (q (q (w 0x390c02987668673 0x185420c83f5076e 0x1f842d782630c36 0x1f9c3328d071c36) (w 0x1f3418587d70672 0xf641a187d30fca 0x136c266803906ca 0x117424a820109ba)) (q (w 0xae470543399146 0x390c00b83fd03ce 0x43447f8f150d0a 0xf646be47678072) (w 0x35bc3a74b53899a 0x3ba215ac34d056a 0x61415a8d6f802a 0x2d4c44e83f50aa2))) (q (q (w 0x8043b38039188a 0x117424a83d9099a 0x340c33142b59146 0xe45a983f507fa) (w 0xee2331c4dd09b6 0x1f2c449808908a2 0x2ab4444476790c6 0x34bc6a4888a988b)) (q (w 0x9840d78767188a 0xff40f581e71a06 0x1a14721801707ea 0x198c08688ff1e2a) (w 0xd941ec83430996 0x198e26d84cd0072 0x340c2b488e10ad9 0x22741fa83fd1072)))))) (q (q (q (q (q (w 0x2d4c00188fe8ecf 0x198c3b389c91c86 0x3c941008339056a 0x125401c83d90686) (w 0x136c26688a308ba 0x117423d847d00de 0x8060e8859280df 0x1eca15ac8371779)) (q (w 0x1ae448d4339831e 0x198e33287cd0fc2 0x1f3a3b3c0390db1 0x65414f48379e4a) (w 0x23fe10881ea91c3 0x1a8432f83fd1de1 0x176c350491b8d3e 0x3116140829a96a7))) (q (q (w 0x239642988e51099 0x1b626a4c5eb161d 0x7aa6bec039032e 0x9fc3b38015056a) (w 0x11f401c8d7d053a 0xad6451845d092a 0x1c9c3a583670699 0xf64278876d0ee6)) (q (w 0x1bc62282b48e97 0x62c48342b59e4a 0x96c12987249afb 0x386e1ee85b89c17) (w 0x3a7e27284d30ebd 0x3bd2767c5bb0ae9 0x1d947764ee98782 0x11ec23e83d9135a)))) (q (q (q (w 0x3bd61b6845d04fa 0x11ec23e83d90d09 0x205428587e89e03 0x3c1e0cb89089e07) (w 0x1b8422e8ef51e01 0xf6c33d4ef59e0e 0x43c0868ef49e17 0x3c3631d86749deb)) (q (w 0x228c24a8ef500dd 0x26b2037c45d056a 0x136423e82b5988a 0x39d277ac45d099a) (w 0x11ea73ac6851e2a 0x34bc41d4f2389b6 0x2cc2794c841107e 0x1a2c42685c91266))) (q (q (w 0x2202795c6651182 0x2ef2796c6bb0d72 0xdbc15a4f2f84fe 0x3cc635c8810856b) (w 0x132c28d88151e56 0x39d4797829c9e67 0x27240018001032e 0x3ccc23d42b5856a)) (q (w 0x2a5458f4e7588ba 0x3cde2dd86c71e67 0xd32799c5bb1e65 0x356c0008031075a) (w 0x126279cc3d90926 0x1d6c3a48f39056a 0x221c29085451c62 0x39d444c88931e6e))))) (q (q (q (q (w 0x12cc26583d90686 0xad622e847b08fa 0x26b61a2836f1359 0xad60378f250569) (w 0x203a6bec50b1af9 0xcea5bec6b916fa 0x1d6c765829b1e5e 0x11f447083d91ceb)) (q (w 0x62c3f44f2f88f6 0x149c2948f2e9e73 0xad622e82b500de 0x1de42a28e750a59) (w 0xf645a287350c36 0x11ec23e84b311c2 0x3b1a73ac2631dca 0x34fa763cef107ba))) (q (q (w 0x12b476340238046 0x117473a4d3f9dca 0x32215ac2b500de 0x1a5c55c4e75821a) (w 0x3b1e2f586ae9573 0x16da15ac8ab0569 0x9443c883c71dca 0x23843c582950dca)) (q (w 0xa6c140829f032e 0x16c5de8bd89e5f 0x2f664e4875b1226 0x7a43c882510dbd) (w 0x340c01880370b6e 0xfec1fb84010932 0x9fc33b8f2f17b2 0xa7c14d81970c76)))) (q (q (q (w 0x12cc23d84e511c2 0x164213fc45d08fa 0xeaa5ecc5690bd6 0x3c42797c36f00b6) (w 0x3c46272825104c6 0x3c4419d8ecb0a59 0x136c3ad87350ef2 0xcf2788c4e5095a)) (q (w 0x1c1c39e81870652 0x1e5239ec7290406 0x190c33b85b70eba 0xad413f806e9e77) (w 0xad63a6871084ff 0xdc1d68dd1069a 0xfec1fb84990062 0xdc24c4f3d8002))) (q (q (w 0x1c441b7805b1ba2 0x479e875b1392 0x3cfe322856c9e7b 0x200c40282d10f9d) (w 0x190a7a0c27f1e4a 0x17e46254f438d2e 0x1a3c46088891352 0x23044404f458cca)) (q (w 0x3cb63328f2d1e8a 0x224c2b485bb0ad9 0x3b92796cf2d111a 0x10045628f2d04c6) (w 0x3cb66e2851b07f6 0x2ef25a3c10d168d 0x7ac12c82631dee 0x1e8c3728017002a)))))))) (q (q (q (q (q (q (q (w 0x14a479e875b078e 0x3cb41908e6d168e 0x3d0c5a34ef78686 0xadc24c4f2d850a) (w 0xd2400a81e706f6 0x3cb432186e5002e 0x3cb6294845d0eca 0x1b9400b801503cd)) (q (w 0x3bdc4014f439b96 0x11f41ec84cb0966 0x3bde40a845d08f6 0x37427a2cbd91121) (w 0x43c0db8499006a 0x6b20dbc70d0dae 0x98c30d470d8b92 0x18fc5c686b29ba3))) (q (q (w 0x6e456285870ba2 0x141c27b83ce9e8f 0x9fc77b8f409e93 0x7643398ef780de) (w 0x13643ad8e109e97 0x3d0422e847b0a8e 0x764037851d0a42 0x94c30d4f4b9e96)) (q (w 0x3cb27a6c6130bd2 0x3cf47a187550372 0x11747898e9f0eb6 0x1bc294852704fe) (w 0x3cb6272865903b2 0x1d4608887510de1 0x2ef27a7c2b903c9 0xcf432e81870e0e)))) (q (q (q (w 0xade15b82b91e76 0xae612882610e79 0x1d340c380690699 0x7a40ce87110e0e) (w 0x8d469e473d83ca 0xae419d83410e7a 0xd0215ccf3b0cba 0xeb403481df030e)) (q (w 0x1e64384874d069a 0x18dc33b85b70f36 0xae615c85830b12 0x1c1c1a68ed9030d) (w 0xca439d873f0e8e 0x7f412c833b0682 0x1b6406282b903fe 0xfdc20084991a06))) (q (q (w 0x9fc79e8dc507f6 0x1bc259847d03de 0x11ec2728aa11376 0x1d4215cc1d908ba) (w 0x1264128825904c6 0x5c00a873903d6 0x3cf455089bb0006 0x12cc23d84e508fa)) (q (w 0x7640f7806f04fe 0x1a40c3470788ba 0x96410a834103d6 0x27243848f110cee) (w 0xae429486591e26 0x12cc23e81ef0e0e 0x139455089bb00de 0xae60ec845d08f6))))) (q (q (q (q (w 0x3842383c31f0e51 0x272c3828069030e 0x2a8478081b70dc2 0x1264086827f1e7a) (w 0x11f47968dc507f6 0x11ec27289bb0966 0x11740ec806f03de 0x98415b41b78572)) (q (w 0x540f581e704b2 0x2b1468181b7002e 0xfec1fb84010932 0x12cc23e8f2d1b8a) (w 0x11ec2728aa11376 0x7bc03782b908ba 0x37847a241b783b2 0x6bc0dc8dcf1116))) (q (q (w 0x7be3ad87a31132 0x7bc23e8f3d1e85 0x23542a284d91b46 0x3bdc29085230a3a) (w 0x11747a581b71e82 0x1be0ec827f00de 0x34920dbc27d1ac5 0x1bc40041ef811a)) (q (w 0x6842df857484ff 0xae64998b16856f 0x192414589170d69 0x1ce65c38d4c8e0b) (w 0xa6239dc0970059 0xb3c41b473d8c76 0xb6c13f473f85a2 0x245e2bf81c28ea3)))) (q (q (q (w 0x1ec24e5c08d160d 0xdbc24c4b0782fe 0x4046cb84989ac7 0x373e2e886b29b2f) (w 0x10642d78d591b09 0x23f42af868b1c5a 0x358a6c2c6bb0cca 0x24dc3f44d63821e)) (q (w 0x2df65be8810926f 0x38463f481890f65 0x200276cc2d51001 0x3bfc3f24ef785b6) (w 0x3cb618d833c9e23 0x242c12b825f0e56 0x1f543e686630616 0x132c78886651dfe))) (q (q (w 0x151c2a284dd09b6 0x3bdc46a85211b46 0x20122a2c73f00de 0x37141fd87cf1432) (w 0x205446a84e5095a 0x3bc41ec847c8cc7 0x53464c8a1907f6 0x151446a84ad08ba)) (q (w 0x28643e7490b8ce6 0x1fa42738dc507f6 0x235425688051216 0x15163a885450cc6) (w 0x1512331c1a319cd 0x21fa2a2c8030e7e 0x9cc105490b9a9e 0x3b0c73a4c9984da)))))) (q (q (q (q (q (w 0x11f400b86db168e 0x11740db827d053a 0x3bfc3e74e758e06 0x3bde0858f1a9d87) (w 0x2012761cec31019 0x368c26c875f1cea 0x235425684dd0a42 0x1bc76c4e758a8a)) (q (w 0x20347618e751dff 0xa5410a8a589ceb 0xa7c31d80170cee 0x42408289470536) (w 0xfec52f87cf00de 0x150c2a284ad1b8a 0x3b0e46a84e51cea 0x1f3c23e8e511de5))) (q (q (w 0x150c2a2845d1d86 0x353c3ef4ec39cea 0x25412a83409de7 0x5140a782130f12) (w 0x5c36d86ef0dfa 0x4140ba8ded053e 0x37141fd84990212 0x12b422e87cf08fa)) (q (w 0x139c2a28e750a86 0x15d204ac8d51d86 0x18ec0c986770b5e 0xa6c14f8343028b) (w 0x1bbe22e847d0427 0x1aec2ae46fd8a8a 0x132c28d86fd10a2 0x235473a80951e72)))) (q (q (q (w 0x1bf477f80948dfb 0xc644d08b7c8dfb 0xfec2008b310b06 0x20546e283390d76) (w 0x18fc0b885430a36 0x25473a84ad0536 0x1bf427384e90a8a 0x361447244e791aa)) (q (w 0x9fc16a88510d76 0x1bf40a684e909ce 0x2354265851b012a 0x25673a8545052e) (w 0x252273c9170c85 0x25640b85451156 0x11f22a2c2cf0fa9 0x1bf622e8c5b1e32))) (q (q (w 0x151641b85450fa5 0x1bf42a883f51b45 0x12542a281830dfb 0x25422e88d51146) (w 0xe6c1da87d68a8b 0x154420c89390686 0x239622e849506ca 0x1f5c1a1808b0775)) (q (w 0x6143d789391dea 0xd9441b88d511ca 0x228c22e84950072 0x11ea2a2c0950a8a) (w 0x12542a281830dfa 0x151604a845d1146 0x151437ecda50f9d 0x104c29f4545812a))))) (q (q (q (q (w 0x3c0229fcb3114ce 0x9044d448e5802e 0x383c3468635122f 0x200a4d0c5c1088a) (w 0x36164008b7d85b6 0x205273ac06f0a8a 0x280a761c8d509b6 0x34bc4084a03830a)) (q (w 0x356a77fc4cb1deb 0x228c23e8f118072 0x4ac73a845d092a 0x1a4a2a2c0950a8a) (w 0x1cfc4024e758442 0x25437e88030e7f 0x1aec36088909e73 0x200c3a88f389e77))) (q (q (w 0x11744d6847c8ea3 0x15144064f3989aa 0x5c4d68f008a8b 0xa6c14f847d0502) (w 0x26b601c8ef908ba 0x3cf623e88e50539 0x3d0629c853313b1 0x6bc0e48585101d)) (q (w 0x24cc6ab82cd0ba2 0x3cf42e4863f04f6 0xdb46a7880e9e87 0x205435d88d31e86) (w 0xe41b28101106e 0x11ec2658495135a 0x2014451810508ba 0x2543a885450f9e)))) (q (q (q (w 0x1ec204ac0950dfa 0xf3a2a2c18b031e 0x239414f48378896 0x26b616a880491cb) (w 0x1d44455809504fe 0x175c30c4095902e 0xc7c12b833e8ea3 0x3d1613383409e87)) (q (w 0x139a7a5c2350385 0xaf415f8697064e 0x3d4617f820a89cf 0x11e479c825f1a7d) (w 0x3c4c1a5837b0bca 0x1b5c39087570f4a 0x1c5c38e871f0e6a 0x8dc141803b0386))) (q (q (w 0x231415e82c10b02 0x11f269fc45d0932 0xd2471c4f138692 0x1b5c1a5847c9c73) (w 0x8dc0e187170e6a 0x398c32f83fd0b02 0xc8447d810d0d42 0x117424a803900de)) (q (w 0x34fa0e1c0951146 0x14a4293852300de 0xd2e04a8321168e 0x1cfc1a5810b0f9d) (w 0x2d1e2ed869c8697 0x9fe13f82db0695 0x200c13f81c30e7d 0x353c55d8b248387))))))) (q (q (q (q (q (q (w 0xd2e22e8f1684ff 0xcea39fc2150531 0x27e4765869d0c16 0x2c4269fc6590cee) (w 0x38cc19d4f179d96 0x10f42af4e338d3a 0x2dc419d4f398d8e 0x85400b819a9ea7)) (q (w 0x18527aac677053e 0x5c1a64f578bb6 0x3c6c7288c5a9eb3 0x149c1ec83c70386) (w 0x24e43e780950a52 0x1bc40088d5135a 0x3a7c3878f549e37 0x2b2c1fe847d0cb2))) (q (q (w 0x117423d845d092a 0x3c6c0e1809500de 0x23042dd8f3e9eab 0x316c5dc8de89eb7) (w 0x246c788874b0646 0x1d2e1b6834907b2 0xf6426a82871ab5 0x186a143c3490072)) (q (w 0x1c8c19b829f042a 0x3c443a58105026e 0x38ac1cf82871236 0xf6404a83490736) (w 0x228c22e84950072 0x2392143c1c31e36 0xe6e01c845d020a 0x150c0e182870f9e)))) (q (q (q (w 0x3c6c451845d092a 0xa1e16a89391eaa 0x228c01c8d5b0385 0x1c8e78d845d092a) (w 0x242c2668c5d1de5 0x1254715836506da 0x1d2e1ec834908ba 0x356a1cdc39b0fb9)) (q (w 0x125401c839b0696 0x70c3a588a308ba 0x3c6c49c828705aa 0x1d7a143c805012a) (w 0xa1c46a434b8e32 0x3c94391847c850f 0x11f2143c28708ba 0x1c7c55c439b9ab6))) (q (q (w 0x124c1b684e7057a 0xea2391c27d08ba 0x38e41e383d587aa 0x1264789810d0dca) (w 0x11740db806f0e46 0x14a429381c3050e 0x15fc1bd4723812a 0x1c7434b87570c86)) (q (w 0x124c27382bf057a 0x5c4cf44e78a52 0x43423e829d07b2 0x14a439184e70932) (w 0x6dc13e806f0a4e 0xa1c0e1809508ba 0x1bc1cd88a280df 0x70c22e81b70256))))) (q (q (q (q (w 0x1bc37e4095850e 0x117423d8287012a 0x25655d859080df 0xb20dbc2cf1005) (w 0x3bc20e1c57507de 0x146c57f428787b2 0x139e71c847c8737 0x27522bfc6b711d5)) (q (w 0x148c45146fd8342 0x1c8e2f785908e3b 0x158a3a5c185147d 0x2b1a475c6c708a6) (w 0x1724105490b8ba6 0x28fe1f283629237 0x15ba55cc1750261 0x2ee62b88aff946a))) (q (q (w 0x15c42b780291469 0x356e2e98db4946b 0x2282778c22d0415 0x16c47254ef38a46) (w 0x29aa788c65b1c97 0x42c38e4f138216 0x186c1fc86149e37 0x3d561b189a69e4b)) (q (w 0x12527aec24b0609 0xd4c2ba4f5f8a52 0x15a465f4f618b7a 0x3d961c183ce9ec7) (w 0x19da7a9c3231ea5 0x95c7ab4f67947a 0x3da602c81329eaf 0xeec1df8407072d)))) (q (q (q (w 0x3db62e885949ed7 0x2bba7b7c5f70725 0x5c4a34f7188ba 0x3dd61f7816e9ee7) (w 0x3dde27284d31225 0x3de60c0842f0aa5 0x3dee2f885bf0c61 0xa727bec4490ac5)) (q (w 0x370a7bfc27d0326 0xd947b64dc386ee 0x3e0621786189edb 0xc7c1c4d91391) (w 0x3e1679e847d08f6 0x82a7c1c0011f05 0x11ea7c3c27104d6 0xcfa143c47d050e))) (q (q (w 0x102c1e74f8984aa 0x1c1e18d87069f17 0x10f47c6c449079d 0x239647289469f1f) (w 0x20127c8c013053d 0x18fc14d4f9385ae 0x3e5e0868f3c9f2b 0x3e662c783650931)) (q (w 0x199435784131661 0x36066c08bf69663 0x350250ac1811429 0x6bc5564f9b8372) (w 0x149c71c4f9d86ca 0x23843c54f9f8a52 0x3e8e08784969f43 0x15c27d2c1d10019)))))) (q (q (q (q (q (w 0x15c2386c56d0e1a 0x164a7d3c35b0356 0x2c6c40e4fa98096 0x20442d388009f57) (w 0x20b42d388929f5b 0x3ec62fc85909f5f 0x3ece3e885a70fc1 0x22227dac1a31ec5)) (q (w 0x268a7dbc8250b4e 0x243c56d84cb0c8a 0x90456149a38b76 0x25604a85929f73) (w 0x2aaa7ddc5c711ed 0x113470c4fbd8c6e 0x3c061408f009f7f 0x41449c8f190d09))) (q (q (w 0x82c5168fb08d0b 0x26de1a989b69e33 0x18b27d8c5c30415 0x320a7e0c5c30436) (w 0x8ec3164c838bda 0xc342f98d569f87 0x17d43154fc5860a 0x3f0e1238fc29f8f)) (q (w 0x352c7e4c4cb11a9 0x3f2e0ba87f69a97 0x3f362c582190add 0x1a426a5cd4b1025) (w 0x3db227fc66709fe 0x2efc1054fcf835e 0xc127e8c6450cd2 0x299a7e9cd570bf2)))) (q (q (q (w 0x8fc13c4fd58c02 0x4da7ebc0bf016e 0x246a7ecc06502fe 0x3e0c23e491b8cd2) (w 0x1a2a7c1cf8508f6 0x1f3a7c2c5c70a26 0x3cd42ae4fdb85b2 0xc847234fdd9b22)) (q (w 0x3f862ce8afc9fbf 0xa627f1c3230f15 0x98c4f44fe5893a 0x20144088fdb1fcf) (w 0x1c747d18f969fb7 0x148c22e8fdb04fa 0xf5c5a24f979002 0x1b147cb880c9f47))) (q (q (w 0x200c6a5897d0caa 0x3f6e02b81349f2f 0x36027f4c1831741 0x17446814feb800e) (w 0x3fb621485a918ae 0x4da7f7c05b1c71 0x2f27f8c06b02ea 0x246c3494ff3831a)) (q (w 0x3f5248dc3050d1e 0xbc41874fd59662 0x3fde5988f349feb 0x27527fcc3630e19) (w 0x15ca73ac5c91cea 0x16c4f74ffb8442 0x3ffe2d48e0c9ffb 0x3fb4407500184c6))))) (q (q (q (q (w 0x2994406845d1b42 0x200432a88110d8a 0x246a532cd4b1f2e 0x17e45614d4b8a16) (w 0x3a0e2ea8e829b43 0x144c223809b07e1 0xa627cbc5c706a6 0x3fdc3585003832a)) (q (w 0x4016261814a9fef 0x401e06d84c508e5 0x402614789c505fe 0x164a805c05b03d1) (w 0x1cc006500d871e 0x372629d8dc880e7 0x36f25d8c6bb1761 0x1b1c6cc4dbd8d82))) (q (q (w 0x35f63638d7c9b33 0x3efa807c6c918dd 0x166457e4fbf8d8e 0x393e2d08e4e95fb) (w 0x36ca7e2c6b91f89 0x9d470141bd837a 0x31661fb8c589b67 0x3c5209dc13b1b2d)) (q (w 0x11046d94d97806a 0x380e36286549b67 0x1f3a78ac2d314c9 0x330456d42df85be) (w 0xd4c1e74cc18b76 0x404e701880ca023 0xb7c402810b0e3a 0xb7e532897d1e2a)))) (q (q (q (w 0x108c38ec063133d 0x267e7d1861892fb 0x2222532c2631021 0xb7a78ac5a90b46) (w 0x3c4c4064f939f26 0xb7c17087cf1f26 0x19a47d842df9c06 0x3e4e182868f0d26)) (q (w 0x2ec47d1cf491a5d 0x5fc03381369f63 0x405e65687e6a02b 0xb3280ccd470c55) (w 0xb7c409501b8c92 0xd0c79f869085bf 0x19146b44f3f8996 0x26a45eb8adb0416))) (q (q (w 0xeaa80ec62b0482 0x25f62d483a912fa 0xa7280fc59d03c9 0x245c3155021832e) (w 0x407680e8fbe922f 0x3f747a485391861 0x5f40c187cca047 0x409e0be8c2ea04b)) (q (w 0x40a61c481cf1559 0x4d2815c1b9057d 0xee2816c06502fe 0x82a817c13500a6) (w 0x24cc2b490091b42 0x40ce1218bd8a063 0x145411e84b70d65 0x23042dd89a10c5a)))))))))) (q (q (q (q (q (q (w 0x2b6c4d485f31a0e 0x4fa4d0c6b90cca 0x17dc54c503580fe 0xbc419750378ad2) (w 0x1caa81cce2d1faa 0x1eaa81dc25f04ae 0x275c2b6503d9f0a 0x168444685bb0ad2)) (q (w 0xb7c037845d105a 0x24e479f847a93af 0x168443f4f3f88ba 0x16ec79f503f9046) (w 0x3f444e350418616 0x31346b4856d0552 0x1fe24e3c5bb0ad2 0x40fc63c87eb0b42))) (q (q (w 0xba422e9041138e 0xb7c037865305ce 0x33644d08c42a083 0x275a821cbc11266) (w 0xb9c03790432082 0x11d416f865305d2 0x16642d0882693af 0x36844d49030a083)) (q (w 0x15a46b48faf0cca 0x22027d7d0411f6e 0x1a12818c8230b4e 0x60c098803909b2) (w 0x3ebc81889b113b6 0x11d424789d71f66 0xb9c174806f08ba 0x209a342c2df0ca6)))) (q (q (q (w 0x16942d58c43138e 0x1bc22e86850732 0xb7c32982e705d2 0x35a47e88cc08d0b) (w 0x168444649c78ad2 0x113480e49d7905a 0x1b1c2dd89c71886 0x194c17382e900de)) (q (w 0x3eaa342c68505be 0x3eb24e3cb1b1892 0x1a1616f806f0d0a 0x24cc2e18fc10d19) (w 0x199435c8cd90bd6 0x312651e869a93b7 0x117429189b107fa 0x13642668e429983))) (q (q (w 0x117424b803911aa 0x117429189b11982 0x398c7e786a09f57 0x15b2731c5231362) (w 0x3ebe2dd85691d7a 0x2872641cc83079d 0x3f2469743b18762 0x18ac75e8d46943b)) (q (w 0x40fc7d9c6c7089a 0xe6424788391f56 0x3eae16f806f1886 0x37a434d863b1f05) (w 0x148c4d88cc10af2 0x208a660c06f08ba 0x168440c8cc11f66 0xb4450e89d71f56))))) (q (q (q (q (w 0x16ec342848f0566 0x1bc7d78c430732 0x17cc3154a1d85be 0x268456d844d1352) (w 0x26862dd86650d72 0x16ec3fc830b1e7d 0x3a1c40c4c7998f2 0x26c463c85a10af2)) (q (w 0xa5c037845d0a46 0x245c4d14c7985be 0x40fc363844d1f7e 0xb944d089d718f2) (w 0x16ec7d78c43143a 0x1bc329845d08ea 0x1ba342c68505be 0xb7c34289179f5a))) (q (q (w 0x268e1908e628d0b 0x28762b48a211899 0x3c62510c3890019 0x1a824f1cc9913c6) (w 0x19342e882cd0632 0xd9408085930b2a 0x31e629189b1092e 0x268c4d88767092d)) (q (w 0x281431a47678a46 0x3b3a502c341049e 0x11f41a1829f0326 0x15e424a4cc188ba) (w 0x330666088029d0f 0x13dc2838bb1079d 0x4dc6cb89b09763 0x4c42a7810509b2)))) (q (q (q (w 0x148c22e81831272 0x68c75e8ece9e7f 0x82a660ccc10d0a 0x1a3a5adc9a916b6) (w 0x92c13f4f838c8a 0x3ebe66088109f57 0x3ebc7d9c599101d 0x20e27d7c2df00de)) (q (w 0x339a7e0c83b0b32 0x200c49c8343152a 0x16644084faf9f5e 0x407675e86629f93) (w 0x1a12818c6851f5e 0x1f82821cfaf059e 0x33043428ef705b6 0xb6c3ef50459f5e))) (q (q (w 0x227c82285991dee 0x40c43428faf2086 0xb7e16f8cc100de 0x1a1642e859910b5) (w 0x4c2660c2810539 0x380c4114faf820a 0x9c62950319052 0x19542b6870d0d06)) (q (w 0x2022821c357130a 0x41162b4904305be 0x98c4f88f9d13f9 0x41146fa8811100e) (w 0x261c4e25045a026 0x287469650478416 0x411440950498b76 0x123c4658550a08b)))))) (q (q (w 0x171c823504b8306 0x1adc53e868b1cea 0x412c3328da1206e 0x20746fa88270852) (w 0x207c40d90312086 0x15a416f90451052 0x11ac4804e758f9e 0x9c246503181ca)) (w 0x234a822c36114ea 0x3d6c6650f5a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(12,7674638256168252850309),(17,98967322140813),(40,8191322753158112985223),(55,66527433515093),(57,689131017068421252),(74,9372026980363782176934),(78,544759511306622050728527675525),(80,108313439240333),(102,102265387180181),(108,100067639189659),(113,99516339626118),(117,689132662241525788),(140,100615582834820),(157,7416473907280978042962),(162,107760528547877),(163,9224371956933029240979),(171,66498963579883003948712076),(174,62870636581021727692275848),(177,1121527164602957921),(178,66800826099900788803485832),(185,85764121763857),(219,12282306612),(222,468430989786751023),(225,76171181955672715442585733),(237,279253417023914025),(241,8389361715),(247,8892344063958235553945),(256,1040455772025577607),(257,220455974060076),(265,8389173301),(270,1035950524204638342),(292,7047444454062500708488),(302,3020103697),(319,9372026980360896495785),(323,37480242588286357860892700),(329,1139534964633067667),(330,213856219611140),(346,2662693),(347,132504305901737),(348,9445881516150320717996),(357,5172633490890096238072543470485671),(367,16979255381),(373,14905252968024146075666),(381,7674552683927042113669),(382,1153061707239088283),(386,139100905914525),(392,1135011022027194523),(393,138551150149788),(394,1490997),(395,1004420378071195782),(408,17047216310),(410,905307647540011140),(412,123705863905296),(421,162184005533772),(461,1148555356684542047),(472,954878033323925636),(483,224306412503116),(490,3837341644433029382212),(502,1040449724912951443),(503,138554573168781),(511,38387453479846891496267846),(513,968384434159108228),(514,572019280922140745),(531,563003284902903825),(533,436900845800652817),(538,33853465129440271045066768),(590,96113661366432238636785710),(601,6376087637),(627,27203967257159742351622150),(639,1139540462795194525),(663,4649007398023202455628),(671,77380661434347724711051454),(674,1013398437112283152),(691,26106183779),(703,1148557009912299708),(709,1062973768954380456),(817,127006747828393),(834,8855473093254163800136),(850,1157563659545469103),(873,436900846605959197),(874,572010484829167686),(875,216055242866692),(876,1992356458997280194564),(877,218254266122244),(878,6509764616),(879,213858904293420),(880,222652312633348),(881,3318039),(882,224851335888900),(883,7748447747163028619411),(884,21761550277852453192908804),(886,3350793),(887,68725315903541),(889,3252503),(891,9371635122109512581172),(892,3350807),(893,109958746873937),(894,139103388934313),(896,3318043),(897,3350811),(898,77077913330979720920457388),(899,222105577119788),(900,3350817),(902,9335070422577039343748),(903,3252517),(905,3350821),(906,3186983),(908,3252519),(909,3285287),(910,222852783929084819268595425286),(911,3350823),(912,216057927548972),(913,1085494518957334694),(914,217707194990636),(915,213861052039244),(916,222105241501740),(917,224854020571180),(918,167679415926828),(920,2271751207637107473949635981131780),(921,2271852728392916064217720206721040),(922,216060075294796),(923,220458121805900),(924,727940178971584252433408524311),(925,59243416400319521383055493),(926,8254824484),(927,59926940893229),(928,3350847),(929,4422080338314117699579800034803847),(931,3219781),(932,3252549),(933,53332488560657),(934,3318085),(936,4169432591649823129647),(938,3252551),(939,3318087),(941,222657145061452),(942,26643054691),(943,217709342736460),(944,27381252195),(945,26374619235),(946,27112816739),(947,571966685123678660028514058244),(949,3318097),(951,69827176546359),(954,3318109),(959,3318111),(960,6644211748),(961,3219821),(962,3252585),(963,9335065928324669931654),(964,238716071970914308),(965,238716071971201030),(967,1085491219550249096),(969,1085491218744410245),(971,3285357),(975,14610325770565971460142),(976,1040455772025577641),(979,1153054011731747021),(980,1148541615004664012),(981,140202833862860),(982,1153061709319733421),(994,131951059410985),(1036,84116263829544),(1051,1013429776953229457),(1101,463922444504809545),(1102,463924093772251215),(1103,8855473083358559150134),(1104,69827377741886),(1105,51682885672982),(1106,563009333223923780),(1107,69825297276990),(1108,110511187443849),(1109,450613),(1110,1148536116574019782),(1111,3837386676579804168214),(1112,463922444504735766),(1113,7564052382712138514580),(1114,130857387319462),(1115,47832447057945),(1116,572024230469492798),(1117,7859263343236157448361),(1118,8486403092793753395252),(1119,1153061708313116883),(1120,1153060609606951132),(1121,1153060609002791125),(1122,572017629976780822),(1123,51682885394454),(1124,959353042293014660),(1125,9371909852130196578344),(1126,138003474981012),(1127,9445872506202152935572),(1128,34088551882774),(1129,1153061709319864540),(1130,6174728277),(1131,1013428127551529110),(1132,959382182841196677),(1133,679989),(1134,126456656355462),(1135,1148557009912430812),(1136,3557138473),(1137,990909030104211609),(1138,3136315827286043672582),(1139,77379369779402714337116200),(1140,192970331111500),(1141,9335137992517052792977),(1142,17114833145),(1143,1040449724912705683),(1144,572017632124526614),(1145,120960709206164),(1146,1139527817807634633),(1147,1153061709319864508),(1148,1013428127148482695),(1149,69827176415287),(1150,1148557008301686972),(1151,4021858607171692167176),(1152,1139527817807241364),(1153,86321931657268),(1154,990909029768831124),(1155,9445818456959310438560),(1156,3691421732),(1157,4686026999605779816518),(1158,14647138180724011745284),(1159,1153060609002799292),(1160,8855126288044705611828),(1161,3320765255823988736044),(1162,98416291004548),(1163,1080956277666537557),(1164,117110136283270),(1165,1153060607593136285),(1166,12818186272),(1167,121510330744989),(1168,815243901798891560),(1169,968386633316499591),(1170,15089679859869974413318),(1171,105015844151461),(1172,9445872508950931939516),(1173,9445872508949925167261),(1174,959379434061930643),(1175,100617327526020),(1176,1071983718196240553),(1177,140200551833772),(1178,9297843613625530097688),(1179,88520954478620),(1180,5839167556),(1181,8301741982433502462088),(1182,69825498669118),(1183,9335052421375286984858),(1184,9445872500154973159629),(1185,1139548159443697837),(1186,139103053660317),(1187,5704810549),(1188,9445872513899069612189),(1189,72845455256526777146785932),(1190,118207768879236),(1191,84122774044758),(1192,120960574455941),(1193,117111210000518),(1194,1126024165952250003),(1195,6715430092779323318406),(1196,119861063303365),(1197,1040449724912943272),(1198,572010484829126688),(1199,122060220833942),(1200,959379434061930644),(1201,83023128215684),(1202,117112082866324),(1203,117108257235078),(1204,7416311777694326096017),(1205,62126568054816),(1206,572019278774345760),(1207,1318960),(1208,114362699776009),(1209,110514072592393),(1210,117112082473093),(1211,8523849820),(1212,124258841370820),(1213,69822679744544),(1214,2292135137996457148764911801876486),(1215,99516876472454),(1216,69822679760934),(1217,86321931657350),(1218,124259109773476),(1219,117112150016204),(1220,1017933926403367090),(1221,572010485164728352),(1222,1135039063399170237),(1223,139102516822221),(1224,1144052860663316655),(1225,201766424133708),(1226,33854018585810625662386222),(1227,572010484828921881),(1228,69825297047590),(1229,1153061709319880926),(1230,900803498021822473),(1231,2515298598551167526545801852878892),(1232,9408979020802975932597),(1233,8522967772538641989687),(1234,3320792278522472734724),(1235,1135039062660972740),(1236,139100905971886),(1237,8892402614600339529850),(1238,11342651446),(1239,9298240001319292731525),(1240,572010484829143110),(1241,60151070112832410555760727),(1242,99517816225964),(1243,139103389196489),(1244,139103389196452),(1245,68725987008597),(1246,34088551882790),(1247,62871706505693199774892168),(1248,13825794191),(1249,954875284611965093),(1250,1126024165750956215),(1251,1080973873006977129),(1252,3320765255824928448516),(1253,8892344063958369771673),(1254,69827377856604),(1255,69822679785510),(1256,1139534965237235890),(1257,53332018872349),(1258,139103388934308),(1259,9371981909726180876393),(1260,139104127500494),(1261,1148557009375518903),(1262,5570469924),(1263,50583239565348),(1264,508960090381426720),(1265,42540468476325277654113990845044048041),(1266,1153054011731607725),(1267,140204578291884),(1268,6509953049),(1269,508946892819054600),(1270,108312969494662),(1271,4169401049959085973512),(1272,4169401049959085973529),(1273,100061396803607),(1274,4685909891719534927897),(1275,30240126844950),(1276,68727664943149),(1277,508960090515644448),(1278,4169292949822187552793),(1279,4686036011753440526385),(1280,83015275585544),(1281,62128917299217),(1282,9445818462998369108000),(1283,130300517498972),(1284,13221199957),(1285,69825297104947),(1286,1144052860663316653),(1287,1017903684128571477),(1288,16711606324),(1289,4685981954810124247065),(1290,436871705521209361),(1291,391858252256043033),(1292,391859901523484697),(1293,117111948648584),(1294,1062976518337495208),(1295,1017933926738911410),(1296,1040442028197036164),(1297,33854018585804027250196524),(1298,10133700633),(1299,563017029805252677),(1300,4132561606655657492524),(1301,4132561614353581309996),(1302,1040433780048076967),(1303,105011884277870),(1304,68725986992196),(1305,108310284738645),(1306,1017930077441392789),(1307,120960574963913),(1308,4169432588350818664516),(1309,436899746758729745),(1310,1007669),(1311,995412079304810628),(1312,8389361717),(1313,68725986992181),(1314,4058752127206357917734),(1315,68726725247061),(1316,3837251568591855493145),(1317,103915996954781),(1318,8389361747),(1319,1157565308677881968),(1320,851279296895164548),(1321,124258572673188),(1322,46733808017444),(1323,53332018757661),(1324,1747420847360221188),(1325,1623493642813708484612),(1326,122602056810528),(1327,47834460635158),(1328,900799097895395409),(1329,247715573369208839),(1330,16106528809),(1331,1153061709319880894),(1332,117651435364375),(1333,6509764630),(1334,6715317457704702353462),(1335,38387896282777701094899756),(1336,391851654179504153),(1337,40134322102277),(1338,124259109470341),(1339,69827377766485),(1340,1139532216055480524),(1341,1017930624781140102),(1342,139103053717710),(1343,124258908332187),(1344,47833453846550),(1345,9664471073),(1346,2751725585),(1347,16711360566),(1348,16711360565),(1349,131947905556553),(1350,508960090515800137),(1351,139644487065687),(1352,16711360564),(1353,9445746397715198877729),(1354,1351733),(1355,76171182090802696644034728),(1356,1148554810150936802),(1357,141304358969440),(1358,118211795779732),(1359,3221463065),(1360,68725315903517),(1361,3837251556495415623705),(1362,4058752127208035762198),(1363,4169432575156477370376),(1364,68725181661213),(1365,572024230469492830),(1366,15503769766),(1367,117657945956485),(1368,1013428127752904902),(1369,123709756727494),(1370,118210789040275),(1371,118209782145156),(1372,1946361878),(1373,1144046262788087982),(1374,66497856833789775383339156),(1375,38387490413869084560539692),(1376,3837386689776091471910),(1377,130857387352239),(1378,4058752127206894788649),(1379,554003234286264390),(1380,9445872500153832251552),(1381,69827377872990),(1382,9445818456959444705440),(1383,9445818456958974943392),(1384,9445746396066401747101),(1385,1071983720074371111),(1386,468430991934283783),(1387,515043812170821170972993831044),(1388,1035937873579024425),(1389,1153060609606951100),(1390,127008760733831),(1391,959382182505652377),(1392,572025879736934494),(1393,1153061708313157822),(1394,968391031027835033),(1395,1067447680156934276),(1396,1148541614467629206),(1397,3837283095438514528273),(1398,9372026932528314458153),(1399,463918595878494230),(1400,68009493737162027396350088),(1401,4058752127208035786790),(1402,9445818463006959935664),(1403,109407715909714),(1404,1040445876621869191),(1405,1148541614467727510),(1406,4686017992406793510960),(1407,8338883194402104443012),(1408,1017928977191755954),(1409,1139540462862303355),(1410,1080961229026295973),(1411,702640708921819161),(1412,124258908258427),(1413,1139534415078768788),(1414,132506319429833),(1415,15973802182),(1416,69827377872958),(1417,8892371098750474584199),(1418,9664012320),(1419,9445881516150320775340),(1420,309519165997544756919897989124),(1421,1080973869852729385),(1422,138004548583588),(1423,9445872506202152796324),(1424,9445818456959444811983),(1425,1148550411231920335),(1426,130857387352233),(1427,1148550411634270377),(1428,4462657519994195737160312458649670),(1429,508960090381426713),(1430,3136320334185749331972),(1431,4169432588350818648072),(1432,1153061709319626942),(1433,1076422440597127216),(1434,1787959290313760772),(1435,1837530776884428881),(1436,77380587593326032837394460),(1437,138003139313814),(1438,257510570782376071020819980296),(1439,1153061709117513823),(1440,7583637536),(1441,3173083187703512612868),(1442,4575283472122610548780),(1443,572024230469156911),(1444,34088551653395),(1445,10805764121),(1446,53332421550148),(1447,572010485097168925),(1448,572010485097603104),(1449,572019281391763503),(1450,1148540514956067020),(1451,539798683504857145109157920908),(1452,391851654649405465),(1453,9445872497403442348204),(1454,3837386691973973729321),(1455,7674777890300112208007),(1456,1139527817807437981),(1457,1148557009912176828),(1458,1148536116574019785),(1459,14831755346),(1460,508960089911697440),(1461,328785314934104086),(1462,563003285440167968),(1463,8389361723),(1464,69827176046639),(1465,69825296998447),(1466,74960337607122626161082516),(1467,33853243727977340482420752),(1468,1040453574143418569),(1469,1148557009375576286),(1470,11342651444),(1471,1148557009375445182),(1472,1139542110049312935),(1473,3837386676580274069545),(1474,30239858483222),(1475,468430992672219143),(1476,22542136057861),(1477,3837386691975785865248),(1478,105007051849766),(1479,9445881516150924902576),(1480,9334867750697800335508),(1481,1153060607123431581),(1482,8523595835),(1483,1071983720075550921),(1484,1148550411634532553),(1485,3837283095438648746009),(1486,572024229395554336),(1487,8523309088),(1488,40134926139417),(1489,50583239319571),(1490,68725651152941),(1491,1040449725718405270),(1492,8117535783463230546077),(1493,118207567093831),(1494,69826370846779),(1495,139103053717532),(1496,1148557009375469789),(1497,9408979020803646873781),(1498,855784546460942375),(1499,68725181653069),(1500,1017930077441392772),(1501,8389361755),(1502,222105241526313),(1503,1085494518957400239),(1504,1148557009375109293),(1505,4648863265240792809516),(1506,1148548762098712766),(1507,968389382095954055),(1508,999917329072046230),(1509,38386863166017186210103340),(1510,9335115471767049961629),(1511,139105066926284),(1512,116004651442244),(1513,122060219670551),(1514,132505782591689),(1515,1153060609002537147),(1516,140203907670182),(1517,1824027674583752780),(1518,1783495277937418316),(1519,8523287566048020906046),(1520,7674750867053080666247),(1521,9408965499558397796542),(1522,563003286044188704),(1523,68725987065885),(1524,999917328869679127),(1525,8523395679381877997718),(1526,9297978721614351212598),(1527,981902929958609095),(1528,968391031363379333),(1529,1040453574143320214),(1530,968388282584014983),(1531,8523413684433464918150),(1532,114362699792517),(1533,959382182505652371),(1534,3837386668332997222436),(1535,77380661420845722727334094),(1536,77380661434356521609445582),(1537,923348437818286213),(1538,1144052860663341242),(1539,999917328266616967),(1540,1040453574142902404),(1541,66498484090639526938181777),(1542,9445881522748665798861),(1543,14631403599),(1544,17114800369),(1545,1144046262788169902),(1546,3837359659931050475552),(1547,328780366661992455),(1548,12027664488512367419431),(1549,33853944681730844303654916),(1550,792726454291169289),(1551,2089231806845254059076751080964100),(1552,468430992672694351),(1553,140202431144134),(1554,631416522428858307262318084134),(1555,1076486768202145926),(1556,123709890928846),(1557,436900845800595473),(1558,53332622876701),(1559,8523276320),(1560,9445746397715132653728),(1561,9335178533710866424028),(1562,1139534415078654100),(1563,1153054009718317232),(1564,999917328870596761),(1565,131404995559591),(1566,69521167673658758919274630),(1567,508963389319012425),(1568,572019281996005438),(1569,1035937876733272169),(1570,434195),(1571,132506319233197),(1572,69826371108917),(1573,1148557009174143198),(1574,15839584420),(1575,15839584452),(1576,118211795796118),(1577,120960574890132),(1578,127006882062471),(1579,136905171460193),(1580,572019280922157135),(1581,1842020078028251140),(1582,232759931426677612220204130308),(1583,120960574963781),(1584,120960709206212),(1585,1035925232349929606),(1586,9445872506202488479932),(1587,968391031162069127),(1588,563003285842878496),(1589,4612194978516762697760),(1590,68725651120160),(1591,9445818456959444656288),(1592,137454457340082),(1593,120960574963845),(1594,53328260309000),(1595,53328260309014),(1596,69822218338743176177311826),(1597,9445818456959444811977),(1598,990909029500035205),(1599,77077913344508114605703313),(1600,76473450434700800018350225),(1601,8892371099301371805897),(1602,1148544913740783817),(1603,9445881521099398504670),(1604,8302025743298712903840),(1605,9445881514501254799550),(1606,9445881516150522241214),(1607,936859236700463237),(1608,1067452079008948356),(1609,1040449724913057928),(1610,9335178530960543547549),(1611,2140029502325107499012),(1612,132503634845865),(1613,127007888842916),(1614,1139548159443837116),(1615,9445746397715132317841),(1616,118211594543254),(1617,117112082899092),(1618,1148544913002610895),(1619,53330475032593),(1620,1076417492459208774),(1621,69827377741879),(1622,17114800353),(1623,549493036112338997),(1624,572024230469492791),(1625,1013427027905642644),(1626,122060220809351),(1627,122060220833927),(1628,76775645023140106882039943),(1629,16712081633),(1630,9187519004481194483847),(1631,139104396001444),(1632,3557064723),(1633,328780366661992465),(1634,129757540425929),(1635,572025878663061559),(1636,1139528917520589001),(1637,1139527817807241369),(1638,1139528917520195737),(1639,1085481323140251784),(1640,1040442027995627655),(1641,138003609215111),(1642,4160987161),(1643,8302034753246612496544),(1644,1148557009375518910),(1645,572025879736934462),(1646,990909029500231833),(1647,9445881507354093740240),(1648,120960574455955),(1649,77380144857966262831538351),(1650,117111478452371),(1651,15503753380),(1652,1139534415481462938),(1653,8523276336),(1654,9408852908469007302810),(1655,1153061706366836926),(1656,117111948648646),(1657,1153060608667254995),(1658,1153060607123661005),(1659,7674750867053080682629),(1660,69822679760918),(1661,69822679785494),(1662,572004985123282969),(1663,508967238012313617),(1664,122060489285767),(1665,508967238012370985),(1666,1139543211976859805),(1667,1148557009375109277),(1668,9445881516149314232496),(1669,129757875970249),(1670,1085485721992159433),(1671,9445818463005751771311),(1672,6510067741),(1673,64987400661665223802036359),(1674,9445881516149381390512),(1675,69521425950599287018160262),(1676,990910129817165977),(1677,120960709206217),(1678,824256599484973119),(1679,122060489285782),(1680,15839420612),(1681,950367285595668612),(1682,1085491218744901768),(1683,117111478493331),(1684,1067415241073754160),(1685,1564720),(1686,1139543211977179324),(1687,140204713058524),(1688,1139534415078768836),(1689,1148557009039925468),(1690,1148557009039925461),(1691,1466421),(1692,1013430876397371487),(1693,1139548160517439581),(1694,30829748465705265861550086),(1695,222109872660593),(1696,423386197419933718),(1697,8301958157414907936913),(1698,1144046262788145329),(1699,8818579612809165349060),(1700,140203907670214),(1701,1153060607928680605),(1702,727940178971584252433408524294),(1703,127006882062505),(1704,10201341985),(1705,123709689569481),(1706,1080990362527146057),(1707,9445881522748464226476),(1708,9445872513898734149806),(1709,38387564205356127328329801),(1710,127008023060646),(1711,999917328065290393),(1712,131957436235919),(1713,391858252457369607),(1714,9408852905718818726041),(1715,22542136057873),(1716,139103388999853),(1717,118211795820692),(1718,7583670304),(1719,468412297619251205),(1720,7584096273),(1721,130857387614409),(1722,4021858626415561875526),(1723,1004372544080191591),(1724,572025879535558743),(1725,563003285104230429),(1726,9335137992515777699993),(1727,15944596463624),(1728,591805162583386717836973244550),(1729,571996610354761197641585180806),(1730,10268082216),(1731,990909030104375444),(1732,1148554810352263394),(1733,1139548160853287132),(1734,1148557009979580604),(1735,7416352313939464470676),(1736,1153045214430617760),(1737,105181121517887267174752284),(1738,4685909891720273322016),(1739,342312608973602825),(1740,1139543211977056432),(1741,9445818456959444263057),(1742,1139534415213011092),(1743,1013427028240867476),(1744,140203236188335),(1745,1837521980522930254),(1746,423386199433338905),(1747,2990417),(1748,40134926082070),(1749,391853303446970393),(1750,995412079304810661),(1751,47833453633555),(1752,463918595274121235),(1753,76473450353609064999690376),(1754,4058752127208774099017),(1755,1144046262788169905),(1756,1148557008368713906),(1757,9445872508950931742893),(1758,9408924968811555397777),(1759,10846928735012546469897),(1760,423386199231766547),(1761,31133160660864922755940356),(1762,4649011904371877331020),(1763,990909030104211590),(1764,1148538315932745878),(1765,47832447107091),(1766,563017029469773901),(1767,1153061707239112815),(1768,508966138500743209),(1769,139652338819167),(1770,9482775003198496850098),(1771,85771571437601),(1772,1148557009912447198),(1773,9408852905719624155286),(1774,508963937866604583),(1775,77380661308244735383117984),(1776,307043285955930541509908742220),(1777,122060220457095),(1778,122060220211335),(1779,1040455223679312073),(1780,69826371084375),(1781,38386900045993434027507756),(1782,483381),(1783,123709689569425),(1784,1022438075987951764),(1785,53332622811168),(1786,16980582641),(1787,1139543212849496240),(1788,1135000025098584118),(1789,191870819483724),(1790,307037240588872628475169177628),(1791,1144037465621504206),(1792,3837386691974174941191),(1793,16980582625),(1794,1085498366040055973),(1795,21762140573662811898560516),(1796,17531416839961858464342022),(1797,1783487578738401321),(1798,4169459613798484222000),(1799,9445872508952139899081),(1800,88520953921552),(1801,3837359664329499680836),(1802,4058752127205888040982),(1803,122060220588179),(1804,1153060609002700976),(1805,1639378441399410732),(1806,905316443633033350),(1807,8744747577974843482260),(1808,8191322730618124664967),(1809,999917329071923353),(1810,29017651170518961356374044),(1811,67103316016415098771914884),(1812,4686022496006420889679),(1813,572004986935435337),(1814,103915929854108),(1815,1040455773166289031),(1816,1783478785128718412),(1817,110621398517234025747824702),(1818,68725181423645),(1819,9408965508355497320620),(1820,27203967239142594794635270),(1821,990909029500002437),(1822,391847256133115929),(1823,963883583378350217),(1824,130857387704455),(1825,30830929165428868883472390),(1826,459421593857802316),(1827,463904850171043881),(1828,436899746758762513),(1829,37783101318059662709833774),(1830,4058752127208035786803),(1831,4464575966839121977352),(1832,4630945797),(1833,3320765255824928448565),(1834,130857387212871),(1835,3837138962656239230993),(1836,3210048751038498021398),(1837,1787996129121157170),(1838,5792966772360890876038),(1839,28715308994614063085436932),(1840,77379554490085665703985309),(1841,69820151992636555179573303),(1842,1139534415213011140),(1843,1139534415213011077),(1844,121501739794500),(1845,27203708975712865310138412),(1846,4685941425714160394281),(1847,4685936917166730846270),(1848,53330475089945),(1849,4685941425713019543593),(1850,626467481986069718777570451510),(1851,824256599484260375),(1852,68726725238869),(1853,1004372540053184550),(1854,463904850170945558),(1855,3837251556495415607321),(1856,1035941177416278183),(1857,34156250045217882449068076),(1858,8523849836),(1859,4095650118955552137298),(1860,572025879736934455),(1861,14160724053),(1862,1035941177416278159),(1863,17531453733450004876681220),(1864,810742502202318997),(1865,30238717452307),(1866,3959857188),(1867,572024229798330447),(1868,3099395315889243996164),(1869,314465485176787228646323568644),(1870,25993897608793307228454916),(1871,1783494178157273166),(1872,8523726907),(1873,6815127335798129937043953392230409),(1874,8302034753246343725201),(1875,143617668984422448746939432964),(1876,7583809577),(1877,12818718761),(1878,68726725271643),(1879,15053106176229332729888),(1880,8389492795),(1881,1639378441399312428),(1882,14610393325660497461292),(1883,7583809581),(1884,4169459613797343174701),(1885,508967238012370989),(1886,13221158997),(1887,6510067737),(1888,436895898468458528),(1889,138544975372373),(1890,30829748429675369062522886),(1891,9445881521099398504638),(1892,4612235519711716900941),(1893,222109872152620),(1894,38387564232378275183771710),(1895,139104395755684),(1896,120960574529669),(1897,91813382119446),(1898,554003234286264358),(1899,4685981958661636603942),(1900,12282175528),(1901,31435871762645741338026025),(1902,14647106637931078631428),(1903,468430992672546863),(1904,53332018634781),(1905,47831507476487),(1906,508963938873499696),(1907,62126567923729),(1908,12839492374438441771036),(1909,1148557008301703358),(1910,441403896880578610),(1911,572025877991931983),(1912,12483657775),(1913,572025878663061566),(1914,140204712886384),(1915,47834460512281),(1916,8389353557),(1917,727940178934492589958258294790),(1918,123709890871453),(1919,140204712001629),(1920,25692699257127271980384260),(1921,123709890199580),(1922,76473265944723366846775390),(1923,30240126869509),(1924,76471273520688934880198684),(1925,68725651382341),(1926,68726725247027),(1927,14315236412729785278508),(1928,37783470270965980770811950),(1929,53332152868889),(1930,1080990361453142057),(1931,1819524076835553324),(1932,9408879933363091505321),(1933,4685909891720541560857),(1934,4685936904520669257750),(1935,3221610535),(1936,1474596),(1937,68725986992210),(1938,508966138500735024),(1939,1085491218744918212),(1940,8117378109642684366900),(1941,77380661434346625332805686),(1942,3959873568),(1943,3837314620635906121735),(1944,141304359002224),(1945,9445872508950931865653),(1946,1148541615004565708),(1947,9335137992517053087797),(1948,76473450434700800018735264),(1949,1157565307067269232),(1950,25692699257127271913373702),(1951,572010484829167641),(1952,1148557009107034335),(1953,62126098341920),(1954,7583563793),(1955,633902377325937933076073472041),(1956,139103322218702),(1957,10847144917140509089798),(1958,7423673909982550660257605707481129),(1959,31434395847458016482066455),(1960,75564874335436931207626906),(1961,8523825199),(1962,76171182090807096301387908),(1963,572019282331631663),(1964,1459208065542299685),(1965,1153060609002799300),(1966,1139542110183596189),(1967,572004986935435334),(1968,132504910110884),(1969,139104396042404),(1970,981896882443313287),(1971,8389492789),(1972,40133852315655),(1973,8486466154740724072582),(1974,127004733988935),(1975,77077839584549018143350918),(1976,463918596079820822),(1977,46732801253381),(1978,623994324093756122520821670036),(1979,37782363340203724858834988),(1980,508960090381033489),(1981,77380661380295732351074477),(1982,9445818456959310471328),(1983,11073413173),(1984,4169459613798484017169),(1985,1153060608063275196),(1986,1153060609606656157),(1987,102266461036689),(1988,34088014839825),(1989,131406270963916),(1990,1085491219885859022),(1991,132506252427473),(1992,3556843525),(1993,9445872508950931685533),(1994,811061),(1995,1139523419156750481),(1996,8781690634850322235414),(1997,3800452665381587591190),(1998,15502729255),(1999,314465485176818752197870370822),(2000,29140145479686),(2001,1148557009375469774),(2002,1040432130444902532),(2003,124258304303237),(2004,1040455772025315463),(2005,76775645059171650532466857),(2006,131952670613609),(2007,47830903496723),(2008,140204713058529),(2009,126451958292585),(2010,1139543212379513001),(2011,8855473075661977755750),(2012,127005875380399),(2013,1153061709319610556),(2014,572019281996046430),(2015,1139543211977023664),(2016,8855473082259047522356),(2017,1153054011597119655),(2018,9408979020801432281245),(2019,9445818463005819134127),(2020,131949516365927),(2021,1008892084880678937),(2022,1062973768954421416),(2023,127001042673703),(2024,9335183037310157906092),(2025,633902378470208070085325979805),(2026,77380661434356521609183406),(2027,594274089346039146732810502280),(2028,2751668241),(2029,184665178586136583),(2030,9445881507354093650080),(2031,572013781216305193),(2032,4685981960860659482665),(2033,4685756750638761713670),(2034,96113661366432238636744740),(2035,62128916865049),(2036,53331213230105),(2037,591805162583386717836973244549),(2038,9187518942350196416553),(2039,222854899623056136559195734025),(2040,40134926114841),(2041,68009751991577410062631048),(2042,860291444757594268),(2043,77380661434362018831892670),(2044,626465972009548977187404972164),(2045,1062973770028261549),(2046,4169401049959085973511),(2047,4169459609948582707241),(2048,508967237542551593),(2049,29140413947945),(2050,122608030015634),(2051,117661972979867),(2052,619038331847659695132846284983),(2053,3837251556495415623687),(2054,1040455772629418119),(2055,9187564039927510933664),(2056,119860593500357),(2057,16980582496),(2058,4899151889),(2059,1121520012474957848),(2060,633898146602645630523035689156),(2061,1130507972356915350),(2062,1040431031067009109),(2063,4169428057811008667684),(2064,29140413915141),(2065,77380661434348273527234720),(2066,85772108308513),(2067,69825498374173),(2068,127007083323527),(2069,463901001544704022),(2070,22541666271249),(2071,62871559102898828831039510),(2072,139102516387987),(2073,1148550411634335919),(2074,5903647236803349586053),(2075,140204444541135),(2076,5192928284428276736183201126842524),(2077,224857711657009),(2078,77380661434362018832048285),(2079,8486511172590022500448),(2080,1080956277666685031),(2081,76473745587104629921317032),(2082,124259579633797),(2084,76473450461724047050178728)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2608124,get4 s2608124 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2608124 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3174823c4631361 0x412e030841b0746 0x39d673a865305d1 0xb32826cd950aa1) (w 0x1ae4443504f84f6 0xc8c5a350518d8e 0x41560cb8efaa0a7 0x82a6a2cd4503f5)) (q (w 0x106c62e423d847a 0x360e0e48d82a0af 0x5d455c8e770679 0x4dc1278c1c9cef) (w 0x60c4064c1d8682 0x72414f8193183a 0x416e12f8ecaa0b3 0x307282cd0591005))) (q (q (w 0x34dc73b505d952a 0x15a40d28a74a0bf 0x416682c8e74a0c3 0x17442ca88b51365) (w 0x18e4453869b0632 0x1fca4d9c52318f2 0xcca63cc5030a16 0x19a480d85910496)) (q (w 0x31e40e4868f1f06 0x64c2078d44a0c7 0x193445a829d0f42 0x41726a2c1c904f6) (w 0x146c2ae505d8392 0x4043d083650936 0xb7c63c90631f06 0x16543118db68f43)))) (q (q (q (w 0x146c1b281fb0abe 0x4cc463849900a6 0x92c59246238c82 0x40416682f10666) (w 0xa7c13d81930c46 0x417c63c87a10536 0x360a199c2df0392 0xa446a28add1c3a)) (q (w 0x3eac59246238c9a 0x113c0ae87868f43 0x1341c9824d1f72 0x353c592827f081e) (w 0xb34080813300a6 0x20243f487b30f42 0x5fc19986c70c46 0x417c247905d02e2))) (q (q (w 0x3f4a0aec2df0392 0x1aec34587e9044e 0x31e40ae88fd0cca 0x200c0e482df20be) (w 0xd020aed0591cea 0x32213fc33d20b6 0x57440243338502 0xa3c166415d8f9e)) (q (w 0x39545ac46239266 0x3b4c08588c50ba2 0x3f3c47847878216 0x200a3d0c9f51a82) (w 0x5760ae89f59156 0x31e614f820f0681 0x1e86291810b0f41 0x350629188a71cc5))))) (q (q (q (q (w 0xf3a6a2c0630db5 0x16943094db7880e 0x164420783ce9cab 0x122c516835d0b26) (w 0x15a432386690cce 0x39d63e288009cc7 0x1e7a640c18d1901 0x126c478890d07fa)) (q (w 0x24360848fda8f3f 0x229a60bc109182d 0x1e7c47884970472 0x330e0bf8cc29da7) (w 0xd0419e831d1779 0x3eae0a383ce9f07 0x26da7dccfc51255 0xbcc1874fcf8c96))) (q (q (w 0x9400f80b69fa7 0x149c23184969fb7 0x18642da8eb4a0b3 0x1d7c70584230c36) (w 0x126c01b89ea9d6b 0x26f282dc36f00b6 0x3742193c3270362 0x1a2c2b185af0832)) (q (w 0x23847f1833aa0bb 0x3e8431d8f529fc7 0x98c40050638536 0xc6419d881120cb) (w 0x3408e81d1059a 0xb54833c29b04f6 0x3860ae80e101e2 0x10644ac84130ab5)))) (q (q (q (w 0x14c02183af0b2e 0xd0c08e81d1027e 0x940ab5069891a 0x98c13387b4a0d7) (w 0x63c73a83408f6b 0x41a44a9506d82e2 0x11a424689c720da 0xe64325846b05aa)) (q (w 0x74469582cc92a7 0x20a41318119001a 0xb544a98361111e 0x121c246864f08d6) (w 0x3840ae880d0a06 0x3471d880692a7 0x11ac833411d823a 0x7c836813e9a57))) (q (q (w 0x57408e82d51a56 0x2c2c2358c350a06 0x200c406895301c2 0x20447a2833881c3) (w 0x38418a411d82e2 0xf7c7c540e19006 0x36444618f8c92a7 0x34ae36385030ac6)) (q (w 0x57428182d52091 0x30bc40b4f8b81c2 0x3e2c834c80520cf 0x20340708d2b02e2) (w 0x34844b240e1a026 0x1212690c5bb06ae 0x14fa7c5c4fb08d2 0x27cc63b453f9186)))))) (q (q (q (q (q (w 0x9f481548c38566 0x28762dd8a1ca0df 0x18c2838c63d0929 0x1942839c7cb0882) (w 0x86c318507588d2 0x41e620490778b86 0x41ee1028207065d 0x256256dc64515b5)) (q (w 0x3d6e4608f5b0cce 0x10f479c84130c61 0x15cc748848a9e73 0x355c83c899aa0fb) (w 0x14cc64350798be2 0x1f2c0c78d2aa0ff 0xeac03580690fce 0x218c1b68f330686))) (q (q (w 0x34bc420882d111a 0x191c51b90491886 0x218a824c5031182 0x2ce447387e71fe2) (w 0x238c69786070ce6 0x140c4608647146e 0x3264687820aa103 0x16ec32286690dfa)) (q (w 0x343e28188c11eb6 0x3f4a7adc1b914e1 0x11a467688e31996 0x29c2665c50311fa) (w 0x3fd2538c1b906da 0x102c67788bf11c6 0x14e46c885590316 0x73c1c7859699df)))) (q (q (q (w 0x174472645978bf6 0x35543424e4d8536 0x2a9418c8dce8d0b 0xf3a6aac10b16b2) (w 0x3f2665cccb19de 0x14443fb4cef8196 0x27646798d309b9f 0x216a679c50312b2)) (q (w 0x3c5678a885d0b3a 0x57c7fa8e2d1fa9 0x3f4e28188fd0f5a 0x2d6a841c10b0269) (w 0x146c24d4b5b9b76 0xf3a6aac10b1aaa 0x27944994dbb8b82 0x421e2708552a10b))) (q (q (w 0x94419f50898842 0x197c44d8a6ea117 0x2a145bb508d88c6 0x974489508f82fa) (w 0x2d3c6ca825d96ee 0x148c5ca85511be6 0x422e191908aa123 0x206c08081af2035)) (q (w 0x23ec4588ac10632 0x232c412881d0d3e 0x310c32b848f11ce 0x226c0ee89dca037) (w 0xdb41d58dd31582 0x776247888d10c6 0xd0420c824f0c61 0x11043d949dd8aa2))))) (q (q (q (q (w 0x246c13787b29583 0x2b0483b8631061e 0x1a6c2e889dd030a 0x310c80d81dd0a46) (w 0x3ccc1a1835712b2 0x181c3398297143a 0x19a432b85bb1a5e 0x77648788c10cce)) (q (w 0xc3e58f82af0915 0xd04127826120e5 0x5f418789590bea 0x239c4208b5b1672) (w 0x34bc2dd86070ce6 0x243c46086670c8e 0x239e0ee88028beb 0x277448dc17d0fd1))) (q (q (w 0x2e4c291869b0ba2 0x195c0ee85f511ce 0x205a0eec5bb1182 0x106431883cf0be2) (w 0x5f41a08553049e 0x143427d85bb175e 0x153a286c1dd0996 0x132c28685231236)) (q (w 0x77640681dd0a22 0x1eba137c26f0415 0xeda0bdc7cd02f6 0x774408450d95ee) (w 0x17d66f6891283bb 0x239e55586391135 0x1dac3ad908d0865 0x15446f98ecb1b2a)))) (q (q (q (w 0xd0412c8261067a 0x36543ad49dd8a46 0x3b2c2a88df3169e 0x148c1a0833d04b2) (w 0x2bde7b283b69583 0x77458fcb411001 0x18542e88a669673 0x98c40b88d30b5e)) (q (w 0x169c19d8319175e 0x1fa2469c17d04c6 0x3acc30c4b5b9726 0x3f8a6cac5d315fa) (w 0x3ace291826320b6 0x3acc4078c9b100d 0x654395879b1b2a 0x2e54339829f0326))) (q (q (w 0xcec46983230a46 0x2ce440082630b4e 0x5f45ad880303ba 0x8e45e141dd9672) (w 0x7760ee880c91a7 0xd0419e825f0e0d 0x2d6e82581369673 0x42441918b731ce1)) (q (w 0x232c6f9855116b6 0x123c30386b9105a 0x5f41a04b5b82fa 0x3ace21290869b2b) (w 0x4c26fdcdfb09e5 0xf1c799cb8918b6 0x2b060be8ac09ecb 0x97280dc17d13b9))))))) (q (q (q (q (q (q (w 0x98419f831d0646 0x148c5a7855116ee 0x148c826425d8306 0x412e0c189dc969f) (w 0x37ca82dc2590681 0x1c32839c52302fa 0x1c361ab8cdd1c76 0x3f3478285d10c5d)) (q (w 0x28762dd8569143a 0x3c1634d82390bc9 0x143283bc639114e 0x1214006845b00f6) (w 0x125c01c8e428a1b 0x18c1a74e43892a 0x27be21489ef0752 0x3d342f481fd1689))) (q (q (w 0x1d143ce89ef06da 0x10a46f087270e6a 0x27be54585508e8b 0x1c32545c0ed0919) (w 0xd5c2b4856d0d06 0x200a386c9c71f6e 0x64c2ba4f4d81e6 0x186c0f583430b5e)) (q (w 0x2bae132806915d6 0x18c1b684910f3d 0x1a6c11c83af1652 0x122c1a188a70c72) (w 0x317c1d5479f88b6 0x317e44d836d08b6 0xf3a843c1770f9d 0x2a2a846c4470876)))) (q (q (q (w 0x218c3ff83570a22 0x424632585729517 0x3132849c1b50bcd 0x27ec77a50958326) (w 0x200456088169deb 0x1d144084ef59dea 0xb7c3398d2f1002 0x147429085232112)) (q (w 0x123c77a8dd31dea 0x10a47988dd28e8b 0x1d1426585530a9e 0x1d162a181dd091e) (w 0x3bd628e84d10a9d 0x217456086b910c5 0x1d1440350979682 0x426619a83b68e8b))) (q (q (w 0x132c20c8e3b0a19 0x349c1ab854f0aa2 0x31e4128878a8a1b 0x3441d802f0682) (w 0x33766938e3b19ba 0x3cc62a18f3103b9 0x34840c9829f0ded 0x426e1ab86cf1d9e)) (q (w 0x148c84d8b1f1e61 0x194c16f87450a1a 0x28723a2c54303ba 0x20b441288fb1242) (w 0x205c82d8a6e904b 0x118c258889b104a 0xb7c339841b1bfa 0x77432986cf0e8a))))) (q (q (q (q (w 0x153c2658df30a86 0x2a2a412c5510832 0x1d14412881d13ba 0x123c7988dd31e62) (w 0x24864fd8806904b 0x374440049dd904a 0x10a42a98dfb07ba 0x147440382df0ce6)) (q (w 0x1d1441289dd0a42 0x277607687e8904b 0x20945d78357091a 0x2e2462e47458e8a) (w 0x217441387e10836 0x28765ad87d0904b 0x1f9c5c49057212d 0x209435c8a1d1582))) (q (q (w 0x20966f985511dea 0x15a44468b8b211d 0x28742b68ac10aca 0xd5c40886b90b76) (w 0x15446f988250732 0x3bd43a2854303ba 0xf1c62d8134904b 0x2a2e844806b1712)) (q (w 0x1ae450e88630fce 0x2b0629085231dea 0x21744138a8b0fc1 0x2a2e2908ef51582) (w 0x40ba560c5211ec9 0x161a798c3650926 0x1e9479885832126 0x13842a984191e66)))) (q (q (q (w 0x15942b4888d1582 0x16ec50e87e70ada 0x14842918ef50d72 0x2a2c1ab88111516) (w 0x1d142a181dd104a 0x7442ca4825963e 0x2e2c02f8efa943b 0x4240858c5b0326)) (q (w 0x126c1ab8ecf0c7a 0x1c543f38863092a 0x1ddc826841b07ea 0x19cc6c98dfb0eda) (w 0x1c566f9855105be 0x17443ea8a1d0019 0x23ec8188ed10fbe 0x1f9c3e6889b1bd2))) (q (q (w 0x325250ec4630fae 0x2a2e1858b610c8e 0x28747f4904b10c5 0x12541b284b10996) (w 0x28762a7871508c6 0xabc09b829f0fa5 0x19146f880530d22 0x3b3c2b683b90326)) (q (w 0x12541b28a1d06ae 0x1ae42dd871508c6 0x154420c854f0996 0x150c0ee88011022) (w 0xabe58f88250e8a 0x148c3f38ba110c5 0x3e414f8f288e2b 0x3b3c2b681931be2)))))) (q (q (q (q (q (w 0x1ffc288871506ae 0x148c33986b90b76 0xabc4008b411022 0x150c0ee8745104a) (w 0x119402d8294855f 0x1db424a83ad002a 0x37ec27983671c26 0x3047d289b28e2b)) (q (w 0x15b43b387ef06c2 0x3b4c2b484911346 0x12461b687ff0ff2 0x3b435c879f102d) (w 0x27b40e889b28e8b 0x268c2b680c1100a 0x203c2b48c4d0ece 0x18c2488745102e))) (q (q (w 0xf641d483af06da 0xb7c339854d0e2a 0x2004157818302fa 0x150c0ee86b90b76) (w 0x1fe484a81ea8923 0x4423a2c36d0746 0x119483b88fb170e 0x125424d86390c7a)) (q (w 0x1ffc5ca8bbd0e8a 0x313440747458f46 0x2e545de81eb0326 0x16ec1b683a3102e) (w 0x3cbc6a283aa8ecf 0x116c232848b0686 0x1d140768767092a 0x1d6c39b875f0dea)))) (q (q (q (w 0x5f4248841b0842 0x16ec40082af0306 0x12462a181dd0d72 0x313442582d11179) (w 0x1c7c0e281e50326 0xcdc2f288e10f4a 0x1a6c47d8a6f0646 0x226c1e285bb0d3e)) (q (w 0x118c24a84970072 0x124440b81c58cbe 0x77435c8801055e 0x1bd43a244918a86) (w 0x10840e2875b0e6e 0x29f42a687ff07e6 0x5f424884cb0a22 0x16ec40082af0306))) (q (q (w 0x201c2a181dd0d72 0x1ec6d983ce838b 0x340d687b111ea 0x3cc07880ed0c96) (w 0x3b3c6908f8b0ada 0x16ec0e283571a4e 0x2044157818502fa 0x8547a78328838b)) (q (w 0x1e0c3a08e1b03fe 0x226c2f4879d0f4a 0xf142318239092e 0x37441ee87150676) (w 0x19cc2148e0d0a9a 0xca6131817d05be 0x1fa40768c53100d 0x1b3c34a832902fa))))) (q (q (q (q (w 0x150c0ee86530c0e 0x2ebc1578801038a 0xabc6a882af02fa 0x123c35c8dd2838b) (w 0x174418c86b48653 0x98c681833b0923 0x199428d88011022 0x7142a483290d9e)) (q (w 0x150c0ee8653055e 0x16ac80d8862838b 0x1ae4303850d0fe2 0x20042d5854303ba) (w 0x342c3f842af838a 0x16ac157817d0ff2 0x16ec0e288010b42 0xca62d58806855f))) (q (q (w 0x3b4629850d9002 0xabe0e282af0a22 0x77415790410e19 0x1faa157c1c50a86) (w 0x77415787d116b6 0x2d3c12e45e58a86 0x1fc4431825da0e6 0x9743fc45e98fae)) (q (w 0x15b42b489d70fbe 0x16ac2d085e906ae 0xabc0e285e5204a 0x150c0ee86b90c0e) (w 0x2a2c0ae425d8b76 0xc340d645e59886 0x37c464a80f701f2 0xd5c767856d0c8a)))) (q (q (q (w 0x16ec12e85110bca 0x361a12ec2af038a 0x1a0c4c38651054e 0x5744db856d190a) (w 0xd5c33285691936 0x41044e386cf1f6e 0x77432982af04ba 0x218a12ec1c50a86)) (q (w 0x275c2d58569198a 0x3eb435c85bb1196 0x123c0e2825d0a46 0x2cda0e2c54303ba) (w 0x9762a8854f09a2 0x3e4a153c53f102d 0xa9c3f4832d0a22 0x2ce2153c6b9100a))) (q (q (w 0xb6c4fa42af8eb6 0xb6c3f6430d838a 0xc344d681c489a3 0xd5c04683be861b) (w 0x179626585528a7f 0x17a642682cf1075 0x1bd641882cf1085 0x2812086c10d1db9)) (q (w 0x16ec69786b90996 0xea400a834e8e1b 0x1d247184715875a 0xea41ec87458e2a) (w 0xdb46aa47678aa6 0x184c1ee8dfa8edb 0x1d9e1b687668f07 0x1d9a3cfc30d0f9d)))))))) (q (q (q (q (q (q (q (w 0x3c4c3cf47678852 0x1e0e3c185528fdb 0x226a412c3570771 0x1746e148bd91b6) (w 0xdcc77a813716ee 0x268e03e8e1c9197 0x12524d6ceff0a9d 0x22c41249b391b6)) (q (w 0xd9420c88070f66 0x22f44d98d71038a 0x1ce24d6c9ad0aa2 0x125431e84630696) (w 0x22c098882506ca 0x27ec20f87b71062 0x26b4697883b1ae2 0x37cc3f681c503b2))) (q (q (w 0x153c26585510832 0x93c6fb434b8f3e 0x218c6f485d10682 0x4144658dfd0832) (w 0xdcc2a88df30262 0x20ee2a7867305be 0xd5c41281f90ae9 0xd9420c883b0b76)) (q (w 0x1e7c2a881c5117a 0x1d0424e483b9022 0x183412b8ebf0536 0x12762a8834104ba) (w 0x37f42588aab102d 0x227424a883b093a 0x37cc16f867311b6 0x200c3cf854f0aa2)))) (q (q (q (w 0xc340ae880f0696 0x4c3c087388697 0x4c409b849318b6 0x38c41e38719093b) (w 0x3acc258c51d0a42 0x183628e85210f06 0x183224ec71f0939 0x127624e851d166e)) (q (w 0x12c427082a71021 0x7140ec8543091e 0x1e7c1a585230fda 0x2bc0098730854f) (w 0x31e411882810212 0xa7c14d8131026e 0xa9c2a983411d7e 0x374c3cf81c503b2))) (q (q (w 0x15d2057c34b091e 0x38dc1ab81a10b92 0x146c3328805100e 0x2bc24e85d10ece) (w 0x7643f6879f0696 0x2a3c33982df038a 0x57440788030696 0x1fb440240af861a)) (q (w 0x71405782cf054f 0xf3a057c79f0306 0x1694421434b9f16 0x1694403449d909a) (w 0x138645588528963 0x18363ef85990fc1 0x1c7e4078fc9015d 0xc0c14588bb0ca1))))) (q (q (q (q (w 0x201a398c6651e32 0x3f3c47a47398b3e 0x3e2c1dd8407079e 0x1d9e1ab808d0a7e) (w 0x18323c0c4b11021 0x37a23c1c6850ece 0x5723cfc4631d0e 0x20ee7da87ed85aa)) (q (w 0x34bc47b907914f9 0x218a45dc5bb0d72 0x37f2465c88d0b3e 0x15446f983a1208e) (w 0xe862918b4f0a9e 0x20e641c859f1061 0x18bc10785d11fc9 0x93c5b98ecb0e82))) (q (q (w 0xcf41e3875b0832 0x2d3c2a88df30682 0x1d06291817d1dea 0xe846fe879f10b5) (w 0x2d3c2a785511be6 0x167c3eb43a18a46 0x1d041d081830fbe 0x20e418688bb1196)) (q (w 0xa9c05782df0ce6 0x64c79040af8b76 0x2bc1ab8ecf061b 0x20ec15381c5059e) (w 0x296a057c2a7038a 0x31e414f82810212 0x4da1d0c29b0262 0xe861d087419f22)))) (q (q (q (w 0x1fb2057c0af0e3d 0x71415380af059e 0x21247369050815f 0x21fc0ee8823207e) (w 0x3e342af41c5815e 0x23ec127851b1e72 0xc8419e817119d6 0x30cc33386570d8e)) (q (w 0x412440285030b76 0x3ce20eec1c50d8e 0x33ac19e824f02e2 0x2922153c6c70642) (w 0x210c3ea871f86da 0x2564153881b1096 0x4204471830f0686 0x199c51b8c4303ba))) (q (q (w 0x1b1c6328c330c8e 0x7162dd81c50a06 0x233a0eec0af1019 0x140c69585bb027a) (w 0x1c7c40342a78d8e 0x3fec83e479f8686 0x1fb43cf880e8fdb 0x191432388010f9e)) (q (w 0xa9c2dd8d2d1b16 0xa9e62181dd0a06 0x1e7c42d8ff10ff1 0x191c18788010f9e) (w 0xb442dd8d2d1b16 0x71462182a71726 0x7160ee86c70a06 0x11342dd83572031)))))) (q (q (q (q (q (w 0x123c0ee86c7038a 0x1eb42e38cca838b 0xa9e2818d3511fa 0x2f3a187c96f20b9) (w 0x36442b1905d19ea 0x2044836879f8a06 0x1fb64e388010f9e 0x200c0dd81971d31)) (q (w 0x204413189fd03d6 0x1ac38f8b9b07a6 0xb7c1b68db11002 0x7144e381dd0fda) (w 0xb4442647ed900e 0x1f8415388931cda 0x98c4b7879e854f 0x1d3a153c801054e))) (q (q (w 0x2e2409a834f18b6 0x2e6c1e987e902ea 0xa9c400806b0e3e 0x201c5c982df06da) (w 0x7740e289c70fda 0x18641eb8734854f 0x70412f871715fa 0xc7419183211c12)) (q (w 0x37a431b80371172 0x174c6da8aa50b12 0xdb4413882d080a 0x63c69c889a8f3f) (w 0x340c3e5863d0832 0x34c23f6ccff1b6a 0x16bc1a1856d0c96 0x1c7241dcdd10752)))) (q (q (q (w 0x18f42318465170e 0x146c44d88b118be 0x10b43e5818f0ab6 0x175441d84190846) (w 0x1c761b685030fda 0x108c0dd80171d31 0x1c7c5cd89fd03d6 0x1fb61b68db100d6)) (q (w 0x1f9a41dc18f0ab5 0x224c13187ed0e3a 0x54c0c3471d85be 0x44427683410186) (w 0x1be43848773042e 0x6ec1e38737168a 0x16246f48d0307ae 0x2bf43f68cff154a))) (q (q (w 0x204413184050ba6 0xdb43cf871d1cda 0x271c05782df0ce6 0x2b40f541118d76) (w 0x1da410a84310682 0xf5c62c8735168a 0x98c6f48afd1a06 0x217443180ad8ba6)) (q (w 0xa9c35d8111103a 0x7144e380af0ce6 0x3b7a088c80f03ba 0x3a8c0f541538c7e) (w 0x2d1439a82150ed2 0x2bf430c83d718b2 0xed20c3c5d31bd2 0xc3a10bc3bf0086))))) (q (q (q (q (w 0x191c820881104c6 0x20040ee8503146e 0x282a153c1c50222 0x337414d8fe3066e) (w 0x354c836855b0a36 0x224c71d800d005e 0x28dc23587e11222 0x54c3c5430f98a6)) (q (w 0x34017833b0536 0x13b647087e71c76 0x15cc34882211d21 0xa5c2768afd0b5e) (w 0x13b613183572082 0x2b437bc6f70fcd 0xb7c339830f09da 0x314c8208399015e))) (q (q (w 0x192c32383571f16 0x2b62818a3708d6 0x20441318187102d 0x77415386bb015a) (w 0x2bc33990411002 0x2b60888399038a 0x203a088c0410599 0x3c745ac40ad815a)) (q (w 0x37020c3c10b0642 0x63475241c588ca 0xc3e0ba83a0854f 0xdde08483771549) (w 0x140c47e86bb1995 0xe8669a85c90b8e 0x34d435d85c71fed 0x24cc3ea44ed8cca)))) (q (q (q (w 0xe842e488ab09da 0x13b60ee88171a6a 0x1a74384c6371b69 0x1b1c687471d8ba6) (w 0x382420c8eba8e6f 0x162428d80370ab6 0x21342e988e7154a 0xb541b68323063a)) (q (w 0xa6a3b4c80703b2 0x2bbc01886d9018a 0xd0c00a8d3108b6 0x156c20c83ad0752) (w 0x140c1b68e6f0a36 0x22ac08e8769100e 0x1cdc27687670a06 0x2bf208ec0ad03ba))) (q (q (w 0x1c5c12f87350b6a 0xdc0e0c1c11c12 0xdb42028aa50b12 0xc8c18e85d31bd2) (w 0x47608e87ce89db 0x1cdc42c87670fb9 0x21022dac7830b3e 0x1c7440846d985b6)) (q (w 0xb6c41847698642 0x13b6276871c8f07 0x1b643c187690bd2 0x4740ec87670742) (w 0x77439b80af0b6a 0x192c4c2411d815a 0x4743e745b5946e 0x2a9434c849a823b))))))) (q (q (q (q (q (q (w 0x16d22f4c10b16b2 0x3d0479546d98346 0x140c4498d350d76 0x20147268d568e3b) (w 0x1da628186bb0f5a 0x1df41d6871b1b7d 0x161c6e2852d0846 0x22c4577863d08c6)) (q (w 0x1da440b471b86da 0x377a3b4c1dd1156 0x314c7c58cf31fa6 0x140c35d880706ae) (w 0x77439b8769052e 0xeaa3b4c817015a 0x16121a3c34700c2 0x174c6f681c11f2a))) (q (q (w 0x95c4cf8f568efb 0xdcc3be81fd83fa 0x7023bec5d31bd2 0x22e429487838646) (w 0x16242c186371f7a 0xddc6f48ded0efa 0x1da467e88110ba6 0x77439b81d90ce6)) (q (w 0x1b5a3b4c11d015a 0x14b46e28779068e 0x2a9424d84630802 0xdb40858ad5142e) (w 0x175438d43479b62 0x14b61b68aa50bae 0x200c29682cf13e5 0x76405783470e3a)))) (q (q (q (w 0x200a296c1dd0e6e 0x314c37a471b8346 0x200c36c88068deb 0x14b60ee85030a5a) (w 0x20c43db844f1049 0x3e42da87f08db3 0x14c0bf86d90346 0x2ae4099813106ca)) (q (w 0x2e540e045b5954a 0xdcc24981fd1dae 0x1e0a0e0c5d31bd2 0x3ef445c8529063a) (w 0x7042c485830c6e 0xddc6f486f50b6a 0x61c40885d309da 0x76433987690a5a))) (q (q (w 0x2b40ee87370a06 0x354c1df411d823a 0x3e2c23589a3030f 0x4743428357146e) (w 0x2b40ee85030e6e 0x1e1a08ec80f015b 0xc8c19d41c18642 0x5d4532834083fb)) (q (w 0x29cc37043778fd2 0xa240e88e7689db 0x1fac0ba88b71036 0x1ffa296c0f91232) (w 0xac22dac10b1572 0x1b66348856b8ad6 0x2bc0ae83a101c1 0x165c4d440af823a))))) (q (q (q (q (w 0xd844ac86d9001a 0x191c327846b08d2 0x15a407988e3186a 0x3f0c39140e18a06) (w 0x1f3a1d0c5690b76 0x4740ee80af01c2 0xe8440083770deb 0x2bc4d4830b023a)) (q (w 0xddc3e743a183ba 0xc2c1d086c71002 0x4740ee80af01c2 0x1ac53281ea86ef) (w 0x271c0c988010f9e 0x194c1bb8d2d16ea 0x77405780e10a06 0x5d43f440e1823a))) (q (q (w 0x1bd42968ba106ef 0x77405780e101f2 0x772070c807023a 0x72c80640af815e) (w 0x11ac234800d12b2 0x41842b48b0b186a 0x9040fd40f381e6 0x28b41058add116a)) (q (w 0xe86146828b001a 0x1f3c296c1c10b69 0x5d460e45b58616 0x16d437ac7d50fde) (w 0x1bf4181830b145a 0x398c36c81a30ad2 0x1cc40798503059e 0x68c33183a103ba)))) (q (q (q (w 0x38483086fd015e 0x7ea1d0c11d0ad2 0x5e412787af00ea 0x1f34190833d0676) (w 0x68c14b82df0dee 0xb3c37a81cb0a5a 0x39c07c800d0396 0x1bf483087310742)) (q (w 0x3cc2b481a30cc6 0x4740ee80e1015e 0x354c1c483b481c3 0x314c7c580e7001a) (w 0x2bc0d581dd0a06 0x4740708c9b06ae 0x3863968268815f 0x157a079c5370941))) (q (q (w 0x119c250411d831a 0x12a4080813283bb 0x14b62f68b0e8743 0x11ea2dacbf90019) (w 0x181470246d991b6 0x181610283c9088a 0x3a9a37ac01303c9 0x22ac54841b18362)) (q (w 0x2d0237bc2d9100a 0xf6c2db46fd82fa 0x30841fb90708e3b 0x163c02781d28e5b) (w 0x1aec60047318b22 0xbcc0ac81488e6f 0x33a4251868f01a6 0x13dc2ae866708da)))))) (q (q (q (q (q (w 0x202a0a4c2df1016 0xb242c8415985be 0x132417980cc8ed3 0x13dc33384691616) (w 0x1574333868f1012 0xeb2066c14909ee 0x3a7209ac13517d2 0xa6c018806104fa)) (q (w 0x20220a4c131026e 0x5e454242f3815e 0x190414088e482f3 0x1de60328d7e8993) (w 0xb323bec17f0f65 0xb7c1794783809e 0x1e7e1bf84a08f0f 0x1eb620383e3079d))) (q (q (w 0x1ede2e98ed50d39 0x88e2b782230b15 0x16d23cfc5350f3d 0x10dc1bf8c071c2e) (w 0x132c74544378a6a 0x14d461847ed8f3e 0x22c629a8c9e9063 0x235a45ac5310199)) (q (w 0x49a418c8311696 0x12fc2a048b9800e 0x1a8245dc4a7094a 0x163a465c5250bb2) (w 0x1aca467c5f70716 0xc5e3608d49062e 0x23965658f6d0929 0x23de6368b6f0e49)))) (q (q (q (w 0x1b3a47dc5371dd5 0x244634986910cca 0x25be6a4804f17b1 0xf1a4cfc64f1945) (w 0x5459649a3899e 0x4dc23f847b0062 0x3e447949ad8262 0xa4409180dc9367)) (q (w 0x2e1419f40dd88de 0x211c16f884493eb 0x10b62168aea940b 0x16e6395879b0b71) (w 0x3c4250ec52311cd 0x2cfc24d4a2d8cba 0x32c0944a49954a 0x118c293889a8253))) (q (q (w 0xa7c0a2829a94b7 0xb7c0578866828b 0x29ce29e8b5494cb 0x2a2e29b88bf01e5) (w 0x2a3e23184ad0929 0x1c521eac3d907a9 0xf747124aa58c22 0x23a6474852a9583)) (q (w 0x363256ac5371895 0x142466b4aeb8cca 0x144e2898c9c9617 0x6fe0df83710b11) (w 0xe5258fc46108f5 0x293423d4b3f880e 0x2d3e1928bac9697 0x22961a285b11149))))) (q (q (q (q (w 0x12a25acc5a500dd 0x132c68d4b5b824e 0x30642c14b758a9e 0x14142464b778b0a) (w 0x2ebe29b895e970b 0x2ab42c88cad1575 0x14c427a855c97d3 0x301e2d789cc9803)) (q (w 0x29362748a4d1551 0x3066133817f0681 0x33aa4d9c5051365 0x27fe32c832113fe) (w 0x2292019c0330265 0x91c30148a589ca 0x153260ec5930b1e 0x88455e4c2189b6))) (q (q (w 0x118c75684948443 0x10a428e854c957b 0x30ce29a8cb49863 0x163a61ac5311969) (w 0x1914335866d13c6 0x278e3608c870bd6 0x223a62cc66b20e9 0x117423c4c5f8b52)) (q (w 0x33635d80cc993b 0xed44bcc979134d 0x3b942ec8aca993f 0x332e7258676998b) (w 0x3266bc0f10911 0x128c65a811b12ea 0x2a160c28a8492eb 0x154a66ec4db1131)))) (q (q (q (w 0x33ce2108ce989be 0x214a67ac38b0a59 0xd5c6914d0b94e2 0x34ae2de856c9a1f) (w 0x407a687cd0f12c9 0x10344ac4d2d84c6 0x119c60484a5096e 0x163c20984a09a63)) (q (w 0x103c20984a69a6b 0x4d603581349a73 0x2ac26a2cfa917ed 0x14047be4ab18716) (w 0x355460083ce9aab 0x8441a04acf959e 0x298e02c8a629803 0x59a6abc31911a1))) (q (q (w 0x52a6c3c0cb01a6 0x11ac5fd4d8b897a 0x36362d58e7e97f7 0x5ba6d9c79b0b6d) (w 0xd3a188c1690622 0x3b46cf4dbf87a6 0x37062988d1e9b3f 0x370e21e86c90ab1)) (q (w 0x335a6efc1770aa1 0x3b43ff4cd786b2 0x37de27e84869be3 0xd5c4b2864b0ae1) (w 0x2e160768b849bfb 0x387623580e7090d 0x2452726c20f053d 0x1b045c74915804e))))))))) (q (q (q (q (q (q (q (q (w 0x136c5db8552971f 0xf241e68516976f 0x39be0658d6a9cc7 0x132c27180eb090d) (w 0xd7465940eb88ea 0xf2c284809c9967 0x39de074813e813b 0xbea126c24d0151)) (q (w 0x1ac63a4e7f8822 0x3a46125820a9d17 0x158a74cc00701f9 0x89c7484e9d831a) (w 0x3a4617886350c66 0x6c2633c39118cd 0x99472b4ea38506 0x16a412d861a84cb))) (q (q (w 0x30de2228c3684b7 0x33c25184c10ca1 0x35432840cf8196 0x121c24484bb1a62) (w 0x33e2b48467019e 0x33a06ac5bd189d 0x34041ca40cf8012 0x10541264d319846)) (q (w 0x18402c86da849b 0x35244b783929d4b 0x101c45f88ac9d4f 0x192c4d34eb38816) (w 0x1c52767c96506ae 0x174c7664ed38e92 0x1a4430e868e9d9b 0xd5c5f783b49daf)))) (q (q (q (w 0x132c52e4edd9992 0x346c5b28a7c94bb 0x91c2c94edf88ce 0x17fc30183850ad2) (w 0x1cde29b87368bff 0x2dee2f8853d16f5 0xea2775cf050d3d 0x149420d869b07fa)) (q (w 0xebc01a837c9df7 0x106c2a6437d8752 0xe442524eff8a4a 0x30be0c18c2e9e0b) (w 0x209603e83831049 0x128c788c51b0aa1 0x3c862828ed09e3b 0x232249dc0ed1275))) (q (q (w 0x258c4af4f2981ee 0x14041e74963996e 0x3a660058e989e57 0x36fe1d68dbf0755) (w 0x2ffa797c53b13b1 0x1ae46064f318cd6 0x3564125899a981b 0x23ca6acc6650d62)) (q (w 0x3ce62338c7312c6 0x329a7a0c6b91ab1 0xc843db4f4f8642 0x3d9612586028f6f) (w 0x3db61ac8ab7174d 0x62c00480e90139 0x941f483629efb 0x1ab43368c989f1b))))) (q (q (q (q (w 0xfd43964c998c66 0xbc410d823c87eb 0x2ba423781268437 0x25f211ec5370942) (w 0x400a232c46308ca 0x2422396c9f90c76 0x3e4609b897d8026 0x2f8e1c9840d17c5)) (q (w 0x320a7c9c3890401 0x122c1f585cf0976 0x39c4aa856d034e 0x341ab8c9b08d6) (w 0x122e2b48f931f4e 0x24e443d8b33172d 0x20ac44a82630b4e 0x16fc16782d31122))) (q (q (w 0x15c42b783430b5e 0x122c4378569034e 0x82c23889888917 0x3d942c84989879e) (w 0x2cce80482c71266 0x2ee2373c2c90dcd 0x122e2b481a70916 0x734561824b0599)) (q (w 0xe4c5868b329773 0xb3420782f1079e 0x2c14485690b26 0x11bc2358647040e) (w 0x173a599c47101ae 0xf9c1b18fa59906 0xc0c15485710ade 0x81c00485692012)))) (q (q (q (w 0x11c4237846b0c8e 0xb1c59985909f53 0xe4a163c5691f52 0x2aec09183cf161a) (w 0x164c2c882cd081e 0x279c17c866f0016 0x15a414482c70ca2 0x3e92599c2070412)) (q (w 0x28d42b8856f07ce 0x2ccc37380e7055a 0x194453f86690cde 0xa242b48207058e) (w 0x194432b8676858f 0xac407380d10916 0x35a42b785af044e 0x15a40e6820b034e))) (q (q (w 0x122e16380090512 0x1aac2b785bf1ec9 0xb34328820b055a 0xa2406580d11772) (w 0x16442c9840f058e 0xac2334c5690916 0x1b9e0d3856f044e 0x21e253fc9b7179d)) (q (w 0x21b444188970daa 0x2b2c24d887c8dab 0x21ea441c80d1ba6 0x220e441886f14be) (w 0x371c4d383b10ab2 0x19c460283cb0982 0xe4c3288a7f0d96 0xb4c080812301ae)))))) (q (q (q (q (q (w 0x82c6d087231772 0x103c2e886690dce 0x122c2c9859106ca 0x15a4004800b058e) (w 0x267463a42c78512 0x20843ed87f510e6 0x82c2398b008917 0x28d42df83cd0562)) (q (w 0x6ac7d3856f0726 0x28fc2b64669800e 0x26a42dd8fd11dae 0x1341c78bb90c06) (w 0x3e4c0e885930b22 0x342b48d690512 0x2ee45c8499d858e 0x6ac7d38aaf146a))) (q (q (w 0xb441448569133a 0x20b42d58862933b 0x21c251fcb1100de 0x205436a8a3f1622) (w 0x74416683191016 0x40416782891f26 0x1436286806e947f 0x21ca36ac6d51012)) (q (w 0x20843ed88571d16 0xac452586d50fea 0x340d58fa7146a 0xb440808bb9147e) (w 0xa242b48883059e 0x204a36ac99d058e 0x3e9c40588090a1a 0x164c6a781d1001a)))) (q (q (q (w 0xb1c2b486d506ca 0x173c181820a8a1b 0x28d41af86e70562 0x3e9c33485710ade) (w 0x2b0c0e8800d0356 0xa242b485910b1e 0x26a47a84669858e 0x19942fc8933200e)) (q (w 0x15a46b4899d1b72 0xd8a36ac6690512 0x15bc0d589ed1f26 0x11cc1e585cf134e) (w 0xa242b489e70ca2 0x19a42f586d5058e 0x28d47c9800c9107 0x69c37385710052))) (q (q (w 0x267616382890ad2 0x15b430e861f0ab1 0x12fc25c83cb06c6 0x143417c865108e6) (w 0x13455d82d3059a 0x15a47c981d10b26 0x19a42e882c70512 0x220c10582c7001a)) (q (w 0x12e42ac4a3f933a 0x187c32883cf097e 0x173c17a85ed0c3a 0xb4c1af82b10a1a) (w 0x3e9c2b8856f146a 0x82c4418a3f0356 0x19a42e882890ad2 0xe4a169c99d0daa))))) (q (q (q (q (w 0x164c026800d1f4e 0xb4c0e685fb1772 0x19a416382890ad2 0x256469583ce85a7) (w 0xb3417c865108d2 0xa242c68393009a 0x15a45df8c470416 0x29ea17cc5ed05a6)) (q (w 0x14360e884bf92fe 0x15a416382f90b26 0x14342c842f985a6 0x143616982c70ad2) (w 0x69c37384830ae1 0x2aec35589330ca2 0x164c0268bb9059a 0xa242b484bf03a2))) (q (q (w 0xb4e28682d3058e 0xbe47c98fa70019 0xb1c2b4850d05a6 0x15a416384be85a7) (w 0x1ac2d583aa85f3 0x8061c882008a1b 0xf3c18185ed0b9d 0x27b41af82b10ade)) (q (w 0x19a62b4800d0052 0x287c334897f0ae1 0x163c0e6899d0416 0xbe416382890b26) (w 0x19a62b482d30402 0x73439186810b9d 0x287c236820b0ca2 0x28d41af82b1079e)))) (q (q (q (w 0x340d585710ade 0xbe41638289133a 0xe2c1c285690402 0x2742163c2d30cd2) (w 0x112c7f942d388da 0x19a61318a9e85f3 0x180a340c06f1015 0x1fa236ac671079a)) (q (w 0x31641e747239572 0xb7c41048838bee 0x564404497f903e 0x194435582cc933b) (w 0x27466eb880c8d57 0x15b251fc4db1695 0x188c1054a7b92b2 0x339c6d081a10c47))) (q (q (w 0x2b0e49c880894ff 0x2c066738c91189d 0x271c4148c5f10bd 0x20f403788349053) (w 0x20a41c88a951066 0xb64163800d0712 0x172c2b48a7b05aa 0xf3c2e5856f079e)) (q (w 0x7446d086230ad2 0x21e2311c00d009a 0x2c02414c86d05be 0x2b0c2454833858e) (w 0x2e41a1814b1166 0x15bc7e689c514a2 0x195454c8cad0d46 0x3fc239856905d2))))))) (q (q (q (q (q (q (w 0xfa41f383df058e 0xe241c883cf1066 0x188c00680490086 0x12142878e9881ff) (w 0x313a1f4c64f133e 0xfa416689330b96 0x74416380ff12b2 0x188c006804d079e)) (q (w 0xfa64ac8a7e81ff 0xa3c2b781a11e31 0x15a453f86ab07ce 0x3fc1f48473164a) (w 0xf3c0e88391009a 0x13f474c40ff801a 0xfa62348489090a 0x2392245c9911575))) (q (q (w 0x2b2c2bc87df0392 0x15e6037845d092a 0x182c20084ad1329 0xcec34f869d0466) (w 0x25dc32c867707ba 0x1a7e22283be8c47 0x19ec11883d71225 0x31b45b78341067a)) (q (w 0x313c6d68f628d57 0x18ec4c048338b76 0x38cc1ee8992906b 0x12b432c89770cee) (w 0x228420086590cf2 0x114c08e483d9622 0x217e0c68c7e823b 0xafa43cc9b31005)))) (q (q (q (w 0x3562459c2bd1e96 0x1ad24c8c50b0d76 0x264e32b86371952 0x265619d82110ced) (w 0x267e3ad84050b6d 0xf544e683d71ae9 0x1254231899e9367 0x1ca43958deb0f36)) (q (w 0x228411c8aca933f 0x29468208fb6938f 0x332056c5770159 0x142c64040cd8a66) (w 0x2c062368c3494ff 0x272599c53d1d65 0xe2c69a409d8012 0x1c7e2d1871e9697))) (q (q (w 0x3a425c8c59b1ab5 0x15a45f44bb98436 0x144e3328512979f 0xc5a5f4d0170fc5) (w 0xc7c4fa431792de 0xa6014906a93eb 0x2a9261ad0390625 0x16a475a460f8c1e)) (q (w 0x2dc11f80a88b53 0x11345c740a9817e 0x210c2cf884a847f 0x31662cc888a954b) (w 0xf640998d9714bd 0x317e49c845d08f6 0x317a63acfc9101d 0xfec4e44c7f93e6))))) (q (q (q (q (w 0x297c62f88a30006 0xfbc70f83109903 0x28605083109923 0x4ea188cc851e69) (w 0x245c22e8d8f1d7a 0x1bbc62c88908277 0xd0c1dd83891f82 0x37c0748939001a)) (q (w 0xb7c03782db0276 0x20fa09dc917011a 0x134455082db85b6 0x4ee09d891705be) (w 0x1bbc268c8ab1bf1 0x4ee48b82df0276 0x2a8648b8e3516f9 0x5c43fd8f450a89))) (q (q (w 0x134416d45458316 0xb7c09d85451542 0xb7c40a413b922e 0x3202268c6ef05b7) (w 0x24e423d84b307b2 0x15161cc845d1146 0x227e7e082cf113d 0x42c44f82c713e5)) (q (w 0x200c037891709a2 0x1f3a268c4d10a8a 0x205209dc4d10276 0x11e424a85291d3e) (w 0x272c0f783650686 0x134609d845d05be 0x1f543e98659195d 0x117416f84d10fca)))) (q (q (q (w 0x227e29487348a8b 0xf3c2bc8dcd0956 0x353c3f283810cb2 0x1e1416f854505aa) (w 0x7642d6878d0ec6 0xe6480e85770c0e 0x228e09d8f6100de 0x1f9c188c31113c5)) (q (w 0x278e75e81ee922f 0x15a47b088a3122e 0x242442948a38276 0x134616a84d11082) (w 0x15142bc8dcd113d 0xb7c3f287e70cb2 0x15142938578922f 0x13443f287e7122e))) (q (q (w 0x7b45ec44d185be 0x64c26881ed971e 0x1d8c3c2844d1146 0x181c0ec85ad0f1a) (w 0x15dc1cc806f0276 0x138442044d1a03a 0x3734293889e89c3 0x20fc41786591b4a)) (q (w 0x304006454585be 0x72c0e48c7f0af3 0x239241fc1a509a2 0x21444ef8e9f0a52) (w 0x117416f85451212 0xb3431d8a2e913f 0x297c08081091e7a 0xa3c060880308ba)))))) (q (q (q (q (q (w 0x82c1b2800d0ba2 0x2efc6a78b251f26 0x1e143c68569113e 0x1bc30381d90b5a) (w 0x2262147c5770732 0x245e42088a38dde 0x6940f6883f051e 0x113416f81930342)) (q (w 0x7b6268901d0276 0xa3e16f8b27122d 0x15a4147831109c1 0x4ec0f68f61203a) (w 0xc460858f98851f 0x12ac6e68f5f0e69 0xc4442883cf0cb2 0xb7c1b283810b1a))) (q (q (w 0x7cc1dc431188ba 0xc4422689390686 0x13440f68f61051e 0x181c0ec85ad0f1a) (w 0x15dc1cc806f0276 0x37347ac41ed8ad2 0x22ac42886591272 0xb7c2a281ed113e)) (q (w 0x16b43c687470f0a 0x1bc09d860703b2 0x134480e85770732 0x413c32141ed851e) (w 0x2c4452f83190202 0xb6c0f9c45d0cb2 0x72459283650ba2 0x1d8c14781ed1a9e)))) (q (q (q (w 0x1bc0ec85ad0f1a 0x15dc09d86070732 0x7cc6e68e4483db 0x12542948de90cb2) (w 0x16fc57a428f88ba 0xb7c14788148623 0x39e42d78c4e851f 0x117477785771c86)) (q (w 0x13462d78e848703 0x83470285d11e2d 0x3c2688575035a 0xe04293875b1392) (w 0x11341cc89390686 0x19646e681ed0276 0xb7c40a845d1dde 0xe061a980d483db))) (q (q (w 0x24e2270c1c10f9d 0x38ca2a2c0031392 0x190c175c54505d6 0x1cd43ad875d0f3a) (w 0x4ec30384e10ebe 0x373477784ab0aee 0x138622e83990cb2 0x13842a2c9370ab5)) (q (w 0x132c2748e430a36 0xe642a184ab08f6 0x37342bb813b089a 0x138622e8eef0cb2) (w 0x4ea2a2c5430a89 0xe0416d84e11906 0x15a409d81ed052e 0x1174269847a83db))))) (q (q (q (q (w 0xf3c642881689c3 0x1cc23a3c1ed0ad2 0x18be31785910476 0x1d1e09d83810e8d) (w 0x1d8e360866b20fd 0x7b409d8747102e 0x3714272847a83db 0x150c6d28a5f07f6)) (q (w 0x42c16f889908ba 0x4ea3a3c7e710a6 0x1684407478d93c6 0x1bc3c68801107f) (w 0x20123c6c1ed0f9e 0x1e363c6889f9dee 0x1bc2bd8dcb18bd 0x157a2bdc10b14be))) (q (q (w 0xd0c19f81711cd2 0x2bd412782190aea 0x1ac418c89330b7e 0x245e360866b0a66) (w 0x13a626584e90a89 0x1e7432186ef05d5 0x1d7c39a875b0eba 0x19646e68eef05d7)) (q (w 0x181c1cc845d111a 0xacc25581ed0276 0x3c3c55f45458f1a 0x1d763ad8f170e4e) (w 0x1bbc49bc1b71001 0x15143c6806f0b42 0x277e7438aca8a8b 0x245c16f85451029)))) (q (q (q (w 0x4ec226845d0f1a 0x286448487d28a8b 0x1e34377882e8f1b 0xd4c0fb83b906ca) (w 0x7de7b081a30326 0x4ec36084e10e8d 0x3bdc429474785b6 0x1f4e68483ce8f1b)) (q (w 0x4ec61b85450f1a 0x20bc3e987e6905f 0x1d1c2a2813b186e 0x27d474f88f68fa7) (w 0x1f0c2d6817f0f0a 0x369450b857b07f6 0x15ee22e806f0216 0x14e40bf891d0d65))) (q (q (w 0x15ec1e787b90be2 0xb6c2a281ed0f1a 0x1f3c1cc813b0c0e 0x1f4c127827703ee) (w 0x1d1c16d813b089a 0x206c77b87d083ef 0x26543ae41f783ee 0x227c3ea87df0642)) (q (w 0x19642708dcd1dde 0x4ec303845d03ee 0x212a0fbc2db03da 0x7dc2d087df1dee) (w 0x203a0fbc1ed00de 0x3d841e7457b83da 0x279457a85f10432 0x86615c844d0b7e)))))))) (q (q (q (q (q (q (q (w 0x16b637782cf1081 0x16840fb882d05b6 0x30da3a3c06f0af6 0x8643d48f6103ea) (w 0x151409d87471002 0x1bc2bd85a103ee 0x1b042d6882c83eb 0x1bc2bd85a103ea)) (q (w 0x7d60fb82db0276 0x7dc16786ef1005 0x1384175421985b6 0x117477786591b9a) (w 0xb3c2d08800859f 0x7dc159806f0432 0xe6409d860703ea 0x132c59141f585b6))) (q (q (w 0xd0c1a98479079e 0xd944e58f2713ae 0x4ec22e849513be 0x7d416d854503da) (w 0x113427441ed80de 0x146c0fa82db0276 0xd0c0f7880083ef 0x11740f681f708f2)) (q (w 0x1bc2d081f50276 0x8ec2c8413b8af6 0x27920f6c64513ce 0x1b042f587631f1e) (w 0x7ec46e86b083df 0xf3c00f866b0a66 0x10f42248363000e 0x16fc15b81a10c6a)))) (q (q (q (w 0x1b040f78c4304e6 0x7d62f5831683df 0x24cc0fa8739101d 0x1bc09d81ef091e) (w 0x1ce403741f588ea 0x14e4753880f0276 0x279a0fbc13b091e 0x17ac64386b32066)) (q (w 0x19ac35642198d82 0x1b0421e8449079e 0x242441c423b83ee 0x326215bc1930346) (w 0x1b0410c8c430476 0x1bc09d81ef03ee 0xadc621423b88ea 0xb3e037813b154a))) (q (q (w 0xbae3f8859f0ff1 0x117416f8aa91029 0xbae03782eb062f 0x28d42b88f8d02d9) (w 0xbdc27c8ced0c96 0x17c41e782eb05e2 0x17cc10581f70432 0x4ec23a81ef0476)) (q (w 0x8640fa82cf00de 0x4ec23a81ef03ee 0x7dc3608b1700de 0x4ec037847503de) (w 0x1b04224855882db 0x15d211dc1f702da 0x16f411d83e5056e 0x8646218aa502da))))) (q (q (q (q (w 0x11d40f781f503ee 0x22420b6c13b00de 0x201a0f7c8610b4a 0x5b440841f58276) (w 0x5b603781f50b4a 0x190a0fac5a51021 0x68c57f41f79c8a 0x7ca10cc5690cc6)) (q (w 0x353c59283650ba2 0x210c71c893883e7 0x2394777852703e6 0xb6c140863f08ba) (w 0x228a0f9c1cb005e 0x1744147423b85be 0x15dc6a78b2506ca 0xade293875a851f))) (q (q (w 0x190c3b28e2b11ca 0x210c42886591b9a 0xb7c11d81f3051e 0x7ce0e5857708ba) (w 0x1d944728eef056d 0x117432c8dcd0c86 0x9f40e582db0aee 0x205c09d816d03e6)) (q (w 0x11d410c880302da 0x1ba0f9c0070276 0x7cc400813b0652 0x7dc0628e3883e7) (w 0x11ec1ce84d314be 0x1bc6e6845d1272 0x123c6c188048433 0x20042b481f30276)))) (q (q (q (w 0x11746b1806f0b56 0x8620f9c13b100e 0x15dc22e8eef0cb2 0x5b440b41f383e6) (w 0x205409d880703e6 0x1bc2cf880f05be 0x332a09dc13b100e 0x136c33c416d8cb2)) (q (w 0x196c256867883e7 0x2f7475281368433 0xa3e2108ec08477 0x18402c8e930dc9) (w 0xc2c0b742b7826e 0x2c04842cf8a16 0xd6c2b840918012 0xbc608f800c85d7))) (q (q (w 0x21cc43f8a7110b1 0x3ec54e8ce71bfa 0x14b21cec1ab06c2 0xf3c4d384e9871e) (w 0x2fec1f58469001a 0x15162b4848d0912 0x15a469584e9079d 0x15ee29b8cb489d3)) (q (w 0x33822d6c6c718c9 0xec4317465b81ca 0x15a42c781ab0346 0x158a0d1cc4f189a) (w 0xec656888b1106e 0x18be16f80af10d1 0xe52331c4b311d1 0x156466984a10886)))))) (q (q (q (q (q (w 0x2b2a221c6470792 0x1ff21fcc3f907ee 0x1622056c7f3015a 0x158211cc2350472) (w 0xfac62746ef9666 0x16740dc87b68e73 0x1d760428e768e8f 0x30723b2c2ad1935)) (q (w 0xf2c23947858726 0x192c69189a70012 0x1ede1b08a9c8f1b 0x16843e9c1b9115d) (w 0x20b65858bee9037 0x20be23484f5146d 0x2fdc1e480071ea9 0x3e6a41cc569183a))) (q (q (w 0x2d12420c10b0a46 0xb1c401489f91c2 0x11a427a88e29147 0x117c2308e389163) (w 0x2bea46ec47f08f6 0xef2471c11b08de 0x2cdc67448e58706 0x3abc290851d078e)) (q (w 0x245e29189c691ef 0xe6e2a6839b0c31 0x161248ec18316d9 0xaf249cc5d7036a) (w 0x9d413749cb9502 0xe1c0448e5c84df 0x744c24275894e 0x27824c2c64b1a46)))) (q (q (q (w 0x35ea4ebc18309b6 0x136c64e49df82fa 0x27d620d855093c7 0x1e6c1e385b71cf1) (w 0x28be2d58b9a942f 0x357a4a5c0991295 0xf3a52fc38b0a6a 0x17ac3b186c10f4e)) (q (w 0x82c4f389c48f4f 0x12a42c686b4938b 0x2a0633286d08b1b 0xf1a550c0e92069) (w 0x1aac2a94aa587ea 0x3d045bd8a7c8d57 0x15341eb867495a3 0x26c05d4afb89be))) (q (q (w 0x2c8e18f86de95ff 0x392a12dc5b304b5 0x8a45734b278a3e 0x39cc5e982c095cf) (w 0x2cde19081b90b42 0x3da25b6c061075d 0x16c433b4b7d820e 0x2efe1e68f309737)) (q (w 0x11f2459c2851165 0x10447464bd3965a 0x15b43d683ba97bb 0x2b3629c8acc8f5b) (w 0x21d2564cac92045 0xfec2c14c3799b2 0x289e1ec8a269887 0xc840dc88350d39))))) (q (q (q (q (w 0x31660578814906b 0x30ce5808c33079d 0x1ac2623c569188d 0x13744374c5f8cd6) (w 0x2506363894098cb 0xeea1f8c5c107e1 0x3c140064c7f9eda 0x242e4858aaa9903)) (q (w 0x2efa64cc2851d45 0x56440a4c9d8a76 0x32be8018a289953 0x75a665c66b079d) (w 0xb7c4354ce18486 0x51c2014ce9815e 0x306a684c66b0a76 0xe1484c4c1b87b6))) (q (q (w 0xcd409f4d2b91de 0x14ec68f4d358eba 0x241628089049a9f 0x397a6adc3830769) (w 0x117c00a83d3020e 0x4c42a9813708c2 0x13744e98a570da6 0x138c0f146d382ee)) (q (w 0x14dc15c41e38536 0x357e2d78a4694af 0x21c26b1c13b1011 0x202a6b4c87d0276) (w 0x4ec3f94d759ac6 0x30ec56b4d7b8fea 0x37041e74ad783a2 0x360e2988c7a9877)))) (q (q (q (w 0x363e43a813b10d1 0x365e0b38d8b02dd 0x3a146d2c215053d 0x10cc6d385b69b5b) (w 0x138c3f9443387ae 0x2fbc2544da789b6 0x371e00d800c9b73 0x21ca6e5c62f10e9)) (q (w 0xd742e74a6594ca 0x37362b48ce70ade 0x313a4ecc9d914f5 0xd5c7d382ad0a8a) (w 0x162a2a2c5691936 0x173c1b1856f0356 0x73c1c983c9134e 0x1cc42c8858f040a))) (q (q (w 0x2e8442b4dd38ad2 0x60c432882106ae 0x128c26086709bd3 0x27b4148846f18e2) (w 0x35e46f48201156e 0x81c3e78a43102e 0x15b42b7858b0056 0xb5c16c86550c3a)) (q (w 0xb1c4018d89102a 0x13062b481630ba2 0x362640f8b4110d5 0x37a670b895510c9) (w 0x21dc6fccfed1041 0x15a47c9820110ae 0x26bc1b087389bfb 0x362439cc569208a))))))) (q (q (q (w 0xb5c6f48dfd001a 0x15a40b186a30d4e 0x150c26086550d9a 0xb1c4018a430306) (w 0x313c11289c4935f 0x21541ad82eb0f1a 0x1ce440f886b1fda 0x1b346d082d70ad2)) (q (w 0x290c2a184c10caa 0x26bc24782c71006 0x36260c18d88935f 0x37a616388031486) (w 0x20444008fed100d 0x37a44aa800d1f26 0x58c35182d7135e 0x130432a86cd0ad2))) (q (q (w 0x1ce400649af8a86 0x327a6f4c56912aa 0x205264fc38506b6 0x15a464f49af935e) (w 0x98c7ff87d6993f 0x1e340d489c49bfb 0x15a41ad82eb193e 0x327e6d082d7058e)) (q (w 0x375423890110f19 0x327c00682911c2e 0xb1c2e88de91bfa 0x15a40b186a30d4e) (w 0x150c32a86cd206e 0x26bc3e884c10fc2 0x3c6c2d705b2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,220453289377796),(12,7674638256168252850309),(17,98967322140813),(20,66498963746517840032841861),(25,21442154643463),(40,8191322753158112985223),(55,66527433515093),(57,689131017068421252),(72,900812294652584073),(74,9372026980363782176934),(78,8301958159064376705157),(80,5111711973283744732749792606847120),(84,62871743399174749788635270),(86,47152682302493003382161436),(87,139102516093015),(102,140204712927451),(103,1040451924875976851),(106,132506654974148),(108,100067639189659),(110,968374535534575763),(112,33852062992223840661471248),(113,99516339626118),(117,64383048216109430539526196),(121,1148541614467727558),(127,5172608729973542731650409788752004),(134,1787976884513071108),(136,7010587004608040738951),(140,100615582834820),(142,77380144799411771899355281),(148,963853893275656326),(154,4503227309700006360497964783501337),(157,123703179010133),(162,13154361397),(163,9224371956933029240979),(164,387349703685308441),(169,468430990323638319),(171,66498963579883003948712076),(172,16980295765),(174,1139537711398584407),(177,1121527164602957921),(178,66800826099900788803485832),(182,38388006967739144835907630),(185,85764121763857),(188,2751701009),(189,5756068777312087449624),(195,1013429776416276616),(209,72846562344937013403631797),(216,17531453724441157293981700),(219,12282306612),(222,468430989786751023),(223,4058752127207096115207),(224,1040401338749870105),(225,76171181955672715442585733),(226,51682885181459),(237,279253417023914025),(238,122060220833990),(241,68725986730013),(246,9408970011955728621740),(247,9298239987019668201577),(249,68727664812117),(250,131949516365897),(251,36876001039406278252265522),(254,8523218991),(256,1040455773166428295),(257,220455974060076),(265,8389173301),(267,114362699776135),(268,8389386331),(269,12819341489),(270,1035950524204638342),(272,8117346605888185802900),(273,1062973768954347661),(284,468430990793498671),(285,314466089934835932292681244690),(286,77077323003648562936610950),(287,9408924972110761762992),(292,7047444454062500708488),(294,16040190086),(301,4612194969170645196841),(302,15053052124237509427229),(306,4169432557562143907857),(311,132503634845841),(314,67103315993873461336522897),(319,222109872562208),(323,37480242588286357860892700),(327,436895898267099168),(329,1139534964633067667),(330,213856219611140),(339,8302034753246343700625),(343,4169369527510876217376),(346,2662693),(347,1842012383460196377),(348,9445881516150320717996),(355,15503646901),(357,5172633490890096238072543470485671),(359,76472859940697968619978892),(361,1139534965237276850),(365,8322211925),(367,16979255381),(373,124258304163973),(376,968358042658816132),(377,139096341798996),(380,68009641311112967805321352),(381,7674552683927042113669),(382,1153061707239088283),(386,139100905914525),(390,1474725),(391,391842307323961369),(392,9445818456958035165357),(393,138551150149788),(394,1490997),(395,5839167517),(403,571987392802971689),(404,109959283810345),(408,17047216310),(409,369324308247527443),(410,905307647540011140),(412,123705863905296),(419,311992325771687482215172071449),(421,1139527817539190980),(443,10469253145),(446,807168341448901064183173947460),(448,132506654974153),(461,5172633476378964512527236532404272),(462,554661519578065228371908173849),(464,8191322758108934250504),(472,77379554481079562739622033),(483,224306412503116),(490,468425493705203782),(500,8080633278769633886343),(502,1040449724912951443),(503,138554573168781),(504,76473450412175104293765260),(506,468430991934496847),(508,69827377635407),(511,38387453479846891496267846),(513,968384434159108228),(514,572019280922140745),(531,563003284902903825),(533,436900845800652817),(534,508963937396793361),(537,33853944704252141176717328),(538,33853465129440271045066768),(539,1013428127551529143),(545,633901168695811224612172914893),(562,2292127711867563191954186176897030),(581,76776087835077566113988807),(584,1148555358832025663),(590,8855337975369738035254),(600,109959283875945),(601,6376087637),(607,1017930625921990790),(608,9298280541963484061793),(612,382845554302279686),(616,15905841277),(624,68725584355413),(627,27203967257159742351622150),(628,1085494518420635783),(630,14942191480071398768646),(639,1139540462795194525),(646,4464440867097980248089),(649,1148557006959247517),(662,132506654990534),(663,4649007398023202455628),(671,959381083329470617),(674,1135034113986207925),(691,26106183779),(693,8744644003431160627348),(700,8993669139),(701,1148541614467727495),(703,1148557009912299708),(709,1062973768954380456),(710,5172633488774476053746941877870742),(715,1040455772629491847),(724,980486898678163469707078221865),(726,9335137998564702724284),(730,936859236700405894),(732,4575283464424686731308),(754,121502545084448),(756,38387232159450402956697625),(762,3320765255823653191724),(767,9372026984761090752713),(770,76775681912113108325081253),(774,8855473066865884733464),(775,802219301633099083632540696625),(785,69827377807422),(791,1139537157682937943),(813,120960574529683),(817,3542202751401538994252),(820,62125158670361),(832,117655865196629),(834,1080990367828877417),(847,1085480223628624008),(850,1157563659545469103),(853,4612122918174818156576),(873,436895896790343705),(874,76776087835077566113726638),(875,216055242866692),(876,6174711861),(877,218254266122244),(878,6509764616),(879,213858904293420),(880,222652312633348),(881,3318039),(882,224851335888900),(883,1017913033534840980),(884,21761550277852453192908804),(886,3350793),(887,77380661308245835431665824),(889,3252503),(890,3837138962656239099909),(891,2039961),(892,3350807),(893,109958746873937),(894,62128916865053),(896,3318043),(897,3350811),(898,77077913330979720920457388),(899,222105577119788),(900,4538394495273078022217),(902,1148557009374421024),(903,3252517),(905,3350821),(906,97926828689898649003040838),(908,3252519),(909,11342749748),(910,1639371844329447468),(911,3800421132488487018521),(912,216057927548972),(913,10469187606),(914,217707194990636),(915,213861052039244),(916,222105241501740),(917,224854020571180),(918,563012079385419817),(920,8781690634856698331304),(921,2271852728392916064217720206721040),(922,216060075294796),(923,77078356133924276428005582),(924,1135039062996590725),(925,59243416400319521383055493),(926,8254824484),(927,59926940893229),(928,29139205824517),(929,4422080338314117699579800034803847),(930,2109610787862593415526467190202438),(931,572019281995685929),(932,3252549),(933,53332488560657),(934,3318085),(936,4169432591649823129647),(938,3252551),(939,3318087),(941,222657145061452),(942,7416311779893550694533),(943,217709342736460),(944,27381252195),(945,1148550411634614491),(946,1040448625401307285),(947,1139527817203359897),(948,1071983720075288727),(949,3318097),(950,633902372972501819285100224537),(951,69827176546359),(954,3318109),(956,22541934731281),(958,9663946777),(959,3318111),(960,131954818097257),(961,7342659925882862485639),(962,628946084029563750630406291590),(963,16979533911),(964,238716071970914308),(965,238716071971201030),(966,9298280536462704296033),(967,1085491219550249096),(969,1085491218744410245),(971,3285357),(975,1013428127752904905),(976,8522967772538641768473),(979,1148550411634614478),(980,1148541615004664012),(981,140202833862860),(982,8338910220947939688584),(986,92368641335345),(987,118211795386501),(994,131951059410985),(1001,3837386676579804192790),(1014,8302030246898340274261),(1036,84116263829544),(1037,4464575975085928947734),(1042,7859249837935705792647),(1044,1139547059529613432),(1046,557140121105158536195325821085),(1047,123709756711113),(1048,9445746393866841956377),(1049,9335137995815655211208),(1050,572017632728244265),(1051,1013429776953229457),(1052,5152356033651396646854040734843048),(1053,8302034753246813429905),(1054,572025879669817406),(1055,126451958226985),(1056,38387195238940656766623769),(1071,77077913344508114605678737),(1084,1013428127953821748),(1089,77077839584555616085573810),(1101,463922444504809545),(1102,463924093772251215),(1103,37480722203628425615679529),(1104,69827377741886),(1105,15503646772),(1106,563012081533165641),(1107,69825297276990),(1108,110511187443849),(1109,450613),(1110,1148536116574019782),(1111,3837386676579804168214),(1112,1013430326977274009),(1113,88859811125186252303917062),(1114,1153060607929049303),(1115,47832447057945),(1116,819738705199775877),(1117,9371954913972309246102),(1118,463922444504735797),(1119,1153061708313116883),(1120,1153060609606951132),(1121,436896996301971481),(1122,572017629976780822),(1123,51682885394454),(1124,959353042293014660),(1125,572019281593229374),(1126,138003474981012),(1127,1148544913740849359),(1128,34088551882774),(1129,4649079440771954163756),(1130,6174728277),(1131,1013428127551529110),(1132,959382182841196677),(1133,679989),(1134,414377900197355526),(1135,1148557009912430812),(1136,3557138473),(1137,1148541614467260563),(1138,936862535436533895),(1139,4685981958111276752969),(1140,3542202753600629358668),(1141,9335137992517052792977),(1142,17114833145),(1143,1040449724912705683),(1144,572017632124526614),(1145,120960709206164),(1146,1139527817807634633),(1147,15053106176229332672544),(1148,1013428127148482695),(1149,1148557008301646014),(1150,1148557008301686972),(1151,4021858607171692167176),(1152,1139527817807241364),(1153,86321931657268),(1154,1013427027905683604),(1155,9445818456959310438560),(1156,3691421732),(1157,4685981958661636603974),(1158,391835709717291015),(1159,1153060609002799292),(1160,76473708756679523212951740),(1161,3320765255823988736044),(1162,98417364869254),(1163,572025878663061551),(1164,117110136283270),(1165,10469777441),(1166,563003285440167961),(1167,121510330744989),(1168,900782054391398432),(1169,968386633316499591),(1170,15089679859869974413318),(1171,105015844151461),(1172,9445872508950931939516),(1173,9445872508949925167261),(1174,959379434061930643),(1175,100617327526020),(1176,1071983718196240553),(1177,140200551833772),(1178,9297843613625530097688),(1179,12281348136),(1180,4169432591651031081001),(1181,8301994186211859808392),(1182,69825498669118),(1183,9335052421375286984858),(1184,9335137992517187403981),(1185,1139548159443697837),(1186,139103053660317),(1187,5704810549),(1188,9445872513899069612189),(1189,72845455256526777952116878),(1190,118207768879236),(1191,84122774044758),(1192,120960574455941),(1193,131406270963909),(1194,1126024165952250003),(1195,6715430092779323318406),(1196,119861063303365),(1197,1040449724912943272),(1198,572010484829126688),(1199,122060220833942),(1200,959379434061930644),(1201,999917329071644804),(1202,117112082866324),(1203,117108257235078),(1204,7416311777694326096017),(1205,62126568054816),(1206,572019278774345760),(1207,140203907670151),(1208,114362699776009),(1209,110514072592393),(1210,999917329072144537),(1211,8523849820),(1212,1135039062661013700),(1213,69822679744544),(1214,30240126607365),(1215,1139528367697362984),(1216,69822679760934),(1217,86321931657350),(1218,64383085325809398305849481),(1219,117112150016204),(1220,68311909785617108902969491),(1221,572010485164728352),(1222,1135039063399170237),(1223,139102516822221),(1224,1148557008301703325),(1225,77077212210552893074104390),(1226,68727664525357),(1227,572010484828921881),(1228,69825297047590),(1229,1153061709319880926),(1230,16980295892),(1231,2576135916889267167259876921819180),(1232,9408979020802975932597),(1233,15053106167432971141196),(1234,3320792278522472734724),(1235,1135039062660972740),(1236,139100905971886),(1237,8892402614600339529850),(1238,3394583758416938008601),(1239,9298280536462703992857),(1240,572010484829143110),(1241,4686036001855420047430),(1242,99517816225964),(1243,139103389196489),(1244,139103389196452),(1245,68725987008597),(1246,34088551882790),(1247,62871706505693199774892168),(1248,13825794191),(1249,954875284611965093),(1250,9408857406568660320428),(1251,69827377741871),(1252,3320765255824928448516),(1253,391851654649405462),(1254,69827377856604),(1255,69822679785510),(1256,123155772473377),(1257,53332018872349),(1258,139103388934308),(1259,4612194978517299568665),(1260,1139534965170151630),(1261,1148557009375518903),(1262,117108257234972),(1263,68725986951197),(1264,508960090381426720),(1265,563003285574426692),(1266,1153054011731607725),(1267,140204578291884),(1268,6509953049),(1269,508946892819054600),(1270,108312969494662),(1271,1080917243191697440),(1272,4169401049959085973529),(1273,100061396803607),(1274,436900846203641888),(1275,30240126844950),(1276,68727664943149),(1277,508960090515644448),(1278,4169292949822187552793),(1279,69827377897527),(1280,83015275585544),(1281,62128917299217),(1282,1139528367697477686),(1283,130300517498972),(1284,13221199957),(1285,69825297104947),(1286,1144052860663316653),(1287,1017903684128571477),(1288,16711606324),(1289,4685981954810124247065),(1290,436871705521209361),(1291,123315045791160495952724012),(1292,391859901523484697),(1293,117111948648584),(1294,4685981958111478079561),(1295,1017933926738911410),(1296,1040442028197036164),(1297,33854018585804027250196524),(1298,10133700633),(1299,68727664648261),(1300,4132561606655657492524),(1301,4132561614353581309996),(1302,4612240023311276949550),(1303,4464472393944773500953),(1304,68725986992196),(1305,108310284738645),(1306,1017930077441392789),(1307,120960574963913),(1308,4169432588350818664516),(1309,436899746758729745),(1310,1007669),(1311,8389402709),(1312,8389361717),(1313,68725986992181),(1314,4058752127206357917734),(1315,68726725247061),(1316,633902378358955601204949336086),(1317,103915996954781),(1318,8389304349),(1319,1157565308677881968),(1320,1080990365681393769),(1321,124258572673188),(1322,46733808017444),(1323,77380661380305078736838828),(1324,1747420847360221188),(1325,572013783632502857),(1326,122610378350624),(1327,8523409190181364228249),(1328,900799097895395409),(1329,328793011515498503),(1330,1139533865389334624),(1331,1153061709319880894),(1332,117651435364375),(1333,6509764630),(1334,6715317457704702353462),(1335,38387896282777701094899756),(1336,3800421132487614603289),(1337,140202699579596),(1338,124259109470341),(1339,69827377766485),(1340,1139532216055480524),(1341,1062973771504853198),(1342,139103053717710),(1343,9335137992517186986129),(1344,9482775009797043257568),(1345,9664471073),(1346,6509895697),(1347,16711360566),(1348,16711360565),(1349,9445881514501254865094),(1350,508960090515800137),(1351,51133398310982),(1352,16711360564),(1353,9445746397715198877729),(1354,1351733),(1355,76171182090802696644034728),(1356,1148554810150936802),(1357,141304358969440),(1358,118211795779732),(1359,3221463065),(1360,5903665252851260727429),(1361,3837251556495415623705),(1362,123314270987379752888311884),(1363,4169432575156477370376),(1364,68725181661213),(1365,572024230469492830),(1366,15503769766),(1367,117657945956485),(1368,1040455223410835663),(1369,123709756727494),(1370,118210789040275),(1371,118209782145156),(1372,1946361878),(1373,1144046262788087982),(1374,563009333156831302),(1375,38387490413869084560539692),(1376,32946770778245046251143196),(1377,14227791940),(1378,4058752127206894788649),(1379,554003234286264390),(1380,9445881522747591958688),(1381,69827377872990),(1382,9445881516150522241184),(1383,9445818456958974992544),(1384,9408979020803647135957),(1385,1071983720074371111),(1386,1148557009174143191),(1387,39715372125736616856288024749503807620),(1388,1035937873579024425),(1389,1153060609002856636),(1390,127008760733831),(1391,959382182505652377),(1392,572025879736934494),(1393,1153061708313157822),(1394,968391031027835033),(1395,130302598029444),(1396,1148541614467629206),(1397,140204713058492),(1398,9372026932528314458153),(1399,463918595878494230),(1400,68009493737162027396350088),(1401,4058752127208035786790),(1402,9445818463006959935664),(1403,65894131933376791251583111),(1404,1040445876621869191),(1405,563017030140936269),(1406,4686017992406793510960),(1407,62871706577752443885592718),(1408,123709756727431),(1409,1139540462862303355),(1410,1080961229026295973),(1411,702640708921819161),(1412,124258908258427),(1413,8302034745000006516893),(1414,132506319429833),(1415,15973802182),(1416,69827377872958),(1417,8892371098750474584199),(1418,9664012320),(1419,9445881516150320775340),(1420,309519165997544756919897989124),(1421,1080973869852729385),(1422,138004548583588),(1423,6174711827),(1424,9445818456959444811983),(1425,1751934893556162604),(1426,130857387352233),(1427,2576175538829759720132764454305838),(1428,4462657519994195737160312458649670),(1429,508960090381426713),(1430,3136320334185749331972),(1431,4169432588350818648072),(1432,1153061709319626942),(1433,1153061706769506511),(1434,1787959290313760772),(1435,67103315660587294345584681),(1436,222108932562976),(1437,138003139313814),(1438,257510570782376071020819980296),(1439,1035942826683719814),(1440,7583637536),(1441,3173083187703512612868),(1442,4575283472122610548780),(1443,572024230469156911),(1444,34088551653395),(1445,1040455773166649551),(1446,53332421550148),(1447,69826370822199),(1448,572010485097603104),(1449,572019281391763503),(1450,1148540514956067020),(1451,539798683504857145109157920908),(1452,544997683157966921),(1453,549710364954037452123342520454),(1454,3837386691973973729321),(1455,7674777890300112208007),(1456,1139527817807437981),(1457,1148557009912176828),(1458,1148536116574019785),(1459,14831755346),(1460,508960089911697440),(1461,328785314934104086),(1462,3837283095438514397189),(1463,8389361723),(1464,69827176046639),(1465,69825296998447),(1466,7933059328923166031904),(1467,807170154911494033511581073480),(1468,1040453574143418569),(1469,1148557009375387855),(1470,40135865606151),(1471,1148557009375445182),(1472,1139542110049312935),(1473,3837386676580274069545),(1474,1013427027301343385),(1475,468430992672219143),(1476,22542136057861),(1477,3837386691975785865248),(1478,105007051849766),(1479,9408924972110761820336),(1480,4685981958111545188425),(1481,1153060607123431581),(1482,8523595835),(1483,1071983720075550921),(1484,1148550411634532553),(1485,68727664943181),(1486,572024229395554336),(1487,8523309088),(1488,40134926139417),(1489,50583239319571),(1490,68725651152941),(1491,1040449725718405270),(1492,8117535783463230546077),(1493,118207567093831),(1494,69826370846779),(1495,1148541614467752086),(1496,1148557009375469789),(1497,9408979020803646873781),(1498,855784546460942375),(1499,563003285440143392),(1500,1153054009718202557),(1501,8389361755),(1502,222105241526313),(1503,9445881515601102094555),(1504,1148557009375109293),(1505,4648863265240792809516),(1506,1148548762098712766),(1507,968389382095954055),(1508,999917329072046230),(1509,38386863166017186210103340),(1510,9335115471767049961629),(1511,9187559539626619551910),(1512,116004651442244),(1513,3136297815087563980804),(1514,132505782591689),(1515,1153060609002537147),(1516,140203907670182),(1517,1824027674583752780),(1518,126457260597391),(1519,8523287566048020906046),(1520,7674750867053080666247),(1521,77078245336349749439611014),(1522,563003286044188704),(1523,68725987065885),(1524,1013393487498772504),(1525,8523395679381877997718),(1526,9297978721614351212598),(1527,981902929958609095),(1528,968391031363379333),(1529,1040453574143320214),(1530,968388282584014983),(1531,8523413684433464918150),(1532,114362699792517),(1533,117111143178387),(1534,3837386668332997222436),(1535,77380661420845722727334094),(1536,7315234848),(1537,923348437818286213),(1538,1144052860663341242),(1539,130300651741276),(1540,1040453574142902404),(1541,66498484090639526938181777),(1542,1148557009375371469),(1543,14631403599),(1544,17114800369),(1545,1144046262788169902),(1546,3837359659931050475552),(1547,391853301903335431),(1548,7583506449),(1549,4132561604457372418052),(1550,9372026980363782439110),(1551,2089231806845254059076751080964100),(1552,563003286044188752),(1553,140202431144134),(1554,631416522428858307262318084134),(1555,1076486768202145926),(1556,123709890928846),(1557,436900845800595473),(1558,53332622876701),(1559,69825498374169),(1560,4169401060405856100425),(1561,1013428127752880263),(1562,633902377990588220569183223964),(1563,77078356138419077612617814),(1564,999917328870596761),(1565,1013428127484444822),(1566,69521167673658758919274630),(1567,508963389319012425),(1568,572019281996005438),(1569,4058752127208774164559),(1570,434195),(1571,132506654777517),(1572,69826371108917),(1573,1148557009174143198),(1574,15839584420),(1575,15839584452),(1576,118211795796118),(1577,120960574890132),(1578,127006882062471),(1579,136905171460193),(1580,117106310848599),(1581,1842020078028251140),(1582,232759931426677612220204130308),(1583,1153061707239350462),(1584,120960709206212),(1585,1035925232349929606),(1586,9298113844446847803421),(1587,1040449725718257799),(1588,563003285842878496),(1589,4612194978516762697760),(1590,68725651120160),(1591,9445818456959444656288),(1592,137454457340082),(1593,120960574963845),(1594,131956831363177),(1595,53328260309014),(1596,3557138464),(1597,9445818456959444811977),(1598,990909029500035205),(1599,69823399142073764784038024),(1600,8523364151432485945476),(1601,8892371099301371805897),(1602,1148544913740783817),(1603,9445881521099398504670),(1604,8302025743298712903840),(1605,9445881514501254799550),(1606,9445881516150522241214),(1607,936859236700463237),(1608,623994324093756118122775158932),(1609,1040449724913057928),(1610,9335178530960543547549),(1611,2140029502325107499012),(1612,2029371555881054167044),(1613,127007888842916),(1614,9445881515601102069975),(1616,118211594543254),(1617,117112082899092),(1618,1148544913002610895),(1619,53330475032593),(1620,14362312789),(1621,69827377741879),(1622,17114800353),(1623,277331514832676017345067860009),(1624,572024230469492791),(1625,123709353992340),(1626,122060220809351),(1627,122060220833927),(1628,76775645023140106882039943),(1629,16712081633),(1630,9187519004481194483847),(1631,139104396001444),(1632,3557064723),(1633,40133852315665),(1634,4686036006805034360880),(1635,572025878663061559),(1636,1139528917520589001),(1637,140204578554060),(1638,1139528917520195737),(1639,1085481323140251784),(1640,1040442027995627655),(1641,138003609215111),(1642,4160987161),(1643,959382182840967301),(1644,1148557009375518910),(1645,572025879736934462),(1646,9372080965826292457557),(1647,9445881507354093740240),(1648,1035932929870848134),(1649,77380144857966262831538351),(1650,117111478452371),(1651,15503753380),(1652,1139542655241158743),(1653,8523276336),(1654,9408852908469007302810),(1655,6641530511650326749316),(1656,117111948648646),(1657,563003284903239712),(1658,132506655056079),(1659,7674750867053080682629),(1660,69822679760918),(1661,69822679785494),(1662,572004985123282969),(1663,508967238012313617),(1664,122060489285767),(1665,508967238012370985),(1666,1139543211976859805),(1667,1148557009375109277),(1668,631415919036265033522105000068),(1669,628928550730809070446285496345),(1670,1085485721992159433),(1671,7859218297892692459652),(1672,6510067741),(1673,64987400661665223802036359),(1674,9445881516149381390512),(1675,69521425950599287018160262),(1676,990910129817165977),(1677,120960709206217),(1678,824256599484973119),(1679,122060489285782),(1680,1139543211171717268),(1681,950367285595668612),(1682,1085491218744901768),(1683,117111478493331),(1684,1067415241073754160),(1685,69823399119555766512722052),(1686,508963385493471268),(1687,140204713058524),(1688,77077507502626044510847176),(1689,1148557009039925468),(1690,60754426100887967289737362),(1691,1466421),(1692,131406069620886),(1693,1139548160517439581),(1694,30829748465705265861550086),(1695,222109872660593),(1696,8522967772538641825847),(1697,8301958157414907936913),(1698,8523413684433464918167),(1699,8818579612809165349060),(1700,140203907670214),(1701,1153060607928680605),(1702,727940178971584252433408524294),(1703,140202431144086),(1704,10201341985),(1705,123709689569481),(1706,9445818456958840709280),(1707,105007051874326),(1708,1153061709319749852),(1709,936862535437025415),(1710,127008023060646),(1711,130300517253205),(1712,131957436235919),(1713,123709286195287),(1714,9408852905718818726041),(1715,22542136057873),(1716,9371959417022582866041),(1717,118211795820692),(1718,7583670304),(1719,468412297619251205),(1720,7584096273),(1721,130857387614409),(1722,123709421158521),(1723,1004372544080191591),(1724,572025879535558743),(1725,8301998720048258031644),(1726,9335137992515777699993),(1727,15944596463624),(1728,591805162583386717836973244550),(1729,77380144799410672321093833),(1730,10268082216),(1731,6936696433976968110220),(1732,8855392010867074301977),(1733,121508518387858),(1734,4464440855001540362265),(1735,8486515701484524347494),(1736,1153045214430617760),(1737,105181121517887267174752284),(1738,6509953053),(1739,56826376431345253139759244),(1740,1139543211977056432),(1741,9445818456959444263057),(1742,1139534415213011092),(1743,1013427028240867481),(1744,140203236188335),(1745,1837521980522930254),(1746,7315300397),(1747,954848891298914397),(1748,40134926082070),(1749,391853303446970393),(1750,69827377405997),(1751,47833453633555),(1752,463918595274121235),(1753,1837530227933806636),(1754,4058752127208774099017),(1755,119860794851527),(1756,67103426737417438858125462),(1757,1139543212782469326),(1758,9408924968811555397777),(1759,97926828689894800309157892),(1760,123709756727446),(1761,9187564039927511089359),(1762,4649011904371877331020),(1763,81923415285894),(1764,1148538315932745878),(1765,1139537163924217958),(1766,9298240004068071538852),(1767,9335061429123893952540),(1768,508966138500743209),(1769,5111761503278687556086030524661928),(1770,9482775003198496850098),(1771,85771571437601),(1772,1148557009912447198),(1773,9408852905719624155286),(1774,508963937866604583),(1775,436900846270390297),(1776,307043285955930541509908742220),(1777,122060220457095),(1778,122060220211335),(1779,1040455223679312073),(1780,76171551088749411239911558),(1781,38386900045993434027507756),(1782,483381),(1783,123709689569425),(1784,9371905340287721914396),(1785,53332622811168),(1786,16980582641),(1787,986405430476644500),(1788,616563962926165252148606713929),(1789,37480131907821365579317276),(1790,60451899299897103981289496),(1791,1144037465621504206),(1792,3837386691974174941191),(1793,16980582625),(1794,1085498366040055973),(1795,21762140573662811898560516),(1796,17531416839961858464342022),(1797,1783487578738401321),(1798,4169459613798484222000),(1799,9445872508952139899081),(1800,88520953921552),(1801,3837359664329499680836),(1802,4058752127205888040982),(1804,1153060609002700976),(1805,1639378441399410732),(1806,120960574726291),(1808,8191322730618124664967),(1809,999917329071923353),(1810,29017651170518961356374044),(1811,67103316016415098771914884),(1812,4686022496006420889679),(1814,103915929854108),(1815,1040455773166289031),(1816,1783478785128718412),(1818,68725181423645),(1819,9408965508355497320620),(1820,27203967239142594794635270),(1821,990909029500002437),(1822,391847256133115929),(1823,963883583378350217),(1824,130857387704455),(1827,463904850171043881),(1828,436899746758762513),(1829,37783101318059662709833774),(1830,3557171245),(1831,4464575966839121977352),(1832,4630945797),(1833,3320765255824928448565),(1834,4464621033075992297545),(1835,3837138962656239230993),(1836,3210048751038498021398),(1837,1787996129121157170),(1840,77379554490085665703985309),(1841,1135030266232430748),(1842,1139534415213011140),(1843,1139534415213011077),(1845,27203708975712865310138412),(1846,4685941425714160394281),(1847,968391031363133587),(1848,53330475089945),(1849,4685941425713019543593),(1850,131952670801969),(1852,68726725238869),(1853,1004372540053184550),(1854,463904850170945558),(1855,62871780468309880617443461),(1856,1035941177416278183),(1857,34156250045217882449068076),(1858,8523849836),(1860,572025879736934455),(1863,17531453733450004876681220),(1865,30238717452307),(1866,3959857188),(1867,572024229798330447),(1868,810733705035423879),(1869,314465485176787228646323568644),(1870,9445746396615687774353),(1872,8523726907),(1874,1787969185918369801),(1875,9408924972110023606472),(1876,7583809577),(1877,12818718761),(1878,68726725271643),(1880,8389492795),(1883,7583809581),(1884,4169459613797343174701),(1885,508967238012370989),(1887,6510067737),(1889,138544975372373),(1890,30829748429675369062522886),(1891,9445881521099398504638),(1892,4612235519711716900941),(1893,222109872152620),(1894,4685981958661636407358),(1895,9298239994171863146644),(1896,120960574529669),(1897,119989724897865631441428550),(1898,554003234286264358),(1900,12282175528),(1901,31435871762645741338026025),(1902,9335034404227595763913),(1903,1148557007630541001),(1904,53332018634781),(1905,47831507476487),(1906,508963938873499696),(1907,62126567923729),(1908,12839492374438441771036),(1909,110621398517234025747955790),(1910,441403896880578610),(1911,572025877991931983),(1912,12483657775),(1913,572025878663061566),(1914,436899197472735261),(1916,8389353557),(1917,38387896246746154290192452),(1918,123709890871453),(1919,572010485164662857),(1920,25692699257127271980384260),(1921,123709890199580),(1923,30240126869509),(1924,76471273520688934880198684),(1925,68725651382341),(1926,68726725247027),(1928,122602056712224),(1929,53332152868889),(1930,1080990367828746281),(1933,4685909891720541560857),(1934,7933045790086737297440),(1935,3221610535),(1936,123709353599109),(1937,68725986992210),(1938,508966138500735024),(1940,117108525670534),(1941,1013431426824708302),(1942,3959873568),(1943,9408979018604690989262),(1945,1842020079102066713),(1947,9335137992517053087797),(1948,122060556394709),(1949,1157565307067269232),(1951,572010484829167641),(1953,62126098341920),(1955,633902377325937933076073472041),(1956,139103322218702),(1958,117108257234996),(1959,572010482681323537),(1961,8523825199),(1962,76171182090807096301387908),(1963,572019282331631663),(1965,3800421130838347161625),(1966,1139542110183596189),(1968,132504910110884),(1969,139104396042404),(1971,8389492789),(1973,8486466154740724072582),(1974,8523364153085176357047),(1975,77077839584549018143350918),(1976,463918596079820822),(1977,46732801253381),(1978,623994324093756122520821670036),(1979,37782363340203724858834988),(1980,508960090381033489),(1981,77380661380295732351074477),(1982,1013422626637553797),(1983,11073413173),(1984,4169459613798484017169),(1985,222109871972384),(1986,1153060609606656157),(1987,102266461036689),(1988,34088014839825),(1989,139102919499972),(1990,116561655931021),(1992,247727118711201797),(1993,1040455772226904199),(1994,811061),(1995,1139523419156750481),(1998,15502729255),(1999,314465485176818752197870370822),(2000,29140145479686),(2001,1148557009375469774),(2003,124258304303237),(2005,75566055071188231870718099),(2007,47830903496723),(2008,140204713058529),(2009,126451958292585),(2012,77380661434357069687218333),(2013,1153061709319610556),(2015,1139543211977023664),(2018,9408979020801432281245),(2019,9445818463005819134127),(2021,1008892084880678937),(2022,1062973768954421416),(2026,77380661434356521609183406),(2027,594274089346039146732810502280),(2028,2751668241),(2029,7674732831760427630725),(2030,9445881507354093650080),(2031,572013781216305193),(2032,4685981960860659482665),(2035,62128916865049),(2036,53331213230105),(2037,591805162583386717836973244549),(2038,9187518942350196416553),(2039,222854899623056136559195734025),(2042,860291444757594268),(2044,626465972009548977187404972164),(2046,4169401049959085973511),(2047,4169459609948582707241),(2048,508967237542551593),(2050,122608030015634),(2051,117661972979867),(2053,3837251556495415623687),(2055,9187564039927510933664),(2057,16980582496),(2058,4899151889),(2059,1121520012474957848),(2064,29140413915141),(2066,85772108308513),(2067,69825498374173),(2068,127007083323527),(2069,463901001544704022),(2070,22541666271249),(2072,139102516387987),(2075,140204444541135),(2077,224857711657009),(2078,77380661434362018832048285),(2081,76473745587104629921317032),(2082,124259579633797),(2089,69827176570927),(2090,5963285945831363350983996258435077),(2092,69825095983126),(2093,3020234784),(2095,824249994830913561),(2097,69822545469446),(2098,11275214897),(2099,17046102048),(2100,17047142432),(2103,463901001746030614),(2107,110621398472192531379150926),(2109,12819284141),(2113,391843406298685448),(2114,77380661380312225092722871),(2115,83569393541149),(2116,436891499951816733),(2117,69822142816288),(2118,119860794826897),(2120,129756533653668)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2608124 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f443c68f931bf9 0xb5c16c89af0fc2 0x13042b481630ba2 0x11c62388c708983) (w 0x290c435478d8cd6 0x3fb443047d19122 0x9340b1482b9056 0x11524d7c0070ad2)) (q (w 0x26bc05c44558816 0x150c2b4816308aa 0x26be6d089c488ab 0xbac00e8c931015) (w 0x15a4260815d06b6 0x5744054c93858e 0x341f682c7193f 0x15a47c984c11926))) (q (q (w 0x1ed4530861687db 0x74582845588aa 0x313c67385af0046 0xb1c7fc81630ba2) (w 0x8e2b484c105ae 0x27542d7827908a9 0x27b400f80250ade 0x12a47fc846f0046)) (q (w 0x73416483c90826 0x58c2e88593183a 0x80416382d70982 0x419430b40238ad2) (w 0x8142c585af0df6 0x58c2e880231576 0x8e16382d70ad2 0x964bf8fed10ad)))) (q (q (q (w 0xb5c01288ed0045 0xb1c260815d07da 0x21747f488268047 0xb2469c402585ae) (w 0x23b40128d5d0bfe 0x57401188770fc2 0x13042b48163058e 0x8e40282d9100a)) (q (w 0x9616b8df910ad 0x321f6c2d72085 0x19f43418955208a 0x2d2c30182050b16) (w 0xb5c32a820108ce 0x21da22ac569058e 0xb1c260815d004a 0x944768454804b))) (q (q (w 0xb1c01182d907da 0x2014260856902c6 0x8e40284c11bea 0x27b4148846f18e1) (w 0x1e12012c5690402 0x8940d683c9000e 0x15a46278ce7134e 0xb1c1868ce682c7)) (q (w 0x2aec1028a968523 0x127c1e78dd505a6 0xb141648aad0716 0x1da416385690caa) (w 0xa442b48ab706be 0xb4c6e086cc858b 0xc361af83ce8593 0x81c33886c50a81))))) (q (q (q (q (w 0x11bc1f386510b16 0xc3400683631812 0x195416182c912b2 0xb1414882c70402) (w 0xe2c54c8591172e 0x2aea164c5690b1e 0x941028b3b0d46 0xb1c2b4856f0b16)) (q (w 0x81455d40258caa 0x1b146568a97183a 0x34e401283e7101a 0xa4416282c90caa) (w 0x201401182c70ad2 0x207c55487ea804b 0x21ac55487fa8523 0x5c40c682911682))) (q (q (w 0x247aa8ad70176 0x37a4328845b08e6 0x315416183cd082a 0x2f3c3018c130daa) (w 0x814103821f1576 0x1b1440a83ef152e 0x195416382d90ad2 0x21cc0ae86cc8523)) (q (w 0xa461f38290858b 0x2ec0b881370f9d 0x3d541de8ad700a6 0x31541e484151bd2) (w 0x2f3c3018c130daa 0xac10282071576 0x3f342b7858b0446 0x15a416286c50522)))) (q (q (q (w 0x2a6c16382d90caa 0x26bc0b142238caa 0xf2c1f18473077e 0x242b489a70e72) (w 0x313c11281ad003a 0x21ca0b1cce7058e 0x2b0a148c15d0d8a 0x3d52162c34306ae)) (q (w 0x19446f484730012 0xf3454b82070ce2 0x202c16283930792 0x163c54c81d10586) (w 0xa440b182230b22 0xb1c2b482d90caa 0x88e5068c7082c7 0xa4640482df10e5))) (q (q (w 0x2014011802502c5 0x19bc25c8c70804b 0x9465d880c82c7 0x8e40282d70046) (w 0x158a012cbdb04fd 0x192c6a242c38896 0xe2c29a8ab1094e 0x1fcc16f87f4858b)) (q (w 0xb2655b8c80858f 0x10a478e810116d5 0xfb6271867a8727 0x5ba22ac5eb15c5) (w 0x247c63944739496 0x17b41c585948973 0x162e16f8ec28983 0x1041de86211825)))))) (q (q (q (q (q (w 0xacc5568bf7048e 0x3a7230bc5690046 0x3ec17146218a16 0x1ca171ce3b091a) (w 0x2562039c13f1542 0xb74401466f8a62 0x16544a983bc8dab 0x6bc5f546fb8776)) (q (w 0x1da667d89cf0202 0xacc3988abb0c2d 0x1e1632a85690046 0x1ed615e8c990581) (w 0x180e10286030e61 0x76a3f5c5f71915 0xbc460441db84fa 0x3644299883685e3))) (q (q (w 0x30222aec55d0ac6 0x256a178c2f10236 0x37da40fc0230566 0xc840ed482788d2) (w 0x20de21489de83b7 0x25562fc89b51ba9 0x1f3a4adcadd15f1 0x23b440a497f8dee)) (q (w 0x26d635b8d58935f 0x11c240fc2dd103d 0xf3c0068667051a 0x1e144db90290bf6) (w 0xb742b48c571f4e 0x207c14888ed1bea 0x3622238c6550d8a 0x1e8440b8c111376)))) (q (q (q (w 0x200c16e897f0046 0x339c15482fe8bf7 0xf3c37383530416 0x1aa43c6900701a2) (w 0x15a46ea85f90d46 0x17bc4c440d1851a 0x3443668c470702 0x345fb828d081e)) (q (w 0x15a47d380230566 0x256c20c891c81a3 0x21942b48c5701a2 0xb744bf85430bf6) (w 0x200c23888150caa 0x11c630b8b0e81a3 0x17ee1b28a191011 0x11c230bcd5317f1))) (q (q (w 0xb744bf80230bf6 0x2a6c40186551016 0x200c40f865501a2 0xc8473a833e81a3) (w 0x11ac32584be8bf7 0xe2456e83ba8d53 0x1e364bb88148f0b 0x192c24087850d51)) (q (w 0xd5c48c84888d53 0x11621c4c6a90712 0xed41dd83e100ee 0x195435b85448d53) (w 0xe2432a82dd08e2 0x1bea1c4c80301a2 0xb8a238c03f0096 0x254c2c742e386b2))))) (q (q (q (q (w 0x121c246864b08d2 0xb8c5108cf10eca 0xacc06883891c3a 0x34640182dd0046) (w 0x387400680fb12a1 0x19f430e86cc81f7 0xab46ea8c710ade 0x15a432a8487054a)) (q (w 0x17b44ac84e885c7 0x193c241856a86b3 0x12341568ce68713 0xc0c1c4869089d3) (w 0x1b9c441820b0d9a 0xd64274848306ba 0xb8c323864f08d2 0x15a45878aad039e))) (q (q (w 0x13a20e7c0fb0caa 0x73c1c7846912b2 0xb8c2c8435981f6 0x73c02783590ad2) (w 0xab46e640fb81f6 0x2f3c2348205090e 0x12fc1c7804f12b2 0x13a465d8e1d0ad2)) (q (w 0x88c6e641cf9c06 0x88e24382ad054a 0x17ea152c7430bf5 0x1b9c13c82a5031a) (w 0x5c4111864f0906 0xf342cb840b0ab6 0x73c60e8b0f1972 0x2b747018cad102e)))) (q (q (q (w 0x15a425f84e906ba 0x32ec16e8e1d0046 0x301207dc80301f6 0xa343988c710412) (w 0x8c159800d1b02 0x1df415241cf8ad2 0x8c13c80a31fae 0x88e2b48add12fe)) (q (w 0x8a405b877d0bf5 0x105411181a70ade 0x73c2cb8e4115ba 0x269c24089591562) (w 0x155c40b85690e72 0x25fc01186bf0aaa 0x140427a8cbb05ba 0x73e32a85030a0a))) (q (q (w 0x73c44086690fed 0xa8c638422392fe 0x1a0c627856f0902 0x29ea114c5690cfe) (w 0x2554441846907d6 0x69e2b481a70546 0x3fb441583ed0fe1 0xb8e0359082854b)) (q (w 0x8c152885d10ee 0x69c2b785af12fe 0x60c62b82290ad2 0xa3463841a792fe) (w 0x69c65b8467001a 0x88c62b86a70d46 0x73c3668e6305ba 0x200432a82290e72))))))) (q (q (q (q (q (q (w 0xa8c0b141a785ba 0x18746268a7b0416 0x58e62385690bde 0x1af440b84cb0f19) (w 0x3ec0d38df50caa 0x31c20d3c80301a2 0x824146846b180a 0x17b47208731001a)) (q (w 0xacc411839d079e 0x88e2b4897f0046 0x88c62b85ed02c5 0x73c16e86550d7a) (w 0x1b3481b895882c7 0x58c2b48655134e 0x69c28884fd0a1e 0x34440180fb039e))) (q (q (w 0x58e0c682c281f7 0x3d520d3c18d0761 0x73e2b48dd31fd6 0x25fc40a89d71019) (w 0x88c7f688668447 0x200c16e80fb1002 0x21dc0c182e28447 0x8c4bf82231102)) (q (w 0x88e40182dd1002 0xcfc1e885211cd5 0x31a4796854f1ada 0x60c26d8263039e) (w 0x216442e885710aa 0xacc4bf88150446 0x34407d88010046 0x21520e7c80305ba)))) (q (q (q (w 0x21da111c8571e36 0x3fb443542299fda 0x205c111822905be 0x25fc0e7829111da) (w 0x34407d88010046 0x1dba0e7c80305ba 0x8c1598dd30ba2 0x34407d88150cb2)) (q (w 0x32b440b8e0305ba 0x129a0e7c803039e 0x255c6ea42239a8a 0xc346734229893e) (w 0x353c60482918356 0xe4411442a5a06e 0x2a643538223054a 0xacc16e897f0256))) (q (q (w 0x88e2b486550046 0x31c4352848b0e61 0x34713828d08de 0xb1432a8dc10522) (w 0x32f416e80230566 0x82439842298ad2 0xf2c638848b0ce2 0x15a40068f55051a)) (q (w 0x82601182b31072 0x15bc1e586030b9d 0x127c10481ab0522 0x20e41628cbd0452) (w 0xacc2b482230d9a 0x34432a82dd0046 0x73e0e7880301f6 0x207442e8a1310b1))))) (q (q (q (q (w 0x1a82104c02312fe 0xc845b581030476 0x21ac14782238306 0x315c0c18fed0ba2) (w 0x1954362820912fe 0x200c16e80d101f6 0x73c47688170046 0x8a632f88e88413)) (q (w 0x195436282091019 0x200c16e8801039e 0x201c1118800839f 0x31340d5836307a2) (w 0x315c2e8861d189e 0x205c01182dd12fe 0x32ec40686550d7a 0x73c07d880301a2))) (q (q (w 0x17dc29e899a81a3 0x73e2ec8e4a81f7 0x158a104c297193d 0x8b404a42239e92) (w 0x8b62bb81af1d8a 0x8e06888ab0045 0x19da068c1631fb9 0x8c40741638e7e)) (q (w 0xa46282865a8477 0x2c1a152ce891009 0x20bc0c342c382ea 0x354c472418786ae) (w 0x6e469642c5879e 0xd6618d8b2285bb 0xe3e0118533177d 0x29f41cec95918c1)))) (q (q (q (w 0x22b4207899a8763 0x14842a643eb8a7a 0x195c50343ed883e 0x121a240c6ad0c62) (w 0x2592241c0ed0a1e 0x191c244448b81da 0xdfe1bf8d128913 0x3ab2274cde70c2d)) (q (w 0x23122a2c72b1b66 0x3e440145558642 0x165e29a8dc28ad7 0x1aba2f6c4491281) (w 0x27d22fdc5f319c6 0xd7424646038a42 0x19ea30ec0ed0a1e 0x14ec69846318b62))) (q (q (w 0xa344014669879a 0x8c463c85f4851b 0x153a338c33d0682 0x19040b1467d899e) (w 0x3e607c847282c7 0x26cc24d8daf1d35 0x176c5b8861888e7 0x11cc1d187890937)) (q (w 0x101402c865913f2 0x167c2f444738b4a 0x85457e45e986da 0x1a0e0ba8c788cff) (w 0xd0433b820f0e79 0x108c1d746a59802 0x31424c46a7944e 0x1b6c11c846503ee)))))) (q (q (q (q (q (w 0x16a476483a3074e 0x16ac2ed8b470936 0x18c02d84050cb2 0x396a0b6c40502da) (w 0x1ca439286e1018a 0x271c24b83a304b6 0x118c293849511ce 0x18c02d865902da)) (q (w 0x7de15681fa82db 0x41c08180110dc1 0x2ce4098813702aa 0xbb45e1401182ea) (w 0x4454f833d04ae 0x460ba81511ada 0x200a0a8c3071005 0xac44014155833e))) (q (q (w 0x3f614b80fc833f 0x200a07ac0f51005 0x3bc40140e781ce 0xaae155880281df) (w 0x200a156c2ad1005 0xa2440142b185a2 0xa8615088028513 0x200a151c2a31005)) (q (w 0xc04401428b8516 0xc06181880285a3 0xba20d5c1ab1005 0xa5c17242e9852e) (w 0x6b614b81ac85cb 0x200a181c2970625 0xc2c40142a98552 0xc261848802860f)))) (q (q (q (w 0x362185ca4b1005 0x2b7c40140d9852e 0x119657288028627 0x200a24bc9a91005) (w 0x2ecc401449996c2 0x1abe5e088028b53 0x200a35ecba91005 0x2e0440146c591b2)) (q (w 0x1cc648c88028df7 0x200a39cc9491005 0x341c40140e381c6 0x1cfe14b8d228e7b) (w 0x200a3a1cbf11005 0x341440147659a32 0x1e865c988028f0b 0x200a40ec2971c59))) (q (q (w 0x1c14401481f9e12 0x20ae7d388028e0b 0x200a41cc2971869 0xa5c7fa48839342) (w 0x57614b815c915b 0x200a462c29719dd 0x12fc40148d997f6 0x28614b80a0897f)) (q (w 0xfa2373c6e71005 0xa5c74c43e9852e 0x246614b8c9091cb 0x200a458c8b11005) (w 0xb3c40141a38346 0x250614b8984859f 0x200a14bc2971a1d 0xe244014949988e))))) (q (q (q (q (w 0x3e607c88028713 0x29520fbc1f71005 0x21a2401c0150026 0xbaa436c86d0046) (w 0x100447442eb8ad2 0x254632c869d1142 0xa7a4a9cd6f1631 0x169421649559ee6)) (q (w 0x7a456983ac92af 0x2626074873a930b 0x9f415f83271d1d 0x18d41ef8574864f) (w 0xc9419343df8b7a 0xc960cb8195137a 0xc9e35a8a810d65 0x191432582cb0b29))) (q (q (w 0x14f446785f71262 0xb7c43a42cb8716 0x3794162459590da 0xf2445a8537047a) (w 0x2b5435d8737081e 0x19b41458650847b 0xa2c168819e858b 0x354c6f38bbe85a3)) (q (w 0xf2629b856118de 0x1cc425f864b12c9 0x23641da83bf0086 0xe1467b8d2a897f) (w 0x12843258c849263 0x137c318499b870a 0x268663e88c88c63 0x26a629984f910bd)))) (q (q (q (w 0x1b6a4ddc46716c9 0xc74392890d1f5e 0x344482d908b1712 0x346c43149d582fa) (w 0x11ac4728dc693bf 0x27b651b818718a6 0x49a4facbe118a1 0x2fbc2524a078196)) (q (w 0x283661981271b82 0x13d41e78e6f11ad 0x371a509cd1b0a02 0xd5c4b283b71bca) (w 0x354c5f7853508ce 0x346c28084f5079e 0x141c5f74a139426 0x151455f4a1989ee))) (q (q (w 0xaf42c082831366 0x228458885e10582 0x86456045458b3e 0x1ab2510c9771d0a) (w 0x2832513c66b0a76 0x16b2506c64f051a 0x37044ac45ad8b76 0x292e2338e651942)) (q (w 0x129a530c5ff1ae5 0x14dc3774a7b8272 0x23fe0ca88fe8ddf 0x19dc540c3dd0b6d) (w 0x2e744894a978cf2 0x2a6e02b81ea9533 0xefa54fc71b0ae9 0x126c5934aa197aa)))))))) (q (q (q (q (q (q (q (w 0x299c10d862c9553 0xe414281128437 0x16845c189810582 0x1c9451186f30372) (w 0x2a04758462d8642 0x22a450d46f383fe 0xf8428b4a1b9a4e 0x1e2c31f893894cf)) (q (w 0x220449cc8e10536 0x1d42540c82310fe 0xd5c3d6425384a6 0x349c45484690c96) (w 0x24e443b47519436 0x398c0578dcb1042 0x39223d6c3e108b2 0x22443e487fd085e))) (q (q (w 0xe0c53e8a811482 0xbc26587ad076e 0x14046a98af6885f 0x1ec51b8357105e) (w 0x1d4466b8d27001a 0x208621d8b5e8f5b 0x205449cc1e30fd1 0x10bc4108a7d1502)) (q (w 0x299a217c07b005e 0x129c1db8a7d096e 0x1ec08f838706fe 0x286c528842e9437) (w 0x2d40d080a2885f 0xcc417f8f8703f6 0x1b441818bbf027a 0x12dc25e84bb0c9a)))) (q (q (q (w 0x13c0248459134e 0xeec73183e114ce 0x10bc16a87670a7e 0x33444b283130ca6) (w 0x349c00687ad00f6 0x1d442458a3719ae 0x1bdc409404986ae 0xefa024c0490147)) (q (w 0x375c2a9413d866a 0x132c245880d05ab 0x4f4228844d0832 0x1d4451b8d2719ae) (w 0x1ec2024c3570092 0x1f9209ec7cd1476 0x1f72181c7c91afe 0xc4e3fb87c11afe))) (q (q (w 0xc0a0bdc17b0aa5 0x4f4029804903c6 0x10e41e784fb0626 0x10641f0844d08a2) (w 0xd5c1dd83b500a6 0x1fba09ec4cb0092 0x2454638430383c6 0x145c23484bb12ca)) (q (w 0x398c1cb8c9b0702 0x150c09e848f015e 0x154c4b981368627 0xd5c664834a8663) (w 0x5dc19843359a1a 0x78c19a87e50663 0x132c02483570fd2 0x1fd419887da8697))))) (q (q (q (q (w 0x1241ab83130696 0x140c53243138996 0xe5c54a8c9a8663 0xc4c198813d1cc6) (w 0x22c3be81368697 0x10be2b48c828703 0x7e670281f90359 0x18ca1c0c0530701)) (q (w 0x2ea059c5610166 0x23c05986270aae 0x7e42ba8ae70702 0x11346a3821d0092) (w 0x10bc1cb841106ae 0xd2c3c7882f0a02 0x25044b2408f827a 0x2ce1ab80870036))) (q (q (w 0x1e3c059808f0f9d 0x3d82047c0490696 0x7e625b8517152a 0x35ac05988c512be) (w 0x23c5098049066a 0x35ac065895e843b 0x289c74288868697 0x15d42d7861f0c4a)) (q (w 0x12dc1a5800d004e 0x221410e83bf14ce 0x23c6b58a13066a 0x204a047c3570626) (w 0xefc2ba86250caa 0x35ac1ab801b004e 0x9c46284a2804f 0x9e2338d6b0092)))) (q (q (q (w 0x9c509833503f1 0x23c4094027811e 0x16ec361862a811f 0xecc2078cbb1cc6) (w 0x23c0118f6b072e 0x9e1ab813d004e 0x1f4586878f0a2d 0x259469082970c96)) (q (w 0x9c00388e507d2 0x3f2013c04906ae 0x1234325846b208a 0x1241ab8027090a) (w 0x1f466783ce804f 0x11a439f800d161a 0x1214768865b0c96 0x2092047c02706ae))) (q (q (w 0xf3c39f800d0872 0x356a07ec35708d6 0x259209ec3cf0872 0x13f409e80fd1192) (w 0xd5c013808f0a1e 0x3f40598aa081fb 0xd5c013808f09fa 0x4f4415800c804f)) (q (w 0x25844b288270c96 0xd5c01388d90ad6 0x9c46c800c811f 0x111410b40b386ae) (w 0x192c36240fd827a 0x3f4059413d9056 0x2ce013813d06ae 0x208a07ec17b0fb9)))))) (q (q (q (q (q (w 0xb543fb87c10ef2 0x23c024841901fa 0x85c22884cb105e 0x121446c813d001a) (w 0x2cc2348357004e 0x27cc534884682f7 0x2a7c31481f683f3 0x85c021804f02f6)) (q (w 0x259446c813d001a 0xd5c01380b308d2 0x5cc6eb87c0809f 0x14c20c80fd026e) (w 0x23c024804f0776 0x11a424284cb105e 0x2cc006821708a2 0xd5c01388d9027a))) (q (q (w 0x13e1ab8144804f 0x19143358b0d079d 0x2ce0268782811f 0x1f3a07eca6b0f9d) (w 0x2bc405413d8092 0x5ce0f187cc828b 0x125a073c0e70019 0x33920bdc6871f8e)) (q (w 0x1dc41041f781ca 0x35ac3a180e6842f 0x19e43048ac681cf 0x174c478421d8cf6) (w 0x119c6cf42978a46 0xc4e3608c8c85ab 0x133c1088b9f1531 0x60c7a9834109be)))) (q (q (q (w 0x84632c89770cee 0x156219ac3eb0761 0x354c25f434b9aa6 0xa6410a86148703) (w 0xec704425f84be 0xec629e8f2e872f 0xece4898f771775 0x2d4a109c213128d)) (q (w 0x16cc1d943e98646 0x3d40b7442f9d0a 0x33d43d34459812e 0x122e2148c2088d7) (w 0x285a25dc20f1211 0x10a472a44bd87ee 0x145e20e861289f7 0x15bc1a1819314a9))) (q (q (w 0xe2c1e7453f8ada 0x2c041ca45578b8e 0x377476a461f9566 0x36da24dc5d30936) (w 0x191c25085590886 0x18dc3a98b768887 0x18965d6869d0e42 0x189e5b8822f1da9)) (q (w 0x18a61fb8eb91dc9 0x8c30fc3cd0c3d 0x19362f08b108c57 0x1a1e23781230951) (w 0x1cfe4de803711a1 0x26b23a8c34508fd 0x323b3c47f07a6 0x3d743494779991e))))) (q (q (q (q (w 0x142c35d8ad511f6 0x1aec066834a8f07 0x112c41d434b8a6e 0x13dc60788dc8f1f) (w 0x402a27bc4cb0a0e 0x141c49447b18b56 0x202c0ac82f28a0f 0x1f2600488b882b3)) (q (w 0x204a410ca7110a9 0x207434748238476 0x3e0a347c6651faa 0x20965c4881d8dc2) (w 0x115e1e683cb08ad 0x3b2475083231bd5 0x27e42e98cdb15c2 0x10d4769482b8cb2))) (q (q (w 0x14a41ff483b8ebe 0x2a721fcc3f90bbe 0x2c94400401b8036 0x22e626d8a4687ff) (w 0xa641ac895514b1 0xc84311429984fa 0x127e24f82cc86b3 0x23163b7863908f9)) (q (w 0x1ff2464cbed1089 0x2112472cda718ca 0xb7c43e48f194da 0x3dbc2c9491590e2) (w 0xe1407949298b22 0x20442e8825e9283 0xc6414c86b50f02 0x97e13e8399057a)))) (q (q (q (w 0x200214cc46d1611 0x2384765471b8e36 0x340c20f875b067e 0x98c2ce84d9099a) (w 0x153a4b9c5d30306 0x109630c8425004a 0x269e1c88cf51175 0xf8e1f383e3076d)) (q (w 0x203a4d6caad15b1 0x324dec00d11de 0xa2c17f4a1b91de 0x28de61386b485ff) (w 0x201a4f1c9e305b5 0x169c0374a3b8092 0x1e603c8800948f 0x210a528ca1d100d))) (q (q (w 0x10ac3d94a558092 0x6bc72c4a59900e 0x42c2c7859106ca 0x29b6398819e94d3) (w 0x4dc08181071c0d 0x9643954a818262 0x422c19e8341063a 0x1dbc2008a22952b)) (q (w 0xf5e1eb82289447 0xcf434182310f11 0x4dc09883410062 0x2a7e55c87fc9533) (w 0x2ace26984e512a1 0x205c40a813b12ee 0x112c57f4abb901a 0x10fc41383ce9583))))))) (q (q (q (q (q (q (w 0x38da17cc2f9017a 0x1eac1028241098e 0x112c07c816902ae 0x15ac282800b0162) (w 0x105c6658e368163 0x1eac42f82790482 0x2c405b80990136 0x2c6282856b05f2)) (q (w 0x54404c8d871b2d 0xac43e74169840e 0x2bc21bbc37705f3 0x27f40f4880700a6) (w 0x1acc360881104c6 0x14e456083ce882f 0x204c2d084170a66 0xcb412282471422))) (q (q (w 0x20040d781d518c6 0x3e44044417901e 0x202c1e7813b0a12 0x5c429b85330a72) (w 0x1df44998099065a 0x5be071816e8897 0x2dc071809116ad 0x129a048c09902a2)) (q (w 0x202c46b80910822 0xf3c404843f0276 0x5bc27c85090a0a 0x204c0a880990896) (w 0xb3450889330656 0x1df40958171082e 0x24617c828906ee 0x249c10f83630ae9)))) (q (q (q (w 0x2940b280bb00ee 0x362c1e78167087e 0x2c27c85090a0a 0x1de04c8151000e) (w 0x204c0378cb51015 0x131440886bf0b3a 0x40140a5885f177e 0x1dc07c816b1012)) (q (w 0xcac19681510132 0x2c40788011266 0x202c29b8de280ef 0x2c42d0880900de) (w 0x2cc02080471026 0x24403b82cd1422 0xa24400877d101e 0x6dc1bb82f902e2))) (q (q (w 0x11e17c8183101a 0xf3c29c843f0ab5 0x34c06b8d4319da 0x1de557800d0252) (w 0x202409d8a111025 0x13401f80b10123 0x1164058077008a 0x112026c5050121)) (q (w 0x116405804d036e 0x14dc153866902ad 0x15ca026c09701ea 0x3f6c05b8bc5003a) (w 0x24cc29b80a70bfa 0x93413c8018803b 0x744f386b5036e 0x3bf46f783130b9e))))) (q (q (q (q (w 0xb3c499804d09f2 0x3d404b8169013a 0x14dc0918125001a 0x11c406877d008a) (w 0x5c417c812b0306 0x7617c81750fd2 0x1fa4022c1750f9d 0x1366a8880c808f)) (q (w 0x1de8128fcb0fb9 0x1ef2048c8a30039 0x29e3df87c70276 0x1f02058ca831019) (w 0x1f7206bc7af0306 0x35ea07ac17f030a 0x203a07cc7f5015e 0x20042d081239146))) (q (q (w 0x4965088813036e 0xb32094c6731575 0x14c0d78793156e 0x36340f581e5100e) (w 0x3a142728a29042a 0xc8c19b831d12ee 0x4ec40581290632 0x35440db88010512)) (q (w 0x204c0488817024a 0xac402688111422 0x3634403412985f2 0x20445148027042a) (w 0xc744bb8e8507ba 0x52e4048323066e 0x22840abc5291441 0x202443c880b0296)))) (q (q (q (w 0x35440db88010252 0x205c0228047009a 0x2844409809105f2 0x20ac09141298562) (w 0x11c02688791016 0x4a41588817024a 0x16c4217414b8122 0x336c7f08323063a)) (q (w 0x52c40488a3101e 0x20040948263198a 0x24440b8125036e 0xf3c4e089be8123) (w 0x201c2278c891b82 0x6bc0f489fd00a6 0x3aa455b8319059a 0x24ac1e7412984c6))) (q (q (w 0x29fc36385310a6a 0x52c09488108297 0xc1c3c384591016 0x1df404888151e06) (w 0x114409812505f2 0x2844400804d008e 0xa240b882b1036e 0x49613183410123)) (q (w 0x201a094c1b71002 0x116c6dc4165804e 0xd0c5f783b882d3 0x11f418384ff1f2e) (w 0x31c40489d30fd2 0x2d0c3d9802708a2 0x15c02f8065100e 0x4dc0988ba100a6)))))) (q (q (q (q (q (w 0x1963c3880b0b76 0xc1c0a58d670f65 0xfc20a5c7871016 0x132c1e783430126) (w 0x2e8c45a847d029e 0x2d0c22680c70186 0x15c02f880711ae 0x4c409b8ba10202)) (q (w 0x1b1c3c3880b1012 0x367202bc14b0fd2 0x203402b85ad0556 0x244159880100ca) (w 0x284440987871016 0x6dc40a81291022 0x17e363850680af 0x19642380af1409))) (q (q (w 0x11ca049cea50759 0x60c0a440c380c2 0x337a094c5a500de 0x86433e414b8d82) (w 0x5ae35f838e829f 0x35a0c2cdcb0b29 0xb6c05640d781ea 0x3d629e899a815b)) (q (w 0x2ffa0dbc07f1311 0x9c44142798046 0xaae0138ece8513 0x2a82167c6c114ad) (w 0x167412942f986b6 0xcae27082da84a7 0x342196c5a31db5 0x8cc31340d1831a)))) (q (q (q (w 0xc9e01183268467 0xa20e7c5db039d 0x19647a940298012 0x1ce0c4807286ef) (w 0x5ea10dc6b90435 0xdcc1fc417b8d12 0xe3e2d8860e86e7 0x2002170c2e11001)) (q (w 0x9cc400427184e2 0x5560aa880084e7 0x200216bc2d71001 0x9b4400427784ee) (w 0x9ae135880084db 0x20020f8c1f11001 0x234400408b8116 0x20e0418800811b))) (q (q (w 0x200203ac0751001 0x71c400407d80fa 0x72e0e58800838f 0x20020e4c1c91001) (w 0x69440041a18342 0x21e0438800834b 0x20021dcc6d51001 0x7640e941fb83f6)) (q (w 0x7560ec81d483a7 0xb9a0d6c1d90359 0x76417442e783b2 0x7660ec82e485d3) (w 0x3a12172c2830c59 0x1c6c2b843f191fe 0x15b411281ac87f3 0x90c0e942258ae2))))) (q (q (q (q (w 0x3865b880e083a7 0x154c1fb82190d55 0x105e68188908433 0x10fe09980130539) (w 0x9de13b81c903f5 0x3c02225c1a103f5 0x69400644598c82 0x131662286d688e7)) (q (w 0x5d4263c7411531 0x141e58f86e089c3 0x15ce139826d0415 0x16560d2835b0385) (w 0x3ee22d1c08d0779 0xd742ba45fd8d72 0x3184405460f8b7a 0x145a1aec50106ba))) (q (q (w 0x107438a45178baa 0x3a94372875f0e9e 0x2ea313c06100b2 0x392a01ec0bf007a) (w 0x124c06140bf89ae 0x30e32c89b30d4e 0x149c061875b1a7d 0x20543e786070f02)) (q (w 0x30e40384050f0e 0x2e6c32c89f90be9 0x10164e38659080a 0xa7c3048017075d) (w 0x1c9475286db0cee 0x41640848b9513f2 0x2b2c4e381c5080a 0x205440386590186)))) (q (q (q (w 0x181c3c387810f9e 0x1f9405787d88187 0x5740578184838b 0xdbc69e415d891e) (w 0x16c44cf816d03d2 0xddc396831d04c6 0x205432c86230cee 0xacc76c85a50f0e)) (q (w 0x20541ac880482db 0x201c061816d0f0e 0x5b605788548187 0x16643c3882b1029) (w 0x37b439040c38186 0x26e40d08bcc86b3 0x256c2da44058b8e 0x35cc2b485ff0816))) (q (q (w 0xd6c1dd4493870a 0xd401c81328b6b 0x12dc065848c8b8f 0x1f404383cf001a) (w 0xed41dd84450872 0xed648f8c7c8197 0xed461184fd1a11 0x1f400644399376)) (q (w 0x119c19a4087810e 0x18fc5c686b4866b 0x6e45628b5d0ba2 0x12de12781fa888b) (w 0x31422fac36108c9 0x69453a45ff987a 0xe1463f46098ad2 0x216401388808d13))))))))) (q (q (q (q (q (q (q (q (w 0xe1c01f8c508d4f 0x1b566ff84868d57 0x1a7a302c6050359 0x2eac766469f86a6) (w 0x8dc76246e59882 0x1e0673d8b368e83 0x19523c3c5111a35 0x192c11247938d9a)) (q (w 0x17fe23385fe844b 0x242200dc01f0035 0x279c71b47af802e 0x1efe0e48aac8f7b) (w 0x1212326c3230c99 0x1a9a112c357044a 0x1a9e43f85990b3e 0x1a2c24b83e10bf5))) (q (q (w 0xf8633285c11f76 0x17062f88b330c65 0x23722fdc645197d 0x18ce6ac84cb037e) (w 0x1de2345c1b91489 0x3e8a028c46f00a2 0x36644e1477996f6 0x19142b9856d197e)) (q (w 0x16ec48788c105ea 0x1a41308e4e85eb 0x200629a8b208f8f 0x23746d4863d170d) (w 0x3d246ac463d88f6 0x14207dc53701f6 0x3d2420a83eb1666 0xd2c50c853715aa)))) (q (q (q (w 0x5ec56d8cbe80a3 0x167c31e417b8e36 0x16ec45181a287d7 0x16fc1398634882b) (w 0x217e38d85748c7b 0x220e29b857b1a2d 0xd5428c81391a3d 0x168c04684031a4a)) (q (w 0x62c471844d0a6e 0x2fbc2f88a8a86ab 0x31ec28484f9079e 0x217a448c5370b47) (w 0x7b242fc9590b7a 0x17ac5c788ff93ca 0x82c0d08a52921f 0x1acc33683cf0bf2))) (q (q (w 0x249e2b486b118be 0x172c0d4835f1639 0x1acc20788828353 0xd7e29b846703ba) (w 0x376a2e5c43d1ef5 0xd942e88101117e 0x6e47a3868b0582 0x14cc2af48bf8a6e)) (q (w 0x408462e44f589ea 0x14ce44d864108c6 0x68404c82710455 0x24ae76c88048133) (w 0x6862e481a10add 0x1e603c80830019 0x1c2041c1291021 0x1bac041885d1ae2))))) (q (q (q (q (w 0x4dc4018031098a 0x20246a880fd0f9e 0x211403788468107 0x24ac041880c81fb) (w 0x4a681d83c68107 0x20e4028083126d 0x290c40a495b9156 0x184c79685b89313)) (q (w 0x12b429784010c52 0xa3c4fd8f430aa6 0x1fa2314c42900de 0x132c4cdc911060e) (w 0xcdc30d839b0b5e 0x10a433286530632 0x256c6c2439b82fa 0x20c34a862892b7))) (q (q (w 0x20444ad804d0d0a 0x26fe4eb87ce933f 0x24741478c6d0979 0x1f840c182b717ca) (w 0x256c4cf84db137e 0x16e215bc8070106 0x17443098ebb07ba 0xc6418d831f0d6a)) (q (w 0x10a475f84bd8a36 0x21bc332818313f6 0xe3c3a68b38933f 0x14bc77283fb0a2e) (w 0x19cc26f86d10eda 0x60c4fd84ad133e 0x1f64434886b1656 0x1a1434a82b710aa)))) (q (q (q (w 0x20e329895b0106 0x191c6698c270941 0x203215bc6b10d66 0x8642a740838106) (w 0x1c341c7c81509b6 0xc1448d476d8106 0x16ec575821b0be6 0x26243b6808312b7)) (q (w 0x256c386476d9b0a 0x1341c740838106 0x1f52041c0830eda 0xfe21c7c1830122) (w 0x30545c583430aca 0x28c41d284328e1b 0x95411782bb1e1a 0x285c395831f067e))) (q (q (w 0x2edc636855307ee 0x8be26d8b6f0a9e 0x202212ac4af1dd9 0xcf2041c80d0106) (w 0x23ec377831902e2 0x21421d2c6bb0e6e 0xe961d284339db2 0x199435d903d1321)) (q (w 0x1db6455892a895f 0x1fba495c13b1015 0x23ec18c8cd5095e 0x20524adc8510faa) (w 0x102c2af44af895e 0x1aec39b8ad50a16 0x12bc041455f8a6e 0xc64023833c895f)))))) (q (q (q (q (q (w 0x13843fe499191f6 0x12bc4c8899f8fca 0x342257c0830eda 0x3e24c8c6bb0a16) (w 0x4054053899109c2 0x194c25787db102a 0x29e3b680830276 0x1c9c3cd8c3f152d)) (q (w 0x18fc0cd870b0e26 0xa6c14f84e5042a 0x25545208f67147a 0x177430c40f99df2) (w 0x1c9c36f841d04ae 0xa7c10a819b0e16 0x22244528ded1ece 0x29c4aa80f91df2))) (q (q (w 0x22ac1d240a78d0a 0x157a07cc13b10ae 0x3b9c3f887bb031a 0x217407c87d719aa) (w 0x215c43088fb0632 0xdd42c140f98276 0x2c6431f84c91d06 0xa6c14f84e5042a)) (q (w 0x37b452089471ece 0x1a1477c885d12aa 0x20c05380f910b6 0x1bbc2078a7a814f) (w 0x205435d873715aa 0x18cc3ea40f98a6e 0x2b5449b83f30ba2 0x14dc3f286bb0e6e)))) (q (q (q (w 0x2ec00c8ae686eb 0x5c4161824f0d1a 0x102c19e833b092e 0x1ce418c8d610496) (w 0x199439b88fb15aa 0x1a141ba88150d76 0x4ec405880f01f2 0x361200cc0a70106)) (q (w 0x2941e740bb814e 0x37bc01e80bd0136 0x2d6a01ec0750c3e 0x19ac23683951f56) (w 0x129204dc3cd0796 0x350c00680d301b6 0x2761e78395013a 0xf2052c9371009))) (q (q (w 0x2da069c0e3031a 0x56c6b086010816 0x82c4f382ff0d6a 0x34c138826b0616) (w 0x38c29b818d00ea 0xd2400240b78f66 0x50409686ff075e 0xa0c1778611057a)) (q (w 0x2d2477c865d1d62 0x1c941b48092800b 0x10743e18093837a 0x93c01e80050252) (w 0xcf419d8b4902e2 0x2df405b83191d6e 0x29477c8a4d01c6 0x2de3428c19114a))))) (q (q (q (q (w 0x9c4069c26b0415 0x1ecc38d82d1007a 0x36e0c687b2807b 0x3a0c1d9841d0c31) (w 0xafa07cc8a51df2 0x18ec4c986150b02 0xc6407c89f90b66 0x24a096c31f0636)) (q (w 0x30643d94093883a 0x18e428b84e68283 0x27e42d981070206 0xc6c77c80f9025a) (w 0x26c04e40f9863e 0x3e409483f31dfa 0xacc77c8537101e 0x36c0a0831b114a))) (q (q (w 0x2dc01e86851832 0x1f3c0528c1901b6 0x1430581be807b 0x24c1d940059d62) (w 0x3adc4528a4d000a 0xcec12b8b49067a 0x1f3c052803d101e 0x29343f488110d0a)) (q (w 0x6405380830176 0x202440380831256 0x20545d88d58800b 0x20c00285370d82) (w 0x20c09d880b0033 0x3ec4428403d8426 0x2767a482f48127 0x8aa053ca4d0fdd)))) (q (q (q (w 0x19ac1e785c5013e 0xc4c58b86b102aa 0xcba04fc5370d82 0x289c67685f305fa) (w 0x14dc360846d09f2 0xf3c21e8d14816f 0x2ee360871b07be 0x29204fc151013d)) (q (w 0x93c05d40f9807a 0x2c5c18c80b70676 0x27a05bc5370d82 0x1fa405b827320f6) (w 0x20c01e8005149a 0x1600c80f90566 0xf3c26585f10901 0x4ec002880a8033))) (q (q (w 0x3822002c8090106 0x38d43f4403d846e 0x1ebc4be8b2e8107 0x2de32384a0813f) (w 0x200c0188c451685 0x1f3c07cc131026e 0x99c7c04107809a 0x1db424781068253)) (q (w 0x14ec2e182b8820f 0x2dec4a283cf0d26 0x5462fe8fc50d72 0x142083c8ab020d) (w 0x3a42ca40518d76 0x2343f788f9001a 0x1442198e351db2 0xd0c4a3415591c6))))))) (q (q (q (q (q (q (w 0x22ac04681551a4a 0xd2a046c005020e 0x66a0aac7370fda 0x139410a834d056a) (w 0x3d9c4aa829f128e 0xe6440a815b9482 0x2dec7a4415582aa 0x56c448899e837b)) (q (w 0x1b0463d81bd0732 0x41c04681550a6e 0x38d43f7408d800a 0x11341aa8560820f) (w 0x14dc3608c7b037a 0x236046880882ab 0x6f66f68a291ecd 0xd643978269084e))) (q (q (w 0x27a40dfc33d0462 0x222a10ac1830d4a 0x27220c2c1851486 0x278c45c889d07b6) (w 0x202c16d845d0656 0x20340c2839912aa 0x234495808d000a 0x2662e48098811b)) (q (w 0x20220c2c35b0e75 0x54c5e1408d811a 0x1ad20a9cded0536 0x82c121824714e6) (w 0x1c6c0fd8f970132 0x292115c08b0cca 0xfdc3b340a5811a 0x2346c2424397ca)))) (q (q (q (w 0x264069822a8497 0x14f40b44099860e 0x546e4847d079e 0x4c454083870202) (w 0x26416880e3026e 0x1343e7871b1f2e 0x2666b883990f66 0x2643e786d30fd1)) (q (w 0x294046824b000a 0x244a04cc80d102a 0x35b42a983f70966 0x2dbc7a18b690a9e) (w 0x20346c2804d09b6 0x266052808d0132 0x29640a82891021 0x2472069cd850f9d))) (q (q (w 0x136c06981830486 0x1404c880d014a 0x8f204cc681011a 0x1460028051126e) (w 0x6341de84f91059 0x296227808b054e 0x15d20b4c08d01a5 0x8ae2d7818d9412)) (q (w 0x29343f480a50281 0x1429b8169102a 0x23404c860700a2 0x14144805082d3) (w 0x5543e74051811a 0x168a11ec0051022 0x24a121c5370d82 0x29343f44093814e))))) (q (q (q (q (w 0x116c51284a2814f 0x31ec1e4817116ce 0x5a411e88110d82 0x1a0404c80050a6e) (w 0x18320b4cfb30133 0x8ba11ec0990496 0x1f7449b87d5009a 0x20540b480991b0a)) (q (w 0x234002823d0512 0x134117880c847b 0x24dc40a88050256 0x2640b48c750512) (w 0x5a611e8005011a 0x2c046a78a07033d 0x2c5c50685191772 0x113438d863d1ec2))) (q (q (w 0x14dc3608c7b0486 0x23463a8155126e 0x5a402880050132 0x144958168800b) (w 0x5f477a40059012 0x164c1c8824c80a3 0x3f2046c9c10b22 0x290c6544099893a)) (q (w 0xc5476c87ce82ab 0x38340c984b682d3 0x4a408b80711982 0x1c6401803100a6) (w 0x1f443fd89450809 0x131437586f100e2 0x353c82f8803079e 0x4dc09881010062)))) (q (q (q (w 0xb2c6d0848f0566 0x15a40e485910ba2 0x127a038c183000a 0x68449989c50c9e) (w 0x7245568da10ad2 0x290c0f78070845f 0x2212038c005045e 0x1411780710426)) (q (w 0x2202038c31502d2 0x55442c887316b2 0xc342b8407180e2 0x3f6c2ba41ef9a9e) (w 0x18543dc84190b5e 0x4e41278cff0c32 0x15a42c881fb0ba2 0x1aec07d4139834a))) (q (q (w 0x7c47c680b481f7 0x156c0e183cf08ae 0x62c77e80e91efa 0x4e42198e350fde) (w 0x7bc04688e300f2 0x233c29b82f1034a 0x1e600280fb0ad2 0x164449386a304bd)) (q (w 0x27dc46881af0632 0x6940f7810100f2 0x15a4467853705e2 0x22ac3ea4079800a) (w 0x23403c8806811b 0x1e640884b100e2 0x22ac095821312b5 0x26203cc07100f2)))))) (q (q (q (q (q (w 0x205203cc0791156 0x1411780998426 0x33404c40b580f2 0x17dc005800701fe) (w 0x15a455685911252 0x1e405a80050392 0x694175407180e2 0x82c2368293001a)) (q (w 0x15a44db81a1079e 0x1e66ae81c70396 0x56c04cc8ab10a1 0xe642b48c8500f2) (w 0x2d40e48d5c816b 0x203205ac00500e2 0x2d605a813982aa 0x185c23784710019))) (q (q (w 0x379c1c2894115d2 0x2d4002892b02ab 0x20cc697407180e2 0x56e521880c816b) (w 0x1403880b5102a 0x4e400280711732 0x4e4235892a8273 0x1e2038c00500e2)) (q (w 0x201203cc569190a 0x4e603880051146 0x6962b4871b141d 0x1ae41f08a27079d) (w 0x1c46c241c396f6 0x347c004812683df 0xf3c1b1853b1a02 0x1c6c2b888cf1372)))) (q (q (q (w 0x4e40f782b30ad2 0x1e440a800500e2 0x692004c815000a 0xcbc62f407989b6) (w 0xf3c10282070a76 0xfe446783e70b9e 0x142b4871b0ade 0x19cc36882b300e2)) (q (w 0x2609c86530012 0x1e42f581c31029 0x2034002800900e2 0x1c400280791952) (w 0x267440a4009901a 0xcbc3e4858c80f3 0x19ac23681fb1032 0xc341028207043e))) (q (q (w 0xf9c2e78363003e 0x1c6c2b78571119e 0x55429b85691146 0x14038800901f6) (w 0xc64080858c8273 0x193c0d782bb057e 0x67c0fd827b0c92 0x87c1138363003e)) (q (w 0x15c451a83e70b9e 0x142b4871b0ade 0x14dc0aa80fb0272 0x4e60048071000a) (w 0x4e609c892b0011 0x1d8c5ec81f10175 0x2403880050272 0x37b439540059012))))) (q (q (q (q (w 0x27a447b86a504ae 0xf9c4c640098306 0x2ee0dd87b080e3 0x17443328eab0d69) (w 0x227a09cc2631ffe 0x203c26684d90baa 0x186c09c851b0a9a 0x19cc13184291ffe)) (q (w 0x2034408880715b2 0x1f141a04139800a 0x2c4090800504ea 0x2a0a058c12104ea) (w 0x14f41e78b411f2e 0x4846a787e90162 0x4e40028ee1100a 0x4e60268b408163))) (q (q (w 0x203440880050162 0x20344c482df1016 0x2c415981d88163 0x3ff2058c0050ca6) (w 0xd94222415586e2 0x69625184a70c8e 0x1ad4166824703a9 0x191c3278eab0166)) (q (w 0x20146b28c390242 0x2ce00280b10a6e 0xcfc2d78783008d 0x23ec2e883190c2a) (w 0x98c40a85371896 0x2cc05880050b42 0x1cb40a98ea88167 0x142d080b30d2a)))) (q (q (q (w 0x4040d240b39156 0x203c059881083ab 0x2cc49580b08167 0x1aec37787368163) (w 0x17447ff880c8167 0x98c7548319064e 0x2fcc40380050162 0x7be40281210162)) (q (w 0xc144c181891815 0x34dc16681cd03a2 0x2d047548a830632 0x203477087e9128a) (w 0x201409080050162 0x7bc29e853b079e 0xdac1d641d1902a 0x7420f7c41d00b6))) (q (q (w 0x7ca0adc8ab02b6 0x1344fd41d18cba 0x98c4f487ce83e3 0x56e406800502b6) (w 0x2a8c6d481030361 0x56e0ad88108207 0x353c1e78f7d0105 0x20540ec8a5f0242)) (q (w 0x2c432980fb05e2 0x20e002815b0a6e 0x20540ad80fb0161 0x8d44fe88068163) (w 0x37b42658bc3054e 0x1f3c3f4877d1482 0x38d43968ea91682 0x1429b869504c6)))))))) (q (q (q (q (q (q (q (w 0x22ac041815b0162 0x14523880b1022 0x2c6523880a8107 0x3aa2041c0831021) (w 0x1a5440386290736 0x1415888050b4e 0x1ba20adc083102a 0x40401a82bf050a)) (q (w 0xd60dc81a5088a 0x30b41e78f970fd1 0xd428d853d0a76 0x1ecc16e8e4f0026) (w 0x98c33285a7101e 0x2014095815b0732 0x20540028d710562 0x201201ac80d0106))) (q (q (w 0x23720adc0830562 0x12820d8c98500b6 0x14f41c581b10c96 0x1a441e784cb07e6) (w 0x16bc183851309fe 0x18a46e885d11236 0x199434a84291c1a 0x6c640a85a704c6)) (q (w 0x146c1f28c2d1335 0xf8c22382f11262 0x22461183cf1806 0x6c4403838501ea) (w 0x20546b886530f66 0x20c01a815b000a 0x124470a4035901a 0x82a044c1b90582)))) (q (q (q (w 0xd409c41b1858a 0x3c942184035800a 0x766259852e8273 0x22e423f861112a5) (w 0x7ce2d3842909b6 0x153420085b103b1 0x76626d8d031ba2 0x107c791845f03e5)) (q (w 0x169c247869503b2 0xd64068035000a 0x17dc33682f70d69 0x5bc0b38efd1b16) (w 0x59e04b80070a6e 0x191c3358ab1079d 0x17e412486b482df 0x1fc04b81670616))) (q (q (w 0x5bc07788e30a6e 0x3d41e7407f9efa 0x3ec05940979bce 0xd9432380f28167) (w 0x40429b881b0112 0x2a9a077c537034a 0x216c3e1836500a6 0x6942538073027e)) (q (w 0x98c0968ea881eb 0x40440788070b4e 0x142d3815b01ea 0x20c48180b3102a) (w 0x3d601a88e30a6e 0x201c03f89570f65 0x3884006800501ea 0x238c29b80831206))))) (q (q (q (q (w 0x4244079407f806a 0x22bc016836507de 0x203c0dc835b0356 0x21408080970b4e) (w 0x3403f8b0b1a6a 0x14dc00289031c42 0xd4059815b11c6 0x2cc40a80a70106)) (q (w 0x63c58a402d806a 0x1401a802d02e2 0x20c0928804805b 0xb41734035800a) (w 0x194c00280350566 0xd61458a1e805b 0x612016c02d1021 0x22203fc1ab0102))) (q (q (w 0x2da040c5a103aa 0x16847a3808106ca 0xa0c7bb83ea8107 0x1a2c5c182bb07fa) (w 0x94412c8ba1066e 0x2262d081b91546 0x2c204bc5a101dd 0x2b22053c005005a)) (q (w 0x162c44040b18d76 0xb405388770276 0x1bd40f4402d9012 0x2ce0358b3c814f) (w 0x205205bc34d08f9 0x336443040ef986e 0x142d5802d15b2 0x20140a887e881e7)))) (q (q (q (w 0x203a07ac80b102a 0x365407a40fb9732 0x49616d802d101a 0x212a096c80d1486) (w 0x306a0a8c8431732 0x2d3473c8013074e 0x8d429781e503d2 0x2edc2a78bc307ee)) (q (w 0x2014048855318da 0xb4303869516de 0x4b424784db000a 0x48c0a84013824a) (w 0xb400985a10b56 0x12009c12d000a 0x1a044518123907e 0x20340968013100a))) (q (q (w 0x7940ca87888027 0x393c83781b90062 0x2052092cf07063e 0x494407812d99b2) (w 0x4c18c802d000a 0x168407d80f282a3 0x2d52079c02d000a 0x1ae45bf8b7b07c2)) (q (w 0x3cc0a880fb902a 0x19ea079c319005a 0x1e4426d8a310e3a 0x3ce51f80f282a3) (w 0x1fd2092c5a10249 0x4941a0817d0e7a 0xb416d80ef102a 0x3cc00980050632)))))) (q (q (q (q (q (w 0x13945144013947e 0x2032079c6790cee 0x2ed455140138026 0x2c340d48861156e) (w 0xf3c3f286490c8a 0xae4323866b1872 0x23ec29b86b110a2 0xb418980050d82)) (q (w 0x4ec40580130632 0x2a4c33c41258026 0x132c2ac415b8682 0x56c09241678cea) (w 0x19ac1e784490cae 0xc4c36085370d62 0x49601680130632 0x8fa0adc92b0025))) (q (q (w 0x1b042f58ec711fe 0x4940ad416f889a 0x181c5148166824b 0xf3c40a844907a2) (w 0x14dc35886570cd6 0xb418986c111f6 0xc6418d831f1016 0x496009813b024a)) (q (w 0x11ac358808f15b1 0xc4c36080050a6e 0x5bc42b408f805a 0x16842d5808f1b1e) (w 0x2c5a047c02d000a 0x83440586c10a6e 0x4c09d808f024a 0x1ec2009c02d0632)))) (q (q (q (w 0x24cc402408f835e 0x4e009833a824b 0x56e5ec896f03a5 0x59e5cc80b510c1) (w 0x5be00285ab005a 0x6165bf8a5d1a5d 0x3b8403780f50059 0x38020d2c80d01eb)) (q (w 0x37b407987890c6e 0x6a64aa825904a2 0x181c52084e50379 0xb40d2825904a2) (w 0x3ec0d2c0050026 0x344440f40fb805a 0x74e303869510a2 0x74c49986af1029))) (q (q (w 0xb440680fb0632 0x1b7c0a840fb834a 0x20340a8c4db16de 0xb4303825104b2) (w 0x3ec0d2c013000a 0x386207dc06f1016 0x54444541d38d72 0x9643e1845103a6)) (q (w 0x2b6443f826104a2 0x181c00280fb0b42 0x3ee009824f005a 0xc6419b81851029) (w 0x14009802d1c8e 0x17cc24b4185901e 0x20540e1caeb0386 0x2034340802d030a))))) (q (q (q (q (w 0x9440a840fb81f6 0x3ea0a8c4db174a 0x228a07dc123034a 0x2e6405a885101ea) (w 0x205205ac0fb005a 0x2d407e80f593b6 0x2d640680fb005a 0x3ec002815b0259)) (q (w 0x2d605a82b3005a 0x2d2077c15b01dd 0x181c002801302a2 0x211a05ac80d005a) (w 0x3d6016816f01ea 0xacc0b3857701dd 0x3ec01682db01ea 0x54400280b50b56))) (q (q (w 0x14009802d0c0e 0x1de401640b5901a 0x4ec4058815016a 0x90c42140ef816a) (w 0x181c42581070352 0x2d40778013005a 0x3bf408e40f5800a 0x1eec2e587f101f7)) (q (w 0xb43608013049e 0x1fe207ec0b50a6e 0x3f40d487c301f6 0x1b0412786070b96) (w 0x14dc0098261005a 0x3bc71a8005016a 0x93c07a82cf0622 0x2d401686c10026)))) (q (q (q (w 0x26a4284801881eb 0x1ee42298093023a 0x1f3a00cc5370d82 0x6400e82b11742) (w 0x93c077826101ea 0x1405a802d0026 0x3bc52680fc803b 0x74009800504c2)) (q (w 0xb3c36085bf15ea 0x3bc00282610032 0xb4009824f016a 0xb423580b48033) (w 0xc4416740198032 0x16ac235884b10b6 0x93c00280190b42 0xb405a86c10026))) (q (q (w 0x36f404187c28033 0x14dc002802d0d82 0xda47bb8c24803b 0x22fc7a383190636) (w 0x96412887df0372 0x22440740838a6e 0x3bc01686c10106 0x141308019003a)) (q (w 0x7640380b50026 0x7412180970ff1 0x64077802d149a 0xb42358005016a) (w 0x132c6af4019816a 0x11ac42d8c7b15ea 0x14dc00c85a10b56 0x2d401686c1049e))))))) (q (q (q (w 0x24ac009800501de 0x28da002c809016a 0x4e23381dd196a 0xadc25181011aad) (w 0x361200cc00508ce 0x28945e4401d862a 0x20e00283d506ca 0x1dcc60087971c35)) (q (w 0x20c6fd84f30a2e 0x131c4fd851b095a 0x210c3ea8b2b0306 0x11d442688491096) (w 0x20e3398685000a 0x20a044c4bd0679 0x1942041c01d1156 0x14bc61f85650542))) (w 0x184c2d783dd1222 0x10a434286530ba2 0x49c4ad0996 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,17114497145),(4,4612194978517433622553),(8,567515681629904921),(9,631424986385772045757438296254),(12,5192928277476289123064478637154357),(13,118211795296389),(14,12215066664),(17,2040039),(18,4685981954812808888352),(19,16174981321),(20,8117549285463603519621),(22,140203840405625),(25,21442154643463),(26,1017933926738911284),(30,33549831559837081724575750),(34,10200817693),(35,10470228001),(36,14295834777),(38,15033630753),(39,117111478263861),(40,53332421566493),(43,100613635866649),(47,1139543211977056444),(50,1139528365683712054),(55,66527433515093),(56,1135039063399112893),(57,5792966772361092284561),(58,79723788034088),(59,123155772538913),(60,14363033724),(62,110510113611816),(63,7416298264146329247796),(64,631424986090592563696264208425),(65,347130055963071755699373758343396890943528),(67,110510717607976),(68,42374213275088392100943918737272528928),(69,110510650499112),(70,100065759109144),(71,6161757496309298044935),(72,12281348129),(73,852711169436972128690370070874464892345354428248292145930329351856180),(74,9372026980363782176934),(76,138550679928885),(77,347126234067475740888566110143266027667590),(78,633901773564549396049872617512),(79,34155991763769905492959237),(80,5111711973283449530799767854121013),(81,1253496),(82,68010268676076049458667560),(83,468400752277372933),(84,62871743399174749788635270),(86,5755942663878540451868),(87,139102516093015),(88,1148557008301531296),(89,257513593392104541819395899417),(91,11953873010817193541636),(93,4464575976734726627335),(95,309519165997558267717840388125),(97,7379269653164534194229),(101,596754504409215115868043927592),(102,140204712927451),(103,1040451924875976851),(104,9445881507354093265041),(105,3489988632),(106,132506654974148),(107,123155504037921),(108,100067571884085),(109,123705863938064),(110,968374535534575763),(112,314473646348316744244521140240),(113,86321663098932),(115,968391031362994228),(117,64383048216109430539526196),(121,37783433372961038242529324),(124,3173222816336740352025),(127,5172608729973542731650409788752004),(129,2109551355556963132067854611062788),(134,1787976884513071108),(136,7010587004608040738951),(140,100615582834820),(146,140200551743542),(148,508967238012510225),(154,4503227309700006360497964783501337),(156,55829868002678163399809617816247992336),(157,123703179010133),(158,14295834648),(160,9664602137),(162,139102583955577),(163,9224371956933029240979),(164,387349703685308441),(165,9408924968811891450064),(167,68725987041312),(168,4612190474917672001577),(169,38085000704533550449729580),(170,4169428084751191056391),(171,38388006891180700553871388),(172,16980295801),(173,9408924972108479905833),(174,9334737114967692730421),(177,563017029201076269),(178,16174981192),(180,3557097496),(181,1148554810285105371),(182,9334953287748799856712),(185,5756068766866727149592),(188,2751701009),(189,633901773564531379452405776424),(195,123709353959560),(198,129753378685013),(207,846774597487591476),(208,139103388934184),(209,72846562344937013403631668),(211,9445746396616157536401),(213,11074052148),(214,774709854475821097),(216,9408857406568056324148),(219,7231862353554964619397),(222,4612190463370652401708),(223,309518863323201346362564476960),(224,1040401338749870105),(225,1148557009375387700),(226,5608368711287790272536),(227,127005338427432),(228,127005875298344),(229,127004801294376),(231,38388006967750691788636218),(232,68725986992187),(237,69822679785513),(238,122060220833990),(241,68725986730013),(246,9408970011955728621740),(247,4169432578455213776903),(248,8264825954294156738633),(250,131949516365897),(251,117111478526099),(252,117659958190103),(253,792724804889280552),(254,8523218991),(256,1040455773166428295),(257,220455974060076),(260,1139537713680285749),(264,69827377766425),(266,4612190474915524444185),(267,932355636938809479),(268,563003286111354912),(269,9408979020804721049789),(270,37783101295548812338274374),(272,8117346605888185802900),(273,9445872500154033619104),(274,8117526769662610022441),(276,38387933104204405648506956),(277,90167269097557),(278,5152326320370185542513675290861574),(281,572014334193311791),(284,468430990793498671),(285,2039910),(297,508963388110790697),(298,53882311630898),(301,4612194969170645196841),(302,15053052124237509427229),(306,4169432557562143907857),(310,132503030849576),(311,132503634845841),(312,97318390079528),(315,72846303851792363083071528),(316,77380661420850671200747726),(319,222109872562208),(323,37480242588286357860892700),(325,12550823988),(326,12013690932),(327,436895898267099168),(328,123709353599123),(330,213856219611140),(331,4685981958111478079510),(332,1017933926738837627),(337,12013838388),(338,819724959559327847),(340,12684927028),(341,1135024217777578132),(342,11074183220),(343,4169369527510876217376),(344,12282175540),(347,77380661330763833568460990),(355,1139528367697264668),(356,8523364151434700537988),(360,842263300809064500),(361,1139534965237276850),(362,1013428127953821849),(363,16711606312),(365,8322211925),(367,16979255381),(368,16711360552),(369,3210062261837581516825),(370,1416262035383727805107924779632974452584947736),(371,136351656902697),(372,136349642825769),(376,1040453574142926980),(377,139096341798996),(378,633901773564549400448321781800),(380,1085487370453713029),(381,7674552683927042113669),(384,139100906020916),(385,6715317473098133323829),(386,139100905914525),(387,139100905775156),(388,139100905906228),(391,391842307323961369),(393,1148550411231813822),(394,1490997),(395,5839167517),(402,38385424153325907137044505),(404,109959283810345),(406,3800452665382795665449),(408,9335047914476721348704),(409,369324308247527443),(410,9445881522747122311381),(412,123705863905296),(419,311992325771687482215172071449),(430,123709353992278),(431,633902377621630835392587038910),(441,572025879065714767),(443,8523849775),(446,807168341448901064183173947460),(447,7933032307332046069895),(448,8302016734999543840820),(452,8744716073670656098356),(455,684600473298567201),(457,532377689667644336195435233305),(459,21460573363691889757585447),(462,990911779219087566),(464,8191322758108934250504),(472,1148557009107017943),(474,959379983817744517),(476,16710533160),(483,224306412503116),(490,468425493705203782),(491,314473948469262345536983933006),(500,69826572435503),(502,508960090381541455),(504,38388006927186405009727496),(506,468430991934496847),(508,124257967702056),(511,130857387352104),(513,968384434159108228),(522,9335137999664616996916),(523,76171181631383852504711209),(530,314470926191642827008399245344),(533,436900845800652817),(534,508963937396793361),(535,314474553079696556498826510382),(538,33853465129440271045066768),(539,1013428127551529143),(540,9408825884122061283485),(543,238718269719232517),(545,633901168695811224612172939479),(549,792728653314195496),(554,9445881516150925058238),(556,3136270780844275187716),(562,968391031027605556),(565,1148550411634614487),(569,90719508283432),(577,959382183109435545),(580,138003005079700),(581,4612194978517903646793),(585,9372026980363044200594),(587,139100905914420),(588,1139527817807241268),(589,4685981958661636489263),(590,8855337975369738035254),(601,6376087637),(604,959382183176544389),(605,30240126935085),(607,959381083329691700),(608,1085494518219399334),(611,29139205857305),(616,15905841277),(624,3557007385),(628,8523409190180961697925),(630,14942191480071398768646),(634,77380661308244186030014624),(635,9335065932714931200006),(637,4464621033075992436809),(643,1824008432324231172),(646,4464440867097980248089),(662,132506654990534),(663,4649007398023202455628),(665,2089320948200522316165638569402393),(671,129757539377205),(674,21104030033901339171520242676358545430),(682,69826370789398),(683,9335119981416944427207),(686,9445881507354093289617),(691,26106183779),(693,117108525670452),(697,132503634845736),(700,8993669139),(701,1148541614467727495),(703,1148557009912299708),(709,6510272597),(715,9187564039927376830671),(724,9408979020803646873652),(726,1139543211977121980),(730,110514207260805),(732,4575283464424686731308),(736,9445881516149851152560),(739,4764934151),(754,121502545084448),(756,38387859348748909282779161),(758,1139543211977195725),(762,968391028141760564),(765,139105067212964),(767,8486470664937689759878),(769,436896997912944672),(770,5152328795947258539200745335857193),(772,127007888285736),(774,8855473066865884733464),(775,132505447014564),(782,117111746961561),(784,9445872500154033217681),(785,69827377807422),(786,21103725755664602350500046195415957548),(787,18777455033915313796304622396339535881),(789,1121520016971981000),(790,1416262035383727805107924890331453293351739416),(791,1139537157682937943),(792,68727060832333),(806,69827377815599),(813,120960574529683),(817,3542202751401538994252),(820,1148544363515273416),(823,8302039254097997709509),(824,405366852517535776),(830,563003286044237856),(831,38387859393793699971702821),(833,29140078272537),(834,1080990367828877417),(835,999917328065290387),(836,8523364153085176242312),(839,5192928284428276736200244093747253),(847,132504910110856),(850,68723033874464),(851,8486511197329034125408),(852,594278926857269683802431062151),(853,968391031363018887),(862,8117535783463230349364),(866,959382182840803380),(874,76775054691293803459494036),(875,216055242866692),(876,6174711861),(877,218254266122244),(878,6509764616),(879,213858904293420),(880,222652312633348),(881,3318039),(882,64985297399527713069129790),(883,1017911383931650100),(886,3350793),(889,1639378991356551227),(891,2039961),(892,3350807),(893,1139542110049198132),(894,62128916865053),(896,3318043),(897,3350811),(898,77077913330979720786182196),(899,222105577119788),(900,4538394495273078022217),(902,257522661590238348686146207776),(903,3252517),(906,97926828689898649003040838),(908,3252519),(909,11073388584),(911,3800421132488487018521),(912,216057927548972),(913,10469187606),(914,217707194990636),(916,222105241501740),(917,224854020571180),(918,563012079385419817),(920,117107988676660),(921,2271852728392916064217720206721040),(922,216060075294796),(927,34088551882759),(928,33551454891329966674599942),(929,968391031362986036),(930,2109610787862593415526467190202438),(931,572019281995685929),(932,3252549),(933,53332488560657),(934,3318085),(936,50583239761993),(938,3252551),(939,3318087),(941,222657145061452),(942,7416311779893550694533),(943,217709342736460),(944,27381252195),(946,990910129816936500),(948,69823657405496341939281973),(949,3318097),(950,10268090408),(951,69827176546359),(954,3318109),(958,9663946777),(959,3318111),(960,532352604752062253370802774054),(962,1139543211976663092),(963,1139528917520556189),(964,238716071970914308),(965,238716071971201030),(966,16912474204),(967,8302034753246612103313),(969,1144052860529279200),(975,1013428127752904905),(976,1153060607123234868),(979,1148550411634614478),(980,1148541615004664012),(981,140202833862860),(982,123709353959577),(984,4464440855001540378631),(986,2287643987311497232388),(987,118211795386501),(990,9408911456361258533036),(991,127006882062376),(994,131951059410985),(995,4464575976735196389393),(1001,3837386676579804192790),(1013,9445881510652964102334),(1024,9445818456959310553295),(1025,46732801024005),(1037,4464575975085928947734),(1038,4685657659900342353924),(1040,524947026748403106550892535833),(1041,983142),(1042,4685657659900812214278),(1043,120410818715796),(1044,1139547059529613432),(1045,4686036006805034557527),(1047,123709756711113),(1048,9445746393866841956377),(1049,9335137995815655211208),(1050,572017632728244265),(1051,563012082338439197),(1052,633902377990588220569183027253),(1053,18611301549299293467516058235602255888),(1054,572025879669817406),(1055,126451958226985),(1056,38387195238940656766623769),(1071,72845824371577529225871400),(1078,116556286443604),(1084,1013428127953821748),(1089,77077507516134644034158792),(1101,463922444504809545),(1103,37480722203628425615679529),(1104,69827377741886),(1106,563012081533165641),(1107,69825297276990),(1108,110511187443849),(1109,450613),(1110,860291444220592181),(1112,1013430326977044532),(1113,88859811125186252303917062),(1114,1153060607929049303),(1115,47832447057945),(1117,9371954913972309246102),(1118,463922444504735797),(1120,1153060609606951132),(1121,436896996301971481),(1122,572017631520391223),(1123,51682885394454),(1124,9298113876332685008950),(1125,572019281593229374),(1126,138003474981012),(1127,1148544913740849359),(1128,34088551882774),(1129,4649079440771954163756),(1130,6174728277),(1131,1013428127551529110),(1132,117111142899764),(1133,679989),(1134,414377900197355526),(1135,1148557009912430812),(1136,3557138473),(1137,1148541614467260563),(1138,1135023664799686749),(1139,4685981958111276752969),(1140,3542202753600629358668),(1141,9335137992517052792977),(1142,17114833145),(1143,1040449724912705683),(1144,7822239228153448603702),(1145,120960709206164),(1146,1139527817807634633),(1150,1148557008301686972),(1152,1139527817807241364),(1154,1013427027905683604),(1155,9445818456959310438560),(1156,3691421732),(1157,4685981958661636603974),(1158,391835709717291015),(1159,77380661425349872177651920),(1161,3320765255823988736044),(1162,1144053407936053374),(1163,572025878663061551),(1164,623994324093756107127457480757),(1165,10469777441),(1166,563003285440167961),(1167,121510330744989),(1168,900782054391398432),(1169,968386633316499591),(1170,15089679859869974413318),(1171,77380661335267432591769640),(1172,77077544414125840653402246),(1174,959379434061930643),(1175,100617327526020),(1178,9297843613625530097688),(1179,12281348136),(1180,85770296369205),(1181,8301994186211859808392),(1182,69825498669118),(1183,9335052421375286984858),(1185,1139548159443697837),(1186,139103053660317),(1187,5704810549),(1188,132506654711860),(1189,72845455256526777952116878),(1190,118207768879236),(1191,84122774044758),(1192,38388006891177951707627582),(1194,5704687621),(1196,119861063303365),(1198,572010484829126688),(1199,122060220833942),(1200,959379434061930644),(1201,999917329071644804),(1202,117112082866324),(1203,117108257235078),(1204,7416311777694326096017),(1205,62126568054816),(1206,572019278774345760),(1207,140203907670151),(1208,114362699776009),(1209,2576145825246059582091927163838489),(1210,999917329072144537),(1211,8523849820),(1212,1135039062661013700),(1213,69822679744544),(1215,2039832),(1216,69822679760934),(1218,4827785482275393497908434744713224),(1219,117112150016204),(1221,572010485164728352),(1223,139102516822221),(1226,68727664525357),(1227,572010484828921881),(1228,69825297047590),(1230,16980295892),(1231,1134992878205894709),(1232,8117526769664288530566),(1233,15053106167432971141196),(1234,3320792278522472734724),(1235,76775681916627154252251271),(1237,8892402614600339529850),(1238,7379589433477626142761),(1239,17114800252),(1240,572010484829143110),(1241,4686036001855420047430),(1242,1148557009912316124),(1245,1148536116775346377),(1246,7933005259341841858662),(1250,9408857406568660320428),(1253,391851654649405462),(1254,69827377856604),(1255,69822679785510),(1256,123155772473377),(1258,4685909891717588557849),(1260,1139534965170151630),(1262,117108257234972),(1263,9371936899574268936264),(1264,508960090381426720),(1268,6509953049),(1269,508946892819054600),(1270,68010194880092555298668597),(1271,1080917243191697440),(1272,4169401049959085973529),(1273,100061396803607),(1274,64987622054120955110260871),(1275,30240126844950),(1276,68727664943149),(1277,508960090515644448),(1278,4169292949822187552793),(1279,69827377897527),(1280,83015275585544),(1281,62128917299217),(1285,69825297104947),(1288,16711606324),(1289,123709488275657),(1290,436871705521209361),(1293,8523364146484884848772),(1294,4685981958111478079561),(1297,2576168110887034289502884068704300),(1298,10133700633),(1300,4132561606655657492524),(1301,4132561614353581309996),(1302,4612240023311276949550),(1303,4464472393944773500953),(1305,108310284738645),(1306,1017930077441392789),(1308,4169432588350818664516),(1309,14295441480),(1312,8389361717),(1313,68725986992181),(1315,544997683157966889),(1316,633902378358955601204949336086),(1317,1139534415213011094),(1319,1157565308677881968),(1320,7379269648765816676439),(1322,959366786456289334),(1324,900799096821628960),(1325,572013783632502857),(1328,9372026980363044241609),(1329,328793011515498503),(1330,1139533865389334624),(1331,9298167940976811319452),(1332,8781690634850322014233),(1333,6509764630),(1334,7859159749997756465204),(1335,38387896282777701094899756),(1336,3800421132487614603289),(1337,140202699579596),(1339,69827377766485),(1340,1139532216055480524),(1342,139103053717710),(1345,9664471073),(1346,6509895697),(1347,16711360566),(1348,16711360565),(1350,508960090515800137),(1351,51133398310982),(1352,16711360564),(1354,224858651041824),(1355,1639378992027795500),(1357,3837138962656105013255),(1358,118211795779732),(1359,1134992876326035478),(1361,3837251556495415623705),(1362,123314270987379752888311884),(1364,172884214058004657791356654391719614857274),(1365,572024230469492830),(1368,1040455223410835663),(1369,38388006891179600975142974),(1370,118210789040275),(1371,118209782145156),(1372,1946361878),(1374,563009333156831302),(1375,38387490413869084560539692),(1382,9445881516150522241184),(1383,9445818456958974992544),(1384,9408979020803647135957),(1388,1035937873579024425),(1392,572025879736934494),(1397,140204713058492),(1398,9372026932528314458153),(1399,463918595878494230),(1401,4058752127208035786790),(1405,563017030140936269),(1409,1139540462862303355),(1413,8302034745000006516893),(1416,69827377872958),(1417,8892371098750474584199),(1421,1080973869852729385),(1423,6174711827),(1428,4462657519994195737160312458649670),(1429,508960090381426713),(1430,3136320334185749331972),(1431,4169432588350818648072),(1432,1153061709319626942),(1433,1153061706769506511),(1434,1787959290313760772),(1435,67103315660587294345584681),(1436,222108932562976),(1439,1035942826683719814),(1440,7583637536),(1441,3173083187703512612868),(1442,4575283472122610548780),(1443,572024230469156911),(1444,34088551653395),(1446,53332421550148),(1447,69826370822199),(1448,572010485097603104),(1457,1148557009912176828),(1458,1148536116574019785),(1460,508960089911697440),(1462,3837283095438514397189),(1463,8389361723),(1465,69825296998447),(1466,7933059328923166031904),(1467,807170154911494033511581073480),(1468,1040453574143418569),(1469,1148557009375387855),(1473,3837386676580274069545),(1474,1013427027301343385),(1475,468430992672219143),(1476,22542136057861),(1480,4685981958111545188425),(1482,8523595835),(1487,8523309088),(1488,40134926139417),(1489,50583239319571),(1491,1040449725718405270),(1494,69826370846779),(1495,1148541614467752086),(1501,8389361755),(1502,222105241526313),(1505,4648863265240792809516),(1507,968389382095954055),(1508,999917329072046230),(1509,38386863166017186210103340),(1512,116004651442244),(1513,3136297815087563980804),(1515,1153060609002537147),(1516,140203907670182),(1518,126457260597391),(1519,8523287566048020906046),(1521,77078245336349749439611014),(1522,563003286044188704),(1523,68725987065885),(1524,1013393487498772504),(1527,981902929958609095),(1529,1040453574143320214),(1530,968388282584014983),(1534,3837386668332997222436),(1535,77380661420845722727334094),(1539,130300651741276),(1540,1040453574142902404),(1542,1148557009375371469),(1544,17114800369),(1546,3837359659931050475552),(1547,391853301903335431),(1548,7583506449),(1551,2089231806845254059076751080964100),(1556,123709890928846),(1557,436900845800595473),(1559,69825498374169),(1560,4169401060405856100425),(1564,999917328870596761),(1565,1013428127484444822),(1567,508963389319012425),(1568,572019281996005438),(1569,4058752127208774164559),(1572,69826371108917),(1573,1148557009174143198),(1574,15839584420),(1575,15839584452),(1576,118211795796118),(1580,117106310848599),(1581,1842020078028251140),(1584,120960709206212),(1587,1040449725718257799),(1589,4612194978516762697760),(1592,137454457340082),(1593,120960574963845),(1595,53328260309014),(1596,3557138464),(1598,990909029500035205),(1603,9445881521099398504670),(1610,9335178530960543547549),(1611,2140029502325107499012),(1614,9445881515601102069975),(1616,118211594543254),(1617,117112082899092),(1618,1148544913002610895),(1619,53330475032593),(1620,14362312789),(1621,69827377741879),(1622,17114800353),(1623,277331514832676017345067860009),(1624,572024230469492791),(1625,123709353992340),(1626,122060220809351),(1629,16712081633),(1631,139104396001444),(1632,3557064723),(1633,40133852315665),(1634,4686036006805034360880),(1635,572025878663061559),(1638,1139528917520195737),(1642,4160987161),(1646,9372080965826292457557),(1648,1035932929870848134),(1651,15503753380),(1652,1139542655241158743),(1653,8523276336),(1657,563003284903239712),(1658,132506655056079),(1660,69822679760918),(1662,572004985123282969),(1665,508967238012370985),(1669,628928550730809070446285496345),(1677,120960709206217),(1678,824256599484973119),(1684,1067415241073754160),(1687,140204713058524),(1689,1148557009039925468),(1691,1466421),(1693,1139548160517439581),(1694,30829748465705265861550086),(1695,222109872660593),(1696,8522967772538641825847),(1700,140203907670214),(1701,1153060607928680605),(1702,727940178971584252433408524294),(1705,123709689569481),(1706,9445818456958840709280),(1708,1153061709319749852),(1710,127008023060646),(1713,123709286195287),(1716,9371959417022582866041),(1719,468412297619251205),(1720,7584096273),(1721,130857387614409),(1722,123709421158521),(1723,1004372544080191591),(1724,572025879535558743),(1725,8301998720048258031644),(1726,9335137992515777699993),(1729,77380144799410672321093833),(1730,10268082216),(1734,4464440855001540362265),(1737,105181121517887267174752284),(1741,9445818456959444263057),(1742,1139534415213011092),(1744,140203236188335),(1745,1837521980522930254),(1746,7315300397),(1748,40134926082070),(1749,391853303446970393),(1750,69827377405997),(1752,463918595274121235),(1754,4058752127208774099017),(1757,1139543212782469326),(1759,97926828689894800309157892),(1760,123709756727446),(1762,4649011904371877331020),(1765,1139537163924217958),(1767,9335061429123893952540),(1768,508966138500743209),(1772,1148557009912447198),(1775,436900846270390297),(1776,307043285955930541509908742220),(1779,1040455223679312073),(1782,483381),(1783,123709689569425),(1784,9371905340287721914396),(1785,53332622811168),(1786,16980582641),(1793,16980582625),(1795,21762140573662811898560516),(1797,1783487578738401321),(1799,9445872508952139899081),(1800,88520953921552),(1801,3837359664329499680836),(1805,1639378441399410732),(1809,999917329071923353),(1810,29017651170518961356374044),(1812,4686022496006420889679),(1815,1040455773166289031),(1816,1783478785128718412),(1818,68725181423645),(1820,27203967239142594794635270),(1822,391847256133115929),(1823,963883583378350217),(1827,463904850171043881),(1830,3557171245),(1832,4630945797),(1833,3320765255824928448565),(1835,3837138962656239230993),(1840,77379554490085665703985309),(1841,1135030266232430748),(1843,1139534415213011077),(1846,4685941425714160394281),(1848,53330475089945),(1849,4685941425713019543593),(1852,68726725238869),(1854,463904850170945558),(1855,62871780468309880617443461),(1856,1035941177416278183),(1858,8523849836),(1860,572025879736934455),(1863,17531453733450004876681220),(1865,30238717452307),(1866,3959857188),(1867,572024229798330447),(1872,8523726907),(1874,1787969185918369801),(1875,9408924972110023606472),(1876,7583809577),(1877,12818718761),(1880,8389492795),(1883,7583809581),(1885,508967238012370989),(1887,6510067737),(1890,30829748429675369062522886),(1893,222109872152620),(1894,4685981958661636407358),(1896,120960574529669),(1900,12282175528),(1902,9335034404227595763913),(1903,1148557007630541001),(1904,53332018634781),(1905,47831507476487),(1906,508963938873499696),(1908,12839492374438441771036),(1909,110621398517234025747955790),(1911,572025877991931983),(1912,12483657775),(1913,572025878663061566),(1917,38387896246746154290192452),(1919,572010485164662857),(1925,68725651382341),(1928,122602056712224),(1929,53332152868889),(1930,1080990367828746281),(1933,4685909891720541560857),(1935,3221610535),(1936,123709353599109),(1940,117108525670534),(1941,1013431426824708302),(1945,1842020079102066713),(1947,9335137992517053087797),(1948,122060556394709),(1949,1157565307067269232),(1951,572010484829167641),(1956,139103322218702),(1958,117108257234996),(1959,572010482681323537),(1963,572019282331631663),(1965,3800421130838347161625),(1968,132504910110884),(1969,139104396042404),(1971,8389492789),(1973,8486466154740724072582),(1974,8523364153085176357047),(1976,463918596079820822),(1978,623994324093756122520821670036),(1980,508960090381033489),(1983,11073413173),(1985,222109871972384),(1986,1153060609606656157),(1988,34088014839825),(1989,139102919499972),(1992,247727118711201797),(1994,811061),(1998,15502729255),(1999,314465485176818752197870370822),(2000,29140145479686),(2015,1139543211977023664),(2028,2751668241),(2031,572013781216305193),(2035,62128916865049),(2036,53331213230105),(2039,222854899623056136559195734025),(2047,4169459609948582707241),(2048,508967237542551593),(2055,9187564039927510933664),(2057,16980582496),(2059,1121520012474957848),(2066,85772108308513),(2067,69825498374173),(2069,463901001544704022),(2070,22541666271249),(2072,139102516387987),(2089,69827176570927),(2090,5963285945831363350983996258435077),(2092,69825095983126),(2093,3020234784),(2097,69822545469446),(2099,17046102048),(2100,17047142432),(2103,463901001746030614),(2107,110621398472192531379150926),(2114,77380661380312225092722871),(2115,83569393541149),(2116,436891499951816733),(2117,69822142816288),(2118,119860794826897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2608124 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ad409283091285 0x27ec265851b0126 0x210c3ea838f1656 0x1a5442688491096) (w 0x199400e8467091e 0x154a041c083000a 0x199433989fb0112 0x1f8402680898852)) (q (w 0x1c6459a88b28127 0x3aec38387250dc2 0xc6c18f86b50ba2 0x60c04440978632) (w 0xe8c5008bc88113 0x22440840b586ca 0x194c36880830126 0x20344038685003a))) (q (q (w 0x30541a186bc8107 0x7600e87ce8127 0x138c29780930fd1 0x132c247881519e6) (w 0xda438a4093895a 0xf74383852f0e9a 0x1acc2e886131d76 0x146c25686950632)) (q (w 0x3d63a6871481df 0x27e4297870707f6 0x1ac4445865719e6 0x22475f831901de) (w 0x27ec256851b100a 0x11d434a8b2b0852 0x1a140418005091e 0x201c408801d0306)))) (q (q (q (w 0x1f41db401d901a 0x247c5338403001a 0x119c3a1848511b2 0xc54041c3cf06a2) (w 0x26ec76f86d1193a 0x760028653003a 0x14044ce230f9d 0x1f840f887d681df)) (q (w 0x3f6077801c81f7 0x3f428d8ed901f5 0x7476c87dd003a 0x60c247814881f7) (w 0x3ec00e8937100e 0x60c28d892081f7 0x3ec40640fd9022 0x1f740b987e481f7))) (q (q (w 0x299c05489d10262 0x31cc00d80210322 0x40455b8489076a 0x2f1c4af8e2317fe) (w 0x32741e7835108ce 0x26ec3298edf0da2 0x24e44cf401b800a 0x153c265848d1342)) (q (w 0x3b641a88467178e 0x6c28d8ed9009a 0x1b4464e8083079e 0x3ec76f89bb0ca6) (w 0x6e4068005003a 0x33cc489831b1009 0xcf40a788070462 0x2a0a00ec3410d4a))))) (q (q (q (q (w 0x205400e891b05f6 0x46c1ca800d07e6 0x128c65a8bdd167e 0x234002846703ba) (w 0x76002801b15a2 0x865f384e30431 0x76406801d01a5 0x203430382150131)) (q (w 0x7400d800515a2 0x205456880048107 0x12c25440998036 0x1c6c0fd40a99d02) (w 0x1d42978a5881f7 0x15cc1e780fb0956 0x1c6c38682d10c1e 0x15ac403859f0d2a))) (q (q (w 0x13f404d80a9000a 0x183c233848f079e 0x3ea03ac71b000a 0xe34254804b007e) (w 0x2f40b08a6c807f 0x110410287050172 0x1ecc0eb8ce1048a 0x4dc029806701f6)) (q (w 0xb442b98075007e 0x1fa4679856b0e36 0x140958467100e 0x26440781830042) (w 0x2034041801d0036 0x259c3db800c803b 0x119c2bd87d511c6 0x1404480051156)))) (q (q (q (w 0x238c10e87e0807f 0x132c54e8361001a 0x119c2bd8731090e 0xea447187d68097) (w 0xd0c1b0804b001a 0x119c2bd8731153a 0x2054342880f000a 0x1d62fa800c8097)) (q (w 0xd94625803f0095 0x6c44181dd081e 0x1c8a01fc00508ce 0xc5455b81011e42) (w 0x6c0028baf007e 0x3045dd86268097 0xeac2118a9f024e 0x40409584750752))) (q (q (w 0x132c54e834310f2 0x1a1449b8467090e 0x12c3988811100e 0x7741b2840f1896) (w 0x6c5d788830af6 0xfe01f800508ce 0x6a025c3031091 0x6e01f80051426)) (q (w 0xfe3fe8c770fc9 0xbc46528a7d18e5 0x25c19e408388ce 0x27c214818314c6) (w 0x201c3328577100a 0x6c408800516f2 0x6c00280830f9e 0x18241784097901a)))))) (q (q (q (q (q (w 0x26e002801b0133 0x2f0a010c17d0041 0x27a435282571bda 0x21344288ebf0306) (w 0x25c04d87cf0d2a 0x276204bc80d1156 0x29f463880d9127e 0x128a04dc5690cca)) (q (w 0x1423388d10202 0x26c36889270632 0x25c24e8569119e 0x6c5bc84670ca6) (w 0x33c0064097800a 0x2ac41ae8609079e 0x119c24780970af6 0x24ba04bc0050036))) (q (q (w 0x2adc25482cd0722 0x22404b409b8392 0x3a941d5409f800a 0xc64304809a8153) (w 0x27c00d84671d7e 0x26e4068097000a 0x26c5d78609156d 0x25e00280970036)) (q (w 0x27ea041c0830f9d 0x1434a8b2b0126 0x13440688071022 0x72c71740938256) (w 0x19ac638828d001a 0x15a4467857112b2 0x6c04b86090e36 0x2fba00dc00508ce)))) (q (q (q (w 0xed421c8403125a 0x9c00e40979376 0x27da00ec0050036 0x3a4c276409b966a) (w 0x2e60138004813f 0x6c05ecad11029 0x26400240c1800a 0x6c30382148133)) (q (w 0x740608099011a 0x71c0d84099901a 0x2645ec85691292 0x1400d8467003a) (w 0x1a940df8340803b 0x388c00d8607009a 0x26600e80c1000a 0x3060ff8a2b1d61))) (q (q (w 0x221204cc0991019 0x26449b403f807e 0x15cc2e0401d803a 0x220c2f886ad0cda) (w 0x11ac3608a1308ce 0x6e002801b003a 0x22ac0098eab1099 0x6c00288150cca)) (q (w 0x201436880188027 0x4e00986730ca6 0xe8200cc0050092 0x764f8806b06ca) (w 0x25c01f88ab0095 0x3b7c4af84a10202 0x1423380190026 0xbc407887b68027))))) (q (q (q (q (w 0x743e78013000a 0x201c00d800508ce 0x2044009800516f2 0x13419f4013901a) (w 0x340c2e886b50632 0x1f5c332842904c6 0x6c0028e230fca 0x10a40c181348033)) (q (w 0x4c2338019100e 0x6600d8b1b000a 0x388c42e8fe90fc1 0x4c00c801b000a) (w 0x40404b803e8033 0x119c76f895f0942 0xfe00280131c46 0x21643ee804d1741))) (q (q (w 0x388c00d803f0032 0x7200cc0050026 0x4c077880708ce 0x4e408801b000a) (w 0x4c25080971271 0x203400c800508ce 0x6600280bd0027 0x234002846712e9)) (q (w 0x106c4d2850c803b 0x4d405a8cf3029e 0x119c23a81831712 0xfe00d85ab000a) (w 0x7401f88ab1085 0x1400980270032 0x6401f87ce8097 0x201c002804b1c46)))) (q (q (q (w 0x20340028013004e 0x213404088888027 0x11941b283431472 0x6c2d5800503ba) (w 0x4c40a86650f9e 0xfe09582e68033 0x66329801b0032 0xfc00280831029)) (q (w 0x2f4329801b0032 0x2e8200cc807000a 0x388c3e7803f8122 0x2172025c01b000a) (w 0x21842d480911682 0x4c00d80190096 0x12e65a80e68033 0x4c00284670032))) (q (q (w 0x2065d0801a8033 0x1ee425c84191cfd 0x1fbc08d800d0752 0x32d41b283430e96) (w 0x119407580210946 0x20e23387d503ba 0x841c5891f0fd1 0xd94080881b101e)) (q (w 0x119c0ee87650946 0x6c00c8013000a 0x4c00280830f9e 0x6600d85ab0032) (w 0x6600c81830101 0x128c65a811b00e9 0x201a03ac00508ce 0x119c02540198032))))))) (q (q (q (q (q (q (w 0x12c04480188097 0x6a040c0050026 0x12c00c8081007e 0x12c4038013000a) (w 0x4e4068013000a 0x7200cca63013d 0x2ebc080801b1b52 0xb9a00ec0050026)) (q (w 0x6c00e865300ea 0x2c6c2358ad8803b 0x140098a130036 0x2ac43e9885a8097) (w 0x22ac39884871852 0x284c00d801d1086 0x2ebc08084670af6 0x1400981dd06ca))) (q (q (w 0x6c6d480ef0096 0x4c0028baf0202 0x140098a13100e 0x20544c780048027) (w 0x14ec1e7800508ce 0x205200dc0130a7a 0xe6407e401d981a 0x14dc406801302d2)) (q (w 0x106c399404b8026 0x1a942a8867d0462 0x14dc0268ebf0682 0x14f429d83cf07a2) (w 0x4ac02586070036 0x5a4009851b1856 0x12e0098537101a 0x1d62338f4d1945)))) (q (q (q (w 0x1f3c40885a50125 0x6c33983990a6e 0x14ec1e7804b00ea 0x217c00280130a7a) (w 0x4c29e853b079e 0x1f3a00dc0050096 0x187448d404b80ea 0xf3c28d800513de)) (q (w 0x1d6009853d0a76 0x1d43e7818313dd 0xf3c00e80130a36 0x14009853d0a76) (w 0x119c2418938803b 0x14f429d83cf000a 0x12c00e87cf0026 0x14f429d83cf000a))) (q (q (w 0x203400d8fe90026 0x201a00dc0130a6e 0x7600d8005027a 0x2dd2025c01b100d) (w 0x14009804b0a36 0x268422389f48097 0xd44287809712c2 0x60440387e90f66)) (q (w 0x14f429d83cf02ee 0x4c002801d0096 0x4c29b880d0036 0x2f4a00dc8170027) (w 0x2d44338401d874e 0x12e00d8525051e 0x2f2c7658b73067d 0x154420d8c790eb6))))) (q (q (q (q (w 0x12c03ac28f16a2 0x12e40388090036 0x12c2a1876d0099 0x1360c180f88097) (w 0x20640a8f7f1ec5 0xf441b4806317a5 0xd0c1b183a9075e 0xae2b7856d0056)) (q (w 0xbb428f84cd0969 0x2d145968661175a 0xebc1a283490b72 0x159461f858503be) (w 0x13ec75d85af0056 0x5542e982531ffe 0x2044025880f0852 0x122a015c8070036))) (q (q (w 0x204432c84291552 0x136c0e889cd1dfe 0x6c01588070107 0x340c4698ea88057) (w 0x9ec68e8a0a8113 0x340c2ec889e811b 0x10a426684d91ba2 0x98c4c240938ce6)) (q (w 0x378446e85d100b6 0x3bfc2a687510a3e 0x24c04cc4290ad2 0xac025801b0ce6) (w 0x133426c889e8127 0x105c6e885d90132 0x12c04980830852 0xae408801b0056)))) (q (q (q (w 0x280c65386990251 0xae01588068107 0x14942a38a951b45 0x13344708abe8127) (w 0x24c5ca8c4909b2 0x152454a83c68133 0xeb204fc51f0842 0x2f4205ac3a91fde)) (q (w 0xd941b884a11c72 0x146c28f809f016a 0x237205eceff163e 0x1d6c5de80bb8176) (w 0x24f419b80ba819f 0x2e542a68421019e 0x26477f80bd00ea 0x2ee54287b28133))) (q (q (w 0x45406440bd8096 0x8dc31d87b11c72 0x3bac83b837d1226 0x1d4c0a188e11892) (w 0x1c0c37c87a3177a 0x13346d1875b0e6a 0x1d42a58b9509b2 0x50c19940c98126)) (q (w 0x1b8c38086db022a 0x1c941a4847700b6 0x178c1d483ad0e52 0x3244708c4907fa) (w 0x24c03a8b950a96 0x64c0db4093899a 0xbc01d800d03ce 0x11e41a18e39073e)))))) (q (q (q (q (q (w 0xd94254868708b6 0x146c28f809f016a 0x6545e5403b8242 0x1ec402d81b303d6) (w 0x2e543ad8bbd11ba 0xe9c0ca81ea80b7 0x24f45a68a6f066e 0x1534210805b0cbe)) (q (w 0x2c7c77f803b00ea 0x12c04c80bd0126 0x5340158607091e 0xae402812b0036) (w 0xac01dcfe90f9d 0x1fa2015c8070096 0x22ac015804b9dc2 0x1d341a78efa8057))) (q (q (w 0x3a543cc81971456 0x19640ff8eb10de6 0x204a02dc4cf09be 0x3e14539407585ae) (w 0x24e4da86b70cca 0x1f3a04cc2e10fad 0x214a04fc81305c2 0x2f642780b591da)) (q (w 0x1f52064ce53128d 0x2e1c08b40cf85c2 0x3ae6fa881281b3 0x3be46f83b11369) (w 0x237c4da853b1b75 0x173445640f196f6 0x15fc35b8a730d1e 0x3c401188df136a)))) (q (q (q (w 0xd4453986cc81e3 0xb5c18a40f98caa 0x3fa440340fb9026 0x346c40440fd81f6) (w 0x3f626584db01fa 0x1f3a083cdf10fcd 0x3f440488f313ba 0x3f626584db09c6)) (q (w 0x4562b485bb0a7d 0x21c208dc18912d1 0x346c430411d8126 0x23cc07687e51fd2) (w 0x3fa44ef412390de 0x4744798093020e 0xec4034107829a 0xec5e388048077))) (q (q (w 0x333479484671fbe 0x132c091810711e6 0x1bf43f4403b9012 0x3f407d803b1022) (w 0x205a01dc8231026 0x24e40a84cb0126 0x2a1c04989730f9d 0x24e40880931fbe)) (q (w 0x3f7c3e682d911e1 0x1fec07887ff12e6 0x11d426e809311ca 0x3f407d84cb0076) (w 0x205201dc8231026 0x204c01d80939bea 0x360c315403b81fa 0x14d433740f18d92))))) (q (q (q (q (w 0x3ee6308f39101a 0x1564599844304f1 0x3f635f816b0a6e 0xec26580fb1011) (w 0x41e12a84f081f7 0x340a08ec03b1019 0x380c08e41238832 0x2b8477288e8824b)) (q (w 0x203c40882630b3a 0x3f2093c023091e 0x49c07ec8170046 0x139426984cb1976) (w 0x3ec01d8125102a 0x5c4834403b823a 0xb5c224814b0ac6 0x165c36480f1079e))) (q (q (w 0x3a2416b880481e3 0x3c4011880f1022 0x47401d80f101fa 0xee2658125102a) (w 0x16b4363815f159d 0x2ad424940f19b3a 0x3f64708a9681f7 0xf3a01dc03b1025)) (q (w 0x1b1c2f688b51002 0x49636382f4823b 0x21c2093c9350fb1 0x5c1a7412999ba) (w 0x14c429a839c825b 0x4f61a48b6c826b 0x204a0a1c3690a55 0x2e8c08b414b85c2)))) (q (q (q (w 0x4c413f80310dc6 0x30ea0a7c183026e 0x4d408e415591ae 0x3c4092411d8a06) (w 0xe1427441258a16 0x3d84042860482c3 0x37b460f41678d3e 0x10920b4c27d1692)) (q (w 0x7a20b7c18304c6 0x27820b9c1b50466 0x1f3c0c188110076 0x1adc19a4185900e) (w 0x404a0d2c6690323 0x258a0c2c813030a 0x6a67338503026a 0x6c629a8f2b0269))) (q (q (w 0x6140d9ca411029 0x52e0a581858076 0x6d611d8fdf102d 0x52a0dbc2d910a5) (w 0x388a0dac813036a 0x6d454341bf8362 0x2d8a0dac813030a 0x1adc01185151072)) (q (w 0x4004723887e8397 0x2cc46ec83190ba2 0x72c7c2894514e6 0x199435b80ef0322) (w 0x6cc15980230cd2 0x3aac15b40ef950e 0x8c07785370d7e 0x61401d81b51022)))))))) (q (q (q (q (q (q (q (w 0x3be403814b1026 0x3b745f7840903b9 0xd5c68d8f8b14fa 0x21120a5c46711ea) (w 0x2f4424814b029e 0x204c01d82d7019e 0x22ac3c9848f01de 0x380c3c640bd9026)) (q (w 0x52e16b8852819f 0xec05e88ab019e 0x121205ec8111026 0x25c48f81dd01f2) (w 0x119c4dd88ed195a 0x20244d782d70606 0x212204bc9af1486 0x22ac656809705ae))) (q (q (w 0x25e40980ef017a 0x1f3c2e9859d02dd 0x25c01d88110476 0x1e3204bc8171026) (w 0x25c409803b2026 0x1adc0d94097902e 0x204c01d80970caa 0x205a04bc8131512)) (q (w 0xec6fa881512ee 0x25c60880971026 0x4b4054403b9026 0x1d2414d829f0502) (w 0x2aaa04bc4eb0ebe 0x3a9436e40a98a52 0x5423e40bd9c62 0x117409b813118b6)))) (q (q (q (w 0x33e52084e5078e 0x1b843928ecb1f11 0x15602a805d0db6 0x7242c8864b090d) (w 0x5f44fd405d8bd6 0x3e608687b481df 0x1b046aa87ab1b35 0xa44039410d831e)) (q (w 0x62c1e680290232 0x2042014c0ed170a 0x203440b823b14a2 0x1ce409803b1016) (w 0x4b611d8a1d1021 0x3c4421485e51369 0x204403988130852 0x1adc524414fa10e))) (q (q (w 0x53c3f4416f8cca 0x4004170414f900e 0x3ba0c2cdd90ba2 0x53c03981850a36) (w 0x201c3f488111026 0xec4054073901a 0x1cc41b881481df 0x203440387e91022)) (q (w 0x53e45b885280e7 0x21c40a780490fcd 0x9720a7c2db0a46 0x6160988b8918b6) (w 0x1214223843b130d 0x153c2658357077e 0x35c40c287b90116 0x22e16d88c3108a))))) (q (q (q (q (w 0x1f520c2d027102d 0xe640c2884514aa 0x3bc0a7808b05b6 0x22e0be881100e6) (w 0x204a0a7c0490fc9 0x224a045c08b135e 0x61603a8b4113aa 0xb5a0c8c0490fbd)) (q (w 0x1243f041b39682 0xb6c0c288090366 0x293c32a41859026 0x204c0c282d71682) (w 0x3bc039808b1236 0x1ce40687e903c6 0x2ae2045c3171089 0x6ca0c2c03b03f2))) (q (q (w 0xb5a0d9c81302ea 0x6140d9885d1742 0x20520c2c81302ea 0x6d640981b39c06) (w 0x405a0e5c2a50475 0x20220e5c1cb05c2 0x1ea42b041d1862e 0x63c2ae8def0a02)) (q (w 0x5e43dc418f8d7e 0x1f54429816b031e 0x74411d82a51156 0x1cc40981b50396) (w 0x5ae01d81851016 0x204c16c80451681 0x20440b58075008b 0x6160da807282d7)))) (q (q (q (w 0x4ac4f684cb1481 0x1f547448be8831f 0x8c0c781910f5a 0x6140b5881300e6) (w 0x3bc455808a80e7 0x1d4039c81100e6 0x1d4022807280eb 0x2572022c7e91022)) (q (w 0xa5a039c4290306 0x23b416b881713e6 0x204c01d880b101a 0x1214325897880eb) (w 0x2052045c357077e 0x27c409823b00ea 0x8920b5cfe700eb 0x5ac406418598fa))) (q (q (w 0x204c0db87e682d7 0x2874837816f031f 0x5be2ce881306da 0x1142888185100d) (w 0x175c7d0419180ea 0x43e131810f1ffe 0x43c0c78d2911bd 0x64450e842902de)) (q (w 0x11428888230b3a 0x1d413188131016 0x1d601d816b101a 0x20520a7c14f10c1) (w 0xec03c407580ea 0x204c0d9881100ea 0x3dac1c1891e80eb 0x7dc043808b0776)))))) (q (q (q (q (q (w 0x2f203cc02306ae 0x1d46358a6b020a 0x248407788070306 0x204c01d80790306) (w 0x203403a8673008a 0x20444068fe71022 0x18c41b687448117 0x166c23a80990852)) (q (w 0x2034409823b100e 0x1d4045803b1016 0x54376806c817b 0x28e438a83ad0e9e) (w 0x11d4768800d005e 0x137c6b8865b0852 0x2a341b6859b0996 0x11440980990476))) (q (q (w 0x22c40680751016 0x204c03c80bd0076 0xec03a8673008a 0x9f4087902a802b) (w 0x202c11d87cf150e 0xec40680151026 0x35a036c8070116 0xaac7948b41042e)) (q (w 0xd5c0c2891f0a1e 0x5403680490ce6 0x564088075008a 0x3a24036ccad102d) (w 0x1d440980150476 0xec16b88468117 0xb5c42540999026 0x55c47340bd8046)))) (q (q (q (w 0x52a06bc543029a 0x26405e80d7195a 0x54045804508ea 0x210a04cc0751026) (w 0x204c045809905ae 0x146c091855a8117 0x36c40b85d311ce 0x1eca04cc5051832)) (q (w 0x306404c86bf01a2 0x201c0118f150a0a 0x5402280ef1046 0x6b204cc8130116) (w 0x192c768856f0442 0x62c48c8505090e 0x2643e7850501da 0x5403a86730116))) (q (q (w 0xec03c408b808a 0x204c03a8673008a 0x141404581850116 0x564088045002a) (w 0x203400a858b1011 0x2e4201dc03b1016 0x1394064829b0c7e 0x19640548a4109a6)) (q (w 0x1e66568870808b 0x2022045ca870f9d 0x540778823008a 0xec409806d00ea) (w 0x17ec46040159022 0x35642f88a788077 0x205a022cc0d1bb2 0x540778c1119fa))))) (q (q (q (q (w 0x204c16b88051026 0x4c4082881c80eb 0x2a660b80999712 0x2f607780750306) (w 0x8c05e8cbb10fd 0x216a05ec813002a 0x5401180bd004e 0x3ac00a40bd9026)) (q (w 0x5d40ab88bc8193 0x2a606488150152 0x1d405e8fe908ea 0x177c6bc40d181de) (w 0x2e2426f8c5b078e 0x2184535898b0cfa 0x32401385230306 0x34405e8075002a))) (q (q (w 0x32ec42c40bd81de 0x5406880bd004e 0x243404c40bd9026 0x26607780750306) (w 0x11747718f9f1135 0x32638f8f71020a 0x204c01180a910d1 0x1d40778099017a)) (q (w 0x2a406488228153 0x219a03ac07501de 0x2f440980151976 0x14a474b40a98132) (w 0x20343648906817b 0x204c067880702e2 0x132c03a8099002a 0x208c05e8a4109a6)))) (q (q (q (w 0x3bc05482db0cb2 0x17c48424075902e 0x304403a40998626 0x3f200ac813002a) (w 0x22ac04540758cb2 0x26a00ac0151026 0xc6c53187251d8a 0x242419e820f0462)) (q (w 0x1fba045cf910682 0xeb204dc7f907fe 0xdf2054c0590b8e 0x94292875707b2) (w 0x2cac03989fb04fe 0x7d440881830852 0x92039c817002a 0x2cac4fd84fb07ba))) (q (q (w 0x20440c180150ba6 0x1f3c4068073102e 0xae0158808804b 0x5401680130289) (w 0x202a039c025102a 0x2400a80bd8026 0x964088073004a 0x2032039cdcb1115)) (q (w 0x135c04b4025804a 0x943e740979482 0x3262678c30804b 0x15e2067ca2518a1) (w 0x1844078b430722 0x399c09b813100b2 0x33e83380cf102a 0x11c4028c671e51))))))) (q (q (q (q (q (q (w 0x22ac40788151b3a 0x33e01280cf004a 0x7620e84230039 0x1c442b38775020d) (w 0x11f41ec819b0e16 0xa046608461163e 0x169409e80a91686 0x18400e40d1802a)) (q (w 0x4dc63c80d100b2 0x22c40484c70262 0x7606780250a86 0x15a430985af0a7d) (w 0x14fa045c09b0ba2 0x26e2b487bf0aae 0x14c4333814708e5 0x15a404d82010ae2))) (q (q (w 0x542d283430116 0x2a427b8947101e 0x22ac0ba80150b4a 0x17441ff408b862a) (w 0x198c40788171892 0xc54045841d0846 0x7440a85431012 0x764058025019e)) (q (w 0x40c69e82351d51 0x2a8c6d48ded006e 0x98c6c68197032a 0x7600e80150b4a) (w 0x1fa426581a70ef9 0x5d4365881712ee 0x52433980150ca6 0x7600e80251016)))) (q (q (q (w 0x107421182291881 0x169424d832320a6 0x16403087888117 0x19fc14f40a9826e) (w 0xa7a067c0151c9a 0x50a068cded192e 0xc843b78ecd0cbe 0xe5c2c240d78ba6)) (q (w 0x35c7ca80eb8b06 0x3a8462487290efe 0x150c04585d30b4a 0x7401280cf002a) (w 0x6ec2c440d7902e 0x33c3c540ef86e2 0x22c2d285d301de 0x9440b80150a86))) (q (q (w 0x3aa00ec0d7003a 0x54c19d82570c16 0x2f400e408b8c7e 0x415436d401d802a) (w 0x57440a40bd8e32 0x35a40578898819f 0x30c40b40d7891e 0x27f2061c399002a)) (q (w 0x2f43928e0b1e3e 0x36ac7718133020a 0x30c00e40ef91c2 0x30c62c802c8187) (w 0x112a07ec015003a 0x3fc23489c504e2 0x36842fb8e3f0016 0x18241ff87bf1252))))) (q (q (q (q (w 0xc5440781c90ad2 0xb424783990282 0x2e00a801d0186 0x542d28ded01dd) (w 0x2e00e800b00d6 0x2a3c31f8c3f1c49 0x3d9c520829b0b62 0x541b685a500de)) (q (w 0x18fc61f8096805b 0xdb42d2806f0536 0x942a1802d002a 0x2e00580fd003a) (w 0x119c73390310591 0x2e0058810803b 0x16dc08280bd0f29 0x23847b3813307ba))) (q (q (w 0x542d58ee31482 0x1f3a012cdab00d6 0x2adc525400b8016 0x414c075402d9cce) (w 0x25e2e9863b0c7e 0x27e421781ef0f15 0x2f66f688a50cb2 0x2060058081101d)) (q (w 0x19e0338181026d 0x52040c0811009 0x3be40580c38036 0x214a07ec01b1015) (w 0x1eca07fc8470026 0x2d0c660819304ee 0x4c4029805900c2 0x60c1598067026e)))) (q (q (q (w 0x204005880f101a 0x40e016881480cf 0x13041cc86c70139 0x40c40a800b0392) (w 0x202c0408067101e 0x2234009887480cf 0x2264009887a8103 0x540678066813b)) (q (w 0x79c7ce850c80cf 0x3d8c62781930686 0x5403585ab0b76 0x2054033800b101e) (w 0xddc6d68a2880cf 0x25dc32c867707ba 0x416108880c8207 0x181c311831d0205))) (q (q (w 0x3bc083c0670016 0x21cc0098886821f 0x181c10a880c8247 0x205a09ec0670016) (w 0xc6422a4107820e 0x5062f58e3d14d2 0x1b040a083ff1009 0x4f440781070bd6)) (q (w 0x43c012810f0016 0x96005860700ce 0x19e11983231ce1 0x19c0c18c790151) (w 0x2052033c0150b3e 0x2052054c7e901e2 0x11ec1a184cb1e6e 0x20340548809128e)))))) (q (q (q (q (q (w 0x202c14d86410016 0x19e012806709c2 0x181c0338ded0205 0x2052033c0ef0016) (w 0x1646df40a985e6 0x1c2c38882950e9a 0x2bbc01b803c80b3 0x18fc3208db50b0e)) (q (w 0xdb42cf819b053a 0x39441d54037802a 0x541b6859f00c2 0x1866d28f66807b) (w 0x22ac01e8059006e 0x167c037836d1bda 0x1bc05480151b62 0x9403380150b3e))) (q (q (w 0x10d40bf8f32806f 0x181c52d8523078e 0xfd438f83d30a66 0x541b6859f145e) (w 0x3cec730886e807b 0x203405682f301ae 0x371454784e11482 0x1bc5d081710a92)) (q (w 0xf4c299851b0832 0x167c51783f50e3e 0x181c00a803d06da 0x2c012803700ce) (w 0x12ec675400b8f9e 0x137c78583a8804b 0x58c4d840378842 0x16c5b7403d8cb2)))) (q (q (q (w 0x56a02cc0150b56 0x3a9c21e87eb0132 0x164394405b8d82 0x542d5806f122e) (w 0x1a40b9891280b3 0x16ac4d9883b0182 0x26cc3ad8059002a 0x16ac0378a5b06e6)) (q (w 0x2a9202cc36d002a 0x1bc5148715157a 0x1cac3a7836d002a 0x1e641fa80f480cf) (w 0xf5454786f31456 0x16ac0378b6f1d62 0x20ea04cc36d002a 0x1641f8803d00d2))) (q (q (w 0x1bc52d83731366 0xf61b680150b56 0x16612882390675 0x1e9433c85e70e11) (w 0x19c39583c107aa 0xdb400a85ab0132 0x35cc423403d807a 0x19e1ff88431096)) (q (w 0x1a62dc81390c35 0x2154421801d10b1 0x39c41eb401d8fe2 0xc8c30c8ee5168e) (w 0x95c7ab85db07d2 0x2a65128ba68133 0x17c70785ef0609 0x4c449405f8d8e))))) (q (q (q (q (w 0x284c43540ad90ee 0x1e1c3f440c190ba 0x3be3df884481af 0x2a4026c04d1011) (w 0x2c0c188ab100e 0x37b411640f1901e 0x3d619089cf0e7e 0x7404d8d3705a5)) (q (w 0x181c2b480f51086 0x7600a84e10026 0x7404dc12510b9 0x218442c84e10fe2) (w 0x284c07d8848803b 0x2f7a07ac3850026 0x273c3b481af0a36 0x116414d40fb8642))) (q (q (w 0x4c409b80311006 0x1fbc05287b88207 0x312428d87bf1092 0x40c0bf80670ba2) (w 0x138430380f501de 0x29600a838501f6 0x3d44248f6d0195 0xe145d38a1316f2)) (q (w 0x10dc02f83ce8197 0x219c3f988451bce 0x540658811022a 0x138407d80a5102a) (w 0x203c078801d070a 0x7600a80fd0016 0x202a02fc7bf01fd 0x7600a80cf003a)))) (q (q (q (w 0x2012052c00b100d 0x40409980530d12 0x1d243b84053974e 0xf641a684b309e2) (w 0x1b644a385d10d36 0x3bc033863b0332 0x31e414d829f0306 0x14c24784e1101e)) (q (w 0x7440780a5070a 0x22ac02f88ab0016 0x5424780a5070a 0x824039401d901e) (w 0x205400a801d00a7 0x123c0ed8080803b 0x6bc192405f802a 0x7402f89091aba))) (q (q (w 0x121202fc0c3014a 0x60c05440679b9e 0x13847b6806680e7 0x119c50980731092) (w 0x153c05b8d9280cf 0x197c34b85511be6 0x7843b08e710c86 0x20941408cc1018e)) (q (w 0x138409881370062 0x1dd43a68a951712 0x7400581831f06 0xf0c46d82868063) (w 0x1ca43b580690782 0x13842d382630132 0x1a600a8ded1fb2 0x379c6a986c70c41))))))))) (q (q (q (q (q (q (q (q (w 0x1a440687b31022 0x13847ec88090fd2 0x2940188067091e 0x17c00e800b101e) (w 0x238400e40318186 0x5402988150062 0x35c403401d902a 0x123c026800b09c2)) (q (w 0x51400a40319156 0x215c16d8854809b 0xc4026899c80a7 0x13600289148063) (w 0x4ba02fc65305d1 0x384371805501b2 0x18fc14080971d96 0x37b41a0833d0c76))) (q (q (w 0x5d445586830536 0x1a8431b8c4280ab 0x19e190876f0c4a 0x3ac6a685df06f1) (w 0x408b843f0c7e 0x1ca43ab86e30006 0x66f687210e2e 0x171c5c380330b0d)) (q (w 0x18fc14086e10007 0x37b439480010536 0x2d0c70381328003 0x18fc14081990006) (w 0x31e40bf829b053e 0x123c45580018002 0x1dea001c00b003a 0xfec5bb852b0eaa)))) (q (q (q (w 0x1a8431b865f0b06 0xce2f083230d3a 0x11f422f852b114d 0x1ca400b85df0efe) (w 0x94484816900ce 0x5e6f680330642 0xc424780330005 0x61a001c01d0016)) (q (w 0x21943fa9031010e 0x54532885700aa 0x2012c01505e6 0x9409d80170066) (w 0xc400a800314ca 0x219a000c00b003a 0x9b46a540038d4e 0x21543f980179f7e))) (q (q (w 0x30436384e1023a 0x2c01885770006 0x7400a80010b32 0x9604d87f08007) (w 0x1b1c22688310445 0x5c440680251022 0xc400184e10206 0x5400085990016)) (q (w 0x1b1c00b4003803a 0xc3c67480531af6 0xc532880b015e 0xc400a80010b32) (w 0x2022000c00b003a 0x5b442b40039426 0x194c1748000802f 0x284c4384001802a))))) (q (q (q (q (w 0x960098863110e 0x24140af88ad0d1d 0x354c2ac87ab181a 0x33435d80b1044e) (w 0xcc443e8d3311fa 0x1345328017015e 0x3f200bc015004a 0x15dc00b801505b6)) (q (w 0x7400580310002 0x5e1088001902a 0x7642b801310c5 0x5e00a801701f9) (w 0x852012c00510e1 0x2600080170012 0x268a00bc05d1021 0x594408403189be))) (q (q (w 0xe001880a8067 0x416424a810906f5 0x1361e2852708c6 0x134277895501a1) (w 0xc3c2d887570eea 0x25dc7428d3f13f2 0x92029c65906ee 0x201c00a813b009e)) (q (w 0x20aa027c053101a 0xa6a029c0150b32 0x3d9c6f680610116 0x13c02980150b32) (w 0x134277404f9156 0x18439587590eee 0xf741bb813b1bda 0x138400a89771d0a)))) (q (q (q (w 0x5c40b404d820a 0x1fa44028505101e 0x2044589880e802f 0x3dc0728087001a) (w 0x201c27080170fd2 0x5409d80251156 0x221c05c8880802f 0x13400b805390b2)) (q (w 0x4004804f002a 0x18451440178016 0x3a141ee864d1bda 0x92026c04f12ee) (w 0x14c00a813b0066 0x2c0278017009a 0x5e0008009002a 0x202a001c003100d))) (q (q (w 0xddc06840259426 0x5c001895500c2 0x2440680010016 0xe00288168003) (w 0x400e8123004a 0x540058009002e 0x2603081bc8003 0x1f3c000805f0029)) (q (w 0x2e16d81c48003 0x2984249846f0f3d 0x9676c8000802f 0x10f429c890f190d) (w 0x960128804809b 0x136360804d0f4d 0x2012c8ab0049 0x422c7d0404f8092)))))) (q (q (q (q (q (w 0x3b44134053804a 0x15448d805280ab 0x5400980010a82 0x119c65085ff005e) (w 0x13c0008e230242 0x319c4b386d4809f 0x388c00a8013009e 0x409084671942)) (q (w 0x11f4404404f862a 0x116c45d837f0686 0x4c5e3838700a7 0x1560008121002a) (w 0x384202ec0bb0049 0x17e05588091dc2 0x34042813f00ba 0x32842a084c301ba))) (q (q (w 0x409080131872 0xc540278055002a 0x20c17c881080bb 0x4fc02f80250f66) (w 0x11b423788a9001a 0x4090805500ba 0x129202ac04f062a 0x3a4201800d00a6)) (q (w 0x54009800101be 0x14c025880880a7 0xc54000812100aa 0x54027802b009e) (w 0x9440fe402b901a 0xac061404b804a 0x13e83180248057 0x1b2a029c2d50001)))) (q (q (q (w 0x54329800102ce 0x242c4084055804a 0xd9402a8d7d101e 0x158c28d8ab511de) (w 0x354c5858509001a 0x4c0aa807b0eba 0x540c5813f1b82 0xac18a80010242)) (q (w 0x205405e807480ab 0x1b7c3c888071012 0x946f688e10096 0x234131808e80bb) (w 0x3ba479b86631022 0x251c36c8343068a 0x19cc28588071012 0x13c101877300ba))) (q (q (w 0x150c6f688e10536 0x123c0008121029a 0x15400a80250096 0x30c015831500a6) (w 0x34017804e80a7 0x402980df01d2 0xbe00a848f01fa 0x20240908dc1037d)) (q (w 0xc543f488151c6a 0x13e01780010056 0x2042029c1790049 0x3d243c7880f1aee) (w 0x5541a98ce71ec2 0x204202ac00111ae 0x386c47589131c52 0x1b641a284cb09aa))))) (q (q (q (q (w 0x202402a8807128e 0x18ec0c9802d0f22 0x238414d829f0dbe 0x14c19c87b31bda) (w 0xc5409087e90096 0xac012804f0ce6 0x123c07e802f0002 0x1044d6402b802a)) (q (w 0x400a804300f6 0x102445d402d804a 0xe1c253802f877a 0x408f80150026) (w 0x269c56c404b805a 0x4c012804b1636 0x12e000811f002a 0x168400080851379))) (q (q (w 0x286a027c025002a 0x58450d4055810a 0x9441f801480bb 0xe140178bf280bf) (w 0x4c025804f00be 0xb4491402f802a 0x1740b38888805b 0x169c0098155005a)) (q (w 0x48401280150b42 0x4090802f0002 0xac01280150652 0x104c6b9402b862a) (w 0x1c08f8c091176 0xe142da4007870a 0x1c02a88ef001a 0xb662c880a800f)))) (q (q (q (w 0xc2017c02b002a 0x26c47778039124a 0x32bc3208281118e 0x2bec18e84cf039e) (w 0x35e429189771d0a 0x4ac48b86591de6 0x202a018c0250002 0x28ec00040398056)) (q (w 0xa628280288097 0x13e01280bb1019 0xdb402c80370011 0x1ef202ac0250072) (w 0x73420684111296 0x3a9c5ec8d490882 0xac40b880f0bd6 0x204400080490312))) (q (q (w 0xbc018804b00aa 0xe418a82b3101a 0x222015c7e9009e 0xc402584291bda) (w 0xac39683150566 0xbc0128039101a 0xf429687c28057 0x98412887c50f76)) (q (w 0x83416683190676 0x24ec05080430082 0x46400680290c9e 0x209c1b08959090e) (w 0x62c5c285050522 0x2bc012831501da 0xac01780150072 0xa63f480010092))))))) (q (q (q (q (q (q (w 0x2b346aa84f5079d 0x44449d40318d82 0x121c08c800d0c9e 0x2e1407683610522) (w 0xac18a85050002 0x940148ea90632 0x840a740298fd2 0xa405780010256)) (q (w 0xae40680150072 0x5f484486030ce1 0xe4406802900a2 0x13ac004402b8056) (w 0x2fa004c97706ee 0x25dc1bb8cc5063a 0x941318ea91d0a 0xbc0048816807b))) (q (q (w 0x14c3d940098052 0xac004810d0052 0xba004c8110002 0x1ec436d402b9482) (w 0xa0420e82350ebe 0x37b414d80891786 0x135c275829f032e 0x3aa4131803d0056)) (q (w 0x1cb402583150566 0x94014802f0012 0xe40378809002a 0x16ac51d4009802a) (w 0x9400a80010053 0x162c40480018012 0x358c01c40098072 0x540008009101a)))) (q (q (q (w 0x2cda004cd850003 0x6e43c040158a36 0x253465040258642 0x119c3b285f514fa) (w 0x1b5a015c001102a 0x18b43788259014e 0xdc414180c50226 0x39cc2f089810582)) (q (w 0x16ac41a85df0372 0xac016402f8642 0x41838c948057 0xe60008a10805b) (w 0xd2015c02b0145 0xf610580358002 0xeea020c32119a9 0xd5c073838700fa))) (q (q (w 0x409c3e640438002 0x32fc3ee8645005a 0x1f9c38d811d0b76 0x405787db0026) (w 0x155408086e48097 0xaba027c5d30642 0x1e843e680772112 0x1f7436788cb127a)) (q (w 0x1f9c19087e10ca6 0x405787db0026 0x1cc409a8cb480a3 0x119c0288d9d0a06) (w 0x12c00080af0fb6 0x2bc3ed80430fae 0x1f52021c02b102a 0x40158043126e))))) (q (q (q (q (w 0xc8403b833c8087 0x32fc322802d023a 0x3f4000871b0b76 0x1e843fb404b815e) (w 0x1fa2028c0010d9e 0x104617805110f2 0x3f400080130ca6 0x2054015804b015e)) (q (w 0x449b40138086 0x108c25588e88087 0x4c02188048097 0x1f3a009c815028a) (w 0x15c17340518056 0xac00980510ca6 0x401f40138002 0x14e00083b8807f))) (q (q (w 0x39c1c386ab0775 0x204a02ac00106ae 0x176009805980a6 0x17e02a80230349) (w 0x204a030c1a91b39 0x6e44f540138026 0x154403406780d6 0x2122034c1831742)) (q (w 0x2204131897b1422 0x1a4030888700ee 0x4c24c8df500be 0x2054233802b00a2) (w 0xea02fc00100ba 0xee000871b0d8e 0x240401683890919 0x4288856b060e)))) (q (q (q (w 0x4288856b119a 0x86c2098a7c805b 0x16ec5758d2f008a 0x265c42140458d6e) (w 0xc045eb406190b2 0x9bc31a40698002 0x10ac2a887b90832 0xb8c425406b94e2)) (q (w 0x2122035c52300d6 0x1a4035887f14e2 0x1e84508807700c2 0x8c2dd80270d86) (w 0x1fba030c0011c06 0x12fc01684191bbe 0x2844000884306ae 0xb600088410a46))) (q (q (w 0x42340858a150f85 0x12fc5088f8b1096 0x8c016885b06ae 0x9943e0402d8002) (w 0x3e2c424908d0372 0x16741ab84bf1422 0xb4440885910fe 0xb60008e030046)) (q (w 0x184016812d1019 0x202c028802b00ba 0x20540098e0300be 0x2844685888c8057) (w 0x9c029804510c6 0x395a016c0010046 0x224c57687cb0b3a 0x12fc7c588ed211a)))))) (q (q (q (q (q (w 0x6e4403800106ae 0x2d2016c053005a 0x2232022c0011422 0x8c022802d11da) (w 0x453883b8805b 0x1145088804808b 0x2054028802b005a 0x4009805f1016)) (q (w 0x4e0098023101e 0xe02015c00101a5 0xb60008357105e 0x228428d894d12bd) (w 0xc8400080130bea 0x39b441e40459016 0x181c01480518642 0x98c67540298026))) (q (q (w 0xa458d805100bb 0x11440980130092 0x15c2014c7cf0056 0x4c3398c4d00e2) (w 0x28b2022c0010e36 0x1cd2028c67b063e 0xc7c2f3879d006e 0x2bcc290851d1706)) (q (w 0x16ac0dc832d06da 0x195c0f689aa806f 0x56c2f5840717c6 0x25247538d4912de) (w 0xdc40788170002 0x3f424780490566 0x3e201bc6070026 0x1d7c3ad80630e0e)))) (q (q (q (w 0x2ca202fce13165e 0x14841f683670996 0x16c402f8d6f134a 0x10a4064825b1ba2) (w 0x3d3423a881104c6 0x3f451d85ab006e 0x400980290012 0xce40188816806f)) (q (w 0x203a018c43d0f8e 0x124018881700b6 0x3d3465983cf091e 0x19e2018c0011162) (w 0x156c2658ea900a2 0x10b419c87b31bde 0xfcc40b85391022 0x22c47a68cb3079e))) (q (q (w 0x28ec01880130b56 0x2407e8037101a 0x1f3c40980010052 0x3f44068c2f0053) (w 0xc640680291e26 0x21e41908cd50fe1 0x40138857003a 0x740608876803b)) (q (w 0x21e4405401d88ea 0x257c3fa40378002 0x146c2a28101006e 0x19641908cab132a) (w 0xc8441e8013003a 0x3f200ec01301fa 0xc400e8cd50642 0x160442d401d8052))))) (q (q (q (q (w 0x1dbc0e089cb0582 0xde08586590642 0x1260b2802d10b9 0xb04141836f0e81) (w 0x1dbc67c89cb132a 0x42c32c85e90642 0x16e2cf834680a3 0x16c40b804d101d)) (q (w 0x150c009804900a2 0xc4014801d1022 0x1264ff8012803b 0x3f200cc0191671) (w 0x14401b40498092 0x31340228f74806f 0x1c6c00986730ad2 0x36c40780010ad6))) (q (q (w 0x42c66187e90a0a 0xb401b880700b6 0x150c02480130c0e 0xdc0ba8018806f) (w 0xc400e802d100e 0x32aa00cc8130052 0x19648458b9f1446 0x6415982e6803b)) (q (w 0xac200cc0290256 0x20143e780298002 0x6440240318032 0x2445a080328033) (w 0xfc00c80010086 0x6601880190086 0x3fa4406403192fe 0x640298055100e)))) (q (q (q (w 0x3ce426589768067 0x4c019862b0362 0x205a019c01900aa 0xde01980191822) (w 0xfe40380671021 0x222443f81830725 0xe3c1c9404590b6 0xfc4218849109a)) (q (w 0x8c233812b008a 0x1afc1af403f8002 0x20444b58319102e 0x4ac43c80470046) (w 0xcc01b803f0002 0x202c00c805500a6 0xee400c40338062 0x42c73e40378002))) (q (q (w 0x9c5388806807f 0x203c01980370062 0x1aa2013c0190046 0x15ac0068e6306ca) (w 0x259436284851eb6 0xb446c89790c96 0x4c3398357097e 0x29c401388070002)) (q (w 0x203c01b80330062 0x4e40280190046 0x40098a110031 0x6669d818c8027) (w 0x6418390250679 0x42dd8cbf0c8a 0x9e11589cc8033 0xc8400c8815024e)))))))) (q (q (q (q (q (q (w 0x1f543ec80050fce 0x1c6c0098d850fc6 0x5445040198002 0x21c442288690642) (w 0xb601380fc802b 0x1f0a018c5a117f9 0x2043fc8f4f0236 0x6ac156894f0062)) (q (w 0x426d802d0326 0x8400a8151100a 0x150c00386070026 0xbc43440159026) (w 0x3f2010c87110aa 0x205401084db12ee 0x301a010c0130c0e 0x174400e81a30a8e))) (q (q (w 0xc84655876f132a 0x15dc30380130cb2 0xa6433a401d8002 0x15c42d783cf0546) (w 0x4a45198c4f01aa 0x15a467a801d10e2 0x400988150042 0x23244bb80fe803b)) (q (w 0x204c40a8013003a 0x560158815002a 0x1c07e8025101d 0x1dba003c8050a86) (w 0x1be43ac401d9606 0xa145c383790226 0x260416085df0afa 0x6e441a802f1ce6)))) (q (q (q (w 0x181c56c880f0642 0x1744154801c8043 0x8441984151ec6 0x3f400080130b76) (w 0x544098007100a 0x1440940078056 0x1f3c40580070026 0x560098808800f)) (q (w 0x1c1908ea91021 0x204c40280fd0056 0x766a0862e800f 0x72010c3211cda) (w 0x205419080210b42 0x232446a401d998e 0x4c00e884500ca 0x162c438401d891e))) (q (q (w 0x4c0028019003a 0x169c0104019800e 0x76663881519d2 0x864228a471099) (w 0x744388a471125 0x1c00c80090042 0x2a00cc013000a 0x643ea87e7198e)) (q (w 0x204c0038013000a 0x144cb8870800f 0x235478d81288017 0x2e002800b05be) (w 0x2c4228f3f10a5 0xf41e7400b800a 0x2c61780fc8033 0x1e40280070026))))) (q (q (q (q (w 0x204a001c0130005 0x5dc4bd4007800e 0x2e26e801104c6 0x1f3c0008a91000d) (w 0x7604980068023 0x304400a8a77102d 0x764088007003a 0x860c1896d102d)) (q (w 0x195401086b71029 0x1fa010c0010772 0x25c40f4402d8002 0x11bc5b283cf06a6) (w 0x2fd4071802d001a 0x106420f852f0956 0x1ecc48e8be516d2 0x3de4131848f0306))) (q (q (w 0x1fa2006c00109b6 0x19cc366800d0016 0x6e42ce896d0042 0x19540c186070a86) (w 0x203c00080150772 0xee4003400b8046 0x3c4c405400d8002 0x1c00e80110016)) (q (w 0x60c059896a8017 0x3478a880704c6 0x7430380070046 0x1e40280110016) (w 0x1a410585ef0829 0x252400988150d8e 0x10f40bd400b8002 0x1f74363803b1e92)))) (q (q (q (w 0x3600080070012 0xa2a008c001033d 0x40ce401d8002 0xb600084968043) (w 0x1e12017c0010df5 0x437340318002 0xde00081a28067 0xfe201ec0011291)) (q (w 0x438d40458002 0x1260008056808f 0x5ea028c0010121 0x40e140558002) (w 0x3400487e08003 0x94409400d902a 0x5416d880b1bea 0x223a02bc00d102a))) (q (q (w 0x21dc012805b8dee 0xb6c00680570fc2 0x3f444b400d802a 0xb6c4058df50002) (w 0x60068015102a 0x4056805b0fc1 0x600a82db001a 0x6a006c0071019)) (q (w 0x9637b8813004a 0x177c4c0899505c9 0x196419088350bc2 0x6e4002813b1ad2) (w 0x3401280130146 0x1f3c00a80010056 0x9601a8ef08003 0x20f2005c00b101d)))))) (q (q (w 0x4006800b0642 0x3400a813b01fa 0x94489402b8146 0x39e475883cf09ca) (w 0x16bc2de8401139a 0x174401b89951956 0x15a400983211622 0x1f6c67a8659007a)) (q (w 0x1f8c026813b0fce 0x2c01587df0046 0x20440068001002a 0x134c19089508003) (w 0x10f402a400b89ca 0x96363803b1e92 0x15c01310de 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,100063074770968),(1,1032313),(2,17114497145),(3,1491041),(4,1253416),(5,38388006891179600975142967),(6,1835190),(8,103366039732372),(9,213),(10,84),(11,9372026980363715403977),(12,8338896708499991281836),(13,14429438073),(14,1532083),(16,160531650748420),(17,2040039),(18,139104395993128),(19,738660166266486869),(20,1499289),(21,1085491213576601640),(22,16980091054),(23,139104261480615),(24,139104395993245),(25,124256760733844),(28,2039991),(31,3800421126440300650521),(32,69822679588889),(33,1499176),(34,15168208936),(35,1351720),(36,12281937945),(37,542251892903603425081272418377),(39,7932671970977170382903),(40,1499169),(41,2039848),(44,983080),(46,69826572116009),(54,16711950462),(60,1121520016501489748),(74,9372026980363782176934),(78,1134976383652405334),(79,8053391384),(91,11953873010817193541636),(109,123705863938064),(121,37783433372961038242529324),(157,123703179010133),(172,16980295801),(208,139103388934184),(227,127005338427432),(253,792724804889280552),(285,2039910),(355,1139528367697264668),(367,16979255381),(371,136351656902697),(395,5839167517),(616,15905841277),(643,1824008432324231172),(682,69826370789398),(774,8855473066865884733464),(880,222652312633348),(903,3252517),(914,217707194990636),(916,222105241501740),(931,572019281995685929),(932,3252549),(1040,524947026748403106550892535833),(1044,1139547059529613432),(1078,116556286443604),(1122,572017631520391223),(1211,8523849820),(1216,69822679760934),(1228,69825297047590),(1306,1017930077441392789),(1336,3800421132487614603289),(1357,3837138962656105013255),(1369,38388006891179600975142974),(1447,69826370822199),(1476,22542136057861),(1487,8523309088),(1488,40134926139417),(1620,14362312789),(1621,69827377741879),(1622,17114800353),(1624,572024230469492791),(1629,16712081633),(1716,9371959417022582866041),(1722,123709421158521),(1860,572025879736934455),(1863,17531453733450004876681220),(1883,7583809581),(1963,572019282331631663),(2015,1139543211977023664),(2055,9187564039927510933664),(2070,22541666271249),(2093,3020234784),(2117,69822142816288)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2608124 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0xd600680311029 0x27401a80410ff9 0x9444a8001091e 0x9a012c00d1976) (w 0x1c00988091566 0x11c01280278642 0x6c4094025891e 0x6e0068cbb004a)) (q (w 0x6c0958cbb05cd 0x9a00dc001001a 0x202409d82e7008e 0x146b48159102a) (w 0x3409580130ca6 0xcfa002c01b0002 0x1e47df8321049e 0xac4368a7110aa))) (q (q (w 0xb1c41482df02ea 0x4c40a80311016 0x9e0028058804b 0xc84436803f10c9) (w 0xc600288128057 0xd6190803f1015 0x1fe428d80db201d 0x42c18b902d1956)) (q (w 0xc4011803510ea 0x1401280130056 0x9c000800d0036 0xc641088648057) (w 0xc4003800b12ed 0x401f80130002 0x204c011880f0642 0x1401280270056)))) (q (q (q (w 0x6000800d0036 0x14000806d1025 0x4c6ba4001801a 0x20140008810800b) (w 0x4c00487d88003 0x1f7c306804e8017 0x6e00086070012 0x2604016827b0021)) (q (w 0x17442c881af038e 0x11451a8343118a 0x4c00d8569002e 0x11c34a80010c0e) (w 0x27c005800d102a 0x2474487de8017 0x15ba004c0010016 0x2c004856909a2))) (q (q (w 0x16640274009808e 0x2e02c8001101e 0x46105801d0021 0xea41e7804b1331) (w 0x16441b2838b035e 0x123c2e885d90b1e 0x15545a78e8e8037 0xc847ab801b1d6e)) (q (w 0x2400388070b4a 0xd8c00783430b5e 0x4c023856f07ce 0x181c0068695002e) (w 0x2c2b480450002 0xe2c0e38018800f 0x42004c58f0b22 0x7ea007c02f038e))))) (q (q (q (q (w 0x2400780950482 0x14c00388950342 0xf9c1b1801f146a 0x5c00980470ade) (w 0x4303800d0d2a 0x1e0058569008a 0x25413d81af1301 0x19cc2e782050066)) (q (w 0x15bc02283e7000e 0x2c2b48017146a 0x43038013008e 0x2003c00d0d2a) (w 0x32003c00700ba 0x204c002c007000a 0x21b2005c0530013 0x22007c0130e8e))) (q (q (w 0x32a432c8cb10476 0x14000800b001e 0x204c0018001800e 0x32b40008816800b) (w 0x64028005001a 0xa400040058086 0x402480078f9e 0x118427280b68013)) (q (w 0x1437085071742 0x416c32c80f28017 0x14400a908b173e 0x2a006c0050002) (w 0x3413185a71536 0x1ca438787490042 0x2e7c8458b890e4a 0x54028800720b6)))) (w 0x2400180050002 0x80391026 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h15 h28 h30 h32 h44 h58 h59 h64 h79 h92 h108 h114 h116 h122 h123 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2608124 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3963 u15 15) u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1050 21),(R u37 Z1972 37),(R Z2855 u117 117)⟩,⟨⟨Z180,Z4137,Z180,Z180⟩,(R u57 Z1245 57),Z2148,Z3193⟩,⟨Z512,Z1532,Z2366,Z3447⟩,⟨Z795,Z1797,Z2613,Z3756⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4024,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1107 85),Z2022,Z2893⟩,⟨(R Z296 u69 69),(R u92 Z1315 92),(R (R Z2217 u108 108) u123 123),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z548,(R u32 Z1560 32),Z2387,Z3517⟩,⟨(R u114 Z922 114),Z1824,Z2656,Z3823⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4049,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1159 85),Z2047,(R u57 Z2928 57)⟩,⟨Z406,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 Z2316 101),Z3298⟩,⟨(R (R Z640 u5 5) u15 15),(R (R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64) u160 160),(R Z2432 u79 79),Z3612⟩,⟨(R Z957 u17 17),(R u37 Z1873 37),Z2793,Z3909⟩⟩,⟨⟨⟨Z156,Z4112,Z156,Z156⟩,(R u32 Z1199 32),(R u57 Z2074 57),(R u57 Z3118 57)⟩,⟨Z489,(R u92 Z1440 92),Z2344,Z3325⟩,⟨Z711,(R u114 Z1758 114),(R Z2486 u108 108),Z3666⟩,⟨Z1001,(R u101 Z1933 101),Z2824,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3970 u15 15) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1066 85),(R u101 Z1986 101),Z2862⟩,⟨⟨Z185,Z4150,Z185,Z185⟩,(R u121 Z1265 121),(R (R Z2167 u108 108) u122 122),Z3204⟩,⟨Z521,Z1544,Z2370,Z3475⟩,⟨Z814,Z1801,(R (R Z2619 u59 59) u179 179),Z3773⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4031,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1112 85),Z2028,Z2901⟩,⟨(R (R Z352 u69 69) u79 79),(R u92 Z1325 92),(R Z2222 u123 123),Z3246⟩,⟨(R Z560 u79 79),(R Z1579 u15 15),Z2399,Z3524⟩,⟨(R u114 Z928 114),(R (R Z1839 u44 44) u164 164),Z2666,Z3865⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4056,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1169 85),Z2051,(R u121 Z2941 121)⟩,⟨(R (R Z429 u10 10) u137 137),(R u92 Z1375 92),Z2325,Z3307⟩,⟨(R (R Z665 u69 69) u79 79),Z1727,Z2444,Z3635⟩,⟨Z971,(R u101 Z1889 101),(R u114 Z2797 114),Z3916⟩⟩,⟨⟨⟨Z160,Z4117,Z160,Z160⟩,Z1205,(R u121 Z2096 121),(R u121 Z3138 121)⟩,⟨Z496,(R (R u92 Z1446 92) u96 96),Z2348,Z3351⟩,⟨Z719,Z1771,(R u121 (R u114 Z2516 114) 121),Z3690⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1938 101),(R Z2832 u53 53),(R (R Z3940 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z3977 u15 15) u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1080 21),(R u101 Z1997 101),Z2875⟩,⟨⟨Z191,Z4163,Z191,Z191⟩,(R u121 Z1277 121),Z2185,(R Z3209 u122 122)⟩,⟨(R Z533 u15 15),(R Z1548 u96 96),Z2374,Z3495⟩,⟨(R (R Z826 u79 79) u96 96),Z1811,(R (R Z2642 u116 116) u123 123),Z3810⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4038,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1131 21),Z2033,Z2909⟩,⟨Z395,(R Z1339 u122 122),(R u37 Z2284 37),(R Z3260 u123 123)⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),(R (R Z1602 u79 79) u96 96),Z2409,Z3547⟩,⟨Z941,Z1845,Z2767,Z3896⟩⟩,⟨⟨⟨Z139,Z4063,Z139,Z139⟩,(R u32 Z1187 32),Z2056,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u65 Z441 65),(R u92 Z1423 92),Z2333,(R Z3316 u96 96)⟩,⟨(R (R (R Z694 u10 10) u30 30) u142 142),Z1749,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3642⟩,⟨Z982,Z1905,Z2806,Z3922⟩⟩,⟨⟨⟨Z164,Z4123,Z164,Z164⟩,Z1220,(R u121 Z2109 121),(R Z3155 u117 117)⟩,⟨Z500,(R u85 Z1475 85),Z2353,Z3424⟩,⟨Z777,Z1775,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3745⟩,⟨(R u92 Z1020 92),Z1957,Z2840,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4017,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1103 85),Z2011,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z287,Z4167,Z287,Z287⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3231⟩,⟨Z541,Z1553,Z2380,Z3501⟩,⟨Z900,Z1818,Z2652,Z3816⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4043,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1144 21),Z2043,(R u57 Z2924 57)⟩,⟨Z402,Z1358,(R u101 Z2307 101),Z3292⟩,⟨(R u92 Z597 92),(R (R u32 (R (R Z1627 u28 28) u30 30) 32) u160 160),Z2416,Z3606⟩,⟨Z945,(R Z1867 u116 116),(R (R Z2778 u50 50) u53 53),Z3902⟩⟩,⟨⟨⟨Z150,Z4105,Z150,Z150⟩,(R u32 Z1193 32),Z2061,(R u57 Z3106 57)⟩,⟨(R u65 Z449 65),(R u92 Z1430 92),Z2340,Z3320⟩,⟨Z700,Z1753,(R Z2482 u108 108),Z3651⟩,⟨Z989,(R u37 Z1910 37),Z2814,Z3929⟩⟩,⟨⟨⟨Z175,Z4130,Z175,Z175⟩,(R Z1230 u96 96),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z504,(R u85 Z1488 85),Z2359,Z3430⟩,⟨(R u32 Z791 32),(R Z1787 u33 33),Z2600,Z3752⟩,⟨(R u92 Z1029 92),(R u37 Z1961 37),Z2850,Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3964 u15 15) u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1974 37),(R Z2856 u117 117)⟩,⟨⟨Z181,Z4138,Z181,Z181⟩,(R u57 Z1248 57),Z2152,Z3198⟩,⟨Z515,Z1533,Z2367,Z3449⟩,⟨(R u32 Z796 32),Z1798,(R (R Z2615 u59 59) u179 179),Z3765⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4025,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1108 85),Z2023,Z2895⟩,⟨(R Z298 u69 69),(R u92 Z1316 92),(R (R Z2219 u108 108) u123 123),Z3239⟩,⟨Z554,(R u32 Z1562 32),Z2388,Z3519⟩,⟨(R u114 Z924 114),Z1825,Z2657,Z3824⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4053,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1166 85),Z2048,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u1 Z417 1),(R u92 Z1369 92),(R u101 Z2317 101),Z3301⟩,⟨(R (R Z642 u5 5) u15 15),Z1712,Z2435,Z3613⟩,⟨(R Z959 u17 17),(R u37 Z1875 37),Z2794,Z3911⟩⟩,⟨⟨⟨Z157,Z4113,Z157,Z157⟩,(R u32 Z1200 32),(R u57 Z2076 57),(R Z3129 u53 53)⟩,⟨Z491,(R (R u92 Z1441 92) u96 96),Z2345,Z3326⟩,⟨Z712,(R Z1760 u97 97),(R Z2487 u108 108),Z3668⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1934 101),Z2826,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3971 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1987 101),Z2863⟩,⟨⟨Z186,Z4152,Z186,Z186⟩,(R u121 Z1268 121),(R Z2168 u122 122),(R Z3205 u122 122)⟩,⟨Z522,Z1545,Z2371,Z3488⟩,⟨Z816,Z1808,Z2636,Z3774⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4032,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1128,Z2029,(R Z2906 u116 116)⟩,⟨Z353,(R u92 Z1326 92),Z2276,Z3252⟩,⟨Z565,Z1592,(R Z2404 u15 15),Z3525⟩,⟨(R u114 Z929 114),(R (R Z1842 u44 44) u164 164),Z2667,Z3866⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4058,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1170 85),Z2052,(R u121 Z2942 121)⟩,⟨(R u65 Z434 65),Z1384,Z2329,(R Z3312 u96 96)⟩,⟨(R (R Z670 u69 69) u79 79),Z1730,Z2450,Z3637⟩,⟨Z972,(R u101 Z1891 101),(R u114 Z2798 114),Z3917⟩⟩,⟨⟨⟨Z161,Z4120,Z161,Z161⟩,Z1214,(R u121 Z2100 121),(R u121 Z3143 121)⟩,⟨Z497,(R u21 Z1458 21),Z2349,Z3352⟩,⟨Z721,Z1772,(R u114 Z2586 114),Z3694⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1939 101),Z2837,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z3978 u15 15) u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1082 21),(R u101 Z1998 101),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z247,Z4164,Z247,Z247⟩,(R u121 Z1280 121),Z2188,(R Z3210 u122 122)⟩,⟨(R Z534 u15 15),(R Z1549 u96 96),Z2375,Z3496⟩,⟨Z883,(R Z1813 u97 97),(R (R Z2644 u116 116) u123 123),Z3811⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4039,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1133 21),Z2034,(R Z2910 u116 116)⟩,⟨Z396,Z1341,(R u37 Z2287 37),(R Z3262 u123 123)⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R (R Z1603 u79 79) u96 96),Z2411,Z3551⟩,⟨Z942,Z1851,Z2768,(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨Z141,Z4064,Z141,Z141⟩,Z1189,Z2057,Z3052⟩,⟨(R u65 Z443 65),(R u92 Z1424 92),Z2335,Z3317⟩,⟨(R (R (R Z696 u10 10) u30 30) u142 142),(R u114 Z1750 114),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3644⟩,⟨(R Z983 u81 81),(R u37 Z1906 37),Z2811,Z3923⟩⟩,⟨⟨⟨Z172,Z4124,Z172,Z172⟩,Z1221,(R Z2112 u97 97),Z3158⟩,⟨Z501,(R u85 Z1481 85),Z2354,Z3425⟩,⟨Z788,Z1782,(R (R u114 Z2592 114) u122 122),Z3746⟩,⟨(R u92 Z1023 92),Z1958,Z2841,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4018,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1104 85),Z2016,(R (R Z2885 u64 64) u184 184)⟩,⟨Z288,(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z542,(R u32 Z1554 32),Z2382,Z3503⟩,⟨(R (R Z906 u17 17) u50 50),Z1819,Z2653,Z3817⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4046,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1156 85),Z2044,(R u57 Z2925 57)⟩,⟨Z403,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 Z2310 101),Z3293⟩,⟨(R u92 Z599 92),(R (R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64) u160 160),Z2420,Z3608⟩,⟨Z946,(R (R Z1868 u108 108) u116 116),(R u114 Z2790 114),Z3906⟩⟩,⟨⟨⟨Z151,Z4107,Z151,Z151⟩,Z1195,Z2064,(R u57 Z3111 57)⟩,⟨(R u65 Z450 65),(R u92 Z1434 92),Z2341,Z3321⟩,⟨Z702,(R u114 Z1754 114),(R Z2483 u108 108),Z3661⟩,⟨Z990,(R u37 Z1911 37),Z2815,Z3930⟩⟩,⟨⟨⟨Z176,Z4131,Z176,Z176⟩,Z1235,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z505,(R u85 Z1490 85),Z2361,Z3441⟩,⟨Z792,(R Z1788 u33 33),Z2604,Z3753⟩,⟨(R Z1038 u116 116),(R u37 Z1969 37),Z2851,Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z3965 u15 15) u79 79),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1060 85),(R Z1983 u167 167),(R Z2858 u117 117)⟩,⟨⟨Z182,Z4139,Z182,Z182⟩,(R u57 Z1251 57),(R (R Z2164 u108 108) u122 122),Z3199⟩,⟨Z516,Z1536,Z2368,Z3470⟩,⟨(R u32 Z797 32),Z1799,(R (R Z2616 u59 59) u179 179),Z3767⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4027,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1109 85),Z2025,Z2899⟩,⟨Z333,(R u92 Z1317 92),(R (R Z2220 u108 108) u123 123),Z3240⟩,⟨Z558,Z1566,Z2390,Z3521⟩,⟨(R u114 Z925 114),Z1830,Z2664,Z3825⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4054,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1167 85),Z2049,(R u121 Z2939 121)⟩,⟨(R u1 Z420 1),(R u92 Z1370 92),(R u101 Z2320 101),Z3302⟩,⟨(R (R Z644 u5 5) u15 15),Z1723,Z2437,Z3632⟩,⟨(R Z962 u17 17),(R u37 Z1879 37),Z2795,Z3914⟩⟩,⟨⟨⟨Z158,Z4114,Z158,Z158⟩,Z1201,(R u57 Z2080 57),(R u121 Z3132 121)⟩,⟨Z492,(R (R u92 Z1442 92) u96 96),Z2346,Z3327⟩,⟨Z715,Z1765,Z2488,Z3670⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1936 101),(R Z2829 u53 53),Z3938⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z3972 u15 15) u79 79),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1076,(R u101 Z1995 101),Z2869⟩,⟨⟨Z187,Z4153,Z187,Z187⟩,(R u121 Z1271 121),(R (R Z2169 u108 108) u122 122),(R Z3206 u122 122)⟩,⟨Z528,Z1546,Z2372,Z3489⟩,⟨Z818,Z1809,Z2639,Z3794⟩⟩,⟨⟨⟨Z87,Z4033,Z87,Z87⟩,Z1129,Z2030,(R Z2907 u116 116)⟩,⟨Z371,(R u92 Z1328 92),(R u37 Z2278 37),(R Z3258 u123 123)⟩,⟨Z570,Z1597,(R Z2406 u15 15),Z3545⟩,⟨(R Z930 u81 81),(R (R Z1843 u44 44) u164 164),(R Z2670 u50 50),Z3868⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4061,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1171 85),Z2054,(R u121 Z2943 121)⟩,⟨(R u65 Z437 65),(R Z1393 u123 123),Z2330,(R Z3314 u96 96)⟩,⟨Z671,(R (R Z1735 u33 33) u50 50),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3639⟩,⟨Z980,(R u101 Z1895 101),Z2799,Z3918⟩⟩,⟨⟨⟨Z162,Z4121,Z162,Z162⟩,Z1215,(R u121 Z2102 121),(R u121 Z3144 121)⟩,⟨Z498,(R u21 Z1461 21),Z2350,Z3359⟩,⟨Z722,Z1773,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3742⟩,⟨Z1016,(R u101 Z1940 101),Z2838,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z3979 u15 15) u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1083 21),(R u101 Z2000 101),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R Z270 u5 5),Z4165,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1282 u81 81),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3211⟩,⟨(R Z537 u15 15),(R Z1550 u96 96),Z2377,Z3498⟩,⟨Z894,(R Z1814 u97 97),(R (R Z2645 u116 116) u123 123),Z3813⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4040,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1140 21),Z2035,(R Z2911 u116 116)⟩,⟨Z400,Z1353,(R Z2299 u173 173),(R Z3263 u123 123)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R Z1604 u79 79) u96 96),Z2413,Z3557⟩,⟨Z943,(R (R Z1865 u108 108) u116 116),Z2769,Z3900⟩⟩,⟨⟨⟨Z146,Z4103,Z146,Z146⟩,(R u32 Z1190 32),Z2058,(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123)⟩,⟨(R u65 Z446 65),(R u92 Z1428 92),Z2336,Z3318⟩,⟨(R (R (R Z697 u10 10) u30 30) u142 142),Z1751,Z2475,Z3645⟩,⟨(R Z985 u81 81),(R u37 Z1907 37),Z2812,Z3924⟩⟩,⟨⟨⟨Z173,Z4126,Z173,Z173⟩,Z1224,Z2117,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z502,(R u85 Z1482 85),Z2356,Z3427⟩,⟨(R u32 Z789 32),Z1784,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3747⟩,⟨(R u92 Z1026 92),(R u37 Z1959 37),Z2842,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4022,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1105 85),Z2017,Z2887⟩,⟨Z291,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2207,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z546,(R u32 Z1557 32),Z2383,Z3505⟩,⟨(R (R Z908 u17 17) u50 50),Z1821,Z2654,Z3820⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4047,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1157 85),Z2045,(R u57 Z2926 57)⟩,⟨Z404,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u101 Z2311 101),Z3295⟩,⟨(R u92 Z603 92),(R (R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64) u160 160),Z2425,Z3610⟩,⟨Z954,(R (R Z1869 u108 108) u116 116),(R u114 Z2791 114),Z3907⟩⟩,⟨⟨⟨Z152,Z4110,Z152,Z152⟩,(R u32 Z1196 32),(R u57 Z2067 57),(R u57 Z3112 57)⟩,⟨Z455,(R u92 Z1435 92),Z2342,Z3322⟩,⟨Z708,(R u114 Z1755 114),(R Z2484 u108 108),Z3663⟩,⟨Z992,(R u37 Z1913 37),Z2816,Z3931⟩⟩,⟨⟨⟨Z177,Z4132,Z177,Z177⟩,(R u57 Z1239 57),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3186⟩,⟨Z506,(R u85 Z1493 85),Z2362,Z3445⟩,⟨(R u32 Z793 32),(R Z1791 u33 33),Z2606,Z3754⟩,⟨(R u21 Z1044 21),(R u37 Z1970 37),Z2852,Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3969 u15 15) u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1062 85),(R u101 Z1985 101),Z2859⟩,⟨⟨Z183,Z4140,Z183,Z183⟩,(R Z1256 u17 17),(R (R Z2166 u108 108) u122 122),Z3200⟩,⟨Z520,Z1543,Z2369,Z3473⟩,⟨(R Z799 u15 15),Z1800,(R (R Z2618 u59 59) u179 179),Z3769⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4030,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1111 85),Z2026,Z2900⟩,⟨Z336,Z1322,(R (R Z2221 u108 108) u123 123),Z3245⟩,⟨(R Z559 u79 79),Z1571,Z2394,Z3522⟩,⟨(R u114 Z927 114),Z1831,Z2665,Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4055,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1168 85),Z2050,(R u121 Z2940 121)⟩,⟨(R u1 Z421 1),(R u92 Z1372 92),(R u101 Z2322 101),Z3304⟩,⟨Z651,Z1725,Z2439,Z3633⟩,⟨Z969,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u114 Z2796 114),Z3915⟩⟩,⟨⟨⟨Z159,Z4115,Z159,Z159⟩,(R u32 Z1202 32),(R u121 Z2093 121),(R u121 Z3137 121)⟩,⟨Z495,(R (R u92 Z1445 92) u96 96),Z2347,Z3328⟩,⟨Z718,Z1770,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3689⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1937 101),(R Z2830 u53 53),Z3939⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3974 u15 15) u79 79),Z35,Z35⟩,(R u21 Z1077 21),(R u101 Z1996 101),Z2872⟩,⟨⟨Z188,Z4162,Z188,Z188⟩,(R u121 Z1274 121),Z2170,(R Z3207 u122 122)⟩,⟨Z532,(R Z1547 u96 96),Z2373,Z3491⟩,⟨Z821,Z1810,(R (R Z2641 u116 116) u123 123),Z3795⟩⟩,⟨⟨⟨Z88,Z4034,Z88,Z88⟩,(R u21 Z1130 21),Z2031,(R Z2908 u116 116)⟩,⟨Z372,Z1331,(R u37 Z2281 37),(R Z3259 u123 123)⟩,⟨(R (R (R Z586 u10 10) u28 28) u140 140),(R (R Z1600 u79 79) u96 96),(R Z2408 u15 15),Z3546⟩,⟨Z936,(R (R Z1844 u44 44) u164 164),Z2753,Z3895⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4062,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1182,Z2055,(R u121 Z2944 121)⟩,⟨(R u65 Z440 65),(R u92 Z1422 92),Z2332,(R Z3315 u96 96)⟩,⟨(R (R (R Z692 u10 10) u30 30) u142 142),(R (R Z1737 u33 33) u50 50),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3641⟩,⟨Z981,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2803 u117 117),(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨⟨Z163,Z4122,Z163,Z163⟩,Z1218,(R u121 Z2106 121),(R u121 Z3150 121)⟩,⟨Z499,(R (R Z1470 u30 30) u157 157),Z2351,Z3375⟩,⟨Z723,Z1774,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3743⟩,⟨(R u92 Z1017 92),(R u101 Z1941 101),Z2839,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z3980 u15 15) u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1086 21),Z2009,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z284,Z4166,Z284,Z284⟩,Z1288,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3227⟩,⟨(R Z538 u15 15),(R Z1552 u96 96),Z2379,Z3500⟩,⟨Z897,(R Z1817 u97 97),(R Z2646 u123 123),Z3814⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4041,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1142 21),Z2042,(R u57 Z2923 57)⟩,⟨Z401,Z1355,(R u101 Z2304 101),Z3291⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R u32 Z1614 32),Z2414,Z3560⟩,⟨Z944,(R Z1866 u108 108),(R (R Z2776 u50 50) u53 53),Z3901⟩⟩,⟨⟨⟨Z149,Z4104,Z149,Z149⟩,(R u32 Z1191 32),Z2060,Z3105⟩,⟨(R u65 Z447 65),(R u92 Z1429 92),Z2339,Z3319⟩,⟨Z698,(R u114 Z1752 114),Z2477,Z3649⟩,⟨(R Z988 u81 81),(R u37 Z1908 37),Z2813,Z3928⟩⟩,⟨⟨⟨Z174,Z4129,Z174,Z174⟩,Z1227,Z2122,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z503,(R u85 Z1487 85),Z2358,Z3428⟩,⟨Z790,Z1785,Z2594,Z3749⟩,⟨Z1027,(R u37 Z1960 37),Z2849,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4023,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1106 85),Z2019,Z2888⟩,⟨Z293,(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),Z2211,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z547,(R u32 Z1558 32),Z2385,Z3506⟩,⟨Z920,Z1822,Z2655,Z3821⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4048,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1158 85),Z2046,(R u57 Z2927 57)⟩,⟨Z405,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2313 101),Z3296⟩,⟨(R Z613 u108 108),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R Z2430 u79 79),Z3611⟩,⟨Z956,(R (R Z1870 u108 108) u116 116),(R u114 Z2792 114),Z3908⟩⟩,⟨⟨⟨Z155,Z4111,Z155,Z155⟩,(R u32 Z1197 32),(R u57 Z2070 57),(R u57 Z3117 57)⟩,⟨Z486,(R u92 Z1436 92),Z2343,Z3323⟩,⟨Z709,(R u114 Z1757 114),Z2485,Z3665⟩,⟨Z995,(R u101 Z1932 101),Z2823,Z3933⟩⟩,⟨⟨⟨Z178,Z4134,Z178,Z178⟩,(R u57 Z1242 57),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3187⟩,⟨Z509,Z1496,Z2365,Z3446⟩,⟨(R u32 Z794 32),Z1796,Z2610,Z3755⟩,⟨(R u21 Z1046 21),(R u37 Z1971 37),(R Z2853 u117 117),Z3960⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
