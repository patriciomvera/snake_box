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
private def s2608124 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2064508) (lf 57349) (lf 57349)) (lf 1417261) (lf 16040845519) (lf 62129856946225)) (node (node (lf 92918464454789) (lf 139654620758136) (lf 92918464454789) (lf 92918464454789)) (lf 12148170899) (lf 120960574849172) (lf 69826438225983)) (node (lf 47830433718291) (lf 11658900732827557789724) (lf 139103053717661) (lf 3260711)) (node (lf 123156108116120) (lf 44535120453701) (lf 127008828350631) (lf 3309933))) (node (node (node (lf 11074084997) (lf 117659824472116) (lf 11074084997) (lf 11074084997)) (lf 3288719399) (lf 101553310987325458780586000) (lf 1085498367919390896)) (node (lf 918828892453707908) (lf 30239992635415) (lf 1794139) (lf 141304359002353)) (node (lf 819738705199775878) (lf 516145) (lf 123710025195735) (lf 3326269)) (node (lf 25841275035655) (lf 936859236700815496) (lf 66527500509225) (lf 98965710602256))) (node (node (node (lf 9597689991) (lf 116561655005256) (lf 9597689991) (lf 9597689991)) (lf 16040583343) (lf 123709085524113) (lf 1728691)) (node (lf 3422740499) (lf 16711606425) (lf 53332555817045) (lf 3219847)) (node (lf 1270064576834273307) (lf 14295834821) (lf 53332622934096) (lf 3162443)) (node (lf 127005338427527) (lf 7315529805) (lf 16980484269) (lf 109961363914776))) (node (node (node (lf 22541666164741) (lf 131955757547606) (lf 22541666164741) (lf 22541666164741)) (lf 132503030849705) (lf 14430134419) (lf 16846119099)) (node (lf 117110136283283) (lf 16845856923) (lf 105181121517887267174711324) (lf 3293463)) (node (lf 1318945) (lf 12027736546106405347334) (lf 15839543492) (lf 3211615)) (node (lf 468400752277356552) (lf 5436465223) (lf 140203907735783) (lf 123155772080156)))) (node (node (node (node (lf 1204357) (lf 109962437656616) (lf 1204357) (lf 1204357)) (lf 368677) (lf 53331750412361) (lf 508967238281003056)) (node (lf 110511187435657) (lf 837769598330101906) (lf 51682885648454) (lf 69826371108926)) (node (lf 47832446984211) (lf 4228309039) (lf 9298154428528259072156) (lf 3195179)) (node (lf 1315075283132653572) (lf 44535120453641) (lf 127008761233574) (lf 3285391))) (node (node (node (lf 13221601413) (lf 136351522422836) (lf 13221601413) (lf 13221601413)) (lf 3154436111) (lf 123709085573321) (lf 1007715)) (node (lf 113261375774854) (lf 30239925518358) (lf 6376087635) (lf 141304358904033)) (node (lf 18143619768329) (lf 4161142816) (lf 140202833862863) (lf 3350935)) (node (lf 56627600613383) (lf 114362699776136) (lf 68727060930605) (lf 117657408552976))) (node (node (node (lf 10134610055) (lf 131954818023496) (lf 10134610055) (lf 10134610055)) (lf 62125695688745) (lf 8855446076609906966672) (lf 2056315)) (node (lf 12013707411) (lf 16711491737) (lf 51133398294557) (lf 3293443)) (node (lf 1286173) (lf 13758931077) (lf 141302345474257) (lf 3293515)) (node (lf 1035927981128999046) (lf 3984911095072614285324) (lf 1957999) (lf 126454038577176))) (node (node (node (lf 40133852274697) (lf 126458870415456) (lf 40133852274697) (lf 40133852274697)) (lf 132503030833297) (lf 51132995625029) (lf 8389501021)) (node (lf 99516071190661) (lf 1024059) (lf 123709890977949) (lf 3326235)) (node (lf 2214830097) (lf 113812943986823) (lf 15839297700) (lf 3318163)) (node (lf 11342766217) (lf 7449731143) (lf 140203907735727) (lf 138548935098396)))) (node (node (node (node (lf 872488965) (lf 126455112319016) (lf 872488965) (lf 872488965)) (lf 11879686309) (lf 53331750395977) (lf 141303419363565)) (node (lf 7379454313395251101828) (lf 12148170917) (lf 122609976631495) (lf 141304358887615)) (node (lf 10256777044238889312262) (lf 69823216672815) (lf 53332690001999) (lf 3326251)) (node (lf 12148088997) (lf 468418346611163204) (lf 62129454243913) (lf 3187075))) (node (node (node (lf 7231862348606289805445) (lf 116560447045686) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4058562945784431820814) (lf 123709085573265) (lf 811059)) (node (lf 97317584773257) (lf 12819292327) (lf 16846135515) (lf 141303956250849)) (node (lf 2147688456) (lf 46734143692805) (lf 1144037465621479638) (lf 3260741)) (node (lf 10846928735012546469894) (lf 181425459019852) (lf 1639378441399271468) (lf 136349106503696))) (node (node (node (lf 13355901063) (lf 123159530176596) (lf 13355901063) (lf 13355901063)) (lf 62125695672361) (lf 5704933395) (lf 8523833435)) (node (lf 14161207443) (lf 136351522816152) (lf 68725987057741) (lf 3178761)) (node (lf 121506840682637) (lf 47834058006599) (lf 1153045214564941984) (lf 3293521)) (node (lf 22542605918217) (lf 14832738501) (lf 69826572574799) (lf 139648178307096))) (node (node (node (lf 79791760533807327459983364) (lf 139653010145376) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3691421747) (lf 6174711876) (lf 141304224653533)) (node (lf 117108525670533) (lf 434205) (lf 123709890928845) (lf 3178789)) (node (lf 53328528744465) (lf 127008023109831) (lf 61029808365639) (lf 3228003)) (node (lf 792726454291169416) (lf 7449731087) (lf 131407143362735) (lf 1490998)))) (node (node (node (node (lf 4630814725) (lf 139649252048936) (lf 4630814725) (lf 4630814725)) (lf 15906218149) (lf 62128917192777) (lf 141303419347121)) (node (lf 112710479126669) (lf 99517749035156) (lf 122060220809366) (lf 1153061709118423230)) (node (lf 118207768879239) (lf 105015844192430) (lf 69825364418639) (lf 3277107)) (node (lf 12148056197) (lf 468418346611146760) (lf 57731273269289) (lf 83572547584016))) (node (node (node (lf 4764803079) (lf 131953610063926) (lf 4764803079) (lf 4764803079)) (lf 16040468655) (lf 114912724066449) (lf 2056403)) (node (lf 7674638256168252850316) (lf 12282405017) (lf 14967070875) (lf 1157563659344281824)) (node (lf 10805780629) (lf 1459212463857246212) (lf 53332690051153) (lf 3211591)) (node (lf 127005338443943) (lf 14631420108) (lf 139104396091597) (lf 1245208))) (node (node (node (lf 22541666164743) (lf 138552693194836) (lf 22541666164743) (lf 22541666164743)) (lf 62125695639569) (lf 14430150867) (lf 16980599003)) (node (lf 86321931657363) (lf 4228341787) (lf 51132995575837) (lf 3326217)) (node (lf 990879889489084564) (lf 56629748359175) (lf 1859683) (lf 3244381)) (node (lf 216195324652584968) (lf 14832738445) (lf 69826438094895) (lf 100066027552796))) (node (node (node (lf 92919001325703) (lf 136355548954736) (lf 92919001325703) (lf 92919001325703)) (lf 3691405331) (lf 120960574963908) (lf 139105000063196)) (node (lf 7822122132367603810436) (lf 1024029) (lf 123709890863261) (lf 3326245)) (node (lf 88521223381137) (lf 963883583378350214) (lf 495453140528414790) (lf 3211625)) (node (lf 1433773) (lf 16040730831) (lf 1144046262788145326) (lf 1835104))))) (node (node (node (node (node (lf 155653) (lf 2080894) (lf 155653) (lf 155653)) (lf 3288703013) (lf 16040714383) (lf 62129856716849)) (node (node (lf 110510650499205) (lf 139654889193596) (lf 110510650499205) (lf 110510650499205)) (lf 12550856883) (lf 1761367) (lf 69827176546398)) (node (lf 30238247673863) (lf 1564735) (lf 139103053652125) (lf 3309863)) (node (lf 1351717) (lf 57729259987013) (lf 131407143297191) (lf 3342701))) (node (node (node (lf 13221568645) (lf 123157382692916) (lf 13221568645) (lf 13221568645)) (lf 4228259887) (lf 101553901283135817486237712) (lf 9445818464107209818288)) (node (lf 96216999387271) (lf 34638307581975) (lf 6376104027) (lf 141304359002337)) (node (lf 963853893275631750) (lf 516129) (lf 140202833862875) (lf 3211583)) (node (lf 56628003282983) (lf 936859236700815496) (lf 13282160193960348811304) (lf 100065222246416))) (node (node (node (lf 10134560903) (lf 117661166649416) (lf 10134560903) (lf 10134560903)) (lf 16040452239) (lf 132505178546321) (lf 137454121795762)) (node (lf 5570224147) (lf 12148088985) (lf 68725987057755) (lf 3227907)) (node (lf 120407060603027) (lf 117111478853765) (lf 53332622934048) (lf 3195211)) (node (lf 127005875298439) (lf 6241755205) (lf 15906480301) (lf 116558433779736))) (node (node (node (lf 40133852209157) (lf 136353804124246) (lf 40133852209157) (lf 40133852209157)) (lf 132503030849681) (lf 14698569875) (lf 1144052860663316666)) (node (lf 86321931657349) (lf 1126004372998078618) (lf 105181121531399715324264476) (lf 3326231)) (node (lf 18143888220177) (lf 12027736550504854511622) (lf 15839543460) (lf 3244383)) (node (lf 97318121824421) (lf 6376005711) (lf 132507192058063) (lf 126454307012636)))) (node (node (node (node (lf 1204359) (lf 116559507521576) (lf 1204359) (lf 1204359)) (lf 7315234853) (lf 62127843434569) (lf 508967238280806448)) (node (lf 110512261177481) (lf 1482805) (lf 51682885648406) (lf 141304358985967)) (node (lf 47832446984199) (lf 8523341879) (lf 1826911) (lf 3244331)) (node (lf 1315079681447600132) (lf 57729796874309) (lf 130857387475110) (lf 3309935))) (node (node (node (lf 11074183301) (lf 138550545711156) (lf 11074183301) (lf 11074183301)) (lf 7449468967) (lf 132505178595529) (lf 1007699)) (node (lf 1187857) (lf 34088551759894) (lf 4501428942933745877018) (lf 141304224751857)) (node (lf 2147688470) (lf 1613893) (lf 140202699612375) (lf 3178821)) (node (lf 56628540203047) (lf 647245) (lf 62129722466349) (lf 123154966773776))) (node (node (node (lf 11208351879) (lf 138551887888456) (lf 11208351879) (lf 11208351879)) (lf 3288719377) (lf 1728595) (lf 8523849851)) (node (lf 14161191059) (lf 100067639099544) (lf 53332555767885) (lf 3318163)) (node (lf 6241361947) (lf 14295801989) (lf 141302345474209) (lf 3342667)) (node (lf 1035927981531652230) (lf 14027432133) (lf 69826572574823) (lf 131951596797976))) (node (node (node (lf 40134926016521) (lf 131956428636256) (lf 40134926016521) (lf 40134926016521)) (lf 132503030800529) (lf 50583239802948) (lf 68727664902236)) (node (lf 117108257235077) (lf 3959857181) (lf 139103053766869) (lf 3211553)) (node (lf 53328528777233) (lf 127008023060679) (lf 1892455) (lf 3342687)) (node (lf 11879653541) (lf 5302181903) (lf 132507191861423) (lf 139648446742556)))) (node (node (node (node (lf 2483101701) (lf 131952670539816) (lf 2483101701) (lf 2483101701)) (lf 11879686285) (lf 62127843418185) (lf 132507192107217)) (node (lf 7379454317793297612932) (lf 12148170901) (lf 118211661586583) (lf 140204578824383)) (node (lf 10256777044238822162438) (lf 11732696719070832541742) (lf 69825498701911) (lf 3178801)) (node (lf 11342749829) (lf 3837283095438648967176) (lf 62129454243881) (lf 3219847))) (node (node (node (lf 1105927) (lf 117659958689846) (lf 1105927) (lf 1105927)) (lf 11879702695) (lf 132505178595473) (lf 679987)) (node (lf 6493974569610265067656) (lf 12282290327) (lf 14832853147) (lf 1157564759124410608)) (node (lf 10268893333) (lf 46734412128261) (lf 1144037465621479630) (lf 3293509)) (node (lf 10847144907794660253702) (lf 1695949) (lf 16980517101) (lf 138548129792016))) (node (node (node (lf 13356032135) (lf 126458065109076) (lf 13356032135) (lf 13356032135)) (lf 7583703085) (lf 6107619411) (lf 8523833403)) (node (lf 12013756563) (lf 516155) (lf 53332555702301) (lf 3211529)) (node (lf 121506572181645) (lf 56630151028807) (lf 9445746397716005126304) (lf 3277139)) (node (lf 57727112241189) (lf 15906480325) (lf 69826572574767) (lf 1277980))) (node (node (node (lf 79791760605864921497911300) (lf 131956831289446) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3959857203) (lf 121510330785989) (lf 1153060609606910172)) (node (lf 117110136348821) (lf 1024053) (lf 139103322218709) (lf 3195173)) (node (lf 6509830169) (lf 118211393151111) (lf 61029808365607) (lf 3309923)) (node (lf 385069) (lf 4058707078566841466894) (lf 140203773255855) (lf 1638472)))) (node (node (node (node (lf 306264566675865605) (lf 100067638165556) (lf 306264566675865605) (lf 306264566675865605)) (lf 15906218125) (lf 53331750363153) (lf 132507057660081)) (node (lf 112710479093893) (lf 1499191) (lf 118211594469526) (lf 1153061708313116862)) (node (lf 118209782161559) (lf 139650796044470) (lf 12913153249393756520526) (lf 3309875)) (node (lf 810742502202318980) (lf 114912455614661) (lf 66528037642313) (lf 85771570872336))) (node (node (node (lf 2617434119) (lf 136351656640566) (lf 2617434119) (lf 2617434119)) (lf 12819226791) (lf 132506252353741) (lf 2056371)) (node (lf 7674638256168252850312) (lf 16711606453) (lf 14698569883) (lf 3162371)) (node (lf 10268876937) (lf 117111747322053) (lf 53332690051105) (lf 3227975)) (node (lf 127005875314855) (lf 1679437) (lf 139104396091565) (lf 92369177608216))) (node (node (node (lf 40133852209159) (lf 139652204838996) (lf 40133852209159) (lf 40133852209159)) (lf 7583703057) (lf 14698586323) (lf 16980598971)) (node (lf 117108257235091) (lf 12819325083) (lf 68725718556701) (lf 3211543)) (node (lf 990879889489084556) (lf 56630687948871) (lf 23757373539) (lf 3277149)) (node (lf 468400752277372964) (lf 15906480269) (lf 13503521126143398363182) (lf 109961632350236))) (node (node (node (lf 110511187370119) (lf 138554572243056) (lf 110511187370119) (lf 110511187370119)) (lf 11289668611578937106450) (lf 120960574963860) (lf 140754468831452)) (node (lf 7822230218758660702340) (lf 3557138461) (lf 139103322218653) (lf 3162407)) (node (lf 123705863938201) (lf 1035941177416278150) (lf 495453140528414758) (lf 3228009)) (node (lf 1532077) (lf 14966972615) (lf 1144045712428351662) (lf 1884262))))) (node (node (node (node (node (lf 141838207991812) (lf 98967321215016) (lf 141838207991812) (lf 141838207991812)) (lf 401453) (lf 8781650092566125265038) (lf 62129722499121)) (node (lf 110511187370117) (lf 12282388627) (lf 47834326425623) (lf 69827176546366)) (node (lf 47830433718279) (lf 4228341815) (lf 8265136760400524181660) (lf 3326247)) (node (lf 29140078370853) (lf 40136939708425) (lf 130857387704518) (lf 3211631))) (node (node (node (lf 10000375941) (lf 126455917625396) (lf 10000375941) (lf 10000375941)) (lf 7449485359) (lf 101553901350691461298487312) (lf 1153054011731607728)) (node (lf 113809185431687) (lf 34088551858214) (lf 6241869907) (lf 141304358969585)) (node (lf 963870385950048390) (lf 4228259873) (lf 123710025162959) (lf 3277119)) (node (lf 30239321546759) (lf 110514207752328) (lf 1941613) (lf 109960827043856))) (node (node (node (lf 11208302727) (lf 123158724870216) (lf 11208302727) (lf 11208302727)) (lf 1450033) (lf 132506252353681) (lf 2039929)) (node (lf 369322658980085779) (lf 16711590057) (lf 53332555816989) (lf 3252619)) (node (lf 120409073885339) (lf 13490495621) (lf 53332622835744) (lf 3244363)) (node (lf 819750800968704134) (lf 7315497029) (lf 139104127393965) (lf 117657945423896))) (node (node (node (lf 40134925950981) (lf 138552827412566) (lf 40134925950981) (lf 40134925950981)) (lf 97318390276241) (lf 981902380739747986) (lf 2072701)) (node (lf 99516339658901) (lf 483381) (lf 123709890978005) (lf 3162395)) (node (lf 2214830105) (lf 118211393167559) (lf 15168209060) (lf 3277151)) (node (lf 11342766245) (lf 7449747535) (lf 132507192058031) (lf 131951865233436)))) (node (node (node (node (lf 9798992004) (lf 117659019165736) (lf 9798992004) (lf 9798992004)) (lf 368653) (lf 62128917192783) (lf 508967238012370992)) (node (lf 110512261243017) (lf 3557187621) (lf 47834259308566) (lf 141304358985951)) (node (lf 10256632912558071889926) (lf 8523341871) (lf 53332690034775) (lf 3260715)) (node (lf 99517413531813) (lf 44535120437257) (lf 1071983720075411622) (lf 3342703))) (node (node (node (lf 13221666949) (lf 139650057355316) (lf 13221666949) (lf 13221666949)) (lf 4228243471) (lf 114912858284177) (lf 1007667)) (node (lf 2951695242168969052168) (lf 12282388647) (lf 14967087323) (lf 141304224751841)) (node (lf 1677901832) (lf 46734412161093) (lf 140202699579599) (lf 3195205)) (node (lf 56628003266567) (lf 745549) (lf 1639378441600868396) (lf 126453501706256))) (node (node (node (lf 13355835527) (lf 139651399532616) (lf 13355835527) (lf 13355835527)) (lf 7583703087) (lf 5839167571) (lf 8389615707)) (node (lf 10403111059) (lf 136351657132200) (lf 68725987057749) (lf 3326211)) (node (lf 6241394717) (lf 954875284611965060) (lf 1153045214564942032) (lf 3178833)) (node (lf 1384489) (lf 14832771277) (lf 62129856897103) (lf 136349643374616))) (node (node (node (lf 40134926082057) (lf 136354475212896) (lf 40134926082057) (lf 40134926082057)) (lf 1080961229026328744) (lf 6174711890) (lf 141304224768237)) (node (lf 117110136316053) (lf 8389091381) (lf 121510733455517) (lf 3293473)) (node (lf 6509830173) (lf 118210990497927) (lf 61029942616135) (lf 3162467)) (node (lf 97318121808009) (lf 7449862223) (lf 140203773452495) (lf 1376296)))) (node (node (node (node (lf 4630585349) (lf 136350717116456) (lf 4630585349) (lf 4630585349)) (lf 15906250925) (lf 62128917192781) (lf 141303419363537)) (node (lf 86321394720901) (lf 99517816152213) (lf 122609976533143) (lf 1153061709118554334)) (node (lf 118207768879251) (lf 140200551866551) (lf 69825498701903) (lf 3309873)) (node (lf 12148121765) (lf 468414498119122952) (lf 66527500755017) (lf 3277179))) (node (node (node (lf 1543577607) (lf 123157516910646) (lf 1543577607) (lf 1543577607)) (lf 12819243183) (lf 123709085556937) (lf 67076786634802)) (node (lf 7674566190327676371080) (lf 855784546461073558) (lf 14967070931) (lf 1157564759124345056)) (node (lf 10805780631) (lf 1459212463857270853) (lf 1144037465621446862) (lf 3342661)) (node (lf 10847144912192706764806) (lf 1794253) (lf 16175177933) (lf 139647641436176))) (node (node (node (lf 7305658333200028598407) (lf 131955623329876) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288670225) (lf 5839151123) (lf 13946306041455445753914)) (node (lf 14161240211) (lf 483379) (lf 68725987057693) (lf 3227913)) (node (lf 720662262378037388) (lf 56630687899719) (lf 1153045214564843680) (lf 3178845)) (node (lf 26940786663433) (lf 13758931085) (lf 69826438291535) (lf 92369446043676))) (node (node (node (lf 92918464454791) (lf 138553901154406) (lf 92918464454791) (lf 92918464454791)) (lf 3557187603) (lf 117112149942421) (lf 140754468946156)) (node (lf 117110136283269) (lf 368669) (lf 123709890928797) (lf 3227941)) (node (lf 6509830161) (lf 127007486173319) (lf 56631493189671) (lf 3342691)) (node (lf 483373) (lf 14027448519) (lf 1144046262788341966) (lf 1736788)))) (node (node (node (node (lf 9463472261) (lf 109963242962996) (lf 9463472261) (lf 9463472261)) (lf 1062946280693858444) (lf 62127843385361) (lf 1153054011731837136)) (node (lf 112711552966797) (lf 34638307680295) (lf 122060220711062) (lf 1148555359906676926)) (node (lf 118209782145171) (lf 139650796044462) (lf 12913288357932669026382) (lf 3326259)) (node (lf 1368103) (lf 114912455614601) (lf 66528037642281) (lf 1179664))) (node (node (node (lf 4764917767) (lf 138550679928886) (lf 4764917767) (lf 4764917767)) (lf 11745419407) (lf 123709085556881) (lf 1859795)) (node (lf 7674638256168252833928) (lf 12282306713) (lf 9224371956933029675162) (lf 3187075)) (node (lf 720660063086346376) (lf 13758963909) (lf 53332689952801) (lf 3293511)) (node (lf 127004935774343) (lf 5436448837) (lf 132507057627309) (lf 98966247473176))) (node (node (node (lf 40134925950983) (lf 123159664394326) (lf 40134925950983) (lf 40134925950983)) (lf 91882494582086001678942224) (lf 14295916691) (lf 17114816731)) (node (lf 99516339626131) (lf 16845889723) (lf 105181121531399715726983196) (lf 3227927)) (node (lf 990878240020267148) (lf 56630687883271) (lf 1892579) (lf 3293533)) (node (lf 468396903785332744) (lf 8707854109071898083468) (lf 13503584177088541343790) (lf 116558702215196))) (node (node (node (lf 110512261111943) (lf 139654083887216) (lf 110512261111943) (lf 110512261111943)) (lf 12282405043) (lf 117112082825364) (lf 2089087)) (node (lf 1237015) (lf 8389042221) (lf 139103053717709) (lf 3211559)) (node (lf 123705863938193) (lf 1035945575865442438) (lf 468430992672604198) (lf 3178861)) (node (lf 1532079) (lf 16040714439) (lf 1974385) (lf 1966192))))) (node (node (node (node (node (lf 1106053) (lf 100066832859176) (lf 1106053) (lf 1106053)) (lf 7315267629) (lf 1712209) (lf 508967238281003088)) (node (lf 110512261111941) (lf 12550824083) (lf 52232641372183) (lf 69827176415294)) (node (lf 47832447000599) (lf 8523341883) (lf 9298167940976811278492) (lf 3162411)) (node (lf 29139809902597) (lf 57729796874311) (lf 130857387704486) (lf 3244399))) (node (node (node (lf 11074117765) (lf 131953475846196) (lf 11074117765) (lf 11074117765)) (lf 4228243495) (lf 101553901350691461298454544) (lf 1153054011597390000)) (node (lf 113811198713999) (lf 34088551858198) (lf 8255152219) (lf 141304358969569)) (node (lf 1253401) (lf 401441) (lf 140202833862871) (lf 3326271)) (node (lf 56628540153895) (lf 114362699792520) (lf 68727060930637) (lf 116557896908816))) (node (node (node (lf 13355786375) (lf 126457259802696) (lf 13355786375) (lf 13355786375)) (lf 3288719401) (lf 8855446076609906966728) (lf 2097401)) (node (lf 10134659219) (lf 16711590041) (lf 68725718605909) (lf 3260675)) (node (lf 119859250946194) (lf 14295867589) (lf 53332488618016) (lf 3260747)) (node (lf 1035923583082487942) (lf 7315628109) (lf 1135039063399170220) (lf 123155503644696))) (node (node (node (lf 22541666230281) (lf 139652339056726) (lf 22541666230281) (lf 22541666230281)) (lf 132503030833321) (lf 1744981) (lf 8389615709)) (node (lf 117108525703317) (lf 483357) (lf 139103322218715) (lf 3293467)) (node (lf 53328528777241) (lf 127007486189767) (lf 129757540286628) (lf 3293535)) (node (lf 11879653543) (lf 6375989319) (lf 140203907735759) (lf 136349911810076)))) (node (node (node (node (lf 1089541) (lf 123156577386536) (lf 1089541) (lf 1089541)) (lf 892973) (lf 53331750412305) (lf 508966138500743216)) (node (lf 6198790635083801870468) (lf 3557179428) (lf 51682885550102) (lf 141304358887647)) (node (lf 10256777027746147745798) (lf 69823216705591) (lf 69825498701915) (lf 3309867)) (node (lf 11611218085) (lf 57729259970569) (lf 66528037642343) (lf 3252619))) (node (node (node (lf 13221798021) (lf 109963377180726) (lf 13221798021) (lf 13221798021)) (lf 7449600047) (lf 132506252353743) (lf 811091)) (node (lf 114910844559501) (lf 12282388631) (lf 14832853203) (lf 141304224686305)) (node (lf 17593863946248) (lf 42336097181701) (lf 1008928926708973774) (lf 3227973)) (node (lf 56628540137479) (lf 745551) (lf 1639371844329504812) (lf 131951059927056))) (node (node (node (lf 11208417415) (lf 117661971955796) (lf 11208417415) (lf 11208417415)) (lf 3288703017) (lf 6107603027) (lf 8389615675)) (node (lf 12013723795) (lf 136351657033880) (lf 53332555767837) (lf 3350935)) (node (lf 88521223348365) (lf 1630279) (lf 1013431976714698912) (lf 3211601)) (node (lf 26940786663461) (lf 15906513101) (lf 62129856897071) (lf 138548666662936))) (node (node (node (lf 79790579942186610048679940) (lf 138553498501216) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1466419) (lf 5704925252) (lf 141304224768221)) (node (lf 99516339626117) (lf 434221) (lf 139103053766813) (lf 3326241)) (node (lf 2214797329) (lf 127007083520135) (lf 57731273252903) (lf 3195235)) (node (lf 11342749833) (lf 6375989263) (lf 140203773452463) (lf 1474612)))) (node (node (node (node (lf 2483134469) (lf 138549740404776) (lf 2483134469) (lf 2483134469)) (lf 11611185293) (lf 53331750395921) (lf 141303419347153)) (node (lf 95118293082253) (lf 12148056213) (lf 122060220809414) (lf 1153061709118554302)) (node (lf 100615582834823) (lf 140200551833775) (lf 69825364451415) (lf 3227955)) (node (lf 11611185285) (lf 468418346611163144) (lf 66527500754985) (lf 3309947))) (node (node (node (lf 2617319431) (lf 126456051843126) (lf 2617319431) (lf 2617319431)) (lf 11879702671) (lf 132505178579145) (lf 2056419)) (node (lf 7674638247921714299016) (lf 12282405033) (lf 16846151899) (lf 1157564758855909600)) (node (lf 10268893321) (lf 1459208065542299652) (lf 1843297) (lf 3162439)) (node (lf 10847144912193109417990) (lf 1794255) (lf 16175177901) (lf 85772107743256))) (node (node (node (lf 1122313) (lf 136353669906516) (lf 1122313) (lf 1122313)) (lf 7583703081) (lf 12470404365078758055954) (lf 17114833147)) (node (lf 7748434236364146507923) (lf 1007675) (lf 68725718556749) (lf 3293449)) (node (lf 8117288054694580748428) (lf 47833655336967) (lf 1153045214430625952) (lf 3195229)) (node (lf 26940786647049) (lf 15906611405) (lf 69826438291503) (lf 98966515908636))) (node (node (node (lf 110510650499207) (lf 139653412798566) (lf 110510650499207) (lf 110510650499207)) (lf 3959873587) (lf 121510330671253) (lf 140754468946140)) (node (lf 6641530511650192507012) (lf 1024045) (lf 139103322218701) (lf 3309861)) (node (lf 10625756950164750401552) (lf 127008023044231) (lf 61029808136231) (lf 3178857)) (node (lf 163831125229612) (lf 14966989007) (lf 1080995317645164718) (lf 1753174)))) (node (node (node (node (lf 10000343173) (lf 116560312827956) (lf 10000343173) (lf 10000343173)) (lf 1433647) (lf 62128917192721) (lf 1153054011731837104)) (node (lf 918828891648401540) (lf 34638307680279) (lf 999917328870719638) (lf 141304359002361)) (node (lf 118209782145159) (lf 139650796011694) (lf 12913288357382577635406) (lf 3277117)) (node (lf 30239724216359) (lf 114362699792580) (lf 62129453998121) (lf 92368640737296))) (node (node (node (lf 4765048839) (lf 139650191573046) (lf 4765048839) (lf 4765048839)) (lf 16040452263) (lf 132506252353737) (lf 1859763)) (node (lf 1204243) (lf 16711606441) (lf 1810525) (lf 3195139)) (node (lf 1269787) (lf 112713432342661) (lf 53332555735073) (lf 3342663)) (node (lf 127005875364007) (lf 6241787981) (lf 16980484301) (lf 100065759117336))) (node (node (node (lf 13745036271621) (lf 126458199326806) (lf 13745036271621) (lf 13745036271621)) (lf 97318524493969) (lf 14698602707) (lf 17114816699)) (node (lf 117108525670547) (lf 12550824091) (lf 105181121531399715726917660) (lf 3277079)) (node (lf 990879889489035404) (lf 12027664488512367419398) (lf 15906414757) (lf 3342685)) (node (lf 468400752277372936) (lf 1695823) (lf 13503584176538181550126) (lf 117658213859356))) (node (node (node (lf 84122371432581) (lf 138555109113976) (lf 84122371432581) (lf 84122371432581)) (lf 12550840499) (lf 990909030104334484) (lf 69827243532351)) (node (lf 30238247673875) (lf 8389042205) (lf 121510330736797) (lf 3227943)) (node (lf 123705863905425) (lf 1646665) (lf 495453140528185382) (lf 3260781)) (node (lf 12483674284) (lf 13893165199) (lf 62129856946257) (lf 2031736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1222442c3550911 0x20e2443c35b0a22 0x1a1a444c8370b1e 0x1134245488b8c96) (w 0x19ac315846a911b 0x22463158686911f 0x224e03d80850019 0xaa244ac52d092d)) (q (w 0x123a44bc57d0c62 0x67c152489986aa 0x1c2c0c481f70622 0x1b0c35e86c50de2) (w 0x161a44dc0050d76 0x41c095489d8c7e 0x22862e58684913f 0x190423a81910531))) (q (q (w 0x28405280b69147 0x18e434a48a58772 0x22a62d98672914f 0x18b415348ab8cb2) (w 0x22be319848a915b 0x11ea458c0df0019 0x9c415348b38c72 0x22de32b8672916b)) (q (w 0x127245cc44d08d9 0x11f245dc52506ca 0x72a45ec0f50686 0x1c0245fc23b0562) (w 0x1a7c45b47018f12 0x209c2d9882a9183 0x2316076847a9187 0x1dfa463c7930e85)))) (q (q (q (w 0x195c33b477f8f12 0xb0c16388149193 0x233634f86469197 0x152467c58f0c19) (w 0xdac24d48d186da 0x2356315868291a7 0xcec23c48d78912 0x2014164882891b3)) (q (w 0x195c33a48299196 0x236e1b6849c9197 0x232246ec30b0d0d 0x1b6c08648df8d46) (w 0x1f5c07687dc91c3 0x239607287ee91c7 0xa92473c6db021d 0x1202114c22d0452))) (q (q (w 0x10fc2ab48e98676 0x23b6138828e91d7 0x12fc477c5a50cf1 0x23ce2d9867a91e3) (w 0x216a365c6cb0dc1 0x2152370c82d01da 0x1d2247ac82701da 0x7dc1d8870f0ed2)) (q (w 0x23e6064800c91ef 0x3247dc5e903fd 0xfc446b48fd81c2 0xdb400643eb87d6) (w 0x7dc367871087e3 0x235e22c847a8e23 0xca247fc8910911 0x1e3c36e49018606))))) (q (q (q (q (w 0x394073881e8dbb 0x140423d40e591c6 0x13b427f83b8903f 0x201415e881a91c7) (w 0x241615c88069207 0xe9a481c9030586 0x1b8a483c3a50796 0x8440ff46e38d9e)) (q (w 0x242e2dc867a9213 0x37c240490d8a06 0x7fa487c33b09fe 0x13343e74911862a) (w 0x24560bd87f89227 0x11ba48bc5a50cf5 0x148446d4919889a 0x246e0bd813c91b7))) (q (q (w 0x12f248ec6510d0d 0x13dc2a6491f8cb2 0x248e2d9861e9243 0x11ba492c4ef0771) (w 0x1c3c0fb49278c66 0x24a627d86768e1f 0x24ae25683d10771 0x24b623181430979)) (q (w 0x32497c8910915 0x1fdc498c119022a 0xdc41b388429267 0x23f607a88fc926b) (w 0xee249bc3470771 0x11f4240845b07ae 0x79410c819b0056 0x24e61a085610aca)))) (q (q (q (w 0xf341d480210531 0xee4006833b0902 0x24ee320845b08ba 0xee414084b10c85) (w 0x11ec1a1833b001a 0x24ee47e893b08fa 0x13fc47449399272 0x24f61a0847c91d3)) (q (w 0x3ac49fc0db0019 0x250e044813c9283 0xc2c4a2c2570651 0x252602b83a8928f) (w 0x24ac23d494b880e 0x25364a0892b88fa 0x7f425b868d0cc5 0x11644a684988d1b))) (q (q (w 0x253e1e78560929b 0x1efa4a8c4470796 0x206a4a9c7bd0576 0x254e4a982c1058e) (w 0x11ec144866f0c85 0x11644a68133022a 0x25561858328929b 0xee44abc34708f1)) (q (w 0xc2c15249598cde 0x38c06c800c92b7 0x257e1a0856492bb 0x190a4b0c45b0771) (w 0x31c00649638cc2 0x259e15682ca92cb 0x198a4abc4fd12ad 0x231c3c2496983fa)))))) (q (q (q (q (q (w 0xc344b5c5db0762 0x25be31688dc92db 0x25ce289897192b6 0x1b0a4bac6570d29) (w 0x1438589778f1e 0x1af4395833892f3 0x171a4bdc3b10e82 0x25f62b085650432)) (q (w 0xec400289770e89 0x25fe00c81dc92ef 0x1435f86c111c1 0x23861a5897c8d83) (w 0x15824c0c5130911 0x16fc2b049838b4a 0x261e2df8562930b 0x2626143865b0c85))) (q (q (w 0xd240c7800d03fe 0x262e2df85610ac6 0x24924c6c2710549 0x1b3c36649258a06) (w 0x1b3e14080d68d9b 0x1ad4144865d0c85 0xd3400485c703f6 0xb141dc897d08be)) (q (w 0x3bc06e800c931f 0x264e14186429323 0x265635e872b066d 0x259a4cbc3b10e82) (w 0x113424449678522 0x266e325866a9333 0x190a4cec30b1319 0x133c236499f8cb2)))) (q (q (q (w 0xee42e281fe9343 0x19ec33b86590cb6 0x260c33545c5924a 0x268e19585649307) (w 0x150a4d2c5bf0771 0x18cc14749a782e6 0x10642a349a988da 0xfd42de83b89357)) (q (w 0x18724d6c6250c3e 0x7124d7c625042a 0x7fa4d8c23303ce 0x95c0ef49b38cbe) (w 0x26de03689b58b3e 0x26e62cf8419072d 0x41c3f849bb80da 0x26fe083848e937b))) (q (q (w 0x26fa4e0c2710551 0x10642a249bf8a26 0x27162cf81de9387 0x15124e3c0fd025d) (w 0x169433549c9883e 0x1b1436180049397 0x1b160b981308d87 0x15944e6c32b08e1)) (q (w 0x27460fd8662939f 0x15942d2832b111d 0xaec3f749d38ac6 0x275e0b9894693ab) (w 0x12324ecc067025d 0x277622689db820e 0xd324efc5130fed 0x117c4b149e18796))))) (q (q (q (q (w 0x2796017819a93c7 0x4aa4f3c7110f19 0xf1433549e981fa 0x27b63be85ae93d7) (w 0x27be1d887410d7a 0x1a124f8c1b903fd 0x192c4c149f38606 0x13342384983899a)) (q (w 0x260c4fbc32b13eb 0x25e64bc81f69307 0xd324c1c5811305 0xaec0e249f987a6) (w 0x190c33181fd13f7 0xd342308281076a 0x15842b1802f001a 0x5c42a349fd80a6))) (q (q (w 0x1ebc12a81d893ff 0x762500c06d136a 0x21243d2825700ce 0x26ac4094a019402) (w 0x2dc0b98a011012 0x1a940ff823d0466 0xf5432189fd0cbe 0x24c23082810796)) (q (w 0x6440ca800d069a 0x15842b1802f0306 0x19aa4fec053033a 0x118414086430c92) (w 0x16940298199001a 0x281620d85469407 0x213405b81730f6a 0x8cc2e386a50c2e)))) (q (q (q (w 0xaec0e281f9047a 0xf4c1a680230052 0x27f41628a030aca 0x209a4fec66500a6) (w 0x20b40b986a51356 0x27f426682f3103a 0x119c3dc85811306 0x260e32384cd06d6)) (q (w 0x7da4fec4190721 0x18c4152470b8e16 0x11b4315866a9407 0x20240dd882e940f) (w 0x282e03683949413 0x21ea3a2c7450761 0x21f2506c69f0d4a 0x283650688830d56))) (q (q (w 0x263a507c5c30ac5 0x7942b1856507a6 0x1a944db88170376 0x212c4418647141a) (w 0xdac2c0819d0a6e 0x11844c4498f86e2 0x64c0c7800d03fe 0x284e26784709423)) (q (w 0x190c16f815d0fd6 0xd3422f802d0052 0x16fc19581ff0772 0x1594338866d0b82) (w 0x20640dc8a110ac6 0x283434f884d136e 0xdac2c08053033a 0x263e233898f06e2))))))) (q (q (q (q (q (q (w 0x191a506c02f0699 0x7944b3498f931e 0x249e493828e92cf 0x14dc15985330931) (w 0x1ee44c1898f0cfa 0x251c4174a1186e2 0x2da50ac8091092 0xbc1e583d50126)) (q (w 0x9543d78a178ac2 0x28544db883912aa 0x285c3cf4a1582e6 0x204c403895504b6) (w 0x71411e8233142a 0x190c32c83b91422 0x263c1b8858100a6 0x7940b989671306))) (q (q (w 0x6741b586470d56 0xbc2b041e58f72 0x14c0f28461001a 0x117c4d241e58b02) (w 0x259c0f2866d0c86 0x79632383710b02 0x248a4b3c0210125 0x622491c6ab03ce)) (q (w 0x1435d86bd0de2 0x267449188389423 0x260c4c781bb033a 0x209a50ac5830f72) (w 0xb142c18a151246 0x34e06982889247 0x12f432182df03fd 0xee4338866d0b82)))) (q (q (q (w 0xee24c5c98b0ac6 0x285e22f8a15930e 0xdc42c080531316 0x5cc2a2498b8372) (w 0x106420f87a49433 0x2a405b8a191437 0x261c1a68029088e 0x7a44c5850b0aca)) (q (w 0x1604029853703ce 0x7941b8836b08ce 0x1ee449185fd0372 0x268c50987d69247) (w 0x133c4e7498b933a 0xb142e2898b0fb2 0x6740dd81b91246 0x260c4c783710b02))) (q (q (w 0x57a2e2c1e50f72 0x170433c4923812a 0xd3c4dd87ec9317 0x28522e2c5c50f72) (w 0x17042b149a38cb2 0xdac2e287f2939f 0xab44d186428b8b 0x160450b83710b02)) (q (w 0x18b434349a386e2 0x126407e82aa942b 0x20e418589710a16 0x268c0ce86470d56) (w 0x7942e28983131e 0x16040f28a170f72 0x132c23541e586e2 0x1af435d80048b8b))))) (q (q (q (q (w 0x20024c7c1030d7b 0x1aea0f2c98303ca 0x150a35dc005132a 0x144c4cc4983899e) (w 0x268e07e848e932b 0x1fdc50bc4cd1171 0x4ba50cc1e51002 0x1a7c4014a1d8206)) (q (w 0xd3c2268981143f 0x25cc3f84a218fee 0x7945108a189447 0x2866226848c83cb) (w 0x191a510c6570d2d 0x5cc09541e583ca 0x176c18389e6944b 0x289e3418687045e))) (q (q (w 0x4c2514c3670fe5 0x270c4044a2b80c6 0x28be0f287f4945b 0xf44518c4eb0771) (w 0x28c2519c47d08f6 0xb423c8a3189fa 0x126451980c7001a 0x277c029837108b2)) (q (w 0x24e442149df8a16 0x218440689b7126a 0x24e62c08053033a 0x24e4519c4590931) (w 0x210a51ac1bb0566 0x28de430880d136e 0x5cc51689b71451 0x26de3fe848306f2)))) (q (q (q (w 0x1244321865912b1 0x26dc51a8a3707f6 0x1aac2c08053033a 0x1ee43238a2f13be) (w 0xee2248c2ad0376 0x190c32c866f11b2 0xd9c49c89810896 0x6ec156849106d6)) (q (w 0x28bc3558581069e 0x1fc2248c7b90c8e 0x28bc0ce89df12e2 0x12463238a1f0922) (w 0x160402983671275 0x24ee28985449273 0x1fb24acc1990019 0x18cc15449b7858a))) (q (q (w 0xd2c2b249df891a 0xa04516c00d1453 0x28d6319848c945f 0x4824efc10713bd) (w 0x12c43218a378502 0x11f424c83d10772 0xdc422c892b08f6 0x6fc02988fd0b02)) (q (w 0x28e6017800c9257 0x190422e8a3b8532 0x28f647e847b0902 0xa445174a3f80a6) (w 0x2ec0a880b6945f 0x11f42af86211402 0x259c0cc800d08ba 0x141c51782990306)))))) (q (q (q (q (q (w 0x16042c1819d147e 0x124416288fd0f72 0x8cc11e89b70a6e 0xde41fa83b70766) (w 0x27ec02989391256 0x7943fa8053058a 0x7963c886e482a3 0x1244372c2f31001)) (q (w 0x24ae20c87f28923 0xea249cc34b0901 0xd0423c49678682 0x27ee49587fc936f) (w 0x280640685131031 0x28be22e82850c85 0x5460a884910fdd 0x2cc05d8099088d))) (q (q (w 0x5b4194449182f2 0x1ac3d084910fae 0xdc440e89b500ae 0x25cc185882106d6) (w 0x8f4413882d04ae 0x20ac0e286ab0d3e 0xb1c16488291362 0x19140ce82c112a6)) (q (w 0x544093853700a6 0x1fc05a44918c8e 0x20a616081509043 0x261c4a9c9e50ac1) (w 0xd342b249738b7e 0x190c14480090336 0x26c64b983b90cb2 0x26c451fc45f0771)))) (q (q (q (w 0x7e40fe894d12e6 0xdc432382c9038a 0xa2c0a8858100a6 0x288a248c8290922) (w 0x124441487f7033a 0x160650f86468923 0xdac3fb44918922 0x191c34f88031446)) (q (w 0x20040ce88290922 0x20a64f385da8923 0x253617082df0c85 0x231e1d888c70ec1) (w 0x25441049738a3e 0x26c60ba879c9043 0x1ff2511c2c10fe1 0xbcc2484a418832))) (q (q (w 0x290e16387ee8923 0x200a0a8c49102a2 0xfec1bc44918a26 0x25f44f28562948b) (w 0x169430449e58b8e 0x1a9c0a887f8948f 0x1fe2524c6471006 0x116423e4a4b8d4e)) (q (w 0x293e26d88b8949b 0x77a4e2c06d1389 0x18bc2bc4a5180da 0x11b252ac48d14a7) (w 0x172c3414a5789b6 0x296e2ae858894b3 0x297600480070245 0x125a52fc525092d))))) (q (q (q (q (w 0x126a530c45f0a42 0x32531c11d08c2 0x1e4c3964a65823a 0x299e1fe85f88e5b) (w 0x29a62ea85d711ed 0x161a535c62f0af9 0x69c2bf4a6d8aba 0x29c6314857894df)) (q (w 0x1552539c64b0d05 0x14942aa4a75885e 0xd3c2c64a77885e 0x123253dc5c914f3) (w 0x17242c24a7d94d6 0x16842cb884694ff 0x2a0e2d986749503 0x162211ac2351211))) (q (q (w 0x3b423e4909808e 0x2a1e2e58a72950b 0x155a544c4591509 0xf6c0504a8b879e) (w 0x1b363668004951b 0xe62547c5270939 0x9643da4a9180d6 0xd542464a9390fa)) (q (w 0x2a5e22080ba952b 0x189a54cc3550afd 0xc5c4884a9b887e 0x2a761a784889223) (w 0x126254fc36f074d 0x172c3044aa18a4e 0x95c12a87ae9547 0x2a9632486788f5f)))) (q (q (q (w 0xe9a553c21104d9 0x12c0594aa9887e 0x19243214aab808a 0x2abe279847a955b) (w 0x2ac62da833d0ac1 0x161253fc34f14fd 0x192c3424ab38aba 0x2ade17c87d2956b)) (q (w 0xbe43ec4ab99002 0x17a44d94abb907a 0x1f8a55ec69b0d32 0x1f6a55fc87505f2) (w 0x2b0e4258ac185f2 0x2122562c5a7132d 0x159a563c5a10b3a 0x2b2e3398ac98c6e))) (q (q (w 0x2082069c2df01a5 0x14641f542df82f2 0x1b26364800487d7 0x1235fc6bf0009) (w 0x1c1c0fb40058d8e 0x1c1e38481f68d8f 0x9ea0fbc70d03ed 0x1c6413d47098e2e)) (q (w 0x1c5e38d827a8e1b 0xec213dc71d04f5 0x1d0c1d847198e82 0x1c763a383b08e37) (w 0xec23a0c7490761 0x1d4c22b43b18e96 0x1d0e3b8855a88af 0x156a3a3c7750ab5)))))))) (q (q (q (q (q (q (q (w 0x1dcc2ad47498ede 0x156e3b6855a8e97 0x19523a9c7950ca9 0x1e4437d46558f2e) (w 0x1cde3c887368df7 0x1c62363c7910d8d 0x1e442ad47198f22 0x1bce3c986f28ab7)) (q (w 0x1afa3abc7930ead 0x1e4c38346bf8f26 0x1c6e3c9871a8e0f 0x1b523a4c7930e91) (w 0x1e3c37a46d58f1e 0x1bfe3c786fe8deb 0x1cea397c78f0e5d 0x1e3c3bd473b8f1e))) (q (q (w 0x1c263c787088edb 0x1cc23a1c78f0e85 0x1e2400247318f12 0x7de3c481f6800b) (w 0x1b5a38ec7890e39 0x1da437346d78ed2 0x1bb63b486ec8dcf 0x1cf2399c7690e65)) (q (w 0x1da43a8473d8ed2 0x1d763b4875c8ea3 0x1b223b3c7690ecd 0x1da43a046c98ed2) (w 0x1c9e39487268e83 0x1ba237cc7290df1 0x1ca438246e98e52 0x1b6639486d88e0b)))) (q (q (q (w 0x1bba390c7290e41 0x1ca413d46ef8e52 0x1ca600388a484f7 0x323b4c631051d) (w 0x11ec240845d0686 0xbcc3f4476f89e6 0x10fc4b3477185e2 0x1dd60dd85888ee7)) (q (w 0x1dee2da843b0c39 0x148c3c4c5290771 0x20741aa88248f1f 0x1e4e2f0861e8f23) (w 0x123c22a83570d85 0x96c19447958916 0x2086217854c8f2f 0x6ec2c348a58a52))) (q (q (w 0x2b3e2ae85e1159b 0x1a12568c32b08fd 0x18dc324858d0b92 0x2b560b989aa95a7) (w 0x2b5e228844f12ed 0x25e256cc4190731 0x1a6256dc1a30352 0x17243044add8cae)) (q (w 0x2b8607f86c295bf 0xec2571c50f1239 0x126a572c40d082a 0x23c43074ae78c72) (w 0xa8c0ef48f18a8e 0x142c34a4ae9825e 0x1436f4aeb8b92 0x1e042d84aed8226))))) (q (q (q (q (w 0x9e41534aef8e82 0x27a2579c0ff15e3 0x13042354af582c2 0x2be6287854295ef) (w 0x6dc0ed4afb8982 0x2bfe29583b895fb 0xa9a580c14702a9 0x15c0f04b038c66)) (q (w 0xc040fb871e960b 0x2be62628af88e3f 0xe82583c1a70af9 0x3cc23d4b0986d2) (w 0xf5c33b4b0b8a02 0x2c3e1b28894961b 0xa9246cc4fd11b1 0x6941544b118c5a))) (q (q (w 0x2c5625f846c9627 0x2b8258bc4150a8d 0x1b40974ae18206 0x2c6e26685469633) (w 0x1a12532c11f14c9 0x1a2258ec223044a 0xb3a58fc223044a 0x2c72590c29904fa)) (q (w 0x2c4611182211622 0x1d32591c6c70e25 0x2c96211874d8e32 0x25d2593c36b092d) (w 0x1a8456e4b298d42 0x2cb6318857c9657 0x2cbe11182210555 0x4c2598c03d0af9)))) (q (q (q (w 0xfb42bc4b3380c2 0x2cc259bc3e7166b 0xc0c1524b318076 0x2cee2f086249673) (w 0x2cf61d783ad0845 0x2cfe14c863b0ced 0xc1c5a0c6530d0d 0x2d161b585849687)) (q (w 0x16943394b478bc2 0x2d2e03683969693 0x14542a283e50d05 0x2d3e0368130969b) (w 0x11b25a8c0591439 0x178435c4b538186 0x234a5aac6990d3a 0x7441544b5788b2))) (q (q (w 0x1164079847e96b3 0x2d76181868696b7 0x2d7e1a7850b0939 0x1a1a5b0c7870bb5) (w 0x194c3424b638a2a 0x2d9e28087d296cb 0x232a5b4c5e712e9 0x14043d94b6b8b76)) (q (w 0x1a844644b6d8f36 0x2dc60ce82b496df 0xf044474b7381fa 0x93c3874b75877a) (w 0xc341944b77848e 0x17940df858696f3 0x2df6392831296f7 0x126a5bfc6370d39)))))) (q (q (q (q (q (w 0x1a625c0c36d023e 0x195c3508b6b1222 0x2e0e22c849e96d7 0x11aa5c2cb4311ed) (w 0x196c33c4b87889e 0x25be4b782a69713 0x11aa5c5c6590771 0x11645934b8d8896)) (q (w 0x2e3e2e48682964f 0x2e4607e834f0939 0x2e4e21584370771 0x1d025cac65b0ce9) (w 0x1d125cbc5150a1e 0x147a5ccc5150a1e 0x113c57b451f8946 0x2e6e2e4868895ef))) (q (q (w 0x150a5cec69f1195 0xff434e4b9f897e 0x2e8e26685429743 0x127a20bc4170a8d) (w 0x16225d2c0fd069e 0x20f25d3c49f0c7a 0x3cc3e94ba9899a 0x2eb61b283b89757)) (q (w 0x12725d7c4591179 0x1dc1d34bb186d6 0xc2c4b74bb386da 0x161411f81c492df) (w 0x8c1cf4bb58b12 0x38423e4bb7874e 0x2eee0d381da9773 0x25d45dec2410bed)))) (q (q (q (w 0x2c345ce4bbf95ba 0x2e7602183a0961b 0x12725e0c4b10cc5 0x325e1c36d023e) (w 0x2640af4bc588c2 0x16e427e88b6978f 0x2f261ef83b88b73 0x17e25e5c6a50c8d)) (q (w 0xf9c2a24bcd87f2 0x2cd25e7c4090722 0x12a431a4b3586a6 0x2cde59b854497a3) (w 0x1e025e9c03f06bd 0x2f562d783370e66 0x2f5e18481ab0549 0x1b2457081af0551))) (q (q (w 0x15e25ecc70f0e16 0x2cdc5edc3e507c2 0x2ec00e80b8966f 0x2f7e295849697bb) (w 0x19f42c28a490b0d 0x2f861fe837a9493 0x2f8e27884e50771 0x15124f6c6c713d9)) (q (w 0x42c0d94be58836 0x2fa60b6898297cf 0xc7a5f5c4290aa9 0x28218dc31b03fa) (w 0x84c01283d902a6 0xdf20a9c0b50176 0x1ec006421387f6 0xf661b58a62863f))))) (q (q (q (q (w 0x24225f6c4f30901 0x16d43134909808a 0x2fc608d849897df 0x2fce24c83fb06f5) (w 0x2fd62e683530af1 0x20425fbc5cb0d11 0xd825fcc8090b2a 0x29ac4424bfb87d2)) (q (w 0x16dc0ca856294d7 0x2ffe2cd881297fb 0x161a600c55f08fd 0x158a0a8c58502a2) (w 0x15742b04c038aba 0x301e22c849a980b 0x542604c3410901 0x17443414c0b8aba))) (q (q (w 0x40408286cc981b 0x1d141d88795181f 0xd441f583f29823 0xcac23c43eb8ba2) (w 0x304e22c847887e7 0x301a60ac233038d 0x14342a14c17823e 0x10fc2aa4c198986)) (q (w 0x128c254846c9837 0x307e2ae8642983b 0x308623c802d08f5 0x4aa611c1670a8d) (w 0x10fc2a64c2582ce 0x3c41a18480984f 0x30ae22285529853 0xd9c2c24c2d8d5e)))) (q (q (q (w 0x1a52618c5ed185f 0x26c0af4c338bc2 0x1494214854e986b 0x30e6294869a986f) (w 0xd141d04c3b8bce 0x30fe10c819a987b 0x19e2620c36b0749 0x195c4944c438a02)) (q (w 0x311e2ae895e988b 0x19e2624c3410ad1 0x7409e4c4b8b7e 0x126a00ec0e302be) (w 0x11f2626c49907f6 0x2252627c47b07a2 0x9541944c5186e2 0xb8416d869898a7))) (q (q (w 0x315632588dc85c3 0x18d262bc6a70c8d 0xc2c4504c5984e2 0x3176278848098b7) (w 0x317e24b80510931 0x317a630c3730939 0x10042fc4c6388b2 0x31962c485850382)) (q (w 0x126c24e83f7147d 0x11402783a7120e 0x319e3588646947f 0x13c547849d18ca) (w 0x158a634c3770b12 0x1a40974c6b8b66 0x1a545de869898db 0x31be1a08560977b))))))) (q (q (q (q (q (q (w 0x2362638c51318a9 0x39c40f4c7388b2 0x10ac1d44c7588b2 0x241e1b6890698ef) (w 0x162263cc36f0749 0x31ee1b7855d037a 0x317a63ec6390ced 0x2a2c33d4c7f8c72)) (q (w 0x320627a8c089517 0xe82641c4350a9d 0x2ad2642c435067a 0x3b46044c878b96) (w 0x22ec46d83b89913 0x322e293854c91b7 0x2e52646c45d08f5 0x4646304b958b66))) (q (q (w 0x321446d4c618a4a 0x236e03d811906da 0x24f2642c21b0b8d 0x15742b24c8f88ba) (w 0x324e290891e9923 0x325607e80570279 0x325e291865d0979 0xe7a64ccc5f0019)) (q (w 0x21461e4c9b8682 0x11e431c8672987b 0xe8264ec3cb079e 0xc2c1534c9f810a) (w 0x41c651c2711943 0x96c20e860c994b 0x32a622f8c5e994f 0x2ed2655c2570c19)))) (q (q (q (w 0x234a51fca5b147e 0xdac51f48d388c2 0x195c5414a3f8aba 0x32be2158624995b) (w 0x326a658c3411809 0x187a659c3650856 0xfdc1d045eb8bd6 0x32d608c849d00f6)) (q (w 0x125a65bc5e70c49 0x3b446b4cb986f6 0x32f61a08c129977 0x158265fc45f0931) (w 0x30fc2b04cc18c7a 0x330e31e8c3f8aca 0x323a662c43f0751 0x16943074c8f81b6))) (q (q (w 0x23ca664c679198f 0x1a843394ccb8d5e 0x13cc23c4ccd8b66 0x13cc35188b6999f) (w 0x334e1da853299a3 0x19e266ac50b0a9d 0x14a45b44cd7897e 0x336637f81b696d3)) (q (w 0x2d1a66dc2170335 0x22bc1544b478aba 0x12641bb8bc4915f 0x2640ab4bc5893a) (w 0x8e42fc415789f2 0xff4023837c99bb 0xec266fc39f0752 0x162a670c3c70946))))) (q (q (q (q (w 0xc4447b4ce38bc2 0x1aac4794ce5861e 0x15f411581b099cf 0x15743ba4ce98af2) (w 0x16462c88bf499d7 0x7fa5fac1730f71 0xbcc2d84b899712 0x139c22f8c9299db)) (q (w 0x10a421a83b89927 0x16542cd887299df 0x33ce4888a2099e3 0x296a5efc45f17bd) (w 0x165c4398cf586d6 0x2c4c0c44cf7958e 0x1c2c36486f50216 0xfc2464b138e1e))) (q (q (w 0xd8267cc10b0552 0x144c4974cfb87c2 0x53c05b492f8616 0x6fc536414f8176) (w 0x1e1e39d878694db 0x273a46ac8d50915 0x116449e4cfd832a 0x34062f08a2099ff)) (q (w 0x23c2681c6d900e1 0x341612d841f02ea 0xe42683c55d1689 0x142c34d4d09878a) (w 0x18e424f4d0b8b92 0x58c0984d0d8d3a 0x34461c085409a1f 0x161c689c3fd06f1)))) (q (q (q (w 0x345e1a0847e9a2b 0x32ba68acd150ee9 0x132c58b4caf8bce 0x346e046813c9a33) (w 0x31f62798c7d155d 0x138268ec3f70aad 0x144c4d34d1f877e 0xf843158980934f)) (q (w 0x101c2a24d21969a 0x34961a783a49a47 0x2a2a469c11511a5 0x11142aa4a8b89ee) (w 0x11645574d2782fe 0x32161ed8c849a53 0x2292680c6a11a01 0xf3464e48a58d52))) (q (q (w 0x32b63508cac993b 0x22aa0abc17d02ad 0x195c58648ab89d6 0x33de2ce8cf6961b) (w 0xfaa676c20919d9 0xedc29a43eb8a32 0x1a7c58645318a62 0x2c3626b8b748a6b)) (q (w 0xfaa5bac5131109 0x132c1d843eb8816 0x13ec4794d2b8982 0x2cfc31c8c009a5b) (w 0x3cc28086770cf6 0x2fe65408bf8967f 0x1b34600c7470c69 0xd5c1aa8109053e)))))) (q (q (q (q (q (w 0xa7e244848b1116 0x34be0d4805903b9 0x30aa698c6a312e9 0x41c4464c2b8d52) (w 0x1e063a887809a67 0x283269ac06d0259 0x4042464a0d87a2 0xa9269bc35508aa)) (q (w 0x34ee1698d3985aa 0x88c501ca030af5 0xd542bc4223844a 0xe442258ad09a7b) (w 0x41c0964ad18912 0x350632b86429a7f 0x11b2693c5271a4d 0xdc0d84d438c5e))) (q (q (w 0x351e1ad89769a8b 0x352638d87610a39 0x127a6a5c8fd08f5 0x9e41544d4d88be) (w 0x27ac2354d4f8212 0x8ac2ef49eb89ae 0x26641f183969aa3 0x80c0c54d5386a2)) (q (w 0x3556378818a8407 0x190a6abc4910fed 0x5ac3e94d598d16 0x34742a84d5b8f3a) (w 0x357634f89749a3b 0x11b4238833115ad 0x127a6afc6690b4e 0x13e42a94d618a4e)))) (q (q (q (w 0x8ac3064d638876 0x18ac6064d658442 0x18341038aee981b 0x12a422b4d678c0e) (w 0xa9401d810e88af 0x14c24e4d69854e 0x11c24e4d6b809e 0xdac5304d6d8086)) (q (w 0x194428b868294c3 0x22b645686849adf 0x35c628b851911ed 0x35ce21e84310771) (w 0x35d62a283bf0a85 0x122a6bbc6ab0c8d 0x1c0c0d94d7981fa 0x1c743ad4d7b8d92))) (q (q (w 0x217a6bfcd1f1afb 0x2b326c0c843188e 0x100c05b4acd8aba 0x85e2dd82170c42) (w 0xac013814702b9 0x8443104d838012 0x1af43684d858432 0x6c26c3c0730da3)) (q (w 0x1a226c4c70b0dfe 0x10643064d8b8a32 0x363e28986889b1b 0xe426c8c6350ea6) (w 0x15ea6c9c40906a2 0x36560d382a90c62 0x365e230811d0931 0x1f3a6ccc5b30c4d))))) (q (q (q (q (w 0x366e25f84cd0cf2 0x1f4a6cec0870019 0x35b409e416382c6 0x35b44684d9f8232) (w 0x28ca468c1191ad6 0xdec24e4da18236 0xf8c3034da3978a 0x12226d2c5d10d06)) (q (w 0x2df26d3c51906a2 0xddc2c44b7d83ee 0x144428687449b53 0x36b611285da9b57) (w 0x25da6d7c9110d39 0x3ac2404db1865a 0x67453c4db38686 0x9c408382a694f3))) (q (q (w 0x161c02985849b6b 0x1d1439d83609b6f 0x36ee3a187449b73 0x151a6dec1a71319) (w 0x16a447b4dbf82d6 0x370e0d381de9b83 0x77a6e2c34f0b15 0xd3c4d14dc780ce)) (q (w 0x37262c689a3856a 0x372e154863313b5 0x18d24a9c9530ac5 0x41c4b74dcd8e86) (w 0xf8c4bb496f8a26 0x374627a85529b9f 0x276a6e9ca150549 0x333a581c1071606)))) (q (q (q (w 0x11646104dd588b2 0x8243834dd789e6 0x12fc2354dd98dfa 0x377618488f69bb7) (w 0x1c426efc4870555 0x22126f0c2e505de 0x2241d34de39122 0x379e0b983289bcb)) (q (w 0x37a60d38b2d12b5 0x782473c6bf11cd 0xd545354deb830e 0x1b46368807094d7) (w 0x29f61ae810b14f9 0x19aa6f6c6f50e15 0xa926f7c64d098e 0x374a596c1a7165a))) (q (q (w 0x69c1554df18a16 0x37d603681e09be7 0xc2c6f48ddf1ba5 0x14c1bd4ddf834e) (w 0x37e62e788f69bef 0x321a6fdc30b0d11 0x112c2364dfd8616 0x38060318ae09bff)) (q (w 0x1c2a701c1830acd 0x3fc0954e0595c2 0x14542ea86829c0f 0x1b3439a83389c13) (w 0x2e1e2638b869c17 0x1092706c57703b9 0x15dc0ef474d8e9a 0x38461838b649c1f))))))))) (q (q (q (q (q (q (q (q (w 0x30361f08c0d0911 0x1082709c2271b8d 0x11042a74e1580ce 0x1c2c0d286c29c2f) (w 0x1934251866a9c33 0x15142618ae49c37 0xf042d84e1d8a86 0x388610288f69c3f)) (q (w 0x1834103c2070c0d 0x389619589189c47 0x1c3a36ac6d50e15 0x132c2a34e27849a) (w 0xe401b8dca9c53 0xb640a04dcb820e 0x38b638386fc9c57 0x181a717c3bf0c1d))) (q (q (w 0x38c62d3866b077e 0x1c3a716ce2d0365 0x2282719c30d060e 0x11344f54e3594e2) (w 0x38e632988a09c6f 0x24e271dc3e90761 0x674155493981e2 0x38fe314857a9c7b)) (q (w 0x29aa720c5cb14b2 0x134420b4e43834e 0x391608586c2882f 0x15ea723c1af14f9) (w 0x11c2724c227045e 0x83c3074e4b8662 0x393e0ba8c529c9b 0x394602c81050259)))) (q (q (q (w 0x394e1f683e30c19 0x78272ac2f51c65 0x1a8c56e4e578032 0x396e7198d8a9cb3) (w 0x397619b89970e66 0x29ca72fc4a70c69 0x398628c848907d2 0x398e38e875b09bd)) (q (w 0x303c60e875f09bd 0x11bc1e1848d0912 0x137a732c44d08da 0x36b45b24e67875e) (w 0x6da734ce330a32 0x39ae0ee81e10442 0x13a4736c4f90771 0x1d541f387189cdf))) (q (q (w 0xf0c60e84df1cca 0x3996226846d08de 0x14440958c0f1a55 0x39c6226846d0a76) (w 0x303c36680590259 0x62c0fa87169ce7 0x1bdc2538e6b0c6a 0x1b41a88c110dfa)) (q (w 0x1aec35f86c90e8e 0x4140808107181e 0x1a0a0fac3c30912 0x34b238bc6790c92) (w 0x32b441f4d2d8d5e 0xc9c0f04e759072 0x39de00a80191666 0x39e61e183550d76))))) (q (q (q (q (w 0x11bc73c8e7703e9 0x1134244828b08da 0x39e644681050202 0x62c0ef81f3036d) (w 0x1aea73dce6b0406 0x41408081f506aa 0xec20fac3c30912 0x303c35d8b4b07c6)) (q (w 0x39dc73ec4870202 0x11bc60e8e510786 0x39fe73c844d08da 0xf9c0368061132d) (w 0xf0c73f848d025a 0x1134236846f183a 0xc2c3424e799cf2 0x3a0632a86349cff))) (q (q (w 0x1b2437e86f71cf5 0x80c0ef4e838d7e 0x8240f0420383ba 0x541c286ba9d0b) (w 0x541c289969d0f 0x3a26246812d07ce 0x14ec745c0150261 0x1134237846d1ce2)) (q (w 0x39e673c87ec9ce3 0xf0c4468c1d1d11 0x3a36226846d08de 0x3a3e45685770555) (w 0x18d2748c25b0c1d 0x137c253828d851a 0x1d2c0a48e730ebe 0x1aec1aa8e6b0d92)))) (q (q (q (w 0x40474386bf0dfa 0x41c1e18489020a 0x2234237846d03ea 0x131c60841f5889a) (w 0x40435d835103ea 0xf0c244888d020a 0x7d6226846d08de 0x2ddc72ace550651)) (q (w 0x13246084e739686 0x1f4c226848906a2 0x41408081f50d76 0x11b423783c3111a) (w 0x11342378e77089a 0x29cc1f488f683eb 0x3a4e1ad88f69cef 0x30747288e7d1d11))) (q (q (w 0x1134236846f0786 0x38dc1d84e5183ea 0x39f628b85190c96 0x39aa73cce790fdd) (w 0x1c1c1f686fd0af2 0x7740f0822111ee 0xa3c3188273040a 0x6424381e11cf2)) (q (w 0x307469f812d0786 0x4030846d08de 0x7d622681f51ca2 0x11bc2658e870d89) (w 0x1224080810508da 0x7d4738844d111a 0x1a242538e3a83eb 0x1b163648e330d0e)))))) (q (q (q (q (q (w 0x29cc445822f1ced 0x39460fa87ec9c77 0x311273bc6af11d5 0x1edc3e78c458d46) (w 0xe7a73cc7c70fa2 0x3a563f98e89887e 0x35bc1b085710c69 0x1c274bc3af094e)) (q (w 0xd6c7398e7b02d2 0x1d6474b899709be 0x1bec39b86f90db2 0x1cac39a87330e5e) (w 0xf0c35d83370182 0x39ea36cc489007a 0x1c643a286f10dfe 0x1b340848e7a9ce7))) (q (q (w 0xd541d886f90e0a 0xee274cc351070a 0xa7c73d4e9b8a46 0x192c4cb838506aa) (w 0xa7e1d887050df2 0x5400c8e0d1b71 0x29cc1f4829f0662 0xa84101429f898e)) (q (w 0x1c1473d4e0d8c6a 0x3a762ad87470de2 0x3041c283550c6a 0xf446e86c10db2) (w 0x42436c4e9f8912 0x122401e83c30d76 0xf0c74f84a71d32 0x11344468489007a)))) (q (q (q (w 0x2e6e5cd858a8db3 0x1c240db8e971d25 0x1c2638386fd0e16 0xc2c6ef8bfb0d11) (w 0x93c5bb873d0e12 0x7840ee82211686 0xc19880150032 0x122401e83c30db2)) (q (w 0xf0c14f888d089a 0x22342268489007a 0x12fc46f8802853f 0x39ca36cc7f91002) (w 0x30474e8635094e 0x129c70647099d06 0x20f25fdc7470dee 0x432706c2b91cea))) (q (q (w 0x1cf43a54e738d96 0xebc25383610c6a 0x21a4671886a9ceb 0xa7c36c4e8390e2) (w 0x156c33386348db3 0xcdc1ad80c10e56 0xf41e189970d76 0x131c17488f69d27)) (q (w 0x3a6617487069d2f 0x3a5c1ad8e6b0dfa 0x7840ee8221049e 0x3a5e1e180150032) (w 0xd441c283550e11 0xf0c2268e971d26 0x1aea749c4c7007a 0x3a1c1aa81a712fe))))) (q (q (q (q (w 0xcc41a8897692ff 0x3a0c74a87fc9d3f 0xfa40ee819d1956 0x1aec6dc801907c2) (w 0x424743897f1d3e 0xa7c36c84c71d26 0x11b423783c30656 0x1134244803d069e)) (q (w 0x39ea14fce51111a 0x1cac39a86fb0df2 0x1b245fd46d9866e 0x11341988e9f0d9a) (w 0xf4084897f1d0e 0x1b343624bfb8786 0x1adc30b839e8d8b 0x14dc25f8d9b0cee))) (q (q (w 0x362a741c4cd0f9e 0xf841f48545064a 0x3a4e5a1824711ee 0x3a4a66cccd90e15) (w 0xb5c31a4e93849e 0x1b8c001810c9d2b 0xfa4750cd2b132e 0x3a0c324868311ba)) (q (w 0xd3c1e1832b0f82 0x3a0e33e84c1007a 0xd441c28bfb0e11 0xf0c22688850662) (w 0x19147414709807a 0x36e402b8e0e97f7 0x182420383e10742 0x1f2c2d282570c1e)))) (q (q (q (w 0x1f4432b8cad1b36 0xcac3e787c117f6 0x130401e834f0786 0x11342448709099a) (w 0xa8c6c54bfb911a 0x36e400c83e903ba 0x4244bf8e870d76 0xf0c7504d8b807a)) (q (w 0x340c39a4d9b8982 0x395a36cc3370db2 0x5d436c8d03802a 0x366c44383e10a8a) (w 0x1c246c5803d1d26 0x113424483c30982 0x32ac70646d9911a 0xf46cd83e107d2))) (q (q (w 0x110c1d14d8b899a 0x21343da887d0112 0x383e52d88729c1b 0x383c5b78ce310e9) (w 0x32ac12a819d1c1a 0xf841f481e103ba 0x3a1c35d8db90032 0x12fc6c5810912fe)) (q (w 0xf41a783c30656 0x1582671c4cd0982 0x2094655855d1186 0x230e44383e107d2) (w 0x36e46cd800312fd 0x1b6467188c3132e 0xcac728870917f6 0x1134244803d0786))))))) (q (q (q (q (q (q (w 0xa7c26684c1111a 0xa7e226846d08de 0x2dda36cc1c30b11 0x1a8c49447099ce6) (w 0x230e32b88350fb2 0x1f2a494c17f0f39 0x1b024bfc657199a 0x39443dc4bfb807a)) (q (w 0x7841908a14999b 0x1b1400a8019051e 0x1b1623782ef0786 0x1a1c1f486510761) (w 0xc843888ce38d12 0xfa47314d8b848e 0x383634386890ca2 0xe141aa81b703bd))) (q (q (w 0x1c2c39986ff066e 0x362c706830d1c66 0x24726c5cb4305e2 0x1aec44d8e9f061e) (w 0x9c408488ed030a 0xf0c4468489007a 0x61c226846d08de 0x174c344491d91da)) (q (w 0x2d061878b409c1f 0x226e13881851135 0x362a72bc6490ced 0xf0c4468489007a) (w 0x362e226846d08de 0x362c26382ed1c75 0xf0c2448187030a 0x362e226846d08de)))) (q (q (q (w 0x1b1614782750d89 0x2234244803d1b16 0xa7c48e844d08da 0x221c4428996923b) (w 0x38cc11586889b17 0x23dc1c28b1f03be 0x132c2608db90e82 0xd4472e4e3b9686)) (q (w 0x6146c58e3b07d2 0x2234244803d030e 0x11b426584c108de 0xf423686c5089a) (w 0xa7c446844d0912 0x237c43546c5923a 0x2b2c2d9891d90fa 0x17845594acb8656))) (q (q (w 0xf40c386c09b17 0x5438481e09c77 0x38ec147827317f6 0x12242378709807a) (w 0x21aa71dc88d089a 0x183c565887d0d46 0x182448e4acb8702 0x16cc5658e750ae2)) (q (w 0xcac25f85670b4a 0x113425386350ab2 0x91c17981831002 0x1cc41a88336923b) (w 0x137c3aa875b0e32 0xd5419b4acb8786 0x18d438587430e5e 0xbcc56584a7123a))))) (q (q (q (q (w 0xf0c22682f105ca 0xd546dd491d830a 0x1d047404e5d86a2 0xa3a739c3511cba) (w 0x38ec0018275123a 0x122401e846d08de 0x394414f888d089a 0x5ec475491d8d8a)) (q (w 0x38ee1e385b091d7 0x39d626b84c70e89 0x3a0642284fb0fb5 0x399a741c5b30ad1) (w 0x1d2c72f4e678756 0x11b423783c31d3e 0x3a4e1aa844d04e2 0x11b423783c30d75))) (q (q (w 0x200427d87d29d43 0x3a960c388ec9d47 0x1b242268e931d41 0x3a9e08581091d4a) (w 0xa7a754c62d0cd5 0x247444684891d4e 0x3444235491d889a 0x9d474a8e729a23)) (q (w 0x39ce2268e5d1d3e 0x113426084cb08de 0x122401e8d111d57 0x3442756c44d111a) (w 0x11342448ead099a 0xc8c2ad8d909a23 0x1514395873105ca 0x221c1f083e9066e)))) (q (q (q (w 0x1c246cd800304ea 0x22342268489007a 0x223475384cb0982 0x1c26688844d0912) (w 0x1cc635d8e871bd5 0x11b4226870908dd 0x3944362891d089a 0x1c26266846c8d8b)) (q (w 0xa7c48e844d0d8a 0x17044888adc853f 0x195c45486731072 0x1a8c350886a8d8b) (w 0x34461398b76923b 0x1ff26c8c3571ce5 0x20043628deb8d42 0xa3a739c4bf0a16))) (q (q (w 0x40c387311a22 0x1cc66c889970006 0x34462268e7308d9 0x19e414786371c05) (w 0xcac25f810d04ea 0xd41cb83369ce7 0xf0c2438e730002 0x39cc398848c9ce7)) (q (w 0x36ac3a086dd0e5e 0x332c43885110a72 0x3444441887d0b66 0x11bc60e84bf0786) (w 0x3a7a398c44d08da 0x1cc2688c32d06ae 0x23aa398c29f1ca2 0xbc426f48eb89f6)))))) (q (q (q (q (q (w 0xf0c739c71d0eb6 0x1f4a74fc46d08de 0x146474f4ea782f6 0x1cc414f85130a2e) (w 0x14e47394731889a 0xbbc1e18aef0c1e 0x394c236846f183a 0xf1c7174e7384ae)) (q (w 0x9c66d4e2f9cc6 0x394c2518e2e804f 0xa7c2268e7299b7 0x42435e47318e62) (w 0x137c5658755091a 0x4240624e2f8786 0xfb42bf874a9ce7 0x3a4c1d8819f0c6a))) (q (q (w 0x1b3444d8b130ea6 0x39cc00286c91d42 0x33e475282eb0296 0x11bc1e18271183a) (w 0x23b40c2844d08da 0xbae084848c800b 0x36ac4cb86c31b22 0x1471785110a26)) (q (w 0x11b42378c1d0786 0x11341388cf91d4a 0x1d4e33f8c00800b 0xa7a589c5e10d2d) (w 0x15fa002c731000a 0x1d840d1851d14d2 0x1d1438d88f70e86 0x15742f085868e63)))) (q (q (q (w 0xd5c02e83949803 0x1617980049b23 0x123454a83851cf5 0x38be19b86cd0182) (w 0x39ee19b87330ded 0xd401d83970406 0x41f383e3091a 0x80c01d848c9d27)) (q (w 0x265c37b835700ba 0x3a4e0008e930e82 0x1ee274fc6370ac1 0x39443f787f10572) (w 0x19fc31a4ead800a 0x247648e88c89d5f 0x21f42ae85b30ac1 0x394a48ec91d10ee))) (q (q (w 0xfb4537891d04ae 0x2bc248ecd4907ce 0x39a45bb4af18212 0x540f0824f04ae) (w 0xec43c586cd0032 0x2bc428c8e930e82 0xcac48e830b1bbe 0x9e47578af0923b)) (q (w 0xd84150848c9cd3 0x64198801503ba 0x1d2c73486350d9a 0x772734c519089a) (w 0x353c3668019002a 0x12fc60e891c9d5f 0x1134236846f0786 0x300443d491d9002))))) (q (q (q (q (w 0x123401c82029d63 0x1bcc35f810b034a 0x3ace2e0819a8407 0x380a75ac2570c1d) (w 0x2ce434d4e038b4a 0x29bc2be85c90c62 0x139c1dc4eb7834e 0x24747564eb989ee)) (q (w 0x18d248ec29f000a 0x199448e4ebb84ee 0x9dc74a4ebd839a 0xca414e86349d2b) (w 0x3abc74a8b770caa 0x34ac3a08e930e96 0x11b4237853b0996 0x19947568005089a))) (q (q (w 0xa7c28685130a22 0xec214ecebd039a 0x11b423784cb1d5e 0x143414e81a714fa) (w 0x11347568ebd0a22 0x2bf214ec1cd053e 0x82c0c546558412 0x177c124860e94fb)) (q (w 0x193c75d4afd8c0e 0x1cec0d38e688c9f 0x39d43a08e931d5e 0x145c002844d1cfa) (w 0x192c0e6829f0a32 0x3a6436d4e6989ae 0x37343854e99821a 0x3aee17486671b9b)))) (q (q (q (w 0x5dc19442a18542 0x76c03582271d7b 0x1bbc399818b066e 0x1d1c3a582470df2) (w 0x18d417b8e9d1d76 0x75475e46678cce 0xcdc189839700d6 0x7dc39a86ed0e4a)) (q (w 0x15fc0d187110e1e 0x123436080c10cce 0x35241f383e307da 0x1417b82e91d26) (w 0xa7c60e846f03ea 0x11b426b8a4f142e 0x3a62333c1cd089a 0x7842468247049e))) (q (q (w 0xc00c80151d2e 0x11b426b846f1d26 0x7d414f8005183a 0x1cc2376c44d039a) (w 0x18d472e82e905ee 0x1be4382872f1c5e 0x192c73e8745132e 0x3a4c37686670a32)) (q (w 0xa7c60e846f000a 0x113423684d7142e 0xc243874667839a 0x2ddc19482f70ddb) (w 0x1d2c035864f02ee 0x80c3648d530dd6 0x147498a4f1d42 0x123408483ed14de)))))))) (q (q (q (q (q (q (q (w 0x11bc7348d4907ce 0x11b426b8a17183a 0x11340e6829f03ea 0x93c15041778cce) (w 0x540f081dd048e 0x123453781770032 0x39a46a483e707da 0x135c50b8c1d08de)) (q (w 0xa7c333844d08da 0x359c7584177839a 0x6740d38d5110ea 0x7d63a0878b1106) (w 0x7d42378e931d5d 0x22e429c84cb1a56 0x247428885130a1a 0x113414e81771d5a))) (q (q (w 0x160e68005053e 0x33120bbc27119f1 0x143f641f5811a 0x63c2db85688407) (w 0xa7e4888abc853b 0x1a72150c5731d29 0x193e31d827f11f6 0xc2333cb3119d1)) (q (w 0xadc66646eb812a 0xb0c10146ef8572 0x1cc62ba81b28e4b 0x247617282ef0e1d) (w 0x1232554c08d1551 0x34942464cf986ae 0x172434d4d2581fa 0x33e60858cf89aa7)))) (q (q (q (w 0x1e7248ac9150fa5 0x1fb2717c7d302f2 0xbbc47b4e5d857a 0x5fc3cb879a9cd3) (w 0x1fb2749c16102f6 0x39c43e74e958586 0x177c15082a49d2f 0x1c443038277060a)) (q (w 0x19e412682530b4a 0x39c43df897f11e2 0x12fc2268e970cae 0x34ac29d8539099a) (w 0x128c28887410f16 0x1474a88b90996 0x27743f842a18dde 0x128c6a483e70f72))) (q (q (w 0x25fe40088b909ae 0x398c74ac3c308dd 0x52473c89dd07ce 0xa8445c84a3089a) (w 0x27743dc4e798cca 0x1f4c26c8d4907ce 0x22e425187f11cf2 0xa8639282a112fe)) (q (w 0xa8226cc1911921 0x21a2150c7ef0dde 0x99c0ff497f99d6 0x38ac7394e7984c2) (w 0x11bc00c86c315e2 0x11340bb8271051e 0x39c43dc4e2b8dd2 0x3a5e0838e8c9ce3))))) (q (q (q (q (w 0x1fc2738ce710ff1 0x34ac26587451c56 0x22e425184cf0a22 0x1472e4e998542) (w 0x1fe47388e991d3b 0x128c74a8d489ce3 0x1d7c71587589d2b 0x11342518e951cce)) (q (w 0x3a5617982a09c57 0x1bec36381b50461 0x15e4193832305de 0xfbc1f6875504e6) (w 0x4c4147876907ce 0x640008e6309be 0x11bc73283c3002a 0x142268e950f72))) (q (q (w 0x14dc15088b90946 0x33ac3e441b59ce2 0xfbe17882a084e7 0x1a8c2a841b5836a) (w 0x12fc2858e95107a 0x22e473881b51d4e 0x399474e81b49ccb 0x1cc431a41b587de)) (q (w 0x22e474a8e2a87df 0xa840da8e710a6e 0xbec7398a108e63 0x23b423780190296) (w 0x6d40bb82710e62 0x22e4002844d0542 0xadc3df414b9006 0x303c745846e836b)))) (q (q (q (w 0x6d43de42a1889a 0xf8469541b5999a 0x5cc150c2a10a8a 0x22e44468489036a) (w 0x1f020dac14b089a 0x24641958381073e 0x12241a78545080e 0x22c1d242fb889a)) (q (w 0x246475587c10656 0x22e417d81750f32 0x122401e834f199a 0x6d450b888d089a) (w 0xa8423641b58296 0x223424481b502e6 0x1ee20dac14b089a 0x52c0da82a19a66))) (q (q (w 0x2884200852e836b 0x16ec45b42fb95ba 0x1cc600c8ea08a5f 0x3aaa715c8ed08de) (w 0x1a842974e65899a 0x39c616187ee8a5f 0x140da8e738fda 0x3a6626688009d2b)) (q (w 0x5d44e44e9d9172 0x151420383a29393 0x11bc1958489069e 0x2dbc3fe4ea7889a) (w 0x22e4756c4bf1d57 0xfa46cd4eaf9d3a 0xf429f83270c1a 0x2347534d9b88de)))))) (q (q (q (q (q (w 0x3a9c15e882e9d4f 0x223401e8e651b36 0x22e474a844d0912 0x3abc10181b5024e) (w 0x42471541b58296 0x223401e8e65036a 0x22e474a844d0912 0x193425541b58296)) (q (w 0x1bbe37787f08c9b 0x366e0a582a10fde 0x38ae35186a910f5 0x1c963f787251b35) (w 0x13242268d1108dd 0x6d60da87f88993 0x1cc62378731051d 0x366e29485231349))) (q (q (w 0x6740dd857b0ff5 0x244467982b50b92 0x1cc42e0863104de 0xd5467587fa9ccb) (w 0x1a8c45b8e651d2b 0xd3c07e8ccd1002 0x12fc24482f3007a 0x2234080844d08da)) (q (w 0x1c940da87b90fe2 0x6d60a582a10296 0xa862f082670c3d 0x80c30fc2bd0fe1) (w 0xbbc50841b5836a 0x6d408488ed0032 0x2234244803d08de 0x52c002844d0e4a)))) (q (q (q (w 0x173c306414b9006 0xc241268328836b 0x22de11381b28e4b 0xaa433f831107dd) (w 0xb8c0ff43ef854e 0x13241298cda9423 0xccc1b085db08d6 0x1c1c39e878d1cfa)) (q (w 0x1c0c382871b0d7e 0x9dc01f81b30dfa 0xa9c15585770456 0x1326226848d115a) (w 0x36c2732c33108dd 0xccc2374db18662 0x6cc37e871b0d7e 0x19441f485770456))) (q (q (w 0x237408486891ba6 0x122401e80050616 0xcce0a5888d089a 0x145c28980050991) (w 0x52c1858af10a32 0x132408387b88993 0x174c34244c98dde 0x80c16184c89cfb)) (q (w 0x29643288e628407 0xccc37744c986b6 0x2b32101c7ef0406 0x2ad2199cceb14ce) (w 0x10bc2a946ef9c66 0x3abe2e986089d4f 0xcda758c2f30405 0x5340984ebb8032))))) (q (q (q (q (w 0xec47468c0f002a 0x52c28c85170786 0x144c1e18e630f72 0x24640a585190a2e) (w 0x1fb445c8eb10c3e 0x9d46e64ebd800a 0xc3432886c105de 0xf0c2268e0d1596)) (q (w 0xd541988b43007a 0x22a42d98e9e9597 0x3afe19181309b9b 0xe141788e0d1596) (w 0x113424483c30296 0x2b2e1018ebd111a 0xf0c0808e871d7d 0x38343dc8ebf807a))) (q (q (w 0xd82760c5370786 0xbc47604ec39cce 0x113424482030296 0x24647588ebd111a) (w 0x6241474ec1857a 0x1be4762c2ef04ea 0x2b2c69586c11d8f 0x223401e8203000a)) (q (w 0x12240a58da70662 0x1a22360cebd089a 0x1d041778e3314d2 0x9ca565c35b0786) (w 0xd544bf84c11822 0x11342448da7069e 0x3832139c3c30662 0x25fe1e187c71d7e)))) (q (q (q (w 0x151475fc3230d11 0x36e4764c3e107d2 0x25fc2608acb9596 0xf41e18b4305e2) (w 0x3ac4446844d0912 0x3b0415e820304e6 0x1fc40a58ebd1232 0x25fe37f874484e7)) (q (w 0x13041e18b431595 0x9cc45c4acb807a 0xbcc360846e84e7 0x9cc2268e510406) (w 0x1cf43ae8ec28d83 0xbbc4098e330992 0x38343ea817b1cee 0x205c23783c305e2))) (q (q (w 0x3334101814b05e6 0x22342268489007a 0x202425f85371d7a 0x11b413980050d82) (w 0x8240c444c9889a 0x34aa666c28f0d83 0x369c1988d111d8e 0x246456584c1089a)) (q (w 0x3af444684890296 0x80c22684c9101e 0x1134236800504e6 0xa9c382875284e7) (w 0x1134243835507de 0xefc1c844c984e2 0x1b346d883b10ea7 0x13242468e650212))))))) (q (q (q (q (q (q (w 0x9cc2268177000a 0x52c28c85170406 0x18d42ba83608993 0xa9c381867f0e7a) (w 0x146424383ef0552 0xf0c00c897687df 0x1234084846f051e 0x145c28c84c907de)) (q (w 0x11340bb8271000a 0x1613982030296 0x1b0c385831119c5 0x2d0c00c82090d9a) (w 0x42423783c3051e 0x9c40028999111a 0x80c0a5844d02ee 0x16226846d04e6))) (q (q (w 0x1fba0a5ca670b0d 0x13343f04203856e 0x1e44244427389b6 0x10d419f83a087df) (w 0x13261e18e62886b 0x273a2bac69f1191 0x144c4464999831e 0x34462f285869597)) (q (w 0x29c2502c1751409 0x17040ff4a718b96 0x39461e8834c9c1b 0x158a732c1650255) (w 0x3ac62b28e7793f2 0x15942b1802d13f1 0x3af610f81fe93f3 0x28926e0c5a71b81)))) (q (q (q (w 0x41c5654ec1820e 0x183c1f286089d87 0x3b2e1a6897c9d8f 0x15a2766c5190911) (w 0x31aa767c5b5067a 0x12b42824ed18aba 0xda41dc4ed387ae 0x3abe1268eae9dab)) (q (w 0xdf276bc05b0259 0x3b661d283a907ea 0x1ee276dc5c90b15 0x9143064edd8592) (w 0x3b86642815e9dbf 0x3b8e26b84c711ed 0x3b960b8841f0a8d 0x3b9e2f385b70c45))) (q (q (w 0xa3a774c43b0aad 0x351a775c2710306 0x6bc4bc4d4786ba 0x3b6e1a78eda9ddb) (w 0x1e5a777c41f0c19 0x794378479782ea 0xb940c484c10282 0xc08480c505de)) (q (w 0x9c4398828f08da 0x7fa0f2c44d1342 0x11b2778c26504be 0x38ca779c46f0992) (w 0x1d7472d4ef58d92 0x132626484df0ba2 0x1bb272dc3f90771 0x17c09846ed860a))))) (q (q (q (q (w 0x3be621d83b89def 0xafc3f84efb885e 0x3bfe1858bf69dfb 0x3c060c1832b1921) (w 0x1f22731c4131cc5 0x18c46664f0397ee 0x3c1e08487309e0b 0x226a6eccdd90365)) (q (w 0xd3c246489b830e 0x100456e448d8b0a 0x2ed234bc6570d2e 0x5c44ec4add9a26) (w 0x344e0d388ae93b3 0xd3c784c19d14b5 0x3c36085848a9e17 0x1592787c1c30019))) (q (q (w 0x1592759c5611d66 0x1622788c3450332 0x395c3414f13809e 0x3c5656388089caf) (w 0x3c5e3fe859d0fd9 0x3c6640c859d10f9 0x3b4278dc5ef0b0d 0x3b4c4654f1d8322)) (q (w 0x20442ce88729da7 0x3c8611c8a6c9e3f 0x232a0a5c14b0b11 0x18a452c4f238b7e) (w 0x366621f8d989e4b 0x1aea750c2751d41 0x41408089191d16 0x1b0636088ec8d77)))) (q (q (q (w 0x3c0648c8f0111d9 0x3c6a150c5bb0541 0x261278dc1ff13e2 0x16ec0ff4985867a) (w 0x196c5bd867b1e4f 0x30ba794c6770c6e 0x12fc45c4c2f8bc6 0x5943f04f2b99ce)) (q (w 0x254c10885629e5b 0x3cae79587fe9e5f 0x3cc632c84ef0cf1 0x7fa799c19d1db5) (w 0x3cd631b865b16f6 0x9b2510c5f71441 0x3cde05e80b5046e 0x4c2207c40f0a89))) (q (q (w 0x247279cc06702de 0x196c7064f3b8d92 0x16fc28186729c1b 0x3cfe16087b89e7b) (w 0x3d0668e8e9b0aa1 0x254a7a1c30b1b79 0x3bd27a2c6730c6e 0x3bd612b83291666)) (q (w 0x3bd27a3c1051119 0x3d1c095810105de 0x1ff479f851302e6 0x3c347834ef58fe2) (w 0x113477a82711596 0x2bba77ac7ed0a26 0x3bd43fc4f078782 0x3cac2c086470d5a)))))) (q (q (q (q (q (w 0x5cc5a74ef58fde 0x3cfe0038adc9e1b 0x167c60585c91955 0x1746d84f478832) (w 0x3d2e0be80ba9e93 0x383633b8e0d0cf5 0x3aca510c6971441 0x3d3e0048f4d869a)) (q (w 0x26e27a8c5c10cf5 0x167c6c64f5380ba 0x1fea7abc2571eab 0x1fe42268b751e8e) (w 0xe4250fc6ad143e 0x287c3fe4b758826 0x93448e4a1f8c8e 0x3bd450f87ec9eb3))) (q (q (w 0x13ec7064a1f9e56 0x3cae2f78a6c9deb 0xf726fcc5cd1bf1 0xcf428184390132) (w 0x38c49143dd8b7e 0x3d6e25c81469247 0x35606a84bb08c9 0x3d76141899305c6)) (q (w 0x16227afc05d03bd 0x14ac6a64f6186ea 0x2da63518b689a9b 0x23aa693c6a91a4d) (w 0x1ac460d48eb8d5e 0x36663578d988d63 0x370a551c58f1545 0x6ac1114f638b2e)))) (q (q (q (w 0x85e13482168447 0x3492606c3e31819 0xe47434137826e 0x85e21982169a4b) (w 0x287a743c6ad0c8d 0x133c3e94f658576 0x3da616387b89ecf 0x1fe27b5c33d0771)) (q (w 0x41c5658f6d9d0e 0x16047b28f690fe2 0x1944bb4a1f943e 0x2b2e783860c92ef) (w 0x21ca7b2c2570ff9 0x11ba7b4c59f0b32 0x3bf450f4f6f932e 0x3bf476087f89dfb))) (q (q (w 0x3a1c50f82c90f72 0x19ec32d8f26943f 0x3ae45b74efd8cee 0x5bc03481309e4f) (w 0x3dce31d82b49ee3 0x1ffa7bac6370cf1 0x3a7c33c4a1f943e 0x3dde25f832b1d3f)) (q (w 0x176a7bcc20f0c11 0x164c0ed47878f0e 0x3df64f385de9ef7 0x158a7bfc187051d) (w 0x5cc3db4f818ce2 0x70452d4f8382da 0x69c1544f8586de 0x19c0b7812e9f0f))))) (q (q (q (q (w 0x4bc02b83a29f13 0x3d7479581fe9f17 0x30027c6c9110aba 0x17b45244f8f8476) (w 0x3ddc2364f918aba 0x3dde2d9844d1232 0x3e4e2c785971025 0x3e5640c859710ed)) (q (w 0x2ffe5638bff1e29 0x11342898ec91301 0x132c2608db89d93 0x1134245803d1172) (w 0x113428989811d92 0x374c79986889d93 0xee278ac5131302 0xe6c4f04c2f985e))) (q (q (w 0x170479883b893c3 0x127c6c6571f1a 0x287c7bb8f979e2e 0x3e6e1858f149f33) (w 0x24427cec36f0019 0xa863508d010542 0x26b673c89ad1e35 0x172415a83030d11)) (q (w 0x3f42c4858b0c7e 0x144c4c0848b069e 0x26045fd848a9f3f 0x200a5fdc5131f36) (w 0x78c3c94fa196de 0x16cc60186a11802 0x3e8e2b684888f27 0x139c27b8b690771)))) (q (q (q (w 0x4c4692898096d3 0x4ac2a181010996 0x144c22681731232 0x3e9e31b86769f4b) (w 0x796226817703c9 0x3e347d4c2410665 0xff40dd87d3056a 0x20b27c6cceb159a)) (q (w 0x9bc141828f1e36 0x60c2df84cf1f1a 0x3e7c648856108da 0x246450c832b01fa) (w 0x3ddc22684670906 0xd3c2ae89990376 0x1aea7c6cf9919d6 0xf0c3e48e8d02e6))) (q (q (w 0x1aee48c844d08da 0x1f2c4cb81731d15 0x33c435d858f110e 0x3ddc0028f8d0982) (w 0x2464226846d0786 0x1ff235dc7f9143e 0x163c3fd4e8b9eee 0x287c0028e8b1d1b)) (q (w 0x209c2c788249d17 0x1aec15e8f989f1b 0x21a42c7886a8d77 0xee4231800c9f57) (w 0x195c6188c7b0c86 0x166c4178ec9107e 0x23b4147883904de 0x64c0c1856b1eee)))))))))) (q (q (q (q (q (w 0x15842df8f991922 0x142ae89190656 0x1fe435d87ef143e 0x22240f28faa98f7) (w 0x1aec63d8cf11f1a 0x3e640e68a1f000a 0x3ea415a41e59eee 0x60c147826f11be)) (q (w 0x11b419584bf1922 0x2b347bb844d1232 0xd3c50c80fd0376 0x1fbc0f28f9919d6) (w 0x1cf41b046bb9d16 0x122450a803d1c66 0x13241d78517111a 0xa3c17788df107e))) (q (q (w 0xf0c648859b0306 0x11b41958839097e 0x113433289191e02 0x79429b8f77000a) (w 0x287c35d82f10ad6 0x1ccc37641e58fde 0xbbc1e18af1066e 0x23b423687310032)) (q (w 0x113413881771232 0x13262c787fc82ef 0x33c47c681771111 0x1aec7bb800503ca) (w 0x389426c4177943e 0x1aee7cc817703cb 0x31ee3e5808d1091 0x3a2e0bb82b71f31)))) (q (q (q (w 0x3a5c764c2c30f95 0x3c060bb8f771f32 0x3a5c7d5c2c30f91 0x3a2c4448f010b1e) (w 0x1435d8f9902ee 0x211a0bbca1f1eee 0x25b235dc8490b1e 0x25b64488683169a)) (q (w 0xca250fc275051d 0x4040954e8b9c66 0x3a2e1778e8a9e03 0x12227bbc1050255) (w 0x1cf43a08cfb094a 0x3a2e7ac8e8a99f7 0x3e6640a8e87101d 0x30227d6c037036d))) (q (q (w 0x158475986710056 0x3ebe1a0895f0c8e 0x3ebc7d8c1770fe9 0x3c2c4e24fb38aba) (w 0x1ff43f982571376 0x3ece7b68fb31aee 0x3ed60ff89611325 0x15127d9cfb30ffd)) (q (w 0x3ede0b984831402 0x19cc7a885bf1f69 0x3cac7c8869f1462 0x204c20c8fb70cae) (w 0x3e647d788091aee 0x3ecc40a880b100e 0x3d463dc855d02ee 0x3e6606f845d103d))))) (q (q (q (q (w 0xd2c514802b0901 0x3ed622989809f67 0x3d467a8864505a1 0xad27dbcd210a89) (w 0x17fc38b4fb984de 0x3d641944fbb8b4a 0x39f27dece331eb3 0xafc3ff4fbf861a)) (q (w 0x33740f84fc19ea2 0x3f0e2048c1099bb 0x34527e0cfc10fe1 0xc347344d158376) (w 0x18ac2298891169a 0x144c7cf8b431aea 0x1f844d387ea9cd3 0x3ca47e2c4bf0a02))) (q (q (w 0x2e7a7e3c2a105e2 0x20b479481730a26 0x3ec41508fc71046 0xc8c34288708543) (w 0x3dcc07e812b02e6 0x1dd42e48a670482 0x19dc7d386490b0e 0x19da5cfc1bb1f8a)) (q (w 0xbc45cf865716ce 0xa8615087ef1f62 0x6ec0b98e691005 0x25b25cfc6a10ff2) (w 0x35d47cf862b08a6 0x208c41681730a26 0x15ac2fe86a1173e 0x28c433c48238376)))) (q (q (w 0x17b40c181f1042a 0xa0c44e828f1e36 0x195c0dd826f0c7e 0x86410a81f092db) (w 0xad43e989111886 0x1fd432b81bb12da 0x4ac09880fd00ae 0x5dc3fc82f102e6)) (w 0x15740c98a2892db 0x1adc4b687ee973f 0x3f0415086451046 0x2a19ea2)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,66527433515093),(14,8117288054694513655941),(19,98967322140813),(105,100067639189659),(106,117661972979867),(114,689132662241525788),(155,7416473907280978042962),(165,9372026980363782176934),(167,62870636581021727692275848),(168,1121527164602957921),(169,66800826099900788803485832),(171,8301958157414907936913),(177,85764121763857),(187,16979255381),(218,4169432591649823129647),(242,1040431031067009109),(250,8892344063958235553945),(251,220455974060076),(257,12282306612),(259,4169459613797343174701),(265,1035950524204638342),(267,76473450353609064999690376),(273,468430989786751023),(276,30239925592079),(282,105015844151461),(313,1008892086827327573),(317,15089697890763104739346),(326,549493036112322597),(334,132504305901737),(335,9445881516150320717996),(336,5132021625728620680427371099504665),(367,7674552683927042113669),(368,1153061707239088283),(373,391858252256043027),(381,77380661434347724711051454),(397,17047216310),(399,905307647540011140),(409,9372026980360896495785),(472,224306412503116),(492,1040449724912951443),(494,1139523419156750481),(501,572019280922140745),(503,69520614136170277178589236),(504,968384434159108228),(505,120960574963781),(519,436900846203306001),(523,563003284902903825),(538,8301958181607116439685),(555,14757823148216879308818),(582,8781690634850322235414),(584,139644487065687),(612,131949516365927),(620,127006747828393),(655,12913288357382778961998),(663,1148557009375428781),(664,139653010940118),(666,140204713124045),(685,26106183779),(698,140204713124060),(704,16980582526),(712,508963389319012425),(732,9445881522748665798861),(738,436895898602676292),(757,9445818463005751771311),(783,11342651446),(806,4612109407376003186714),(807,77077913330979720920457388),(810,5963285945831363328468749383966726),(819,727940178971584252433408524311),(838,1157563659545469103),(843,1153061709319626942),(856,9187564039927510933664),(861,8855473093254163800136),(862,213856219611140),(863,216055242866692),(864,1315081331319046148),(865,218254266122244),(866,77380661434346625332805686),(867,213858904293420),(868,222652312633348),(869,3318039),(870,224851335888900),(871,7748447747163028619411),(872,21761550277852453192908804),(874,145689183371308),(875,3318025),(876,1040455772025577607),(878,3252503),(880,9371635122109512581172),(881,3350807),(882,2064437),(883,3318043),(884,3350811),(885,59243416400319521383055493),(886,222105577119788),(887,1819524076835553324),(889,3219749),(890,3252517),(892,3350821),(893,3186983),(895,3252519),(896,3285287),(898,3350823),(899,216057927548972),(900,68725986992210),(901,217707194990636),(902,14757656497436332810258),(903,222105241501740),(904,224854020571180),(907,9335115471763895337054),(908,213861052039244),(909,216060075294796),(910,220458121805900),(911,4575053767648745979932),(912,3350845),(914,62126098341920),(915,3350847),(916,4422080338314117699579800034803847),(918,3219781),(919,3252549),(920,25692699257127271913373702),(921,3318085),(923,3187015),(925,3252551),(926,3318087),(928,222657145061452),(929,26643054691),(930,217709342736460),(931,27381252195),(932,26374619235),(933,27112816739),(934,33853465129440271045066768),(936,3318097),(937,3837341644433029382212),(939,3219805),(942,3318109),(947,3318111),(948,6644211748),(950,3252585),(951,9335065928324669931654),(952,16912711733),(953,1085491219550249096),(954,1040455772025577641),(957,1153054011731747021),(959,3285357),(960,2990417),(963,12064675088394053337134),(964,1148541615004664012),(967,140202833862860),(968,8486403092793753395252),(969,1148557009375518889),(970,14647138180724011745284),(971,62128917037073),(983,131951059410985),(1039,1139527817807241364),(1040,9445818456959444811983),(1044,33854018585804027250196524),(1090,463922444504809545),(1091,463924093772251215),(1092,8855473083358559150134),(1093,69827377741886),(1094,51682885672982),(1095,563009333223923780),(1096,69825297276990),(1097,110511187443849),(1098,1148536116574019782),(1099,3837386676579804168214),(1100,463922444504735766),(1101,314454301432251563378183651334),(1102,130857387319462),(1103,47832447057945),(1104,572024230469492798),(1105,959382732328575145),(1106,1148550411231920335),(1107,1153061708313116883),(1108,1153060609606951132),(1109,1153060609002791125),(1110,572017629976780822),(1111,423386197419933718),(1112,959353042293014660),(1113,138003474981012),(1114,34088551882774),(1115,10847144917140509089798),(1116,6174728277),(1117,1013428127551529110),(1118,959382182841196677),(1119,126456656355462),(1120,1148557009912430812),(1121,9408978988359597080604),(1122,990909030104211609),(1123,192970331111500),(1124,140754603188444),(1125,140754603188460),(1126,17114833145),(1127,4464621033075656753200),(1128,8191322753158112985223),(1129,1040449724912705683),(1130,572017632124526614),(1131,120960709206164),(1132,1139527817807634633),(1133,1013428127148482695),(1134,69827176415287),(1135,140204712927452),(1136,9298240001319292731525),(1137,121510330744989),(1138,86321931657268),(1139,3172948079714691497988),(1140,959379434061930644),(1141,9335137992515777699993),(1142,3691421732),(1143,139104999932013),(1144,626473221911560921773664239648),(1145,140754468872412),(1146,8855126288044705611828),(1147,3320765255823988736044),(1148,98416291004548),(1149,1148550412171165868),(1150,117110136283270),(1151,572008835561603134),(1152,12818186272),(1153,84116263829544),(1154,815243901798891560),(1155,968386633316499591),(1156,127008760733831),(1157,1153060609002799309),(1158,1153060609002676381),(1159,959379434061930643),(1160,140200551833772),(1161,9297843613625530097688),(1162,88520954478620),(1163,140754468700269),(1164,5839167556),(1165,8301741982433502462088),(1166,27112415278),(1167,9335052421375286984858),(1168,9445872500154973159629),(1169,8117288054694513614981),(1170,139103053660317),(1171,46733808017444),(1172,123705863905296),(1173,109958746873937),(1174,9224371956933029240979),(1175,572010484828921878),(1176,118207768879236),(1177,84122774044758),(1178,1040445326731427912),(1179,119861063303365),(1180,120960574529669),(1181,572010484829126688),(1182,117112082866324),(1183,959350843269759108),(1184,117108257235078),(1185,7416311777694326096017),(1186,62126568054816),(1187,572019278774345760),(1188,114362699776009),(1189,110514072592393),(1190,124258908332187),(1191,124258841370820),(1192,8855455092055700259016),(1193,1062973768954380456),(1194,69822679744544),(1195,139102516822221),(1196,99516876472454),(1197,69822679760934),(1198,86321931657350),(1199,124259109773476),(1200,117112150016204),(1201,1017933926403367090),(1202,83023128215684),(1203,117111948648584),(1204,1144052860663316655),(1205,33854018585810625662386222),(1207,572010484828921881),(1208,69825297047590),(1209,4649007398023202455628),(1210,1153061709319880926),(1211,222852783929084819268595425286),(1212,2140029502323630850052),(1213,3320792278522472734724),(1214,1135039062660972740),(1215,162184005533772),(1216,572010484829143110),(1217,436900846605959197),(1218,139103389196489),(1219,139103389196452),(1220,1139534964633067667),(1221,139104999932077),(1222,34088551882790),(1223,14351814601070975533060),(1224,99516339626118),(1225,1126024165750956215),(1226,572010484829167686),(1227,3320765255824928448516),(1228,139103388934313),(1229,69827377856604),(1230,69822679785510),(1231,1139534965237235890),(1232,53332018872349),(1233,60151070112832410555760727),(1234,139104127500494),(1235,572010485164728345),(1236,50583239565348),(1237,508960090381426720),(1238,42540468476325277654113990845044048041),(1239,1153054011731607725),(1240,9664471073),(1241,140204578291884),(1242,508946892819054600),(1243,120960574963913),(1244,4169401049959085973512),(1245,4169401049959085973529),(1246,100061396803607),(1247,4685909891719534927897),(1248,30240126844950),(1249,508960090515644448),(1250,4169292949822187552793),(1251,83015275585544),(1252,62128917299217),(1253,130300517498972),(1254,13221199957),(1255,139103388934308),(1256,1144052860663316653),(1257,1017903684128571477),(1258,16711606324),(1259,4685981954810124247065),(1260,436871705521209361),(1261,391858252256043033),(1262,391859901523484697),(1263,391851654179504153),(1264,954878033323925636),(1265,1017933926738911410),(1266,76171182090802696644034728),(1267,201764276387884),(1268,10133700633),(1269,563017029335531597),(1270,4132561606655657492524),(1271,4132561614353581309996),(1272,1040433780048076967),(1273,105011884277870),(1274,68725986992196),(1275,108310284738645),(1276,1017930077441392789),(1277,131954817900625),(1278,4169432588350818664516),(1279,436899746758729745),(1280,9371909852130196578344),(1281,4058752127206357917734),(1282,53332488560657),(1283,68726725247061),(1284,8523296573793340145704),(1285,3837251568591855493145),(1286,995412079304810661),(1287,124258572673188),(1288,9224227818652189425818),(1289,53332018757661),(1290,69825297104947),(1291,68725987008597),(1292,47834460635158),(1293,900799097895395409),(1294,247715573369208839),(1295,3557064723),(1296,77380661434356521609183406),(1297,16711360566),(1298,6509764630),(1299,38387896282777701094899756),(1300,124259109470341),(1301,40134322102277),(1302,1017930624781140102),(1303,1126024165952250003),(1304,139103053717710),(1305,122060220833942),(1306,47833453846550),(1307,6715430092779323318406),(1308,108312969494662),(1309,7268832414440585576582),(1310,120960574726278),(1311,1040449724912943272),(1312,131947905556553),(1313,16711360564),(1314,1004420378071195782),(1315,1067415241476603952),(1316,1148554810150936802),(1317,141304358969440),(1318,118211795779732),(1319,68725315903517),(1320,3837251556495415623705),(1321,495453140528291910),(1322,4058752127208035762198),(1323,68725181661213),(1324,572024230469492830),(1325,15503769766),(1326,117657945956485),(1327,1013428127752904902),(1328,1040455223679312073),(1329,118210789040275),(1330,118209782145156),(1331,1144046262788087982),(1332,38387490413869084560539692),(1333,3837386689776091471910),(1334,130857387352239),(1335,4058752127206894788649),(1336,4686026999605779816518),(1337,69827377872990),(1338,9445818456959444705440),(1339,9445818456958974943392),(1340,1071983720074371111),(1341,1040455769877504071),(1342,1315111018065862660),(1343,127008760520775),(1344,1035937873579024425),(1345,140754468946161),(1346,959382182505652377),(1347,572025879736934494),(1348,968391031027835033),(1349,1153060607928934560),(1350,1067447680156934276),(1351,1148541614467629206),(1352,3837283095438514528273),(1353,9372026932528314458153),(1354,463918595878494230),(1355,68009493737162027396350088),(1356,4058752127208035786790),(1357,9445818463006959935664),(1358,109407715909714),(1359,1040445876621869191),(1360,1148541614467727510),(1361,4686017992406793510960),(1362,139104060407931),(1363,1080961229026295973),(1364,8892344063958369771673),(1365,6494006103054195196039),(1366,124258908258427),(1367,1139534415078768788),(1368,132506319429833),(1369,15973802182),(1370,69827377872958),(1371,1278077),(1372,2064540),(1373,138550680191030),(1374,9445881516150320775340),(1375,138553901416550),(1376,109961632784456),(1377,138551888150600),(1378,309519165997544756919897989124),(1379,1080973869852729385),(1380,138004548583588),(1381,2515298598551167526545801852878892),(1382,130857387352233),(1383,1148550411634270377),(1384,4462657519994195737160312458649670),(1385,9261305965378909757502),(1386,508960090381426713),(1387,3136320334185749331972),(1388,4169432588350818648072),(1389,31131979875570177766735876),(1390,591805162583386717836973244550),(1391,1076422440597127216),(1392,1787959290313760772),(1393,69825498669118),(1394,1837530776884428881),(1395,138003139313814),(1396,257510570782376071020819980296),(1397,1153061709117513823),(1398,3173083187703512612868),(1399,4575283472122610548780),(1400,47832917008403),(1401,34088551653395),(1402,10805764121),(1403,53332421550148),(1404,572010485097168925),(1405,572010485097603104),(1406,7423673909982550660257605707481129),(1407,1148540514956067020),(1408,65893320078454971950055564),(1409,391851654649405465),(1410,617050326775963684),(1411,3837386691973973729321),(1412,7674777890300112208007),(1413,1139527817807437981),(1414,68725181653069),(1415,1148536116574019785),(1416,69822679752751),(1417,9445881521099398504638),(1418,14831755346),(1419,508960090381459488),(1420,328785314934104086),(1421,563003285440167968),(1422,69827176046639),(1423,69825296998447),(1424,9150400304462475493524),(1425,167679415926828),(1426,33853243727977340482420752),(1427,1040453574143418569),(1428,1148557009375576286),(1429,1148557009375445182),(1430,3837386676580274069545),(1431,30239858483222),(1432,468430992672219143),(1433,22542136057861),(1434,3837386691975651647561),(1435,3837386691975785865248),(1436,105007051849766),(1437,9445881516150924902576),(1438,12396716470724299653136),(1439,1153060607123431581),(1440,69825297080375),(1441,8523595835),(1442,1071983720075550921),(1443,1148550411634532553),(1444,1153060609606778989),(1445,3837283095438648746009),(1446,572024229395554336),(1447,40134926139417),(1448,247720521641435143),(1449,50583239319571),(1450,631425591586668718407550746814),(1451,1040449725718405270),(1452,2029367050631890780169),(1453,8117535783463230546077),(1454,105011884277854),(1455,118207567093831),(1456,14610325770565971460142),(1457,572024229395554366),(1458,69826370846779),(1459,139103053717532),(1460,1148557009375469789),(1461,1148557009375445175),(1462,8154420226473410658320),(1463,140204713058524),(1464,855784546460942375),(1465,855784546460033047),(1466,4169432577355702386756),(1467,222105241526313),(1468,69822209974304),(1469,1085494518957400239),(1470,4648863265240792809516),(1471,1148548762098712766),(1472,968389382095954055),(1473,999917329072046230),(1474,38386863166017186210103340),(1475,68725584339012),(1476,1139540462862188716),(1477,139105066926284),(1478,116004651442244),(1479,131400163344478),(1480,122060219670551),(1481,132505782591689),(1482,140754468872379),(1483,1824027674583752780),(1484,1783495277937418316),(1485,8523287566048020906046),(1486,7674750867053080666247),(1487,127007888580741),(1488,9408965499558397796542),(1489,563003286044188704),(1490,999917328869679127),(1491,8523395679381877997718),(1492,9297978721614351212598),(1493,117110136283164),(1494,981902929958609095),(1495,968391031363379333),(1496,1040453574143320214),(1497,968388282584014983),(1498,8523413684433464918150),(1499,114362699792517),(1500,959382182505652371),(1501,3837386668332997222436),(1502,77380661420845722727334094),(1503,77380661434356521609445582),(1504,1144052860663341242),(1505,999917328266616967),(1506,1040453574142902404),(1507,8117490718327281189009),(1508,14631403599),(1509,17114800369),(1510,1144046262788169902),(1511,3837359659931050475552),(1512,549493036985049138),(1513,12027664488512367419431),(1514,33853944681730844303654916),(1515,56628540227631),(1516,2089231806845254059076751080964100),(1517,468430992672694351),(1518,7674638256168252850309),(1519,140202431144134),(1520,1076486768202145926),(1521,123709890928846),(1522,436900845800652817),(1523,727939573918184966781059522583),(1524,53332622876701),(1525,9445746397715132653728),(1526,1139534415078654100),(1527,1153054009718317232),(1528,999917328870596761),(1529,69521167673658758919274630),(1530,10201341985),(1531,572019281996005438),(1532,1035937876733272169),(1533,571966685123678660028514058244),(1534,132506319233197),(1535,1080973873006977129),(1536,140203907670182),(1537,15839584420),(1538,15839584452),(1539,118211795796118),(1540,120960574890132),(1541,136905171460193),(1542,572019280922157135),(1543,1842020078028251140),(1544,232759931426677612220204130308),(1545,120960709206212),(1546,1035925232349929606),(1547,968391031162069127),(1548,563003285842878496),(1549,9445818456959444656288),(1550,6376087637),(1551,137454457340082),(1552,120960574963845),(1553,436899746758762521),(1554,53328260309014),(1555,9445818456959444811977),(1556,990909029500035205),(1557,77077913344508114605703313),(1558,76473450434700800018350225),(1559,8892371099301371805897),(1560,1148544913740783817),(1561,9445881521099398504670),(1562,8117490718327281188997),(1563,8302025743298712903840),(1564,9445881514501254799550),(1565,9445881516150522241214),(1566,936859236700463237),(1567,1017921280006226052),(1568,1040449724913057928),(1569,1139548160517644445),(1570,140204712927389),(1571,127007888842916),(1572,129756667912356),(1573,139104999932109),(1574,118211594543254),(1575,117112082899092),(1576,1148544913002610895),(1577,34087612186641),(1578,69827377741879),(1579,17114800353),(1580,549493036112338997),(1581,572024230469492791),(1582,1013427027905642644),(1583,122060220809351),(1584,1013428127551135879),(1585,122060220833927),(1586,76775645023140106882039943),(1587,16712081633),(1588,9187519004481194483847),(1589,139104396001444),(1590,328780366661992465),(1591,129757540425929),(1592,572025878663061559),(1593,1139528917520589001),(1594,1139528917520195737),(1595,1085481323140251784),(1596,1040442027995627655),(1597,8855198339041673674776),(1598,1153060607929000084),(1599,138003609215111),(1600,1013427027636887700),(1601,8302034753246612496544),(1602,138554573168781),(1603,572025879736934462),(1604,990909029500231833),(1605,9445881507354093740240),(1606,120960574455955),(1607,117111478493331),(1608,15503753380),(1609,1139534415481462938),(1610,720660062951104521),(1611,9408852908469007302810),(1612,999917328870293636),(1613,117111948648646),(1614,1153060607123661005),(1615,7674750867053080682629),(1616,69822679760918),(1617,69822679785494),(1618,572004985123282969),(1619,508967238012313617),(1620,122060489285767),(1621,508967238012370985),(1622,17114833137),(1623,9445881516149314232496),(1624,129757875970249),(1625,1085485721992159433),(1626,64987400661665223802036359),(1627,9445881516149381390512),(1628,69521425950599287018160262),(1629,990910129817165977),(1630,120960709206217),(1631,122060489285782),(1632,15839420612),(1633,950367285595668612),(1634,1085491218744901768),(1635,1067415241073754160),(1636,76473782453516197484429360),(1637,139104395993308),(1638,1315080231606091780),(1639,1139534415078768836),(1640,1148557009039925461),(1641,1144037465621381325),(1642,1013430876397371487),(1643,139105000063069),(1644,30829748465705265861550086),(1645,307043285734533586578026397724),(1646,628946084324621559075515433096),(1647,8818579612809165349060),(1648,1837528577726980174),(1649,15053115172981817532478),(1650,38386715538020300621275180),(1651,139104932995292),(1652,727940178971584252433408524294),(1653,127006882062505),(1654,1639370192847282213),(1655,123709689569481),(1656,1080990362527146057),(1657,9445881522748464226476),(1658,127008023060646),(1659,8855405520568055570473),(1660,391858252457369607),(1661,67294236325151776657194310137004228614),(1662,139103388999853),(1663,118211795820692),(1664,1148557009375518910),(1665,468412297619251205),(1666,9335178463333262827537),(1667,130857387614409),(1668,4021858626415561875526),(1669,1153061705090981983),(1670,77077802650529023699435670),(1671,15944596463624),(1672,1085494518957334694),(1673,3800452665381587591190),(1674,69823804974946435258982534),(1675,990909030104375444),(1676,508960089911697440),(1677,7416352313939464470676),(1678,1153045214430617760),(1679,105181121517887267174752284),(1680,4685909891720273322016),(1681,114905475432480),(1682,342312608973602825),(1683,9408924968811555397777),(1684,1139534415213011092),(1685,1837521980522930254),(1686,139104395993245),(1687,3837386660635610390535),(1688,1148557009174143198),(1689,423386199433338905),(1690,40134926082070),(1691,463918595274121235),(1692,34088820334630),(1693,3959873574),(1694,4058752127208774099017),(1695,47832447000584),(1696,1148557008368713906),(1697,6644531285),(1698,10846928735012546469897),(1699,31133160660864922755940356),(1700,4649011904371877331020),(1701,990909030104211590),(1702,1148538315932745878),(1703,47832447107091),(1704,13503584176538181550119),(1705,1153061707239112815),(1706,1747425245675167748),(1707,139652338819167),(1708,9482775003198496850098),(1709,85771571437601),(1710,1148557009912447198),(1711,37783101318056913930887174),(1712,9408852905719624155286),(1713,77380144799411770892746909),(1714,508963937866604583),(1715,307043285955930541509908742220),(1716,84023517582450822507331602),(1717,122060220457095),(1718,122060220211335),(1719,69826371084375),(1720,38386900045993434027507756),(1721,123709689569425),(1722,53332622811168),(1723,16980582641),(1724,83019436843090),(1725,30829305680793252013326340),(1726,191870819483724),(1727,307037240588872628475169177628),(1728,7896165820435117293640),(1729,8117549279416625111173),(1730,1085498366040055973),(1731,21762140573662811898560516),(1732,17531416839961858464342022),(1733,140203907670214),(1734,4169459613798484222000),(1735,572017632325853246),(1736,3837314620635906121735),(1737,3837359664329499680836),(1738,4058752127205888040982),(1739,122060220588179),(1740,1139543211977023664),(1741,1148557009107034335),(1742,905316443633033350),(1743,8191322730618124664967),(1744,999917329071923353),(1745,67103316016415098771914884),(1746,4686022496006420889679),(1747,572004986935435337),(1748,1040455773166289031),(1749,1783478785128718412),(1750,13503521126143398363185),(1751,9408965508355497320620),(1752,27203967239142594794635270),(1753,990909029500002437),(1754,391847256133115929),(1755,130857387704455),(1756,30830929165428868883472390),(1757,459421593857802316),(1758,463904850171043881),(1759,436899746758762513),(1760,37783101318059662709833774),(1761,3837386668332997222408),(1762,130857387212871),(1763,3837138962656239230993),(1764,4827785482278566801817606686490711),(1765,391843405828792327),(1766,1153060609002799300),(1767,28715308994614063085436932),(1768,77379554490085665703985309),(1769,572008833883758630),(1770,1139534415213011140),(1771,1139534415213011077),(1772,30829748429673169972142086),(1773,121501739794500),(1774,27203708975712865310138412),(1775,4685941425714160394281),(1776,27447959598),(1777,4685936917166730846270),(1778,936859236700463249),(1779,53330475089945),(1780,4685941425713019543593),(1781,141304359002224),(1782,161082346160172),(1783,68726725238869),(1784,1004372540053184550),(1785,463904850170945558),(1786,3837251556495415607321),(1787,1035941177416278183),(1788,34156250045217882449068076),(1789,69826371108919),(1790,572025879736934455),(1791,14160724053),(1792,14647043587536429703177),(1793,124257968168997),(1794,17531453733450004876681220),(1795,30238717452307),(1796,572024229798355023),(1797,3099395315889243996164),(1798,140754468700334),(1799,572019281391763503),(1800,8523726907),(1801,31434395815932269334568977),(1802,6815127335798129937043953392230409),(1803,8302034753246343725201),(1804,143617668984422448746939432964),(1805,68726725271643),(1806,15053106176229332729888),(1807,1639378441399312428),(1808,3320765255823988760622),(1809,508967238012370989),(1810,13221158997),(1811,1819516375757365292),(1812,436895898468458528),(1813,1157565307067269232),(1814,30829748429675369062522886),(1815,88520953921552),(1816,4612235519711716900941),(1817,222109872152620),(1818,38387564232378275183771710),(1819,563017029469773901),(1820,572019281995743291),(1821,1639378441399410732),(1822,91813382119446),(1823,554003234286264358),(1824,4685981958661636603942),(1825,31435871762645741338026025),(1826,14647106637931078631428),(1827,468430991934283783),(1828,468430992672546863),(1829,50583239729157),(1830,508963937866612781),(1831,53330475032593),(1832,995412079304810628),(1833,508963938873499696),(1834,1819524071667531805),(1835,9445872497399817945182),(1836,1148557008301703358),(1837,131406270963916),(1838,12282175528),(1839,441403896880578610),(1840,572025877991931983),(1841,2515298594319336799028898450448412),(1842,1946361878),(1843,12839492374438441771036),(1845,727940178934492589958258294790),(1846,1013431426824650909),(1847,123709890871453),(1848,11342651444),(1849,10268082216),(1850,1783494178157273166),(1851,8338883194402104443012),(1852,132503634845865),(1853,1319596477093814276),(1854,572024230469156911),(1855,69827176546359),(1856,9335047906772287815708),(1857,139104395755684),(1858,468400752545832968),(1859,16980582625),(1860,1085491218744918212),(1861,1819524076029780000),(1862,126451958292585),(1863,4685936904520669257750),(1864,508966138500743185),(1865,8301759996829528211484),(1866,7305734904835362857031),(1867,47834460512281),(1868,138544975421525),(1869,1148541615004565708),(1870,138544975372373),(1871,139104060408004),(1872,25692699257127271980384260),(1873,123709890199580),(1874,30240126869509),(1875,77380144799411771899764896),(1876,68726725247027),(1877,140204712886384),(1878,140204712001629),(1879,572019282331631663),(1880,1017930077441392772),(1881,9335070422577039343748),(1882,508966138500743209),(1883,633902377325937933076073472041),(1884,139103322218702),(1885,1459208065542299685),(1886,12483657775),(1887,69826371108897),(1888,53332152868889),(1889,4685909891720541560857),(1890,1315080230934831108),(1891,508966138500735024),(1892,1080963427713548312),(1893,76171182090807096301387908),(1894,572004986935435334),(1895,132504910110884),(1896,139104396042404),(1897,633902378470176563582182523036),(1898,981896882443313287),(1899,40133852315655),(1900,8486466154740724072582),(1901,127004733988935),(1902,16711491608),(1903,797199263834374224),(1904,76171182140351087295832212),(1905,37782363340203724858834988),(1906,508960090381033489),(1907,77380661380295732351074477),(1908,9445818456959310471328),(1909,11073413173),(1910,255033179546521786635035754500),(1911,4169459613798484017169),(1912,102266461036689),(1913,37480242588286357860892700),(1914,1153060607928680605),(1915,17593863905285),(1916,1085491219885859022),(1917,132506252427473),(1918,1153060609002799278),(1919,572019281996005431),(1920,47830903496723),(1921,69518843010058866641059864),(1922,1315105520574857220),(1923,4575283472122811891756),(1924,15503769639),(1925,15502729255),(1926,53331213230105),(1927,1040432130444902532),(1928,124258304303237),(1929,1040455772025315463),(1930,69820151992636555179573303),(1931,131952670613609),(1932,9372026945722454581353),(1933,9408879933363091505321),(1934,1139543212379513001),(1935,8855473075661977755750),(1936,127005875380399),(1937,140754603188429),(1938,572019281996046430),(1939,1148557009375469774),(1941,140203236188335),(1942,1008892084880678937),(1943,1062973768954421416),(1944,139104060399773),(1945,127001042673703),(1946,9335183037310157906092),(1947,594274089346039146732810502280),(1948,2751668241),(1949,238716070226083844),(1950,1153060609606656157),(1951,591805162583386717836973244549),(1952,9445881507354093650080),(1953,572013781216305193),(1954,77380587570808034633810088),(1955,9187518942350196416553),(1956,222854899623056136559195734025),(1957,68009751991577410062631048),(1958,626465972009548977187404972164),(1959,626465972009548977187404972179),(1960,76473081297127651217694774),(1961,4169401049959085973511),(1962,4169459609948582707241),(1963,508967237542551593),(1964,1819516376025833504),(1965,122608030015634),(1966,75566202618122521378513079),(1967,3837251556495415623687),(1968,1040455772629418119),(1969,4464575966839121977352),(1970,16106528809),(1971,85768417288277),(1972,1080990361453142057),(1973,119860593500357),(1974,16980582496),(1975,27203967257159742553391108),(1976,4899151889),(1977,1130507972356915350),(1978,139104060465372),(1979,47830903496711),(1980,508967238012108845),(1981,4169428057811008667684),(1982,38085258954455229361668140),(1983,29140413915141),(1984,1157564207623544996),(1985,85772108308513),(1986,127007083323527),(1987,463901001544704022),(1988,22541666271249),(1989,62871559102898828831039510),(1990,8855473082259047522356),(1991,1148550411634335919),(1992,140204444541135),(1993,1080956277666685031),(1994,9371981909726180876393),(1995,1080956277666537557),(1996,139102516387987),(1997,8522967772538641989687),(1998,1040442028197036164),(1999,69822218338743176177311826),(2000,139104395952254),(2001,4095650118955552137298),(2002,572010484829167641),(2003,140754468757724),(2004,76775645059171650532466857),(2005,1035927431439761432),(2006,10847144912193109417993),(2007,76473745587104629921317032),(2009,124259579633797),(2010,572010485097619526),(2011,4685909895568966672416),(2012,855784545655636019),(2013,76472675230037009901535313),(2014,14905541230835957858336),(2015,69827176570927),(2017,1967626491485638722245902460985348),(2018,628950012780200562587410333721)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2608124,get4 s2608124 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2608124 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17242c5889d1345 0x18ac44886830606 0x1f72411c5131f3e 0xc724b6c4f309f6) (w 0x196c7b985870482 0x25b40dd86771f4e 0x60c1fe8cdc863b 0x18fc44e828f0eea)) (q (w 0xf224d1c1bb04de 0x44301860109ba 0x1a146b88517002a 0x18b450a875d0d92) (w 0x200c1478fbd049a 0x9140f881830ffa 0x268c15a83030652 0xbbc172831d0d5e))) (q (q (w 0x3f4080810500ae 0x5dc332812b0262 0x460dd82f10a6e 0xd3c247850b0aa1) (w 0xc747d380fd0eea 0xc76178817712da 0x268c4848d9d1a29 0x2b322a8c63f050a)) (q (w 0x53c3b746019f52 0xde41218f210882 0x2b3419983fd00a2 0x3f4096805719d6) (w 0x1f4c3ce8601056a 0xc7435785510fea 0x120c008816102de 0x237c0bb81bb05e2)))) (q (q (q (w 0x1fbc0bb82f112da 0xca2008c2a11ea2 0xc0c17382f51c4e 0x399407e8165056a) (w 0xb9c17a870e829f 0xc7613a80c48543 0x144c745840d19f5 0x1ee400887f08667)) (q (w 0x15461938cc88023 0x22b42e48dc51605 0x18060838e3d020e 0x372c10482d31c59) (w 0x36d41548d3f044e 0x180e083827111da 0x26fc4578f3311a9 0x23b45ac86028edf))) (q (q (w 0x34fc3f7810704e2 0x1dba008c0110ad6 0x1ee23b7c513020e 0x224478a40118022) (w 0x2f9c4ce47758a26 0x19436148af9946 0x268e2cd860692db 0x16242c383fd0771)) (q (w 0x196423f89f1068e 0x26fe2ae86390cb6 0x18ec3248b8f1b91 0x2d663248b5d0c6e) (w 0x30b25aec7af0fd9 0x6fc7064b8f82fa 0x1e541f48b60985b 0x22423cac48f11aa))))) (q (q (q (q (w 0x1e5446a848b045e 0x3326185877496c3 0x3952636c16f18d9 0x8bc5234cdd84ae) (w 0x34fe49683b8948f 0x2d26dac63d1309 0x22ba6e2c0290046 0x2602457c70b0dfe)) (q (w 0x2244344819d1db6 0x3726185851312b6 0x372e188819f1319 0x155c2d284071d69) (w 0xbc43e946738ce6 0x1fb2713c0e71c1b 0x389c0084e3d84ae 0x24dc200854e9cab))) (q (q (w 0x11c1cc858d080e 0x45c0e1813d00ae 0x57a734c4810656 0x39a40064f158052) (w 0x18f41bf8f2997fe 0x1f4c0bd8f15057a 0x120423d845d08b6 0x167c7344f3389e6)) (q (w 0x18f4799800d102a 0x1f4c0bd8f15057a 0x120423d845d08b6 0x3ca443c481589e6) (w 0x5ec15e8f15102a 0x18f4240837f0fa6 0x13cc23d845b08ba 0x95c12d879e902b)))) (q (q (q (w 0x1fe417888148f3f 0xee240ace550022 0x70c2c680550806 0x3403d836f0676) (w 0x24240064e698fb6 0x2fb4734817b027a 0x2abc22d845d0c7a 0x8c48d87da9cd3)) (q (w 0x2fb42798e691b66 0x346d987f29237 0x1174279891b022e 0x39540088815155e) (w 0x1562018054822f 0x45e3fc82f1022d 0x1561ba80550b19 0x245208bc1170fdd))) (q (q (w 0x15449b481585e2 0xd2c00681bd00f2 0x116c22e863d17da 0xb3472a8011155e) (w 0x49202ac7ef022e 0x389c557845d0906 0xf2c72d40798022 0x142c40a854e824b)) (q (w 0x13c2c681250916 0x18f422d807900a2 0x389c5578bed0896 0x3f400884f3022e) (w 0x1563fc87ef00aa 0x155c68e88ab1df1 0x332a03cc6af09e6 0x5ec706411789e6)))))) (q (q (q (q (q (w 0x1fe4008805500f2 0x2d6202acf6d0fde 0x1f4c2808677185a 0x332441c40798a26) (w 0xd04660893c9237 0x116c23c4b598b66 0x22ac17d4c2d89d6 0x22ae1388f8685f7)) (q (w 0x2dba660c62f0911 0x116c3214e278a02 0x396e17887d89cab 0x24da541c6371505) (w 0x37364548dcd0cb2 0x30ca734c63908f1 0x17ac0ff4f158a46 0x18dc32d89991cf2))) (q (q (w 0x13cc4548dcd0b66 0x22a60d389de8bd7 0x277e0d3835513bd 0x17c40e083750b19) (w 0x1aee67886ba8b1b 0x2c0c52a83031aa5 0x31c07b4d53820e 0x3ca628087e09b9b)) (q (w 0x3da44248593108d 0x3d4627988de9e67 0x123a7b4c107025d 0x354e0838d530a16) (w 0x22427b9c9af1221 0x29ac44c88850546 0x29ae26985468547 0x91c1944f878822)))) (q (q (q (w 0x3ea615083091f3f 0x11ec09e845d063d 0x2c9402f86cc9f63 0x4c47808f770762) (w 0x144c2a28d7515f2 0x3dde6d98fb09e03 0x2c947278e490541 0x1e1c1b04fb18e82)) (q (w 0x26042bb822b07d2 0x22443448a15054a 0x144c497830b0216 0x1e1e17a88f686c3) (w 0x15146ba8af91a42 0x3e7a690c5131686 0x5b43e94f9f861a 0x16cc46588029f7b))) (q (q (w 0x144c7de85429f83 0x23cc28084bf1f82 0x98c0ff4fc18ff2 0x3eb67d681da84c7) (w 0x5ae3db816b0f31 0x18223ccca9d0741 0x2bbc47b8a9d845e 0x337457c87409f8f)) (q (w 0x1c0c32a4cdd9aea 0xf41998cfb0e3e 0x19567e087fc8667 0x35e25a4c6491691) (w 0x18ac4424cfb8896 0x39a433b4d7994b2 0x3b5676a83a09cd3 0x172c5518e1f0c19))))) (q (q (q (q (w 0x182468585429c3f 0x232c33b85a5097e 0xca418188030cae 0x195c40148cb84ae) (w 0x232c0b68b670cee 0x28c2465c6550fda 0x3c7c33b855d1862 0x3c647c98bff0cae)) (q (w 0x1222465cfc11196 0x2a8c229848b0666 0x10347dd8cdd1afe 0x35d42a2830b097e) (w 0x3e7c4e183290a86 0x2d0c12b81770cca 0x1fea199c5130b3a 0x172c46e87f100f2))) (q (q (w 0x144c33b8e570c92 0x5b45b3833302da 0x195446587ed0666 0x2d2455140798ff2) (w 0x16947a2433394b2 0x2c7c6f346559546 0x20645008d21061a 0x232e0b684830d42)) (q (w 0x379c1508a470cf1 0x29ae20a8a6a948f 0x1b244428ef71679 0xbbc48e8a270ea2) (w 0x2b8c186865102e6 0x2cf6229848b0202 0x3dda5a4cd7d09c1 0x4aa66ec47b19f6)))) (q (q (q (w 0xec467dcb33181e 0x3e7c57c8b849a17 0x5b42898fb705ea 0xc1c18687869a43) (w 0x151459282550652 0x1e1e0b9851315f2 0x2cf46bec5131f6d 0x114c245810502e6)) (q (w 0x5b46ba4e578a26 0x36cc7594ef78a26 0x1882644c3411912 0x157479787170b92) (w 0x8bc2ed47178b66 0x18ac4488eb38d06 0x112c03d87989e33 0x36e23ccc479001a))) (q (q (w 0x36e6244848b007a 0x26e41c880650671 0x7cc57749b98832 0x26e41aa8afd0bbe) (w 0x1c6438d872b0f0a 0x15124dcc4191ace 0x2c141d14a419482 0x2bf61a08c470306)) (q (w 0x3222582c0e70901 0xd042ae85610ce2 0x1fba644cbff1e3e 0x60c2b44f2f81da) (w 0x183c0f0832b0b4a 0x2a4612c806b1522 0x3d163a0878b1e31 0x1941aa84850f29))))))) (q (q (q (q (q (q (w 0x1a0c117839915a2 0x11fc19588910c56 0xfcc1ca47958896 0xfce44283550896) (w 0xee266ec0e719b9 0x30b47bbc439085a 0xd042808b049f77 0x159a7e0c84d0fd6)) (q (w 0x68c2ee4fc98c7a 0x3f360c18c029f97 0x123a755c9c31d55 0x22141aa862f0cce) (w 0x1fb469088029f9f 0x1ff2755cf871d56 0x19945b787ed1372 0x14442898f8702ee))) (q (q (w 0x3aac6ab8eab0a1a 0x37ac6ab49b98906 0x12fc2a385430832 0x14dc03c84831372) (w 0x143426285429373 0x2a765778a9c898b 0xca417a82e70e22 0x151412b8ae5081a)) (q (w 0x1a844264eab9aea 0x35d475588491a42 0x1fca7e8c4c50cca 0xc7c1d049b99372) (w 0x101c6d987989fa7 0xd042a18545097e 0x37ac03c4799991e 0xbc43704deb8a6e)))) (q (q (q (w 0xa827eac6b716b2 0x1d0419482f5153a 0x29ac54ec7ed04ae 0x144c2888fd51bd6) (w 0x199426289b90f32 0x14dc03c864502ee 0x237448287169373 0x3a12408c8191022)) (q (w 0x20444018a27049e 0x129c24488850712 0x19942048d7f08a6 0x191435b89b902ee) (w 0x12fc6ba853700f2 0x20462a284070a86 0x15dc2b8828d03b5 0x207438b88470642))) (q (q (w 0x2b8c6b782b90912 0x35fc4178453094e 0x20247e08d7d06c2 0x35d425f84071022) (w 0x5dc33285430a8a 0x19146f586b71372 0x37ac6ab853700f2 0x270c3f9428d8906)) (q (w 0x1fb2408c28d0e2f 0x151c5a483c71d6a 0x1fcc0bb86650832 0xa3440885110a1a) (w 0x39c3e9428d9372 0x2d9c1a084811023 0x3042146c9b9051a 0x204c3e584091666))))) (q (q (q (q (w 0x232c3dd49059092 0x2ccc7e18fd09373 0x1a844dc8d210fa2 0x35d42a284c5120a) (w 0x21dc59b8fb0920b 0x158469085590aba 0x1ff435085b31372 0x35d4482837f0682)) (q (w 0xa3429b80790a8a 0x303c0974905898a 0x3e1c0368b330762 0x26e442687d11a43) (w 0x144428984c50d42 0x204c69087ca9bd7 0x14442628deb1092 0x342e2888d0a9a43))) (q (q (w 0x37ae1a784871f15 0x37ac2bc8fcb0af9 0x151c2038cfb0f1a 0x157443b8d0b09a6) (w 0x26e43e885610ab2 0x144c26286a10b66 0xd043fe8d210a22 0x14dc03c89051a42)) (q (w 0x93415044d3851a 0x13143dd8741148e 0x10342a184bf14d6 0x13143328eab0a8a) (w 0x24142888a9c920b 0x17f453586b70cae 0x191433284c509a6 0x134e146853700f2)))) (q (q (q (w 0x39aa482c1c30b15 0x303c0c18b3700c2 0x3a0c3178105020e 0x2134244848f0682) (w 0x10241f086fb0fa2 0x2d243aa875f1f6e 0x15140bb86651a3e 0x2414006475f9aea)) (q (w 0x24e43e485c90f7e 0x22146b788dd1f32 0x114c3e087d10f6e 0x2c2c31c8c42920b) (w 0x213472b881d1373 0x15144828f0d0fb6 0xd3c25385b3097e 0x150c3af84530912))) (q (q (w 0x1d7c1a08e9e8ebf 0x150c25f86a10b66 0x14dc03c87ed0ffa 0x1c23afc4d3051a) (w 0x76c00982090daa 0x2bf43e4857703be 0x6a038c34f0f82 0xcd4106820900c2)) (q (w 0x1c8c39687070d7e 0x1c408081070626 0x169401e8609045e 0x114c33c848b0912) (w 0x95c1948d7f05a6 0x1adc33e86570fda 0x17f44e1841f081a 0x35d425f84070ebe)))))) (q (q (q (q (q (w 0x5dc33285430a8a 0xa3429b80790c8a 0x2d3c426401b89a6 0x310a038c5130fa2) (w 0x8361a085610c6e 0x1a842d987eb00e2 0x3542038c7fd0a26 0xc4c0ed8609034e)) (q (w 0x82410787270f16 0x3f1c572874103e6 0x195c478841505a6 0x17f412b86b70652) (w 0x144428687ed00e2 0xa34269801b0a26 0x14dc03c86450cca 0x115402e86bc8037))) (q (q (w 0x1d542448397002a 0x2d2427083511b26 0x2fc787882280e3 0x15845fd87d90696) (w 0x2d842ae84851f36 0xa361aa87eb0fc6 0x39c35087951005 0x28e40e188228627)) (q (w 0x3e6c2b080bf0fe2 0x1fec2ae8c0317f6 0x19414683131006 0xf0c1c8839906aa) (w 0x5dc332854100e2 0x1fb400d817302da 0x14dc03c86a10b66 0x1f8c7e681e080e3)))) (q (q (q (w 0x432146c3550712 0x115478c88dd1662 0x1224247862b0c5e 0x1fac5a18b77051a) (w 0x300c3fd410d8f16 0x2d0c5bb81e10306 0x16cc1aa83891006 0x36444b68394851b)) (q (w 0x112c22a847f0656 0x434073828d0912 0x1d0438e87450dbe 0x5b403884090822) (w 0x16cc3f6801b02e6 0x1c629b80790d42 0x300c41b82b90f21 0x1c140db81db0306))) (q (q (w 0xc942ed82ef0f1a 0x1a0c46e8a27061a 0x22141d785b30d0e 0x114c244848b007a) (w 0x1c440181b78ca2 0x1e435087ed0036 0x1b7c08640718a6e 0x10440db87410e3a)) (q (w 0x28c42a087eb07be 0x5b403884bf0a02 0x16cc3f6801b02e6 0x1fcc29b80790d42) (w 0x1ec10b83b880e3 0x340cd879b11b2 0x3b407580e70c7a 0x3a0c5ac8c2d0ac2))))) (q (q (q (q (w 0x16cc0388341191e 0x1ff400d817502da 0x150425f855080e3 0x30243f9410d8832) (w 0x5b43e981b781ce 0x17f435b8657021a 0x1c429b80790c8a 0x6c0b68b670036)) (q (w 0x355a038c01b17ea 0x1a72086c4830d42 0x1ff210bc5c90606 0x1f4c280828d8aa2) (w 0x14f408686b70cae 0x191400d816d00e2 0x20ba00dc53700f2 0xbc41b0881d0572))) (q (q (w 0x1e643ed85a1109a 0x14dc03c86a10bfa 0x1c600d87ed0b42 0x5b43f18cb10fb5) (w 0x1fb42cb85a100e2 0x1fca038c5b30036 0xc4e3f6810d8b42 0x1c428080e71812)) (q (w 0x3e4c64440718036 0x6c29b807900e2 0x1eec46587d480e3 0xcd629b807900e2) (w 0xe2677b8d7d0f0d 0xebe3e087db109a 0x3e543e483890fc5 0xebc1a085610aba)))) (q (q (q (w 0xcd47c185a10b2e 0x1a842fe80710036 0xcd62d9853700f2 0x8345fc89b90021) (w 0x1c400d85b3066a 0x190c14a8d16841b 0x1584618867112c2 0x15746238011130a)) (q (w 0x1adc78f83410cae 0x1c41068f9317fe 0x6c29b80790c8a 0x1574637884c80e3) (w 0x16cc5008f950b42 0x1c42898f170d42 0x14dc03c84830036 0x2d2432888dc8037))) (q (q (w 0x22ba038c1770cca 0xc2c17786890456 0x3d1203ccb43133a 0x1d5c68f420d88a6) (w 0x22147e784530dfa 0xbee17d8802852b 0x1f4c18b85011df9 0xbee35087f105f6)) (q (w 0xcd63f98cdd0fa5 0xe263a087250541 0xb0c1d7c2f10fdd 0x1c440144858036) (w 0x10246ba848516de 0x1ff42a184bf0a8a 0xa8c03c40719386 0x9ac35086248547)))))))) (q (q (q (q (q (q (q (w 0x2db43f584330bce 0x19947d085011462 0x1dd444883ee8867 0x5d4219830b0546) (w 0xdfc00d81cd0586 0x19ea151c071090a 0x183c32b85a50d6e 0x150425f83270aa2)) (q (w 0x14dc32287fd0832 0x1f5a038c0710546 0x187c00d42a38586 0x259c424407180e2) (w 0x1fca1f7c12718f6 0x2341d4443380e2 0x101c21984858682 0x2132219c01b0a8a))) (q (q (w 0x122e2fe8b6f06c2 0x134e20384850fe5 0x122a219c16d0865 0x1512245c01b090a) (w 0x1212269c01b09a6 0x14042a087db080e 0x3eec24245db897e 0x1b563ed879b0682)) (q (w 0x134c0b085db0669 0x1c6038801b0866 0xcd641c82b7104d 0x10ce40e82b7105d) (w 0x355a269c1091c89 0x176e0388483195a 0xe5c1c880150671 0xd546a882a88dbf)))) (q (q (q (w 0x1e146b386df090e 0x144c6d5871b0e5e 0x1c8e20c850d0a22 0xd541548f090ff5) (w 0xf0c1c8834f090e 0x1ff439184190a8e 0x9c42ed81770cca 0x176e00d8e7100e2)) (q (w 0xf0c36f872f1b55 0xd3c74a47238722 0x1ff420c85470e46 0x6c0bb87f1195a) (w 0x151a2edc5db00e2 0x176c24847238e46 0x115417545db80e2 0x14045b7828c85d7))) (q (q (w 0x176c29e816d0fa6 0x1afa146c65700e2 0x5403786d305d6 0xd547238391072e) (w 0x1c4146849080df 0x1b540738c08851b 0x151c68282f1097e 0x121465684070ffa)) (q (w 0x195c146801b0fe6 0x176e3a0891c85d7 0x5d436a8501036d 0xa3400d82eb02da) (w 0xa365358388836f 0x355c0db8e710035 0x354a038c0710906 0xf1c5a441b786aa))))) (q (q (q (q (w 0xd5439142eb8c0e 0x1c9e03887b88e47 0x1c9a391c4190e45 0xbac2a347559d82) (w 0x1d5e1a083a285d7 0x351a14ac2f10529 0x13140988b2500be 0x1f46ce44c586b6)) (q (w 0xbc459b8d7e8ebf 0x150a3c2c62f08a6 0xbc46bf47879d5a 0x1d5a3c8c48908a6) (w 0x101c3f9879d0116 0x195c682801b069e 0xa542068d750f22 0x7343aa85450a86))) (q (q (w 0x1e1c33281770036 0x114c4bf86668f0f 0x1d5c1a784890c5e 0x1e8440e808b0256) (w 0x209c68289c3081a 0x73432b878716de 0x101c6ba87550036 0x1c9c2a184bf0a8a)) (q (w 0x41459e884c8f0f 0x4ac08084c51afe 0x5dc1ad85451aea 0x15a2262c5430cca) (w 0x16cc1a0875703de 0xa541a78407098a 0x151400d81cd0eaa 0x19940bb87270a86)))) (q (q (q (w 0x296440142958ffa 0xa541788d7f094e 0x19943c288870912 0x150c2a28d7502ee) (w 0x443fd87870fde 0x1da4333429580e2 0x4c42438c0f0026 0xec437f84a78256)) (q (w 0x29ac28685111b56 0xbae286851105d6 0xbaa253c705094d 0xbae253850d15ca) (w 0x120c17882fb0ff9 0xa5428987550a6e 0xbee14a84831aae 0xd040c785c10ad1))) (q (q (w 0x195c3f887f31b5e 0xbac2e487230a16 0x1d54393829505f6 0x19940bb801b039a) (w 0x1fec3f782950922 0x1fc2038c0710022 0x6c03882b70eaa 0xfba038c72702e6)) (q (w 0x16542c787cb1a46 0xbae61683b8852b 0xe9217dc0110f91 0x23464783411f3a) (w 0x166c42643ef973e 0x20dc30188248923 0x131665687fc894f 0x176a333c0710b1e)))))) (q (q (q (q (q (w 0xee4288850d0776 0xe9461683f50a8a 0x12141a08725080e 0x209435d8873011a) (w 0x1c8e038801b106e 0x1c9e41c859b105d 0x1c43aac59b0fe5 0x1da600d83ef0ffa)) (q (w 0x209c1f7859b1039 0x32b43b487228f0b 0x20ba333c66705f6 0x101c25f84850916) (w 0x122e00d85450a86 0x144c3b4c2f11f81 0x122e03885950916 0x122c40d83611059))) (q (q (w 0x122e03885950b1e 0x1e1e3df83610fa1 0x122c43e85130529 0x6c2c785950f0e) (w 0x23fa14ac66700e2 0xd841858545070e 0x122e41b88770a26 0x35d41c3820d0911)) (q (w 0x20bc2898d7d0a8a 0x300c0c188ed107e 0x6c2d9848b07de 0xa5417d866700e2) (w 0x3324412420d8bfa 0x199c106881b105a 0x246c43e420d852a 0x37241f7884c8917)))) (q (q (q (w 0x20ba3c8c01b04e2 0x122c2cd879107de 0x1c8c33380710036 0x1e1414a82fb041a) (w 0xa5417d820d0e46 0x2602106c0710036 0x2d242298d6f0ada 0x35f44d38d751e02)) (q (w 0x1994760883f0a26 0x16542fe820d02ee 0x20e214accad00e2 0x129c2c782951d82) (w 0x73410681270022 0x3a0a106c0710036 0x6443e082958682 0x1c42ca801b0586))) (q (q (w 0xd04497884c85f7 0x6c08381911d06 0x32b417d80710b2a 0x64414a448b841a) (w 0x6c2ca848b105e 0x3eaa14ac20d00e2 0xa54106801b1e3a 0x32b449788768917)) (q (w 0x129e00d8f1d020e 0x122c2538f1d106d 0xa56106801b052a 0x122e3e4858f0f95) (w 0x129e3fd84c900e1 0x3b242cd82c30f81 0x9fc45186428ccf 0x21f4391c6571e36))))) (q (q (q (q (w 0x166c391884c8f0b 0x33f4333876f0f0a 0x129c26c855d188e 0x1e16038801b0322) (w 0x13642cd8341105d 0xa543c288891072 0x836038801b041a 0x3f0214ac5950fe5)) (q (w 0x1b542808b6f06c2 0x1e21b0c5fd0036 0x14045b788770a26 0x6c0e687e3104a) (w 0x1edc713878680f3 0x17f403c859506c2 0x8340b9817502da 0x187c3df407980e2))) (q (q (w 0xbec7d5436182e6 0x5cc00d836100f2 0x33244164079841a 0x16cc601818311da) (w 0x1e43f8801b0f26 0x1e600d80791e3a 0xfd41dc8db511b1 0x2342428c2d074a)) (q (w 0x124443e42fb8682 0x12463aa87fc86c3 0xbec24543ef87de 0x5cc1f786d58d76) (w 0x6c0388079041a 0x644623866687df 0x5cc36a83ef0022 0x1c400d820d00f2)))) (q (q (q (w 0x114c7d18d6e80f3 0xfbe15e8010841b 0x165442647559e3a 0x3ed46bf478590ee) (w 0x150c2a28d75070e 0x187a1c3c5131afa 0x187e03c801b0536 0x1e1e41285951039)) (q (w 0xe1c6bf820d108d 0x35f42a185451aea 0x16543e0420d8a26 0x1e460b983878f92) (w 0x32b43c282f1041a 0x5dc33287870c3e 0x3f143db407180e2 0xebc29b8f750a02))) (q (q (w 0xd0417d8561195a 0xadc00d85b300e2 0x6c3aa80790036 0xfba038c4a700f2) (w 0x6c03c8071056e 0x1c61aa8a0a8037 0x45c03cc01b0ff1 0x19cc64e8b8a822f)) (q (w 0x8362798d1d0aae 0x8340bd82f10fd5 0x804783420d905a 0x2a8c6558d6f075f) (w 0x8342e583eb0caa 0x19943fe825711be 0x8363f687b909e6 0x32ac6b78519075d))))))) (q (q (q (q (q (q (w 0x172c19986551546 0x212412b88df109a 0x2ffc332820d1012 0x61c705420d89e6) (w 0x27140f087ef0352 0x2d2c1de87fd04ae 0x34dc3f6806d00e2 0x1e4106817706aa)) (q (w 0x8363f9811717fe 0xcce3dc80ed18f9 0x4bc19c8c0f0e69 0xef43e981651666) (w 0x1fb403680711696 0x2cfc0bb83550666 0x45c5ff820d0fe6 0xf0438d420d80f2))) (q (q (w 0x94c37e8aa30c1a 0xc341858d890362 0x18a401d88a1060e 0x34f452a857f1ade) (w 0x204c40c83eb0b96 0x3354442433386aa 0x1ed4317840702fe 0xebe6538d3d1956)) (q (w 0xcac2b0863d199d 0xfbe75a83910b4a 0x114c22a8b3112ed 0x221444c83f30c5e) (w 0x1ed40bf854f0a16 0xfbc2038413083a 0xd5427983af0b9a 0x6a400c8e0a82ff)))) (q (q (q (w 0x2d2c4e281e10826 0xd5469b806d00e2 0xebc0bf87d0875f 0x5fe0bb887d04ae) (w 0xf041d7c20f15dd 0x172c5518d6f1956 0x5fc3fe825707d6 0x1a8c5ff86650666)) (q (w 0xf0460683ae82ff 0x95c6b78aa31956 0x212442683338b96 0x834351817f1012) (w 0x1e408b8bff0cca 0x38540f0417f8ff6 0x2bbc38d820b0e9e 0x2a8c30683c1181a))) (q (q (w 0xe7a106c5cb1ade 0x39a21d7c3a9008e 0x5fc03c84f30682 0x2c1417887e487df) (w 0x30241a087cb11ea 0xdfc3b487d087e7 0x11544778aa288ab 0x1b843e8445584ae)) (q (w 0xfcc22a8333094f 0x30247c981770cca 0xcce27989b70c72 0x1ff412b820d1005) (w 0x1e41f786a30666 0x6c3328f930fda 0x1fec0bf837f022e 0x18a42438578822f))))) (q (q (q (q (w 0xc2c7478b0282ff 0x5f470b420d820e 0x4141ae8a548667 0x1e47a8880286bb) (w 0x1a143148d3c87df 0x1abc2f543f38b96 0xe4419786c888ab 0x153c203891d1ae2)) (q (w 0x2f5c1aa8de30a16 0xc2c5788e4704e2 0x5fc5fb45eb85de 0x17ac42485cb1142) (w 0xc2c651881505ca 0x36242038e2282ff 0x15fc285803b0a9e 0x20e42e58d7914aa))) (q (q (w 0xaf41aa830d060e 0x396a2f5c7f3039a 0xcac24080e7057a 0x142c2a784070722) (w 0x1fcc27983551bc6 0x6c0bf88150bd6 0x11541f782fb09e6 0x2a8a0bfc11700f2)) (q (w 0x1bf4129871b0b56 0xec0d8c1b11b12 0xd541f58a550afe 0xc3418385cb1ade) (w 0x5fe0bf87b887d7 0x115442282fb0f8d 0x20b22d5c6d50b2a 0xfcc3fe45eb8586)))) (q (q (q (w 0xb0c40e461f8616 0xfae1f583f28cab 0x17ac32a861f066a 0x5fc0e682fb1ea2) (w 0x1e422a801b0b56 0x18f44af417f822e 0x5fc3dc4335936e 0x2954340848e82ff)) (q (w 0xcd21f9c1071606 0x366c36245ab8322 0x13cc43e8cd10d46 0xe5c3808d448bd7) (w 0x352428e84130eca 0x2a5431784530afa 0xea230fc3551132 0x18c1ca465583de))) (q (q (w 0xc8470f432f865e 0xbbc17286c70efa 0x6c42bd86291142 0x3aba339c5cb05ca) (w 0x7ce0f9824d1596 0x172c6b7835b0ce6 0x1b1618681b08ce7 0x18a479288a10a32)) (q (w 0xb94339857f0af2 0x1ff42e5835d1ade 0x73433283ef194a 0x5fc08b807908aa) (w 0x1d8419786be87df 0x114c1f6851d1a92 0x391c4ed8a55091e 0xcbe69b8355020e)))))) (q (q (q (q (q (w 0x29542e785cd0c3d 0xadc4de451d86aa 0xcbc2f587ef0a3a 0x1e422a81cd0036) (w 0x17ae0c887ee8a3b 0x1fca219cc090865 0x13cc28e87ef0b56 0x11043ab451d80f2)) (q (w 0x1f6a2d5c81d0f42 0x16ac0c880f3066a 0x4ac1a7805702de 0xcd652a8e65025a) (w 0x7cc7208b430361 0x172c6b7835b090e 0x146418386c48363 0x15e43148f251142))) (q (q (w 0x10cc19a81b10afe 0x172c1f5835d1ade 0xfbc28e820d0ffa 0x115427981cd0cca) (w 0x5fe0bf811700f2 0x1d7c0d8ccef0751 0xd044db8c2d08ba 0x13cc22a817f0d76)) (q (w 0x1fec08bc11700f2 0x256c5f382a682ff 0x836185860083e7 0x53a19aca2b0d91) (w 0x201c19a827d0386 0x594732889f0202 0x202440987d50066 0x7ca0a7c0f311fa)))) (q (q (q (w 0x39943f541f38616 0x40419a435d820e 0x1c3a1f5ce650542 0x93415b882f066a) (w 0xca4082810105ea 0xfbe0b28e6505ce 0x19e4219c55f0531 0x5fc00d80548a3b)) (q (w 0x18e4320851c8037 0x13cc07688c517da 0x1e400d87b900ab 0x1b47b281e08abf) (w 0x2ffc0c187ed0f72 0x13cc3228ccb1642 0x15603c801b00aa 0x2d3c2d5c1650fa5))) (q (q (w 0x3cc665855f029e 0x1e400d84f300aa 0x3d8202ac7f302fe 0x116c0068937037a) (w 0x15745578bed08ba 0x7c2076c0ed173e 0x7fc484889d0472 0xa0413f800d13e2)) (q (w 0xd76106835c829f 0x1e427989bf0a39 0x6c0c884d9029e 0x157402a8b9f1332) (w 0x2dd46b8414f82fe 0x6cc50a82ab090e 0xb9c38386fd03e6 0x1edc1858eaf05ea))))) (q (q (q (q (w 0x5dc3338ec9094e 0xd74019828b039a 0x7ce26c832b0ad6 0x5941f7830d07d5) (w 0x1efc3ec8839107e 0x3401982b703e6 0x1c8c0a780e101e6 0x13644cc8b9f08aa)) (q (w 0x15740c885630b4a 0x1e402a801b01da 0xe7a02ac7f302fe 0x3840068cef06de) (w 0x1e42798c09185a 0x311c1a0801b0332 0x97200dc17f00aa 0x149c24b40559646))) (q (q (w 0x3b60be855280f3 0x4b20a7c459092d 0x2aca0bfc49f01fa 0x2edc00641f38bc6) (w 0x10dc2fd8d8486bb 0x76a1f5c1f90766 0x67c70c43ef8026 0x129e3b88a4288ab)) (q (w 0x330228ec3c50b5d 0x15122afcbdb07c6 0x14c0e245fb82ea 0x2efa300c5870b0a) (w 0x196433b461f8d46 0x5dc3fb466789ce 0x1b1615985868ce7 0x1b560978ba5072d)))) (q (q (q (w 0x343a370c01b0fe9 0x5bc3ce470180ce 0x1cd602982b48e47 0x125a3a7c1770dc1) (w 0xf3c1dc475586ca 0x38fc342475f87ea 0x14943aa47658b96 0x2f0c6cb835c8eab)) (q (w 0x10a6292842906ca 0x1da63aa84bf1bfd 0x22ea3c9c52517d5 0x4823cac79315ea) (w 0x12d42994799800e 0x1a223d0c49d0936 0x16123ebc5150ba2 0x1a6a40ac5ed06e2))) (q (q (w 0x20763548d8b148a 0x208e5398edb0911 0x209617b82e91ae1 0x209e17b82e90e15) (w 0x1ada443c5271cb1 0x226633d86790cae 0x22766c580531801 0x2b5a44fc4c30761)) (q (w 0x11c42368035002a 0x235a451c12b0262 0x47406b48af81e6 0xca206bc461050a) (w 0x5dc41848cb965e 0x107454848ef9066 0x1c443c185b091eb 0x24162898d7891ff))))))))) (q (q (q (q (q (q (q (q (w 0x246e52a8aeb091d 0x2212091c0c70245 0x2142497c4530a2e 0x2bfa4b0c1770036) (w 0x229c03c496d8a5a 0xf0c3a949778a4e 0x231e463851a8ea7 0x320a4bfc5271a61)) (q (w 0x140c625499989f2 0x26e668d82cc934f 0x26fe0d783590afd 0x38ca4edc45108d9) (w 0xc3c5b249f1972e 0xcb42d3888e9403 0x282e090849e911f 0x28562a184bf1979))) (q (q (w 0x28ae2bd8bd30af1 0x299a522c5271465 0x291e52d858718ae 0x22ba52ac5a51335) (w 0xdc09648af89ea 0x2a7613e8d409523 0x17e2447c4d7111d 0x2b2e2c48585047e)) (q (w 0x1502575c4cd0a81 0x2bd620c8af18a1a 0x317a57ec52518bd 0x26b42c24b038a42) (w 0x178431b865d0cbe 0x39524d6c6a91866 0x1a8c3334b058cba 0x253e4a7897c9647)))) (q (q (q (w 0x2c9672985d114e5 0x220a597c0eb08f9 0x13442a34b3d899a 0x7ca5b3c41116c3) (w 0x277c41f4b6d86e2 0x2e7e1a08cc296eb 0x24f25dfc5b50ac1 0x95c7bd4b9f973e)) (q (w 0x2f6e0fc85f897a7 0x126c25683fb126d 0x125a5f3c459178a 0x12725f5c5850802) (w 0x1b525f6c3fd0802 0x3c4c5da4bfb80da 0x297e1b88a5e97ff 0x2872604c4f11dd1))) (q (q (w 0xc0c45a4a1d80b6 0x31c0668154981b 0x312e2598146981f 0x2df25dcc45d1771) (w 0x16846fa4c6f844e 0x150c1f1842298f7 0x1e0c2d74c7d8a8e 0xce61de83389907)) (q (w 0x32fa644c40b1cc5 0x59c2a24c9d8a42 0x329e1b58e88994b 0x1faa597c343165d) (w 0x13b423d4cb181ce 0x24f431e85649983 0x38423d4cc98682 0xac47c4ccb88ba))))) (q (q (q (q (w 0x2cee3548b3a91f3 0x333e2668b0d0a8d 0x33461d983b70a0d 0x11ea66ec0c719fd) (w 0x119c25f84d501ca 0x31761a38c5c81cb 0x4f261ac4f91869 0x90c0544d0b81c6)) (q (w 0xb7e1ff82de9a2f 0x3da68ecd7b1a75 0x14ec1944d21800e 0x5f42ab4d238d12) (w 0x305e1bb8c169a8b 0x371a6a3c27708a9 0x9443074d5184b2 0x29fc24442518b3e))) (q (q (w 0x10dc5f74a7f94e6 0x126425b864297df 0x190a064c0c70192 0x11f42588be7019e) (w 0x157422c80c908f6 0x33e2da8c048193 0xdea5f3c0090191 0x345a6a9cbdf1952)) (q (w 0x16c3614d178806 0x22741bc4d7980c6 0x229c44a4d7b9b16 0x38d26bec3f907ea) (w 0x184433b4d7f8b96 0x2eb41cf4d918cf2 0x28c26cdcc730682 0x367622c8cbd161e)))) (q (q (q (w 0x18bc24b834f0af1 0x8fc2c44db58896 0x17d42fc836b0aba 0x187e293861e8beb) (w 0x2ca2669c3b319a5 0x1712594c5e70a5a 0x3acc34345c5865a 0xe6401c83629b93)) (q (w 0x10242a04de38722 0xddc24d4deb8a2a 0x1f41b487569c17 0x126428585448eaf) (w 0x3c607888b09c2b 0x259663189651465 0xca2690c00b1a41 0xce41ca4e17840a))) (q (q (w 0x19745de4339872e 0x16e635085b89c33 0x1164610896511ad 0x389e0be854e9c3f) (w 0x393a47dc8fb1b5d 0xc2c3b24e358616 0x391612085f89c83 0x391e1a18a6516ad)) (q (w 0xf5601483d50699 0x189434a865f1cf1 0x157e1f0855e9cab 0x125c54784610241) (w 0x4c4764e578a4e 0x16b2731c1311cb3 0x2e822d6c6c70efa 0x13721fdc37907f6)))))) (q (q (q (q (q (w 0x1b6226ec4e3075a 0x12c461744e386de 0x65423f83d70b8e 0x11740708a2f0ac2) (w 0x3c440068341188e 0x2d1223fc55d09c6 0x167448c886515be 0x21ec40b887f04ae)) (q (w 0x16942db82b70576 0x6542b285630656 0x11fe23f88590aba 0x7fc3bec46312c5) (w 0x39142c349638772 0x2b7e7ae82b11222 0x3ac2367c2b30d9d 0x11fe2ae819508fe))) (q (q (w 0x6fc53682410569 0xde45588ade8483 0x15742c483fd0772 0x117431c81fb0016) (w 0x171a56fc46308c2 0x15747ae4ba1985e 0x39a6230845d0c72 0x39a41588adf0b0d)) (q (w 0x2ac41bc42b18aba 0xff4533811d0772 0x2c2c48587056a 0x190c4d982dd0cc2) (w 0x7f42ae827d0562 0xf4c5d04adf83f6 0xa5c4fc85650ac6 0x198456f86cf01c2)))) (q (q (q (w 0xac4321894d0cb6 0xac613e855d03f6 0x196e1db8c310cc5 0x19ac13982f90fb9) (w 0x1acc565839b0a9a 0xee425884b70cba 0x11fc32186490cb6 0x37407080cb13f2)) (q (w 0x16942db82990576 0x33f42b2856307a6 0x15740df81ff032a 0x9ce158800904fa) (w 0x1a4c2b185b71c89 0xad432181ff052e 0x9f406380cb0482 0x161c2c483fd0562))) (q (q (w 0xa621cdc55d04e6 0x26145c5447f832a 0x22044ca88628cb7 0x219a367c85710da) (w 0x1fe46ab8a73091e 0x216450c8864891f 0x27842a6848f891e 0xed425b8d4b12fa)) (q (w 0x196c35986631782 0x47406883790c86 0x344412082bb01fa 0xe6c23f81ff1e56) (w 0x161c1a783fd0b92 0x2c15882730b12 0x9ce13e855d0012 0x66478889f90531))))) (q (q (q (q (w 0x364472885608563 0x9042fc85b31e6a 0x16242c3805106ea 0x33f413e84e30386) (w 0xac4139800d0aba 0x21321cdc27d0aba 0x2ad400288190b42 0x12dc55a885a896f)) (q (w 0xc0c3fb88010d9e 0x9f427181c3056a 0x1225bc0fd056e 0xac400643138626) (w 0x157424784b70cb7 0x123e1cd827304fa 0x1fdc3fa83130ffd 0x33ac0e1800d1e22))) (q (q (w 0x1574247834f0b12 0x70c32d431384e6 0x9cc13e855d0b0e 0x244406a8a10891f) (w 0xe6c6a086570bde 0x123c13e855d19fa 0x28e4271834c8737 0x171c4be85630332)) (q (w 0x26cc3218465076a 0xe6c139827d0aba 0x321cdc48f0bc2 0x159401689f909c6) (w 0x9f42ae819508fe 0x184c2a644b784e6 0xed41a685610c22 0x190c23284b5095e)))) (q (q (q (w 0xaec15a831305ba 0x70c2c4805114ce 0x9cc13e855d09c6 0x9cc006848f0b92) (w 0xac425b839b03fe 0xde2158c27d0aba 0x1624028800d1e22 0xac40df85f10482)) (q (w 0x123c139827d0aba 0x24dc5df83b88563 0xad416e864308b6 0x9f42c1837900a2) (w 0x15745bd8bfd03fe 0x28b215dc5e30562 0xc4e0e182dd92b2 0x157413982bb0b12))) (q (q (w 0xc4c2c342bb8562 0xc4e15882730aba 0x65423f84750ac9 0x299c34989110c86) (w 0x16240288241056a 0x9f42ae82dd0386 0x70e18982b104e6 0xaec2718f110019)) (q (w 0x9cc2ae83130386 0x1b42d083948387 0xac61bb86d88483 0xaee006802d1475) (w 0x9f415d89590ac9 0x15740e182b104e6 0x9ce22f899e8387 0x1fda15dc43d1e95))))))) (q (q (q (q (q (q (w 0x13f433c4313800a 0x17b458283b88737 0x202c0bb880c88cb 0x12d633987f4891f) (w 0x158225bcd5b0ff1 0x5dc4314613926e 0x13b4690465b90ae 0x1a4e22d847d08f2)) (q (w 0x1932367c96914cd 0x208a326c44f098e 0x29cc2b687c90376 0x15b6002844d0912) (w 0x3b4236cc4370751 0x202e2d98c05141a 0x3b2431c62d12b5 0x5f461540ed888a))) (q (q (w 0x22be45787ee90db 0x22de15388b70551 0x279a4a6c8ff0c0d 0x34224accdad1622) (w 0x25a63a9899b0782 0x45a4cacf931e3d 0x5e449141178ad6 0x267e27d8b8e9247)) (q (w 0x35f24f3c45f1605 0xdc45f54a0d8a5a 0x1c62cc8070945b 0x269a51dc55d148d) (w 0x227440e49a78cae 0x232e18488ca903b 0x2a2523c16d0519 0x2a605e80b5046e)))) (q (q (q (w 0x8de425859510e9 0x20da56fc43f1675 0x21d2581c82f0b2a 0x349450c4b058b1e) (w 0x113423683c3025a 0x13243fd4b8b9232 0x2e3e4de8b8a8993 0x223400183e7132d)) (q (w 0x180a5d0ca191716 0x9c415488ed03a6 0x3a6a0e9c107000a 0x389409b4beb9862) (w 0x4de7cb844d1a36 0x3e341798b0510f5 0x3419583a506de 0x4dc06c80e31232))) (q (q (w 0x2340bb80050586 0xb0c41541379f2e 0x5dc1518a4f0587 0x5dc3b881371f2e) (w 0xbfc7384137826e 0x1dc41514a4f9f2e 0x1dc416142a382f6 0x4dc0bd82a3149e)) (q (w 0x200209bcf9702ee 0xb0e17982a382ee 0x11b460e83c31741 0xdfc226888d1232) (w 0x3e3415b8888911b 0x293c0e189bc949f 0x147cb82c3020e 0x2236161888d0fde))))) (q (q (q (q (w 0x4de44681370f71 0x122428c8e751001 0x7d41a7832b08d6 0x4dc22681771552) (w 0x1ef43258c58911b 0x5dc44687cf0f7e 0x146438d4a4f889a 0x15b471b84a1160b)) (q (w 0x1f3c1b3864b0772 0x5dc52782bd19d6 0x168c3bc87490eda 0x7942b585fd039a) (w 0x4dc767800506fe 0x26b65f589ac9743 0x38940fa4beb8fa2 0x3b3c5d08beb1857))) (q (q (w 0x220a5d0c1370aba 0x31664168beb85e6 0x2c12446c177111a 0x192c527856d1c6e) (w 0x33f60bb87cf0fa2 0x33f452785170ad9 0x5dc44687cf0fa2 0x2cec0f18c008adb)) (q (w 0x10fc5d0856d03c7 0x168c3bc87490eda 0x1409b85fd039a 0x15b60f2856b06fe) (w 0x74e41681d3107d 0x34cc71b85171609 0x5dc415881b0c96 0x223605f800c9057)))) (q (q (q (w 0x15b40de81bb171e 0x14644114a4f8326 0x23b441e89a91cea 0x26a622681771056) (w 0x1cc415a862d13e5 0x113450c80fd020a 0x172414180bf0fde 0x138c0ff834f001a)) (q (w 0x26a45bd8ceb159a 0x168c3b687790aba 0xdfc00285fd039a 0x78c5278c590ad6) (w 0x5dc0c1818f0326 0x15b40f28137087e 0x5dc5678c58820b 0x78c4d681d283c7))) (q (q (w 0x15b40f2855d0ad6 0x74e09b81051d9e 0x1c6a0f1c1070919 0x192c2508e371d9a) (w 0x160c0f1883d0772 0x11340bb834f06ce 0xcac0f483a283c7 0x74c0f1843f1232)) (q (w 0x1de42b681051d9e 0x4dc2fe81cd0b46 0x15742b5837f000a 0x246471b8eba820b) (w 0x26a4301883d0c96 0x1db40bb882b020a 0x7342d187790e5a 0xdfc00281370bfa)))))) (q (q (q (q (q (w 0x74c2b681e50ad6 0x3f47dc8634820b 0x192c55a8a190606 0x172415181e3889a) (w 0x33ac0dd8acd069e 0x1de43a481d3020a 0xdfc00281cd0b46 0x4162b581370bfa)) (q (w 0x192c0f18e371b75 0x113424485191ade 0x265a0e9c1771002 0xbcc40287bd1666) (w 0x309c09b41e59232 0x58448a81e483d3 0x12fc26d854f0a6e 0x142c28b851908da))) (q (q (w 0xa8c3258e3714fe 0x10fc1bf844d0386 0x796082855d026e 0x36e46f785a51809) (w 0xa0e2268e610ad6 0x674388820503b1 0x18042c382d5043e 0x172437741d98c22)) (q (w 0x15a40cd82011b0a 0x7a42d1863503b2 0x1d0c0078019002a 0x1d044cb84bf0eee) (w 0x11b438c83b10e8a 0xcac141850b0a2e 0x17f41bf80051232 0x15742b58137087e)))) (q (q (q (w 0x7943258e37020a 0x5dc400844d1cc2 0x76619e80ce820b 0x24620f2c20d0f71) (w 0x1c320f4c003132e 0x1d0c31a81e905aa 0x15ac0f287450e3a 0x192c71b8e610942)) (q (w 0x153a0f2c44d06fe 0x142c0f28283922a 0x11b425f84db1b72 0x10fc1bf85370942) (w 0x192c71b856b026e 0xa0a0f2c44d1cc2 0x30bc09b42838a6e 0xa2c0ec82a303ca))) (q (q (w 0x4162ae8137020a 0x79622684c708d9 0x15741dc8c311005 0x8cc3004367820a) (w 0xd9a246c6210b0e 0x3c521b3c13703b2 0x200c28cc6a90cba 0x416082813706ce)) (q (w 0xf9c6a484d708d9 0x113429b8d331432 0x20fc08381771106 0x30ac09b43678fa2) (w 0x180e2cb87fa8adb 0x1ee4002856d0fda 0x3a5c3f8456d820a 0x2e2a2b6c56d0e1b))))) (q (q (q (q (w 0x2864002856f1a9e 0x376c2a9456f820e 0x15a4195832902c2 0x16dc54d82450422) (w 0x148c34c83031222 0xa0a38cc6a90cba 0x9ea141c4bf09b6 0x18d417981e905aa)) (q (w 0x7a61d887450e86 0x21dc3258e371cc2 0x1284082837f089a 0x209213dc56d0536) (w 0xb563a086ef0bae 0xbcc26dc2030fd9 0x9ec2b680050b2e 0x1bbe7d18a7284f7))) (q (q (w 0x1c640bb827b1001 0x4dc21f844d0ada 0x277417987bc84f7 0x15b4179881a8adb) (w 0xcf40f683a3069e 0xd9a0f6cecf0322 0xa8c09b86a903ca 0x15b674b883e86cf)) (q (w 0x15b438cccaf0771 0x1c7609b8bef04f6 0x2fbc38e87190fa1 0x1c661b3827b026e) (w 0x5bc3b688cb104d 0x41c2b787ad0b46 0x240434d456f800a 0x1e8c2f3852902de)))) (q (q (q (w 0x4142b6856f0772 0x4dc2fe82a304f6 0x9ac0f687b906fe 0x4dc21f8719048a) (w 0x1eea0f6c3670546 0x7b60f688071d2e 0x1f2462a82f705a9 0x38dc730870d0f7e)) (q (w 0x11340f6864b03ca 0x20da0f6c2a3020a 0x7b42cb87c91d2e 0x1fea0f6c105000a) (w 0x3b3c1dc42d5820a 0x26bc54d85e70422 0x84614f843f0b6e 0xd9e17982b71059))) (q (q (w 0x165c0f688190546 0x2fba2b6c00505aa 0x8443c48ecf03d6 0x9ec09b856d0fda) (w 0x1416a859703da 0x1aa41b3881883d7 0x1416a859703d6 0x7ae0f682a3026e)) (q (w 0xadc108c2f30fdd 0x7a215bc2a303da 0x39843258e3703ca 0x165c3f641e5889a) (w 0xa6c00282b703ca 0xa8c1bf81eb03da 0xee425f88a483cb 0x3e54195833d08d6)))))))) (q (q (q (q (q (q (q (w 0x1bbc1a78aa91d12 0x41409b844d0912 0x140f282a304f6 0x4dc21f8282820b) (w 0x7a628581e50546 0x11ac19581f50fd9 0x4dc226810503d2 0xb54002859703ca)) (q (w 0x26cc1198586820b 0x3bec4d741378c6e 0x79635485e10a32 0x148c0f888bf0d31) (w 0x1c1dc80230cba 0x189c217843b069a 0x99c2db829d031e 0x79635481e517f2))) (q (q (w 0x1fea0f4c5e11039 0x24440f481eb852a 0x1408281e50906 0xa5400241e988ce) (w 0x14a46bd87fb020a 0x26ca0f6c1050906 0x1784619869b1f1e 0x13a43b841f58d52)) (q (w 0x197434a423382ee 0x1aa4217843b0772 0x295c3e9427b83da 0x23b43c342839002) (w 0x395214ac1830322 0x1aa40fa8bf904f6 0x1408281e503da 0x5dc141427b88ce)))) (q (q (q (w 0x8cc69f4283889a 0x64c3c3800d0506 0x4141dc8bf90322 0x16543f14283800a) (w 0x295c400429d8fb6 0xa7415bc44d02ee 0xf540ae429d800a 0x325c31e89f90aca)) (q (w 0xee414e82db09d2 0x7fc0f681f50bce 0x119c0f2827b0bd2 0x3ea16ac005020a) (w 0x27c0ad815d02f6 0x2c14e823310da 0x6440c982830f0e 0x7fc5fc82db05aa))) (q (q (w 0x179c1dc85e91366 0x7940f681f504f6 0x2af4002810508ce 0x119c0f281ed0d52) (w 0x153204fc105000a 0x7b404f86a90876 0xf4414a856881f7 0x2c0c04f85b501f6)) (q (w 0x7a40f681f517f2 0x414002846703ca 0x212c2cd887a813f 0x79608287f281f7) (w 0x7942cd809f0ff9 0x166c3fe409f800a 0x7a66dd863483cb 0x157426c81911ced))))) (q (q (q (q (w 0xd3c2e481e283db 0x24620f1cceb159a 0x145c0f1882f1b62 0x18c422688231cc2) (w 0x6f401982a304ea 0x7d60bb8bea83c7 0x2b341a785c903a5 0x1d020e9c56b19d6)) (q (w 0x369c41182338a2e 0x192c71b86350e96 0x78c0e9882f107a 0x15ac226817703ea) (w 0x398411941d3837a 0x38dc31a874b1046 0xa8c2b5844d0c96 0x27c0e98271037a))) (q (q (w 0x1fbc04f8803020a 0x1c082846703da 0x414086800483a7 0x36c20e9c1d30fda) (w 0x131c50c81e90182 0x113448c846d0706 0x1fc20f1c0051c6e 0x74c08284831a2a)) (q (w 0x142d087ed0aba 0x4143f9844d19f2 0x398432581e283a7 0x74e0e9856b089a) (w 0x1fcc0e9809f1005 0x1fec0bb8801020a 0x4143f980050b2a 0x2db45308f6a813f)))) (q (q (q (w 0x35e40984105994e 0x38a20f1cb9903a7 0x381c36641e98822 0x7b6098806300b6) (w 0x7ec0fe85f71b5d 0x8ce27d815e83eb 0x24e004800b0125 0x3213dc3450ac9)) (q (w 0x277c42242838232 0x3244664885d10d2 0x6641a580f5149a 0x7ce1ba81f2852b) (w 0x116c00683b912fa 0x120423e8bb907ae 0x7cc1dc429d8aba 0x317a0f9c55d177e))) (q (q (w 0x37c64642d58a4e 0x6444f0848c81bf 0x300c2ae85850332 0x5a46294191980a) (w 0x5dc00d885282d3 0xe0e60e88c686cf 0xf5621885250a9d 0x9b2226c5210771)) (q (w 0x1fa2246c1fb03fa 0x15fa08bc7dd022e 0x155226cc227045e 0xf5c602456d941a) (w 0x164c0d38e4087af 0x168e0428d0a8adf 0x2932366c297188d 0x69c44b46ef8696)))))) (q (q (q (q (q (w 0x2eb238cc5970e1b 0x13944db471d9332 0xbbc6f6472d88b6 0xecc0038eca8e63) (w 0x1d0e2ae8acb176a 0x344a3a4c3791769 0x2bba3a5c1070a26 0x70c3f7476d85de)) (q (w 0x116c27288c48eef 0x113c2288db08ef3 0xe5a3c3c47108da 0x1184550478987d2) (w 0x381c36447bb822a 0x1ef60b28b331f52 0x17c12e87d7148d 0x1b1c36487130262))) (q (q (w 0x25545718b110542 0xb9c17a810301fe 0x1c4e1858173144a 0x1c4a402ce631e75) (w 0x1c4e51281030f7a 0x196456989350771 0x151c25f87530cee 0x36b42fe8ae50d6e)) (q (w 0x1cf43c683bb06c6 0x1bf438187050e36 0x38445b1819d0366 0x200438f82d71a76) (w 0x25bc33e86450a6e 0x40c402820515c6 0x2bcc4aa8b11144a 0x15ac38981730616)))) (q (q (q (w 0x3704268866a8cef 0xba45b1895911ee 0x15ac33b864b156a 0x8141858ae31622) (w 0x19de3fd817312aa 0x35a2381c369074d 0x11441d88ce50dc6 0x2d82382c633089e)) (q (w 0x144428683b115ca 0x5cc58d450d9c3a 0x173c0d1857a8f7b 0x201e1268de6900b) (w 0x98a40cca35054d 0x844af426384d2 0x26aa134c63d1986 0x190a40dc173099a))) (q (q (w 0x151240ec0d501a6 0x16bc6f748238812 0x2d2a412c7830762 0xc3436348278b42) (w 0x20b626a8c229057 0x1464354877b0771 0x26cc4c9477b8bc2 0x160c34e48bf83fe)) (q (w 0x195c35c4583893e 0x2dbc5948a30918b 0x24d66bc8daa9233 0xca411082250afd) (w 0x26405c495989b2 0xaa45d2857c9353 0x26b6319844b0c5e 0x9424f0c3090d8d))))) (q (q (q (q (w 0x18ac2e242518b52 0x27ce2878dc08b8b 0xaaa50cc21b1519 0x69c2cb8de91722) (w 0x18c1cc4a358616 0x293e0818ed6948f 0x386252bc4f51c4d 0x9e445b4a7f876e)) (q (w 0x2aa656b846e951b 0x1d7e2b0875f0749 0x3a9a53ac52914e9 0x340442f4acf8a52) (w 0x2b961f3857895a7 0xc2c0d388630d09 0x2c1600d880090c7 0xee258dc0ff17b1))) (q (q (w 0x2ff257ec9e715fa 0x197434c4b4b8aba 0x2486357892096c3 0x29ee1c88a7b0c19) (w 0x29625bdce0b0019 0x375c49f4a5994e2 0x382a49fc459155e 0x9e46a34a718232)) (q (w 0x2e3e2958a7e9717 0x200228ec51d08e1 0xac61f4b918ce6 0x257e1a0893d12be) (w 0x72a5d0c65d0771 0x226c4764bbf8476 0x22ac18780ff0206 0x8c244dc1a7131a)))) (q (q (q (w 0x8a42eb81ab0446 0x398c5704beb8622 0x6ac588823097df 0x6ae18882290bae) (w 0x8a600d817710a9 0x1974295892d07e1 0x2f561e28bd48463 0x2fe6469836b1fa5)) (q (w 0x22d415482271dd9 0xc7c09e4bfd84e2 0x14ac65f4c238b46 0x30fe1b4839e9857) (w 0x373a629ccff10c1 0x113c00a83bd0206 0x4ac2a3813108a2 0x133c4d08a131306))) (q (q (w 0xf8c2a3498382ce 0x3166293829e9427 0x1fd2646c5a5140d 0x27c42d4ca7813e) (w 0x329c3fb4caf90ce 0x1f7c04f87dc9993 0x33ae64e83b899cb 0x33e642f809f10a5)) (q (w 0x33f60aa8c4b02bd 0xf0421187810b5d 0x1e065d6849e8847 0x217a680c01f0019) (w 0x258442e4d0986ce 0x158c1a385c692c3 0x184a685c55d1922 0xa7460249a5934a))))))) (w 0x311c1a08f11052e 0x29d8aba 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,66527433515093),(8,1139537711398584407),(13,139102516093015),(14,8117288054694513655941),(19,98967322140813),(42,33852062992223840661471248),(55,2109625640724954896890133483814928),(56,3800421132488487018521),(60,1148541614467727558),(73,900812294652584073),(79,123703179010133),(84,62871743399174749788635270),(100,8523382168584002363524),(103,132506654974148),(105,100067639189659),(106,117661972979867),(107,968374535534575763),(111,120960574529683),(114,64383048216109430539526196),(118,77380144799411771899355281),(120,117108525670534),(125,9298239987019668201577),(130,1085494518890553545),(134,109959283810345),(139,47152682302493003382161436),(145,963853893275656326),(146,131406270963909),(155,9408970011955728621740),(165,9372026980363782176934),(167,122060220833990),(168,1121527164602957921),(169,66800826099900788803485832),(171,8301958157414907936913),(177,85764121763857),(180,34087612162065),(181,5756068777312087449624),(187,16979255381),(191,8191322758108934250504),(200,72846562344937013403631797),(213,572013781216280623),(216,1013429776416276616),(218,4169432591649823129647),(219,633902372972501819285100224537),(225,15503646901),(233,1787969186388189202),(236,132506654974153),(241,314466089934835932292681244690),(242,131949516365897),(244,436895898267099168),(245,126457259958377),(246,1842012383460196377),(249,1085494518420635783),(250,631424986754742959876469121207),(251,220455974060076),(257,12282306612),(259,4169459613797343174701),(262,1040401338749870105),(264,1474685),(265,1035950524204638342),(267,1148555358832025663),(273,468430989786751023),(276,1139542655241158743),(280,631415919036265033522105000068),(281,9335065899184659005580),(282,105015844151461),(283,9298194951023394496617),(288,4464440867097980248089),(296,4612194969170645196841),(305,132503634845841),(308,64383085325809398305849481),(313,1139534965237276850),(317,124258304163973),(321,968358042658816132),(326,34155733477830424946540573),(330,554661519578065228371908173849),(334,1135034113986207925),(335,9445881516150320717996),(336,27112357917),(337,8322211925),(344,1040455773166428295),(347,5839167517),(349,68009641311112967805321352),(353,5839167541),(362,1148541614467727495),(366,1017930625921990790),(367,62871780468309880617443461),(368,1153061707239088283),(373,1139527817539190980),(381,1139527817203359897),(393,117655865196629),(397,17047216310),(398,369324308247527443),(399,905307647540011140),(407,311992325771687482215172071449),(409,8302034753246343700625),(410,14942191480071398768646),(412,97926828689894800309157892),(430,936859236700405894),(432,9372026963314640625769),(435,1139537157682937943),(449,3542202751401538994252),(451,8486403077402872586264),(452,34155475169369097972744221),(461,1139548160517644493),(471,114362699776135),(472,224306412503116),(490,8302025743298712567953),(491,127008425746628),(492,1040449724912951443),(494,1139523419156750481),(501,76775681912113108325081253),(503,3837138962656239099909),(504,968384434159108228),(505,38387232159450402956697625),(509,77078245336349749439611014),(519,436900846203306001),(523,563003284902903825),(529,33853944704252141176717328),(532,1013428127551529143),(537,1067461425730306196),(538,8301958181607116439685),(550,1013432526134952140),(554,17531453724441157293981700),(555,14757823148216879308818),(562,77077839584555616085573810),(575,99517749108884),(578,959381083329470617),(581,8855473066865884733464),(582,131953946140840),(583,1139528367697362984),(584,131954818097257),(595,138555176485017),(602,16980295892),(603,123155772473377),(610,17114833008),(612,131956831363177),(617,1787976884513071108),(620,468430990793498671),(621,12281348136),(622,12839492374438441811996),(625,1040455772226904199),(646,15053106176229332672544),(652,1148550411634614491),(654,13429734148748377497644),(655,12913288357382778961998),(663,1148557009375428781),(664,139653010940118),(666,140204713124045),(680,76473782453516197484429345),(685,26106183779),(687,468430991934496847),(694,77380661308245835431665824),(695,572019281995685929),(698,140204713124060),(704,16980582526),(705,5172633488774476053746941877870742),(710,1040455772629491847),(712,508963389319012425),(721,7416311779893550694533),(725,10469253145),(726,4575296993365510701100),(732,1148557009375371469),(738,553996086185402441),(749,405366852517535790),(757,11342749748),(762,9372026984761090752713),(765,53332622835729),(768,8781690634856698331304),(769,126451958226985),(777,1062973771504853198),(783,77078356133924276428005582),(806,563001636575420442),(807,77077913330979720920457388),(810,936859236566376613),(813,1139547059529613432),(819,140754468741339),(825,16980295765),(827,314473343821912120180496203801),(838,1157563659545469103),(841,8080633278769633886343),(843,1153061709319626942),(856,9187564039927510933664),(861,1080990367828877417),(862,213856219611140),(863,216055242866692),(864,1315081331319046148),(865,218254266122244),(866,1071983720075288727),(867,213858904293420),(868,222652312633348),(869,3318039),(870,1040448625401307285),(871,76776087835077566113988807),(872,21761550277852453192908804),(874,4503227309700006360497964179464200),(875,3318025),(876,1085480223628624008),(878,3252503),(879,97926828689898649003040838),(880,139096341798996),(881,3350807),(882,2064437),(883,3318043),(884,3350811),(885,59243416400319521383055493),(886,222105577119788),(887,118211795386501),(889,3219749),(890,3252517),(892,3350821),(893,3186983),(895,3252519),(896,22541934731281),(897,936862535436533895),(898,2576078971043255406898245378867224),(899,216057927548972),(900,68725986992210),(901,217707194990636),(902,3837386676579804192790),(903,222105241501740),(904,224854020571180),(905,572010482681225241),(907,900782054391398432),(908,4464575975085928947734),(909,216060075294796),(910,557140121105158536195325821085),(911,4575053767648745979932),(912,3350845),(913,9663946777),(914,62126098341920),(915,8855337975369738035254),(916,4422080338314117699579800034803847),(918,123709756711113),(919,3252549),(920,161082346217518),(921,3318085),(922,7342659925882862485639),(923,3187015),(925,3252551),(926,3318087),(928,222657145061452),(929,5152356033651396646854040734843048),(930,217709342736460),(931,27381252195),(932,571996610354788228586070671494),(933,38387195238940656766623769),(934,33853465129440271045066768),(935,16979533911),(936,3318097),(937,468425493705203782),(938,1013428127752904905),(939,7859249837935705792647),(942,3318109),(943,8338910220947939688584),(946,4685981958661636341798),(947,3318111),(948,8302030246898340274261),(950,4575283472122610548789),(951,8522967772538641768473),(952,16912711733),(953,1085491219550249096),(954,8522967772538641825847),(955,15503646772),(956,1013430326977274009),(957,1148550411634614478),(958,1017933924859789459),(959,3285357),(960,67103426737417438858125462),(962,9371981927318366920809),(963,414377900197355526),(964,4095645602710534299656),(967,140202833862860),(968,69520614010084332227272737),(969,9445746393866841956512),(970,9445746393866841956377),(971,62128917037073),(972,819738705199775877),(975,92368641335345),(976,9371954913972309246102),(983,131951059410985),(989,1148541614467260563),(990,563003285440167961),(1003,572019281593229374),(1026,4169432591651031081001),(1027,508960088367947801),(1029,9335137995815655211208),(1032,117108257234972),(1034,1148544913740849359),(1036,391851654649405462),(1037,4612194978517299568665),(1038,75566202618122520841584795),(1039,1139527817807241364),(1040,9445818456959444811983),(1041,436900846203641888),(1042,123315045791160495952724012),(1043,4464472393944773500953),(1044,33854018585804027250196524),(1045,1751970078263820332),(1046,563003285104205849),(1073,572017632728244265),(1078,77077913344508114605678737),(1090,463922444504809545),(1091,1148557008301646014),(1092,8855473083358559150134),(1093,69827377741886),(1094,8993669139),(1095,563012081533165641),(1096,69825297276990),(1097,110511187443849),(1098,1148536116574019782),(1099,3837386676579804168214),(1100,9335169525961855860956),(1101,4685936895723972141081),(1102,140203907670151),(1103,15053106167432971141196),(1104,572024230469492798),(1105,3394583758416938008601),(1106,1148550411231920335),(1107,1153061708313116883),(1108,3800421130838347161625),(1109,463901001746030614),(1110,572017629976780822),(1111,1013428127953821748),(1112,959353042293014660),(1113,138003474981012),(1114,34088551882774),(1115,88859811125191751070040070),(1116,6174728277),(1117,1013428127551529110),(1118,959382182841196677),(1119,9408857406568660320428),(1120,1148557009912430812),(1121,9408978988359597080604),(1122,9482775009797043257568),(1123,3542202753600629358668),(1124,140754603188444),(1125,30239724142614),(1126,17114833145),(1127,4464621033075656753200),(1128,8191322753158112985223),(1129,1040449724912705683),(1130,572017632124526614),(1131,120960709206164),(1132,1139527817807634633),(1133,1013428127148482695),(1134,69827176415287),(1135,140204712927452),(1136,9298240001319292731525),(1137,121510330744989),(1138,86321931657268),(1139,3172948079714691497988),(1140,959379434061930644),(1141,9335137992515777699993),(1142,3691421732),(1143,1139528367697477686),(1144,626473221911560921773664239648),(1145,140754468872412),(1146,508963937396793361),(1147,3320765255823988736044),(1148,98417364869254),(1149,77078245457959033134047404),(1150,117110136283270),(1151,4575283464424686731308),(1152,12818186272),(1153,84116263829544),(1154,4685981958111478079561),(1155,968386633316499591),(1156,127008760733831),(1157,1153060609002799309),(1158,1153060609002676381),(1159,959379434061930643),(1160,140200551833772),(1161,9297843613625530097688),(1162,88520954478620),(1163,140754468700269),(1164,1148557009375387861),(1165,633902378358955601204949336086),(1166,27112415278),(1167,9335052421375286984858),(1168,9335137992517187403981),(1169,990878239953133701),(1170,139103053660317),(1171,46733808017444),(1172,123705863905296),(1173,109958746873937),(1174,9224371956933029240979),(1175,572013783632502857),(1176,118207768879236),(1177,84122774044758),(1178,240189082819655403304323792905),(1179,119861063303365),(1180,120960574529669),(1181,572010484829126688),(1182,117112082866324),(1183,9335065929424986906758),(1184,117108257235078),(1185,7416311777694326096017),(1186,62126568054816),(1187,572019278774345760),(1188,114362699776009),(1189,110514072592393),(1190,2515298598550982951010975776882732),(1191,1135039062661013700),(1192,8855455092055700259016),(1193,1062973768954380456),(1194,69822679744544),(1195,139102516822221),(1196,468430990793367584),(1197,69822679760934),(1198,86321931657350),(1199,8338887703499558518952),(1200,1139533865389334624),(1201,68311909785617108902969491),(1202,999917329071644804),(1203,117111948648584),(1204,4686036001855420047430),(1205,33854018585810625662386222),(1206,140202699579596),(1207,572010484828921881),(1208,69825297047590),(1209,4649007398023202455628),(1210,1153061709319880926),(1211,9445881514501254865094),(1212,2140029502323630850052),(1213,3320792278522472734724),(1214,1135039062660972740),(1215,1148557009174143191),(1216,572010484829143110),(1217,436895896790343705),(1218,139103389196489),(1219,139103389196452),(1220,1139534964633067667),(1221,139104999932077),(1222,34088551882790),(1223,14351814601070975533060),(1224,99516339626118),(1225,1126024165750956215),(1226,1080990365681393769),(1227,3320765255824928448516),(1228,8302034745000006516893),(1229,69827377856604),(1230,69822679785510),(1231,9335137992517186986129),(1232,53332018872349),(1233,4464621033075992297545),(1234,1139534965170151630),(1235,140204712763549),(1236,62871706577752443885592718),(1237,508960090381426720),(1238,67103315556994605969236006),(1239,1153054011731607725),(1240,9664471073),(1241,140204578291884),(1242,508946892819054600),(1243,120960574963913),(1244,614079014723409830200397185172),(1245,4169401049959085973529),(1246,100061396803607),(1247,4058752127207096115207),(1248,30240126844950),(1249,508960090515644448),(1250,4169292949822187552793),(1251,83015275585544),(1252,62128917299217),(1253,130300517498972),(1254,13221199957),(1255,139103388934308),(1256,1144052860663316653),(1257,1017903684128571477),(1258,16711606324),(1259,4685981954810124247065),(1260,436871705521209361),(1261,6174711827),(1262,391859901523484697),(1263,3800421132487614603289),(1264,1751934893556162604),(1265,1017933926738911410),(1266,76171182090802696644034728),(1267,123709756727431),(1268,10133700633),(1269,563017029335531597),(1270,4132561606655657492524),(1271,4132561614353581309996),(1272,4685909896117984157740),(1273,2576175538829759720132764454305838),(1274,68725986992196),(1275,108310284738645),(1276,1017930077441392789),(1277,131954817900625),(1278,4169432588350818664516),(1279,436899746758729745),(1280,69826370822199),(1281,4058752127206357917734),(1282,53332488560657),(1283,68726725247061),(1284,8523296573793340145704),(1285,549710364954037452123342520454),(1286,1153061706769506511),(1287,124258572673188),(1288,9224227818652189425818),(1289,436901396831920160),(1290,7933059328923166031904),(1291,68725987008597),(1292,130302598029444),(1293,900799097895395409),(1294,328793011515498503),(1295,3557064723),(1296,77380661434356521609183406),(1297,16711360566),(1298,6509764630),(1299,38387896282777701094899756),(1300,124259109470341),(1301,807170154911494033511581073480),(1302,1040455773166649551),(1303,1126024165952250003),(1304,139103053717710),(1305,122060220833942),(1306,67103315660587294345584681),(1307,6715430092779323318406),(1308,108312969494662),(1309,9187559539626619551910),(1310,120960574726278),(1311,1040449724912943272),(1312,1080917243191697440),(1313,16711360564),(1314,1148541614467752086),(1315,3837283095438514397189),(1316,1148554810150936802),(1317,141304358969440),(1318,118211795779732),(1319,40135865606151),(1320,3837251556495415623705),(1321,495453140528291910),(1322,130300651741276),(1323,8302034749398522765457),(1324,4685981958661636603974),(1325,15503769766),(1326,117657945956485),(1327,1040455223410835663),(1328,1040455223679312073),(1329,118210789040275),(1330,118209782145156),(1331,1144046262788087982),(1332,38387490413869084560539692),(1333,508960089374457885),(1334,130857387352239),(1335,4058752127206894788649),(1336,1040449725516685447),(1337,69827377872990),(1338,9445881516150522241184),(1339,9445818456958974943392),(1340,1071983720074371111),(1341,4685796217515883806402185171337264),(1342,1315111018065862660),(1343,9445881515601102094555),(1344,1035937873579024425),(1345,140754468872419),(1346,959382182505652377),(1347,572025879736934494),(1348,968391031027835033),(1349,1153060607928934560),(1350,88859811125186252303917062),(1351,1148541614467629206),(1352,21442154643463),(1353,9372026932528314458153),(1354,463918595878494230),(1355,68009493737162027396350088),(1356,4058752127208035786790),(1357,9445818463006959935664),(1358,9408979012556504359093),(1359,1040445876621869191),(1360,1148541614467727510),(1361,4686017992406793510960),(1362,139104060407931),(1363,1080961229026295973),(1364,3136297815087563980804),(1365,6494006103054195196039),(1366,124258908258427),(1367,1139534415078768788),(1368,132506319429833),(1369,15973802182),(1370,69827377872958),(1371,1278077),(1372,2064540),(1373,138550680191030),(1374,9445881516150320775340),(1375,138553901416550),(1376,109961632784456),(1377,138551888150600),(1378,309519165997544756919897989124),(1379,1080973869852729385),(1380,138004548583588),(1381,9372026980363782439110),(1382,130857387352233),(1383,77380661380305079072579744),(1384,4462657519994195737160312458649670),(1385,77078356138419077612617814),(1386,508960090381426713),(1387,3136320334185749331972),(1388,4169432588350818648072),(1389,31131979875570177766735876),(1390,591805162583386717836973244550),(1391,9408924972110761762992),(1392,1787959290313760772),(1393,69825498669118),(1394,4058752127208774164559),(1395,138003139313814),(1396,257510570782376071020819980296),(1397,563003286044188752),(1398,3173083187703512612868),(1399,4575283472122610548780),(1400,436899747497435216),(1401,34088551653395),(1402,4169401060405856100425),(1403,53332421550148),(1404,572010485097168925),(1405,572010485097603104),(1406,1013428127752880263),(1407,1148540514956067020),(1408,65893320078454971950055564),(1409,8486403093895547002934),(1410,117106310848599),(1411,3837386691973973729321),(1412,7674777890300112208007),(1413,1139527817807437981),(1414,68725181653069),(1415,1148536116574019785),(1416,69822679752751),(1417,9445881521099398504638),(1418,14831755346),(1419,508960090381459488),(1420,328785314934104086),(1421,2089231806845254059076751081005060),(1422,69827176046639),(1423,69825296998447),(1424,9150400304462475493524),(1425,140204712927451),(1426,4686036006805034360880),(1427,1040453574143418569),(1428,1148557009375387855),(1429,1148557009375445182),(1430,3837386676580274069545),(1431,959382182840967301),(1432,468430992672219143),(1433,22542136057861),(1434,3837386691975651647561),(1435,3837386691975785865248),(1436,105007051849766),(1437,9408924972110761820336),(1438,9372080965826292457557),(1439,1153060607123431581),(1440,69825297080375),(1441,8523595835),(1442,1071983720075550921),(1443,1148550411634532553),(1444,37480131907821365579317276),(1445,132506654777517),(1446,572024229395554336),(1447,40134926139417),(1448,247720521641435143),(1449,50583239319571),(1450,631425591586668718407550746814),(1451,1040449725718405270),(1452,1139543211171717268),(1453,8117535783463230546077),(1454,131952670801969),(1455,118207567093831),(1456,1153061707239350462),(1457,572024229395554366),(1458,69826370846779),(1459,563003284903239712),(1460,1148557009375469789),(1461,1148557009375445175),(1462,132506655056079),(1463,140204713058524),(1464,855784546460942375),(1465,855784546460033047),(1466,628928550730809070446285496345),(1467,222105241526313),(1468,69822209974304),(1469,8523364151432485945476),(1470,4648863265240792809516),(1471,1148548762098712766),(1472,968389382095954055),(1473,999917329072046230),(1474,38386863166017186210103340),(1475,68725584339012),(1476,1139540462862188716),(1477,2029371555881054167044),(1478,116004651442244),(1479,9445881515601102069975),(1480,14362312789),(1481,132505782591689),(1482,140754468872379),(1483,1824027674583752780),(1484,1783495277937418316),(1485,8523287566048020906046),(1486,7674750867053080666247),(1487,7859218297892692459652),(1488,140204578554060),(1489,563003286044188704),(1490,999917328869679127),(1491,8523395679381877997718),(1492,9297978721614351212598),(1493,117110136283164),(1494,981902929958609095),(1495,968391031363379333),(1496,1040453574143320214),(1497,968388282584014983),(1498,8523413684433464918150),(1499,114362699792517),(1500,117111143178387),(1501,3837386668332997222436),(1502,77380661420845722727334094),(1503,1035932929870848134),(1504,1144052860663341242),(1505,999917328266616967),(1506,1040453574142902404),(1507,8117490718327281189009),(1508,14631403599),(1509,17114800369),(1510,1144046262788169902),(1511,3837359659931050475552),(1512,549493036985049138),(1513,508963385493471268),(1514,4132561604457372418052),(1515,56628540227631),(1516,2089231806845254059076751080964100),(1517,1144046262788145325),(1518,7674638256168252850309),(1519,140202431144134),(1520,1076486768202145926),(1521,123709890928846),(1522,436900845800652817),(1523,1040451924875976851),(1524,53332622876701),(1525,4685941425712012869679),(1526,131406069620886),(1527,14646962521644095184919),(1528,999917328870596761),(1529,69521167673658758919274630),(1530,10201341985),(1531,572019281996005438),(1532,69823399119555766512722052),(1533,4503227309700006360497964783501337),(1534,255033179546553311831286497284),(1535,8523413684433464918167),(1536,140203907670182),(1537,15839584420),(1538,15839584452),(1539,118211795796118),(1540,9445818456958840709280),(1541,136905171460193),(1542,105007051874326),(1543,720662262176702604),(1544,232759931426677612220204130308),(1545,120960709206212),(1546,1035925232349929606),(1547,1040449725718257799),(1548,563003285842878496),(1549,9445818456959444656288),(1550,6376087637),(1551,137454457340082),(1552,120960574963845),(1553,60754426100887967289737362),(1554,53328260309014),(1555,9445818456959444811977),(1556,990909029500035205),(1557,140202431144086),(1558,139102919499972),(1559,8892371099301371805897),(1560,1148544913740783817),(1561,9445881521099398504670),(1562,8301958159064376705157),(1563,8302025743298712903840),(1564,9445881514501254799550),(1565,9445881516150522241214),(1566,936859236700463237),(1567,936862535437025415),(1568,1040449724913057928),(1569,1139548160517644445),(1570,140204712927389),(1571,127007888842916),(1572,129756667912356),(1573,121508518387858),(1574,118211594543254),(1575,117112082899092),(1576,1148544913002610895),(1577,8855396532612066312278),(1578,69827377741879),(1579,17114800353),(1580,77380661380305078736838828),(1581,572024230469492791),(1582,123709353992340),(1583,122060220809351),(1584,1013428127551135879),(1585,122060220833927),(1586,76775645023140106882039943),(1587,16712081633),(1588,9187519004481194483847),(1589,139104396001444),(1590,40133852315665),(1591,4648863265240792793127),(1592,572025878663061559),(1593,1139528917520589001),(1594,1139528917520195737),(1595,1085481323140251784),(1596,1040442027995627655),(1597,4464440855001540362265),(1598,831929559901807477600748306448),(1599,138003609215111),(1600,1013427027636887700),(1601,1837530227933806636),(1602,138554573168781),(1603,572025879736934462),(1604,307043285439372167850207289372),(1605,9445881507354093740240),(1606,130300517253205),(1607,117111478493331),(1608,15503753380),(1609,1139534415481462938),(1610,720660062951104521),(1611,9408852908469007302810),(1612,999917328870293636),(1613,117111948648646),(1614,123709756727446),(1615,7674750867053080682629),(1616,69822679760918),(1617,69822679785494),(1618,436900846270390297),(1619,123709286195287),(1620,122060489285767),(1621,508967238012370985),(1622,17114833137),(1623,9371959417022582866041),(1624,9371905340287721914396),(1625,1085485721992159433),(1626,64987400661665223802036359),(1627,9445881516149381390512),(1628,69521425950599287018160262),(1629,990910129817165977),(1630,120960709206217),(1631,122060489285782),(1632,986405430476644500),(1633,950367285595668612),(1634,1085491218744901768),(1635,1067415241073754160),(1636,123709421158521),(1637,120960574726291),(1638,1315080231606091780),(1639,563003285440143392),(1640,1135030266232430748),(1641,139653010940109),(1642,1013430876397371487),(1643,139105000063069),(1644,30829748465705265861550086),(1645,307043285734533586578026397724),(1646,968391031363133587),(1647,8818579612809165349060),(1648,1837528577726980174),(1649,15053115172981817532478),(1650,8301998720048258031644),(1651,139104932995292),(1652,727940178971584252433408524294),(1653,1013428127484444822),(1654,1639370192847282213),(1655,123709689569481),(1656,1080990362527146057),(1657,9445881522748464226476),(1658,127008023060646),(1659,8855405520568055570473),(1660,8486515701484524347494),(1661,1842020079102066713),(1662,6862909457681928568972),(1663,118211795820692),(1664,81923415285894),(1665,468412297619251205),(1666,9335178463333262827537),(1667,130857387614409),(1668,1139537163924217958),(1669,9298240004068071538852),(1670,77077802650529023699435670),(1671,15944596463624),(1672,1085494518957334694),(1675,16040190086),(1676,508960089911697440),(1678,252557601699405927542098542596),(1679,105181121517887267174752284),(1680,810733705035423879),(1681,4685968444013792444464),(1683,9408924968811555397777),(1684,1139534415213011092),(1685,1837521980522930254),(1686,139104395993245),(1687,3837386660635610390535),(1688,1148557009174143198),(1690,40134926082070),(1691,463918595274121235),(1692,34088820334630),(1693,3959873574),(1694,4058752127208774099017),(1695,75566055071188231870718099),(1697,6644531285),(1698,9445746396615687774353),(1702,1148538315932745878),(1704,4169432557562143907857),(1705,77077507502626044510847176),(1706,1747425245675167748),(1707,139652338819167),(1708,9482775003198496850098),(1709,85771571437601),(1710,1148557009912447198),(1711,37783101318056913930887174),(1712,9408852905719624155286),(1713,77380144799411770892746909),(1714,508963937866604583),(1715,307043285955930541509908742220),(1716,84023517582450822507331602),(1717,122060220457095),(1718,122060220211335),(1720,38386900045993434027507756),(1721,123709689569425),(1722,53332622811168),(1723,16980582641),(1724,1787969185918369801),(1725,9408924972110023606472),(1727,4685981958661636407358),(1728,7896165820435117293640),(1729,8117549279416625111173),(1730,1085498366040055973),(1731,21762140573662811898560516),(1732,17531416839961858464342022),(1733,140203907670214),(1734,4169459613798484222000),(1735,572017632325853246),(1737,3837359664329499680836),(1738,4058752127205888040982),(1739,122060220588179),(1740,1139543211977023664),(1741,9335034404227595763913),(1742,1148557007630541001),(1743,8191322730618124664967),(1744,999917329071923353),(1745,67103316016415098771914884),(1746,4686022496006420889679),(1748,1040455773166289031),(1750,13503521126143398363185),(1751,9408965508355497320620),(1752,27203967239142594794635270),(1753,990909029500002437),(1754,8191322703127045267539),(1755,130857387704455),(1758,463904850171043881),(1759,436899746758762513),(1760,37783101318059662709833774),(1761,3837386668332997222408),(1762,7674732831760427630725),(1763,3837138962656239230993),(1764,110621398517234025747955790),(1765,571987392802971689),(1766,6641530511650326749316),(1768,77379554490085665703985309),(1769,572008833883758630),(1770,1139534415213011140),(1771,1139534415213011077),(1772,30829748429673169972142086),(1774,27203708975712865310138412),(1775,4685941425714160394281),(1776,27447959598),(1777,807168341448901064183173947460),(1778,936859236700463249),(1779,53330475089945),(1780,4685941425713019543593),(1781,572010485164662857),(1782,161082346160172),(1783,68726725238869),(1784,1004372540053184550),(1785,463904850170945558),(1786,3837251556495415607321),(1787,1035941177416278183),(1788,34156250045217882449068076),(1789,69826371108919),(1790,572025879736934455),(1791,14160724053),(1792,14647043587536429703177),(1793,124257968168997),(1794,17531453733450004876681220),(1796,572024229798355023),(1797,1040449725516660871),(1798,1278005),(1799,572019281391763503),(1800,8523726907),(1801,31434395815932269334568977),(1802,7933045790086737297440),(1803,4161118240),(1805,68726725271643),(1807,122060556394709),(1808,3320765255823988760622),(1809,508967238012370989),(1813,1157565307067269232),(1814,30829748429675369062522886),(1815,88520953921552),(1816,4612235519711716900941),(1817,222109872152620),(1818,572010482681323537),(1820,572019281995743291),(1821,1639378441399410732),(1822,11275214897),(1823,554003234286264358),(1825,31435871762645741338026025),(1827,8523364153085176357047),(1828,468430992672546863),(1829,50583239729157),(1830,508963937866612781),(1831,53330475032593),(1833,508963938873499696),(1835,77077323003648562936610950),(1836,30240126607365),(1837,100066027552821),(1838,12282175528),(1839,441403896880578610),(1841,247727118711201797),(1842,1946361878),(1843,12839492374438441771036),(1846,1013431426824650909),(1847,123709890871453),(1849,10268082216),(1853,1319596477093814276),(1854,572024230469156911),(1855,69827176546359),(1856,9335047906772287815708),(1859,16980582625),(1861,1819524076029780000),(1862,126451958292585),(1864,508966138500743185),(1865,8301759996829528211484),(1868,138544975421525),(1870,138544975372373),(1872,25692699257127271980384260),(1873,123709890199580),(1874,30240126869509),(1876,68726725247027),(1879,572019282331631663),(1882,508966138500743209),(1883,633902377325937933076073472041),(1884,139103322218702),(1886,12483657775),(1887,69826371108897),(1888,53332152868889),(1889,4685909891720541560857),(1890,1315080230934831108),(1891,508966138500735024),(1893,76171182090807096301387908),(1895,132504910110884),(1896,139104396042404),(1897,633902378470176563582182523036),(1898,65894131933376791251583111),(1900,8486466154740724072582),(1902,16711491608),(1903,797199263834374224),(1904,76171182140351087295832212),(1905,37782363340203724858834988),(1906,508960090381033489),(1907,77380661380295732351074477),(1909,11073413173),(1911,4169459613798484017169),(1912,102266461036689),(1913,37480242588286357860892700),(1914,1153060607928680605),(1916,1085491219885859022),(1919,572019281996005431),(1921,69518843010058866641059864),(1922,1315105520574857220),(1925,15502729255),(1926,53331213230105),(1928,124258304303237),(1932,110621398472192531379150926),(1936,127005875380399),(1937,140754603188429),(1939,1148557009375469774),(1940,9335061429123893952540),(1941,140203236188335),(1942,1008892084880678937),(1943,117108257234996),(1944,139104060399773),(1945,1080990367828746281),(1947,594274089346039146732810502280),(1948,2751668241),(1949,238716070226083844),(1950,1153060609606656157),(1951,591805162583386717836973244549),(1952,9445881507354093650080),(1953,572013781216305193),(1955,9187518942350196416553),(1956,222854899623056136559195734025),(1958,626465972009548977187404972164),(1959,626465972009548977187404972179),(1961,4169401049959085973511),(1962,4169459609948582707241),(1963,508967237542551593),(1964,1819516376025833504),(1965,122608030015634),(1967,3837251556495415623687),(1969,4464575966839121977352),(1971,85768417288277),(1972,391843406298685448),(1974,16980582496),(1975,27203967257159742553391108),(1976,4899151889),(1977,77380661380312225092722871),(1978,139104060465372),(1979,119860794826897),(1980,508967238012108845),(1982,38085258954455229361668140),(1983,29140413915141),(1984,1157564207623544996),(1985,85772108308513),(1986,127007083323527),(1987,436891499951816733),(1988,22541666271249),(1992,140204444541135),(1996,139102516387987),(1998,1040442028197036164),(1999,69822142816288),(2002,572010484829167641),(2003,140754468757724),(2004,1819484488779169821),(2006,5963285945831363328468749115490313),(2007,76473745587104629921317032),(2009,124259579633797),(2014,10469777441),(2015,69827176570927),(2020,129756533653668)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2608124 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x344e1bb8bff1c15 0x34562fc81f912a5 0xd342b1819912a5 0xde41d9897d0b8e) (w 0x161c2c281f90382 0x24720e0c55d0c02 0x1df41dc43799f3e 0x346e37287ee8efb)) (q (w 0x3d1c4064d258386 0x23841a583d6901b 0x307a1ebc55d1f66 0xbcc43d48e188c6) (w 0x205c7a3884a9a67 0x157468b8150902f 0xfe42234d41800e 0x111c6a080b6888f))) (q (q (w 0x111e29b855d02a2 0x9ec0108c410fed 0x15746928011068a 0x443fb4d418386) (w 0x341ec81c31a8f 0x15742718d251a82 0x138e5fa890087b3 0x111c3cf8a1b0c15)) (q (w 0x9c0108aa7088f 0x17246028c910b4a 0xafc0e18f4d02a2 0x111a3cfc55d1a4a) (w 0x158c4e785a504da 0x1e7c51c80230052 0x100424f8f4d08c2 0x2b2c0df82b30766)))) (q (q (q (w 0x34940a885c90b12 0x157415881c3057e 0x24ac71e860a8053 0x299c0fc89530b4a) (w 0x15740a885c90052 0x210a014c1c3057e 0xa20dfc48f1e8e 0xf6415f81bf119a)) (q (w 0xa60e18d250022 0xafc4248f0d1025 0xf661598bec837f 0x23340df8cf50bea) (w 0x4401488610f96 0x34942ae81510386 0xa63f882c10fe2 0x6fe15f880d1085))) (q (q (w 0x32223c2bf1f5d 0x19b43388a2f1f66 0x28b42fc81f912a6 0xafc32382b108b2) (w 0x2182247c55d0386 0x70c6928011037e 0x6fc466848e837f 0x70c01482c1088e)) (q (w 0x1fc4692855d02a2 0xa63f88d251aee 0x28e41428461183d 0x199a0a8c55d0562) (w 0x3dc43d541bf8d5a 0x1f1c4228951016e 0x3c845368243037e 0x196422f899303fe))))) (q (q (q (q (w 0xb042ae85bf0772 0x66c0108c41004e 0x32440e18c050432 0x127205bcd2506e2) (w 0x1624323868f0566 0x2b2a0dfc55d0b0a 0x16242c281bf07b2 0x279205bc55d016e)) (q (w 0x35641398a6703f2 0x296c1b884930772 0x157432382af0566 0x29941a486c50386) (w 0x1ad20dfc0b70aba 0xee2121c273193a 0x1ab429942858692 0x190c4a981fb0cc6))) (q (q (w 0xd345e2846107a6 0x90c49b8285001a 0x70c1588647055a 0x161c5a281bf016e) (w 0x15742c283711492 0x2b9c3458a668487 0x158c4a9815103f2 0x54632381c30aba)) (q (w 0x279456581f914cd 0xf4c3fc86ad18ae 0x90c3238bed02a2 0x70c2ae80b7037e) (w 0x346a05bc7f10052 0x54632381c30d5a 0x54442e80110d69 0x292c0e182c10c8e)))) (q (q (q (w 0x274460f41518c8e 0x1fd40bb885c837f 0xa405b81508387 0x12bc60f40b78fe2) (w 0x319c3fc41518cc2 0x1fc415f8029016e 0x2de5cb8e8a8053 0x2ffa121c43d0aad)) (q (w 0x149452f849d0c7a 0xbdc38842ad86e2 0x1f740bb87de855f 0xf665328b7a8567) (w 0x1432223c0fd1631 0x111c70a448f99f6 0x238c61044478832 0x178c1b8858a895f))) (q (q (w 0x182e0bb8e9c8b13 0x1141d386151799 0xa6c52d8bb5047e 0x23da30ac55d0052) (w 0x13ec6a24661961a 0xa0407082988d8b 0x120407a82ca8f3f 0xc2440340f59b66)) (q (w 0x14360b9850d0e22 0xe9a403c2c50fdd 0x162e1d2858b024a 0x267407e819d174d) (w 0x299c30a480d9946 0x1574014829b0c02 0x2e2c15548138c8e 0x17e4300492b854e)))))) (q (q (q (q (q (w 0x17b461c495183f2 0xd8e1b183929327 0x1fe41c9ce870dc9 0xa0e1418bc4939f) (w 0x27463dc89cf1485 0x308406d8a710019 0x2f1206dc45911ae 0x28fa141c283022a)) (q (w 0x33024f2c0290536 0x242454f4a1b88b6 0x1ee41638210945b 0x28be46688008423) (w 0x3d5c4e84a678422 0x3b743f687f30b92 0x274460585e30ffa 0xb1c6bb8d1494db))) (q (q (w 0x339c5ed4a9f8aba 0x30141e882c712a6 0x3b7440083b90b7e 0x29b43dc8a670422) (w 0x254e4e88c0b0aba 0xee44c281d90d69 0x302c323861507fa 0x274429b8edd0aba)) (q (w 0x257a4a9ca6712a6 0x14c448f495f88b6 0xa6c32c881d0a6e 0xedc54f86710052) (w 0xb1c4af88010c8e 0x299c10889530aba 0x27446058edd0f72 0x57417882b28a63)))) (q (q (q (w 0x3413d802b004e 0x2074338853108c6 0x257c4008659153e 0x1854163836f0fde) (w 0x84476e829b0c8e 0xedc3dc8a670052 0x2744605855d12a6 0x7f41448c1e804f)) (q (w 0x19647a685f908b6 0xedc014829b1aee 0xb1c400855d076a 0x302c3dc8a670422) (w 0x1d24003800b13a2 0x254c1db855d004e 0x9e014829b1dba 0x7f406d8f4f0511))) (q (q (w 0x2a7c13985f90ce2 0xed41db8a671aee 0x2744605855d12a6 0x3b74014829b147e) (w 0x1ee40138647058e 0x28e4064834c81b7 0x18442b18c05005e 0x191c68980db0d6a)) (q (w 0x302c0138a3f08be 0x299c4a983b50aba 0x14dc76e80290536 0x140c0af402793a2) (w 0x36e28087de8193 0x23820aec2c513c9 0xee400686590502 0x204c4c28f850be2))))) (q (q (q (q (w 0xb142ae8c0b1e22 0x5740e188cd1aee 0x1432108c6470d5a 0x285c42a82e905ee) (w 0xa43b788031796 0x11fc5084289804e 0x1a2c34880d50196 0xa042ae8d590bde)) (q (w 0x7642f289628197 0xff406586b51696 0xa6c0068bb50502 0x32e2ae8f110052) (w 0x32c51684070f79 0xa24427855d1816 0x191c16280270a6e 0x32e3f782111002))) (q (q (w 0x1fd206ac6151565 0x2eda108c34f13ba 0x84406a428999de 0x1fdc16280270052) (w 0x32c52587ef0c8e 0x32e3f7815d0c8e 0x5761858b5d0651 0x84622e863d05b9)) (q (w 0xb1e1b789090749 0x118e40082f90fc1 0x18f423982c70421 0xd0447e847c8423) (w 0x1122108c21106de 0xe7c1d283cd00ee 0x191c34f829c858f 0x84432382c501aa)))) (q (q (q (w 0x162a06ac7ef0196 0x3d2108c043009e 0x4942c240f58686 0x11ec240863d08b6) (w 0x3d47ce8c9b0d9a 0xa6c06580d51996 0x32e3f782c50052 0x158c33686110d69)) (q (w 0xa4c14b8d59183e 0x3562ae864708f6 0x3d62f1893703e5 0x49632084750865) (w 0x7ce24082971921 0x119435a81250cf1 0x116c07a81f3068e 0x2acc06a86390c82))) (q (q (w 0x3d651e86470aba 0xdd422d893703e5 0x161a14eca3d01ea 0x14c14e855d01aa) (w 0x342a06aca3d01ea 0x116c0fc847b052e 0xdd402989371476 0x319c665855d05ba)) (q (w 0x342a07ace8703e6 0x11ec14b8293037e 0xa4e394815c837f 0x9b4149817d02b9) (w 0x6fc320847508fe 0x16341fc854f02c2 0x2b2c5598c65076e 0x3a1c62b880301ea))))))) (q (q (q (q (q (q (w 0xb740f983471212 0xb1466580290aba 0x3563f780d518ce 0x180460f81fd1781) (w 0xa6c0068add0502 0xa4a07ac55d0052 0x9b40508f370e46 0x157448480270052)) (q (w 0x2d4391815c837f 0x6fc0ca85630436 0x16346db89090806 0x11cc49b8a5f01ea) (w 0x200c2ae83d712fa 0xa435385490a96 0x139463382c5004e 0x191c27984f509e2))) (q (q (w 0x20040c18f8081eb 0x167c12b82f903c2 0x211443587e100da 0x191c2ae802701ea) (w 0x11cc1488c1e82bb 0x19bc3388c050ac6 0x2b0440b41958aba 0x1b47b441bf9e8e)) (q (w 0x6fc424886103e7 0x5cc0ca80270052 0xa0460f41bf804e 0x6fc6318459001a) (w 0x574605868f0d16 0xf5c07a86b5058a 0xb143f68647032a 0x7fc148815082bb)))) (q (q (q (w 0x17943088c030c26 0x118a0a8cb4b0aba 0x191c66881511816 0x35407a815d1aee) (w 0x307a0aec7ef0196 0x7f4140845d1782 0x178c6db8601001a 0xa6c40782950772)) (q (w 0x6562ae80270052 0x65460585e302a1 0x3d416286470d4a 0x1ad47c8893682a3) (w 0x5442ae864712fa 0x57428084ed09fe 0x32c3f780d501ea 0x3d60be824281ab))) (q (q (w 0x15740e08f3f1d95 0x200440d87f882a3 0x3d1c428415d804e 0xb1406a87ed02ba) (w 0x5cc0f9415d8fde 0x9c0ae886b10c2 0x1fbc16287ed0052 0xeec2888ddc82bb)) (q (w 0xba42a182f70652 0x133412b81511832 0x2124421884102e6 0x9c400815d108a) (w 0x3543f680290536 0x5463f782c50196 0x5764218ec31081 0x21520cacf4710c1))))) (q (q (q (q (w 0x5740ca81771e8e 0x5440e188cd1006 0x3543f68029004e 0x5463f782c50196) (w 0xa6c0e085c91cfd 0x354400864b0052 0x200c74382c50196 0x5463f7815118ae)) (q (w 0x35620aecbff0939 0x32420cac493146e 0x2f140dfc199050a 0x6520e0cf911856) (w 0x1a3c0ae81c106ee 0xb1401381271492 0x157432380290536 0x1a34367860082bb))) (q (q (w 0x368c1408461183e 0x191c64e81bf001a 0xb14014829b055a 0x18020cac55d18d2) (w 0x307c367866303fa 0x347658281076a 0xa414d87430aba 0xed44a885c68383)) (q (w 0x7040cc81bf0ac6 0xab463481950926 0x15740ae86b50e86 0x191c16280290536) (w 0x5443f780d50196 0x57612b8de682a3 0x202442489d71089 0x1a220cac029004e)))) (q (q (q (w 0xc2c58c80ff03c6 0x21540f481bf82e6 0x302c0b98f470b92 0x191c3568195004e) (w 0x1fbc16280cb01aa 0x54446688030052 0x70632888c6832b 0x191c35681950ff1)) (q (w 0x1fbc16287ed02a2 0x1fcc0df87ec82a3 0x300c0cc834d0776 0x302c2e48611180a) (w 0x200c01482c5004e 0x319c3fc86470d4a 0x54406a87ef0196 0x2d4459989788197))) (q (q (w 0xc2c1748f9f15e6 0x17b4296897481ab 0x65669d871e82a3 0x6fe15081030669) (w 0x351a0e1c5d11b81 0x3ae42ab41e38516 0x38b410f814a8437 0x2634121c56b033a)) (q (w 0xbbc09582e50206 0xb2c0e681730616 0xa6c2ae88cd1006 0x35dc093828b0052) (w 0x1ab43fc80270196 0xa1c3be40278c8e 0x32c01386e48053 0x32e07a8f40804f)))))) (q (q (q (q (q (w 0x182430783bf1bf1 0x15540bd850881eb 0xa1e1db83b30a9a 0x1fc2149c0270ff5) (w 0x1cb40d842959bfa 0x33bc38141b18682 0x1954767429d8772 0x2f4a156c437067a)) (q (w 0xc144f042c5834e 0xcd62808c288597 0x28c41a1c9371825 0x22541fe897486df) (w 0x14442a043758a5a 0x19244e543bf881a 0x2ca1ebc6950c46 0x13fc23d44339a2e))) (q (q (w 0x39c49e446381ce 0x11ce31c847c88cb 0x32d223ac0630259 0x2984144447d86ca) (w 0x4c4700812a8a1b 0x1c446418e1a8a63 0x163636b80728b17 0x1fba2cfc30b1159)) (q (w 0x10ec49045e381e6 0x13fc1a384808be3 0x14ac6a945f981ce 0xa043f74601876e) (w 0x184626185428503 0x1832079c0f302bd 0xfca309c5d3163a 0x26021f9c3550b2a)))) (q (q (q (w 0x18566c788910aee 0x1fba311c29703e1 0xa643f7418d831a 0x3de14580f68533) (w 0x1fba077c0ef0fdd 0x3843f740dd81ba 0x3a607487ee81c3 0x1fba14bc2970fdd)) (q (w 0x9f43f742b98572 0xa4614887ee84fb 0x1fba13fc27f0fdd 0xa2c16841998332) (w 0xb3614582cc85a3 0x34a0cdc28b0335 0x2a143f740d38516 0x198e54487ee8cab))) (q (q (w 0x1fba336cb0b0fdd 0x2c843f7466f96b6 0x1a2e45e87ee8ce3 0x1fba346c8fd0fdd) (w 0x26443f746919756 0x1ab61458cc28d4b 0x1fba366cbaf0fdd 0x2cfc3f746cf9976)) (q (w 0x193e32787ee8e07 0x42394cf110fdd 0xa2c6e640118516 0x1d2614589b88e87) (w 0x1fba3b7cbb90fdd 0xb743f7477d953a 0x11fe23f87ee85bb 0x3482349c28b0d25))))) (q (q (q (q (w 0x1de43f748098516 0x6460c887ee8ef3 0x1fba134c28b04d1 0xa2c5cf479f8f3e) (w 0x204e5a587ee8517 0x1fba092c1250fdd 0x188c3f740f381e6 0x5400989268c47)) (q (w 0x215c01388528fdf 0x9ee2ae827a902f 0x1a1444583ed118d 0x340c562481d8c96) (w 0x22562cd88f490af 0x22b60ef8a79072d 0x381245ec0e30dd5 0x238613882a91b96))) (q (q (w 0x16d431383cb0ad1 0x263418788e08797 0x2552470c187030a 0x34645cb48fd849a) (w 0x3382484c91d1dfe 0x2c7471049219bc2 0x36943048e1b05a6 0x192c7188a73156a)) (q (w 0x1a74462869a92a3 0x205c0bb885e918b 0x395c6b6829c92a7 0xff41d986670a4e) (w 0xa764bf86a30c3e 0x190e32f827f0c85 0x29fa4afc27f0531 0x155460d8cef14c2)))) (q (q (q (w 0x18f449e49638a4e 0xea4023868d05ba 0x32624bac76f073e 0x11646eb8aaf018e) (w 0xaba4bcca450a4e 0x327c5fc42af85d2 0x18f4618498186d6 0x1b224c8c36b092e)) (q (w 0x29f24dcc4551ebe 0x22c22d4c5a91bda 0x13a443649cb9852 0x116458749d18a46) (w 0x277665e884c93af 0x4824f0cb9d180d 0x2eb424d49e5818e 0x284657e8121193a))) (q (q (w 0x13941dc8cdd1175 0x340250bccbd09e2 0xd0449e83a11ada 0x33bc5d6852508b2) (w 0x32f427884e50772 0x13dc5d64a17942e 0x162c5344a3789ce 0xa9c2bb827712d2)) (q (w 0x222c55a85d70556 0x14ac34a458b8b2a 0xa0450849698cba 0x17d46834a118c82) (w 0x28f609a849c9477 0x151a2b6c5270ad9 0x28fe3fc841f1362 0x292603d81190279)))))))) (q (q (q (q (q (q (q (w 0x1c12390c7210f05 0xf162368471078a 0xbcc17880db10c9 0x1c1602c81e081b7) (w 0xea2525c5eb0ad1 0x184c4f94a679726 0x8ac117898c94db 0x1674124860d045f)) (q (w 0xf413c810e94e7 0x165c596895b0556 0x1c2c41486dd034e 0x224c4b346dd8616) (w 0xf342834967991e 0x29f617f87e094f3 0x37020dac2490369 0x1d7a542c66915e2))) (q (q (w 0x224c22d863d0682 0x36a3afc967191e 0xf342248cd10036 0x1f7c17f886481b7) (w 0x6d4542860e92cf 0x1e6c1df841f04b2 0xbb43f187d50fca 0x107c6df425985fe)) (q (w 0x96443d87b30fd2 0x1f5653e886e84b3 0xda4518896704b2 0x36e25f80db0742) (w 0x1cb42788cef1da9 0x3403d89b70682 0x9663af8b2f191e 0x1f4a1b4c42d1611)))) (q (q (q (w 0x28c43b8496785fe 0x36e03d80db06d2 0xe8451884ad14f1 0x4641b6847d093a) (w 0x265406d436980f6 0x63c05040db86d2 0xb8c77881f10166 0x1ae453f81390636)) (q (w 0x12b425984b10c7e 0x14c026844912fa 0xe9466883cd14f2 0x36c15e82fb090a) (w 0x31e449e86550c8a 0x323c006825900f6 0x1d7c23289b7165e 0x129c3ff404d8682))) (q (q (w 0x13423283f51462 0x1ec1d2875f136e 0x1d7c5978c8f001a 0x3403d83a90682) (w 0x1d7c5978341191e 0x28618f83a8809b 0x1fe4059cd5b0a8d 0x10fc20384bf08ca)) (q (w 0x323c59780a10886 0xd04026875f136e 0x1edc4ff879a809b 0x1ecc68787ce8143) (w 0x1eac68787c681b7 0x5ac2a341398fc2 0x13417f80da82d7 0x13ac09c80a100ae))))) (q (q (q (q (w 0x10fc221842b0772 0xe7c02b8407079a 0x12fc0268341074a 0x36e17f87d88143) (w 0x12c449e88f9183d 0x311c0ec850708b6 0x120c00d8cd106fa 0x20f209cc5370142)) (q (w 0x252c09841d991da 0x31cc17542598a8e 0x96215eccb30682 0xaf43e7825982ce) (w 0x1341a087d305fe 0x9643e242e3897e 0xd0409c82e30fbe 0x258209cc4bf009a))) (q (q (w 0x4e43ea825989e6 0x22c391813085c7 0xbee2ae8c2e85d7 0x7be6c281ef0335) (w 0x1892175c05705d5 0x2e2058c5550162 0x23c05886190a96 0x7bc2b48a1905d6)) (q (w 0x10fc66f8213009a 0xbec1be83ff0682 0xb8c3b9872d09e2 0x9a449e408f8142) (w 0x2c61a08087003e 0x1dcc058808f0f71 0x21ba047c04d05c6 0x285c3f082bd05fe)))) (q (q (q (w 0x1ffa047c139011e 0xea42b486170c8e 0x33fc1a0801f0056 0xac3a184988057) (w 0xae22c8cff009a 0x2f2c1f582ad0335 0xbfc3f341399d9e 0xea4010813910fe)) (q (w 0x12b42838a791d9e 0x285c1b582bd0056 0xae04780a10682 0x1872047c08f0ffd) (w 0x319c66885b30d56 0x3b641be839d07fa 0x284015808f004e 0x1dcc283402b8682))) (q (q (w 0xa2c31e807d1562 0x2024349893d16b2 0x1341a0802b000e 0x11747d980f68057) (w 0xac23c84810c7a 0xee2015c04d0682 0x34558807d18ee 0x37c31e845b0d5a)) (q (w 0xac1a084791272 0x342158756811f 0xd0422e83b90d5a 0xee42158c3e8143) (w 0x284458893c81bf 0x23c27f84ed01be 0x299a050c3410056 0x23c27680a10162)))))) (q (q (q (q (q (w 0x32015c3410056 0x286c31e80df0e52 0x1dbc2f188e9127a 0x32047c3410056) (w 0x2861a0802b0ede 0x2c606f8437075d 0x37e394863d0d15 0x37c1a080b10141)) (q (w 0x5ac3e340a18056 0x1eac380880e8163 0x101c05880b30fc2 0x12fc396808f009a) (w 0x37c00683af0886 0xd0401584790ede 0x188a059c0a108b6 0x14c0598a4b0c36))) (q (q (w 0x37c00683af008e 0x28422d893d0ede 0x1eaa029c3410056 0x2c409881631ab6) (w 0x14c1d28057080e 0x12fc396808f009a 0xebc221845b08f2 0x1dbc06f80a1001a)) (q (w 0xee2015c3410056 0x14e31b865d1562 0x1ee2047c0510e69 0x1343dc40a1944a) (w 0x2ce00d87f68163 0x3206fc2ff0f6d 0x38667f86cd01c2 0x17341ad8a530911)))) (q (q (q (w 0x172c46a40f78a22 0x1aa461d41398a26 0x5ae20d85fa82c7 0xdba0f7c50f0c21) (w 0x33bc2a6421386ea 0xa2e677897484d3 0x3de2156c03f1b11 0xc34707425384a6)) (q (w 0x254077815e857b 0xbae5b6877a85c7 0x209217dc41915d5 0x10644d1431b87c6) (w 0xd6e2058606863f 0x158c1958183124d 0xdc41dc43698ac2 0x359471f436f8b7e))) (q (q (w 0x266a1bec5cb0c26 0x1ce4515439d8a3a 0x2d9434287070c52 0x2c741108e3e8753) (w 0xf8c1038e52875f 0xf360198786840f 0x127a224c5d71569 0x22d222dc461023a)) (q (w 0x11c222ec98d0076 0xef44514465865a 0x30f4006448588e2 0x129e20c8c888913) (w 0x149c3518b2304d1 0x139c5e4878684d3 0x3d7a258c4bf09ee 0x13dc48544b38b42))))) (q (q (q (q (w 0x1fdc33986e089cf 0x2eb451b890a89d7 0x243cc44f78cce 0x147614987fe8a0f) (w 0x28822a5c9b90e1d 0x33cc48885f30bda 0x2ccc36483788bf7 0x38441868d708c23)) (q (w 0x172c6438a871c62 0x293230bc64b05ee 0x1c7424e401f803e 0xabc3c1839c8c33) (w 0x2b343f6439d8cd2 0x18762668a068c37 0x11ba249c4930569 0x263a311ce7f0c56))) (q (q (w 0xdc45b465581fe 0x1bec32a89c1025a 0x20c201bc6c10de2 0x5dc43346739752) (w 0x27c419469390b6 0x1e2356c8351062 0x9c401b46fb86d6 0x1ca622f8aac8e03)) (q (w 0x14122f5c5eb0fd9 0x3a2a1d9c3b3076e 0x32ac20687358e82 0x5cc2c984cb0982) (w 0x2dc2a147578b96 0x242220ac60d082a 0x3a423afc17311fa 0x2c745bc441d883a)))) (q (q (q (w 0x105c0f783b1055e 0x1e820f7c64b02ea 0xe8220bc37716da 0x2a021e7c3d3079e) (w 0x234c3fd477394b6 0x234c0064799801a 0x1ece5f0869c8f37 0x123eac04d0fe5)) (q (w 0x2f943ce47e78b3a 0x1a3414c480f8fe6 0x3fc0818d869147 0x3782458c12b0262) (w 0xfb441448b79f3e 0x70247cce7f11ab 0xf0447f48fd8782 0xc341908aa3119e))) (q (q (w 0x7823b2c5cb0eca 0x1d4c49a49099f5a 0x2b542cd8487072e 0x40420c81731386) (w 0x121e26b881c8203 0x10f44d4481d898e 0x10c450d83b8887b 0x3ca05dc2bb0176)) (q (w 0x36ba057c4f5015e 0x9b411c84051742 0x25c04c878f10da 0x178c05d80af016a) (w 0x303c67e40af89ea 0x1ee205dc1fb012e 0x10162d582bb8572 0x77c3f98057152d))))))) (q (q (q (q (q (q (w 0x1aa43fe8257138a 0x10f41dc45ab8d36 0x165c2d585230a52 0x8f411f89d50ffe) (w 0x6740e38c15062e 0x1fd211ec7fb0fda 0xee404f84f901e6 0x149c29185290fee)) (q (w 0x1c8c488809702c2 0x10f6352815e862f 0x2d435280931601 0xffc24e4093812e) (w 0x27c3fb88bb0126 0x13d41dc87f50862 0xc5c21e84e909f2 0x244418a87ff012e))) (q (q (w 0x58411e82b513aa 0x9f42028723024e 0xd342b440938576 0x2e403b8235042a) (w 0x55421880a502a6 0x13e427a8c4b0772 0x25c003800b09d2 0x1462f87f680ef)) (q (w 0x1ff435385930ffe 0x51c4368a7f0976 0x3cc0ad87f51eb6 0x244418a809700ee) (w 0x1de00587fb0fda 0x143fb85271ad5 0x1ffc05785970fea 0x275404780450096)))) (q (q (q (w 0x1fec0498077056a 0x58413e87ed0e46 0x1fe410184050576 0x153a025c2bb02e6) (w 0x325c1dc85290862 0x48c06680d102ae 0x1ffa03bca5d001a 0x1fd404f809393aa)) (q (w 0x14402180af014b 0x1263fb80770092 0x122028c4f50149 0x1263fb80510406) (w 0x2d45bf80210acd 0x149c05385f31b8a 0x9b45ee40219222 0x26cc34e82031a2e))) (q (q (w 0x35cc0b185c70042 0x244417184e91cde 0x25405d8c350466 0x47408f800d01de) (w 0x1fe439180490a4e 0xaec09381730096 0xaec0b287d302c2 0x1260b287b88043)) (q (w 0x2fd43fc404b8fa6 0x3e0c79687c680a3 0x2963bb802080ef 0x1ea43d8809f0f4d) (w 0x2be4d887f8814f 0x2ee3ef801b19c9 0x121a066c3ad0a35 0x2ad2068c99b1bde))))) (q (q (q (q (w 0x12fc191899b0bfe 0x3be0b084070aa6 0x165c079c7770ff5 0x1ffc101811d8fda) (w 0x175c1ce411f93aa 0x200c55a82f701a2 0x1ddc3fd8323013e 0x27543ff80a517ea)) (q (w 0x19c2068c2b900a2 0x1fcc1938c7b0306 0xc8c445850b0666 0x3443fa84f50bc6) (w 0x12c02882030fda 0x29415d88030e46 0x34615c89d50ffe 0x1ddc3fd8323190d))) (q (q (w 0x346052880301a2 0x1494091c90d0771 0x54e4cf86af0a42 0x342058c890799) (w 0xccc0a185510fe6 0x12842908c930cb2 0xad20a1cea31002 0x51c16d848d1556)) (q (w 0x8cc0ad80dd0d4a 0x194477940dd84fa 0x1e1c66d86871122 0x1b4528812d0076) (w 0xee41ef8c370fe6 0xc8c0a180dd0132 0x54c3fe8a6504ae 0xb8c3fb88af0fea)))) (q (q (q (w 0x3444008ea30e9e 0x47c15d87231006 0x14402580490ffe 0x80c4ea87ed17ea) (w 0x1260b080a50572 0x1fcc1018b4f0fd9 0x200427d8049186e 0x299464e40a582fa)) (q (w 0x200427d817d05c6 0x26410180dc81a3 0x299405280d10772 0x13ec2fe817d05c6) (w 0xc0c5b940a59002 0x474194812f03be 0x1fb403389d50ffe 0x2943ce825b0406))) (q (q (w 0xad2052c04904fa 0x19c0ef819d138e 0x124194830304fa 0xb41d040d184ae) (w 0xa641b580bf01f2 0x1fec3648441142e 0x16403087f30306 0x29440ed876500ae)) (q (w 0x27a415a819d03be 0x3441838e330f3a 0x9f419482f50606 0x2943e981270092) (w 0x1ffc08e87ed04ae 0x221a016c20313aa 0x95c01688031202 0x200402482030fda)))))) (q (q (q (q (q (w 0x1cdc206835e805b 0x2df437881b509b2 0x82402c87650316 0x29440ed81df0026) (w 0x95c2ce8de705a6 0x6744f482b4814b 0x1fec6f38303014a 0x1fb43ff82570eee)) (q (w 0xb43fc820313aa 0x12413e829b0906 0x1fdc3a78092805b 0x1fca016c801005a) (w 0x112c3c040938056 0xcac5d683a2814b 0x1f4c2378f3107ba 0x110c06187f51342))) (q (q (w 0x1fcc576879d0056 0x15c02c806100ce 0x16cc098812b169e 0xe9a030c74f0fee) (w 0x1b43f9843f09ee 0x1fdc09886af00ae 0x1fb403087f90e9e 0x27543ff80490536)) (q (w 0x80c400802d0ffa 0x18635784e6805b 0x2fe419801b11dd 0x394c1f6824d1299) (w 0xbbc05b897305ca 0x1420c81730a8a 0x2b2433c40d18b36 0x3e622e878681bb)))) (q (q (q (w 0x254a08ec6a91915 0xa8c08b411f9a12 0x50e3548ace822f 0x22f20a9c52d1321) (w 0x164c402407f80fe 0x80e3548c5882af 0x6d2119c34514cd 0x9c5aa41b58b26)) (q (w 0x8f601387fe846b 0x32a15dc5991c85 0x8941d740cb82fa 0xc1e01388c485c7) (w 0x1fb20e1c5d30385 0x9943f642c98592 0x99e13387ec84cb 0x1fb20c6c18d0fd9))) (q (q (w 0x9ac3f642bf857e 0x98613087ec84d7 0x1fb212fc25f0fd9 0x22c3f641e783ce) (w 0x23604687ec8117 0x1fb2040c0810fd9 0x1f43f6407580ea 0x6e60dc87ec80fb)) (q (w 0x1fb20dec1bd0fd9 0x63c3f641bb8376 0x64e0c987ec831f 0x1fb2043c0870fd9) (w 0x7c43f64315900e 0x7260e681c883e3 0x71a0e2c1cd0389 0x7340cd41c7839a))))) (q (q (q (q (w 0xb3e0e682ce8337 0x242136c1cd04d9 0x7341684091839a 0x7360e682cc85a3) (w 0x1592166c2770db9 0x8640cd43178bd6 0xe9210cc5650ac2 0x8ec0e2439d811a)) (q (w 0x15658e80548747 0xa3a1d7ccab10f5 0x7c21e6c12d0026 0x3a821ffc26b0376) (w 0xf0c19b44058c66 0x64c006443188de 0x1bcc76286be8887 0x12366f68ccc890f))) (q (q (w 0x23da25dc9db0d91 0x134428a85390c26 0x9840ff44d98c96 0xc0c444e784ce) (w 0x1b2c363810f0de2 0xa3c48e82e505de 0x9c415282a7035e 0xa9e04683a6835f)) (q (w 0x226227bc6a11219 0xd1c2b445678b7e 0x304c3fb45ab8b6a 0xd6a1a3c4f1068e) (w 0x10405c435b8b9a 0x1d3c3724041817a 0x1f3c00d87c28173 0x4400d811e817b)))) (q (q (q (w 0x28b41ae40118906 0x341c2ae85f507f2 0xd141d2435d86d6 0xe401e812c89e3) (w 0x12b40638480807b 0x1f404383b9001a 0xe7c1d284370856 0xe7e4718c28818f)) (q (w 0xe7c5ef84ed0461 0x1f4006423193ae 0x11641094087810e 0x18c459c869c8427) (w 0x69c5378b070b92 0x10de1a586628857 0x28a2256cbf3180d 0x21aa2dfc55d0326))) (q (q (w 0x301a2f9c8450056 0xd722fac36d0086 0xfac0cd45ff91a6 0xfae19e86d88337) (w 0x184e5fb8b5f1afd 0x28d2338c22b1c59 0x2e0407046879be2 0x140465e46d988b2)) (q (w 0x1d3e35a86468e6f 0x12b210cc63d0431 0x8c00f44ad88b2 0x1d9600c88ec803f) (w 0x34e23c0cc0110d1 0x1e3e1278b770dda 0x1e9e17482f708a9 0x1e060ce81a70f01))))))))) (q (q (q (q (q (q (q (q (w 0x11223d4c1bb14b5 0x86423c4449861a 0x16542f942198682 0x23222f9c8690b1e) (w 0x283431244ef89de 0x6e468846258bce 0x12fc4df87868f63 0x69c50147ed9192)) (q (w 0x11844688488900b 0x201e5948f268913 0x22f603582551ec5 0x2cc2410c5251041) (w 0x11b43c38d350c5e 0x234675c88c8918b 0x204219415182a2 0x28342444081800e))) (q (q (w 0x25fc75c840306ea 0xdd61348a370a4e 0x17ac201ca8318d5 0x12262ca88c48867) (w 0x23162d987770321 0x180408e88a51df1 0xa1e2178286914b 0x32e2477c5eb0ad1)) (q (w 0x32480c52705aa 0x4d465f48db91b6 0xfc4662833f0a12 0x10fc29382a7011a) (w 0x25da153c17b0f76 0x13a41dc8bad0bce 0x149c485cc2709f2 0x24dc2da88ee921b)))) (q (q (q (w 0x24d64d78136924f 0x283a49cc5e11676 0xee42f781ff031e 0x1a645b0869b0cbe) (w 0xd2456445ef8aba 0x24020cbc5c3032e 0x11640a7869b07fa 0x2e8434c43498a4e)) (q (w 0xbfc3f145c382c6 0x10bc77342ff90ea 0x3f44538d609297 0x2014155834f0b92) (w 0x229e29381a71d6e 0x139627285230aa5 0x18cc2298f7f1821 0x16dc6014453910a))) (q (q (w 0x99410e4523831e 0x1fc204bc18f012e 0x63c2b142659cba 0x1b247ac418f8b82) (w 0x270c60e80d0910b 0x1ca068c1e90ffa 0x1b4c06888491a0a 0x4c43f78035090e)) (q (w 0x195c33280a10f72 0x28635d87f517ea 0x151a068c7531691 0x1fcc3fe84191d32) (w 0x1fe405087f517ea 0x2863f884db04ca 0xd6c10382e511fd 0x151c25185db0b9a))))) (q (q (q (q (w 0x2f5c0f484191386 0x1fec3fe848784e2 0x6ba2edc6bb0fe6 0x1b4e1388bd70646) (w 0x199424185db0ff6 0x9c45eb81ae8bb7 0x1fd409385da929b 0x254e1028e4c8bb7)) (q (w 0x176e37285db0141 0x4c22784a70731 0x1d94476847108de 0x176e2ed87f8894f) (w 0x218442186d3090d 0x49c00282f310be 0x248450244878d76 0x1064037816b083a))) (q (q (w 0x215442780f717ae 0x49c243884110a6 0x176c3fc86bb04e2 0x169444c406f8142) (w 0xfb4243c607083b 0x151c25184bf12e6 0x1432281e91386 0x1bc73945db8832)) (q (w 0x1b4e579888480df 0x1aec33e85db1001 0x22163fe806f00a2 0xc6a40dc81b0f71) (w 0x2e8c3de81e905ee 0x206c3e5817303da 0x1fcc050806f110a 0x388c1e388fe83db)))) (q (q (q (w 0xc2434e85c90c0e 0x206e2858303060a 0xd3c1ad875312e5 0x3f433c849d0b4a) (w 0x12fc33e84830256 0x5cc4e184a30a16 0x399406848858cae 0x213c080835501ee)) (q (w 0x270c2518859110a 0x19a41ad40d182e6 0x134435c81b712e6 0x270c25180d10cca) (w 0x214c42a8ad502e6 0x19f40f688410f86 0x191403780a10d76 0x31fc5f0849680df))) (q (q (w 0x28634c869b0c72 0x39ca037c06f0ff1 0x3460378cad0dca 0x23ba07bccad00dd) (w 0xee2080c5a50656 0x1a8459486011e46 0x7b61778b1a836f 0x37ba442c0f70dc9)) (q (w 0x144b98b870202 0x151c2a183e3199e 0x1243df4101899a 0x156418b492182e6) (w 0x25de5e78b370656 0x19f440080510201 0x3de06880f7110a 0x8da080c5951085)))))) (q (q (q (q (q (w 0xa62442c2f3195a 0x1264320863d13f2 0x209438888cb01fa 0xbdc2a3850b07c6) (w 0x13341748543199e 0x8dc26d8b0300a2 0x22142f585fd036e 0x5dc0808d08836f)) (q (w 0x27d41c584228203 0x92c11082a51d52 0x209438883090652 0x333c17b854707c6) (w 0x88626682e90a86 0x8dc26d8b030f22 0x3dc44281b70202 0x1be03785fd01a2))) (q (q (w 0x1fd2068c4a51cbd 0x1f92037c7f900de 0x31142b683031d26 0x2004351861f110e) (w 0x1bc04f87f705e2 0x40604f87f681ef 0x1f6207bc2f301ed 0x6de41e82f1188a)) (q (w 0x154a1c5cc451001 0x187c4bf84fb07f2 0x1ba1fcc5270d46 0x170433a438b8716) (w 0x1a8c32b861f0bf6 0x129617887e88847 0x1bc0db838b0846 0xb9439886c0836f)))) (q (q (q (w 0x311443d838b894e 0x1aec1388bd705e2 0x108c1c587e48847 0x1aec178827117ae) (w 0x6de03781b70ff6 0x32e35184fb0195 0x29c06582f10175 0x6dc3e288011ee2)) (q (w 0x3dc037809f0c8a 0x19a46a140a785e6 0x3a0205dc59106b6 0x212c29b88df05e2) (w 0x29e03780a705e6 0x25fc2b683fd1479 0x149c40086a30c3e 0x17243f687be8197))) (q (q (w 0x187c4bf84db07be 0x181a07bc7cf0d46 0x230c2d28165090a 0xf7c2e48675097e) (w 0x187c4bf88df09b6 0x6de29b86a30cae 0x6dc1c5c4db1079 0x17244df84b0836f)) (q (w 0x2004211c97f11be 0x1aec06580f7036e 0x136c21188388197 0x1fec35d80cb10f6) (w 0x29c037809f0fee 0x3de0538e728197 0x117c1bd8d3f1415 0x6de1db83b50cba))))) (q (q (q (q (w 0x7fa1bdc4db0fe1 0x5f43ce425f84be 0xe04334846a876b 0x256430686090c5e) (w 0xc845be85cf1c92 0xe0617482f70646 0xc2419185310e15 0x74e0e9870a876f)) (q (w 0x37bc07a44238e4a 0x293c05d8d5f0f0e 0xedc5798423064e 0xdec3fd82f705d2) (w 0x88c0e940bb8d76 0x1ff20e9caf30652 0x29c07b87b90176 0x29e3fa87f30196))) (q (q (w 0x1aa44008b691191 0x39b205dc06f014e 0x1aa430088a5050e 0x201c40040cb8a4e) (w 0x108e17980ba81ef 0xc5a298ceb911e5 0x18f421d811d07a2 0x180414389010772)) (q (w 0x149c21180a70d52 0x47605d866500de 0xee42de809d0439 0x2af434c818d0cba) (w 0x27629386a902c6 0x325c2f482e10631 0x1aa422f84e912d2 0x10bc65b418d8a4e)))) (q (q (q (w 0x1aa42f583cb0772 0xa1e211837a843b 0xf5a08ec11d0f71 0xb861dc84bf0bce) (w 0x358c222826b10da 0x9ae35481610e46 0x63413581d30ff5 0x74e14d85270606)) (q (w 0x74c55e82670139 0xba43e985270d52 0x29c08e82f705f2 0x2ec143842300de) (w 0x27c3fb81eb0fe6 0x3622037c7f500de 0x221c400409d8456 0x1d9472c8ad8814f))) (q (q (w 0x47631c84968177 0x1a8459484ef0245 0x2dbc4928e5a8247 0x2224179883d1652) (w 0x7ae1e7889883a7 0x28fc20f881b0a89 0xee449281ea84cf 0x30ac1f8849d0a5a)) (q (w 0x191409980d901c6 0x195c133879c8267 0x3b7c04042679002 0x2a434e84070b92) (w 0x3792040c365092a 0x2045ef83b9085a 0x195c04680950192 0x2bc13340819492))))))) (q (q (q (q (q (q (w 0x24cc45a83030102 0x2004099874901fa 0xa6c241864505e6 0x1ff40378265011a) (w 0x38bc13387968103 0x5e43fe816105e6 0x383413281490102 0x48c37240818ff2)) (q (w 0xbcc65687e8811b 0x204046c08d05e2 0x20404684c88103 0x18341f089968103) (w 0x2365be832112b2 0x2343cb858d1eb1 0x276c23784c11bf2 0x1fbc01a8aed08a2))) (q (q (w 0x4ac09882ef1a32 0x1fec3dc87fd05ca 0x96c777408d80a2 0xdfc33e808c8193) (w 0x1fe4040806f0906 0x14ac2dd829e811b 0x2ca449283b90cf6 0x1f3c091c4f70d42)) (q (w 0x51447d41338f7e 0x14bc295845f097a 0x195c59484bf0772 0x1fc440089db09ee) (w 0x4c43f7803515da 0xbcc24181330256 0x4ce17880510fa6 0x132c0a2ce7b1999)))) (q (q (q (w 0x9d422889db08de 0x99e3f7803515da 0x23604081330119 0x11bc26580190289) (w 0x48c706413388da 0x74c26482f31002 0x1bc4360408d811a 0x5cc731812b0caa)) (q (w 0x4aa0e9c7b9028b 0x74c3fc426b97de 0xdd2040c081011a 0x1da4134408d8d46) (w 0x3ae20e9c6e50c3e 0x243425242699652 0x1aa4613826905e6 0x1bc04081d30a4e))) (q (q (w 0x10fc15385548103 0x149c3548c2704d2 0x20604087f483a7 0x21d2134c2c310c1) (w 0x9a42c7811f05e6 0x32b4400411f8626 0x206040811f05e6 0x1baa04bc5c1012d)) (q (w 0x2043fa411f868a 0x8fc4b6869c8103 0xf7404b81ff0476 0x22c32b85eb03e2) (w 0x9a6040837a8477 0xa1e5d183e30909 0x8ea153c0811ce5 0x29204bc09704be))))) (q (q (q (q (w 0x353423783b90a5a 0x22c41b680fd002a 0x257c35281310256 0x1ee42f583dd012e) (w 0x34141bf879d00a2 0x260c3e940158cae 0xa9c03780150f72 0x1fe440082690102)) (q (w 0xf8c60e88f6802b 0x34642a182f70a8e 0x14426682e90e4a 0x20400a87f91ce6) (w 0x1314400401584d2 0x29673987b8812f 0x5cc11dc2870f79 0x1fe404b84cd014a))) (q (q (w 0x561898081002a 0x1bc04684db0539 0xe9c274871c811b 0x1104045833302fa) (w 0x25e04080a48117 0x97e263866901e9 0x37bc76386610c1d 0xa1e4e6856884d3)) (q (w 0x169430485cf04d1 0xba412d825f050e 0x136c04587a305ee 0x136c41b8abb0bd6) (w 0xa1a161c38b0a4e 0x97c13483338b4a 0x1e7412d82f705d2 0x22c3fd87230e4a)))) (q (q (q (w 0x200417c87d30bd6 0x1bc29380970586 0x20400a85fd011a 0x204656808c812f) (w 0x1ff40e987b8811b 0x1aa4485425f80de 0x27a424c42c38a4e 0x258c0b08b150896)) (q (w 0x97c3fe86a9184e 0x540378527012e 0x25e74680158626 0x97e00a82a70915) (w 0x136c3df80510441 0x25c00a8e730f8e 0x20412f8cad1002 0x14411087f884bf))) (q (q (w 0x136c40087f1024e 0x5404b84c9195a 0xa6204bc25f0102 0x14244f38c2b13ca) (w 0xb0c2f58ecf1422 0x136c29386a9184e 0x5404084c903a6 0x5604b808d00de)) (q (w 0x1fd400a8101012d 0x24942a885da802b 0x1fcc3e986570832 0x19f417882f31002) (w 0x1ff400a855d102a 0x2e42037c7f90922 0x1be037808185e6 0x244445f86410925)))))) (q (q (q (q (q (w 0x296c795855d031e 0x1a8c0a8408d8376 0x1bc00a86e5012f 0x339462286e482a3) (w 0x1be0a8806f05e2 0x5464c28bdf0771 0xdac1ce83450f35 0x1f3a0e9ccf5037a)) (q (w 0x9ea0a8c2f302a2 0x117c4c4800d0326 0x26140c783b903fe 0x33d40dc81bd0aba) (w 0x5cc00981308327 0x20f443781d90e02 0x74c0a8819305e6 0xdac2b5855d1862))) (q (q (w 0x5440dd8cf482a3 0x546040801500de 0xa2423082110019 0x29841b586fb151e) (w 0x54400a810103b3 0x202c5b7406f80de 0x2d1c00a806f0dca 0x1be040801500de)) (q (w 0x2062ae8c310325 0x540a8c7770fe1 0x17ac4e9419380de 0x25a41dc42118aba) (w 0x88659486a11e46 0x48212fc06f1ce5 0x14ac6548cbf0012 0x20544c383b9069a)))) (q (q (q (w 0xa6c2ae85eb0aca 0x54037819304be 0x284c1c440099002 0x48668c84cf17d2) (w 0x200400a80810011 0x20626682108013 0x7ec295831916c1 0xf4c2e383b903f2)) (q (w 0x17ac2b18317102a 0xa6c03780150aba 0x191400486650d72 0x88440040098326) (w 0x2403780810bc2 0x2045c887f9002a 0x263fc806f002a 0x2342040c4b51001))) (q (q (w 0x141c2c141938d46 0x117c0f889030632 0x7e40fd82150cba 0x171c1a68023050a) (w 0x158c2b2881507a6 0x149c2ae87770bd6 0x1bc004809703b2 0x3f42c14211802a)) (q (w 0x67415282a90606 0x7c4137863b0c82 0x8541a680230532 0x15944fc83d30b8e) (w 0x542ae85eb0ac6 0x149c0ec80970422 0x846004806f002a 0x84610881010011))))) (q (q (q (q (w 0x146460081e70439 0x2403780150422 0x6a425940098fea 0x3784695878680df) (w 0x106403781b50b9a 0x1fcc3fd82571eaa 0x79e00487f90ffa 0xcfc04d8d830061)) (q (w 0x224c4ae850303ea 0x2f0c5d6836507e2 0x30ac32b8d97093a 0x2bbc07a409b8236) (w 0xbbc17284c1081a 0x95c33285430a8a 0xf744d840f58b3a 0x14b41dc83bb01ea))) (q (q (w 0x30ac3e9809b0a16 0x2417887f10236 0x3dba04dc7fb03ce 0x3d42288e53183a) (w 0x4ac68c805915da 0x1ee40288b330262 0x167412b81770ff6 0x79c1bf80090136)) (q (w 0x5dc3fb87f90ffa 0xeac7be409b8dca 0xa6c0e640f591fe 0x26e00486450136) (w 0x10aa0f3c3591ea5 0x126424e8639069e 0x23246da8b1483eb 0x149c3518d310b92)))) (q (q (q (w 0x26c00485971002 0xad411f81c68423 0x842047c08f0d3a 0x3f40fa41c785e6) (w 0x1fea10ac8ab0423 0x40404d41c7838e 0x15b430f409b838e 0x107430441c78d46)) (q (w 0x87632283070b92 0x24941b88dff093d 0x16943e98899097e 0x26c32284191d6a) (w 0xbc4004811b0b3a 0x8863f987f10ff2 0xc1c10e85ed1249 0x26c5d88220843b))) (q (q (w 0x1822110c7f10236 0x8fe2e4868f122e 0x3ad212fc179178d 0x1fe43228419083a) (w 0x224c0f5427b8b3a 0x9ec3f9836b11a6 0x191417887d3124a 0x14ac1dc80090136)) (q (w 0xbcc40082210a5a 0x29cc07a8eb483d7 0x10647aa82ef05ca 0x7ac04d856b0cfa) (w 0x1fcc004859d04ae 0x1e7207ac09b1762 0x17b406489251246 0x1f4c18183070b92)))))))) (q (q (q (q (q (q (q (w 0x3d407e8931116a 0x16740f582f10136 0xbcc3fc88010012 0x9ec68387f281eb) (w 0x20043e98925047e 0x14b417882570136 0x3d417980090b3a 0x7ae271830681eb)) (q (w 0x142c110c0511385 0x95c7aa85c903d6 0xc0c10e41eb8012 0xbc43dc87d31bce) (w 0x140c11f8d06843b 0x14ac3f983b90fa6 0x26c0f5821d0a5a 0x3d42ce82f104ae))) (q (q (w 0x1fe417988010012 0x34d407f845481eb 0x3d43fe41eb94a2 0x3d404b809a81eb) (w 0x1f9c3fb82f31002 0x1f9c3fb409b8012 0x26e04d87fc81eb 0x3ad40b6820b0329)) (q (w 0x69c20c85db036a 0x19f43fd87f3058a 0x2415c87f10b3a 0x1b420cac09b1002) (w 0x3f401c82a904f2 0xe60d381f50856 0x2fa41dc83dd0fa5 0xe4285852d0a56)))) (q (q (q (w 0x1e741628f630026 0x95c32b859d0ff6 0x1fc4093819506fe 0x242ce8d050572) (w 0x1fe404d88010cae 0x26c15c87f08073 0x22b402e8786832b 0x82c31e84968417)) (q (w 0x12fc1ef852d06e2 0x269c79886790772 0x3ad42e48fbd0b4a 0x19f420c8d8d0bb6) (w 0x20042ce82570cae 0x26041e888988417 0x2f7c1dc83cf0872 0x1fcc1b581530112))) (q (q (w 0x3414322879d0416 0x24400859d0cae 0x365201cc7f90072 0x2260d382ab042e) (w 0x1fc2105c64303fd 0x1c7c39287b9005a 0x1a742e48609041e 0x144194830305a6)) (q (w 0xc0210bc59d04ae 0x87610785b10e42 0x26c0048039042d 0x87c47f42178cae) (w 0x169433c83b30bee 0xc0c34e85c90c12 0x29ac17a832905ce 0x95c10b814902da))))) (q (q (q (q (w 0x8fe32b80090b3a 0x233c30483c10439 0xc0c169869d0b92 0x87612b859d0652) (w 0x11b456d89ad15d9 0x169433c84bf13b6 0x16434e85c90c12 0xca409882e70606)) (q (w 0x5947328b3305ea 0x8fc43487c7042e 0x167412b80390906 0x159a02cc6570012) (w 0x191410bc543097e 0x9ee7638420847f 0x25b4028823f0ff1 0x200401c80590a16))) (q (q (w 0x8fe60e897280b3 0x169433c84bf0a86 0xc1c20685c90c12 0x3464194830311e2) (w 0x95c02c84830cfa 0x14432b80090b3a 0x14410b40598072 0x164285896d0c8a)) (q (w 0xe640087f90072 0x1660d389ad0e11 0x4c10bc5a904d1 0x20141628f630b9e) (w 0xa162ce82f704ae 0x1874238860510ad 0xa262ce8419099a 0x8fa153c0490fe1)))) (q (q (q (w 0x3ad42a083ed0b4e 0xa22154c4cd1956 0xaa42068709089e 0x242ce84830cfa) (w 0xba410b40398072 0x95c2ce872505ee 0xa161748284842f 0x1fe210bc2170589)) (q (w 0x19a425d40398072 0xbdc17486ed04d2 0x2d4412b87250652 0xa62134c59d1666) (w 0x2eb413f83a11472 0x55427485491896 0xb6c34e428982be 0x39bc62585ed0cbe))) (q (q (w 0x1c293843d02aa 0x3a607487bb012a 0xaa653081530771 0x1e204bc097038d) (w 0x1c64044834f0c72 0x149c0fa80fd0a4e 0xa14191821683eb 0x200400481950ff6)) (q (w 0x367c006800f012e 0x1eec293809b11ca 0x22543ce42178072 0x2410b87f301d2) (w 0x26c4728d9f001a 0x3a601c87bb0a4e 0xd3c6428fc900f1 0xd140cc88970062)))))) (q (q (q (q (q (w 0xaa42ce87fb034e 0x2664611808501fa 0x23946cf800d01d2 0x6543dd85270012) (w 0x2adc04d8039012e 0xc601c80971002 0x5a455c8303110d 0xc4494817b122a)) (q (w 0xc600480390a6e 0x1e62938c2b0c31 0x1fec3f983810651 0x19f412b87f10092) (w 0x16741fc88010136 0x1e7204bc0090072 0x15c0338289012a 0x365c53286a5025e))) (q (q (w 0x3f43f88bc30092 0x25c4b1899900f2 0x149c004809b0f72 0xb2033c0310072) (w 0x26c3dc87d305f2 0x54403387f10062 0xc43dc40678136 0xa6c01882ce80f3)) (q (w 0x19e322800900ce 0x1fca04ac27f13c5 0x19c3dc8161169e 0x23a04bc0090062) (w 0x149c5508a8f0c72 0x3a6016883c811f 0xbdc1da8e1316f9 0x58433e832905d2)))) (q (q (q (w 0x31143d780e90b3a 0x3f404740e982fa 0x1fa441e827d1cca 0x95c1948303110e) (w 0x19c03c80e902c2 0x2adc004809b0072 0x1e4033809b01d2 0xb3a047c0090072)) (q (w 0x4bc02b843514ca 0x54c24e83b901fa 0x1914047836b14c2 0x19c0b080310a4e) (w 0x2401c8079012e 0xa741348874811f 0x7d403381610062 0x167401c8079012e))) (q (q (w 0x764047829b0012 0xc63fe8039012e 0xe60cc8083023d 0x19e2cb82110111) (w 0x3adc033834f0239 0x3b8c24440798b2e 0x2cb415283e904ee 0x93c5a78325100a)) (q (w 0x165c0d38a51048e 0x2262cb81f48107 0x23e004803101e9 0x102c1cb83e91955) (w 0x392c3d3409780da 0x182c435409b94a2 0xc40478861013e 0x134458b40318fea))))) (q (q (q (q (w 0x25fc5f68192811f 0x3d60b9848e81d3 0x2ba208ec3ef03bd 0x124194411f80da) (w 0x11ba0a8c2f3025f 0x132c19b4153866e 0xc22889db08de 0x5f6569880082d3)) (q (w 0x1f4a0c9cb2b0061 0x1fdc40087f10246 0x64c7698b6e8247 0x48c40081490d42) (w 0x64e18182a30062 0x58405789430fe5 0x7661798192832b 0x7d64178b47106d))) (q (q (w 0x192433585a50321 0x2f52108c5e1046a 0x2bdc6f78013071a 0x89c4b981db03be) (w 0x333c2a18b7d07c6 0x1fc4024854705ee 0xc42fe867d05d2 0x76424184cd0012)) (q (w 0x3cc0fa41938326 0xc40c985970b42 0x22079c1d90012 0xc4c3bb81938c06) (w 0x1fe40ec80f30fe2 0x15141f68a6e81e7 0x11bc695838d070a 0x11444ed832302d2)))) (q (q (q (w 0xb2c38888e70e56 0x69c01a81db030a 0xc241828f631156 0x3c8c57f41699d4a) (w 0x20043508b2b1652 0x7d618181d98062 0x151a10bc2cb1aa9 0xc8c66785430636)) (q (w 0x133418483050e22 0x17f40fa826985ee 0x2c6a0fac0f30062 0x9c44558169030a) (w 0x76c0098309060a 0x5a67b18597034e 0x4c0b48209042d 0x165c7b181a703b6))) (q (q (w 0xc0c01882a302fa 0x9a40fa80f30012 0x3ce07980310bfa 0x1fe20b4cd0308e1) (w 0x1e040ed40f381e6 0x29945b88a5082fb 0x18dc55881971096 0x2fc41dc87cf0c76)) (q (w 0x20f414f86390cba 0x1aa444385270d32 0xc0c01881630012 0x3cc04f87f701e6) (w 0x19ac25f854c832f 0x1be43c185af03eb 0x76c0ef80130316 0xbcc1748b7d044e))))))) (q (w 0x65c00485fd0cfa 0xee421d83bb0c92 0x1aa429386990cba 0xc4079830302c6) (w 0x27 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,66527433515093),(4,140201960611880),(8,9334737114967692730421),(9,42373503608632129058300185733379784748),(10,1148544363044741160),(13,139102516093015),(14,8117288054694513655941),(15,118211795296389),(16,1148544361098018849),(19,2040039),(20,1017926779175133331),(21,16174981321),(22,100613635866649),(24,140203840405625),(27,30829637780739422731575300),(28,7416298264146329247796),(30,4764934151),(32,7674638256168252833927),(36,12281348129),(37,10470228001),(38,14295834777),(40,15033630753),(41,1148555909863686345),(42,314473646348316744244521140240),(44,4503227284010332797283083343028265),(48,139104395993293),(51,631424986090592563696264208425),(55,4464575976734726627335),(56,3800421132488487018521),(58,79723788034088),(59,123155772538913),(60,633902377326437842532530839593),(62,110510113611816),(63,7231862353554964619397),(64,14363033724),(65,309521583627800536545675780121),(67,110510717607976),(68,77077323003606226436546601),(69,68010268676076049458667560),(70,9408979015305618972712),(71,563012082338471968),(72,7379346223155702169641),(73,16174981192),(74,1017933926738911284),(75,4169432578455213776921),(77,20771297032544749883495216414546141202),(78,33549831559837081724575750),(79,123703179010133),(80,77380661330763833568460990),(82,3489988632),(83,1148541614467563644),(84,62871743399174749788635270),(87,15033565217),(88,14295834648),(89,139102583955577),(91,38387564173826530413551648),(92,8120885301),(93,34155991763769905492959237),(94,5608368711287790272536),(95,1139528365683712054),(99,596754504409215115868043927592),(100,508967238012510225),(101,42374254129620934141940042083522027673),(102,12913153249393488019533),(103,132506654974148),(104,53882311630898),(105,100067571884085),(106,38388006706505075197739033),(107,968374535534575763),(109,819740902477447221),(110,1139540462862368932),(111,702645113142550552),(112,968391031362994228),(114,64383048216109430539526196),(116,1148557008301645974),(118,77380144799411771899355281),(119,633893310382394418246206496801),(120,117108525670534),(121,77077286096607278927437872),(122,4612194978517433524249),(123,1148550411231879292),(124,27808430148949908912529461),(125,9298239987019668201577),(128,123709420413013),(130,1085494518890553545),(134,109959283810345),(139,5755942663878540451868),(142,468400752277372933),(143,257513593392104541819395899417),(144,34155733477834273237237789),(145,9408924913277560340508),(146,1067470223836749876),(151,100609475117104),(153,240186060320620900602343653413),(155,9408970011955728621740),(156,4685981958111478079510),(161,9408924968811891384480),(162,436879403981799449),(165,9372026980363782176934),(167,122060220833990),(168,100613703057456),(169,11953873010817193541636),(171,508963389318750249),(174,508960088367898649),(177,1148550411231813822),(180,3837337145229770563589),(181,53332622778385),(187,16979255381),(190,5172611203733794764961419844984868),(191,8191322758108934250504),(198,631422266118196961304341037213),(199,139103388934184),(200,72846562344937013403631668),(201,1148544363044741225),(202,8264830478238171594785),(204,11074052148),(205,5152328795947258539200745335857193),(213,572013781216280623),(215,255041642285554043416111022104),(216,123709353959560),(218,508963388110790697),(219,347126234067475740888566110143266027667590),(220,127005338427432),(221,127005875298344),(222,127004801294376),(223,180755870162929807200375463954),(224,38387933104204405648506956),(225,38388006967750691788636218),(226,819750800901324841),(227,77078356133924276428005536),(228,1035927981061619753),(230,136351656091689),(233,1040449724912705576),(236,9408807868072740225145),(241,1139537713680285749),(242,131949516365897),(243,4169428084751191056391),(244,436895898267099168),(245,2109551355556963132067854611062788),(246,2089231806845364757556691359424516),(247,572025878662987793),(248,792724804889280552),(249,3210062261837581516825),(250,77379554490082911354568812),(251,220455974060076),(257,9408924968811555643564),(259,4169459613798350053421),(261,9408857406568056324148),(262,1040401338749870105),(264,2843688057486189920820250173576323140363714612),(265,9445881522747122311381),(266,631416523351100934802643525673),(268,8117526769662610022441),(269,9445872500154033619104),(270,347129557137227489068259423378044671492124),(272,8264825954294156738633),(273,468430989786751023),(276,1139542655241158743),(279,61026586763311),(280,9408825884122061283485),(281,1085487370453713029),(282,77078319285472674971369662),(283,9298194951023394496617),(285,4612122918174482235417),(286,1892472),(287,4649007395824112091212),(288,4464440867097980248089),(289,5152326320370185542513675290861574),(296,4612194969170645196841),(297,62129789796397),(300,9335047914476721348704),(303,8117490716677745311889),(304,132503030849576),(305,132503634845841),(306,10268098600),(307,1967606682933299357711169782734857),(309,1787959292192882713),(310,1080961229026328617),(313,1139534965237276850),(317,55829868002678163399809617816247992336),(318,12282388532),(319,12550823988),(320,12013690932),(321,1040453574142926980),(323,129753378685013),(325,8302016734999543840820),(326,34155733477830424946540573),(328,12013838388),(329,2039910),(330,819724959559327847),(331,11074183220),(332,97867541938228),(336,27112357917),(337,8322211925),(339,3624304673),(342,21460573363691889757585447),(343,27448549422),(344,1040455773166428295),(345,1139528367697264668),(347,5839167517),(348,12282175540),(349,3800452665382795665449),(350,69826572435503),(351,16711606312),(353,9408924968811555791005),(354,508963386433019940),(355,594278926857269683802431062151),(356,16711360552),(358,1416262035383727805107924779632974452584947736),(359,136351656902697),(360,136349642825769),(362,1148541614467727495),(366,1017930623573082164),(367,62871780468309880617443461),(368,42540468476320441581864616559912550525),(369,572014334193311791),(373,1148550411634614487),(381,4612194978517903646793),(383,1135033560404377653),(393,117655865196629),(394,16710533160),(395,124257967702056),(398,369324308247527443),(399,4464621033075992436809),(407,311992325771687482215172071449),(409,90167269097557),(410,1139527817203261573),(412,97926828689894800309157892),(417,990911779219087566),(419,123709353992278),(420,633902377621630835392587038910),(429,4169450606599632183369),(430,9372026980363044200594),(432,9372026963314640625769),(433,54168150451399864465723891528436350982),(435,1139537157682937943),(436,129757539377205),(439,9335119981416944427207),(444,1819524072003149856),(446,4685981958661636489263),(449,3542202751401538994252),(451,8486403077402872586264),(452,34155475169369097972744221),(457,16711950389),(461,1139548160517644493),(463,959379983817744517),(465,860287595594170409),(468,21103725755664602350500046195415957548),(471,76171181631383852504711209),(472,224306412503116),(474,123705863938064),(475,2693508393427647430681),(479,508960090381541455),(482,2576135918400793430707230954848280),(486,238718269719232517),(490,8302025743298712567953),(492,8523364151434700537988),(501,132504910110856),(504,968384434159108228),(505,38387859348748909282779161),(509,77078245336349749439611014),(511,72846303851792363083071528),(513,140754468872356),(514,3136270780844275187716),(519,436900846203306001),(522,2576145827361938038852806953533472),(523,76775681916627154252251271),(532,1013428127551529143),(533,631424986090092654239806840873),(536,11953909041263882600452),(537,1153060609001422888),(539,968391028141760564),(545,90719508283432),(547,532377689667644336195435233305),(548,69827377815599),(550,1013432526134952140),(553,2089320948200522316165638569402393),(555,14757823148216879308818),(557,999917328065290387),(558,34088551882759),(561,959382183109435545),(562,50583239761993),(569,138003005079700),(570,40133852315653),(574,7933032307332046069895),(575,97868145918004),(578,3394583760066339667993),(579,5132063720527172474951824713777232),(581,8855473066865884733464),(582,17531379964489209334792196),(584,131954818097257),(595,2515298596736893213777488452485125),(598,8486470664937689759878),(599,959382183176544389),(600,9335065932714931200006),(601,4464440855001540378631),(602,16980295892),(603,123155772473377),(605,1824008432324231172),(617,1787976884513071108),(620,21104030014091880470053096371689832492),(621,12281348136),(622,12839492374438441811996),(626,77380661308244186030014624),(627,132503634845736),(629,16980295801),(632,110514207260805),(646,8523409190180961697925),(654,983142),(655,12913288357382778961998),(657,132506654711848),(664,1153060609002840270),(666,140204713124045),(677,17281444704722641977908873823422398468),(685,26106183779),(687,468430991934496847),(695,572019281995685929),(698,140204713124060),(704,16980582526),(708,1085494518219399334),(709,21104030033901339171520242676358545430),(712,508963389319012425),(719,69826370789398),(721,7416311779893550694533),(725,132505447014564),(726,4575296993365510701100),(732,1148557009375371469),(735,127007888285736),(737,77380661380305079206772926),(738,553996086185402441),(753,117108525670452),(757,11073388584),(759,77380661335267432591769640),(760,1139543211977195725),(761,8486511197329034125408),(762,968391031363018887),(764,117111746961561),(767,9372026980363044200601),(768,1148544363515273416),(769,126451958226985),(773,6510272597),(776,38385350312301468095496198),(777,64985297399527713069129790),(778,38387195238944507204976679),(779,4686036006805034557527),(781,130857387352104),(782,68726725288021),(785,572017631520391223),(786,9445881516149851152560),(806,563001636575420442),(807,77077913330979720786182196),(813,1139547059529613432),(817,968391031027605556),(819,140754468741339),(822,1139527817807241268),(823,8117535783463230349364),(824,33551454891329966674599942),(825,9298113876332685008950),(827,314473343821912120180496203801),(835,532352604752062253370802774054),(837,959382182840803380),(838,117107988676660),(840,117107988004892),(841,1144053407936053374),(843,1153061709319626942),(850,86321663098932),(854,7896161326732369723446),(856,9187564039927510933664),(861,1080990367828877417),(862,213856219611140),(863,216055242866692),(865,218254266122244),(866,9445872500154033217681),(867,213858904293420),(868,222652312633348),(869,3318039),(870,968391031362986036),(871,990910129816936500),(873,279793189258080525361575149572),(874,4503227309700006360497964179464200),(875,3318025),(876,968391031363395636),(878,1416262035383727805107924890331453293351739416),(879,97926828689898649003040838),(880,139096341798996),(881,3350807),(882,2064437),(883,3318043),(884,3350811),(886,222105577119788),(887,118211795386501),(889,3219749),(890,3252517),(895,3252519),(897,1153060607123234868),(898,3837138962656105013255),(899,216057927548972),(901,217707194990636),(902,3837386676579804192790),(903,222105241501740),(904,224854020571180),(905,572010482681225241),(907,900782054391398432),(908,4464575975085928947734),(909,216060075294796),(911,4575053767648745979932),(914,62126098341920),(915,8855337975369738035254),(916,1017933926738837627),(918,123709756711113),(919,3252549),(921,3318085),(922,38387564142291987173122080),(923,1139528917520556189),(925,3252551),(926,3318087),(928,222657145061452),(929,5756068781163868618805),(930,217709342736460),(931,27381252195),(933,38387195238940656766623769),(934,33853465129440271045066768),(935,1144052860529279200),(936,3318097),(937,468425493705203782),(938,1013428127752904905),(939,2576145825246059582091927163838489),(942,3318109),(943,314470925933356878179521175577),(946,37936842579973),(947,3318111),(950,4575283472122610548789),(951,117111142899764),(952,16912711733),(953,7379589433477626142761),(954,8522967772538641825847),(955,15503646772),(956,1013430326977044532),(957,1148550411634614478),(958,9408979012556504358964),(959,3285357),(962,9371981927318366920809),(963,414377900197355526),(964,4095645602710534299656),(967,1819484489316114470),(969,9445746393866841956512),(970,9445746393866841956377),(972,7933005259341841858662),(973,8523364146484884848772),(975,117108995416116),(976,9371954913972309246102),(980,127006882062376),(984,1085494518957334568),(985,631424986385772037510161481862),(990,563003285440167961),(1002,14295441480),(1003,572019281593229374),(1011,544997683157966889),(1015,46732801024005),(1026,4058752127206357917737),(1027,1148557009375469783),(1028,702645114753835061),(1029,9335137995815655211208),(1030,69823657405496341939281973),(1031,900799096821628960),(1032,117108257234972),(1033,132506654711860),(1034,1148544913740849359),(1035,116556286443604),(1036,391851654649405462),(1037,42374213275088392100943918737272594487),(1038,38388006891179600975142974),(1039,1139527817807241364),(1040,9445818456959310553295),(1041,436900846203641888),(1042,123315045791160495952724012),(1043,4464472393944773500953),(1044,33854018585804027250196524),(1045,1751970078263820332),(1046,563003285104205849),(1073,572017632728244265),(1091,1148557008301646014),(1093,69827377741886),(1094,8993669139),(1095,563012081533165641),(1096,69825297276990),(1097,110511187443849),(1098,544997682218082321),(1100,9335169525961855860956),(1101,4685936895723972141081),(1102,140203907670151),(1103,15053106167432971141196),(1104,572024230469492798),(1105,959364588171739188),(1107,5192928275964873094176271323553833),(1108,3800421130838347161625),(1109,463901001746030614),(1110,4827785482275393497908434744713224),(1111,1013428127953821748),(1113,138003474981012),(1114,34088551882774),(1115,1842042070140002336),(1116,6174728277),(1117,1013428127551529110),(1118,4464575976735196389393),(1120,1148557009912430812),(1122,9335137999664616996916),(1123,3542202753600629358668),(1126,17114833145),(1129,1040449724912705683),(1130,33854018585813373099032620),(1131,120960709206164),(1132,1139527817807634633),(1133,8302003217600370327684),(1134,69827176415287),(1135,140204712927452),(1136,38385424153325907137044505),(1137,121510330744989),(1138,86321931657268),(1140,959379434061930644),(1141,9335137992515777699993),(1142,3691421732),(1143,129755525840936),(1145,140754468872412),(1146,508963937396793361),(1147,3320765255823988736044),(1148,2576168110887034289502884068704300),(1150,314473948469262345536983933006),(1151,4575283464424686731308),(1152,77077507516134644034158792),(1154,4685981958111478079561),(1155,968386633316499591),(1156,727940178934492593807220351012),(1159,959379434061930643),(1160,140200551833772),(1161,9297843613625530097688),(1164,1148557009375387861),(1165,633902378358955601204949336086),(1166,27112415278),(1167,9335052421375286984858),(1168,684600473298567201),(1169,990878239953133701),(1170,139103053660317),(1171,72845824371577529225871400),(1172,123705863905296),(1173,2287643987311497232388),(1174,9224371956933029240979),(1175,572013783632502857),(1176,118207768879236),(1177,84122774044758),(1178,633902378396466156728017879217),(1179,119861063303365),(1180,77380661425349872177651920),(1181,572010484829126688),(1182,117112082866324),(1183,9335065929424986906758),(1184,117108257235078),(1185,7416311777694326096017),(1186,62126568054816),(1187,572019278774345760),(1188,114362699776009),(1189,77380661380305078199910573),(1190,31133012974310796315394072),(1191,1135039062661013700),(1192,4686036006805437251688),(1193,62129386946605),(1194,69822679744544),(1195,139102516822221),(1197,69822679760934),(1199,102815344263220),(1200,1139533865389334624),(1201,9445881507353758081184),(1202,999917329071644804),(1203,10470006837),(1205,33854018585810625662386222),(1206,140202699579596),(1207,572010484828921881),(1208,69825297047590),(1209,4649007398023202455628),(1210,959381083329691700),(1211,257522661590238348686146207776),(1212,1148557008301646037),(1213,3320792278522472734724),(1217,436895896790343705),(1221,139104999932077),(1225,9445881510652964102334),(1228,8302034745000006516893),(1229,69827377856604),(1230,69822679785510),(1234,1139534965170151630),(1237,508960090381426720),(1242,508946892819054600),(1245,4169401049959085973529),(1246,100061396803607),(1249,508960090515644448),(1250,4169292949822187552793),(1252,62128917299217),(1253,8117526769664288530566),(1255,16710893621),(1256,9408924968811823866001),(1258,16711606324),(1259,1148536116775346377),(1260,436871705521209361),(1261,6174711827),(1262,9371936899574268936264),(1263,3800421132487614603289),(1264,64987622054120955110260871),(1268,10133700633),(1269,563017029335531597),(1270,4132561606655657492524),(1271,4132561614353581309996),(1272,4685909896117984157740),(1273,2576175538829759720132764454305838),(1275,108310284738645),(1276,1017930077441392789),(1277,131954817900625),(1278,4169432588350818664516),(1280,69826370822199),(1282,53332488560657),(1284,8523296573793340145704),(1290,7933059328923166031904),(1291,123709488275657),(1293,120410818715796),(1294,328793011515498503),(1295,3557064723),(1297,16711360566),(1298,6509764630),(1299,38387896282777701094899756),(1301,807170154911494033511581073480),(1303,17114800252),(1304,139103053717710),(1305,122060220833942),(1306,67103315660587294345584681),(1309,9372026980363044241609),(1312,1080917243191697440),(1313,16711360564),(1314,1148541614467752086),(1315,3837283095438514397189),(1318,118211795779732),(1319,40135865606151),(1320,3837251556495415623705),(1322,130300651741276),(1323,8302034749398522765457),(1324,4685981958661636603974),(1327,1040455223410835663),(1328,1040455223679312073),(1329,118210789040275),(1330,118209782145156),(1332,38387490413869084560539692),(1334,172884214058004657791356654391719614857274),(1336,1040449725516685447),(1338,9445881516150522241184),(1339,9445818456958974943392),(1340,9298167940976811319452),(1341,4685796217515883806402185171337264),(1344,1035937873579024425),(1347,572025879736934494),(1349,1153060607928934560),(1350,88859811125186252303917062),(1352,21442154643463),(1353,9372026932528314458153),(1354,463918595878494230),(1356,4058752127208035786790),(1357,9445818463006959935664),(1361,4686017992406793510960),(1362,139104060407931),(1364,3136297815087563980804),(1370,69827377872958),(1371,1278077),(1373,138550680191030),(1374,9445881516150320775340),(1375,138553901416550),(1377,138551888150600),(1379,1080973869852729385),(1384,4462657519994195737160312458649670),(1386,508960090381426713),(1387,3136320334185749331972),(1388,4169432588350818648072),(1391,9408924972110761762992),(1392,1787959290313760772),(1393,69825498669118),(1394,4058752127208774164559),(1398,3173083187703512612868),(1399,4575283472122610548780),(1401,34088551653395),(1402,4169401060405856100425),(1403,53332421550148),(1404,572010485097168925),(1405,572010485097603104),(1410,117106310848599),(1415,1148536116574019785),(1416,69822679752751),(1417,9445881521099398504638),(1423,69825296998447),(1426,4686036006805034360880),(1427,1040453574143418569),(1430,3837386676580274069545),(1432,468430992672219143),(1433,22542136057861),(1434,3837386691975651647561),(1438,9372080965826292457557),(1440,69825297080375),(1441,8523595835),(1444,37480131907821365579317276),(1446,572024229395554336),(1447,40134926139417),(1448,247720521641435143),(1449,50583239319571),(1451,1040449725718405270),(1457,572024229395554366),(1458,69826370846779),(1459,563003284903239712),(1461,1148557009375445175),(1462,132506655056079),(1466,628928550730809070446285496345),(1467,222105241526313),(1470,4648863265240792809516),(1472,968389382095954055),(1473,999917329072046230),(1474,38386863166017186210103340),(1476,1139540462862188716),(1478,116004651442244),(1479,9445881515601102069975),(1480,14362312789),(1482,140754468872379),(1483,1824027674583752780),(1484,1783495277937418316),(1485,8523287566048020906046),(1489,563003286044188704),(1490,999917328869679127),(1494,981902929958609095),(1496,1040453574143320214),(1497,968388282584014983),(1501,3837386668332997222436),(1502,77380661420845722727334094),(1503,1035932929870848134),(1506,1040453574142902404),(1509,17114800369),(1511,3837359659931050475552),(1512,549493036985049138),(1515,56628540227631),(1516,2089231806845254059076751080964100),(1521,123709890928846),(1522,436900845800652817),(1523,1040451924875976851),(1525,4685941425712012869679),(1528,999917328870596761),(1530,10201341985),(1531,572019281996005438),(1533,4503227309700006360497964783501337),(1534,255033179546553311831286497284),(1536,140203907670182),(1537,15839584420),(1538,15839584452),(1539,118211795796118),(1540,9445818456958840709280),(1542,105007051874326),(1545,120960709206212),(1547,1040449725718257799),(1550,6376087637),(1551,137454457340082),(1552,120960574963845),(1554,53328260309014),(1555,9445818456959444811977),(1556,990909029500035205),(1558,139102919499972),(1561,9445881521099398504670),(1569,1139548160517644445),(1572,129756667912356),(1574,118211594543254),(1575,117112082899092),(1576,1148544913002610895),(1577,8855396532612066312278),(1578,69827377741879),(1579,17114800353),(1581,572024230469492791),(1582,123709353992340),(1583,122060220809351),(1584,1013428127551135879),(1587,16712081633),(1589,139104396001444),(1590,40133852315665),(1591,4648863265240792793127),(1592,572025878663061559),(1594,1139528917520195737),(1597,4464440855001540362265),(1598,831929559901807477600748306448),(1600,1013427027636887700),(1603,572025879736934462),(1606,130300517253205),(1610,720660062951104521),(1614,123709756727446),(1616,69822679760918),(1617,69822679785494),(1618,436900846270390297),(1619,123709286195287),(1621,508967238012370985),(1622,17114833137),(1623,9371959417022582866041),(1624,9371905340287721914396),(1630,120960709206217),(1635,1067415241073754160),(1636,123709421158521),(1638,1315080231606091780),(1639,563003285440143392),(1640,1135030266232430748),(1641,139653010940109),(1642,1013430876397371487),(1643,139105000063069),(1644,30829748465705265861550086),(1645,307043285734533586578026397724),(1649,15053115172981817532478),(1650,8301998720048258031644),(1652,727940178971584252433408524294),(1653,1013428127484444822),(1654,1639370192847282213),(1655,123709689569481),(1656,1080990362527146057),(1658,127008023060646),(1659,8855405520568055570473),(1660,8486515701484524347494),(1661,1842020079102066713),(1663,118211795820692),(1665,468412297619251205),(1667,130857387614409),(1668,1139537163924217958),(1670,77077802650529023699435670),(1676,508960089911697440),(1678,252557601699405927542098542596),(1679,105181121517887267174752284),(1681,4685968444013792444464),(1683,9408924968811555397777),(1684,1139534415213011092),(1685,1837521980522930254),(1686,139104395993245),(1687,3837386660635610390535),(1688,1148557009174143198),(1689,138554572144693),(1690,40134926082070),(1691,463918595274121235),(1693,3959873574),(1694,4058752127208774099017),(1704,4169432557562143907857),(1707,139652338819167),(1710,1148557009912447198),(1713,77380144799411770892746909),(1715,307043285955930541509908742220),(1716,84023517582450822507331602),(1721,123709689569425),(1722,53332622811168),(1723,16980582641),(1724,1787969185918369801),(1725,9408924972110023606472),(1727,4685981958661636407358),(1728,7896165820435117293640),(1733,140203907670214),(1734,4169459613798484222000),(1737,3837359664329499680836),(1740,1139543211977023664),(1741,9335034404227595763913),(1742,1148557007630541001),(1743,8191322730618124664967),(1744,999917329071923353),(1748,1040455773166289031),(1750,13503521126143398363185),(1752,27203967239142594794635270),(1755,130857387704455),(1758,463904850171043881),(1760,37783101318059662709833774),(1761,3837386668332997222408),(1763,3837138962656239230993),(1764,110621398517234025747955790),(1765,571987392802971689),(1768,77379554490085665703985309),(1769,572008833883758630),(1770,1139534415213011140),(1771,1139534415213011077),(1772,30829748429673169972142086),(1775,4685941425714160394281),(1776,27447959598),(1777,807168341448901064183173947460),(1779,53330475089945),(1780,4685941425713019543593),(1781,572010485164662857),(1783,68726725238869),(1785,463904850170945558),(1786,3837251556495415607321),(1787,1035941177416278183),(1789,69826371108919),(1790,572025879736934455),(1793,124257968168997),(1794,17531453733450004876681220),(1796,572024229798355023),(1798,1278005),(1800,8523726907),(1803,4161118240),(1805,68726725271643),(1807,122060556394709),(1809,508967238012370989),(1813,1157565307067269232),(1814,30829748429675369062522886),(1815,88520953921552),(1816,4612235519711716900941),(1817,222109872152620),(1818,572010482681323537),(1820,572019281995743291),(1821,1639378441399410732),(1823,554003234286264358),(1827,8523364153085176357047),(1829,50583239729157),(1831,53330475032593),(1833,508963938873499696),(1837,100066027552821),(1838,12282175528),(1841,247727118711201797),(1843,12839492374438441771036),(1847,123709890871453),(1849,10268082216),(1854,572024230469156911),(1855,69827176546359),(1856,9335047906772287815708),(1859,16980582625),(1861,1819524076029780000),(1873,123709890199580),(1876,68726725247027),(1879,572019282331631663),(1882,508966138500743209),(1886,12483657775),(1887,69826371108897),(1888,53332152868889),(1889,4685909891720541560857),(1890,1315080230934831108),(1895,132504910110884),(1896,139104396042404),(1904,76171182140351087295832212),(1906,508960090381033489),(1909,11073413173),(1913,37480242588286357860892700),(1914,1153060607928680605),(1921,69518843010058866641059864),(1922,1315105520574857220),(1925,15502729255),(1926,53331213230105),(1932,110621398472192531379150926),(1940,9335061429123893952540),(1943,117108257234996),(1945,1080990367828746281),(1948,2751668241),(1949,238716070226083844),(1950,1153060609606656157),(1953,572013781216305193),(1956,222854899623056136559195734025),(1962,4169459609948582707241),(1963,508967237542551593),(1965,122608030015634),(1971,85768417288277),(1974,16980582496),(1976,4899151889),(1977,77380661380312225092722871),(1978,139104060465372),(1979,119860794826897),(1987,436891499951816733),(1988,22541666271249),(1996,139102516387987),(1999,69822142816288),(2002,572010484829167641),(2003,140754468757724),(2004,1819484488779169821),(2014,10469777441),(2015,69827176570927)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2608124 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b7a0cbc10101e5 0x1aa42f08b13126a 0x4c0cb4217887e 0x17f44f681f48027) (w 0xee4400843b0776 0x149c34c86490cba 0xc40b186a9110e 0xc0c18283090fee)) (q (w 0x4e079809f0026 0xbac34c80531501 0x58c35480090a4e 0x85c42140538062) (w 0x165c2d0805319f2 0x2af2029c0310012 0x8043fb86a90a4e 0x3cc04f80530026))) (q (q (w 0x48a009c0310606 0xc43fc832902da 0x48e17982a681e7 0x14009832901e6) (w 0x16410887fa81e7 0x199414d8031099a 0x3cc00481d905e6 0xd3c07e8d0c832f)) (q (w 0x201459682ab0b92 0x239416741f5834e 0x18ec0be81830532 0x1f840fa8869046a) (w 0xa6c0188645032e 0x76417c82f30cca 0x5f607980130012 0x193420489ef0c39)))) (q (q (q (w 0x55407e813f032a 0x150447280991256 0x5842668fbd02d2 0xca402880af05e6) (w 0xee43fc80af8776 0x5f4285852d0a56 0x4c01885fd03b2 0x1fc2079c0f30012)) (q (w 0x32b4018413f9222 0xca20b4c80102ab 0x48e00981690246 0x5f6600889d0745) (w 0xa6c01880590ff6 0x16600481551002 0x14b429580af0771 0x55440080590a16))) (q (q (w 0x2407980310bfa 0x1fdc3fc81230026 0xbdc0b44059800a 0x3dc018405980b2) (w 0x1aa42e140af80b2 0x29dc1dc40f38a4e 0x2aec6b180f3031a 0x1aa419481610092)) (q (w 0xbcc29386650062 0x3de009805902d2 0xbcc07b812f0d59 0x16429b801302d2) (w 0x17846b187e281ef 0x149c354869b01e6 0x50c25f809a81e7 0x6343e483b915e6))))) (q (q (q (q (w 0x1f8c06588471ac6 0x1aa44b185270536 0x5f417c80f3100e 0x229c05782f901e6) (w 0x58414d80310d52 0x2402c80f70652 0x180c02cc3130026 0x27ac4f6409b8012)) (q (w 0x87c31686331d52 0x22740ce81c5054a 0xbdc14d85fd1802 0x6744008d3b099a) (w 0xc40c98c01195a 0x2402c87f90026 0x5f404d40138246 0x27c02981230536))) (q (q (w 0xc400480590026 0x31f420488248027 0x1d441938ccf0a8e 0x1334174870f0e22) (w 0x91c12787f900a7 0x2412a80310bfa 0x3fc51240598026 0x91c029409b8d92)) (q (w 0x5a2029c20504aa 0x201c018405980b2 0x27c3fb880100b2 0x32e17980af80b2) (w 0x252c3ed8e6f01d9 0x1aa400982450f4a 0x3ce02c85270062 0x3b44e884f905c1)))) (q (q (q (w 0x1aa43d184451576 0x1ee2076c5270cca 0x3b401082b9169e 0x91405782550196) (w 0x2402c80310026 0x2bc17c80f28043 0x84009800904aa 0x80c35485b71536)) (q (w 0x2bc004825501da 0xc4009824500b2 0xc417580588043 0x1e43d640218042) (w 0x2401886a91a4e 0xc8445340798a4e 0x20c3fd40cb8f92 0x2bc01886a90196))) (q (q (w 0x2412a802100f2 0x1e63f980590026 0x1e416180890fc5 0x84057803105f2) (w 0xc4175800900b2 0x12fc646402180b2 0xbac4238c271536 0x149c01085970b42)) (q (w 0x16401886a9048a 0x4040098009015e 0x1eca004c7f500b2 0x4e22c814f18be) (w 0x13f423c83d30735 0x16607e8c0c8043 0x844b684990026 0x4e32b800908b2)))))) (q (q (q (q (q (w 0x116405080590931 0x4c37240218012 0x240268e730fe2 0xd3c4f48b8280b3) (w 0x38ea03cc0090ea6 0x1d6c10780838efe 0x1e45a484e106b6 0xbc44e1850b0946)) (q (w 0x20bc3df8ad502e6 0x119c41c8835106e 0x22633286bb0012 0x2b5450e881b0da5) (w 0x1ee405d84191386 0x195c3328bf50ffa 0x2f5c0f68a248143 0x1aec05040af84e2))) (q (q (w 0x398c05740a18ff2 0x1f04057c17305ca 0x2240508845108e 0x172424340a180b2) (w 0x12fc20c86bb0c8a 0x1a744c5813e8197 0x270c25f850b0196 0x20bc3df892115aa)) (q (w 0x195c02c8839106a 0x15dc69d40cb8142 0xa345a4871f0ea6 0x22642d2835b0c0e) (w 0x206c70b8329049a 0x270c2a384bf0946 0x195c33284670c8a 0x144076c4190012)))) (q (q (q (w 0x2a32079c7cb0f92 0x1c2c36486ff15c2 0x1a742e48e230dda 0x3de18183050612) (w 0x1b241268d1d0e1d 0x3dc5798de71c2e 0x3b436a805b00c6 0x195c00484590832)) (q (w 0x3cc3fe80ed82e6 0x191435c80cb0142 0x2863f986bb00b2 0x142c02889fb0a89) (w 0x2863fc80590142 0x32e5e7832b0cdd 0x363202cc0590f71 0xc0c34d85c90642))) (q (q (w 0x5cc4e1850b0da6 0x25cc06587d281e7 0x120c4008b6709aa 0x1b7a065c4a3097e) (w 0x1bb44b9873306a6 0x17243038e23078e 0x128c33e83030d36 0xeac27041018a16)) (q (w 0x1c2c150851f05d2 0x1b2412687590ec6 0x2bcc6f38e171af2 0x128c00484670cfa) (w 0x18c02d81731386 0xf9c39986de8247 0x2d9c17b89730dda 0x3b4091810110ea))))) (q (q (q (q (w 0x16c03187f101e6 0x270c251850b0daa 0x119c33e8ad50832 0x28400484590906) (w 0x16602c81730d76 0x1ff2050c2230541 0x1663fc87f300b2 0xfc4006807d0741)) (q (w 0x11e43b788e314f2 0xee419d84590d9a 0x246ce86e481db 0x367435c8b8f01da) (w 0x24322805913ae 0x4066d087b880b3 0x8843e041238012 0x48c02c412f8f96))) (q (q (w 0x142c72e812e827f 0x39743e38059027e 0x20c3ad412f80b2 0x13841ad85cd040e) (w 0x128c03c82f11692 0x1fcc3fd89c31356 0x1aec0b9800908ce 0x1643fe84db0cca)) (q (w 0x1b9426d4079825e 0x1c5a03cc05900f2 0x1ff4041c1730a16 0x1e63fc812f00f2) (w 0x12dc09580df0f9d 0x940c08a790152 0x11cc1cf8c21003e 0x36845de80fd14ca)))) (q (q (q (w 0xcec22c8b811466 0x367435c8b8f0772 0x7e00489d70c8a 0x12fc24089cb0ee1) (w 0xcec22c8b810a86 0x7c2858e5d00a2 0x1ae45c780ed0772 0x1e46ce89d70c8a)) (q (w 0x7e3fc800900b2 0x2400f89190dc9 0x2bc41e4025814a 0x24643fc82f310ea) (w 0x166012801f0012 0x7c40089190011 0x37dc027849e80f3 0x37e2f581f08153))) (q (q (w 0x128403a8973101d 0x16ac27383b901be 0x19f42f5897712be 0x242f187f30b2a) (w 0xee427681b70152 0x242d584590906 0x10c06f40758bd6 0x10e1b9849f009e)) (q (w 0x2efc0fc864f1145 0x4c402b80df0396 0x257c27380750086 0x1f4c5b385e30bd6) (w 0x2409384590fe6 0x1e43fd817305f2 0x1fe402c8025003e 0xff469886e4804b))))))) (q (q (q (q (q (q (w 0x11644808009029e 0x1e7c00640438012 0x1a3452685eb0696 0x13e004845905aa) (w 0x13a02cc4370019 0x7a021c01f0086 0x7e0218009142e 0x10e3f48c250f9d)) (q (w 0xa0c6288a311841 0x3dc369404f88b2 0x2ec20c8173143a 0x1fcc32b856b0fe2) (w 0x7c3fe8009164e 0x7c004804f0f72 0x16fc14140758ff2 0x20f203cc009003e))) (q (q (w 0x3ca054c07505e6 0x1ae405d8173143a 0x3b669986450177 0x2a407682f31095) (w 0x7c0048b270f72 0x1d63fc807500f2 0x307c069891f1349 0x1e62ae86571462)) (q (w 0x116445a80fd0931 0x1ae42f783030012 0x1c9c2ae881500f2 0x2c9c22c864500ea) (w 0x3203ac009003e 0xd1c2df83b917ce 0x120c03a82d514be 0x234004801f08b2)))) (q (q (q (w 0x1d61798801003e 0x270a027c04f0f71 0x2433e8ad50196 0x1443fc87f30ffa) (w 0x6f46d44079824e 0x307c140800d011b 0x20542b289370cba 0x1d42df85eb0aba)) (q (w 0x7e0048459003e 0x8c41f8890f1759 0x9203ac9d7073e 0x96004801f0056) (w 0x7c054c9191001 0x82a065c2f30012 0x30042ae88130372 0x7c22c80250196))) (q (q (w 0x10c43740258012 0x9406584da8087 0x197c2738624804b 0x116448085e70d2a) (w 0x9417586a9142e 0x396a00fc009003e 0x244008c750026 0x1fc435c80208027)) (q (w 0x4c010c6650c8a 0x10aa009c009009a 0x211a012c8ab174a 0x172401288731eae) (w 0x116432b80890d3a 0x4c00f8a810012 0x21ec05d884a8197 0x2ee32287cf107a))))) (q (q (q (q (w 0xc0c439815d0f91 0x195c04480cb004a 0x4c00484590176 0x92044c01f1502) (w 0x21bc41a88690cae 0x2a0400484590112 0x5fa010c021003e 0x964dd806d069e)) (q (w 0x10c06d821505fd 0x3f40e4807519ee 0x36745198c5f092e 0x2422c80130042) (w 0x3ac3774013803e 0x1ee400980090506 0x7c0048459004a 0x4c0048b270fe6))) (q (q (w 0xca2009c7f90ffa 0x172434e830300a2 0x195c20c82571956 0x246d087cf0f82) (w 0x5cc5fd4021803e 0x116401087f30832 0x7c56380090026 0x212478687ca8043)) (q (w 0x8400f80091b42 0x1d402140218026 0x3674519849701fa 0x240098da108b2) (w 0x1f1c0288b4e8087 0x7c0218021108a 0x8600480131b42 0x48c3f984590049)))) (q (q (q (w 0x1ff400f80090026 0x125c03a89668027 0x8400484590026 0xbcc00480a90ff2) (w 0x20e403388728027 0x198c1a7832b13fa 0x7c2d08009029e 0x4c40086570f72)) (q (w 0x9609382ce8043 0x86322801f0042 0x94004804f1001 0x2a4322801f0042) (w 0x2d3a010c7f30012 0x36843dc80258092 0x2df2021c01f0012 0x55c10e82d305ea))) (q (q (w 0x156442382571bce 0x1df43bb80491092 0x212c3e0865716d6 0x8414d8da10086) (w 0x7c00484590cfa 0x317c07040218026 0x2422c80210087 0x2d3c00f40218026)) (q (w 0x12bc20382de809f 0x45400683910f46 0xd3c1958a050fb2 0x39417c849918be) (w 0x11643df814f0cc6 0xdc447187d280cf 0x3f438c87fb05f2 0x53c3678499069e)))))) (q (q (q (q (q (w 0x84009800908b2 0x2403387b9003e 0x7c2d080210026 0x840b9804e8043) (w 0x317c08a80588043 0x13e00484590932 0x10a010c0210fe5 0x404010404388b2)) (q (w 0x16600480130086 0x8402c8025003d 0x1fcc00980090086 0x1fe400980090086) (w 0x20f449f87be8027 0x29a010c45905aa 0x3f401088b50606 0xbcc0048013148a))) (q (q (w 0x291407e801f1a6a 0xb3a010c0090026 0x7c0108645009e 0x2b1c1758a808043) (w 0x240098a17003e 0x297c38688468087 0xbcc346847b17c6 0x7c010882f1096)) (q (w 0x3f422c82d5142e 0x25e40a7834f148a 0x48c02180090026 0x291407e801f1a6a) (w 0x285c3f980130012 0x22009c0090026 0x2422c880112ae 0x4c296852b0772)))) (q (q (q (w 0x862dc8800803f 0x313a021c2f3003d 0x1e2027c4591e5e 0x149c3dc87fd0b36) (w 0x13c00f866506fe 0x14b429583b90086 0xee449380090026 0x10c009852d0a56)) (q (w 0x13c3dc401f8012 0x29042fc8fbc8087 0x14ac1dc850b0012 0x2902027c0130a5a) (w 0x142c02787b902e6 0x14ac1dc80210026 0x8600480130a5a 0x2422c846312cd))) (q (q (w 0x4c296852b0772 0x2402180210f72 0x4c296852b0772 0x149c3fc801f1e1a) (w 0x2c43f9401f8026 0x1fca010c01f0012 0x142c50a4043803e 0x10e00480130086)) (q (w 0x23a44e5843913c1 0x1e7419d84ff00ea 0x59c0b887f30fa6 0x10c296852b0772) (w 0x7c00980090042 0x4e00985270ff2 0x200c3fa8d19016d 0x7e3fe80131386))))) (q (q (q (q (w 0x3782010c0131005 0xbbc719832905c6 0x7e00f87f28087 0x13e37a8ec51af1) (w 0x2aa202cc7ef1732 0x15142048067871a 0x3334316805480eb 0x247419883290496)) (q (w 0xbbc6f18e3305ca 0x7a457d83b10086 0x2e645cb86f50e76 0x14540f485fd0906) (w 0x1e618580f88087 0x14e428a808984ca 0x8400f87b90086 0x38cc58f8328803f))) (q (q (w 0x10241778741170a 0x10e0f48afb0a8a 0x15200fc021003e 0x1fd202ac2e903de) (w 0x7a402c401f803e 0x16c01080750262 0x1fd40f4813100c6 0x19ea00fc7f3003e)) (q (w 0x1d61938059998e 0x1a244a6822f1bb1 0x23b44ce830b0076 0x9945a182711942) (w 0x222053c4830a76 0x14dc02880a71bd6 0x1463f9801f0042 0x1b6c23887650d7d)))) (q (q (q (w 0x276c138845d1ad2 0x1440b9801e8113 0x9943dc401f8fea 0x63c3d88b8880a3) (w 0x4ca053c80b0b66 0x30450f846f071e 0xd43f78aed08a2 0x7c0b9812b0262)) (q (w 0x220a028c0510906 0xd84179855d014e 0x29e00f80130f0a 0x1aec07d8fa70485) (w 0x2a600986450d6e 0x8dc2d98f7518d5 0x2c441158d228163 0x2a4058856b1c5a))) (q (q (w 0x12fc0c1820905ca 0x267422e808911da 0x120c053830b05e6 0x514028801f0a6e) (w 0x3bac768401f80a2 0x7c3fa40519002 0xd4c0328aa8803f 0xd341c883990776)) (q (w 0x158c2b0802f0656 0x143c26084aa805f 0x2b5c3298b6505b2 0xcb419888ff15de) (w 0x16442bd81d50732 0x388c2d2802f0ab2 0x172c0da8f55063e 0x7c3fd841903ce)))))))) (q (q (q (q (q (q (q (w 0xbe3f980210ffa 0x192c20c8a6d05f5 0xbb44cd8deb0ffa 0xbc3f98089899a) (w 0x17443b6402f8042 0x13042658eb51956 0x22b2053c6650832 0x1e1c2e4805d04ae)) (q (w 0x1504232850f1ace 0x2a620c855d1bd6 0x7c0108665014e 0x132c3b640a7805e) (w 0x3ad42e880a90982 0x29c0448419075e 0x1ff4010802f003e 0x393c34080c8805f))) (q (q (w 0xbc3f940899392 0xf9c11688f6805f 0xb941778397183a 0x106c0b581e9015a) (w 0x5d412a8e4f00d6 0x14ec45b8d2a80d7 0xbbc53440a78a2a 0x2d0c75f84cb0982)) (q (w 0xec2054c0a70086 0x143c208853d116e 0xe447a48396815b 0x125c6d88b8c8163) (w 0x2b4058834f06b2 0x37ac4ed850b0a1e 0x32603787868177 0x322065c74116ee)))) (q (q (q (w 0x10440658ae3064a 0x2ec0218b430a82 0x1e7205dc0a91bd6 0x312035c01f00d6) (w 0x18b42598db10222 0x3c646f188f70456 0x5041778ebf1b92 0x1b8c3c58b770e72)) (q (w 0x34ac3a0871b0dd2 0x14fc5a184cb0982 0xc72062c0a70086 0x1b9c36181110282) (w 0xcc4234805d0d96 0xe441cb870f0e16 0xbbc75f83e90bb2 0x10c5a1853f018a))) (q (q (w 0x1fa062c4c1014e 0xfc00681dd0306 0xcac6d883850066 0x127c22d844b08d6) (w 0x143c05680b1069e 0x2e12019c11b0a16 0x1740d081e1030a 0x1d045bb87870966)) (q (w 0x6140f0403f9686 0x2bdc5138325071a 0x104401f865115c6 0x37ac01980430a82) (w 0x2ec03580c513b6 0xbc2fe8483003e 0x1fc409380210292 0xce78687b8805f))))) (q (q (q (q (w 0x38343f9801f005e 0x106412b8058805f 0x133425f887d1106 0xfe29b86450d6e) (w 0xca4671853f072d 0x23b40e881cf1bc2 0x372c185899d014e 0xfe2658013007e)) (q (w 0x10c4b5853f0f11 0x23b4054868903a2 0x372c185899d014e 0x7c01f85fd0042) (w 0xfe26584c1005e 0xfc0108deb00f1 0x117479d402f805e 0x1fca01fcdcb0616))) (q (q (w 0x9247aa402f805e 0xafc3ff40438ba6 0x13043eb873480b3 0xb243dc405d8996) (w 0x233441f406b8ffe 0x1ffa03fc83b00f3 0x10342a240a78b02 0x132c26087350a2a)) (q (w 0xb243df40a982e6 0x176185805c815b 0x17429d82c91e05 0x1ffc01380ad0616) (w 0x17602c80a70152 0x29e18585150d11 0x29a40538bd711ed 0x21cc43e82e505de)))) (q (q (q (w 0x21e41388027119a 0x130402c805d1072 0x35dc3ff40598996 0x20a202cc05900bb) (w 0x1643fa40a7844a 0xf4c4608cd280b3 0x25b440140a98a6e 0x2a670f8c130152)) (q (w 0x172c15f8dfb0f7d 0x20c28580270f92 0x1ff40548cbd18ea 0x1ffc02e80591c3e) (w 0xbc43ee4059897e 0x12b2041c0591ece 0xb243a18809197a 0x20c22c88d71842))) (q (q (w 0x12fc02c87ff004e 0x3c343f940598dca 0x32f43fa408380b2 0x20e25f84cd0106) (w 0x1ee2054ccb10fa1 0x20c3fa88d71022 0x20e25f84cd09aa 0x2c62ae85b306d1)) (q (w 0x216a05dc1791285 0x32f442540c58aea 0x235c07387cf1e1a 0x3c344ee40c990b2) (w 0x31446b85750152 0xcc3f940a98292 0xcc5c087f08067 0x31d407884591e86)))))) (q (q (q (q (q (w 0x12fc06480a911ae 0x20c02c8e0d0fea 0x200a019c51d0ffe 0x2a640084bf0aea) (w 0x288c05487570f71 0xcc3fe80a91e86 0x14743ff808300b2 0x1666bb88008067)) (q (w 0xce04187ff0066 0x1fe2041c0d109bd 0xce3728e870066 0x1ffa054ca6306b9) (w 0x20841dc40338066 0x31635785f10cce 0x32643d84cd10a9 0x216a065c9130f85))) (q (q (w 0x14941a140d1967a 0xcc452340d38a42 0x3961a9851a81b7 0x1b4a075c2c90ffd) (w 0x3b61858ca30206 0xd43658b530225 0x5cc098812b1d16 0x113c19689ee81e7)) (q (w 0x3de23684710cd6 0x31207cc8bb19d5 0x1432062c4f301a6 0x2140cd40fb86d6) (w 0x2f62080c3eb1d9e 0x4461388af305ca 0x4560b982570829 0x48e0d182e303bd)))) (q (q (q (w 0x5cc3fe80331355 0x84a097c7f30f72 0x4fe30081338d3e 0x4be3ff812f1ed9) (w 0x375c27980d312c9 0x4be09786e48283 0x3d0c40140eb81d6 0x20fa0a2c2930287)) (q (w 0x51407541558582 0x1ffc0978a230ffe 0x57629a8504828b 0x17247ab8dbd10d1) (w 0x25b434b8d5d0606 0x4cc0ae8f3d124a 0x180432b869f0aea 0x4ce51186e5004e))) (q (q (w 0x1b940e3813501d1 0x5143fe80270266 0x1fcc07587ff025e 0x2eb41fb814e81d3) (w 0x32f46168a311b36 0x3ae22c88d90682 0x3ac3fa875f0f71 0x1fe428e880301d2)) (q (w 0x20c2097c7ff0e9e 0x1fc41a80eb01e6 0x1ffc01982bf015a 0x4bc3a7848301d2) (w 0x1ff43ff83930ffe 0x2b61798a2e80ff 0x45203fc7ff00fe 0xa4c3dc85cb0b26))))) (q (q (q (q (w 0x1ffc03f80330ffa 0x273c3ff40339006 0x1a7c37240338066 0x1ffc056803280ff) (w 0xb040a187f08067 0x191c03f82c90526 0x1b92019c7ff0066 0xce01987ff1aee)) (q (w 0x370a03fc4d31255 0x24143fe40ad8b32 0x1a7c48d40e98526 0x3a1c40040eb8cae) (w 0x45619a821881e7 0x4be20c81731275 0xafc40189bd0271 0xcc3fb87f9119a))) (q (q (w 0x1ffc14988010ffe 0x15d443b413380d6 0x211a09ac027025e 0x14040138135022a) (w 0x4e61aa89ba826b 0x4d409c81150fe5 0xcc3fb8e0d0a02 0x86208ac1330ffe)) (q (w 0x45440041359852 0x5543e841158ff2 0x22ac07581398ffe 0x164c3ff8355120a) (w 0x140409a87f281d7 0x3cea09ac1331c1a 0x4247aa80650b9e 0x2b612b810b015a)))) (q (q (q (w 0x2b409c8cc71181 0x4d4482841901d6 0x3834280851d0b26 0x4cc12b87ff0fee) (w 0x200401981150ff2 0x2b40198080815b 0xbcc3ff80f30ffa 0x2b662b88028067)) (q (w 0xca075cc5710b5 0x3dca019c6e500ba 0x38b202ec1630bce 0x255458880f388ba) (w 0x4260b9830b133a 0x42e2e885150d05 0x4563f1861b0fb1 0x4ce02d803d072d))) (q (q (w 0x145439e83c31bc5 0x4bc4e18e8b016e 0x1ff40b9841915aa 0x4be401803303ca) (w 0x270c18f83c7016d 0x5cc01985cb15aa 0x1fe409788030ffa 0xbc3fa40b78f72)) (q (w 0xc400980b2805f 0xc605b88010066 0xc205bc0130fed 0x342443a403185e6) (w 0xc0898474825f 0x4e62618af4826b 0x200a0a1c9e9180d 0x2232076ce6301da))))))) (q (q (q (q (q (q (w 0x18c3fd8aed06ee 0x375c098812b00b6 0x3b607681431002 0xe6419181291169) (w 0xcc2cd8dd50656 0x1fc2094c0311002 0xe441a78c0714ca 0x20046ea8dd70656)) (q (w 0xc4019859b0252 0xaf45a18e2c8253 0x142c527895b05de 0x2004279854f1006) (w 0x305c078414384e2 0x2004694804b0fe2 0x4a420381430ff6 0xc407681610062))) (q (q (w 0x102c209806681db 0xb9417783b680cf 0x3c650e8e630da6 0x1bdc2ad875d0105) (w 0x11bc1e181890de2 0x9d450f845113b6 0x166c06d813315da 0x18c03340838066)) (q (w 0x4c4177808300b6 0x3c43fa82f10256 0x19e07680310a6e 0x166c13884a7006d) (w 0x224201bc03302ca 0x11c4191832719b6 0x1fc2041c16508de 0x16941b440db806e)))) (q (q (q (w 0x4542e4855d0c0e 0x1ea41b7836881e3 0x24b422141158aba 0xac42b285210cb2) (w 0xcac078855d022a 0x3c63fd80330b36 0x12c407880831005 0xcc2cd85370266)) (q (w 0xde06d803702ca 0x200c75f85c90c35 0x102c20983830ff6 0x14dc3fa80db006e) (w 0xc407680671002 0xd3c60340378fee 0xcac096824101fa 0x372033c06d1baa))) (q (q (w 0x182423785a50656 0x3364576822b08a2 0xb9401d81eb0962 0x60c52887f51a6a) (w 0x95c63d8187030a 0xfa041c0330b36 0x1fda01fcca301fe 0xc401b808300ce)) (q (w 0xde17988010066 0x18c708804f0e15 0x2fda027c5cb0262 0x3efc20584130382) (w 0x19e2cd837d061a 0x14dc0338253009d 0xc42e580330b36 0x1944072404f806e))))) (q (q (q (q (w 0x172c1858e7f1afe 0x15e4156857a8107 0x18a419188a081b7 0x1c3c3b3808301b6) (w 0x172c2cd8e111d7e 0x94c019853700ce 0xc42e580330b36 0x13e401804f006e)) (q (w 0x20e1ac81a90afd 0x33b206ec5cb04a5 0x95c6558aa30826 0x1b2c3c18113143e) (w 0x374708870f0e22 0x20c44d806d025a 0x14dc033859b0b96 0xdc01888030066))) (q (q (w 0xc601980b7009e 0x220a008c0111001 0xde2418caf0036 0xc601880b90065) (w 0x11646eb8f9907b1 0x1ee401887fc809f 0xc402887fa8063 0x1a40b8813080a3)) (q (w 0x14602887f080cf 0x1fdc034c0210065 0x2de01087f68107 0x2e64198013107d) (w 0x287c0c183ff0f39 0x15c02d806315da 0xa6c03381310256 0xc43fd87f902e6)))) (q (q (q (w 0x1abc298406780a2 0x200401881bb0b12 0x1fdc02880670ff6 0x21dc009885e80a3) (w 0x1abc40588f280cf 0x220c009886481bb 0xcc008805081cb 0x774785824080a3)) (q (w 0x3b4460281830656 0xcc03685a10b66 0x200402880310ff6 0x4c438405185e6) (w 0x33475f40ed90ba 0xe541a98577084a 0x9ac6bc87650732 0x1c2c5ec87510ece))) (q (q (w 0x824172891d015e 0xc2c476899d15e6 0x3dc42ca827117d6 0xc346f340cd8066) (w 0x9d424640f185c6 0x4ac0668aed05ca 0x4c4031805b05de 0xcc2ca80f102e6)) (q (w 0x47828b3081e3 0x16546bc812d0226 0x3b1207fc6f50066 0x1b2c37a80ff0006) (w 0x3fe028870f0e16 0x1bcc37181351999 0x146c0d687610ed6 0x18a43288e3f166a)))))) (q (q (q (q (q (w 0xc3434486850c5a 0x3c406685950bae 0xcc02880310bfa 0xc42fe80cd01fe) (w 0x20c177805105ca 0x33605f883c8107 0xce2078c6e11001 0x1bdc35e873300b6)) (q (w 0xec04e405b8de2 0x18cc69e857d152a 0x16540c4828f0c62 0x2ff201dc03306aa) (w 0x41c47684750412 0x15f207fc2ed1a6e 0xbf43188d3d013a 0x18c1ca8019051e))) (q (q (w 0xbb41aa85950002 0xbf401d40638066 0xbb407f806300b6 0x34dc2ca800506aa) (w 0x165400280f10066 0xee02880830066 0x16e0c282051be9 0x3afc34286510a35)) (q (w 0xc9c3b38a510aee 0x2d3c1a9891d0646 0xcc2ca806d0246 0x399c4ed40639e1a) (w 0x340c3618339084a 0x1ccc3a8875d00de 0xb9448e83270e16 0x9041de82f11ee2)))) (q (q (q (w 0x3c345a78063104e 0x1654036805b0246 0x17f405b82f30066 0xec02880310066) (w 0x1d340b78cfa80b7 0x17f449785130762 0x157c03883bd08a6 0xcc1aa8595104e)) (q (w 0x38ac6e8885880c7 0x1fe408b86e1006e 0x58429e82f105e6 0x142c2038005169e) (w 0x157c03883bd08a6 0x18c1aa8595104e 0xec02d85fd0066 0x1d02002c03100a2))) (q (q (w 0x3e1c57c8b971046 0x1600287b88063 0x5f2018c16d0061 0x35ec217899300ba) (w 0x341c41940378d52 0xee30d882f106e 0x14647f827b0c1d 0x16e09580350261)) (q (w 0x17618580f31339 0x2104417804f1089 0x379c47e404f8fb6 0xc343068e531cfa) (w 0x93475785d3057a 0x23dc5cb840e80c7 0x27a45ab406f923a 0x2184009887c80e3))))) (q (q (q (q (w 0x212450b88548107 0x3c639b87d2813b 0x422079c7a91061 0x99c09840ff85ca) (w 0x4263fa81730256 0x5cc07f87f300e2 0x90a07fc7fb000a 0x45e4ce845d05ca)) (q (w 0x3c66641238616 0x24b413786f5001a 0x148432c82730e16 0x52c1728115043e) (w 0x20bc504804f0562 0x4c2fe855d0246 0x211417887db1d02 0x34b4424404f8066))) (q (q (w 0xbc43ed804f022b 0x20d2027c84b108a 0xdac0098a170152 0x6742858b9a8153) (w 0x48e185899d101a 0x96c378882b0651 0x1fbc0398405199a 0x4ac09886d7006a)) (q (w 0x1e8a039c2e51d16 0x1ea441a87d90116 0xec2e48ebf0a16 0x2a4079807302de) (w 0xdac09182f10bfa 0x391c063403b8066 0x285c59380a9106a 0xee2039c36b16ae)))) (q (q (q (w 0x20c4530842900c2 0x1cc3fe80b110a2 0x48c01d88010066 0x1fec07f804f06d6) (w 0x1fdc01980b7000a 0x1fca008c0330022 0xbbc008403b800a 0x13e0f1812e8023)) (q (w 0x19c4768187007d 0x238201fc0330906 0xfc4768cf5033a 0xfe034803b0022) (w 0x1c2030cf2908f1 0x391c030407182e6 0x285c038883505e2 0x54c68f406188b2))) (q (q (w 0x19fc2a28d750a86 0x1d1c6f386350ca2 0x9d450f80c303ae 0x4ac09880350c22) (w 0x1ccc45b8b3305e2 0x140b983790eba 0xc8c02d40718022 0x3bcc22888910d86)) (q (w 0x61c1d583ad0a36 0x1d9c37f890900a2 0x18c387870b0ea2 0x3ce4178859d04ae) (w 0x1b12028c03305ca 0x1ff45308cef0d5e 0x1f4c02887f90f3a 0x120c1788f390fea))))))))) (q (q (q (q (q (q (q (q (w 0x1fec01d807100c2 0x1a401f8011000a 0xcc027880105de 0x3c43f940119002) (w 0x120c084800505e2 0xee0028011015e 0x210201fc0b30065 0x12d2027c8430546)) (q (w 0x1a4a01dc03b007e 0x1914168403f8012 0x333201dc0330076 0x30c2184051880a) (w 0x1bdc35e87330976 0x2372028c0510de2 0xf241d8865117a2 0x9c42ea8573084e))) (q (q (w 0x18a4572405b933a 0xc2c73f83a90d12 0x16c0b78e6280c3 0x137403085cb0b5a) (w 0x1d443ae8765002e 0xb9448e8de10d92 0x23b45f58af308ba 0x120c138830b05de)) (q (w 0x33a42ea835e802f 0x44c1e6863101b6 0x1cf436580030002 0xb9438386fd0e1e) (w 0x2cc4548857c8007 0x18c413a86c9007a 0x1b1c3788003199a 0xe17782e50e1e)))) (q (q (q (w 0xec24182f1002e 0x1d8a00bc0050022 0xf9c515851b0e76 0x1a2431486510af2) (w 0xf62eb830d0d0a 0x11bc227851b1121 0x1c3c00c85d50ece 0xbbc476811100c2)) (q (w 0x66172803d0616 0x120c01e80170006 0x5e00880050076 0x1f7c7cc80870361) (w 0x258442182f1109e 0x16e01986e10066 0x27c00c803d0005 0xcc00b896100b6))) (q (q (w 0xe00280110076 0x3bd200bc5f310a1 0x1f7400ccd9904c2 0x1abc17880c51082) (w 0xec2b58017013a 0xcc001858f000a 0xd402840178022 0xd609581310fde)) (q (w 0x86a01ec1150fb5 0x1ff4357843f0f2a 0xd40b087f9007a 0x1401d801705e2) (w 0x4401980030b1e 0x33943578018802f 0x6c1788229009e 0x163c00b89610fee))))) (q (q (q (q (w 0x4401d80330006 0xcc32282d1000a 0x21c450b885a8007 0x219a008c013109a) (w 0x258400d825911be 0x460198011007e 0x4401982a3016d 0x2004002803b0006)) (q (w 0x70c26c899a8007 0x1655a888b15c6 0x2132001c2f30005 0x1f7a008c8430026) (w 0x1fda00bc7eb0026 0x134444f401999fe 0xee04987fc806b 0xca01ec0091005))) (q (q (w 0xc3dc403f994e 0x13e15180bc8007 0x28ec1ae84610ea9 0x16e72e800280a3) (w 0xa2030c9391865 0x29c44a0800d18ba 0x16fc291845903fe 0xa62ae87b116da)) (q (w 0xee4344843b19a9 0x32740bd8e6f0b92 0x67407e87e90b0e 0xc2c4ce8ca305e2) (w 0xa406e80e5107a 0xc019855d16da 0xc2c17781168053 0xa4041883900c7)))) (q (q (q (w 0xa601980130aba 0x182038c62b1f7d 0xa2030c42f0a52 0xc02d81d305e6) (w 0x1fc2014c7fb0fee 0x4c031805b80b6 0xa42fe855d0066 0x1fdc03487fb0fee)) (q (w 0x1843bd40298ff2 0x6c37240618d52 0x1fd401480638066 0xcc01487f9013e) (w 0xcc03180b68053 0x142c5198d5680e7 0xb9402e822b0d12 0x22d407e82ef12b6))) (q (q (w 0x19f4138856b0052 0x16e039805b0616 0x20200fc1d3003d 0x16c00f805b05e6) (w 0xc019856b0052 0xa603187f6803f 0x7c01480151005 0x18546e940158066)) (q (w 0x258202dc30b0a26 0x334019805b007e 0x7c1798801025e 0x397400a80290066) (w 0x8400ac7f70006 0x6ac0d740298066 0xc2c1388003024e 0x7c3fd80150906)))))) (q (q (q (q (q (w 0xc72e80290fe2 0xcc32281cc802b 0x39c50d401f802a 0x4c00185331c1a) (w 0x46c22c8c4d0066 0xa600f80031b42 0x11f4195846f0fe9 0xdb401fc44b0f42)) (q (w 0x46c01980131702 0xbbc037405b8006 0x547cf879d1aea 0x2ac1788e2e80bb) (w 0x4f40b0805d00c7 0x12e406b800d010a 0x142c2998b430942 0x46c0098bf1189a))) (q (q (w 0xa402d80330006 0x8cc3fe405d803e 0x18c00a879d0112 0x1184449800d027a) (w 0x46c02d805d08be 0x16e014801f0006 0xfc4006803f0935 0x4c00180d901c6)) (q (w 0x46c02d8e0d0066 0xbc014801f0006 0x1a43fc80330052 0xf5412f83b88053) (w 0x2e22017c00302f6 0xee40fd81fd07b6 0x2c6308d9f1eb6 0x57c0ac802f0122)))) (q (q (q (w 0x1aca005c4fb003a 0xcc32280030202 0x29643fe401d802a 0xd3c00e88eb0ff6) (w 0x155c2858a6311a6 0x33bc4cc84f9001a 0x4c07c807b0b46 0xcc0bd813d193a)) (q (w 0xa400f80030236 0x5400586e4803b 0x5ec08d813d193a 0xa400f801d0006) (w 0x236c001400b80d2 0x1e7444a87fc803b 0xee454586af0fe6 0x5ec6308119193a))) (q (q (w 0xc06c80e3001a 0x9b2017c033002a 0x56c051814703f6 0x35cc04c80b50082) (w 0x200454586af005e 0x327409d83b909f2 0x5ec00a82f3003a 0x3408c802918c2)) (q (w 0xc00580d901c6 0x1143b9400b9c1a 0xc019804700f6 0xfdc3d0401d802a) (w 0xdb424e8029874e 0xc08c80330026 0x105c540402f803a 0x4c00a802f158e))))) (q (q (q (q (w 0xbe00181190066 0x165c00180850f31 0x1e6a01fc0150066 0x3ec3cd4041810a) (w 0x543018032808b 0xdac0148bb0808f 0x4c017803f008e 0x7448340298066)) (q (w 0x1140808872803b 0x167400980f9003a 0x46c00a80330b2e 0xc08d80290006) (w 0x2c00a8033021a 0x10046834003803e 0x1c08c8bc50f42 0xdac278400786d6))) (q (q (w 0x1c02088d3001a 0x2e58287f6800f 0x1fda00ac0030066 0x286c49b40038006) (w 0x561798014803b 0x29d460484e50771 0x543fa401f8d52 0xbe2d087d48053)) (q (w 0xa6001860b0051 0xa43fc8ca70005 0x39cc001c033002a 0xa62858a34802b) (w 0xce18581a70d0d 0x313201fc0031485 0x1b3c21b8a311262 0x106001880108b2)))) (q (q (q (w 0x1b6c127811d0d7d 0x9dc060810f0dba 0x175c4ad82ab06b2 0x218c2ea81a71bd2) (w 0x2a022c30b0b42 0xfc3ff400b8082 0x11e00189d48083 0x252005c00b0081)) (q (w 0x1760ff805b8006 0x2db43d88317126e 0x18e001855d1026 0x1c4c33b8e390e3d) (w 0x6fa034c0030616 0x2554588812b15e6 0xe92037c30b02ca 0xd04070836d00fa))) (q (q (w 0x28419440738006 0x1edc18580770062 0xe1c3e486371886 0x16cc0318c6b0f8e) (w 0x4c3e885eb018a 0x6c3e280730f82 0x3f4309407b8006 0x1f62e5830b0b3e)) (q (w 0x1edc03b8f870711 0x1adc3eb8ae30e06 0xc2c3e586450f8e 0x6c3e280130fa2) (w 0x34c62f40818006 0x20469484f30d1a 0xc00d87c508b2 0x1f1403987c100f6))))))) (q (q (q (q (q (q (w 0x1ee00588010036 0x2c03d84db0f7d 0x11dc14c407b8006 0x21603987f28103) (w 0x18fc00180810cf1 0x16cc4778c6b0c6e 0x1f92040c0030bd6 0x385c111870300d2)) (q (w 0x5cc33b8de70d6e 0xc18586450a6e 0x1adc38187e080d3 0x22bc3e940878006) (w 0x19140378069010e 0x1e7a009c0030026 0x23416e40698006 0x17ac678855d00d2))) (q (q (w 0x4c05b40698006 0x200404080690036 0x136a009c07b010a 0x1284463401b8006) (w 0x6c3f840698826 0x4e40080b30026 0xb3a037c00b0f71 0x4c0378645005a)) (q (w 0x92009c0030016 0x380c30440258006 0x89c2e7855903b6 0xc5203dcb7d02ae) (w 0x17d41d240818006 0xc1a080e106da 0x21e04087fe810b 0x9c09f40898026)))) (q (q (q (w 0x504694408b810a 0x4e00987fe811b 0x24603681a71369 0x5cc5a780850fe5) (w 0x25544ea8834812b 0x21c403b886b04ae 0x35dc0458095011a 0x2c03780130cda)) (q (w 0xc044880108b2 0x310c09284808117 0xc28085e3103e 0xc28085e31166) (w 0x21144b7882e811b 0x101c1318626812b 0x277c5f285450f46 0x2640f988368133))) (q (q (w 0x277c41a40998a26 0x2545ca809910d2 0x1aac38189d500ee 0x3a1c01385b30056) (w 0x32943ec40778006 0xd044ba808d080e 0x144c4ea8003105e 0x1eb2046c0030e96)) (q (w 0x20dc7bb810713b2 0xd044ba89d5185a 0xc013808d108e 0x69c6a887aa811b) (w 0x275461688351eee 0x21a42c9834112ea 0x9c046886b108a 0x1fe2046c0031d0e))))) (q (q (q (q (w 0x22403b808d01d2 0x22c3fb806f0016 0x2e40080131d0e 0x21344ea8b7510ed) (w 0x9c0158081195a 0x164c6e340778006 0x3ddc43e8a930f6a 0xd044ba8c2d119a)) (q (w 0x1dc0d387f30006 0x275403c40778102 0x233443b40798006 0x1de013807900ee) (w 0x1e600189df0629 0x1dc03c89d50fe1 0x1fdc400806f0016 0x1fec00180130116))) (q (q (w 0x292005c013004e 0x1cb414540138006 0x28ca037c0030682 0x10dc445850b1262) (w 0x1fdc18580030016 0x1e6638800a80ef 0x76c13781830531 0x29c414819f12b6)) (q (w 0x2ad46ef82f705d2 0xbc044c0030616 0x1de41dc83df0bfa 0xc0058f2f18ba) (w 0xba46e0860e805f 0x174c12b832901de 0x2ad4044850b0a2e 0xbc3598ac71116)))) (q (q (q (w 0xf7c026867d0cca 0x3cbc62e87790772 0xc2c00580790ff2 0x4c03b87ff0006) (w 0xabc3c6402f8f72 0x144459683090bba 0x69c15d83551532 0xabc01a40778b42)) (q (w 0x87c31085a50cd6 0xfec0e28649026e 0x5f42f083df07ea 0x35ec6c58c01113a) (w 0x1fec40180031026 0x120c026829b00ee 0xd62fe800b016e 0x1d0403286ed00fd))) (q (q (w 0x1de6c98ad90e8a 0xefc1a884bf15a1 0x1dc681897b0a22 0x4e41288eb50b4e) (w 0x119c3fe82570832 0x1f542d080351e5e 0x2c0178015016e 0x7c40140358006)) (q (w 0x7e21788bd1252 0x7c40180370ff5 0x31741dc8483009a 0x7e00187791e5e) (w 0x1e746b98a57156d 0x200c29487fd11ea 0x1de47978c5d0772 0x1f5400f800b0b42)))))) (q (q (q (q (q (w 0x5405b80350ff2 0x1ee43ff8003005e 0x379c17b8054803f 0x2122017c64b0616) (w 0xd6049886100e6 0x21144a8810b13e5 0x16944a840378c96 0xc3c18880371892)) (q (w 0x2c64385cb150e 0x211201bc0030bd6 0xdc6c080730cee 0xde00180350bd6) (w 0x163c6c080730921 0xd42fe85eb006e 0x2a01ac0b70006 0x192c704801f005e))) (q (q (w 0x7a017c7f90016 0x21aa01bc02f0cee 0xdc026c86900c6 0x19dc42e4037805e) (w 0xbe00f802f006e 0xbdc5b180551bcd 0x2c01bc64b0616 0x2172026c595009a)) (q (w 0x2c017804d006e 0xbe05b801f006a 0x166c0058dfd0ced 0x7c01780350ff2) (w 0x25cc1ef801c809b 0x2d9c25f84c30902 0x178c0b98ad51386 0x3b420c882d002e)))) (q (q (q (w 0x7c01a802f009a 0x7c76080030016 0x22bc561401d8ff2 0x2c332802b1086) (w 0x274430402f8006 0x1fda017c467005e 0x1f7a01ac003115e 0x162c07e80351466)) (q (w 0xc2c62a82f70a16 0xa62017c00b005e 0x8ac152826f0d22 0x17ac01782e91052) (w 0x39fc1f6830b05ee 0x2c05b8c550c96 0x7400582f90006 0xaac2bb8846805f))) (q (q (w 0xc2c73f820d1032 0x212201ac1070c96 0x19c2026c09300de 0xbdc155827706ae) (w 0xc2c73f8ca11032 0x156083864b07e6 0x1fea031c595065d 0x154031880300c2)) (q (w 0x1ff429b800b009a 0xbe00e801f005e 0xa6460185e3157d 0x18d470d826f0b4a) (w 0x1dac3a384570a36 0xba415785d103ee 0xbdc6438af31cfa 0x192c1858c551cfe))))) (q (q (q (q (w 0x2c2f5866508ce 0x13629b80b70006 0x300a01ac0550069 0x17ac00586651dc2) (w 0xed43fd80030bc6 0x41c63687d309ea 0x1bc01a87f300c6 0x14dc026800b0bfa)) (q (w 0x74017800b05f2 0x315200ec7ff003e 0x192c7cf82e911f2 0x21144578842805f) (w 0xb3a01ac0030fb6 0x7c093801d0536 0x285c2f187e0803b 0x7e001803519fe))) (q (q (w 0x1ee4026c0030571 0x1fc202ac01d0fe2 0x178c6404063803a 0x314c42440738006) (w 0xbdc04789f080ef 0x217c4908c87150e 0x2c0398cff10ba 0x1e600185e30eee)) (q (w 0xbdc7198e31172d 0xd464385cb150e 0x2c3258079108e 0xd600181490eee) (w 0x1dc01a80190021 0xc2f181270126 0x64012801a8033 0x6602a801d00c6)))) (q (q (q (w 0x218200fc01f0fbd 0xd600188490db2 0x38cc543808f172d 0x54400b87e3003e) (w 0xd412b82f905ee 0xc3bb800b0092 0x64012801b0126 0x5e02a80630036)) (q (w 0x2c04980f50ff9 0x154031801b002e 0x1fec30b87fc8033 0x2124039886a803f) (w 0x60c63781da806b 0x95c0a882e90532 0x64049801f006a 0x6c13e877705ee))) (q (q (w 0x2c00b801d00c6 0x1ea00cc0030bc6 0x1f8c17486170682 0x95c17c81510fb6) (w 0x6c3bb82f70076 0x18c00c80030016 0x6c0128017003a 0x21ca00bc05500c6)) (q (w 0x16742cb8a810056 0x18c3bb801b002e 0x1ee200bc7ff0006 0x6600b80031486) (w 0x2143f98f0d0ff1 0x1f9200ec0170102 0x7e18582f9128a 0x7c41b82951071)))))))) (q (q (q (q (q (w 0x7463388af0096 0x20409380270016 0x200a00ec003002e 0x7e00e80171796) (w 0x963f980910ff9 0x21cc4348173088d 0x24842234035908e 0x9441788351072)) (q (w 0x9c22c8127006a 0x1a9c1a440258006 0x1ff44a283031006 0x49c457804b004e) (w 0x7400f80250006 0x1fdc00b80850102 0xc5400b401d8032 0x41c6f9401f8006))) (q (q (w 0xac4ef87f2804b 0x1fec00e801f0032 0xb1a015c017004e 0x178c0068cd1069e) (w 0x24f434584791152 0x1bc3b7894f0c7a 0x2c332834112ea 0x277c01587f30006)) (q (w 0x1fec00f801d0032 0x2e3f88017004e 0xc00589d5002d 0x18dc66b82868017) (w 0x266a00bc5b318d6 0x200406580198666 0x1f0c00487d1002e 0x17ac0058e730f9a)))) (q (q (q (w 0x5b4090401d8006 0x359a00fc8490fb6 0x1f5c2e588a10b8a 0xa4445402b8832) (w 0x216c41888530616 0xd600c80b68053 0x1eb201dc5971775 0x19c3f18e350176)) (q (w 0x66414b89330076 0xc26680350306 0xbe401480530fe2 0x14dc00385fd0016) (w 0x11442940298ffe 0x1b7201ac85b1082 0x218c22482f71c12 0x200405b82e90c96))) (q (q (w 0xbdc1e2403b8bfa 0x19c423899b1bd6 0x17f401a84cd0076 0x295201ac00b1002) (w 0x172401781910a76 0x192c62a8e7f05ee 0xc2b585fd0016 0xa44394866a805f)) (q (w 0x33c2b285a50772 0x216c06889f7180a 0xd42ae8b6d005e 0xbe001800b1002) (w 0x37ac32582f701ed 0x20c433980b9105e 0x20042fe800b005e 0x4c40080290ffe))))) (q (q (q (q (w 0xbe01987fa8053 0x1fc429b8007016e 0xd65528e7e800f 0xd7c08786e30e7d) (w 0x17542b882791662 0x1146f4895b0556 0xee18581a710c6 0xc60b680311f51)) (q (w 0x17f4540803b0ff5 0x23142e480348077 0x2c2d9803b1016 0x1c3f880b70006) (w 0x1e00980290ffe 0x1c00580090ffd 0xba003c7b90fee 0x2dc00580090bfe))) (q (q (w 0x1fdc00380130f72 0x32407b88488053 0xbdc174800510aa 0x2004185864b16c6) (w 0x8fa002c00b158e 0x3d5417d888f07da 0x216c43e801104ae 0x2c0048801000a)) (q (w 0x4600587f4800b 0xcb469d819d14f5 0x1fec577871f0aba 0x95c3eb8eb512a6) (w 0x1ff420c80430056 0xc1858ae30fe6 0x1d425f83c48057 0xbe20c8eb512a6)))) (q (q (w 0x2b1c33281490055 0x1c01480050022 0xbc194402b8026 0xc43f282570fae) (w 0x1adc008802b003e 0xc2c57180050a6e 0x240098029158e 0x1fc405b80070016)) (w 0x58ffe 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,53),(2,1116992769656274968),(4,17114497145),(5,213),(8,84),(9,327704),(10,1253416),(11,139104395493461),(12,738660166266486869),(13,1499176),(14,1117025205248917528),(16,14429438073),(18,3800421126440300650521),(19,2040039),(22,100613635866649),(25,7932671975375149391913),(27,38388006963239391955583001),(28,7416298264146329247796),(30,14228111481),(31,2039961),(32,1253496),(35,2039991),(36,12281348129),(38,1499289),(39,684615321202122776),(40,9372026980363715403977),(44,16712081532),(45,124259512541371),(46,1017933926738804908),(48,140203907670241),(52,542251892903603425081272418377),(53,8053391384),(56,69826572345391),(62,7932671970977170382903),(64,2039848),(65,1080933187922559062),(67,983080),(75,4169432578455213776921),(77,14942299579106839281668),(79,123703179010133),(86,16711950462),(91,8456708182),(92,819724409534857270),(95,1139528365683712054),(104,9372081013107238641757),(106,38388006706505075197739033),(111,792724803009544232),(117,1121520016501489748),(119,633893310382394418246206496801),(130,1085494518890553545),(143,257513593392104541819395899417),(165,9372026980363782176934),(169,11953873010817193541636),(187,16979255381),(199,139103388934184),(200,72846562344937013403631668),(220,127005338427432),(225,38388006967750691788636218),(226,819750800901324841),(248,792724804889280552),(276,1139542655241158743),(285,4612122918174482235417),(286,1892472),(297,62129789796397),(303,8117490716677745311889),(319,12550823988),(321,1040453574142926980),(329,2039910),(332,97867541938228),(337,8322211925),(343,27448549422),(345,1139528367697264668),(347,5839167517),(354,508963386433019940),(358,1416262035383727805107924779632974452584947736),(359,136351656902697),(394,16710533160),(395,124257967702056),(433,54168150451399864465723891528436350982),(435,1139537157682937943),(474,123705863938064),(490,8302025743298712567953),(513,140754468872356),(537,1153060609001422888),(550,1013432526134952140),(575,97868145918004),(578,3394583760066339667993),(581,8855473066865884733464),(605,1824008432324231172),(629,16980295801),(677,17281444704722641977908873823422398468),(695,572019281995685929),(719,69826370789398),(757,11073388584),(769,126451958226985),(773,6510272597),(785,572017631520391223),(813,1139547059529613432),(825,9298113876332685008950),(850,86321663098932),(856,9187564039927510933664),(865,218254266122244),(868,222652312633348),(886,222105577119788),(890,3252517),(895,3252519),(898,3837138962656105013255),(901,217707194990636),(903,222105241501740),(911,4575053767648745979932),(914,62126098341920),(919,3252549),(931,27381252195),(954,8522967772538641825847),(955,15503646772),(963,414377900197355526),(967,1819484489316114470),(969,9445746393866841956512),(990,563003285440167961),(1011,544997683157966889),(1033,132506654711860),(1035,116556286443604),(1038,38388006891179600975142974),(1073,572017632728244265),(1093,69827377741886),(1098,544997682218082321),(1116,6174728277),(1122,9335137999664616996916),(1130,33854018585813373099032620),(1138,86321931657268),(1147,3320765255823988736044),(1169,990878239953133701),(1172,123705863905296),(1186,62126568054816),(1187,572019278774345760),(1188,114362699776009),(1193,62129386946605),(1194,69822679744544),(1197,69822679760934),(1207,572010484828921881),(1208,69825297047590),(1209,4649007398023202455628),(1217,436895896790343705),(1228,8302034745000006516893),(1229,69827377856604),(1250,4169292949822187552793),(1261,6174711827),(1263,3800421132487614603289),(1276,1017930077441392789),(1280,69826370822199),(1313,16711360564),(1320,3837251556495415623705),(1344,1035937873579024425),(1370,69827377872958),(1371,1278077),(1375,138553901416550),(1401,34088551653395),(1415,1148536116574019785),(1416,69822679752751),(1426,4686036006805034360880),(1433,22542136057861),(1440,69825297080375),(1441,8523595835),(1446,572024229395554336),(1447,40134926139417),(1448,247720521641435143),(1462,132506655056079),(1467,222105241526313),(1480,14362312789),(1482,140754468872379),(1483,1824027674583752780),(1484,1783495277937418316),(1489,563003286044188704),(1497,968388282584014983),(1509,17114800369),(1578,69827377741879),(1579,17114800353),(1581,572024230469492791),(1587,16712081633),(1592,572025878663061559),(1610,720660062951104521),(1622,17114833137),(1623,9371959417022582866041),(1636,123709421158521),(1645,307043285734533586578026397724),(1665,468412297619251205),(1676,508960089911697440),(1686,139104395993245),(1687,3837386660635610390535),(1693,3959873574),(1723,16980582641),(1740,1139543211977023664),(1750,13503521126143398363185),(1755,130857387704455),(1775,4685941425714160394281),(1779,53330475089945),(1783,68726725238869),(1794,17531453733450004876681220),(1829,50583239729157),(1873,123709890199580),(1879,572019282331631663),(1882,508966138500743209),(1886,12483657775),(1888,53332152868889),(1889,4685909891720541560857),(1906,508960090381033489),(1945,1080990367828746281),(1988,22541666271249),(1999,69822142816288),(2002,572010484829167641)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2608124 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x377c003c77506cd 0x165c003401f8616 0x31c4400830b003e 0x2fc33988b8800f) (w 0x120c00580071062 0x1c305885a800f 0x140058009003a 0x8a42ce801e800f)) (q (w 0x20e200ecc711002 0x21f200fc8310fce 0x7c00e885b0fce 0x240028007002a) (w 0x31c402740078016 0x2400387bf0fa2 0x163ff80050016 0x67406f80570261))) (q (q (w 0x260c01b871f1a76 0x25541228b11040a 0xc00885fd02e6 0xc2f58016800f) (w 0x220c068823a802f 0x240088007002e 0x19ca003c1730016 0x5e0058831002e)) (q (w 0x150c2a385150909 0x20c405c8017003b 0x140b9800b000e 0x244b7885a800f) (w 0x22e476180d0802f 0x5e004801702ee 0x5c4188fa5107d 0x1741dc40178012)))) (q (q (q (w 0x69c5a68dac803f 0x2ddc3c782d71402 0xa63c5817312aa 0x2d44599809b016e) (w 0x5c00385fd02e6 0x1e3f880050016 0x6cc02f85cb04b9 0x1bfc36187150262)) (q (w 0x280469d8b99172e 0x1334265871f1682 0x40c00e8003040a 0x4ac57989831622) (w 0x2dc0b9830b12aa 0x95c014401d8022 0x177a014c17312aa 0x254c10483e5058a))) (q (q (w 0x95c6f386ed04a6 0xa443e87250b3a 0x2d44599809b0f16 0x5cc0058009003a) (w 0x1400b80070fe2 0x2c01e40058016 0x5e17b80d4800f 0x143ff401d82e6)) (q (w 0x1ee40018a43000b 0xae02c80048053 0x2f2c040801d1005 0xa4002802b0fe2) (w 0x251c401401d8ffa 0x1a7c400402b82e6 0xc18a86470056 0xbe00180388057))))) (q (q (q (q (w 0xee419e894903bd 0xbc0068461161e 0x25cc2508bb30d4a 0x2e8c68c8407081a) (w 0x120c0b9879d0f7a 0xc2668ee504ae 0xac33286b5156e 0x14dc0d38593128e)) (q (w 0xc5432381730bfa 0x9c3fd80030022 0xc18a8004801b 0x3476087f68057) (w 0x36002801d0052 0x95c0b9811f1289 0x9c0158f330fe6 0x3400e85fd000a))) (q (q (w 0x2312002c7f10052 0x1abc5ca81ff0bca 0xc409800b1002 0x1f1c3578432801b) (w 0x760018005002a 0x9fa014c0030531 0xc0c5402b8006 0xc6001871e805f)) (q (w 0x1dda01ac00308fd 0xc0c840378006 0xee00188128073 0xc5a01ec00311c9) (w 0xc2f540438006 0xb6001802c808b 0x10ca024c0030091 0x53419440038006)))) (q (q (q (w 0x543e5404b8616 0x1ffa00ec801003a 0xa8c3fb8d770066 0x13e00e88010022) (w 0xcc029c03f10f1 0x7402787cb10c2 0x220200ec0110546 0xa8c6bb8cad016e)) (q (w 0x13e00e80111002 0x13c04180530f95 0x7600882a3003a 0x82027c0050ff1) (w 0xce01f87ff0066 0x17544ad82f70599 0x27c65788630bae 0x2c02081a70012))) (q (q (w 0x74009804f0066 0x3af2009c7b90022 0x343fd401d80b6 0xba417b88d4801b) (w 0x1fea019c88b156a 0x3254155403f820a 0x67c0bd803d03be 0x2a040198abf048e)) (q (w 0x712029c30b0cca 0x161c6db8033043e 0x14c2ae8ab50b92 0x3400a830b007e) (w 0x27c05b8013009e 0x27c3fb804f0022 0xfe020804f0022 0xee426b801d11ed)))))) (q (q (q (q (q (w 0xfb44cd8def05d2 0xbdc62a85a50b6a 0xc2c55a85c90072 0x2db401d855d0016) (w 0x18404f87d10f8a 0xfc3e480270f9a 0x13c0098011001a 0x97c2268282801b)) (q (w 0x4e1ea803d1246 0xa006c00d0ff9 0xe00588590d5e 0x11440086af0805) (w 0x207400c401d809e 0xc2c002800b0fea 0x120c022801d0033 0x7401087fe803b))) (q (q (w 0xb3a00ec04f18ce 0x13c00e812718ce 0xc9c528401d801a 0xb3c02280188043) (w 0x13ac40087f5013e 0x2c3228009195e 0x74006804f024e 0xc2c12283288013)) (q (w 0x277c42080eb1b32 0x5dc0b28003102e 0x34b43fb82b30cb6 0x21a001c00b1002) (w 0x9442740198012 0x1ffa01cc30b102e 0x943fb403b8012 0xed4358403d8616)))) (q (q (q (w 0x3e2462a87e30a16 0xf442f8107056e 0x2c01c803b004e 0x13c00e80090006) (w 0x5a01cc019001a 0x69c42185990042 0xc2c0068025001a 0xe43ff80270ff6)) (q (w 0x7400480030032 0x1ffa001c00d009e 0x13c0048003015a 0x260058cc88007) (w 0xe3f880030ff9 0x7840cf82090061 0x543e1400d83be 0x122c03e40178016))) (q (q (w 0xc2fe80150f92 0x256c1378028802b 0x188c2e48587033a 0x14402189f90656) (w 0x17f400580150aba 0x13c022867d0006 0x1f200ac06b002e 0x21c00187fb0b1e)) (q (w 0x7fc0158028802f 0xee403489708033 0xd3c1b8819d0722 0x17242e885850b0e) (w 0x2804702401d8906 0x3abc00e82530b3e 0x5400287f30b36 0xd34007832b0b4a))))) (q (q (q (q (w 0x2c022856307a6 0x17f4027867d00a2 0x5c2ae80430006 0xdc40dc801e801f) (w 0x6200ac5850b0e 0x8e40f840198372 0x63c00a80190296 0x27e4040800f10fe)) (q (w 0x158c1e9834d0046 0x19f4028800b008a 0x10c00185fd009e 0x256a007c0170aba) (w 0xd40a5826f033a 0x3c33285c703f2 0x27e42b1804307a6 0x11400b855d00a2))) (q (q (w 0x19f400185fd0016 0x1c42a5400f809e 0x5672589db08da 0x3c001856f0ff5) (w 0x6602887f2802f 0xc2fe804f0cfa 0x1f4c7518012803b 0xb9c17a80148027)) (q (w 0x24a43ce80130096 0x5c00587f5112a 0xc2ce8257009e 0x5c00e87b9001e) (w 0x4e00b80270ffe 0x5600185fd0031 0x6945a18cdb0f0d 0x1b44e28097001a)))) (q (q (q (w 0xca40b287f5002a 0x19f4002800b0b3a 0xc12b830b009e 0x8f400780170026) (w 0x26641dc4005802e 0x644238abf0f26 0x142c00185fd0d66 0x1946818362801b)) (q (w 0x9e4006854b0002 0x70c25084a90c6a 0x3bc39f87471d6a 0xca417482af02c2) (w 0x2c942e9850b05ee 0x167455a86b31116 0x120c33e85fd0c8a 0x95c1858665009e))) (q (q (w 0x14325800f18b6 0x8f400b40018006 0x2402740018002 0x263ff80058002) (w 0x15bc40b400d8102 0xa4c004400b8016 0x2c5c8864b18b6 0x40028003001a)) (q (w 0xe3ff80070003 0x13c62b80011005 0x6c000c7f10006 0x1ee402680008007) (w 0x26000802d000b 0x2d3c22884d702a5 0x2e00186c90976 0x34bc38283210065))))))) (q (q (w 0xbc397870f0016 0xbdc599870b0dea 0x440028f9f05d2 0x180c00180010092) (w 0x360008003006e 0x95c2ce87050015 0x1bd4397802f001a 0x3e7c599870b0e1e)) (q (w 0x12400282f705d2 0x1c00180010022 0x402387ff0012 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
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
  have u94 := (R u30 Z1500 30)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2608124 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3979 u15 15) u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1076,(R u101 Z1998 101),Z2863⟩,⟨⟨Z179,Z4166,Z179,Z179⟩,(R u121 Z1271 121),(R (R Z2169 u108 108) u122 122),Z3231⟩,⟨Z516,(R u30 Z1525 30),Z2374,Z3503⟩,⟨(R (R Z826 u79 79) u96 96),Z1819,Z2636,Z3816⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4040,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1130 21),Z2033,(R Z2908 u116 116)⟩,⟨(R Z298 u69 69),Z1355,Z2276,Z3292⟩,⟨(R Z559 u79 79),(R u32 (R u30 Z1608 30) 32),Z2409,Z3604⟩,⟨Z942,(R Z1866 u108 108),Z2667,Z3901⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4103,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1170 85),Z2055,(R u121 Z2944 121)⟩,⟨(R u1 Z420 1),(R u92 Z1430 92),Z2330,Z3320⟩,⟨(R (R Z642 u5 5) u15 15),(R u114 Z1752 114),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3661⟩,⟨Z981,(R u37 Z1908 37),(R u114 Z2797 114),Z3928⟩⟩,⟨⟨⟨Z155,Z4129,Z155,Z155⟩,Z1215,(R u121 Z2106 121),(R u121 Z3150 121)⟩,⟨Z495,(R u85 Z1493 85),Z2354,Z3428⟩,⟨Z777,(R Z1788 u33 33),(R (R (R u114 Z2588 114) u116 116) u122 122),Z3752⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1959 37),Z2837,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4022,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u30 (R u21 Z1081 21) 30),Z2016,(R (R Z2881 u64 64) u184 184)⟩,⟨Z185,(R Z1282 u81 81),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z528,(R u32 Z1558 32),Z2380,Z3519⟩,⟨(R (R Z906 u17 17) u50 50),Z1825,(R (R Z2644 u116 116) u123 123),Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4047,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1141 21),Z2042,(R u57 Z2923 57)⟩,⟨(R (R Z352 u69 69) u79 79),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 Z2287 37),Z3298⟩,⟨Z570,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2416,Z3613⟩,⟨Z946,(R (R Z1870 u108 108) u116 116),Z2768,Z3908⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4110,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1189,Z2061,Z3105⟩,⟨(R u65 Z440 65),(R u92 Z1440 92),Z2336,Z3325⟩,⟨Z671,(R u114 Z1757 114),Z2475,Z3668⟩,⟨(R Z986 u81 81),(R Z1931 u166 166),Z2806,Z3933⟩⟩,⟨⟨⟨Z159,Z4134,Z159,Z159⟩,Z1224,Z2122,(R u30 Z3178 30)⟩,⟨Z499,(R u32 (R u30 Z1504 30) 32),Z2359,Z3449⟩,⟨(R u32 Z791 32),Z1798,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3756⟩,⟨(R u92 Z1023 92),(R u37 Z1970 37),Z2841,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4027,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1103 85),Z2022,Z2887⟩,⟨Z190,(R u92 Z1316 92),Z2207,Z3246⟩,⟨(R Z537 u15 15),Z1571,Z2387,Z3525⟩,⟨(R u114 Z924 114),(R (R Z1839 u44 44) u164 164),Z2653,Z3866⟩⟩,⟨⟨⟨Z87,Z4054,Z87,Z87⟩,(R Z1154 u151 151),Z2046,(R u57 Z2927 57)⟩,⟨Z396,(R u92 Z1372 92),(R u101 Z2310 101),Z3307⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),Z1727,(R Z2431 u79 79),Z3637⟩,⟨(R Z957 u17 17),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2778 u50 50) u53 53),Z3915⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4115,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1195,(R u57 Z2074 57),(R u57 Z3117 57)⟩,⟨(R u65 Z447 65),(R (R u92 Z1446 92) u96 96),Z2343,Z3351⟩,⟨Z712,Z1770,(R Z2484 u108 108),Z3694⟩,⟨Z992,(R u101 Z1936 101),Z2814,Z3939⟩⟩,⟨⟨⟨Z163,Z4140,Z163,Z163⟩,(R u57 Z1239 57),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3198⟩,⟨Z503,(R u32 (R u30 Z1512 30) 32),Z2366,Z3488⟩,⟨Z795,Z1808,Z2606,Z3769⟩,⟨(R Z1038 u116 116),(R u37 Z1974 37),Z2851,(R (R Z3965 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4033,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1109 85),Z2028,Z2900⟩,⟨Z288,(R (R Z1339 u94 94) u122 122),(R (R Z2219 u108 108) u123 123),(R Z3260 u123 123)⟩,⟨Z547,(R (R Z1600 u79 79) u96 96),Z2399,Z3559⟩,⟨(R u114 Z929 114),(R (R Z1844 u44 44) u164 164),Z2657,Z3895⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4061,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1159 85),Z2050,(R u121 Z2940 121)⟩,⟨Z403,(R u92 Z1423 92),(R u101 Z2317 101),(R Z3316 u96 96)⟩,⟨(R u92 Z603 92),(R (R Z1737 u33 33) u50 50),Z2437,Z3644⟩,⟨Z969,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2793,(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨⟨Z149,Z4122,Z149,Z149⟩,Z1201,(R u121 Z2093 121),(R u121 Z3137 121)⟩,⟨Z486,(R u21 Z1461 21),Z2347,Z3359⟩,⟨(R Z720 u94 94),Z1775,Z2488,Z3745⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1940 101),Z2826,Z3945⟩⟩,⟨⟨⟨Z175,Z4162,Z175,Z175⟩,(R u57 Z1251 57),(R (R Z2164 u108 108) u122 122),(R (R Z3209 u94 94) u122 122)⟩,⟨Z507,(R u32 (R u30 Z1516 30) 32),Z2370,Z3496⟩,⟨Z814,(R Z1813 u97 97),(R (R Z2615 u59 59) u179 179),Z3794⟩,⟨(R u85 Z1060 85),(R u101 Z1987 101),(R Z2856 u117 117),(R (R Z3972 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3980 u15 15) u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1077 21),(R u101 Z2000 101),Z2869⟩,⟨⟨Z180,Z4167,Z180,Z180⟩,(R u121 Z1274 121),Z2170,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z520,Z1553,Z2375,Z3505⟩,⟨Z883,Z1821,Z2639,Z3817⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4041,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1131 21),Z2034,Z2909⟩,⟨Z332,Z1358,(R u37 Z2278 37),Z3293⟩,⟨(R Z560 u79 79),(R u32 (R u30 Z1609 30) 32),Z2411,Z3608⟩,⟨Z943,(R Z1867 u116 116),(R Z2670 u50 50),Z3902⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4104,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1171 85),Z2056,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u1 Z421 1),(R u92 Z1434 92),Z2332,Z3321⟩,⟨Z651,Z1753,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3663⟩,⟨Z982,(R u37 Z1910 37),(R u114 Z2798 114),Z3929⟩⟩,⟨⟨⟨Z156,Z4130,Z156,Z156⟩,Z1218,(R u121 Z2109 121),(R Z3155 u117 117)⟩,⟨Z496,(R Z1496 u94 94),Z2355,Z3430⟩,⟨Z788,(R Z1791 u33 33),(R (R (R u114 Z2589 114) u116 116) u122 122),Z3753⟩,⟨Z1016,(R u37 Z1960 37),Z2838,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4023,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1083 21),Z2017,(R (R Z2883 u64 64) u184 184)⟩,⟨Z186,Z1288,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3239⟩,⟨Z532,(R u32 Z1560 32),Z2382,Z3521⟩,⟨(R (R Z908 u17 17) u50 50),Z1830,(R (R Z2645 u116 116) u123 123),Z3824⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4048,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1142 21),Z2043,(R u57 Z2924 57)⟩,⟨Z353,(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2299 u173 173),Z3301⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),Z1712,Z2420,Z3632⟩,⟨Z954,(R u37 Z1873 37),Z2769,Z3909⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4112,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1190 32),Z2064,(R u57 Z3106 57)⟩,⟨(R u65 Z441 65),(R (R u92 Z1441 92) u96 96),Z2340,Z3326⟩,⟨(R u30 Z681 30),(R u114 Z1758 114),Z2477,Z3670⟩,⟨(R Z988 u81 81),(R u101 Z1932 101),Z2811,Z3936⟩⟩,⟨⟨⟨Z160,Z4137,Z160,Z160⟩,Z1227,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z500,(R u30 Z1506 30),Z2361,Z3470⟩,⟨Z792,Z1799,Z2594,Z3757⟩,⟨(R u92 Z1026 92),(R u37 Z1971 37),Z2842,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4030,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1105 85),Z2023,Z2888⟩,⟨Z191,(R u92 Z1317 92),Z2211,Z3252⟩,⟨(R Z538 u15 15),(R Z1579 u15 15),Z2388,Z3545⟩,⟨(R u114 Z925 114),(R Z1841 u164 164),Z2654,Z3868⟩⟩,⟨⟨⟨Z88,Z4055,Z88,Z88⟩,(R u85 Z1156 85),Z2047,(R u57 Z2928 57)⟩,⟨Z400,(R u92 Z1375 92),(R u101 Z2311 101),(R Z3312 u96 96)⟩,⟨(R u92 Z594 92),Z1730,(R Z2432 u79 79),Z3639⟩,⟨(R Z959 u17 17),(R u101 Z1889 101),(R u114 Z2790 114),Z3916⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4117,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1197 32),(R u57 Z2076 57),(R u57 Z3118 57)⟩,⟨(R u65 Z449 65),(R u30 (R u21 Z1449 21) 30),Z2344,Z3352⟩,⟨Z715,Z1771,Z2485,Z3703⟩,⟨Z993,(R u101 Z1937 101),Z2815,(R (R Z3940 u15 15) u79 79)⟩⟩,⟨⟨⟨Z164,Z4150,Z164,Z164⟩,(R u57 Z1242 57),Z2148,(R Z3205 u122 122)⟩,⟨Z504,(R u32 (R u30 Z1513 30) 32),Z2367,Z3489⟩,⟨(R u32 Z796 32),Z1809,Z2607,Z3773⟩,⟨(R u21 Z1044 21),(R Z1983 u167 167),Z2852,(R (R Z3969 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u130 130),Z4034,(R (R Z61 u10 10) u130 130),(R (R Z61 u10 10) u130 130)⟩,(R u85 Z1112 85),Z2029,Z2901⟩,⟨Z291,Z1341,(R (R Z2220 u108 108) u123 123),(R Z3262 u123 123)⟩,⟨Z548,(R (R Z1602 u79 79) u96 96),(R Z2404 u15 15),Z3560⟩,⟨(R Z930 u81 81),Z1845,Z2664,Z3896⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4062,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1166 85),Z2051,(R u121 Z2941 121)⟩,⟨Z404,(R u92 Z1424 92),(R u101 Z2320 101),Z3317⟩,⟨(R u92 Z605 92),Z1749,Z2439,Z3645⟩,⟨Z971,Z1905,Z2794,Z3922⟩⟩,⟨⟨⟨Z150,Z4123,Z150,Z150⟩,(R u32 Z1202 32),(R u121 Z2096 121),(R u121 Z3138 121)⟩,⟨Z489,(R u85 Z1487 85),Z2348,Z3424⟩,⟨(R Z721 u94 94),Z1782,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3746⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1941 101),(R Z2829 u53 53),Z3949⟩⟩,⟨⟨⟨Z176,Z4163,Z176,Z176⟩,(R Z1256 u17 17),(R (R Z2166 u108 108) u122 122),(R (R Z3210 u94 94) u122 122)⟩,⟨Z509,(R u30 Z1517 30),Z2371,Z3498⟩,⟨Z816,(R Z1814 u97 97),(R (R Z2616 u59 59) u179 179),Z3795⟩,⟨(R u85 Z1062 85),(R u101 Z1995 101),(R Z2858 u117 117),(R (R Z3974 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4017,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u30 (R u21 Z1078 21) 30),Z2009,Z2875⟩,⟨Z182,(R u121 Z1277 121),Z2185,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z521,(R u32 Z1554 32),Z2377,Z3506⟩,⟨Z894,Z1822,(R (R Z2641 u116 116) u123 123),Z3820⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4043,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1133 21),Z2035,(R Z2910 u116 116)⟩,⟨Z333,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u37 Z2281 37),Z3295⟩,⟨(R Z564 u79 79),(R u32 Z1614 32),Z2413,Z3610⟩,⟨Z944,(R (R Z1868 u108 108) u116 116),Z2753,Z3906⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4105,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1182,Z2057,Z3052⟩,⟨(R (R Z429 u10 10) u137 137),(R u92 Z1435 92),Z2333,Z3322⟩,⟨Z654,(R u114 Z1754 114),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3665⟩,⟨(R Z983 u81 81),(R u37 Z1911 37),Z2799,Z3930⟩⟩,⟨⟨⟨Z157,Z4131,Z157,Z157⟩,Z1220,(R Z2112 u97 97),Z3158⟩,⟨Z497,(R u32 (R u30 Z1501 30) 32),Z2356,Z3441⟩,⟨(R u32 Z789 32),Z1796,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3754⟩,⟨(R u92 Z1017 92),(R u37 Z1961 37),Z2839,Z3957⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4024,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u30 (R u21 Z1084 21) 30),Z2019,(R (R Z2884 u64 64) u184 184)⟩,⟨Z187,(R u30 Z1293 30),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3240⟩,⟨(R Z533 u15 15),(R u32 Z1562 32),Z2383,Z3522⟩,⟨Z920,Z1831,(R Z2646 u123 123),Z3825⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4049,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1143 21),Z2044,(R u57 Z2925 57)⟩,⟨(R Z378 u136 136),(R u92 Z1369 92),(R u101 Z2304 101),Z3302⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z1723,Z2425,Z3633⟩,⟨Z955,(R u37 Z1875 37),(R (R Z2775 u50 50) u53 53),Z3911⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4113,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1191 32),(R u57 Z2067 57),(R u57 Z3111 57)⟩,⟨(R u65 Z443 65),(R (R u92 Z1442 92) u96 96),Z2341,Z3327⟩,⟨(R u30 Z687 30),(R Z1760 u97 97),(R Z2482 u108 108),Z3689⟩,⟨Z989,(R u101 Z1933 101),Z2812,Z3937⟩⟩,⟨⟨⟨Z161,Z4138,Z161,Z161⟩,(R Z1230 u96 96),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3186⟩,⟨Z501,(R u30 Z1507 30),Z2362,Z3473⟩,⟨(R u32 Z793 32),Z1800,Z2600,Z3765⟩,⟨Z1027,(R u37 Z1972 37),Z2849,(R (R Z3963 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4031,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1106 85),Z2025,Z2893⟩,⟨Z284,Z1322,Z2214,(R Z3258 u123 123)⟩,⟨Z542,Z1592,Z2390,Z3550⟩,⟨(R u114 Z927 114),(R (R Z1842 u44 44) u164 164),Z2655,Z3870⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4056,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1157 85),Z2048,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z401,(R Z1393 u123 123),(R u101 Z2313 101),(R Z3314 u96 96)⟩,⟨(R u92 Z597 92),(R (R Z1733 u33 33) u50 50),(R Z2433 u79 79),Z3641⟩,⟨(R Z960 u17 17),(R u101 Z1891 101),(R u114 Z2791 114),Z3917⟩⟩,⟨⟨⟨Z139,Z4120,Z139,Z139⟩,(R u32 Z1199 32),(R u57 Z2080 57),(R Z3129 u53 53)⟩,⟨(R u65 Z450 65),(R u30 (R u21 Z1452 21) 30),Z2345,Z3353⟩,⟨(R Z718 u94 94),Z1773,(R Z2486 u108 108),Z3742⟩,⟨Z995,(R u101 Z1938 101),Z2823,Z3943⟩⟩,⟨⟨⟨Z173,Z4152,Z173,Z173⟩,(R u57 Z1245 57),Z2152,(R (R Z3206 u94 94) u122 122)⟩,⟨Z505,(R u32 (R u30 Z1514 30) 32),Z2368,Z3491⟩,⟨(R u32 Z797 32),Z1810,Z2610,Z3774⟩,⟨(R u21 Z1046 21),(R u101 Z1985 101),(R Z2853 u117 117),(R (R Z3970 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4038,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1128 u94 94),Z2030,(R Z2906 u116 116)⟩,⟨Z293,Z1352,(R (R Z2221 u108 108) u123 123),(R Z3263 u123 123)⟩,⟨Z554,(R (R Z1603 u79 79) u96 96),(R Z2406 u15 15),Z3561⟩,⟨Z936,Z1851,Z2665,(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4063,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1167 85),Z2052,(R u121 Z2942 121)⟩,⟨Z405,(R u92 Z1428 92),Z2325,Z3318⟩,⟨(R Z613 u108 108),(R u114 Z1750 114),Z2444,Z3649⟩,⟨Z972,(R u37 Z1906 37),Z2795,Z3923⟩⟩,⟨⟨⟨Z151,Z4124,Z151,Z151⟩,Z1205,(R u121 Z2100 121),(R u121 Z3143 121)⟩,⟨Z491,(R u85 Z1488 85),Z2352,Z3425⟩,⟨(R Z722 u94 94),Z1785,(R u121 (R u114 Z2516 114) 121),Z3747⟩,⟨(R (R Z1013 u28 28) u148 148),Z1957,(R Z2830 u53 53),Z3950⟩⟩,⟨⟨⟨Z177,Z4164,Z177,Z177⟩,(R u121 Z1265 121),(R (R Z2167 u108 108) u122 122),Z3211⟩,⟨Z512,(R u30 Z1518 30),Z2372,Z3500⟩,⟨Z818,(R Z1817 u97 97),(R (R Z2618 u59 59) u179 179),Z3810⟩,⟨(R u85 Z1066 85),(R u101 Z1996 101),Z2859,(R (R Z3977 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4018,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1080 21),Z2011,(R (R Z2880 u64 64) u184 184)⟩,⟨Z183,(R u121 Z1280 121),Z2188,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z522,(R u32 Z1557 32),Z2379,Z3517⟩,⟨Z897,Z1824,(R (R Z2642 u116 116) u123 123),Z3821⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4046,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1140 21),Z2036,(R Z2911 u116 116)⟩,⟨Z336,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u37 Z2284 37),Z3296⟩,⟨Z565,(R u32 (R u30 Z1620 30) 32),Z2414,Z3612⟩,⟨Z945,(R (R Z1869 u108 108) u116 116),Z2767,Z3907⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4107,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1187 32),Z2058,(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123)⟩,⟨(R u65 Z434 65),(R u92 Z1436 92),Z2335,Z3323⟩,⟨(R (R Z670 u69 69) u79 79),(R u114 Z1755 114),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3666⟩,⟨(R Z985 u81 81),(R u37 Z1913 37),(R Z2803 u117 117),Z3931⟩⟩,⟨⟨⟨Z158,Z4132,Z158,Z158⟩,Z1221,Z2117,(R u30 Z3168 30)⟩,⟨Z498,(R u32 (R u30 Z1503 30) 32),Z2358,Z3447⟩,⟨Z790,Z1797,(R (R u114 Z2592 114) u122 122),Z3755⟩,⟨(R u92 Z1020 92),(R u37 Z1969 37),Z2840,Z3958⟩⟩⟩,⟨⟨⟨⟨Z35,Z4025,Z35,Z35⟩,(R u30 (R u21 Z1085 21) 30),Z2020,(R (R Z2885 u64 64) u184 184)⟩,⟨Z188,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3245⟩,⟨(R Z534 u15 15),Z1566,Z2385,Z3524⟩,⟨(R u114 Z922 114),Z1834,Z2652,Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4053,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1144 21),Z2045,(R u57 Z2926 57)⟩,⟨Z395,(R u92 Z1370 92),(R u101 Z2307 101),Z3304⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1725,(R Z2430 u79 79),Z3635⟩,⟨Z956,(R u37 Z1879 37),(R (R Z2776 u50 50) u53 53),Z3914⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4114,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u32 Z1193 32),(R u57 Z2070 57),(R u57 Z3112 57)⟩,⟨(R u65 Z446 65),(R (R u92 Z1445 92) u96 96),Z2342,Z3328⟩,⟨Z708,Z1765,(R Z2483 u108 108),Z3690⟩,⟨Z990,(R u101 Z1934 101),Z2813,Z3938⟩⟩,⟨⟨⟨Z162,Z4139,Z162,Z162⟩,Z1235,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3187⟩,⟨Z502,(R u32 (R u30 Z1511 30) 32),Z2365,Z3475⟩,⟨(R u32 Z794 32),Z1801,Z2604,Z3767⟩,⟨(R u92 Z1029 92),(R u37 Z1973 37),Z2850,(R (R Z3964 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4032,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1108 85),Z2026,Z2899⟩,⟨Z287,(R u92 Z1328 92),(R (R Z2217 u108 108) u123 123),(R Z3259 u123 123)⟩,⟨Z546,Z1597,Z2394,Z3557⟩,⟨(R u114 Z928 114),(R (R Z1843 u44 44) u164 164),Z2656,Z3871⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4058,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1158 85),Z2049,(R u121 Z2939 121)⟩,⟨Z402,(R u92 Z1422 92),(R u101 Z2316 101),(R Z3315 u96 96)⟩,⟨(R u92 Z599 92),(R (R Z1735 u33 33) u50 50),Z2435,Z3642⟩,⟨(R Z962 u17 17),(R u101 Z1895 101),(R u114 Z2792 114),Z3918⟩⟩,⟨⟨⟨Z141,Z4121,Z141,Z141⟩,(R u32 Z1200 32),(R Z2086 u33 33),(R u121 Z3132 121)⟩,⟨Z455,(R u30 (R u21 Z1456 21) 30),Z2346,Z3357⟩,⟨Z719,Z1774,(R Z2487 u108 108),Z3743⟩,⟨Z1001,(R u101 Z1939 101),Z2824,Z3944⟩⟩,⟨⟨⟨Z174,Z4153,Z174,Z174⟩,(R u57 Z1248 57),Z2161,(R (R Z3207 u94 94) u122 122)⟩,⟨Z506,(R u32 (R u30 Z1515 30) 32),Z2369,Z3495⟩,⟨(R Z799 u15 15),Z1811,Z2613,Z3793⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1986 101),(R Z2855 u117 117),(R (R Z3971 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4039,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1129,Z2031,(R Z2907 u116 116)⟩,⟨(R Z296 u69 69),Z1353,(R Z2222 u123 123),Z3291⟩,⟨Z558,(R (R Z1604 u79 79) u96 96),(R Z2408 u15 15),Z3602⟩,⟨Z941,(R (R Z1865 u108 108) u116 116),Z2666,Z3900⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4064,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1168 85),Z2054,(R u121 Z2943 121)⟩,⟨Z406,(R u92 Z1429 92),Z2329,Z3319⟩,⟨Z618,Z1751,Z2450,Z3651⟩,⟨Z980,(R u37 Z1907 37),(R u114 Z2796 114),Z3924⟩⟩,⟨⟨⟨Z152,Z4126,Z152,Z152⟩,Z1214,(R u121 Z2102 121),(R u121 Z3144 121)⟩,⟨Z492,(R u85 Z1490 85),Z2353,Z3427⟩,⟨(R Z723 u94 94),(R Z1787 u33 33),(R u114 Z2586 114),Z3749⟩,⟨(R (R Z1014 u28 28) u148 148),Z1958,(R Z2832 u53 53),Z3951⟩⟩,⟨⟨⟨Z178,Z4165,Z178,Z178⟩,(R u121 Z1268 121),(R Z2168 u122 122),Z3227⟩,⟨Z515,(R u30 Z1519 30),Z2373,Z3501⟩,⟨Z821,Z1818,(R (R Z2619 u59 59) u179 179),Z3814⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1997 101),Z2862,(R (R Z3978 u15 15) u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
