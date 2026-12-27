import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2614025 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10201423896) (lf 155653) (lf 155653)) (lf 1532079) (lf 7449731087) (lf 811059)) (node (node (lf 110510650499205) (lf 116560312827956) (lf 110510650499205) (lf 110510650499205)) (lf 6863008549520194945170) (lf 52232641372183) (lf 141304224686305)) (node (node (lf 30238247673875) (lf 15772319828) (lf 30238247673875) (lf 30238247673875)) (lf 864795044787683500) (lf 139103322218715) (lf 3244337)) (node (lf 53328528777241) (lf 5839052807) (lf 6644359207) (lf 3359079))) (node (node (node (lf 4630585349) (lf 15033171996) (lf 4630585349) (lf 4630585349)) (lf 12684992653) (lf 53331750412305) (lf 8523833435)) (node (node (lf 13892722831) (lf 12214689846) (lf 13892722831) (lf 13892722831)) (lf 1396149973036613654) (lf 123709622509769) (lf 3350935)) (node (node (lf 14429642899) (lf 138553498501216) (lf 14429642899) (lf 14429642899)) (lf 140200551866551) (lf 69825498701903) (lf 3309885)) (node (lf 417827) (lf 1477224663142137864) (lf 1007723) (lf 3539313))) (node (node (node (lf 1543577607) (lf 13422362659) (lf 1543577607) (lf 1543577607)) (lf 11745419407) (lf 132506252353737) (lf 139105067180221)) (node (node (lf 5570224147) (lf 16913006716) (lf 5570224147) (lf 5570224147)) (lf 16711688361) (lf 9150562459341049888920) (lf 3375385)) (node (lf 10268893333) (lf 17248559265) (lf 17114587355) (lf 3457353)) (node (lf 1368103) (lf 1925327) (lf 9298240007368015970476) (lf 3383707))) (node (node (node (lf 40134925950983) (lf 13087604776) (lf 40134925950983) (lf 40134925950983)) (lf 106114751766697) (lf 1744981) (lf 1153061709118554302)) (node (node (lf 29138736029701) (lf 16912449603) (lf 29138736029701) (lf 29138736029701)) (lf 1548349) (lf 53332555816989) (lf 3227941)) (node (lf 51131384569883) (lf 117111747322053) (lf 123710025212113) (lf 3408215)) (node (lf 26940786663433) (lf 15906513101) (lf 1080995317913600174) (lf 123154966773776)))) (node (node (node (node (lf 1335429) (lf 138548666662936) (lf 1335429) (lf 1335429)) (lf 1417261) (lf 16040730831) (lf 2056403)) (node (node (lf 110512261177481) (lf 15772057652) (lf 110512261177481) (lf 110512261177481)) (lf 1387141674136125460) (lf 1540282755446259734) (lf 141303956119745)) (node (node (lf 47832447000599) (lf 139652204838996) (lf 47832447000599) (lf 47832447000599)) (lf 69823216672815) (lf 139103322218701) (lf 3424565)) (node (lf 1297089471455658000) (lf 118210990497927) (lf 196819963920422) (lf 3506535))) (node (node (node (lf 4630814725) (lf 2031644) (lf 4630814725) (lf 4630814725)) (lf 1433647) (lf 53331750363153) (lf 16980598971)) (node (node (lf 927837190414786694) (lf 138550679928886) (lf 927837190414786694) (lf 927837190414786694)) (lf 16711606453) (lf 119311441666201) (lf 3522821)) (node (node (lf 118209782145159) (lf 2031723) (lf 118209782145159) (lf 118209782145159)) (lf 17114325175) (lf 12913288357382577635406) (lf 3309887)) (node (lf 1859747) (lf 13490512009) (lf 1941613) (lf 3252619))) (node (node (node (lf 4765048839) (lf 15033720928) (lf 4765048839) (lf 4765048839)) (lf 8781505959783715618958) (lf 8855446076609906966672) (lf 1153060609606910140)) (node (node (lf 10403111059) (lf 14227767363) (lf 10403111059) (lf 10403111059)) (lf 1116998272919437480) (lf 6241869851) (lf 3490073)) (node (lf 10805780629) (lf 581699) (lf 17114587343) (lf 3195211)) (node (lf 30239321546759) (lf 1679437) (lf 7584210991) (lf 3506559))) (node (node (node (lf 22541666230281) (lf 123156577386536) (lf 22541666230281) (lf 22541666230281)) (lf 132504104607913) (lf 1531274456545771540) (lf 141304359002361)) (node (node (lf 46732801187861) (lf 116561655005256) (lf 46732801187861) (lf 46732801187861)) (lf 68723570810925) (lf 53332555767885) (lf 3408169)) (node (lf 85837127537679366701088780) (lf 14295867589) (lf 9445746397716005191888) (lf 3539287)) (node (lf 1333091880732491784) (lf 13758931085) (lf 1657386792662171728) (lf 10200834072)))) (node (node (node (node (lf 1597575) (lf 11274616860) (lf 1597575) (lf 1597575)) (lf 4094009381) (lf 13893165199) (lf 1728691)) (node (node (lf 112709673787525) (lf 139650057355316) (lf 112709673787525) (lf 112709673787525)) (lf 12685058197) (lf 999917878962176150) (lf 3162371)) (node (node (lf 10256777044238822162438) (lf 131955757547606) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 12953575611) (lf 1135030266232520908) (lf 3359031)) (node (lf 12953329809) (lf 963883583311200390) (lf 2040009) (lf 3342701))) (node (node (node (lf 11074084997) (lf 11275624488) (lf 11074084997) (lf 11074084997)) (lf 4228243495) (lf 132505178595529) (lf 2072701)) (node (node (lf 114910844559501) (lf 13423345736) (lf 114910844559501) (lf 114910844559501)) (lf 16711606441) (lf 123709622493337) (lf 3178765)) (node (node (lf 13745439023113) (lf 17047576702) (lf 13745439023113) (lf 13745439023113)) (lf 12953575585) (lf 123710025162959) (lf 3227973)) (node (lf 10773096719422698307588) (lf 745551) (lf 13429788191944845393964) (lf 3375485))) (node (node (node (lf 11208351879) (lf 2031651) (lf 11208351879) (lf 11208351879)) (lf 26941055115281) (lf 5704933395) (lf 2089087)) (node (node (lf 15944596496403) (lf 15033172035) (lf 15944596496403) (lf 15944596496403)) (lf 4228358203) (lf 14967087323) (lf 3375389)) (node (lf 7969714099905612644488) (lf 1630403) (lf 53332689952801) (lf 3359055)) (node (lf 3691307015) (lf 5436448781) (lf 8523735087) (lf 92368640737296))) (node (node (node (lf 79791760533807327459983364) (lf 16644374568) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3691421747) (lf 121510330785941) (lf 141304358969569)) (node (node (lf 117110136283283) (lf 15772221512) (lf 117110136283283) (lf 117110136283283)) (lf 11658900734477227884572) (lf 53332555702301) (lf 3522857)) (node (lf 855771900466610318) (lf 7822338331541218279556) (lf 9445746397715736690848) (lf 3318163)) (node (lf 483373) (lf 8707854109071898083468) (lf 1657386792661942320) (lf 100065759117336)))) (node (node (node (node (lf 1089541) (lf 1597468) (lf 1089541) (lf 1089541)) (lf 11879686285) (lf 1712209) (lf 2056315)) (node (node (lf 1171471) (lf 109963377180726) (lf 1171471) (lf 1171471)) (lf 34638307581975) (lf 123709622509781) (lf 3252619)) (node (node (lf 12282175639) (lf 15033262176) (lf 12282175639) (lf 12282175639)) (lf 140200686117047) (lf 53332690034775) (lf 3506487)) (node (lf 123708011454617) (lf 44535120437257) (lf 1925227) (lf 3441009))) (node (node (node (lf 11074183301) (lf 1572899) (lf 11074183301) (lf 11074183301)) (lf 12819243183) (lf 132505178595473) (lf 1711436586065690684)) (node (node (lf 7674638256168252850312) (lf 1572971) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16711688373) (lf 136904298930377) (lf 3391763)) (node (node (lf 1261025489527685140) (lf 16913465468) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12953559201) (lf 15101321423) (lf 3342663)) (node (lf 12148121765) (lf 1794253) (lf 139104396091565) (lf 3473789))) (node (node (node (lf 7305658333200028598407) (lf 98967321215016) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11216124826914795126800) (lf 14698586323) (lf 1720444884831944766)) (node (node (lf 46732801122323) (lf 16107044931) (lf 46732801122323) (lf 46732801122323)) (lf 12819341499) (lf 9224371956933029675162) (lf 3522845)) (node (lf 14698111123) (lf 46734412161093) (lf 12986944728738600452128) (lf 3473749)) (node (lf 783718705347707014) (lf 7315628109) (lf 132507191861423) (lf 13087408144))) (node (node (node (lf 110511187370119) (lf 12886376500) (lf 110511187370119) (lf 110511187370119)) (lf 3691405331) (lf 972894631594852500) (lf 141304358772929)) (node (node (lf 810731505810817156) (lf 139651399532616) (lf 810731505810817156) (lf 810731505810817156)) (lf 106115557138605) (lf 68725718491165) (lf 3260715)) (node (lf 999903581619536014) (lf 5839069255) (lf 1941701) (lf 3473761)) (node (lf 1417379) (lf 7449747535) (lf 1007715) (lf 109961363914776))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15771828248) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925295) (lf 100949364644900102929432590) (lf 679987)) (node (node (lf 110511187370117) (lf 117659824472116) (lf 110511187370117) (lf 110511187370117)) (lf 1482805) (lf 1540282755446358086) (lf 141304224686273)) (node (node (lf 47830433718291) (lf 131955623329876) (lf 47830433718291) (lf 47830433718291)) (lf 1135011022429913260) (lf 139103053766869) (lf 3309873)) (node (lf 53328528777233) (lf 98530627489893313900199942) (lf 196819964149830) (lf 3408231))) (node (node (node (lf 2483134469) (lf 876572) (lf 2483134469) (lf 2483134469)) (lf 15906349229) (lf 53331750395977) (lf 8523833403)) (node (node (lf 113811198713999) (lf 15772074038) (lf 113811198713999) (lf 113811198713999)) (lf 12819292311) (lf 136904298930391) (lf 3416479)) (node (node (lf 118209782145171) (lf 139653010145376) (lf 118209782145171) (lf 118209782145171)) (lf 17114325179) (lf 69825364451415) (lf 3211583)) (node (lf 1351843) (lf 119310502125765) (lf 1941739) (lf 3359091))) (node (node (node (lf 4764803079) (lf 13423108168) (lf 4764803079) (lf 4764803079)) (lf 16040452263) (lf 123709085524113) (lf 139105067049149)) (node (node (lf 82814444134824463330082835) (lf 17047224446) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16711688345) (lf 9150593986187843141784) (lf 3408153)) (node (lf 10805780631) (lf 9445602264933595480224) (lf 140202699579599) (lf 3490121)) (node (lf 30239724216359) (lf 1794243) (lf 1957999) (lf 3408255))) (node (node (node (lf 22541666164741) (lf 109962437656616) (lf 22541666164741) (lf 22541666164741)) (lf 106114751766673) (lf 51132995625029) (lf 1153061709118423230)) (node (node (lf 46730922074117) (lf 16913031292) (lf 46730922074117) (lf 46730922074117)) (lf 33539064504349) (lf 68725718605909) (lf 3309861)) (node (lf 51129505521677) (lf 13758963909) (lf 123710025179345) (lf 3424599)) (node (lf 1333091880732508196) (lf 14027432077) (lf 1144045712696787118) (lf 16644177936)))) (node (node (node (node (lf 1597573) (lf 139648178307096) (lf 1597573) (lf 1597573)) (lf 3288703013) (lf 14027448463) (lf 2056371)) (node (node (lf 6198790635083801870468) (lf 131953475846196) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1387137825643986964) (lf 12617996332616565440534) (lf 141303419248833)) (node (node (lf 47832446984211) (lf 123159664394326) (lf 47832446984211) (lf 47832446984211)) (lf 1432179320012849198) (lf 139103053717709) (lf 3473717)) (node (lf 10805780625) (lf 118211393151111) (lf 2040049) (lf 3539303))) (node (node (node (lf 78582687194285503361908741) (lf 16912449564) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 3288719399) (lf 62127843385361) (lf 17114816731)) (node (node (lf 44531361882121) (lf 139650191573046) (lf 44531361882121) (lf 44531361882121)) (lf 12953510057) (lf 136903762043033) (lf 3547567)) (node (node (lf 7896026202252887867526) (lf 2031851) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 17114325167) (lf 123710025195735) (lf 3350935)) (node (lf 1351717) (lf 119311039013001) (lf 68727060930637) (lf 3449251))) (node (node (node (lf 10134560903) (lf 1335403) (lf 10134560903) (lf 10134560903)) (lf 1450033) (lf 1728595) (lf 1153060609606779068)) (node (node (lf 12013756563) (lf 14228676692) (lf 12013756563) (lf 12013756563)) (lf 1116992775226982552) (lf 6376087635) (lf 3522841)) (node (lf 10268876937) (lf 680003) (lf 9371954918371161194702) (lf 3244363)) (node (lf 3691323431) (lf 5436448837) (lf 69826572574799) (lf 3539327))) (node (node (node (lf 40133852274697) (lf 11275165736) (lf 40133852274697) (lf 40133852274697)) (lf 132504104607889) (lf 1531270608053633044) (lf 141304359002353)) (node (node (lf 46732801122309) (lf 117661166649416) (lf 46732801122309) (lf 46732801122309)) (lf 68723570810909) (lf 68725987057749) (lf 3424553)) (node (lf 85837127663781805736280084) (lf 117111747289221) (lf 8302034753247350751392) (lf 3178845)) (node (lf 1384613) (lf 15906611405) (lf 1657386792662171696) (lf 10939990040)))) (node (node (node (node (lf 1335443) (lf 12080021532) (lf 1335443) (lf 1335443)) (lf 3020201997) (lf 16040845519) (lf 137454121795762)) (node (node (lf 112711552868493) (lf 12886392886) (lf 112711552868493) (lf 112711552868493)) (lf 12148056213) (lf 972895731106496662) (lf 3187075)) (node (node (lf 10268893331) (lf 16644751446) (lf 10268893331) (lf 10268893331)) (lf 140200686117051) (lf 1135028616763703500) (lf 3408183)) (node (lf 15100813457) (lf 1646665) (lf 2039977) (lf 3285391))) (node (node (node (lf 10000375941) (lf 12080021539) (lf 10000375941) (lf 10000375941)) (lf 7449468967) (lf 114912858284177) (lf 68727731888189)) (node (node (lf 6493974569610265067656) (lf 14228652116) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16711606425) (lf 136903762026697) (lf 3244301)) (node (node (lf 18143619751945) (lf 16644964464) (lf 18143619751945) (lf 18143619751945)) (lf 17248559295) (lf 140202833862871) (lf 3260741)) (node (lf 10773132750418740527108) (lf 12175328519692063703106) (lf 16980517101) (lf 3391869))) (node (node (node (lf 13355835527) (lf 2031779) (lf 13355835527) (lf 13355835527)) (lf 62125695672361) (lf 6107619411) (lf 69826438225983)) (node (node (lf 29138736029715) (lf 15033983072) (lf 29138736029715) (lf 29138736029715)) (lf 4094124083) (lf 14832853147) (lf 3391773)) (node (lf 1269787) (lf 1728707) (lf 1585320401457348688) (lf 3375445)) (node (lf 88858040197222780681601030) (lf 6241755205) (lf 69826438094895) (lf 98965710602256))) (node (node (node (lf 84122371432583) (lf 138549740404776) (lf 84122371432583) (lf 84122371432583)) (lf 3959857203) (lf 121510330671253) (lf 141304358969537)) (node (node (lf 117108257235077) (lf 131954818023496) (lf 117108257235077) (lf 117108257235077)) (lf 106115557187765) (lf 68725987057693) (lf 3162411)) (node (lf 999887088542466190) (lf 1630279) (lf 9445746396616225063072) (lf 3375457)) (node (lf 483375) (lf 1695823) (lf 1657386792527724592) (lf 12886147096)))) (node (node (node (node (lf 872488965) (lf 13422362652) (lf 872488965) (lf 872488965)) (lf 15906250925) (lf 53331750412361) (lf 8523849851)) (node (node (lf 9731956871) (lf 116560447045686) (lf 9731956871) (lf 9731956871)) (lf 1396149973036711974) (lf 119311441764553) (lf 3260675)) (node (node (lf 14429659287) (lf 15772418144) (lf 14429659287) (lf 14429659287)) (lf 12953575599) (lf 69825498701915) (lf 3522871)) (node (lf 123708011454609) (lf 1477224663142154308) (lf 893035) (lf 3457393))) (node (node (node (lf 13221666949) (lf 1573027) (lf 13221666949) (lf 13221666949)) (lf 11879702671) (lf 123709085556937) (lf 1711436586065559612)) (node (node (lf 7674638256168252833928) (lf 1925312) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16711590057) (lf 123709622395033) (lf 3277077)) (node (node (lf 1261021641035644936) (lf 17047683198) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 141300197728433) (lf 17114603743) (lf 3375433)) (node (lf 11611185285) (lf 1925325) (lf 16980484301) (lf 3506557))) (node (node (node (lf 1122313) (lf 100066832859176) (lf 1122313) (lf 1122313)) (lf 106114751783081) (lf 14295916691) (lf 1720444884026638398)) (node (node (lf 15944596496389) (lf 16107724912) (lf 15944596496389) (lf 15944596496389)) (lf 12819325083) (lf 1810525) (lf 3211553)) (node (lf 14698373275) (lf 46734143692805) (lf 1585320401457250336) (lf 3490133)) (node (lf 1384489) (lf 7315496973) (lf 140203773255855) (lf 109960827043856))) (node (node (node (lf 110512261111943) (lf 12080144436) (lf 110512261111943) (lf 110512261111943)) (lf 12550840499) (lf 990909030104334484) (lf 141304224751857)) (node (node (lf 954846693886673028) (lf 117661971955796) (lf 954846693886673028) (lf 954846693886673028)) (lf 139101174472885) (lf 105180088500219139439820828) (lf 3309867)) (node (lf 999903581216882830) (lf 47833655336967) (lf 1941669) (lf 3490145)) (node (lf 1532077) (lf 6375989319) (lf 1007699) (lf 116558433779736))))) (node (node (node (node (node (lf 1106053) (lf 131951596797976) (lf 1106053) (lf 1106053)) (lf 1532067) (lf 14027448519) (lf 1666398938913718322)) (node (node (lf 110512261111941) (lf 123157382692916) (lf 110512261111941) (lf 110512261111941)) (lf 11363464594523139899412) (lf 1540282755446358038) (lf 141304224555201)) (node (node (lf 30238247673863) (lf 16644735060) (lf 30238247673863) (lf 30238247673863)) (lf 1564735) (lf 123709890928845) (lf 3375413)) (node (lf 53328528744465) (lf 118211393167559) (lf 196819964149798) (lf 3424615))) (node (node (node (lf 2483200005) (lf 1925148) (lf 2483200005) (lf 2483200005)) (lf 15906218125) (lf 62128917192781) (lf 17114833147)) (node (node (lf 13892706439) (lf 131953610063926) (lf 13892706439) (lf 13892706439)) (lf 855784546461073558) (lf 123709622509721) (lf 3449251)) (node (node (lf 14429642887) (lf 16107044971) (lf 14429642887) (lf 14429642887)) (lf 12819292335) (lf 69825364418639) (lf 3244351)) (node (lf 1368227) (lf 13490512069) (lf 1958123) (lf 3391859))) (node (node (node (lf 2617434119) (lf 14228414548) (lf 2617434119) (lf 2617434119)) (lf 16040583343) (lf 132506252353681) (lf 139104127525053)) (node (node (lf 10134659219) (lf 13422362691) (lf 10134659219) (lf 10134659219)) (lf 16711491737) (lf 1794139) (lf 3424537)) (node (lf 10268893321) (lf 1597507) (lf 14967038159) (lf 3539273)) (node (lf 25841275035655) (lf 1925339) (lf 8523751535) (lf 3441023))) (node (node (node (lf 40133852209157) (lf 116559507521576) (lf 40133852209157) (lf 40133852209157)) (lf 132504104607917) (lf 51132995510293) (lf 1153061708313116862)) (node (node (lf 46732801155093) (lf 17046683715) (lf 46732801155093) (lf 46732801155093)) (lf 68723570860085) (lf 51133398294557) (lf 3309863)) (node (lf 51131384602653) (lf 14295834821) (lf 123709890961617) (lf 3473751)) (node (lf 1333088032240467976) (lf 14832738501) (lf 1974385) (lf 138548129792016)))) (node (node (node (node (lf 1204359) (lf 286748) (lf 1204359) (lf 1204359)) (lf 4094042157) (lf 14966972615) (lf 1859795)) (node (node (lf 7379454313395251101828) (lf 16644472884) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11363464594523139899412) (lf 122610110881943) (lf 9482770506747171700960)) (node (node (lf 47832446984199) (lf 14362173526) (lf 47832446984199) (lf 47832446984199)) (lf 1432213954964701230) (lf 1008927827197329612) (lf 3506485)) (node (lf 12953329817) (lf 927851487757353094) (lf 1974473) (lf 3178861))) (node (node (node (lf 9463472261) (lf 17046683676) (lf 9463472261) (lf 9463472261)) (lf 4228259887) (lf 62128917192721) (lf 17114816699)) (node (node (lf 82209907429036952849072136) (lf 1572931) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12953510041) (lf 123709622493385) (lf 3383707)) (node (node (lf 1253401) (lf 16912449643) (lf 1253401) (lf 1253401)) (lf 12953575613) (lf 140202833862875) (lf 3547567)) (node (lf 29140078370853) (lf 7969930299079227113608) (lf 68727060930605) (lf 3187075))) (node (node (node (lf 11208302727) (lf 1925283) (lf 11208302727) (lf 11208302727)) (lf 26941189333009) (lf 5839167571) (lf 1139548160517701820)) (node (node (lf 7748434236364146507923) (lf 14362001475) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1116998272919339160) (lf 6376087579) (lf 3244315)) (node (lf 14563942553) (lf 811075) (lf 1843297) (lf 3293515)) (node (lf 2751782919) (lf 6241787981) (lf 69826572574767) (lf 83572547584016))) (node (node (node (lf 40134926016521) (lf 15771959336) (lf 40134926016521) (lf 40134926016521)) (lf 8855301943827497320616) (lf 12544200348022960848916) (lf 141304359002337)) (node (node (lf 83418980840616371454885892) (lf 123158724870216) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 68723570745373) (lf 53332555767837) (lf 3457321)) (node (lf 85837127663781805736230924) (lf 13758931077) (lf 9445746397716005191840) (lf 3277149)) (node (lf 1450153) (lf 14832738445) (lf 13577312605488510795824) (lf 92369177608216)))) (node (node (node (node (lf 1597587) (lf 12214255644) (lf 1597587) (lf 1597587)) (lf 7315234829) (lf 16040714383) (lf 2105593)) (node (node (lf 94567664820356) (lf 12214362166) (lf 94567664820356) (lf 94567664820356)) (lf 846776247694688404) (lf 999917878962077846) (lf 3195139)) (node (node (lf 118207768879251) (lf 138552827412566) (lf 118207768879251) (lf 118207768879251)) (lf 106115691372719) (lf 1135030266232471756) (lf 3424567)) (node (lf 15101075617) (lf 44535120453701) (lf 1646761) (lf 3375473))) (node (node (node (lf 11074117765) (lf 12080930868) (lf 11074117765) (lf 11074117765)) (lf 7449600047) (lf 132506252353743) (lf 68726792364093)) (node (node (lf 7674566190327676371080) (lf 14362869846) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12953493673) (lf 119311307448473) (lf 3326221)) (node (node (lf 10330320810210796666888) (lf 138554572243056) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 141300197744801) (lf 15101321431) (lf 3342661)) (node (lf 11611218085) (lf 1695949) (lf 16175177933) (lf 3416479))) (node (node (node (lf 13355901063) (lf 16912769148) (lf 13355901063) (lf 13355901063)) (lf 62125695639569) (lf 5839151123) (lf 1720444884832075870)) (node (node (lf 46730922074131) (lf 1925187) (lf 46730922074131) (lf 46730922074131)) (lf 8254906427) (lf 14967070931) (lf 3440925)) (node (lf 1270064576834265106) (lf 1859779) (lf 12986944728738600452128) (lf 3391829)) (node (lf 100617059360903) (lf 7315497029) (lf 140203907735759) (lf 100065222246416))) (node (node (node (lf 92918464454791) (lf 139649252048936) (lf 92918464454791) (lf 92918464454791)) (lf 3557187603) (lf 990910679573217476) (lf 141304358904033)) (node (node (lf 117110136316053) (lf 16644636744) (lf 117110136316053) (lf 117110136316053)) (lf 139101174472891) (lf 68725718556749) (lf 3195179)) (node (lf 999903581619568790) (lf 47834058006599) (lf 1859683) (lf 3408225)) (node (lf 10994736881380318609442) (lf 5436465223) (lf 16175177937) (lf 10201096216)))) (node (node (node (node (lf 1409359877) (lf 14227767324) (lf 1409359877) (lf 1409359877)) (lf 12684992677) (lf 62127843434569) (lf 8389615707)) (node (node (lf 96216999387271) (lf 117659958689846) (lf 96216999387271) (lf 96216999387271)) (lf 1396149973036711958) (lf 136903762043093) (lf 3293443)) (node (node (lf 118207768879239) (lf 131956428636256) (lf 118207768879239) (lf 118207768879239)) (lf 140200686117039) (lf 53332690001999) (lf 3178813)) (node (lf 303139) (lf 1477220814650114056) (lf 909419) (lf 3482023))) (node (node (node (lf 7231862348606289805445) (lf 1335363) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040468655) (lf 132506252353741) (lf 1711436585126035516)) (node (node (lf 1204243) (lf 16107700336) (lf 1204243) (lf 1204243)) (lf 16711590041) (lf 136904298930329) (lf 3277079)) (node (node (lf 1261025489527685128) (lf 139654889193596) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 141300197728417) (lf 140202699612375) (lf 3408201)) (node (lf 12148056197) (lf 1695939) (lf 16980484269) (lf 3539325))) (node (node (node (lf 22541666164743) (lf 12886278184) (lf 22541666164743) (lf 22541666164743)) (lf 106114751783057) (lf 14698602707) (lf 14093884496544365527102)) (node (node (lf 29139004497941) (lf 2031683) (lf 29139004497941) (lf 29139004497941)) (lf 12550824091) (lf 53332555817045) (lf 3244321)) (node (lf 119859250946194) (lf 11953832472922519257092) (lf 1585320401323032608) (lf 3539285)) (node (lf 26940786663461) (lf 14027432133) (lf 1144046262788374734) (lf 116557896908816))) (node (node (node (lf 84122371432581) (lf 13087703092) (lf 84122371432581) (lf 84122371432581)) (lf 12148170899) (lf 990910679573102740) (lf 141304224751841)) (node (node (lf 954862087049461892) (lf 123159530176596) (lf 954862087049461892) (lf 954862087049461892)) (lf 139101174472877) (lf 105181121531399715726917660) (lf 3326251)) (node (lf 1318945) (lf 4899528711) (lf 1613989) (lf 3514795)) (node (lf 1925293) (lf 5302181903) (lf 1007667) (lf 117657945423896))))) (node (node (node (node (node (lf 1204357) (lf 16644243480) (lf 1204357) (lf 1204357)) (lf 1053944579064430754) (lf 14966989007) (lf 2056419)) (node (node (lf 110511187435657) (lf 12080472116) (lf 110511187435657) (lf 110511187435657)) (lf 1387141674136125476) (lf 1540278906820018198) (lf 141303956250849)) (node (node (lf 47830433718279) (lf 138552693194836) (lf 47830433718279) (lf 47830433718279)) (lf 69823216705591) (lf 139103322218709) (lf 3391797)) (node (lf 1297054836503805968) (lf 113812943986823) (lf 196819158614054) (lf 3457383))) (node (node (node (lf 4630683653) (lf 16107044892) (lf 4630683653) (lf 4630683653)) (lf 8707709976289488437388) (lf 62128917192777) (lf 16980599003)) (node (node (lf 13892968591) (lf 16644489270) (lf 13892968591) (lf 13892968591)) (lf 12953510069) (lf 136903762043081) (lf 3514795)) (node (node (lf 14429905047) (lf 16108052592) (lf 14429905047) (lf 14429905047)) (lf 140200551833775) (lf 12913288357932669026382) (lf 3277119)) (node (lf 1466531) (lf 14564270279) (lf 2056427) (lf 3539315))) (node (node (node (lf 4764917767) (lf 14362632278) (lf 4764917767) (lf 4764917767)) (lf 16040452239) (lf 8855378520966094717072) (lf 1153060609606910172)) (node (node (lf 10403094675) (lf 13423370312) (lf 10403094675) (lf 10403094675)) (lf 864791196094234776) (lf 6376104027) (lf 3473689)) (node (lf 14563877015) (lf 565315) (lf 17114587351) (lf 3162443)) (node (lf 3154452519) (lf 1053962173398220994) (lf 7584211023) (lf 3473791))) (node (node (node (lf 40134925950981) (lf 117659019165736) (lf 40134925950981) (lf 40134925950981)) (lf 106114751733905) (lf 1531274456545771588) (lf 1148555359906676926)) (node (node (lf 29139004465157) (lf 17047249022) (lf 29139004465157) (lf 29139004465157)) (lf 33538661785629) (lf 68725718605853) (lf 3375401)) (node (lf 51129237020685) (lf 117111478853765) (lf 141302345441489) (lf 3490135)) (node (lf 1333091880732508168) (lf 15906480325) (lf 62129856946257) (lf 10200776728)))) (node (node (node (node (lf 1335431) (lf 1335324) (lf 1335431) (lf 1335431)) (lf 7315267629) (lf 16040714439) (lf 1859763)) (node (node (lf 9887797121270329483268) (lf 138550545711156) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1387141674136010772) (lf 999917878962176198) (lf 9482770506747171700928)) (node (node (lf 10256777027746147745798) (lf 15772336214) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 106115691405495) (lf 1135030266232520916) (lf 3522869)) (node (lf 15100813465) (lf 963880284776317062) (lf 1974441) (lf 3309933))) (node (node (node (lf 10000343173) (lf 11274616867) (lf 10000343173) (lf 10000343173)) (lf 7449485359) (lf 123709085573321) (lf 9372081034554964132026)) (node (node (lf 82209907429036952849055752) (lf 1597632) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16711688375) (lf 136904298930389) (lf 3178761)) (node (node (lf 18143619768341) (lf 16913358972) (lf 18143619768341) (lf 18143619768341)) (lf 12953575601) (lf 15101321435) (lf 3178821)) (node (lf 29139809902597) (lf 745549) (lf 13429734148749316948012) (lf 3219847))) (node (node (node (lf 13355786375) (lf 16107462768) (lf 13355786375) (lf 13355786375)) (lf 62125695688745) (lf 6107603027) (lf 1153060608667254972)) (node (node (lf 1220629) (lf 14362894422) (lf 1220629) (lf 1220629)) (lf 1116998272785121432) (lf 8255135771) (lf 3277083)) (node (lf 14563877001) (lf 1614019) (lf 53332690051105) (lf 3342667)) (node (lf 3691372583) (lf 7315529805) (lf 8523735119) (lf 10939924496))) (node (node (node (lf 40134926082057) (lf 131952670539816) (lf 40134926082057) (lf 40134926082057)) (lf 8855234388183685070992) (lf 1531274456545656852) (lf 141304359002305)) (node (node (lf 117108257235091) (lf 13422649416) (lf 117108257235091) (lf 117108257235091)) (lf 11658617006051033448476) (lf 68725987057741) (lf 3506473)) (node (lf 10805797015) (lf 14295801989) (lf 9445746397716005126304) (lf 3211615)) (node (lf 1384585) (lf 15906480269) (lf 13577312605488510795824) (lf 98966247473176)))) (node (node (node (node (lf 873787397950718084) (lf 1572892) (lf 873787397950718084) (lf 873787397950718084)) (lf 12685025453) (lf 8781650092566125265038) (lf 2040025)) (node (node (lf 112161729912964) (lf 13087719478) (lf 112161729912964) (lf 112161729912964)) (lf 1499191) (lf 999917328870719638) (lf 3227907)) (node (node (lf 10268893319) (lf 139652339056726) (lf 10268893319) (lf 10268893319)) (lf 12953575607) (lf 1826911) (lf 3473719)) (node (lf 106113677861009) (lf 40136939708425) (lf 136355549610152) (lf 3408241))) (node (node (node (lf 13221601413) (lf 12215148598) (lf 13221601413) (lf 13221601413)) (lf 11879702695) (lf 123709085573265) (lf 1711436586065690716)) (node (node (lf 7674638256168252850316) (lf 15033958496) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12953493657) (lf 136903762026649) (lf 3457297)) (node (node (lf 10330320810210796666888) (lf 139654083887216) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12953559217) (lf 140202833862863) (lf 3211591)) (node (lf 12148088997) (lf 1679555) (lf 139104396091597) (lf 3441021))) (node (node (node (lf 13356032135) (lf 17046986878) (lf 13356032135) (lf 13356032135)) (lf 11215841098488869093392) (lf 14430150867) (lf 1720444884832075838)) (node (node (lf 29139004465171) (lf 1597547) (lf 29139004465171) (lf 29139004465171)) (lf 8254873627) (lf 14967070875) (lf 3490077)) (node (lf 12550627475) (lf 1613893) (lf 1585320401457348640) (lf 3424597)) (node (lf 819750800968704162) (lf 5167947789) (lf 140203907735727) (lf 12886081552))) (node (node (node (lf 110510650499207) (lf 100067638165556) (lf 110510650499207) (lf 110510650499207)) (lf 3959873587) (lf 990910679573217428) (lf 141304358904001)) (node (node (lf 117110136283269) (lf 138551887888456) (lf 117110136283269) (lf 117110136283269)) (lf 139100906021045) (lf 68725718556701) (lf 3244331)) (node (lf 999903581619568782) (lf 5302198343) (lf 1941731) (lf 3440993)) (node (lf 1433773) (lf 6376005711) (lf 9445818464107209818288) (lf 13087473688)))) (node (node (node (node (lf 2483101701) (lf 14362001436) (lf 2483101701) (lf 2483101701)) (lf 11611185293) (lf 62128917192783) (lf 8389615675)) (node (node (lf 11745239183) (lf 123157516910646) (lf 11745239183) (lf 11745239183)) (lf 1396146124410372118) (lf 119311441764505) (lf 3326211)) (node (node (lf 12282159251) (lf 16644833376) (lf 12282159251) (lf 12282159251)) (lf 17114341567) (lf 69825498701911) (lf 3277117)) (node (lf 319523) (lf 1477224663142154248) (lf 876643) (lf 3506545))) (node (node (node (lf 1105927) (lf 1597603) (lf 1105927) (lf 1105927)) (lf 12819226791) (lf 123709085556881) (lf 139105067180253)) (node (node (lf 1812127763) (lf 2031808) (lf 1812127763) (lf 1812127763)) (lf 12953395353) (lf 136903761928345) (lf 3326231)) (node (lf 1261025489527668744) (lf 17248559281) (lf 14967070935) (lf 3424585)) (node (lf 6641602578041397330052) (lf 1794255) (lf 15906480301) (lf 3359103))) (node (node (node (lf 40133852209159) (lf 11274838056) (lf 40133852209159) (lf 40133852209159)) (lf 132504104607919) (lf 14430134419) (lf 1153061709118554334)) (node (node (lf 46731190542357) (lf 2031811) (lf 46731190542357) (lf 46731190542357)) (lf 9224227824150620029082) (lf 68725987057755) (lf 3178789)) (node (lf 33537319477275) (lf 11953868503918561476612) (lf 123710025212121) (lf 3359063)) (node (lf 22542605918217) (lf 14832771277) (lf 1144046262788374702) (lf 117657408552976))) (node (node (node (lf 92918464454789) (lf 109963242962996) (lf 92918464454789) (lf 92918464454789)) (lf 12550824083) (lf 1761367) (lf 141304224751809)) (node (node (lf 1237015) (lf 14227955796) (lf 1237015) (lf 1237015)) (lf 139100905971885) (lf 123709890978005) (lf 3178801)) (node (lf 18143888220177) (lf 5839118407) (lf 129757540286628) (lf 3539297)) (node (lf 1433763) (lf 7449862223) (lf 811091) (lf 123155503644696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x120a49fc3790905 0x1dda4a0c37f0a3a 0x155c362c6c50f56 0x251622684849287) (w 0x251e31b85fb08cd 0xc4e189831d040d 0x15ca18ec5fb0cb1 0x1d7c24449498cf2)) (q (w 0xa224a5c6c10d5a 0x253e138894d81ca 0x1d7a4a8c543091d 0x1f0438849538f82) (w 0xa744abc6c112ab 0x3944acc2710272 0x25763da87b292b7 0x70c14d495f8eea))) (q (q (w 0x1bdc0d881f50612 0x1a5c34986990dbe 0x4e24b0c0030d22 0x171432b49638212) (w 0x259e304865e92cb 0x189c4b4c5b30c8d 0x25b64a986c092d7 0x11da4b7c6030909)) (q (w 0x25ce32389718c12 0x191a4bac2710539 0x113423449778c4a 0x25ee08d849092f3) (w 0x5a4bec7c10f7d 0x12524bfc113022e 0x11e24c0c531070a 0x1e5a4c1c0f706ce)))) (q (q (q (w 0x26162f4863712ba 0x21724c3c0dd0511 0x25da162c8bf058a 0x223c44889898cd2) (w 0x19f445b498b911a 0x1a24460498d8cfe 0x23024c7c98d1242 0x81a4c8c921032a)) (q (w 0x220218dc3110636 0x264e446887f0966 0x265625f84bd11d9 0x265448f84bb11e9) (w 0x1fe425c87fe932b 0x1b4a4cac995100e 0x19bc32546d38f6a 0x1f043a949978c4a))) (q (q (w 0x22fa4cdc75f1333 0x1b524cec91f032a 0x5b44cfc7090f56 0x26861738285850a) (w 0x23024d1c2c30589 0x230a4d2c6730cd2 0x26964d2893d0cfe 0x21c24d3c7af0e91)) (q (w 0xb144d4c9a3057e 0x26ae17d8996858b 0x1efc4d6c7c10ee5 0x11aa4d8c55b135f) (w 0x1e8c30249b39336 0x19e42b647a38d5a 0x26de0ca853b136b 0x12424dcc7ab0e11))))) (q (q (q (q (w 0x220444884570a8e 0xc7c33149bb9106 0x22fa4dfc547137b 0x269449c893b0cde) (w 0x1e1c3ce87649383 0x27164aa87049387 0x1dd44e3c7b50ea9 0x1fe42c888069393)) (q (w 0x1d7e4d6875e9397 0x1df43bd49ad8906 0x133c16b81548ef7 0x1a8c383828a85af) (w 0x1fcc1608806899f 0x1d5a4e6c2c50fda 0x11b436a89cf8f56 0x14d424849d182da))) (q (q (w 0x27562fd865493a7 0x1eec31d49d78906 0x276e1b0847493b3 0x12524eec6250c91) (w 0x1f043d849df8712 0x1334264855493c3 0x98613082068993 0x15ca4f1c36108f9)) (q (w 0x9c414549e58882 0x27a63e0879493cf 0x19224f5c5b30c9d 0x1a9c36b49ed8c16) (w 0x27be3da87968daf 0xecc37d87710e99 0x10044eb49f183ea 0xbec32543fd87fa)))) (q (q (q (w 0x7d435086fc8803 0x275e18f81788dfb 0x25ea4f9c629040d 0x1a8435f497b8a8e) (w 0x27d63da87068d7f 0x237e42988df002d 0x1d6c4fbc77d0e19 0x27ee235828b13f3)) (q (w 0x27f625484bf1225 0x27f447a84ab11d5 0x27fe4e4855c93fb 0x11ba190c321040d) (w 0x1df43ad49ff93fe 0x280e2d4864e9403 0x1e02502c5350929 0x189c26c4a078f82))) (q (q (w 0x282e301846a9413 0x15c237dc6fb03e9 0x1efa506c18f0a76 0x14ec4eb49e993d2) (w 0x233c4bf49d7832a 0x5b24bfc11b108e 0x26e43db4a0f89e6 0xbac31d82891423)) (q (w 0x18ea509c0dd09e6 0x285e1478a159422 0x11e250cc4f30c75 0x21c0a84a1b86ca) (w 0x287e1b48474943b 0x288638387b50dd1 0xa1a26bc4d70a95 0x152e17584f3142a)))))) (q (q (q (q (q (w 0x287a511c6030511 0x5f40bc4a1f8a16 0x1eac3b14a2581fe 0x289e24187c50ec7) (w 0x1ddc514c7ab0e7d 0x156c516c39f1457 0x28c6312865e945f 0x1f1438ac7ab0e29)) (q (w 0x1a9439f839e9467 0x28de03687cc946b 0x1bdc51cc7a90d2d 0xbfc1034a3b8006) (w 0x1e643d586ea947b 0x28f251fc1e30dd7 0x28e43a542f785ee 0x18ea51cc3b30006))) (q (q (w 0x18ea51ec6a30f66 0x290e2ae8a4192be 0xa7a522c15d02f5 0xa1a356c6ad0e22) (w 0x147c2414a4784e2 0x1d543da873c9493 0x293627687e69497 0x1a7a527c2710535)) (q (w 0x1dec2a9469f8d42 0x1df43b346a18f92 0xd72528c7190ecf 0x1d1c529c6930e5e) (w 0x189c3094a558766 0x13b4074846894af 0x296e4af855c94b3 0x155a4d6c9ad0aad)))) (q (q (q (w 0x1edc31b4a5d9392 0x297e23487570d4a 0x1572530c2e10685 0x299643f8a63884e) (w 0x155a533c0e512f1 0x1d7c2ab4a419482 0x29ae279881c94d3 0xa7a536c62d040d)) (q (w 0x1df43a14a5194a2 0x29c606e882c94df 0x4fc365c6ab0d95 0x29d6216855a94e7) (w 0x1eda53bc0df1025 0x17ec2344a79939e 0x1edc3ad8a7b8c76 0x1c2438686a50d4e))) (q (q (w 0x1a6434b80028d4f 0x1a943ab84688d2f 0x18ec14487b70c06 0x1b0c09f46998d4e) (w 0x11a44cd8a488d4b 0x8dc1a14709889a 0x250c09f4237847e 0x1d5e1758810847f)) (q (w 0x16ba3adc44b0921 0xecc3a386930f1a 0x1bc635586f09287 0xe7a38dc6ab0e35) (w 0x29fe0378a7d884e 0x1c3a540c0e513cd 0x28ec0fa46ab8d56 0x28ee515855c8e1f))))) (q (q (q (q (w 0x17f4541c6a70511 0x1bde37b81f4950b 0x199a543c6010535 0x18da544c29b060a) (w 0x1d4c3d884690bf6 0x2a36037839c9517 0x81a3a5c74b0765 0x17ec31d42f385e6)) (q (w 0x1d543d98467151f 0x1e743cd4a918d46 0x1b0a549c7790f37 0xa2a54ac7070f6a) (w 0x1a8c38387551416 0x2a662768810952f 0xa2a54bca970e79 0x60440b4a9b81ca))) (q (q (w 0x1d063ce8740953b 0x39453b4a9f8d8e 0x32e065828094ef 0x11aa550ca9f027d) (w 0x1ac3e84aa39496 0x1b142ae4aa580de 0x255c09e4aa7827e 0x271c3614aa98542)) (q (w 0x1a4c34880029557 0x2ab6276882a8d27 0x2abe351875508d1 0x1c12415c1811055) (w 0x1e743764ab192a6 0x1a42559c6c70ddb 0x121a348c00314a6 0x1134084896312da)))) (q (q (q (w 0x2ad60c0855694a7 0x29b255bca51090d 0x2aac09c4a6d8b4e 0x2aac2344ab988d2) (w 0x18ac2a086669577 0x2afe082813c957b 0x205a560c0df102d 0x18943304ac389da)) (q (w 0x22d4157889c958b 0x2b1e06e8826913b 0xa7a564ca950515 0x115c2484acb84e2) (w 0x2b3e1948666959b 0x2b4614485fd0c75 0x1a8e35187070f66 0x1c1e36489f70511))) (q (q (w 0x1ece244875f0ab5 0x11f24fbca9f0279 0xd9423a4ad386de 0x2b5e07f817895ab) (w 0x2b66433851f10e9 0x199a56dc4f31025 0x29cc3bf4add8646 0x1eec3868ad094e7)) (q (w 0x2b8621387b295bf 0x1b9a571c07d0169 0x2a0a388c7110f82 0x5ca541c2eb01d2) (w 0xba431c4ae5818e 0x1d7c2a94ae78b5a 0xecc4d3876e95d3 0x18b456e45298a52))))))) (q (q (q (q (q (q (w 0x2a612080a8934f 0xbca120c2eb102d 0x271414442f385f2 0x2b76202856a938b) (w 0x2082375c6eb03cd 0x115c23c4aeb81ba 0x2a0e27b8a8295db 0x25e4577ca790c75)) (q (w 0x2bc617580e909ee 0x79c579cab3027d 0x1bc0f34af580de 0x160c2fc865c95ef) (w 0x2bee2ff858295f3 0x13dc4bc4afd890e 0x10ac1cf4aff81be 0x2bbe57784689603))) (q (q (w 0x11a2581c5c50ca9 0x27a42f84b0589ee 0x1eac3e249e98caa 0x2c2652583a0960f) (w 0x2c2e22e852b091d 0x11a2586c12311bd 0x1f6a587c9451336 0x1e22588c06f00d2)) (q (w 0x14ec3314b138efa 0x2c5e2c5888a962b 0x121a4f0c9e10f01 0x1d0a58cc5891386) (w 0x2a7c09b47439626 0x164444c4b13873e 0x2c7628985689637 0x1e6258fc5ff0b0d)))) (q (q (q (w 0x1e142f58b218f56 0xc2429189f09647 0xfdc1e785ad060e 0x17c42f586570caa) (w 0x1f043d587950f8a 0x72c2c487810f0a 0x16121e7c5c50c36 0x266c24347819646)) (q (w 0x266e226837912f2 0x23da591c4f70c75 0x16444214b258b22 0x142421d8572964f) (w 0x2cae2c8887e9653 0x1e12596c59111f1 0x26643df4b07960e 0x266630d89e88f7f))) (q (q (w 0x15c23c3c79d0f0d 0x14c42b849e98a6a 0x15f423c4b2f886a 0x1cfe590873e8afb) (w 0x1922590c4991599 0x17144814b318b66 0x24441bc88f29667 0x2cde07a8478966b)) (q (w 0x15ca59cc42b0741 0x1a7c0014b3b87c2 0x2cf61bc85888d3f 0xe7a190c3270641) (w 0x10ac2e285f10e7e 0x1d564f78754864f 0x17aa4f7caa30739 0x9544024aa38b8a))))) (q (q (q (q (w 0x28420b47cd8f9a 0x17141bc8b18967f 0x1f9412a89349683 0x1f7412a89028fcb) (w 0x23cc12a87da9687 0x2d162c588a48fb7 0x2d1e006800501f5 0x11da3c2c7ab0f09)) (q (w 0xbd410347ab8a0e 0x3a45824b4985fa 0x7dc10083029697 0x2c3e2268b0e969b) (w 0x2d3e3eb82551179 0x195a5a8c5790c8d 0x175c5364b538c36 0x15fa5aac6650cc6))) (q (q (w 0x2d663238b578c0e 0x29b410383230cc5 0x14602880a896b7 0xa02054c1a503ad) (w 0x169c31741d7834e 0x178e2d285e28503 0xe422eec5a50bb9 0x16942f0439186a2)) (q (w 0x177e2d285de8bc3 0xdc21c6c3510719 0x12844c04371869e 0x6960d281d88c5f) (w 0x17020ecc351071d 0x68c0df438f8b46 0x32e16e80ca837f 0x16ba16ec59b0b61)))) (q (q (q (w 0x67c0e945af8b36 0xd7e1a3835e83a7 0xe0a1aec34706b9 0x6740d843838692) (w 0x6ce0ce81b28363 0x25821fec52507f9 0x1a7400145b1833a 0x1a5634a80028b83)) (q (w 0xaa001c69b0005 0x1ae4061402b8d52 0x1a6e37981f48187 0x7d234ec6f503e9) (w 0x1d1c1d941f58df2 0x1ae63a483b28d53 0xeca379c74d0765 0x1d4420143b38e9e))) (q (q (w 0x1bd63d286048807 0x100a302c7a70c09 0x1ed406144038f82 0x1bd63da86f48187) (w 0x1b2235bc79d0d6d 0x1cb436c46c98efa 0xae396802a8db3 0x1aa234dc7ad0d35)) (q (w 0x1ebc34a46a98f5a 0x1a763d7869c8d2b 0x1b8235cc7af0d71 0x1ea439846e18f52) (w 0x1cb63c987328df3 0x7d2001c7930005 0x1dc42e041f58f26 0x1bce3b886f28b83)))))) (q (q (q (q (q (w 0x5a35ac72b0d69 0xd4c00b43bd877a 0xd3e1a7801686a7 0x5a395c8d7002d) (w 0xd4400b4345868a 0xd561aa801686a3 0x5a1dbc3b7002d 0x218400b43c38786)) (q (w 0x1cce46380168e63 0x5a3a3c8cb002d 0x238c00b4749915e 0x1d3e47380168e9b) (w 0x5a3a8c8db002d 0x225c00b4771919e 0x1e4e3fb80168efb 0x5a3cec8d3002d))) (q (q (w 0x1f6400b47a590fa 0x5e40c80168f4f 0xf1a00ac015078d 0x2c1e347a9907e) (w 0x4600883c68017 0x32a1e3c84d0f51 0x212c39540cb834e 0xd1641e83448e57)) (q (w 0x1cc21aac1a906a9 0x210c39947319062 0x1d1e42287468e67 0x1d323a4c83b0e91) (w 0x215c3a7474d90aa 0x1d4642787508e9f 0x1df23b8c8470ee1 0x1fac3c9477d906e)))) (q (q (q (w 0x1e76424879c8f27 0x1e9a3d2c8350f49 0x203c00b47a78f9e 0x116c1b38352802f) (w 0x1ea6283847708fa 0x1eb613a82730e1d 0x1ebe1478289035e 0x2c008801511bd)) (q (w 0x1c6c14e47b59256 0x14b429b80108f83 0x11541bd86968f9f 0x222a3ecc4850912) (w 0x3fc24947f78b8a 0x20fe20c80ba9033 0x210e228844f1471 0x27fa426c4270741))) (q (q (w 0x11ba430c4ed01be 0x37c43ec13f1556 0x28ec1d0489789da 0x271c5058288915f) (w 0x86c4f948c793ea 0x1a6210dc64f0c96 0x7343874699950a 0x1894331470f838e)) (q (w 0x98c12e82069197 0x234e0808696919f 0x235e20f84250765 0x4fa46dc6090925) (w 0x145c32f48e381b6 0x1b2c3d048e78b86 0x117c09080cc92c3 0x20403b88de819b))))) (q (q (q (q (w 0x24ac46787e29303 0xc35e49f390a6 0x1e3c16e41118222 0xa9c45346bd8de6) (w 0x282e28d85568f1f 0x151c4654a3989ba 0x25f418e84689477 0x155c3ba8773138e)) (q (w 0x2a1629e87b4863b 0x232a5aec09b02f1 0x19bc2a38b5f863e 0x1aee00186ba96c3) (w 0x25a505c4e11415 0x72c2c34b6387d2 0x2d9e1c383ac96cb 0x25425b4c3eb0c95))) (q (q (w 0x140c3da4b6b870a 0x18944ee864b07d6 0x276e28589da96db 0x2dbe2a2853f0f69) (w 0x1d225b8c0d10b81 0x2dce0058011002a 0x232a5bac1c9053d 0xc7c1a14b778cde)) (q (w 0x2dee2e2858296f3 0x15725aec12516b9 0x4144694b7d884a 0x2d7e3378b5e91a7) (w 0x15724efc12513bd 0x7d43934b7f89d6 0x18da393c2d1061a 0x151424a4b818b42)))) (q (q (q (w 0x2e1630f863a9707 0x2e1e090812511bd 0x195a586c1291619 0x196a5c4c22d045e) (w 0x27725c5c22d045e 0x19dc5bc4b8d8cde 0x96434d86fe96f3 0x9dc183829a971f)) (q (w 0x115c24d84909723 0x2e5619488ca9727 0x3b25c0c59b1701 0x151c46140ed8d76) (w 0x11e02385868d77 0x2e5e03180e3027d 0xffe1fd83ff0b05 0xa6a023c045008d))) (q (q (w 0x1bc0f24b99860a 0x2e7620d874a9737 0x19625cfc60b0c95 0x1bc1cf46598c46) (w 0x2e8e20d839e9743 0x2afa5d2c06f027d 0x940f24abf80ba 0x3540608468974f)) (q (w 0x77e0ef829e8183 0x2ea636386ed03cd 0x2eae09f8ab303d1 0x12525d6c0ff0929) (w 0x22ec5b94baf8a2e 0x3fc1b98bae96e7 0x2ec63118656975f 0x2ece23c83e50a21)))))))) (q (q (q (q (q (q (q (w 0xbfe17f85b913b9 0x1dc25dac01506a1 0x243c00a800b0022 0x2ee651583a0976f) (w 0x12425ddc6070ccd 0x4a42494b0d961a 0x28b42ae4bbd8712 0x2efe0e68586945b)) (q (w 0x2f065c38b6f0929 0x2d525e1c77b0ab9 0x19925e2c6770626 0x72c0f24bc7863e) (w 0x9ac0c883429793 0x3fc1b984949797 0x2f3e1df8510979b 0x2d6a5e8c6290c91))) (q (q (w 0xbfc4658a31048a 0x7160e281e685ff 0x2d525e9c71b0f15 0x146c3794b558656) (w 0x146c3a54bd58a42 0x37c18e4bd78a42 0x127423b431d89da 0xdcc40c4bd988ae)) (q (w 0x2f6e33489dc9033 0x2ace0f38ab30279 0x155a5eec6691195 0x97c1034bdf89d6) (w 0xdcc24b4be184ca 0x1b142ad4be381fe 0x154a5f3c13f17cb 0xe245da4bb99772)))) (q (q (q (w 0x3c41a84bb5870a 0x2fae549855897d3 0x11e24c1c4571305 0x27242344bed81e2) (w 0x9142f04bef8aae 0x2fce4658a3117e3 0x1e2a5b4cb6917b5 0x26bc32a4bf58d96)) (q (w 0x142c4bb4bf78aae 0x11cc14a4bf98b6e 0x2ff606f8b0497f7 0x123a5ffc0a10f69) (w 0xffc2ad4c0186e6 0x300e0e8829e87ff 0x1bec37b85c111a6 0xfe41fa8582980b))) (q (q (w 0xe6c46243f587fe 0x2da1fcc349068e 0x123a1ffc0b9005a 0x103c1c64c078a7a) (w 0x14541dc850e9813 0x1456214855a8a1f 0x2dc05c802d012d 0x15c2605c09f005b)) (q (w 0x303e29c8c0d885e 0x26162e2861b1309 0x86401983ed012d 0x120a608c0b50172) (w 0x141c23e4c138a2e 0x305e3cd85f0982b 0x197a60cc4db0ad9 0xde41934c1b9812))))) (q (q (q (q (w 0x3076027838c864f 0x307e252811b13a5 0x1d7e2ab875f0909 0x2d2c17585fb1481) (w 0x13ac2ab8775138e 0x308e3378ac49843 0xd4a612c6b511ad 0x10341c64c2780f2)) (q (w 0x30ae2498c298922 0xddc2c14c2d88be 0x171432d4c2f8b8e 0x17c4549855c9863) (w 0x296e52d863c9867 0x2e258fcb1f127d 0x124a61ac09f0832 0xd9423e4c3788ae))) (q (q (w 0x30ee1bc84889873 0x1f6408181070d3d 0x100a3ecc74b0766 0x254c2e5837507fa) (w 0x270c2c143fd92fa 0x30f64e185868807 0x198a61fc45708e9 0x12b456a4c418ce6)) (q (w 0xc9e03583269887 0x2ce2622c4ad1871 0x281c57e4b3980d6 0x1cec1cf4afd92a6) (w 0x3126283864e988f 0x1d7a5a0c44d1681 0x257c31e4c4b88a6 0x257e27785ab14c6)))) (q (q (q (w 0x10bc2b483410ad5 0x11042b84c4d8a62 0x132c2344c4f8942 0x42424344cb898e) (w 0x314e138828898a3 0x11da62ac6890ad9 0x161a62bc4750076 0x225a62cc7170f0e)) (q (w 0x6042ae48978302 0x317618f8c4098b7 0x11ba62fc0dd0271 0xa22630c0df09da) (w 0x175c33249f993f2 0x1994123817898c7 0x1104250856898cb 0x186c4de88e498cf))) (q (q (w 0x31a6222856e937b 0x31ae22b849f12f5 0x5e256ec53115b9 0xa22636c5710816) (w 0xd245b24c6f81d2 0x14ec3324c71869a 0x17542a4866498e7 0x189417e86488bab)) (q (w 0x1b840d84c758b7a 0x1f063e0876898ef 0x15c263cc58b11b1 0x10342494c7b886e) (w 0x12742484c7d8922 0x28760c58a1c98ff 0x274a640c5bb0c9d 0x164c42f49d38946)))))) (q (q (q (q (q (w 0x32164e38c609907 0x11e2643c5c30b05 0x11da644c47707ca 0x2a3442f4bb39766) (w 0x3236282847c9917 0x18641828c870cc1 0x1c6c37a8787053a 0xd243b487610eca)) (q (w 0x424628834d0696 0x26f23b0c34b0692 0x31c43c186f50c32 0xd2c2c9885f058e) (w 0x1d844668533069a 0x19c443d827111c2 0xa2a3b0c8950fea 0x64c2b848e18d56))) (q (q (w 0x123c02a8490937b 0x4941c58494991f 0x115c24e8c8e8717 0x324e34488ac9923) (w 0x25ce4b985791829 0x325632f8bf10cc5 0x276e22b849b13b5 0x54253ac18514e9)) (q (w 0xbac14443418682 0x32663048c8e992f 0x277a59dcb3b0c9d 0x9c464b4c9b8a6a) (w 0x54415b80fc992f 0x327e29d856e993b 0x2f4261cc0f51871 0x8941c74ca18b66)))) (q (q (q (w 0x329622d8a1a9947 0x1992504c52b1411 0x191a653c4070812 0xf8423a8ca98c12) (w 0x6642b84cab87ba 0x281c6388894995b 0x32c615c88ac995f 0x14ec4de4cb390f6)) (q (w 0x32d650682c6937b 0xb0c3b086251629 0x1c6c5278305196a 0x76c0e58c710f16) (w 0x225446e8cb110f6 0x1d8646e88e51906 0x2332472c59311b9 0x1fd4084819513d2))) (q (q (w 0x72c456829f0586 0x237413888e510be 0x17142c1878b0e36 0xd3444a83490ec2) (w 0xb1a3b0c8dd1966 0x1d8463c4c71832a 0x88c1c7476191ba 0x237464987609963)) (q (w 0x324e22e8c8e8ec3 0x32be657873b07f1 0x23742c887610832 0x1d84472885e8ec3) (w 0x1e2453783f88ec3 0x164c64543f98b06 0x231462887650e82 0x12f425c88cd0fea))))) (q (q (q (q (w 0xd2446e87610946 0x1d8644a83470696 0x16444628427195d 0x1d86641876111a2) (w 0xd341a485c507f1 0x22564d8865a87f3 0xbfa3b0c76118f1 0x101c1d642ff8cd6)) (q (w 0x47424a807911cb 0x31e61c6848e9363 0x30e23b0c76111b9 0xd9461f4c39896a) (w 0x117429f8490987f 0x322e22e84909907 0x3292657c2b311b9 0x1a044f54cb381de))) (q (q (w 0x32de2838474996b 0x32e6283866d12ed 0xd261a6834916f5 0x1d821a6c21f037d) (w 0x55c16f4b7b995e 0x32ee04083ac995f 0xa7a65ec0e512c5 0x543a3496f92de)) (q (w 0x32fe48080110016 0x27c2130c25b04c1 0x74a660c3070612 0x74e2c185870466) (w 0x2fda59fc433167d 0x33162758cc38c36 0x1e4a5bcc19516f1 0x200c0058011002a)))) (q (q (q (w 0x2b960628ae4998f 0x2826280845d1411 0x4216dc2db02b9 0x2b12664c42f0876) (w 0xb641034ccb8642 0x88e32586470446 0x301a3d6c7ad0511 0xb6c0b94c0788ba)) (q (w 0x186c1758a18999b 0x333e174863a9433 0x6c2668c5bf0afd 0x1704370810d16ea) (w 0x1782669c6fb0dee 0x24fa66ac247082a 0x164c4174cd792a6 0x21062c88840905f))) (q (q (w 0x4fa66cc4271459 0x67c5cd4cdb8d92 0x126c4c1419f833a 0x2e6e09384969307) (w 0x27542424cdd8a2e 0x337e034813e93ab 0x286a528ca510909 0x20e2670c4570936)) (q (w 0x145c3324ce38572 0x28cc32b4ce58b86 0x199c304849699cf 0x33ae28b8b0299d3) (w 0x33b630d851f0ca9 0x2142677c4eb12f1 0x5fc09f4ce399c6 0xa2c06e880c99e3))))))) (q (q (q (q (q (q (w 0x33ce1b2847a901b 0x25a24f2c4bb13c9 0x13a45be4cf58d02 0x2df63358b3089d3) (w 0x20cc0ce81a11019 0x133c374419d99c6 0x133e2eb8b488343 0x308a2ebc4070ae5)) (q (w 0x1ef431d480d8632 0x1bb40cf88409067 0x676417819d0e16 0x6743f482c31071) (w 0x67e2758698833b 0x1eaa3f4c5091675 0x2142417c4570932 0x2dec3fa419d833a))) (q (q (w 0x20e61f78ca28feb 0x326a420c45718fd 0x19bc63a48518942 0x2dee24d8c3e9677) (w 0x32aa61fc4b51965 0x140c4b54c7587be 0x1ea625687a892d7 0x2da2616c00d1859)) (q (w 0x12846264b698c4a 0x1af62cd86bc989b 0x2f3a430c18110c1 0x14941fe4bcf876a) (w 0xc760c0831c87fb 0xff25b4c66916d1 0x2243f143fd883a 0x1ec46f408990e2)))) (q (q (q (w 0x36c5b84c7f90e2 0x28dc3fc4b71833a 0x335c3a94a379622 0x119e58484669623) (w 0x28c2348c19d0d21 0x19d46344c9b8cda 0x31a60848b0e8ceb 0x3142651c3e70c9d)) (q (w 0x1bc1bc813b12da 0x40c2434cab8212 0x1302659c37908aa 0x335e2b6856f0882) (w 0x25b609c896d1289 0x2c12671c1091335 0x17f4301863b14f2 0xb44169829a94f3))) (q (q (w 0x2a1e543858499ef 0x160a67cc22f045a 0x42409d4cfb86f2 0x33fe081848499fb) (w 0x3f6006800501f9 0x149e35c876f0a4d 0x2fa23b7c379090d 0x117424b4be981ee)) (q (w 0x42c13c829e9a03 0x340e10581b284f3 0x28c22ebc5d70ad9 0x8cc2f84d058cd2) (w 0x126465b4d078456 0x2c5618f8b149a13 0x17a42f8820f0d79 0xa6c022810e9a17))))) (q (q (q (q (w 0x13c24a410f853a 0xd9c65d404f8096 0x188429186549977 0x343e0c981729a1b) (w 0x2a4a6c2731299 0x2e52688c43f086e 0x16f43234d138cda 0x345e306847a9a2b)) (q (w 0x34662ad83cd0aad 0x1eba1e7c19d079d 0x67438747af833a 0x1a4e0ce86928e1f) (w 0x1a52001c19d0005 0x6744214695833a 0x1a7e0ce869e9087 0x170234bc19d0d2d))) (q (q (w 0x67437d45c1833a 0x1bf60ce86fc8df7 0x1a6a37bc19d0ded 0x67434e469b833a) (w 0x7d60ce81f48d3b 0x27c2088c19d0221 0x6745c749f1833a 0x3b60ce80ec971f)) (q (w 0x234a393c19d0e4d 0x67460248d3833a 0x1f660ce87d8980b 0x1eb2660c19d1981) (w 0x67466947ad833a 0x201c24f8912833b 0x127425b87fc99a7 0x12ac3fd4cd399a6)))) (q (q (q (w 0x170437d4d1b91f6 0x347e1be85869a3b 0x1aba68dccd31a35 0x109c2f846af8d26) (w 0x196e28f865a9a43 0x1e72691c10912d9 0x246c00a800b0022 0x349634f83b28f3b)) (q (w 0x232c2688413198d 0x26ac1f5866f1846 0x16125c6c2fb171a 0x349e503829f0c02) (w 0x2cec1894d298e36 0x2e363f58803171a 0x17441848ce7149d 0xf946514ce7839e))) (q (q (w 0x193c313850c9947 0x133c6114d2b8c92 0x308e3058646899f 0x34b607280dd1039) (w 0x34be0cc84a50ae5 0x2bc657885fd1505 0x13ee354876b09f5 0xc02698c38d0929)) (q (w 0x1d2a699c1f70402 0x2b4269ac51d0a32 0x25744fa84f701d2 0x34de190866695a3) (w 0x34e61f583e10ad5 0x11f269dc3591a49 0xd9c0798d3d896a 0x11f401783ac9a7f)))))) (q (q (q (q (q (w 0x42414e4d4186ce 0x169c3244d4384e2 0xb944f84d458b46 0x352618f89309a8f) (w 0x25926a5c1cb149d 0x164c49549658c36 0x2bdc2c888f09a9b 0x35462c589269a9f)) (q (w 0x24aa6a9c0e50275 0x1b2c09d4d558b16 0x324422b8c789aaf 0x356e2d689f09ab3) (w 0xc1c1fd851b084a 0x162432a85f10bd6 0x281c4be87a11a96 0x353c37386f112aa))) (q (q (w 0x228c44481cb19ce 0xb0c66382af0572 0xf141e083bb0496 0x24ac43688d50b32) (w 0x3554493861b0b8a 0x16245d786548b33 0x2554503897d053e 0x72c1388d4f0dce)) (q (w 0xae466388a31112 0xeec25182c3055e 0x23562e283c50782 0x9c414f87111a9d) (w 0x228c44481090396 0xb0c15782b9198e 0x243c1e283c10776 0x186c2cc891b11aa)))) (q (q (q (w 0x249c495886d0496 0x180467d43bb9aaa 0x24bc19b8d44878b 0x24c21ddc33f0776) (w 0x169c19f83bb0cc2 0x198219fc32f0b4a 0x72c0f343bb8ce6 0xcfe6a6833e8b33)) (q (w 0xa1a46ac19b0ae5 0xdc2493c1e91442 0x144c2b64a218076 0xec06383509a9b) (w 0x342622b8d088077 0x353e283845718ad 0x355613982750e1d 0x31e26aec69717ad))) (q (q (w 0xde458f4c79991e 0x1c63578070963f 0x9b2357c30518e5 0x7f449585930b16) (w 0x12520fec33f0406 0x281c58f42038236 0x17244f8426d92a6 0x2c7e4a9876e867f)) (q (w 0x74e0e985c10dc9 0xeea372c1ab051d 0x16942d389311a92 0x72c0848b408b4b) (w 0x24fc2ff8cfa9263 0x162440c829e9a93 0x147c2a94d5f8396 0x144423a4d61884e))))) (q (q (q (q (w 0x359657e86c09ac7 0x33ea513ca271605 0x289c3e285ff0f0a 0x359e1bc85c51606) (w 0x298a2d2c5a51175 0x60406e8d6994e6 0x169c32384db104a 0x22246a886150b46)) (q (w 0xb04436806f0572 0x35ae2c888f11006 0x35b66a58a3312c9 0x24bc30d8a131049) (w 0x222413888031ad6 0xabc45185a50572 0x357c22584689ad7 0x243c4aa8a071402))) (q (q (w 0x253c49887050e1a 0x141c412890101ba 0x351432382e109b6 0x185c30a85a30b4e) (w 0x228c13882c110da 0x171415c8889055e 0x169e5e985888b47 0x20960848379053e)) (q (w 0x240426d80e50d31 0x243c29a8d5918aa 0x6541a182e1104a 0x168c4978d6d060a) (w 0x17140e58d6b1236 0x228c138859111e2 0xb04157888910da 0x18540fe83c10572)))) (q (q (q (w 0x354440185a50c2e 0x14c1c641fd9176 0x7f416188ba8783 0x168e03288d283fb) (w 0x6fa2d2c8d30ded 0xb8414440398072 0x200e0938b928c2b 0x1952412c273050d)) (q (w 0x161a2e7c5210b9e 0x234c09c486d8e1e 0x228e03783a09113 0x1a5a45dc2d11299) (w 0x235a478c6f70392 0x24062ab855b09be 0x243e08181070d3d 0x18e248dc1cb0541))) (q (q (w 0x24be4f8861f05ca 0x2ad2498c61b1605 0x110c260494d89e6 0x2c8255ac56f0ada) (w 0x17142c44bd3824e 0xa3c0d687ae9a8b 0x357e2fc85849aa3 0x9b26b5c5c51606)) (q (w 0x43434b426d8396 0x8c411a85849adb 0x35c607586969adf 0x344a0fec1fd1255) (w 0x14ec33a492b8a76 0x224c49588c28ceb 0x1a40f44d13916e 0x35d602e813a9ae7))))))))) (q (q (q (q (q (q (q (q (w 0x2492024c04903c9 0x340c0f34d778bd2 0xe5c52a4d0383ca 0x121c09d83fb0042) (w 0xf4c4a284cb072f 0x132e226846908d6 0x7d617881f50e3d 0xd0c10d82370549)) (q (w 0x349211bc1fd0d0a 0x202a38fc35b06ea 0x2e363f78809171a 0x1e8a00ec01d174d) (w 0x340a5d3c5a10b3e 0x93437b4d798dc6 0x35f607488169af7 0x1f9a11bcb9f046d))) (q (q (w 0xc1c32c4b9f81d2 0x9c40d685b08cb3 0x36062de857e9aff 0xa64178820d03c5) (w 0x1cb41ba835c9b07 0x13f43b5876d0d52 0x20ec19046a987a6 0x1bda396c1fd0632)) (q (w 0x1d2a3b6c253049e 0x35ea6c2c4f509c6 0xb94412425184a2 0x11ac1e98690904b) (w 0x6bc4f34d7b88d2 0xb843728b5893cf 0x16cc65a86810dcb 0x16cc37289ea9b0f)))) (q (q (q (w 0xd641bd871e8dcb 0x10e02180488e3f 0x121c022804103c9 0xd41a640438086) (w 0x2dda024c57f008b 0x2e54449434d8632 0x6b4173828e9b13 0x121c08586929b17)) (q (w 0xf4c27e86a90ed6 0x352c329858889fb 0x72c14f46538396 0x1dae18c86628d53) (w 0x293a6c6c1cb0b11 0x2e643324d8f845a 0x36342c385c30c02 0x7f41894b998396))) (q (q (w 0x81e0fe82068627 0xbca18dc1fd0635 0x7f419042f383fa 0x2d260fe8b488643) (w 0x2d6a17bc1fd05ed 0x7f40054b5b83fa 0x86e0fe821a8017 0x42467c1fd119d)) (q (w 0x7f400a401183fa 0x1f3e0fe87ce802b 0x2f1217fc1fd05fd 0x7f45f04bc583fa) (w 0x2ed60fe8bb497c3 0x332a111c1fd0445 0x7f41304ccb83fa 0x33260fe8cc884c3))))) (q (q (q (q (w 0x34da688c1fd1a21 0x7f42674d3783fa 0x133e1058b8e83fb 0x1c40f08b9104a1) (w 0x15720f0c7f50d2e 0x6543ff42518306 0x2c3d24b91831a 0x364e66085269b23)) (q (w 0x365600580150ef9 0x20826cbc0150e99 0x2e7c3f74d99832a 0x446c84d9b94ee) (w 0x543984d91802a 0xcac6314d9d8016 0x367e195820698c7 0x5e2396c72d0cc5))) (q (q (w 0x29608b80a5199a 0xa1a666c5bd13b9 0x446cb4da18bfa 0x3944424d978016) (w 0x368431d4da38ffe 0x31961958c649b43 0x269e33389a71b3d 0x20826d2cc6516b5)) (q (w 0x13b44164da789ee 0x2e365c687f29b53 0x2dca6d5c0291af5 0x5a6d6c5410a92) (w 0x36be00580150022 0x36c62358dab0515 0xa3a5cfc0e5173d 0x446ce4dab9b56)))) (q (q (q (w 0x36560088d949b3b 0x17c2187c30f040d 0x65444f4db38b92 0xc3e18a830e9b6b) (w 0x34ea18ac4db13d5 0x38c34f4d3b86b6 0xd1c52a4db781aa 0x1a0421a856e94ab)) (q (w 0x3640758d1c9b73 0x6c610881b09a3b 0x201a6ddc3cd0735 0x1dba6dec82901be) (w 0x164c44649c39386 0x259458385889b7f 0x1f246b54dc18b8a 0x370e3b287670f0e))) (q (q (w 0x45c46f4dc5928a 0x10fc3da4dc78226 0x2bf43ca4dc9886e 0x11ac55589629b97) (w 0x30f46284dcd889a 0x373e29c87b4987b 0x1ed26e8c5d90bed 0x1d9c2654dd38a82)) (q (w 0x1c644e386c91bab 0x13dc4144dd78e26 0xff41ba8c469bb3 0x377627688289bb7) (w 0x35826efcb5f1275 0xde46284d619392 0x355e6ab87689bc3 0x147420f837f0f65)))))) (q (q (q (q (q (w 0x37962758ab89bc7 0x379e2e481cf0b09 0xc9a6adc5ab1ab5 0x145c62e4de98496) (w 0x37b611986569bd7 0x2e26f7c02108d5 0x199a0f6c1ef03da 0xaec45f41ef8bb6)) (q (w 0x91411142bb856a 0xaee15d8dbe9be3 0x2d6a6dfc741073d 0xe0458c4b5596aa) (w 0x14b429b87b49633 0x374e2a48dd29be7 0x1c6c3c383c50539 0xf163b787690eca))) (q (q (w 0x37d628085091b21 0x199a6fbc05f0275 0x132a6fcc17919aa 0x1c344a986c91402) (w 0x37ee4a784cb8e0a 0x37f61388a831051 0x37ee07281091bf5 0x17c26ffc0e91051)) (q (w 0x311a700c4190496 0x311e2e2837915fa 0x380e27a84e313e1 0x1c9a702c2eb1051) (w 0x350c14f8e078462 0x382e0ed89cc9c13 0x2ba62138ae9127d 0x186c67685e714bd)))) (q (q (q (w 0x1dd42a984eb089a 0x11a43a989c712fa 0x100a2f3c4eb089a 0x359c1bc893f0bf2) (w 0x33b62e2851f0807 0x15722f3c51f0bcd 0x2972706c185085a 0x297652c84ed0302)) (q (w 0x229a192c3250549 0x27242a94e0f9bf6 0x10f42b949c988d2 0x2d2c17589f89c23) (w 0xaac45382711052 0x253a709c0e5089a 0x384c15d4e1585c2 0x384e70588bf1272))) (q (q (w 0x329c3da862b1629 0x6542b6857107be 0x253a70bc31f0a76 0x164c7094e19952a) (w 0x386e1748e069c27 0x36c64fa89c71b61 0x17a270ec0a10171 0x137438f473f8e7e)) (q (w 0x1f063e089448e3f 0x2704342851f123d 0x384c70fc631117e 0x247c34288be9c43) (w 0x29744144e239c26 0x388a713c44d1c4b 0x11347058e211c4a 0x30642344e218576))))) (q (q (q (q (w 0x140428487b49833 0x303c28087b49c47 0x23d44ca8b290ada 0x7441c08ab69c4b) (w 0x23d44ca8b289c53 0x14bc3da4e2b923e 0x63c7124e2d981e 0x3452712c91f100e)) (q (w 0x38ac7164e2f8c4a 0x63c47a89951c4a 0x231a712c91f100e 0x231e4fa89c71b56) (w 0x145c28f8b951275 0x38ae15588be9b57 0x149c66082e7129d 0x1b0c1e983fb13ea))) (q (q (w 0x3734529895b1572 0x1314414817f197a 0x1f8c21d842f0f6a 0x15b455a856f0982) (w 0x2374226847f08c2 0x145c08480e5025a 0x2982293c91f032a 0x253c1338a61860a)) (q (w 0x1c6c35587e31a86 0x11a4414875d02fe 0x65429384db1572 0x42448f80e5089a) (w 0x32f610881f48a4f 0x8c40b28dcd85a2 0x1aac14f894f1502 0x2c3c3e087690e36)))) (q (q (q (w 0x4242938d23128a 0x18c471588a704e2 0x382c0728e211c26 0x2ae20b2c8bf0576) (w 0x20a4293c4ed0302 0x59415588a70212 0x113470580e5117e 0x45c3a441658576)) (q (w 0x2abc38941138226 0x113452e8816822f 0x100e2e284028577 0x1f062f48a930ab5) (w 0x2a4e28f844d14b9 0x1da432586ab1c29 0x1134587848509b6 0x153c08b4aaf81ca))) (q (q (w 0x198c182895b1a86 0x11343128aaf0a2e 0x1644431411781ca 0x35fe0d78d7e955f) (w 0x154a705c10d1c51 0x194c241446588ca 0x194e4aa8953140e 0x2924234871f08d5)) (q (w 0x1c1438689531402 0x360c143471f889a 0x1aac6a583071afe 0x2926138871b0de2) (w 0x1c340f08a011bdd 0x35fc14581e303ca 0x1c4c3748d4b060e 0x72c13887f51b62))))))) (q (q (q (q (q (q (w 0x1ffc5c88c1883c3 0x145c28f89c7132a 0x42c13c8a510e26 0x9c47058b9f03c2) (w 0x175a4cac1cb089a 0x331c3ff8b910c2e 0x16ec402862719da 0xd5c5ac858b0c96)) (q (w 0x11ac17081ab09b6 0x2e7c144828b08d2 0xde432987050ea6 0x11344e682c3132a) (w 0x30666be899584e2 0x1c2445e82e10629 0x1c7c1bc8ced0512 0x147c528810b03c2))) (q (q (w 0x11341388e0b0fea 0x58427e43158396 0x1d9c144846908d6 0x148c4fa89c70186) (w 0x9e452887130e32 0x9c422680010216 0x175c2978b728003 0xb8426d87e90ada)) (q (w 0x1d4c1448469031e 0x7841bc86530e0a 0xc5445b84bd0002 0x217470581cb1832) (w 0x113413889950fe6 0x63fa85930c62 0x11a20b0c2af0fe1 0x206a18ac44d1ac2)))) (q (q (q (w 0xb0c0b044fd8b22 0xacc44941618002 0x40b087f30e13 0x58659d83128003) (w 0x67459882290bc1 0x6b40d782e10826 0xa2433088cb05a2 0xc7c6a582790516)) (q (w 0x18943fa871b0d56 0x120a38fc1cb04e2 0x145c38f83790ed2 0x1fc459d83131196) (w 0x272c3f5844d055e 0x164c3f6880b173e 0x232a38fc2c30002 0x265631286610826))) (q (q (w 0x170c1908d8d1125 0x120c28b865f0cc6 0x11a43a98953140e 0x277432585bd09b6) (w 0x3066312883b089a 0x254c5038c131731 0x9c4144870512aa 0x306417082b31126)) (q (w 0x35f42c888b106f2 0x1c7c3f9885d1186 0x62c9844d0002 0x416182b90fdd) (w 0x2e6615e88788e3f 0x438f8c138fe6 0x3a427683148003 0x1c7e3cd8d20862b))))) (q (q (q (q (w 0x33b460cc5911161 0x19fc33d88bd089a 0x18c400089a5131a 0x358646783428003) (w 0x216266fc18519bd 0x355c4a24d7d8572 0x9c46eb86a89b07 0x1db2354c0e50212)) (q (w 0x1aac0f48a9b04e6 0x355c3b741e98de2 0x2be445d870e9aaf 0x1f242e281ad0b12) (w 0x2d1435581e90f0e 0x120c3b487650ece 0xde44f7835b0d2e 0x1bc6ab8103020e))) (q (q (w 0x3943b086a91132 0x148c69d48bb889a 0x40c4f788bb0a4a 0xde40378d57020e) (w 0x11342c886a91132 0x358245dc76101ca 0x350c3e88629060a 0x375c035864b02fa)) (q (w 0x355c26d8a5305c2 0x218c67183791bf6 0x20c442d81090b22 0x19fc22687611176) (w 0xd1c69d48bb81ca 0x22ee15788ba94a7 0x355a5a2c2b914ed 0x32ac43f4ce380de)))) (q (q (q (w 0x16445a282b910ee 0x22ec6be88bb089a 0x22ee0008593055e 0x1c9a655c17d0ae1) (w 0x37ec54081c3035a 0x375c265829f053a 0xa5c08482710ec2 0x36526b0c0e50e4f)) (q (w 0x18943258b6909a2 0x36566c587ae9afb 0x36c6083875d0d56 0x2d242938a590452) (w 0x26546be82e1102a 0x20dc59d83131196 0x19fc22687611156 0x22ec1578d6101ca))) (q (q (w 0x42408b48378002 0x3586157885a822f 0x164c41b8875022e 0x45e45d867f0002) (w 0x189441bc2b91121 0x26542688d909afb 0x265c59d83131196 0xae4448883516d2)) (q (w 0x37ac6914def8cfe 0x204c4488d7d0302 0x45a28def05f6 0x21da5a2c1171176) (w 0x37bc17d8d7d855e 0x45e08b88bb168a 0x407288bb0e4d 0x2d1615788aa8e4f)))))) (q (q (q (q (q (w 0x19fc1578b15113d 0x22ec3938b450c4a 0x2c544424727822e 0x20dc15c86250cfe) (w 0x1c9e39381171176 0x227a41bc2b91af9 0x189458a4d7d855e 0x1c9c43a867f10d2)) (q (w 0x45e2c988bb022e 0x45c45686a910b9 0xaea393c5930002 0xaee08b80010a3e) (w 0x360c265805d1aa1 0x162c2f048bb81ca 0x36b43308b691a66 0x18946c483290a92))) (q (q (w 0x224c15d89a51186 0xa0c08b86310e4e 0x110c25c85728577 0x1bc0be87d71162) (w 0x360c4b684db00d2 0x12e44584727961e 0x4ec21b806f0ae2 0x5f40bf86cb0fae)) (q (w 0x11a455c8b730eba 0x136c28488170a02 0x355a25cc8b7131a 0x25b603780e5089a) (w 0x26962c88b111161 0x180438782d10511 0x6b42c1858915f2 0x1aac0f487870f92)))) (q (q (q (w 0x120c3b487650ece 0xd6c34b85c506f2 0x162c45e89a508d6 0x40c08388ad089a) (w 0x1644458806f12da 0x4072859310ba 0x34ec4f741e9822e 0x7a429285230902)) (q (w 0x1bc4b681070206 0x217422685911162 0x164c00080e5115a 0x1c9c42e41e9822e) (w 0x26342c9800101ca 0x1c9e08b82bb116e 0x232c64d84b91be1 0x217422687270a2e))) (q (q (w 0x164c00080e51076 0x189415d88b7131a 0x12e608b81e91186 0x7a425c81091a25) (w 0x7a608b80010576 0xaee08b8ac10001 0x11342c88ce31161 0x164c42e80010576)) (q (w 0xaa444942bb822e 0x21e400082bb0212 0x2d6a000c11703d2 0x232c19582f7199a) (w 0x7a616188b8822f 0xaee08482af1141 0xaee15d82c31001 0x1c4c09d81df1501))))) (q (q (q (q (w 0x2e9c37a86c10e0a 0xabc43588a104e2 0x3942cf85a10582 0x221c1618801089a) (w 0x445c82bb0572 0x77e0ca856c8003 0x4ea15dcd7f0515 0x12fc43142f7952a)) (q (w 0x8740df44b98fda 0x4340e48a50897f 0x1bd61b18d2a8b43 0xc6a18ac3151051) (w 0xc5448f472790a6 0x2d241a143159266 0x26366508be09197 0x35aa4d2c58d11e9))) (q (q (w 0x29243c589ef8f96 0x3a407586930e3a 0x3ae528810b03c2 0x1fd43188e250a3e) (w 0x24a40b288710396 0xadc44682711c16 0x113440382ad114e 0x2c420783ac83c3)) (q (w 0x371c01e826f0bc2 0x8f40a28141028e 0x3694332857b0af2 0x16ec0c68dd30686) (w 0x24ec59d816113ba 0x23d4429880703c2 0x2694499892902ca 0x168407540b18002)))) (q (q (q (w 0x223445381cb04e2 0x1fd422682b7055a 0x24a40b28871100e 0x281c4be8d6a81d7) (w 0x24cc31880ea8283 0x2c44e08e1f0d06 0x3892058c0010c62 0xa243868a0114b2)) (q (w 0x113415688a704e2 0x20a417080e9100e 0x405882fb111a 0x154c0438c3481d7) (w 0x271c0c187750fc6 0x247c2768a5917de 0x1a1470f833b067a 0x22345a480e901d6))) (q (q (w 0x201c42988f51052 0x2c417d8001089a 0x3a418382ba8163 0x1e2c38d88291a96) (w 0x382c49485c50b12 0x9c40e58ab70216 0xab445386530e0a 0x25e2075c44d06f2)) (q (w 0x24cc4f584db1bfe 0x229c329875301d6 0x3ae1bc844d055a 0x265c6d283eb1ba5) (w 0x3fc0c68b3b13ba 0x229c0e58271156e 0x214c1bc844d055a 0x21c2075c0eb1276)))))))) (q (q (q (q (q (q (q (w 0x1fd4075814582ca 0x440389290162 0x3ac15b888c81d7 0x3192075c001100e) (w 0x194c241893b0a2e 0xa2407f870512a6 0x229c0e58271156e 0x3a41bc844d055a)) (q (w 0x20a40a2888d031a 0x3ac17082fb1692 0x214c40389290162 0x33b448f40eb8002) (w 0x1a0c34289c11266 0x4318844d01d6 0x1b2c66f40b18162 0x64452c87e30eba))) (q (q (w 0x3942268829133a 0x51e0968dbc81d7 0x78628b84db19ad 0x5f4691851f1339) (w 0x14245ff80b88577 0x1f8c55a84430a02 0xcee096805b00d2 0x1ed219ec1811051)) (q (w 0x21c21f5c627085e 0xaac707457b8b2a 0x22322d0c92911ba 0x247c70f80b11c4e) (w 0x2232329c0010d0a 0x263238ec8291526 0x27cc1a149a590a6 0x192c2de8629061e)))) (q (q (q (w 0x2c3c03484db0c9e 0x223407288531b06 0x1f8c0348cf093e7 0x1b2c0bc80a11493) (w 0x1ed4414875d0a72 0x136c280850908d2 0x27cc07f8317046e 0x214c226871d123e)) (q (w 0x223416580eb01ca 0x4058812d03b6 0x9742ef8b3e8e3b 0x5fc57e87e306e6) (w 0x11a455c87b50ea6 0x113426d85010a12 0x15bc2dd83ea93e7 0x20a44f9864f0c96))) (q (q (w 0x29221f5c88d01ca 0x1ed43ae80a10d96 0x136c280850908d2 0x3fc0bc82371052) (w 0x269449985c507d6 0x36ac48f83170686 0x3ac165871d0a2e 0x76c429844d0ca2)) (q (w 0x444680e5025a 0x16ec4ee42378162 0x26961a68dd307d7 0x24ec4d286a9114d) (w 0x24a4058888d046e 0x86a11bc00111ba 0x31a41a184db04be 0x171449981470576))))) (q (q (q (q (w 0x1e1c1508585060a 0x1da43b286010e36 0x214c226894514a2 0x72c05881090002) (w 0x27cc50187808577 0xc1430083430496 0x17146eb82a1053e 0x36f4414858d1266)) (q (w 0x145c28f891f133a 0x4b408481cb0576 0x446e89290162 0x8dc000878f0ca2) (w 0x136c0a38c688577 0x51e15388a71356 0x11a43ae8d290ea5 0x27cc2e18bc693e7))) (q (q (w 0x11340a385171b7a 0x4244d584db025a 0x24ec15388a70396 0x2c400082370576) (w 0x44948164828f 0x40a3857a82cb 0x447a8653028f 0x4240e58dc4846f)) (q (w 0x2c411b857b0f1e 0x24cc70f86311382 0x447a81470d06 0x149c6d88a58828f) (w 0x110c6054237889a 0x5fc5ac87e30b76 0x2e5c26d8357037e 0x35ec234846b0032)))) (q (q (q (w 0x1b0c6ca870d1402 0x41c0818337118e 0xbf447a844d1176 0x8a411b891f03b6) (w 0xb8444688531692 0x20a453b892911ba 0x73458c42bb85f6 0x171422684cb1b2a)) (q (w 0x1f8c3648cf08887 0xcdc04f870d0676 0x3fc08381791b2a 0x145c2c689330886) (w 0x1184075831b0576 0x8dc48f82fd08fe 0x22344298b490452 0xb8417d8a771052))) (q (q (w 0x51c058892911ba 0x24ea15dc00111ea 0x8dc48f82bb1256 0x237449486a9114e) (w 0x20a40588a7705c2 0x2d2411482fb111a 0xaee0008853028e 0x223405882e10b41)) (q (w 0xaec438800105f6 0x247a15dc001028e 0xaec3428e1f14ba 0x51c17d8829111a) (w 0x51e0588001089a 0x5400580110e65 0xcee0848db48577 0x6c654081b1129d)))))) (q (q (q (q (q (w 0x2a5414744438dbe 0x1aac1148d948997 0x15ee29c8c6c8a4f 0x1b2c4a980ff072d) (w 0x1d743a9857b06b2 0x10644bc87b508ce 0x15c426d85010a12 0x147c291891f0ada)) (q (w 0xe4c260844d0a2e 0x24a4096847f08c2 0x149c414439791ba 0x120c1708b490ed2) (w 0x360c08383790e3a 0x1aa44538317072e 0x51c226806f01d6 0x39442988dd1252))) (q (q (w 0x3ae0588001111a 0x4075816510e1 0x418a888c81d7 0x3ac3428683028e) (w 0x4b46de8d8281d7 0x2aea0b2c10900de 0x36f42b6813b09b6 0x145c28f891f133a)) (q (w 0xe4c260844d02ca 0x4096847f08c2 0x2c4084814700de 0x51400080eb0f1e) (w 0x228a0b2c0011252 0x254c3a0877308ca 0x4244a28d830eca 0x514213878f00de)))) (q (q (q (w 0x1a1470f8933123e 0x449481650d06 0x3ae07581470162 0x20a41148237123d) (w 0x26941708b491256 0x237449486a9114e 0x51444680e510a6 0x36f46ab41659252)) (q (w 0x1bc096844d0212 0x59415388a7028a 0x18c449489c11276 0x3ac0a380b10002) (w 0x81a000c001117e 0x46415240b18b72 0x9d4139886c81d7 0x5161918d9e8233))) (q (q (w 0x2e520a3c5e11589 0x13b440d41658a2e 0xc564878138846f 0xe5e6a58a331861) (w 0x4f2232c59111d9 0x26540a3448380ba 0x87610e857e828f 0x3632293c06114f9)) (q (w 0x171c19f45a1940e 0x194e0d68286867f 0x353a354c03716c5 0x64c33a471d8932) (w 0xd2e1a588428ceb 0x1a4217fc54705fd 0x12746ac4691868e 0x1c63fa80709087))))) (q (q (q (q (w 0x292451c4f714f1 0x166c6ad40a5801a 0x231e33c8e169177 0x33e219fc59d067d) (w 0x10746ed492b839e 0x26961758ad0883b 0x33f2052c3bf0149 0x14ec08b49f380de)) (q (w 0x280e0c78c0e822f 0x192c32786290161 0x28ce30582a48163 0x24ca524c52f1b9d) (w 0xcac5224a518b1a 0x1ab635686c0948b 0xa2a52ec7850b11 0x180455b4a77835e))) (q (q (w 0x2cb253cc109187a 0x72c6a24a938726 0x37c4074ab586f2 0x152419581ee9583) (w 0xcae21b856e83df 0x15b2568c79b0e2d 0xd5257cc5010a5e 0x2c4600880150016)) (q (w 0x25da4a5c94b0271 0x10dc2b54b158b52 0x2d6e26d8a629633 0x4e25b1c3191329) (w 0x109c5f34bff8d8a 0x29242b64c0b80de 0x247c342899d1652 0x97410d4c35917e)))) (q (q (q (w 0x12b461a421b8686 0x20a261ec91f0a0e 0x1bc5394c6982fe 0x31b604f8b4894e7) (w 0x3122666c1811021 0x2840bc4cd78b7a 0x32fa676c53919c7 0x2e267cc5010a12)) (q (w 0x33f60508179080e 0x344e281850b0f69 0x1b1a11cc239040d 0x15046c84d239b7e) (w 0x35162dd89769a77 0x353e17182e70df5 0x32fa6a8c2730511 0x2ca46634d57886e))) (q (q (w 0x17d62fa8c22998f 0xf1c0088015069d 0x20a2611c36f06d2 0x41c2414d5981ba) (w 0x9c40d6819c8907 0x4f20cec2970ec2 0x142c6c84be597ca 0x282c5ce4d5b8a06)) (q (w 0x293a5cecd190ab6 0x229a68cc3090386 0x2740594d6b98a6 0x2dd60868b74813b) (w 0xf1c1a9834f196d 0x10f4008800b002a 0x141c2b985d712d6 0x1702340c6810962))))))) (q (q (q (q (q (q (w 0x35ee6a780d701ce 0x11d25ccc2c31731 0x36262818d8388b2 0x35126cfc1611329) (w 0x35162a48dd31a26 0x4e46d5ca9518a5 0x37438381389b5b 0x1c1e13881090302)) (q (w 0x33f40b884d702f1 0x2fec2bf44d7813e 0x1f8c03588f497f7 0xbf418981fc99fb) (w 0xc8c19481d683fb 0xd4c07c847a8647 0xf1c00a800b0022 0x4fa6d8c5bb1846))) (q (q (w 0x132c09f4d239a46 0x27de4fb839e8997 0x2adc14f85ff18b1 0x29e653c860318b3) (w 0x11d26dac1990d01 0x104c2fb4dbf8c12 0x11ea6dcc4351b72 0x374201cc57f0072)) (q (w 0x2f8617a8b4917c2 0x1752058cb490161 0x170c6a445d5863e 0x29e60848a789a93) (w 0x29e24a4c1991291 0xde453c4dc58396 0x1cc04e4dcf8396 0x175a6e8c3c3013b)))) (q (q (q (w 0x5726ebc4b10332 0x3260bc81770192 0x376e256842f0ad1 0x15a26f7c0c501f1) (w 0x350a6f8c4ad0876 0x2741a749c5938a 0x2d2435480ef04ba 0x192c68a847718ae)) (q (w 0x1ed431384591b12 0x375c2b98c75088e 0x214c28384b10332 0x1aa656489f2813b) (w 0x25ca564c609196d 0x36224b9c4af0a0e 0x2b225a8c62716a2 0x141c624864b0af2))) (q (q (w 0x36c46548cb69593 0xd4a654c5071846 0x12bc5644d15878e 0x37ee301876e9b13) (w 0xeca672c30519c9 0x15726ffc4230836 0x383e2118e0b89e2 0x2e564168b951029)) (q (w 0x384e05b82210059 0x22624b1c18112c5 0xb541854e158212 0x100a70bcc311606) (w 0x11d2201cd670bf6 0x209a6b3c365096a 0x36fc3254e1f8302 0x502710c3651b7f))))) (q (q (q (q (w 0x10947054e258396 0x389e031890e9c17 0x3302471c06311c5 0xe4c2cb4e2984a6) (w 0x38b6306857e9c57 0x235a69ec3651a79 0x38c62ad855709c2 0x35b2719c5c51a19)) (q (w 0x16746bb4d6d8216 0x19bc5e34d778b36 0xe6c010835e9c6b 0x42462f4e37873e) (w 0x384069869e98bf 0x38ee00583529c73 0xe2546c3791519 0x145c201421d843a))) (q (q (w 0x38fe0c9856e9c7b 0x1222357c5c30d5d 0x33fa720c1070702 0x32cc0e9445588aa) (w 0xe0457e41d386f2 0xa642c44cff820e 0x35ca14cca0715fa 0xdbc2bf4d7384aa)) (q (w 0x1a0c45f4e43837a 0x281c0e9467b8cf6 0x1a6c37f41d392a6 0x391639d839c8dff) (w 0x35de49284271aed 0x228449482af1171 0x115c24c848e9c8f 0x5e46368bca9c93)))) (q (q (q (w 0x49c6764c6d862e 0x393661184749c97 0x342a727ca2308d1 0x39409c4e518f36) (w 0x13cc1758a409ca7 0x70c4784a418302 0x1aac0ce82868387 0x2c62478c2710e36)) (q (w 0xf542d74b198a72 0x1b245008dd48b5f 0x3a44fc8b4a9bab 0x6bc1ad89fa93f3) (w 0x2d2e3368bf293f7 0xee41df896b088d 0x322a72ac5011886 0x14042b68a0902de))) (q (q (w 0x241422c8e5482df 0x395e67a84469cab 0x3954000816f1225 0x14042b681930ad2) (w 0xee41df8e5682df 0x5bc2c886270a02 0x14042b681930ad2 0x69c0d4861282df)) (q (w 0x15e02b82a4834f 0x16e62dc82fd0c9d 0x232e04f88cf1195 0x111c02885f50549) (w 0xc5c09381791196 0x28241dc83bf02b6 0x1a142b7816f0942 0x189c0d3852b0a02)))))) (q (q (q (q (q (w 0x220a0adc19508ba 0x1daa2fac8810002 0x95457a476b8a5a 0x395e15789129cab) (w 0x2b5c623415b82b6 0x106422388cb15af 0x24cc20185170ade 0x12b447a896900de)) (q (w 0xcb442989051276 0x1dac1dc83bf055e 0x432582f5032a 0x56c34286270a02) (w 0x56e342819515f2 0x232e15782ab10e1 0xab4403415b82b6 0x2720adc15b055e))) (q (q (w 0x1a1440389051b6a 0x36d61578904813b 0x15bc20c840b15ad 0x24ec201806f0a2e) (w 0x12bc47a809d1266 0xc3c5b185d7095a 0x192c32382fd1b62 0x36d428388cb12d2)) (q (w 0x276342815b054e 0xcdc6118db90b2d 0xbf43208039055e 0xa9c30382ab02b6) (w 0x18242838c430d0a 0xd0c6f487e28073 0x23d4499830f0436 0x32d42de88071276)))) (q (q (q (w 0x310c01c864f1b12 0x1a1431286090a0e 0x214a01cc09d1b6a 0x10346a0409d855e) (w 0x2740ca803885fb 0x19061c2848e8073 0x126438e80f90f55 0x4c423884508ae)) (q (w 0x36e606e881e95af 0x37a62dd83390c9d 0x1c7458685311951 0xabc48984570932) (w 0xa9c6da868502b6 0x103c2fb40398072 0xcdc5e888ce961b 0xe40008e56866f))) (q (q (w 0x14c4250864097a3 0x27c412681c48c83 0xb8c47a835914a6 0x114422782890c82) (w 0x362c23486030896 0x1b1c4fa89c70dda 0x5fc09f887d0d86 0x136c711882907e6)) (q (w 0x716072806911ba 0x16ec3da8c4d0b2d 0xa24170864f13d6 0x93634280e513ea) (w 0x79c0d681af1aa9 0x361c49982551ae6 0x934301846b06ae 0x27d403488dd0dda))))) (q (q (q (q (w 0x7160e280e5138e 0x1b1c126cc69027d 0x394034815b038a 0x2f4415782a7111a) (w 0xe414b8e470556 0x714361824c838b 0xe4153888d01ca 0xe615787e300d2)) (q (w 0x28cc12185f70b2d 0xcdc3238b49065a 0x12343da85bb0c9e 0x15bc2b985310942) (w 0x37240cd82ab0d0a 0xabc429803902b6 0xc5c725415b97a2 0xe40cd815b1c46))) (q (q (w 0xaac4388bd1055e 0xe61578807055e 0x56e5528a3710c5 0x71625085311819) (w 0x244a121c535091d 0xab401c424d8002 0x1014008838c8073 0x1a142b882030557)) (q (w 0x129428485010332 0x46c0468c9c8407 0x14c400880150016 0x142425281990406) (w 0x6ac49342038a02 0x9c41708b4316b2 0x10f41f083dd00da 0x1f74440889b0fd2)))) (q (q (q (w 0xe44748cbf10ca 0x15b429585d71a5e 0xcde3428199094a 0x80c1eec5350ad9) (w 0x80e34284a50332 0x1a14252819907b9 0x4408d8d3087bb 0x142425284370ac2)) (q (w 0x6644f4448d8a02 0x80a2b0c685094a 0x15841ee8461091a 0x14c463d820287bb) (w 0x664342850719f2 0x3422101c3dd094a 0x4400a83c7069e 0x123621f8d11197e))) (q (q (w 0xcdc3408c75088d 0x15b42eb852b091a 0x1a141ee82031a5e 0x31ea101c4a50332) (w 0xadc10143378a62 0x3a44fa8c528407 0xafc10143dd8e26 0x5be295816e8407)) (q (w 0x5bc59482c30f69 0x66410181c5094a 0x2ed412142038d0a 0x90e34284a102de) (w 0xafe1e381950389 0xafc121885106a5 0x90e34284a102de 0x2ca215fc8db0c8d)))))))))) (q (q (q (q (q (q (w 0x12843428243032a 0x11ba121c0150016 0x1b2c071813f0042 0x12363ba89c70efe) (w 0xd3a2b0c2eb0e0d 0x29e2320c1290246 0x2e21c0c1d10702 0x2e6444646818336)) (q (w 0x18a417a8cae8fbb 0x7ec100826e91b7 0x249e282847483f7 0xd2a329c2e90ca5) (w 0x11bc23480410042 0x123a5e8c139027e 0xb72606c35106a6 0x100a16ec6fd0f22))) (q (q (w 0x187445d47918a3e 0xde45704c4d8c3e 0x2bf4473848895c3 0xba46a348e792a6) (w 0x114c291893e98d3 0x271613889c498f7 0x327627b844d1571 0x32be2a1853d1b21)) (q (w 0x51a65fc5931061 0x4c3a44d098cd2 0x15c2697c00f0012 0xf4c6dd4d47894a) (w 0x326e2998c9a9aab 0x15fa5bec62516f9 0x361e0d481a30b66 0x5e4208841519d1)))) (q (q (q (w 0x36606c8d70882b 0x33a60e8837d0b11 0x27c26b8c45108d1 0x20f42ff844f1ade) (w 0x12ac46f4db59096 0x14560c185149b77 0x3002725c2c311bd 0x10141c64c018a2e)) (q (w 0x2d7e28b8b5e9caf 0x32fa72cc59110a5 0x4c7254e5b9b1a 0x34bc3f5800f0012) (w 0x19e42998d469a5f 0x4c00488de9a8f 0x171442b4e4b801e 0x397628b85c31a0a))) (q (q (w 0x4c3be809d1075 0x32fa04ec00f0012 0x397e69783791b8a 0x2400988df013a) (w 0x1bfc12b4e61801e 0x20ec15c88348dff 0x190c5ec4e6390a6 0x4c0fc830301f2)) (q (w 0x115c0d382050012 0x4c170894f0e8e 0x4b4141800f0012 0xd0c0c887a68c87) (w 0x2bdc339824b04aa 0x352c0e58857060a 0x21542c987311262 0x1e9e00780090026))))) (q (q (q (q (w 0x352c42b83051a11 0x32fc0ff85e51c4a 0x1aac4be86430f4e 0x1dfc3b9871b0de2) (w 0x27441d84270aa6 0x4c0048e610ee2 0x190e4298e63001e 0x3e42768bd90e8d)) (q (w 0x39843b884db002e 0x214c00780130012 0x190c0968e630506 0x30245e346439a5e) (w 0x3c339849d091e 0x1dc446f87a788ae 0xe4c00780090026 0x32fe32185171076))) (q (q (w 0x27465f8e5f10a5 0x69c1df8280997f 0x397e22b82051086 0x3c004801311be) (w 0x215c28f87710726 0x3c0048013197e 0x29fa65fc6430a2e 0xdcc3988e5b0e86)) (q (w 0x214c24e848f0b26 0x1dc422b8d2f0b8a 0x2400988570a3e 0x190c28b809d001e) (w 0x214c18f8d089cb7 0xc1c5d84e6383fe 0x32fc7318e5a9763 0x215a65fc83b0bca)))) (q (q (q (w 0x215a5afc52116be 0x251a72dc51b16c2 0x1cc24a3c3590b56 0x392c697859300de) (w 0x398e00780090026 0x294c6db81010275 0x281c5148ce90742 0x1e843ca87990d96)) (q (w 0x15fc2d48e5d0bd2 0x212c41e81a90346 0x32fc422809d084e 0x2d7c72d8d2f1cc6) (w 0x2473087711c96 0x20ec321800f0026 0x1cf464280169ccb 0x32fc4228357109a))) (q (q (w 0x4c0048d2f1cc6 0xd641d04c85801e 0x39943cc83b31452 0x109c425883d0bd2) (w 0x396c7318cbf108a 0x20ec730877116be 0x190c2bf8e5d0b52 0x392c0d481a3190a)) (q (w 0x2d7e00780090026 0x215c2f08673178d 0x16a41c78985076a 0x21540ff81f90bca) (w 0x83467b8db483f3 0x281c617829b15ee 0x17fc38d86f11522 0x1d1439e873b0c06)))))) (q (q (q (w 0xdc442684670792 0x72c0fc857f06ae 0x215427585930e62 0x398c7258d2f16be) (w 0x190c28b8cbf108a 0x24009883b013a 0xe4c0d481a3001e 0x2767258b27084e)) (q (w 0x2c820d1cab118a1 0x14ac14041a98a66 0x115c0d382051cbe 0x7e629987a6834f) (w 0xae40fc8ad7034d 0x164c3988dcf0ee2 0xabc3be8d2f025a 0x1ccc04e884908c2))) (w 0x4c00780090b22 0x34f 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,80273342496796),(14,1333088032240345093),(21,130868728892618215167950853),(22,62871669684270893737582734),(28,139103321989303),(29,7342691439533838475398),(33,103374078441400680801665031),(34,98967322140813),(35,196819158228999),(36,8707881124070914588813),(39,999917878961578119),(40,113260906021007),(43,7342659925882862485639),(56,21761550277852453192908804),(68,1117003217700716560),(78,10939670625),(82,999912927468396679),(84,100067236446375),(88,77380587593326033643094178),(96,12544200348019135275027),(97,126033542186047456325828627),(100,8191336257911895883918),(101,100067639189659),(102,968371786755506323),(108,14647097636781151133702),(117,855784546461073561),(118,207993875794555023565875363844),(126,116560313360519),(135,767606847874518221259964350482),(136,25994340335139282386731012),(137,105563385159812),(139,9445881522747591794850),(140,59485102989450378726497030797378527236),(160,1860056472676450342),(162,140200551743650),(163,9445881522748598501550),(173,7379454317793766481929),(176,1148557006153965730),(178,1153061709319430239),(183,9445872500154771898583),(206,421967749017621098016838501415330152333316),(207,4612122914324513988628),(208,1337598229742911508),(209,11400479695804758941721),(210,95668787273862),(211,1121513418156957809),(212,1148541614467752086),(216,762659318920820336917485920260),(217,1315079681447600132),(223,810742502202318980),(225,2150098843603716459575852614696964),(226,9445746393866841956512),(233,68623383173961071969438155233933967364),(235,837769598330101906),(236,117661167575174),(239,9445746397716005191873),(240,42540326499454122456254894879567241309),(244,16711360619),(246,936841641964216462),(247,140204511453359),(250,37480611392548597035008028),(253,1080966726785761424),(254,9408979020801700765858),(257,1139534415212847257),(259,102266259734690),(269,5192923322692747408753945948192913),(270,4787208281858330549579497157853352),(273,77380587633858430155210914),(283,900773258029867080),(284,860289795288826018),(287,29319919527889374464344072),(288,105561505374261),(289,626465669999504545310672756929),(294,139104865665109),(296,12986944727638283100177),(304,869296994543542434),(310,15237433991082717667369),(316,1396163716931960851),(322,1866130252360779871084523250941964),(332,15237506048676554334263),(341,981899631423717575),(349,981897982156275784),(351,633901773380059439514267467926),(354,1253416),(363,155039394127890),(365,119859586490514),(366,37480722275684918933962796),(377,869298644079460514),(379,1391626030229389320),(382,552187756411311228135876927621),(383,9408979020803177095330),(391,869299743725289634),(393,1148524020670759074),(394,1012719580152844812904445411332),(397,106115691282594),(398,38386973864499874327928857),(400,1148522920622260386),(401,1148522920420991122),(402,824256600089084054),(403,38387564128778437632663569),(405,77379554490089513927573649),(411,77379554463065167384281233),(413,58337386136381010359820311),(414,136345951674393),(415,34156249986663390040768556),(416,77681453772958617790742664),(418,80273342496835),(420,196821105123395),(421,32039670540121858879045636),(422,1148557008100139191),(423,887298196832829572),(424,896305396087570564),(425,950348591616016516),(426,124804368744580),(430,1459208065542299652),(431,1459212463857246212),(440,954875284611965060),(448,47832447000583),(449,12027664488512367419398),(453,999917878962151559),(454,113263121064070),(455,1135039063399170220),(456,117661570228358),(459,38387564160297588180295721),(473,15053020595190753755202),(475,923326993851793540),(477,9408965514403885097150),(478,932334193106534532),(480,113263121064079),(481,986377388634980484),(482,33248670142206433546395670),(483,119860593524899),(487,21104030014092484563915417375646023721),(494,11474257652804707852317),(501,1153061709319610556),(506,13209454077727453339680),(508,900789752046420035),(510,15237582624165011775561),(511,7674638256168252850309),(512,9445872513898734166197),(513,572019281391968329),(522,77077212323189069018562710),(526,4685981949314176983048),(545,960734560909759639418044620804),(554,1540282755445891091),(562,136904230830152),(577,10330568516987066195975),(582,13023815693936053395461),(604,9187455922190305001496),(607,851279296895164548),(612,12986944727088527310875),(613,18135842811238431282331656),(615,33853833920188962826395664),(619,42207532655818064223487422742362464392),(628,12987016787981436035104),(637,2150173130585465956269840052797468),(638,16710696988),(647,138553499295956),(650,12986944728737324965905),(659,99136086609449551411879943),(660,311992929939422362203222278210),(677,37783433305389451108974621),(688,37782510923150869070585881),(701,77379554463060768196919446),(702,972894631594598548),(716,1333095729492992008),(720,1860047123941613609),(721,119988581118654520838250505),(722,2150098843603716468584700197396484),(723,170981440667686),(727,1639371844329447468),(728,3456788386828252150479121184780894575161032708),(732,9445872508950931841197),(736,1823994134176776196),(743,1720444884831969359),(746,1153061708514320577),(747,9445746396616225054880),(750,139654084813006),(751,139654084812974),(752,131957436039342),(753,139654017433774),(755,38388006967742993730805780),(762,1139528367697461300),(770,1945622115810689074),(778,1387212592636117012),(791,1013428127551529110),(800,7932987261437885997188),(809,11363757328498919055401),(812,1720444882952609847),(813,14093884489946423287870),(826,1148550411231920273),(829,17249050865),(832,68009752068149049088393352),(840,2804229396311381688324),(841,1751936540138848260),(842,1769950938648330244),(843,1787965337157812228),(844,4612100396326377136148),(845,1751958533056086060),(846,1769972931565568044),(847,1842008532686258180),(848,1724931989905834064),(849,15385147558008749203476),(850,1873515038850056200),(851,11400650838089163833364),(852,1764750391388116592179034271719444),(853,3547445),(854,1265541735216627734),(855,1153061707439792191),(858,3350797),(859,3481873),(860,14499618272979467206722),(861,122609976475774),(862,37480722203628425615786028),(863,3350807),(866,2892057),(868,3514649),(869,3547417),(873,3416349),(875,3514653),(876,3547421),(880,3252517),(882,762648444787387575371703951380),(885,1661854653530554376),(886,3481897),(888,3547433),(889,14942340130748496445506),(890,633901773380077451712814162108),(891,1783483730447679532),(892,3252549),(893,1819512527466643500),(894,1842030525603495980),(895,32038674262801896899411984),(899,29319661129369800717606937),(900,136902083813430),(903,262463237744544753136515039236),(904,2548009),(906,3449143),(909,3547447),(910,1139534415213011077),(911,15680241429890661425200),(915,136352395419820),(917,80273342496875),(918,9445881521098123042988),(920,756685010740740136),(921,900800198816596040),(927,1481746407194722384),(928,3481929),(929,2941257),(931,954843394345042004),(932,105562915258500),(933,14610298737421724516418),(934,1134987379439861884),(935,1143994578694602878),(936,1080944183911415920),(938,3023189),(939,756673460969054248),(941,999917878961684563),(943,29319919527919614859411478),(944,1491011),(945,3449175),(947,3514711),(949,77380661420837475651690679),(950,14610330271413866733609),(951,1540278906820042774),(952,963850593599782998),(957,3514721),(958,819735405523927094),(960,4169459615997574381606),(962,3449191),(963,3481959),(967,136352395337782),(968,572019281593294921),(969,684627416702812184),(973,3481969),(974,1008926177124515936),(977,1860053722890649650),(978,810728206269186100),(980,76472860084835697019748486),(981,9335065929974743187604),(982,51177427936563469212387987540404125700),(983,51177427936563469212387987541813526534),(985,29319919505397767626555414),(986,136354073264332),(991,3137877),(992,34156213174251582665654304),(998,8855121781692070961176),(999,1148541615004549255),(1004,465523892125557326400555437718122614956036),(1005,8855337954475728314409),(1006,12080848948),(1010,9298239956233342033961),(1012,77380587521266241387331744),(1018,548888),(1019,1080962875139153972),(1025,999917329072070839),(1030,1148557009173881015),(1036,972895731105456151),(1042,1387177408666705956),(1045,1134975282328117273),(1047,1139534415213011092),(1049,1945623766688825404),(1051,136902150111284),(1052,138554573168781),(1055,6493974569610130817105),(1056,1121518367436087446),(1057,9187478466036428816584),(1062,12101573072442572177416),(1064,123709488177287),(1072,3579051200253008257049),(1078,59485102989450378726519544947023167492),(1086,27808430103891370167140360),(1092,983009018435182895615164186628),(1098,38387453493361538668937248),(1099,3579051193653321211912),(1102,136903559659574),(1105,4612068857384486019092),(1111,29319845686892426971840520),(1117,309519165997544756919495245870),(1123,1148554259522584769),(1125,12953509928),(1127,869296994543485073),(1129,14647012062339038109700),(1130,77379554481080115716956305),(1131,123314603042287727034376258),(1133,9334921800491271078035),(1135,136349240836228),(1136,1950087779065298964),(1137,10330361346456203501573),(1138,67405584369311056089612424),(1139,124831036756731551350833174),(1144,589386673542727774707744133008072867201028),(1152,8276094665860639745236720700375072),(1159,15089828501747556081668),(1165,1396149973036638230),(1171,8302007727800893153476),(1173,1612459094592331823),(1175,517249969098023311461261407400700556984364),(1176,1720444885033427038),(1183,1540282755446358089),(1184,1540284404713799759),(1185,277331515939624790701357154348),(1186,1540282755446382614),(1187,940937193163751228171704967241),(1188,77077323026176458423279769),(1189,28412966809682178847457300),(1190,12987070831177568067609),(1191,11363577188362450542617),(1192,9408812373322977894598),(1193,3383639),(1194,3383607),(1195,2547993),(1196,18740379584583234373206036),(1197,25691961310803128658108438),(1198,3416445),(1199,37783101264009320020279328),(1200,3023129),(1201,84628386433217747979804692),(1202,1720444885033427006),(1203,1153061708313116883),(1204,1153060609606951132),(1205,1153060609002791125),(1206,26297272851902627781484566),(1207,103374594981762691779313686),(1208,1130524467246309524),(1209,9445872513349314060436),(1210,1396149973036736534),(1211,1153061709319864540),(1212,1531274456680013844),(1213,1148536666665402521),(1214,3383679),(1215,84122774044758),(1216,1117003218305556617),(1217,968391031363379333),(1218,4686036006805302902864),(1219,11363464594523139842073),(1220,1148557009912430812),(1221,8707854093673433104436),(1222,77380587593311189900599458),(1223,141303955292256),(1224,138549270642784),(1225,977380080823631924),(1226,1153061709319626942),(1227,1148557007965921468),(1228,38388006967750141026107440),(1229,3394592769464282038292),(1230,16644317280),(1231,2531613),(1232,1866112920293351043608965686657036),(1233,16711360552),(1234,1878069769794920477),(1235,9408965508355497230498),(1236,12953264168),(1237,1148557007965921461),(1238,29319919527919614859722784),(1239,3137889),(1240,534855084371945943980223701127),(1241,1544781406935744532),(1242,77077323035185857238147232),(1243,1148541614803321025),(1244,3449141),(1245,65288635762665729982890036),(1246,9445881507353825247377),(1247,1153061709118365889),(1248,17248010364),(1249,1616840100485341206),(1250,26296424243129542303227924),(1251,3416405),(1252,29319919527918515348176916),(1253,10201137176),(1254,327704),(1255,3449173),(1256,1866192158128120523177374324523020),(1257,1121520016703504534),(1258,115465033918161135642271766),(1259,1148541612990840974),(1260,1927609368179343420),(1261,1139528917520589001),(1262,1153061709319864508),(1263,999917878962102407),(1264,3121511),(1265,8117540287063462060180),(1266,77380144799410671112683673),(1267,11363442076524398936069),(1268,9445746394417134698656),(1269,1153060609002799292),(1270,1153060608666992819),(1271,15939599238178223669286),(1272,262470492037476332793191841836),(1273,84628017435285879810891796),(1274,3416373),(1275,24181209932196912868540424),(1276,37782068178777850683736093),(1277,210474592351280099663320088581),(1278,119307279974472),(1279,29319845709414273399390228),(1280,3514709),(1281,9445746394416597770393),(1282,1013428677844189334),(1283,3383655),(1284,1139534415481462938),(1285,12987079838376621506589),(1286,9445881507353825247385),(1287,703187724824897537175839735820),(1288,3121461),(1289,37783433305389451108917273),(1290,1391681012522254396),(1291,37783433282875301464145940),(1292,14020097521897922011165),(1293,972894631594893460),(1294,7969898747490334834833),(1295,1139529467276443853),(1296,954875284611965077),(1297,1387154318989631508),(1298,999903580410617879),(1299,38387896287276902206029894),(1300,3449161),(1301,2892105),(1302,29319845686892427106058248),(1303,29319919473868721944264712),(1304,1153061709319880926),(1305,1130507972356915350),(1306,1896059428487610376),(1307,900803498021822473),(1308,12987079838376621940768),(1309,1153061709319692478),(1310,1878069772278267964),(1311,1661854653530554404),(1312,37783433305411991298613273),(1313,37783433305410893599178784),(1314,631416523462150734003139920014),(1315,1387141674270367780),(1316,136354543165644),(1317,2793801),(1318,684600475916083224),(1319,1396149973036736550),(1320,16644644976),(1321,262470492295739760873408970758),(1322,32039854985043498058162180),(1323,1139534965237235890),(1324,12544222866021097578525),(1325,37782916796576829731733536),(1326,231454580195366),(1327,37783433354950489835978772),(1328,9445602257235134111805),(1329,12987016787981905764384),(1330,871570240589225271613538598944),(1331,12544200349122673680409),(1332,1544788004811014176),(1333,954831846989602900),(1334,1148555905367113890),(1335,3514697),(1336,1143983578141630485),(1337,13023730101353877544980),(1338,12987016787982039588881),(1339,11363433067675876753413),(1340,391851654179504153),(1341,114860497212360430753120276),(1342,12101573072442572193800),(1343,99136086609449551411879961),(1344,11363577185613537116185),(1345,562996686222671901),(1346,9408956492909435797708),(1347,13209264933137824538662),(1348,767599902602380218662916603942),(1349,15200680126069894455316),(1350,12101455965657785245721),(1351,1711436584052219964),(1353,139654688481406),(1354,2531609),(1355,12138340443856163864596),(1356,756658069954011176),(1357,11363577184513824161817),(1358,105559626096665),(1359,2695449),(1360,1481701871268823048),(1361,1657394489444892720),(1362,756683907134595081),(1363,29319845686869884097691656),(1364,18740379517029239962648584),(1365,2793753),(1366,1134975282328608853),(1367,136900472537128),(1369,14508622639543973983731720),(1370,108203546837458624910385193),(1371,26297162157928486757777430),(1372,27808430166941764950343700),(1373,1265562078530912276),(1374,140203706245310),(1375,10330424401798990340103),(1376,89615902122005),(1377,105559626588245),(1378,1153061709319880894),(1379,1080925486777049109),(1380,9445872500154570547388),(1381,1396146124611698710),(1382,999917878962200726),(1383,1148555359906676919),(1384,3023159),(1385,990910679572709509),(1386,990910679573217481),(1388,9371909852130196578344),(1389,810716658913746996),(1390,68010194893611054185111712),(1391,15790975927630359339028),(1392,34155733495849772466307094),(1393,62870046267194771252543621),(1394,999887088206897294),(1395,14020088513050473570349),(1396,34155733495852522185310281),(1397,1008859096646098965),(1398,972895731307806868),(1399,37783433282889047305846804),(1400,562997787881807901),(1401,1337586683192967176),(1402,22064667280066536146149396),(1403,10920801280799883444249),(1404,9445872500154771898528),(1405,196819964026950),(1406,1860047125082587158),(1407,12544348967910376710169),(1408,12101573059248230899720),(1409,1720444884832100446),(1410,12544348966810663755796),(1411,3137895),(1412,1535771458297954312),(1413,1013430327178879174),(1414,77380144848943670346965168),(1415,3468402264857574031380),(1416,124809201172684),(1417,198092471764557110219083251720),(1418,1153061709319733357),(1419,136901278171188),(1420,8302025743848468381841),(1421,136901412061238),(1422,5192920848324896149784143857320140),(1423,1860034480363347990),(1424,1013431976379195542),(1425,14020088513048594579485),(1426,138555176222792),(1428,77380587521266241387438240),(1429,136901277843508),(1430,139654687866952),(1431,77380144799408473029337248),(1432,1153060609606951100),(1433,1080980467325198420),(1434,1080981571735781447),(1435,7969952822025031950489),(1436,12101573059248096747537),(1437,140204712665261),(1438,1612349145577234470),(1439,8781650092015966797969),(1440,38387564128785036380258326),(1441,8855391997672062066729),(1442,1144051207502807094),(1443,116558434312327),(1444,1139516821281816738),(1445,9408979020254092705998),(1446,138551150149807),(1447,1080969473349263401),(1448,9445872497405992829141),(1449,1720444885033402430),(1450,9445881516150320627874),(1451,138004548583588),(1452,9445872506202152796324),(1453,12987503185538090344480),(1454,8191322747111268819079),(1456,140204712845505),(1457,9445881522746383933623),(1458,1612342547366469673),(1459,65289669037080275546341511),(1460,1148557009912176828),(1461,9408812373322977894601),(1462,77380661434360918514974908),(1463,136354408882380),(1464,14942159953224739758086),(1465,119860593524928),(1466,11437373169107428777991),(1467,1148557008100139198),(1468,9408924968810079289520),(1469,120960709206217),(1470,140204713058492),(1471,12987070831176964505632),(1472,208915598762076),(1473,972895730905170070),(1474,1711436584052031547),(1475,136353871487108),(1476,1720444884831576111),(1477,1720444882952527919),(1478,684616420914790424),(1479,33853833920188962826453008),(1480,106113677393944),(1481,999917329072070806),(1482,9445872498499262005276),(1483,10330559509787811454981),(1484,16711360564),(1485,999917328870719671),(1486,65803925514002631188525785215066701853),(1487,83568588398613),(1488,12101424440460527869977),(1489,12101501004952929615880),(1490,10330505466592283009044),(1491,227056332455986),(1492,1265537886321950728),(1493,14508622630536774728974344),(1494,999917878962077719),(1495,972895723387936791),(1496,1720444884026351671),(1497,76170591758970140204089492),(1498,65894390187793823386845316),(1499,981902380337037398),(1500,29319919527915765965029384),(1501,1148548762098712766),(1502,7969961829224622252167),(1503,1612342547366354951),(1504,9150557956290641444996),(1505,1932097572630560800),(1506,9408924967160811716770),(1508,1333095729023189000),(1509,9445818439365111021713),(1510,999917878961037335),(1511,138553499295951),(1512,56497869158019043824780075127055523860),(1513,1013431976379195575),(1514,122408425186410819356295234),(1515,119688342092277903713206338),(1516,1121517267924459668),(1517,1148557009912430780),(1518,1148557009912316094),(1519,12987070831177568526368),(1520,5192923329041194462796328870584482),(1521,999917328869679127),(1522,29319919473846178935914504),(1523,29319919473846178935898120),(1524,7859209291242790887558),(1525,13614134027244725207072),(1526,7969952822025031950483),(1527,29319919527918515347783700),(1528,131957436039359),(1529,9445881522748598763726),(1530,2941209),(1531,38387896273767753061204000),(1532,9445881522748665798861),(1533,584376011005927966967250436260),(1534,12544348966810663755801),(1535,1589788262325731348),(1536,972895731105652807),(1537,1396146124410241031),(1538,421967748591690496340042742049644080152580),(1539,1148538315999994054),(1540,131405062922374),(1541,279803768797938268057018507284),(1542,67103352950414751847989380),(1543,9445746394416597770400),(1544,66800826099900788803485832),(1545,136902082986008),(1546,9335065929974743072916),(1547,1914091971422060592),(1548,16711680072),(1549,77380661420835825109229702),(1550,113263121064073),(1551,123709488251033),(1552,37782510954692559136620573),(1553,119861063303365),(1554,81304430810679363213336642),(1555,63778253305456582278062212),(1556,65289927305007556807803014),(1557,7969961829224554872966),(1558,972895730435014803),(1559,1612350795582922825),(1560,1720444884227964990),(1561,34156213124709237045723168),(1562,9335169514965397217376),(1563,972895731307823254),(1564,990909029500231833),(1565,1540282755446284310),(1566,1139547059462414432),(1567,117111478493331),(1568,9408965514402811355326),(1569,1013430876733325513),(1570,1013430876733251732),(1571,38387564128782287601057800),(1572,9445872506202488479932),(1573,29319919527921814218211350),(1574,37783470270965980770877486),(1575,77380144799411771564171424),(1576,12617964804669589348377),(1577,1387141674270367764),(1578,75263934305763913476087968),(1579,990910679573217413),(1580,3210048751039303434262),(1581,12986944727638283100185),(1582,1148555360644874433),(1583,84628017354219986402648089),(1584,12544222866020157857817),(1585,1153061708514443439),(1586,9445881505701805949078),(1587,77380144799411771899830473),(1588,2535563670948496279326199803977774),(1589,140202162692249),(1590,42540427911501233245348449258996678801),(1591,11363577188362316300317),(1592,8301854587268801765528),(1593,1153061708313141438),(1594,9445872495206566863053),(1595,1787953244006555652),(1596,8191327264458147479752),(1597,1540300897656692809),(1598,972895731106570390),(1599,9150490364358582894632),(1600,1153060607593390268),(1601,120411020517526),(1603,196828621193286),(1604,972894631594926228),(1605,999919528296767638),(1606,8302007727800557535380),(1607,999917878962176135),(1608,1121518367436087431),(1609,999919528296767623),(1610,9445881521099331322062),(1611,11363757329598631878676),(1612,1130525566757953671),(1613,1148557009174143191),(1614,309511307094012310572627050516),(1615,9445881507354093682848),(1616,1153060609002537147),(1617,1153060606586691772),(1618,972894630990479507),(1619,1153061706366836926),(1620,5192923324204827137583255054090392),(1621,9445746397715736690721),(1622,77379554490087314971697305),(1623,9408843898519966613556),(1624,1135039063399170237),(1625,1540278906215669779),(1626,1139543211977179324),(1627,9335065929974743187652),(1628,1148557009039925461),(1629,65289853509024612403519621),(1630,37480611392548597034950684),(1632,2576128490155799620174094440783916),(1633,38388006954232195318513696),(1634,38388006954232195318456352),(1635,42540427871885943911050497455595651096),(1636,1013429776953188487),(1637,77380661434355418943291554),(1638,756658066396815385),(1639,14020088513049064284205),(1640,1017926228882333860),(1641,119311306506264),(1642,16108085391),(1643,9445872500154369015981),(1644,34155733486834876428845064),(1645,1932061834005872648),(1646,968389381894627423),(1647,10330613552982870097937),(1648,118211795820692),(1649,8191286718314249896081),(1650,1153061699789250623),(1651,572024226576769071),(1652,1612349144637562887),(1653,1720497661725851761),(1654,8301967182756507205777),(1655,12544348973408069525524),(1656,10330307299411780313096),(1657,990909030104375444),(1658,1139548160853287132),(1660,9335065932723455115348),(1661,1612349146315546697),(1662,1117002668414541833),(1663,1860047125082218503),(1664,999919528229519510),(1665,89471283784231328468238340),(1666,1148557009912447198),(1667,1657386790648406055),(1668,9408979025202901401774),(1669,7464233777429770583498205906436162),(1670,1720444884026613847),(1671,8302034716959037333646),(1672,1013429776952729733),(1673,1139547059999383758),(1674,65894242622850078675615876),(1675,1022438075987951764),(1676,11437553313092724973609),(1677,1121515609998917656),(1678,2150145887743171664255145149112326),(1679,1612342547567656967),(1680,13577312605487772540976),(1681,24181209932196912868524040),(1682,262470492037476332790507159556),(1683,15238406781245405315094),(1684,15976740414955406540822),(1685,77380587570810235804811452),(1686,116551789518869),(1687,1335320),(1688,67103352950438944727810182),(1689,105565801316527),(1690,119687567288493311217205314),(1691,77078245444448234050519202),(1692,8744770122914773704864),(1693,9408843893572164288564),(1694,990909029500002452),(1695,990909029500002437),(1696,66498890031625530464845957),(1697,11437373172956055117849),(1698,9445881522749135642837),(1699,77077323003654061233012889),(1700,13209409119246548131913),(1701,1396149973036736553),(1702,5192920848324896149784143857287328),(1703,14905446626656480772125),(1704,1387141674538803220),(1705,10330559516384411435016),(1706,1477231810236194886),(1707,68010121088617062100770900),(1708,136342998818837),(1709,9335047913926496256052),(1710,2576128492272046993798198600974340),(1711,196820836663334),(1712,1121502421362065448),(1713,623989487689483388551901577412),(1714,1265571974269681686),(1715,990909030104375449),(1716,279803768724151286813908172808),(1717,11364311342172256772116),(1718,14647106643980540108804),(1719,196819158556719),(1720,1531274456545263635),(1721,10920981420936351916049),(1722,10330361342607443001351),(1723,1657456611449118793),(1724,122112428487778905861718020),(1725,262463237855265752723526688774),(1726,1121519465470361654),(1727,421971238626495623837783361260723659489286),(1728,1139534963693428900),(1729,990912329042010308),(1730,119688268305299409180672066),(1731,139104395755683),(1732,9445872513349314060476),(1733,11363433064927097757716),(1734,1612349144436236329),(1735,11437229052819774234662),(1736,981897982156111924),(1737,17614218290707897049534109230584750124),(1738,51177427936563469212387985891740778502),(1739,1135026966690889852),(1740,106113677393948),(1741,98966247743509),(1742,981897982156013608),(1743,9445881522746383933602),(1744,114859316620739711664037924),(1745,8264952076524132671509),(1746,77380661294707545201705110),(1747,1008875042450939989),(1748,1143983581094977621),(1749,1265544484331364372),(1750,18135916674775919785852948),(1751,119860593524764),(1752,626469296850763880140341936280),(1753,1657386790648414255),(1755,15089819494548301324294),(1756,963817602814255125),(1757,8006855286032268574852),(1758,136349643087893),(1759,77380587498748243787415740),(1760,4686036006802752520230),(1761,1544804498760515622),(1762,391851654179528729),(1763,136349710737540),(1764,1117016417277452433),(1765,1661888741478285334),(1766,37480611401557445557133340),(1767,391853303446970393),(1768,36391186522030295863961056291794813060),(1769,140204377366732),(1770,1062184593451192374615928389652),(1771,77379554481078466382405785),(1772,136347831214165),(1773,77379554490089514330611913),(1774,136345952165973),(1775,1139547060066328702),(1776,12617964804669790674969),(1777,4169401057656271274006),(1778,309514329408786528776199782420),(1779,1612350795582726191),(1780,9445872497405053116577),(1781,1148555360644636767),(1782,14093884496541143916583),(1783,810731505945059460),(1784,77379554490089514330595529),(1785,1148554259522642124),(1786,9335065932723052249140),(1787,10330505457795518857223),(1788,77078245453455433774923926),(1789,1540278906215882774),(1790,1116961432769323061),(1791,123314344747334449559576642),(1792,1657439573716639854),(1793,2535563671855448907461402672087084),(1794,136347830951989),(1795,4649056922774018555943),(1796,421971072473048145111643598972307040837654),(1797,12987016787980898795549),(1798,12987016787981905371153),(1799,12986944719391476154397),(1800,77380144799410672119685280),(1801,62871669742819887916654734),(1802,7379517332449589927959),(1803,115464148474447246850965550),(1804,10367453008382134755353),(1805,38085775481295445602770983),(1806,7674777876553801015432),(1807,1080925489729904665),(1808,77380587498748243787456700),(1809,1139547060267884750),(1810,15237582624165481340969),(1811,123615875086324775648419849),(1812,172882219891435472147105185094641662697513),(1813,136355549347913),(1814,129756533653668),(1815,1153061709319733421),(1816,8276094662233603991441753449431069),(1817,1720444884227940439),(1818,1148557009174118593),(1819,99143871076905710380458054),(1820,15089733919008555704326),(1821,65894242622850079749456006),(1822,1004372543475998793),(1823,9445746397716005126289),(1824,1540282755445891079),(1825,1062973771169046661),(1826,1855523183349235720),(1827,876598),(1828,1013431976379195590),(1830,8117549295912521187534),(1831,102770058275970783923052564),(1832,8620331124837915797663199229739074),(1833,10330559516384881221654),(1834,279796513287508077533527703569),(1835,114912388505734),(1836,1646755)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2614025,get4 s2614025 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2614025 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7e62b683390c95 0x395c0ffc19513d1 0x24ac6024205891e 0x362c140c2d10202) (w 0x352c14f8af7129e 0x1c6c37886ab140e 0x136c234875d0ea6 0x112c0fc89fb002e)) (q (w 0x72c29a82050c12 0x1dc439882710c2e 0x2b04160877d0f4a 0x20f401c82b90002) (w 0x27442486891096 0x242c887331a5e 0x69c4228013001e 0x253c3298280802f))) (q (q (w 0x281c6a5829f15ee 0x1d4c38d86f10d56 0x34bc425883d0eba 0x203a140c2710396) (w 0x112c4fd8281160a 0x21542c88733040a 0x128c00b85930e62 0x394157877d04e2)) (q (w 0x212434482b90f4a 0x34bc0d38845013a 0x14d400780090026 0x1df200bc09d1092) (w 0x5c4238dcf055e 0x1ccc69785930e62 0x4c00780090b22 0x2761ef856c802f)))) (q (q (q (w 0x1d220d3c62b1929 0x3c0048013002e 0xa0627f856c802f 0x4c004801711bd) (w 0x65464f4017801e 0x14cc10244678cf2 0x128c24742058cf2 0x129408d8a048c87)) (q (w 0x1e9e271863a8ee3 0xedc1de85930f69 0x125a407c0170786 0x164c398483b92fe) (w 0x211627a8946907b 0x11fc1a983511075 0xd4c1a884929077 0x21266dd811b002e))) (q (q (w 0x35606a80e30b81 0x237a071c49d08f1 0xf0c1de8b730572 0x2dca425c017076e) (w 0xf0c1db83bd0572 0x38943984855802e 0xef43da85170b26 0x1df400b83b70786)) (q (w 0xa7c0e5883c90af 0x255442b849701fe 0xef43da835306a2 0x9c400b83b70786) (w 0x20f642587a50efa 0x1c5c38d878713dd 0x127454d874690af 0x41408084931afe))))) (q (q (q (q (w 0xd14395829f01fe 0x1bc6a9434584e2 0x12743998747128f 0x125c60680ff094e) (w 0x215a4bfc35306a2 0x72c1a2897f0a2e 0x1b04382880f0e62 0xd443be8307107a)) (q (w 0x1e94424879306a6 0xf0c1de87b51096 0x1ed41578017076e 0xf0c1db83bd16e6) (w 0xc746d74345802e 0x203e1578b72863b 0x5c1db83c3077a 0xd4429a8642907b))) (q (q (w 0x1cc2424c01706a6 0x1f2c38d85931236 0xd4424980ff1862 0x20f43be834506a6) (w 0xedc18e484b802e 0x1d1c00b83bd0786 0x212c255849d0f26 0xef4424879d068a)) (q (w 0xc7600b83c3076e 0x4ec228805f14a5 0x271c364846908de 0x256c38987190a9e) (w 0x1e92425c0e512ea 0x1ccc3a3884b10aa 0x3fc253849d0f26 0x148424b8c0d1076)))) (q (q (q (w 0x1e7418e85170a36 0x1cac41e877d1092 0xf0c1de835306a2 0xc761a28017076e) (w 0x237a1a2c49908e9 0x185c247431d863a 0x5c1a983510a8e 0x317218ec31d0e9e)) (q (w 0x14cc321472b8a8e 0xc7618e88de8e67 0xf0c15d859111bd 0xaee00b83b7077a) (w 0x21543d28af11b5d 0xc745db80010e9a 0x5c1e183b7077a 0x3e416187488f4b))) (q (q (w 0x1d1c257885508f2 0x5c1a783530f4a 0x2edc3c8874e9077 0xef441d879d063a) (w 0xaec00b83c3076e 0x20f625b8d628e9f 0x1e4c6e2880f0ef9 0xd3c3188379107a)) (q (w 0xc745db883b06a6 0x1d1c2c987310576 0xf0c1de83b70f4a 0xabc3a442bb802e) (w 0xc8c684820103ae 0xaec3a686250c26 0xd542f288550e9e 0x33ea0ebc01706a6)))))) (q (q (q (q (q (w 0x75c46f42bb8b8a 0x14e40c780a483af 0xc762988c8e814b 0x26d2191c52b191d) (w 0x17ec243434f8332 0x1a2c22288d486ab 0xf0e0798478876f 0x68e22681a3129d)) (q (w 0x2bba243c95d0c79 0x1a9c14685fd0c06 0x27d44ae8da0851b 0x1a9e2fc863a8c27) (w 0x2242398c2eb13f1 0x17c0e94747857a 0x6dc44841d380ca 0x371415488aa8e9b))) (q (q (w 0x23e424e891706f2 0x1d3e40588750966 0x108c3bec4ef0ab9 0x1e960378be48f27) (w 0x203e48b84570af9 0x22ac43a8dcf1659 0x202c149880f0552 0x242444887470e9e)) (q (w 0x1d3e2c589368e8f 0x1d1e49d874d0e8d 0x15f422b8dcf122d 0x7923a6c875095e) (w 0x1d3406781cb0342 0x21d403781ab04e2 0x1d3615788c28343 0x2cb40d0880f9156)))) (q (q (q (w 0x72c56541a19016 0x3740c08aa69077 0x109c03784db105a 0x2a4c47c858b126e) (w 0x684491880b10ea 0x23843a2483d9276 0x11d40678357109a 0x1bc0d5845717b2)) (q (w 0x1aa613886a89093 0x9c4424891714e2 0x684491883d0356 0x203c40588751276) (w 0x164447c874f1276 0x102c05941a19276 0x373c5a240b38176 0x127447c89171186))) (q (q (w 0x24ec40581a10966 0xb0c46141a190ea 0x72c1bc8c588e9f 0x24ec3a781a0907b) (w 0x1d3e1aa86368343 0x1ece28e841b0f65 0x17c0e886ad0279 0x6862c981a09093)) (q (w 0x1d1a071c45701c5 0x68649d89090342 0xaaa3a3c8e50929 0x15b42b884ff0a0a) (w 0x103c20984949097 0x23560378bc890ab 0xa3a470c5051c21 0x2fb2472c0dd05d6))))) (q (q (q (q (w 0xb940e1491b88b6 0xbb42d6863c92b7 0x1eac38e8dee92eb 0x14ac645497f88ae) (w 0x10d43438568936b 0x27e629f8c2293df 0x27ee0c0806f145d 0x1a421b3c3670785)) (q (w 0x30402e806f07ae 0x238c09f816d08de 0x1b2436b8a010272 0xe1400543c381be) (w 0xf7c6c84a05976a 0x2a460628ce094e3 0x3642549c3691919 0x69a54dc43f086e))) (q (q (w 0x101424a41a7877e 0x14c42eb85690286 0x364428584749563 0x2f744ca853d1846) (w 0x115c24e888f0cd2 0x2b2e0b088789583 0x2b0644788351582 0x135443f899315a9)) (q (w 0x265442c8d911b9e 0x5842c987ef17ba 0x262c2dd88790fba 0x220c2308651106a) (w 0x135644786691582 0x13546ad8acb1329 0x13564478669106a 0x19a46ad83291329)))) (q (q (q (w 0x2f744ca8d3a9327 0x262c71785bb0642 0x20d426a88771326 0x135644786690ca2) (w 0x225a41ac6691475 0xca441a487780de 0x17d45b08878906b 0x1fba26ac88f09aa)) (q (w 0x15c24c5c8790586 0x25ba4c9c3310812 0x25be0e58dc310ae 0x22442c587911115) (w 0x222a51dcb2b09aa 0x366c276858b1ad2 0x2164595806f025a 0x2b0640981810b26))) (q (q (w 0x123c07f837313ed 0x2b2e22b849d1082 0x145c3d28819145d 0x1bc44584271596) (w 0x216424e84571656 0x206651d88830b26 0x206251dc00501f1 0x60456088810b16)) (q (w 0x2a1a40cc98b1026 0x31c24c5c71b0f0a 0xce443c4a87852e 0x222c20185170ada) (w 0x12bc283858b1b12 0x135444888830bea 0x2214447867d1656 0x25fc63e44d59032))))))) (q (q (q (q (q (q (w 0x17d60b784571952 0x2a1c6fa853518a9 0x128c4478593106e 0x206444287dd09aa) (w 0x366c0bf8e5492ff 0x25fc19b87d31026 0x222c41b81cb150e 0x1fbc59588590b16)) (q (w 0x128c2c985f51102 0x22143ee867d09aa 0x135643c888f1032 0x17c43d086f10b31) (w 0xc8c1c686428b33 0xcdc2b88a9b08ba 0x166412a87d30336 0x1fbc03786890726))) (q (q (w 0x66c3e945998fba 0x17d620c842b0ae2 0x216441b87f70b31 0x222c34485f50582) (w 0x31542028a708b33 0x18ac32183310ae2 0x14cc332865f12ce 0x14d42cc45f58d12)) (q (w 0x1794251859110fe 0x326460487328b33 0x14cc25187338c12 0x32544c986628fa7) (w 0x128c34485910fa6 0x128c2fa858b0a66 0x16662cc8b168beb 0x164443f8dcf106d)))) (q (q (q (w 0x220c3ee87ef10b2 0x166644885930b32 0x186c3b9897d1605 0x1d0c2c447d389aa) (w 0x2c3a40cca7f0fbb 0x373c595487f8a3e 0x1fbc1608859111a 0x25fe44688370586)) (q (w 0x264e3de8d290f61 0x1a42538ca7314c5 0x2afc6308a6309d2 0x1b2c4e7877b11c6) (w 0x1ef43db87bb08a2 0x604279863714be 0x2dfc539835c94bf 0x1a7c20f873510c2))) (q (q (w 0x29ce22881810696 0x2afc08281c90d59 0x107c29441c98c06 0x12345bf8bdf0a53) (w 0x13cc22781c914e6 0x129c5324a738302 0x3fc4e384910eea 0x16ac5398de508d2)) (q (w 0x198c304861914be 0x221c43d831f0a8e 0x13cc23f86730ca2 0x6041608859106e) (w 0x1fbc6cd84d51026 0x22342fa88850586 0x29965318b2a94bf 0x29924ddc0ff1375))))) (q (q (q (q (w 0xe9460d4a6597fe 0x32bc603862b1926 0x18c464480e31766 0x38e22b849d09aa) (w 0x26ec07180cf14c9 0x194452f8881093a 0x1354279847f0ce6 0x204c16187ef0302)) (q (w 0x2c5c44685f5110a 0x25fc44140e3911a 0x109c59540e381c6 0x162c44587d30aa6) (w 0xe9644680e31122 0x27e22fac3731b19 0x2b6c26a47d38a8a 0x1f2c4c587c48fdf))) (q (q (w 0x94c2f548138cae 0x10943dc8cc10f36 0xc2445d89850c6e 0x222c3fb8813060e) (w 0x146c29081cb0b16 0x20dc42c87ef074a 0x186c443887b0582 0x223426a80e31122)) (q (w 0x135612985f2874b 0xe9444280e30b31 0x2aac4bc40e3911a 0x2d244c643a593e6) (w 0x2ffc2ae459984be 0x301c649838c8fdf 0x20de15584948fef 0x2166032805f0d2d)))) (q (q (q (w 0x5ca288c3df0a21 0xddc529487b8136 0x259c4a8488186fa 0x123a441c409080a) (w 0x210a442c49d08ae 0x300a443c3bf0a56 0x1a0c2cc488b808e 0x64404f8e128b33)) (q (w 0x19bc6cf488d84ba 0x25e608d8a1c9123 0x17fc24783730b05 0x14cc5a5497f8896) (w 0x20e0418c269317 0x154a4c6c51b1981 0x25a4ddc5210836 0x145c51749f38442))) (q (q (w 0x27e6249849106e6 0x324442080c506a1 0x55c0664a1d910a 0x55e34588e0819b) (w 0x1362006c00d1475 0x2e7201dc4750076 0x19ac5fc44d997ae 0x88c1228a30945f)) (q (w 0x2f6251dc6250cc6 0x115c24e8c57143a 0x19ae3358a3a94bf 0x15aa0c3c06d030d) (w 0x2962532c3e307da 0x1aac0748a239446 0x29ce3ba89c70efe 0xdc2543ccd308ed)))))) (q (q (q (q (q (w 0x8e201bc03707d2 0x307210bc2d9042e 0x8e663e84930752 0x4ea024c04907e1) (w 0x36e43fe415b82b6 0xdac04883f085b3 0xdae0eb87508123 0x295a00bc017109d)) (q (w 0x142c326475188ba 0x295e0dc8cd0909f 0x2a6e3fd80010ff9 0x2b06432800110cd) (w 0x79a565c1b91b01 0x228a56aca37169e 0x1cc2451ca8301d2 0x9344824a83889a))) (q (q (w 0xfa41f18048849b 0xef21f4c3ed07de 0x367256bc0ef01e6 0xcda56dc4ff0a0a) (w 0x8ec0644aef8336 0x33c2064c1fb04de 0xe3424941fb81ba 0x17e464386668477)) (q (w 0x14143da426f8c32 0x361c00b4b0f89fe 0x2c9e3378b62962f 0x33e22eac6770ba9) (w 0x14d45e94b2b8a0e 0x33613f80cc965b 0x33b2501c4bb1405 0x14146f84b458326)))) (q (q (q (w 0x25ce33e89729697 0x351a5a7c67d1b11 0x18ac3b54b5f8332 0xc4618888da8ed7) (w 0x220a191c45d0645 0x1a0c05848838a86 0x236e2818b508163 0xb7220ac5490829)) (q (w 0x129455842dd8b36 0x228e17588a29563 0x2f825a8c0171b49 0xdd43d94b638d06) (w 0x7e634281f88f67 0x32720adc12d02b5 0x4144244b7381be 0x74e03781d29093))) (q (q (w 0x38aa102c20503b1 0x228c40a4b9d83b6 0x2ed6005836a9767 0x1f1409787630909) (w 0x147c2e28b0317ee 0x1d7e084875e825f 0xa723b1c2eb130d 0x2cc2169c2d305a2)) (q (w 0x261e34185b316ae 0x364a5e3c533191d 0x31446a1848507f6 0x1216084895512a6) (w 0x27629a809d13d1 0x3264247843b0719 0x2f2630483b50ad2 0x8d611882350b11))))) (q (q (q (q (w 0x297a140c52f0501 0x72c57b452f8a6a 0x15c23f2c58b0fca 0xf7c2b84bd39106) (w 0x2aac4a34be18ada 0x11344d9876e9557 0x26ce2c988728edf 0x204a5f2c2c31181)) (q (w 0x2fe60e58bed8b8a 0x20de0ff809d106d 0x3fc4da89910a6a 0x365a4c8c8c10a9a) (w 0x221c22b8c23124e 0x251c3f2890715de 0x1c5c38c86ed0d92 0x223c1388991053e))) (q (q (w 0x373c48a84a30572 0x23045f288090726 0x26cc0e5854d131e 0xabc46047e5964a) (w 0x1f963f288a9110f 0x223e22c84ff1885 0x24e2493c4a912f1 0x35b43b649798fca)) (q (w 0x78c12a80709323 0x2f94404407183ca 0x2c9443989391b9e 0x147c4b749b39272) (w 0x221c49c496f8212 0x198a443c9b31152 0x1a7a315c62b0a82 0x164c49c49b3835e)))) (q (q (q (w 0xfb405b4887910e 0x1a7c69a8e3087db 0x24e2076c0ed0d2e 0x25e449042bd857a) (w 0x113c2288a5292f3 0x241a4dac46f08d2 0x1afc0874aad955a 0x113c22883b31982)) (q (w 0x1bc11f410f8c06 0x4e4713813e847f 0xecc46b877c8d7f 0x1df6480851d0a32) (w 0x24062e481c70b09 0x1d6a1bac3751745 0x38c43c475b81fe 0x180c4e18b6481c7))) (q (q (w 0x28f243cc83d0c02 0x26b24e1c7750bf6 0x1dca4d6c51908a6 0x19e43b541d383a6) (w 0x28f62798c5a8ed7 0x156a01bc037044d 0x8bc2c442278836 0x116c6794ba38456)) (q (w 0x13562d684d497cb 0x7fa1d0c0650741 0x4146fb4c038942 0x18e410685ea9837) (w 0x17c410786fe841b 0x10441e0420f8bd2 0x1bfe0b08b768783 0x325a15bc2b701c5)))))))) (q (q (q (q (q (q (q (w 0xbcc0714b7781d2 0x14042848bb685e7 0xbee17d80e2984f 0xc76191831d0021) (w 0x290a542c5431509 0x271c1758a590bf6 0x30c6275855d0eea 0x31462c8858b11e5)) (q (w 0x69a62cc8871229 0x13ac2344c5b8a7a 0x67e072819e98e3 0x21fc14f8ba71c0d) (w 0x314c0848d4305d2 0x1c6c22684eb04e2 0x33bc3a9875d0d56 0x284c40d487f81ca))) (q (q (w 0x7ea5d3c2710c36 0x333a54ac763152a 0x2192642c6531422 0x21a4433885b10fe) (w 0x322e3b1881e990f 0xa7416982311979 0x31444994231853e 0xb4e28289e2853b)) (q (w 0xdaa153c2a701c5 0x300a091c1290246 0x319a4f1c68b0882 0x12b41694c038a56) (w 0xaf615e880885a7 0x125a535c4eb14d5 0xbc1de4c67940a 0x2ece5d9889a991b)))) (q (q (q (w 0x11ba649c05502f1 0x128c0b74a4b9496 0x1f944904c978cfa 0x327e0bf8b12993b) (w 0x22aa244ca690911 0x29a628b851f18ba 0x32be15982af0fe5 0x32f640e8001103d)) (q (w 0x27da65fc6bf0ef9 0x27e407f87a51802 0x2b8a3d2c42700de 0x138c24249f9832e) (w 0xe9436081ad09ea 0xa5c3b089470d52 0x4240008887089a 0x3c414a43a581ca))) (q (q (w 0x127423a448584fa 0x386c14444e388ae 0x1c643868d43053e 0x24ba27ac2710212) (w 0x162c48846a995ce 0x1d84174895a925f 0x46c5c1495b852e 0x2e0e07f8c7c95c7)) (q (w 0x38ea600c6691475 0x333e21d842f1992 0x25a668c00b1a29 0x25e05c80b50432) (w 0x221205cc0111769 0x5405c42198a2e 0x1d2c2e588948173 0x44668489597ae))))) (q (q (q (q (w 0x14642708c4a976b 0x33462e588ba9897 0x22221e1c3c313b1 0x1d8455f8b971b6e) (w 0x129c4334889852e 0x134405c44a790c6 0x18943348b690c96 0x1c64364813a93b3)) (q (w 0x140c28580b8957f 0xa7c4ab894699db 0x1d8437b81c311a6 0x56a0e1c271052e) (w 0x65404e415b9576 0x2aee21d80b892af 0x68e43281a310cd 0x38325ffcbff16fd))) (q (q (w 0x314a362ccdf0d8a 0x1d8a66fc6391422 0x208217bc0dd05ee 0xbac66f48218ec6) (w 0x1ccc3324cdf81ba 0x14cc25186710cc6 0xed42048b1c8e67 0x2c760d38c950cbe)) (q (w 0x4d2677c4ff1b05 0x4842484cf19b56 0x16ac660445f88be 0x484092874899ef) (w 0x113409785e68e93 0x219a097c61b09d6 0x179e28b85350806 0x29b4396812b16a1)))) (q (q (q (w 0xffc11e82630bbe 0x1400380a1082e 0x140c01d84768257 0x1a6c221403b8c4e) (w 0x37540e7835b0e1a 0xb941748ab70ede 0x68c226888701ca 0x21ac42f88651582)) (q (w 0x219c1bc810904e2 0x8f615c80e28347 0x98e07182711425 0x21cc3e88aa51529) (w 0x2b6c28384371022 0x21d2221c56d0ae2 0x12bc221853b0bce 0x216c07181a304e2))) (q (q (w 0x11fc15789cd0572 0x654344858b10de 0x128c42588848347 0x112c577815a8887) (w 0x12542478d9d01fe 0x128c4e680e51616 0x56e15c80e30d12 0x56c15583231cad)) (q (w 0x15b426d844310ca 0x128c0ff853512ae 0x1a241c981a310ce 0x69a0adcaaf032a) (w 0x4bc43241a38a5a 0x218c25c84a70966 0x12e63508930825f 0xbbc1be80e51369)))))) (q (q (q (q (q (w 0x95c0c081f31746 0x18ec6908b7f1c1a 0x25743c2879b0ef6 0x1f143e387c9138e) (w 0x16b430d85c50f86 0x13ac25c8521130a 0x33046b041f3884e 0x1c0c39081f312ca)) (q (w 0x12e4290851b17aa 0x13ac4c285ad0b56 0x127425588650fda 0x4bc3c8842710ce) (w 0x56c434886b10be 0x30ca097c58b10de 0x1bec1788b890302 0x7ce32b82d10e42))) (q (q (w 0x7d43ac8b890e3d 0x1bcc1ac886108de 0xb44072842703e6 0xb9c40841f38cae) (w 0x173c435885f03e6 0x56c4348b030a36 0x7ce2c5886f0b8a 0x20440c08a7314c5)) (q (w 0x21bc0ad886903e6 0x4bc11e81f38b16 0x12ac3f6849d10ca 0x56c434879110ce) (w 0x7d2177c58b10de 0x15741088d070302 0x1dd414582890b0a 0x271c3558a070f36)))) (q (q (q (w 0x11a43ae87530eb2 0x188c15c80e301ca 0xbbc2fe85f90bf6 0x109c09785c510d6) (w 0x12ac3f6849d10ca 0x56c434879110ce 0x219454c858b10de 0x21a43c88867093a)) (q (w 0x7d62c5886f02b6 0x1dec54c8ccd0ab9 0x21943f681f50f92 0x109c433849d0956) (w 0x21bc0ad88690f22 0x443241f58b16 0x7d443184a70966 0x1f02097c12f10e6))) (q (q (w 0x145c2e18ced162a 0x6046208661132a 0x20c4312881102c2 0x1fb409788750ce6) (w 0x12cc4318427096e 0x162c437815b10d2 0xbbe2d58e3683eb 0x17a42f985c904ad)) (q (w 0x1a4c380872f05de 0x1e6c4ba8cb310b2 0x17c4ae89531452 0x1ddc3bc806b00ca) (w 0x157466c87750ee6 0xde421384f30302 0x219c0fa88731022 0x12dc24e88630fda))))) (q (q (q (q (w 0x21bc42f88650966 0x17e0ad88690b16 0xabc15c8c8701c5 0x11840ad82c30fda) (w 0x17c000887308fe 0x95e5b0887283eb 0x219c0978b6110e9 0x1b8c0d842ef83ea)) (q (w 0x123408086ab0b82 0x2dfc4248bff0efe 0x13ac13880e5084e 0x1cac31688ce85e3) (w 0x5f40c283430fa2 0x67c18f82e105e2 0x216c07182ef10e6 0x12ac3f682af0572))) (q (q (w 0x17c0fa8867094e 0x217c09788750ce6 0x21a42c5886f1062 0x3334434405f82b6) (w 0x2aba097c9cd02b6 0xbbe52181f5884e 0x2aba253c77b09d1 0xae442d80e305e2)) (q (w 0x217c09782af139a 0x162c437815b10d2 0x219c28b875e85e3 0x38a259c72b18ba) (w 0x21a2296c2b90eae 0x17ec30c815b0966 0xbbc157885b139a 0x21bc0ad88690a5a)))) (q (q (q (w 0xe0469242ef8b16 0x2f6443381091bc6 0xa2401280cf01a6 0x9c4435885f050e) (w 0x4fc2d18862804b 0x1d2c06785911b5a 0x1dec22583f508ee 0x1c3450387a30d92)) (q (w 0x21ac42f80250e0a 0x379c35444b384e2 0x1dfc3c587bd07ea 0x73c6c787808a5b) (w 0x147452f88668b47 0x27c420f87c10a2e 0xcfc296871b0b46 0x12cc31a82e905ca))) (q (q (w 0x136c418886b10be 0x219a259c4ef09be 0x254c296ca5f1bc2 0x17a43e087950a2e) (w 0x18d417482e5067e 0x137c26d883110be 0x14b22d1c42709de 0x254c3bd855b0a2e)) (q (w 0x168c01287050e1a 0x17fc2c88863084e 0x13bc26f84db1062 0x145c0fa855a8a5b) (w 0x27c410483131882 0x281c3bd8de707ea 0x18cc01287050e1a 0x14b425986190c3e))))))) (q (q (q (q (q (q (w 0xbbc26d84df09de 0x21a4418886b10be 0x27342c5886f02b6 0xae407182af10b6) (w 0x333402f82f110ca 0x960ad8869139a 0x98a0fac7d314bd 0x210c3f681d71306)) (q (w 0x2f3c08d812110b6 0x115c52f8c8f024e 0x2fdc28b8ad91082 0x18c4418881109e6) (w 0x21d430d85c510d2 0x21bc0ad8025025e 0x17c17888650b16 0x138a097c257004b))) (q (q (w 0x1fba0ebcced1846 0x136c408818101ba 0x31f42a280ff14be 0x20c422b88db03ae) (w 0x1644431886f084e 0x56c434850d0413 0x19fc15c80e30b16 0x21cc16187ed00be)) (q (w 0x294a12bc3b5004a 0x11ac11884dd0202 0x2a044a789b514b2 0x26e438a8ce912fe) (w 0x39413889cf0f0a 0x191c30c81f28463 0x1f142f485a91532 0x151412b82310f32)))) (q (q (q (w 0x218c213886b07e6 0x171410488650b22 0x4bc43a82af10b6 0x38c16187ed10de) (w 0x94439867f0572 0x162c0ad886900be 0x154c28d8d0a83e7 0x109c3bb87991376)) (q (w 0x17fc61789b48463 0x1e142348ce904af 0xf2454c8231139e 0x1644431886b10be) (w 0x1714104886501ca 0x4bc43a82af10b6 0x162c0ad886910de 0x17c33f82b901c6))) (q (q (w 0x9443982c30fda 0x4bc0f98d9c825f 0x117429f8c78825f 0x17c2c8812f077e) (w 0x20441708706825f 0x21a44cb81f3939a 0x38c157885b02b6 0x21cc09788670572)) (q (w 0x7cc6df4209804a 0x21d43c8886306c2 0x33b446d8d9d0412 0x56c434858b10de) (w 0xae407182af10b6 0x2b04433805f0cfe 0x17e0128873025e 0x7ce4378791155d))))) (q (q (q (q (w 0x7ca104c5fb17ed 0x219c0ad88690b16 0x6044ac41f3825e 0x2044182810901ba) (w 0x7cc43a8995139a 0x38c097886700be 0x19fc15782b910b6 0x56c434802510e6)) (q (w 0x25442078a30804b 0xdbc576405f8a86 0x56e2a48ce2825f 0x2b8a0f9c02510e1) (w 0x26c2118c3850952 0xdcc71b4263870a 0xbbe0728bd08573 0x2172178c54716a9))) (q (q (w 0x137c4d64025804a 0x34d400d869686c3 0x253450781070206 0x1dd436b8139027e) (w 0x3743518adf0d86 0xaa407143f589e6 0x10942d58a5a8553 0xefc29e87f688bb)) (q (w 0x9f613e80e288d7 0x2e2259c3290c55 0x1a0c2dc44dd9902 0x14b65018b2a89bf) (w 0x220a2d1c43f1aad 0x29ea2dccb5f0cf2 0x5b22efc75d0f7a 0x179e27b85df0db2)))) (q (q (q (w 0x38a17cc2f901c5 0xa5407140f581ea 0x3e614180f8852b 0x38a078c0f101c5) (w 0x3dc07142918522 0xa4e14980e281ef 0xc0a15ac2b501c5 0xa0c18043038506)) (q (w 0x9ee13d80e28603 0x38a0dbc1b701c5 0x6f407141b98372 0xb3e14182ce837b) (w 0xb1a165c2830595 0xa0c16442c78506 0x6fe14181be8593 0x38a065c2830195))) (q (q (w 0xa0c5a645fd966e 0x18d63c780e28c67 0x38a17fc2ff01c5 0x30e407146579356) (w 0x100620080e28d43 0x38a36bc98301c5 0xa0c07e470197d2 0x1c561418d3281fb)) (q (w 0x38a38fc2831b45 0x2fec0714117822e 0x1cae1418db08e43 0x32a210ec2830439) (w 0x390c071472d8506 0x1d661418dee8eaf 0x38a25fc283097d 0xa0c022475f9236)))))) (q (q (q (q (q (w 0xfa614183e8808b 0x1223b7ca5701c5 0xa0c00640498506 0xa0e56580e2801b) (w 0x38a15ec2bd01c5 0x129423540e3890a 0x1e061388c6e890b 0xa523c7c1051ae9)) (q (w 0xb6c05b821f04fa 0x284687832f0636 0x6b414740b7968a 0xb6e03581fa84fb) (w 0x266412a859310cd 0x106421f85c50fbe 0x26dc2b98517122e 0x12bc344850518aa))) (q (q (w 0x8f44a7889c865f 0x2c4428583028f33 0x253c47d862b08ea 0x1e2c0fb82010d56) (w 0x170c20985850bc2 0x15d433183bb05c2 0x2d5c1a186170c1a 0x2bdc0d5824b0afe)) (q (w 0x8f418f85e511aa 0x164c433889d0396 0x23ea181c9170ce6 0x26241708ced129e) (w 0xc0a209c9dd132a 0x244447585850b8a 0x15fc2c585910aea 0xb04433889d0396)))) (q (q (q (w 0x1c2c3768705140e 0x244453888ea8607 0x242c26d858b0b22 0xb844a788fb0a0e) (w 0x23ec283890b0302 0xb6440f82e1129e 0x219c11e889d025a 0x2a8442647d18582)) (q (w 0x344409547ed8302 0x5fc0ec87df0a72 0xdc443e800502fa 0x309c283850111f6) (w 0x162c48887ed1216 0x4b4423839300de 0xd5c26d82c110ce 0x3422095c67f1946))) (q (q (w 0x35fc60289170452 0xa7c3c783050202 0x1d7438d86cb149e 0x9c4466890d08de) (w 0x16920ecc1af0396 0x8a6138829f1a32 0x7621b8c5ff0b09 0x23ec3cc8a8105c6)) (q (w 0x4ac475858d06ca 0x207c6c584db06ae 0x8f444e812d05b2 0x4ae3e882c110ce) (w 0x1a5c09a815f0185 0x2bdc674876d11a6 0x17fc2c888eb00de 0x261c48885c50b0a))))) (q (q (q (q (w 0x233448681ab035e 0x219c44e81cb04e2 0x1c4c11e82e30582 0x1b2438b87870dda) (w 0x2274138828b0e32 0x276433140c3847a 0x18940b089951662 0x57e33f8847122e)) (q (w 0x219c11e89e71139 0x30c11441d98582 0x72c466890d05c6 0x8f444e815f1b16) (w 0x30e0ec82c110ce 0xb643e8812b0512 0x8f4138812d103e 0xdc4234412b913a))) (q (q (w 0xdc66dc823c83b3 0x193a2d2c84d1215 0x11bc47d45798af2 0x4ac33f85788f33) (w 0x27d430a871313ea 0x8f413883710e26 0xf9c05c47d1913a 0x262431281ef0c56)) (q (w 0x18c11441ef922e 0x78e0f181e504a6 0x35fc147870b0dda 0xb845a481ef060e) (w 0x19fc4668847121a 0x4140808a4f060a 0x24440e587d1053e 0x8f413883710b16)))) (q (q (q (w 0x15e41608867113a 0xd943cc41ef8cfe 0x1bb450088d511d6 0xdc4095870b0e1a) (w 0xb04433889d06ae 0x35fa095c1ef09b6 0x26545db4371860e 0x4ac1b889170c56)) (q (w 0x40408281ef07ca 0x1f44527829f060a 0x8f413888cd121a 0xb04433889d0396) (w 0xc0c209412b8cfe 0x57400384bf0b76 0xbd40fe824702e2 0x2edc5b483391692))) (q (q (w 0x3fc4ca8ac50c56 0x9c4423829f063e 0x219c44e81cb047a 0x245c095867f0582) (w 0x57c16c861482e3 0x4b40b8871313ea 0x57e44e823d04e2 0xa24061c2e10185)) (q (w 0x1c4c4fa881f05b2 0x227411e8271025a 0x30c14741718256 0x4ac096881f05b2) (w 0x57c52783071afe 0x414466890d0202 0x8f41388171053e 0x227416088670396))))))))) (q (q (q (q (q (q (q (q (w 0x23540f18c508187 0x35fc061870b0dda 0xa7c1838101020a 0x24340af8171149e) (w 0x72c11e8271119a 0x30e1608867113a 0x2354095c59111d5 0xb04433870b0dda)) (q (w 0x1bc095415f913a 0x13dc275818882e3 0x16920c4c13f0c76 0xf2447d835f065e) (w 0x78c072818883c7 0x1b243a082d105aa 0x234c349872f0dba 0x6440ad8bb70256))) (q (q (w 0x5c40f382550fbe 0x1c2c37686ab0f7a 0x19cc182862b01fe 0x23345278371122e) (w 0x4140af81af121a 0x1c144aa829f0202 0xb0443381cb04e2 0x30c48a870d113a)) (q (w 0x5c40f3876d047a 0x6bc469870b0dda 0x72c138829f02be 0xb04433870512aa) (w 0x2434466823d113a 0x30c48a8c8b125e 0x30e44e823d04e2 0x29da095cabf053d)))) (q (q (q (w 0xc1c114415b81c2 0x57e0d781ad149e 0x1c2c4aa86ed11aa 0x175c05c41718e0a) (w 0x237a0c4c6850fd2 0x22fa0f1c0771976 0x18242b886630662 0x223c00b8ca5199e)) (q (w 0x16442568a1b1be6 0x19e445f41ef85a6 0x2aea0f7c59103de 0x313c0d381fd885e) (w 0x24120d3c5330ae2 0x115c726422996f6 0x20e471642478932 0x3dc01e847905a3))) (q (q (w 0xb4e3af88df037a 0x24ea16ac88d05e5 0x147c0a042d9863e 0xcbe5d288f48607) (w 0x8a626d84eb0451 0x171c2c183fb0aa5 0x18f42fc8c4d083e 0x23d446e82290c76)) (q (w 0x1dec3de829f039e 0x1c343558955140e 0x8a61388c530e0a 0xd7e4898ce111e9) (w 0x1ef450c85471275 0x244c13887630d56 0xf9e712877286e3 0xe241d6804b186d))))) (q (q (q (q (w 0xdc407886d711be 0x126c4ed83df1272 0x2dbc239891311ea 0x20a41af83719226) (w 0x13441ef87b486bf 0x115c24d8b6a8827 0x3cc25f857e88e7 0x12fe23a847d0c1a)) (q (w 0x123a2bcc0f315a5 0x2a4431745a59812 0x2dec28284ff002a 0xeb40278c8c8c2b) (w 0x14c422b83651436 0x5c05c81fd140a 0x2dec28284ff0942 0x241230ac58d0c2a))) (q (q (w 0x18045b2462f8b16 0x197c19a86668dbb 0x182c5108294866b 0x2cc42c6898707ca) (w 0x182e17d868313d6 0x2c8a341c001110d 0x14cc5e9470b85d6 0x27d44e38e4e8e5f)) (q (w 0x2d7c1ef834e8f33 0xf54087434f8a66 0x1ff2087c46908de 0x22d41eac0c30586) (w 0x1f7e1ea89128fa3 0x1c5c40987871abd 0x1fb63ef88b48fd3 0x1fbe488858b1225)))) (q (q (q (w 0x352a3fbc33f1abd 0xe3a3f4c1cb0fd2 0xc7c16446458c8a 0x15fc112803c8ffb) (w 0x34dc3fe403d8376 0x9541e742258cce 0x244c45387e31272 0x6844fc86679252)) (q (w 0x11841c7857f008a 0x183401e812d0fea 0x674038438f88ae 0xc1c373827916ea) (w 0x1fa418188570612 0x17140e582710a3e 0x244c453893b123e 0xa741c787a91252))) (q (q (w 0xdcc096839303e6 0x182422b82250032 0x2b5c1a8860d007a 0x103c2068411070e) (w 0x16442c683b5075a 0x30fc0418595096a 0x16441648e5906ca 0x164445f40718b2a)) (q (w 0x1c603882ad071f 0x6f43ab86450529 0xd4469e803d00e2 0x18441da838715ae) (w 0x12d42c683ad0c1a 0xd9461f8e590106 0x164415b88be80e3 0x5440c682c886a3)))))) (q (q (q (q (q (w 0x22fa164c4b508e2 0x16441648411855a 0xeb422b839100aa 0x396404184b506ca) (w 0x165461f807106a2 0x24ec15686668593 0x1fd40cc8949016a 0xab46b54645825a)) (q (w 0x18f43de86ab0f53 0xbac322891f09e6 0x21c445f88291272 0x33c2d485bb053a) (w 0xfa41648d3d0092 0x2ed41c8805306a2 0x16442c6837300e2 0xd941c98595075a))) (q (q (w 0x115c22c860d096a 0x12661f8e590106 0x17cc2e482530f5d 0x1ee4355879b0bd2) (w 0x4b43fa863d0f7a 0x17e45b240719252 0x9c4351854b0f06 0x104427982eb114e)) (q (w 0x1c42d4857f0356 0x20a449982eb09e6 0xfc4388939123e 0x3cc1a985910b1a) (w 0x10643068365019e 0x116472c8049199e 0x379c62642c9987e 0x1a8c2a587830bf2)))) (q (q (q (w 0x13cc17588a704e2 0xdfc2bf81ab055a 0x1c416488bf0b52 0x20a449982eb09e6) (w 0x16344388939123e 0x4b43fa83650b22 0x115c3f684190c1a 0xd4c01f8d3d019e)) (q (w 0x12466785111a7e 0x165472c8c3f08b2 0x180448087ac80e3 0xa3c14481ad035e) (w 0xd461278db28593 0xd4e17584f30d45 0x33b41f084bf109d 0xfa622c8609176a))) (q (q (w 0xd0225fc4bf0c99 0x17c21a0c8bf1b8e 0x152e2e2851f17d6 0xf42a582251275) (w 0x20a40c182550682 0x21c448f89330fc6 0x136c30684570fda 0xf630484bf08e2)) (q (w 0x20a40c182550a95 0x21c448f89330fc6 0x28c40d082258fda 0x15fc25f84db007a) (w 0x115c306860908c2 0xc1407588a6807b 0xc0c32d81c10396 0x3ae4be86110b8a))))) (q (q (q (q (w 0x3ac49d89c11461 0x1f8c12a85f30f2a 0x1fb4438891f1266 0x10cc203803d0b52) (w 0x16442c683e90812 0x12d41b280710c62 0x333c20c808308ae 0x30fc22c8e590092)) (q (w 0x269c49d403d8b2a 0x144426d8283044a 0x102421984070832 0xf7c2c88bb50862) (w 0x333c2ca803d0d42 0x183422c84570092 0x30fc1b28e590c12 0x33245b380b8807b))) (q (q (w 0x359c1b2888f0a0a 0xd9c61f836b00f2 0x3042024c4b5007a 0x1442038c3ad00a6) (w 0x12541d68ced09a2 0x12d408e838904c6 0x5240b9408380f2 0x14c05c84d109a6)) (q (w 0xdac50d840500aa 0xf7c25a8367187e 0x21ea029c03d1ace 0x134c6e388bf032e) (w 0xf7c22480b90826 0x2a41008a4481d7 0x18946e38059159e 0x102420582251276)))) (q (q (q (w 0xefc2198407179e 0x1064029859101d6 0x124041807909b6 0x12d41b38c3f06d6) (w 0x16541b2803d1ace 0x1dd4216825080a7 0x63403883530fc6 0x22fc03c84db019e)) (q (w 0x24cc4148ced1272 0xeb42c88387123e 0xdac03c804900a6 0xd9c1b285fd187e) (w 0xf46b384b51436 0x5fc265403d8b1a 0x147c5f3405385d6 0x116c22c8bb480b3))) (q (q (w 0x1e60848dac80e3 0x20a202ac05500ad 0x2904414405789e6 0x239441440838a3e) (w 0xc4c33040a98d56 0x92c1b983ce81d7 0xa9c34083ad114e 0x165404d807710e2)) (q (w 0xf41b280f911be 0x7f449488dd1266 0x24ec30a8913111e 0x5ce2c684ad118e) (w 0x5cc00283911a81 0x11d423e8b1908b6 0x1854256817d06ca 0x163448f888f03fa))))))) (q (q (q (q (q (q (w 0x1f8c45f8c3d1272 0xf4403882902fe 0x286c02282d082e7 0xb4c60880b504ce) (w 0xd94002808107fe 0x12b445f8c3d02fa 0x2842c6888f03fa 0x1f8c48f8173161e)) (q (w 0xf4403882902fe 0xdac5728ca4808b 0x284022809700ee 0x5cc2828b0f1492) (w 0x7f4414817f0fc6 0x163448f84ad111e 0x1160be803d100e 0x25e4a9897d13a9))) (q (q (w 0xf4403833d0089 0x147c16c8174808b 0x93c6a740b58a2e 0x6bc5d5828f02e7) (w 0x107c270869f0de6 0x2f9c2ab8e311c82 0x76c0458191016a 0x254c4fa892911ba)) (q (w 0x1b2c3bf8e0b0d82 0x37402d813f0d86 0x33540bd40b5900e 0x145c49d8e3502c2) (w 0x2242168a7500b2 0x1d6405e80c7016a 0x3964017800d01f2 0xd4c49c86cb0efe)))) (q (q (q (w 0x16c022813f0d86 0x1634499882901ba 0x2f9202cc03d100e 0x214706836b09b6) (w 0x201c0f9808900f6 0x1ee2c68933007a 0x145c28f86ff1275 0x116c67984db0aae)) (q (w 0x17ca042c0451cb2 0x954270851d0d7a 0x2262168e0d14ea 0x21404489810fc5) (w 0x237402c807b1b16 0x382c363879b13ea 0xd4c49c86cb0efe 0x16c022813f0d86))) (q (q (w 0x1634499882901ba 0x16645f803d100e 0x1ee05781671c19 0xb5412e809f07d9) (w 0x10a042c19105e6 0xa9c0d588a70392 0x33cc1d5808501c6 0x1c22d875f0116)) (q (w 0x22fc02c83651cb2 0x1b044a9803f03b6 0x201c24186c70dda 0x1ea003c045007a) (w 0x2043f1842d04aa 0x1b1c35b800706d6 0x382c076803f0906 0x11449488dd08c2))))) (q (q (q (q (w 0x1642c6893300b6 0x20a406d80d1019e 0x18d2003c03d100e 0x1dfc365813d0212) (w 0x201c02d8045000e 0x1e45f8059007a 0x8b413b82530df9 0x2aa414f8ab30766)) (q (w 0x312c08481cb1bc6 0x24a446e88a70212 0x1dfc70586c112aa 0x16c003813f0d96) (w 0x114414803d100e 0x164153858d1266 0x16540f94007917e 0x8e2003c8bf000e))) (q (q (w 0x338424d8457018a 0x229a021c0071226 0xdac5de804f06be 0x115c24d802f0086) (w 0x1c4898ce116f6 0xf4403858d0726 0x72c5d48134800f 0xa9c45f40438212)) (q (w 0x10c02cc8a7009f 0xdac03b87e304aa 0x33c01780f918fe 0x11401e88071266) (w 0x1854489858d00b6 0xb2203bc007123e 0x1aac3c280dd05d6 0x22fc3e587c5054e)))) (q (q (q (w 0x134152830512ca 0x24a446e803f0096 0x37417586a2807f 0x32c455182950f2e) (w 0x33da025c57f0b52 0x25d431b89651a1a 0xfc4ae897d114e 0x35cc1b586e90dce)) (q (w 0x95402581ab0062 0x21c40f185c50fc6 0xfcc30d85950752 0x24ec26d86110c1a) (w 0x311450d80b91272 0x1dc5498c1503de 0x201c46e893306ca 0x12b44148929007a))) (q (q (w 0x244c2c6888f03fa 0xc6003891f0c2a 0x16c0228cdb15bd 0x136c01e880701ba) (w 0x32dc49c82eb08ea 0xc43af882908b6 0x1c48f84ad06ca 0x382c06880ec800f)) (q (w 0x1b043b9896311c6 0x94c03180428063 0x1ca434e869516e2 0x9dc6b7830d0e46) (w 0xa8414f82790c02 0x72c0188955140e 0x1b5c078836a8063 0xc201fc58d19c2)))))) (q (q (q (q (q (w 0xb4a018c38112de 0xeb42838b0f070e 0xd942c6888f03fa 0x24ea021c4ad000e) (w 0x15ac33c819b0cce 0x185425688dd1696 0x1e1c36e829e8097 0x122c3b487650e36)) (q (w 0xdc44ef404d8a2e 0xfc5de8829114e 0x1714661403f8936 0x42401840778a3e) (w 0x21c449488dd114e 0x20a4018c04f100e 0xf42ca804508c2 0x16344998043123e))) (q (q (w 0x338422b803e809f 0x10c48f804f1226 0xfe01e88070726 0x11401e84610061) (w 0x24cc01f8b7b1226 0xc62ca88290b1a 0x12c08481cb0099 0x16ec45f82a7114e)) (q (w 0xe1c2bf887100e2 0xa4c2ca83730e02 0x31141d6844b0c1a 0x12b444781fd1886) (w 0x2dec4898031123e 0x24cc1b28e59007e 0x1c01e88070b1a 0xed400683908063)))) (q (q (q (w 0x10344ce856a807f 0x310c622803f00e2 0xeb430a8031007a 0x247c44781fd095a) (w 0xfe1b280070b1a 0x734021c1c71b29 0x1e0c3de85890d56 0x171430d86a30c76)) (q (w 0x2714453404b85d6 0x19e433283050632 0xbac45f804b1276 0x24e4206840f01ba) (w 0x136c2838b0f1052 0x16541b98871007e 0x18540fe83ad1226 0xd9448f84ad111e))) (q (q (w 0x201c46e858d1266 0xc40038929007a 0x1aac1378832807f 0x17445382c90632) (w 0x2e4c07f81350452 0x151c49488dd0726 0x32fc48988bf0f06 0x3741a987750d86)) (q (w 0x13643888dd1252 0x13e1d68c070a21 0x126c02783730099 0x23744388cbf1226) (w 0x1b0c26d854d1252 0x24e406e83530eea 0x13e22e83f4809b 0x24cc1b285950099))))) (q (q (q (q (w 0x11401e88070b1a 0x20a401f8031000e 0x1afc2418e38809b 0x24e4702804c80f7) (w 0x145c401404d8062 0x229c03b89311226 0x1ec4355897d18a6 0x3741758a190f7a)) (q (w 0x136c026893b1052 0xf4403858d1266 0x24e401f8031008a 0x20a4175804e809b) (w 0x24cc494880711ba 0x1ec3be404f9272 0x11402b804e80ef 0x244c01889390b1a))) (q (q (w 0xf401f804d16f6 0x13e02b8938809b 0x93c3bf86fd1c61 0x2eac36582e705c6) (w 0x18c0d788e30996 0x38449488dd10e2 0xfc4148595100e 0x163449980450062)) (q (w 0x377c45f407b807a 0xfc03d851f0a2e 0x1d643a3407b809a 0x2dec24d8d13070a) (w 0x6403d891319c2 0xc4003803d06ca 0x258409a407b809a 0x1a412a80ff0be2)))) (q (q (q (w 0x21c43f184950b8a 0x165420c8433080e 0x11cc1c2893b075a 0x2dec24d80cf1a26) (w 0x1634499836519c2 0x1c022803d100e 0x38d445f4007809a 0x103c244851f1276)) (q (w 0x5cc2f5406986e6 0x2cfc04785c302da 0xecc37986bd0d6a 0x1e6c3bf8d8b1c16) (w 0x1b1c36586d313ea 0x1b1409c87e30d86 0x24a446e859510e2 0x1a406e807b0c62))) (q (q (w 0x136c68988291896 0x13400389131bc6 0x201c0228031007e 0x1a62c68933007a) (w 0x147c040c3151c61 0x317c453834d1276 0x11449488dd01ba 0x201c03d804d0062)) (q (w 0xfc0038913007a 0x1dcc360858d1266 0x5a2042c829117e 0x1d2c2f784f107b6) (w 0x2e2c4a086d90f36 0x17ec16b877f0ef2 0x2c0c7188e1711ae 0x24ec28f85c51a1a)))))))) (q (q (q (q (q (q (w 0x229c39486cf069a 0x243c2e080030d2e 0x237408381030212 0x171404b40899252) (w 0x1c1c453408b8a3e 0x24ec4cb834d05c2 0x37404480690116 0xfc03d80451052)) (q (w 0x134018858d1266 0x1c489803d100e 0x1a6042897d12a6 0xc401e8595059d) (w 0x25da034c069010b 0x2c9c2a08ced0e56 0x35bc18540898cde 0x25c2fc86230212))) (q (q (w 0x24ec2e28b030cb6 0x281c28b89331226 0x224453409792fa 0x38c43bf86cb18be) (w 0x1c9404280971052 0x390422a869f0d2e 0x11449488dd12a6 0x1634499803f00f6)) (q (w 0xf4403804d0062 0x1a428b80071226 0x20a406e8080810b 0x1ec018892911ba) (w 0x24cc04287730d82 0x201c00389130b1a 0xfc0348517007a 0xbc6084007808a)))) (q (q (q (w 0x94438402f8142 0xfe02f81d6804b 0x38fa022c609183d 0xc8c1c6405f888a) (w 0x357a034c4a31616 0x108c1cd407b9a0e 0x15a45e482aa8103 0x357a042c609091e)) (q (w 0x1a0a044cb890456 0xefc034409795e2 0x11bc1e58bd080d3 0x17ec675897e815f) (w 0xfcc05c40b58b8a 0x136c2848501136a 0x6e45ab8648817b 0xbec58b831b0b7a))) (q (q (w 0x36e00087ec81a3 0x27942b98af903f9 0x14b40cc84bb0d0a 0x2e2070c0db0d0a) (w 0x2e4457c8c0f1652 0x12b44038c510bca 0x1a142a680e11536 0x71466340e18726)) (q (w 0x80c5c884a102de 0x386342854d01c2 0x1a14250816f0485 0x1a1421781fe81c7) (w 0x255c07140ed8942 0x38e34284a101da 0x38e07185910499 0x141c34282fb1c41))))) (q (q (q (q (w 0x1cb2076c0e3095a 0x3e2078c4ad111e 0x116c6678ddb05fa 0x310c4478c4501e2) (w 0x141c25680ed1cb2 0x1a14070812d01c6 0x141c0ca85d681c3 0x33f464f40e38d0a)) (q (w 0x15bc20c8dc90fc6 0x20a408483791492 0xed407088f51226 0x12643428507077e) (w 0x3b60ca80e3095e 0x244a078c5390655 0x3b207cc8f51876 0x38e07184af1ab2))) (q (q (w 0x12bc2eb8339169d 0x38c40385070d0a 0x38e34285071bae 0xa7c076cbcd0b11) (w 0x79c3738955140e 0x20143e6880b0b8a 0x14c43f5858b1b3e 0x128c5778a370396)) (q (w 0x201c4e680e10d0a 0x4d607182711536 0x58610182c30499 0x23a209ac0e3026a) (w 0xb0400080251b9e 0x38c070824d07aa 0x6542bd4167826a 0x352c14f830501fe)))) (q (q (q (w 0x2d0c57b86e712aa 0x11a20bdc1cb04e2 0x125422580ff1556 0x315420284db0c86) (w 0x128c298819503fe 0x128c577817b01ca 0x65e0af8a8082f7 0x1ba437389f512aa)) (q (w 0x23e447787db03ce 0x367c0e5817b11d2 0x2bbc00b8025146e 0x1d84251858b0582) (w 0x38c0708685052e 0x18120bdc135025a 0x118c32585810c32 0x2f41cf8b3905c2))) (q (q (w 0x271c3a0894f136a 0x1b0c36386cb13ea 0x10ac0e880e504e2 0x2f40fd8828817b) (w 0xfcc34287e319fa 0x38c482892911ea 0x2f6499813501c2 0x28621b80a103d9)) (q (w 0xb2c2a6899d017a 0x2f614b8135025a 0x8441e984e51981 0x2a044da829b1672) (w 0x271c4aa8741129e 0x1b0c36086c713ea 0x1d840bf82db1092 0x20a40728271052e)))))) (q (q (q (q (w 0x23d41f98933017a 0x267405087e31252 0x4b416589050a9a 0x3840718297026a) (w 0xb2c6cf893b0b1e 0x1a1414b817b10a6 0x2860b38135025a 0x2f650480cb0ea1)) (q (w 0x32e24c816f0e59 0x872071c0010c5d 0x181c30486271846 0x38c2d98cb519ea) (w 0x2843f780011656 0xb6a071c58f0bca 0x4d617088291c32 0xc6c02f83430fc6))) (q (q (w 0x137c42986850a6a 0x23d448280a11c46 0x38c101880701c2 0x59c13482ca82cf) (w 0x80c2a68297133a 0x302415f416781c6 0x1d6463a85b70bee 0x1eac12f87b5001a)) (q (w 0x115c24c80b102de 0x214c71181670e3a 0x80c05080e10d0a 0x1fea071c58b01c6) (w 0x31220b3cd2d173e 0x33f20bdc6850b76 0x1b042b7813b1b92 0xde42018afd0a2e)))) (q (w 0x23d44998d590b8a 0x12bc39641a18a0e 0x42419c81a1038b 0x38c05080e10d0a) (w 0x7120bdc17b0772 0x1a18d0a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,1805979735667294212),(3,16644743369),(5,119860593524869),(6,83572884037685),(8,119860593524871),(10,119860593524883),(11,1966243),(14,1333088032240345093),(18,1376296),(21,130868728892618215167950853),(22,62871669684270893737582734),(23,66800826311576018872311941),(24,136353737678900),(27,584371778990724007074964283556),(28,139103321989303),(29,5131999341297973902823682334802054),(30,14295834777),(31,42540468506039163474972421104168771794),(33,51177427936563469212365466794092298246),(34,138003810541721),(35,196819158228999),(36,1080987619922878617),(37,172884213875445635058752373658478713217044),(38,138555109843145),(39,138555108892765),(40,113260906021007),(41,309501029416751154002865037320),(42,896320791733747847),(43,136347831246941),(44,16643440692),(47,9445818456959444811921),(52,1121520016971981000),(56,117112150016204),(59,3925312291963820732886496538083335138504343577),(60,26296350433634148407255060),(61,111234383827307544068096047),(64,12101501003853417988164),(65,614056647492556891740342493209),(66,5192918372444817588031893093933256),(68,14094924830807066812463),(69,15237582624165682929686),(72,71334740884036637108084869),(75,47834460495901),(78,9445746394417134674080),(80,9335065925025597415477),(82,123708950913159),(84,15975997329263093383193),(87,56497869158019043824793587025449263124),(88,9335137989766461898914),(89,7637744768020833730696),(90,115465624614849587759161427),(91,20554842454443647268293466014110072765166753292340),(92,131956026753228),(94,76472897032376939128995893),(96,12544200348019135275027),(97,1121513967912140825),(100,4868328016147311339566398491066512),(101,633901772974208550244648681525),(102,118210050556051),(104,9445872484210108260404),(106,14942245541958624911366),(108,14647097636781151133702),(109,16980295765),(112,139103322054849),(113,9335137992515239993397),(117,77380661420844620732268706),(118,108207052182773762571419671),(120,9445746396615620690065),(122,117108257234996),(123,117107988668468),(124,12618689956786087903254),(126,116558232870965),(135,254446523037032567077746889515523146083229939408240660),(136,25994340335139282386731012),(137,105563385159812),(139,9445881522747591639092),(140,59485102989450378726497030797378527236),(145,1080982120351064196),(149,16624574865259053319356424),(151,972895731307413637),(154,614075384366800693122019041297),(160,1860056472676450342),(162,140200551743650),(163,9445881522748598501550),(171,72846082639509208333557920),(173,11363433067675876794373),(175,51510160965148391471071185977613787161),(176,1139534415011520665),(178,1153061709319430239),(179,116558433525781),(183,9445872500154771898583),(184,51344007465677393012979919114270457881),(185,1000289707807975867736719171613),(189,344403144182032035114052507117243486085145),(195,87045352421553790716674057),(196,5132043908952924502409408411041952),(203,422001312835929902599890839002511841738777),(206,421967749017621098016838501415330152333316),(207,4612122914324513988633),(208,5132066191873557829754566061785141),(209,1153061708447359195),(210,95668787273862),(211,77380661308242536896733344),(212,1148541614467752086),(216,762659318920820336917485920260),(217,1315079681447600132),(219,11342749748),(220,11611185204),(222,11074052148),(223,774711505958502453),(225,1182055203657258123062764038749078108659400708),(228,3062407236757427003399),(233,874015289628121300379329830921),(235,76473745650157774423367886),(236,108211405136925975881498644),(239,9445746397716005191873),(240,42540326499454122456254894879567241309),(244,16711360619),(250,9187469458837174001826),(252,76473782476094126790738113),(253,10330415388002196004872),(254,1080987620258488521),(255,9445746394417134698689),(257,1139534415212847257),(258,631417430082836568818423701638),(259,102266259734690),(260,38387453493361539474415648),(262,940945655644529074519124312109),(263,7464206541842064321420503518871568),(267,105016045478050),(268,1121514519011049567),(269,5192923322692747408753945948192913),(273,77380587633858430155210914),(275,12986944728737727979552),(280,118211393167513),(282,196817279508527),(283,900773258029867080),(285,65289927305010855409795206),(286,16711688244),(287,240188780772654411993527296020),(288,105561505374261),(291,8302025744948517314766),(294,139104865665236),(299,59489849110446715687688998978830106630),(304,869296994543542434),(310,15237433991082717667369),(316,1396163716931960851),(317,12550823988),(318,11363464594522804396052),(320,9445746396066469290144),(321,1139534963693428788),(322,1866130252360779871084523250941964),(326,37782326446705681499455508),(328,12684795956),(329,11074183220),(330,846774597487591476),(332,15237506048676554334263),(334,16107044936),(339,12953509940),(340,16711606324),(346,12953395252),(347,12953264180),(348,99143871594821866819780681),(349,13208440776057699360841),(350,138546787024920),(354,1253416),(355,864791195288797237),(356,59489200073339397874892134348386107398),(357,1116992774421545013),(363,155039394127890),(365,10330505473189151449105),(366,4575283464424686731308),(375,56497869158019043824780075128464867353),(376,9445881516149850865826),(379,37780887443024900887068680),(380,106115557072948),(381,139101174472756),(383,9408979020803176939572),(384,864795044787617845),(391,869299743725289634),(392,1139516821147631763),(397,106115691282594),(398,8302007728900404772999),(400,1148522920622260386),(402,824256600089084054),(403,38387564128778437632663569),(407,84633957858827069777190932),(410,9408965508355497402529),(411,77379554463065167384281233),(413,58337386136381010359820311),(415,34156249986663390040768556),(418,8302025743299115630788),(420,196821105123395),(421,32039670540121858879045636),(422,1148557008100139191),(423,77077323008161509956657305),(424,1657386790648406057),(425,15385147560757058314260),(426,1540298698364862486),(430,1459208065542299652),(432,4612122917624860950560),(437,131951194325124),(442,12101501009351378804744),(448,47832447000583),(449,12027664488512367419398),(453,999917878962151559),(454,113263121064070),(455,1646784),(459,38387564160297588180295721),(464,12101424440460393521157),(466,2150173128771892709854917366718489),(473,15053020595190753755202),(475,8892344074404938391697),(477,9408965514403885097150),(478,932334193106534532),(480,13423403151),(481,2535603285634474503648003217399833),(482,33248670142206433546395670),(483,119860593524899),(487,21104030014092484563915417375646023721),(494,11474257652804707852317),(499,13023973335320335147049),(501,1153061709319610556),(508,900789752046420035),(510,15237582624165011775561),(512,9445872513898734166068),(513,572019281391968329),(520,16644497561),(521,1117015317967151310),(522,9408807865323961450646),(526,4685981949314176983048),(545,633900564048420461912847351968),(559,122060287959187),(562,136904230830152),(563,1148541614803255489),(565,1148538315999994056),(578,9408852907918982971545),(579,1878069771338743868),(580,29319919527919614054105110),(582,13023815693936053395461),(595,15827815375332706983968),(601,140754602909879),(604,38388006967742994200625232),(612,12986944727088527310875),(613,18135842811238431282331656),(615,33853833920188962826395664),(618,13577366650331427348521),(619,42207532655818064223487422742362464392),(620,65803925514002631188444720421774032925),(622,77380587588822435693707452),(623,1139543211641413805),(625,1121517267924459716),(628,12987016787981436035104),(634,8681183309035657821822893972201492),(637,2150173130585465956269840052797468),(638,16710696988),(647,138553499295956),(650,12986944728737324965905),(659,99136086609449551411879943),(660,20937633108370245921905885530626293826),(663,9187491979584224272546),(688,37782510923150869070585881),(700,990910679572750469),(702,972894631594598548),(716,1139543209829343394),(720,1860047123941613609),(721,8302016734450324480084),(722,72241509049238551336124550),(723,170981440667686),(727,1639371844329447468),(728,3456788386828252150479121184780894575161032708),(732,77077323008161510090875033),(736,1823994134176776196),(743,1720444884831969359),(746,140203907473601),(747,9445746396616225054880),(750,139654084813006),(751,15938549880221713530900),(752,131957436039342),(753,139654017433774),(755,37782068079683264107937804),(762,1612398075388026921),(773,9335137985368415305780),(777,15385147558008749203492),(778,123709488275657),(789,140754602909886),(793,138551150108725),(794,136352394297396),(800,7932987261437885997188),(809,11363757328498919055401),(811,1148557007965921332),(812,1720444882952609847),(821,9408979020803647176866),(826,1148550411231920273),(829,17249050865),(833,8322211925),(840,2804229396311381688324),(841,1751936540138848260),(842,1769950938648330244),(843,1787965337157812228),(844,4612100396326377136148),(845,1751958533056086060),(847,1842008532686258180),(849,15385147558008749203476),(850,1873515038850056200),(851,1711436584522055740),(852,4237311749177297981555786200275051154778791982),(853,3547445),(854,1265541735216627734),(855,1153061707439792191),(858,3350797),(859,3481873),(860,14499618272979467206722),(861,122609976475774),(862,37480722203628425615786028),(866,34155733486817281222803473),(868,3514649),(869,3547417),(876,3547421),(880,3252517),(882,762648444787387575371703951380),(885,1661854653530554376),(886,3481897),(888,3547433),(889,14942340130748496445506),(890,633901773380077451712814162108),(891,1783483730447679532),(892,3252549),(893,1819512527466643500),(894,1842030525603495980),(895,1148557008100139170),(899,29319661129369800717606937),(900,136902083813430),(901,14020088513048594522141),(903,262463237744544753136515039236),(904,2548009),(906,105565801275445),(909,3547447),(910,1139534415213011077),(911,8264825944947502260245),(912,584376011005927966967048994868),(915,136352395419820),(917,626469296850763880140341706805),(918,5192923324204827137583255053860917),(919,77380661308242536896782496),(920,4612068869479248314397),(921,9408960997608574746814),(927,1481746407194722384),(928,3481929),(929,2941257),(932,118210386124932),(933,14610298737421724516418),(934,139654688333950),(935,940937797626638517488289628182),(938,3023189),(939,1062973771168653364),(940,684630166488514613),(941,999917878961135639),(944,1491011),(945,11363757328498918924313),(947,3514711),(949,1148541614736023735),(950,14610330271413866733609),(951,1017926228882333748),(952,123709488152729),(957,3514721),(960,11363577188362450542621),(962,3449191),(963,3481959),(967,10330424401798520537095),(968,572019281593294921),(969,12987070831176427577376),(972,15384998935372755279892),(973,3481969),(974,1008926177124515936),(977,1860053722890649650),(978,4381532852078428455908801713012761),(979,14020088513048997437500),(980,93096438564665851138973716),(981,9335065929974743187604),(985,3579060206902842753046),(986,136354073264332),(991,3137877),(992,34156213174251582665654304),(998,8855121781692070961176),(999,1148541615004549255),(1000,16711860310),(1001,122609976647877),(1004,465523892125557326400555437718122614956036),(1006,180877045317670),(1007,14362878038),(1010,138555177050236),(1012,4685968424769788747817),(1014,1753174),(1018,548888),(1019,7261407205512437375677142506242086),(1030,1148557009173881015),(1031,139654687866934),(1033,4686022494354066038822),(1036,279807697917532495987616301081),(1040,93095552814674201868124185),(1042,1387177408666705956),(1045,1134975282328117273),(1047,1139534415213011092),(1050,1148557009912258743),(1051,42539859956989401428606877132270076054),(1052,138554573168781),(1053,1396146124611723286),(1054,3210062261838185570326),(1055,6493974569610130817105),(1056,1121518367436087446),(1057,9187478466036428816584),(1058,114860497212371975625351241),(1064,123709488177287),(1066,1076479072627450006),(1067,1400689310684659750),(1068,14647043593583743614985),(1078,59485102989450378726519544947023167492),(1083,29319587400947447055491097),(1084,3210062270084858322966),(1086,27808430103891370167140360),(1087,37782510923167361879416857),(1088,32039855016567046115205138),(1089,9445881502405955821775),(1090,1121518367436087494),(1092,1012754948353597334298070089753),(1093,13209264926540284968967),(1096,1148557007093506210),(1098,539028372989374369486206884551102074175520),(1099,3579051193653321211912),(1105,68725181423645),(1111,29319845686892426971840520),(1117,309519165997544756919495245870),(1123,1148554259522584769),(1125,12953509928),(1127,869296994543485073),(1129,14647012062339038109700),(1130,10920801284648174125081),(1131,123314603042287727034376258),(1133,1153060607526371541),(1135,136349240836228),(1136,77380144799408472895103136),(1137,10330361346456203501573),(1139,124831036756731551350833174),(1144,589386673542727774707744133008072867201028),(1152,1612350795582660649),(1159,15089828501747556081668),(1171,968384431072116881),(1173,1612459094592331823),(1176,1720444885033427038),(1183,1540282755446358089),(1184,1540284404713799759),(1185,277331515939624790701357154348),(1186,1540282755446382614),(1187,84627943648308485461057558),(1189,28412966809682178847457300),(1190,12987070831177568067609),(1191,11363577188362450542617),(1193,3383639),(1194,3383607),(1195,9445746394417134674113),(1196,18740379584583234373206036),(1197,2535563662182935433296210846433284),(1198,3416445),(1199,37783101264009320020279328),(1202,1720444885033427006),(1203,1153061708313116883),(1204,1153060609606951132),(1205,1153060609002791125),(1206,26297272851902627781484566),(1207,38387564173822130957656089),(1208,1130524467246309524),(1209,1139547610023633044),(1210,14020088508101261893661),(1211,1153061709319864540),(1212,16912449632),(1213,1148536666665402521),(1214,3383679),(1218,4686036006805302902864),(1219,9335137976572322480292),(1220,1148557009912430812),(1221,9408979020254092648654),(1222,21103644608692609047026881622398394412),(1223,141303955292256),(1224,18777495591301440033581059819526348804),(1225,1715931934858985494),(1226,1153061709319626942),(1227,1148557007965921468),(1229,3394592769464282038292),(1230,16644317280),(1231,2531613),(1232,1866112920293351043608965686657036),(1233,16711360552),(1234,1878069769794920477),(1236,12953264168),(1239,3137889),(1241,123615100264526885496700934),(1242,841831266642862133021270769670),(1244,3449141),(1245,12987079838376689000521),(1246,9445881507353825247377),(1247,1153061709118365889),(1248,17248010364),(1249,1589839394113216572),(1250,26296424243129542303227924),(1251,3416405),(1252,29319919527918515348176916),(1253,10201137176),(1254,327704),(1255,3449173),(1256,1866192158128120523177374324523020),(1257,1121520016703504534),(1259,1148541612990840974),(1260,77078356174462170498187452),(1261,1139528917520589001),(1264,3121511),(1265,1085491219684466881),(1268,9445746394417134698656),(1269,1153060609002799292),(1270,1153060608666992819),(1271,75264524615086170844102863),(1272,262470492037476332793191841836),(1273,112162870763652),(1274,3416373),(1275,24181209932196912868540424),(1277,240188780329932570168020672537),(1278,119307279974472),(1279,29319845709414273399390228),(1280,3514709),(1282,8043748802220925706402),(1283,3383655),(1285,12987079838376621506589),(1286,9445881507353825247385),(1287,703187724824897537175839735820),(1288,3121461),(1290,1391681012522254396),(1291,37783433282875301464145940),(1292,14020097521897922011165),(1294,75263823593770421912248452),(1295,1139529467276443853),(1297,841892317581220102634742194196),(1298,999903580410617879),(1299,38387896287276902206029894),(1300,3449161),(1301,2892105),(1302,29319845686892427106058248),(1303,1148557009375371469),(1304,1153061709319880926),(1305,1130507972356915350),(1306,1896059428487610376),(1307,900803498021822473),(1308,12987079838376621940768),(1309,9445881522747390787746),(1310,12987070831176628543513),(1311,1661854653530554404),(1313,37783433305410893599178784),(1315,1387141674270367780),(1316,136354543165644),(1317,1481734860644581396),(1318,684600475916083224),(1319,1396149973036736550),(1320,16644644976),(1321,262470492295739760873408970758),(1322,32039854985043498058162180),(1324,12544222866021097578525),(1325,37782916796576829731733536),(1326,231454580195366),(1327,9187478468785342161058),(1328,9445602257235134111805),(1329,12987016787981905764384),(1330,8302034751047588905101),(1331,12544200349122673680409),(1332,619045282396224069032445927478),(1333,116556621946973),(1334,1148555905367113890),(1335,3514697),(1336,279803768724151291762180300820),(1337,13023838211936069525533),(1340,391851654179504153),(1342,12101573072442572193800),(1343,99136086609449551411879961),(1344,11363577185613537116185),(1345,4612077878327770497053),(1346,1148554259388358860),(1347,8117526774611486359576),(1348,767599902602380218662916603942),(1349,15200680126069894455316),(1350,12101455965657785245721),(1351,1711436584052219964),(1353,1013428677710028948),(1354,37780887443024900887027720),(1355,12138340443856163864596),(1357,1139528367697231896),(1358,105559626096665),(1359,2695449),(1361,1657394489444892720),(1363,29319845686869884097691656),(1366,1135023662652203101),(1368,9445746396616157946009),(1369,14508622639543973983731720),(1370,108203546837458624910385193),(1372,27808430166941764950343700),(1374,140203706245310),(1377,105559626588245),(1379,1080925486777049109),(1380,9445872500154570547388),(1382,999917878962200726),(1384,3023159),(1386,732933046185684404675587416102),(1390,68010194893611054185111712),(1392,34155733495849772466307094),(1395,14020088513050473570349),(1396,34155733495852522185310281),(1397,1008859096646098965),(1399,77379554463065167384551569),(1401,1337586683192967176),(1402,22064667280066536146149396),(1403,10920801280799883444249),(1405,196819964026950),(1406,1860047125082587158),(1407,12544348967910376710169),(1408,12101573059248230899720),(1409,1720444884832100446),(1410,12544348966810663755796),(1411,3137895),(1412,1535771458297954312),(1414,77380144848943670346965168),(1415,1117016417478811854),(1417,198092471764557110219083251720),(1421,136901412061238),(1422,5192928284126414261216808191852756),(1423,1860034480363347990),(1424,1013431976379195542),(1426,138555176222792),(1429,1139534415615606868),(1430,123709488275639),(1431,77380144799408473029337248),(1432,1153060609606951100),(1433,1080980467325198420),(1434,1080981571735781447),(1437,140204712665261),(1438,1612349145577234470),(1440,38387564128785036380258326),(1441,8855391997672062066729),(1442,1013423728363749521),(1443,116558434312327),(1444,1139516821281816738),(1447,1139547610023633084),(1448,77380661375799826956157078),(1449,1720444885033402430),(1451,138004548583588),(1452,9445872506202152796324),(1453,12987503185538090344480),(1454,8191322747111268819079),(1456,140204712845505),(1457,626470506366834265832541364386),(1458,1612342547366469673),(1460,1148557009912176828),(1462,77380661434360918514974908),(1463,136354408882380),(1464,14942159953224739758086),(1465,37782141979249549630447638),(1466,11437373169107428777991),(1467,11363757346091440709661),(1468,9408924968810079289520),(1469,120960709206217),(1470,140204713058492),(1472,208915598762076),(1473,972895731106570263),(1474,1711436584052031547),(1475,136353871487108),(1478,684616420914790424),(1479,33853833920188962826453008),(1480,106113677393944),(1482,9445872498499262005276),(1483,10330559509787811454981),(1484,16711360564),(1485,999917328870719671),(1486,136355548569641),(1487,83568588398613),(1488,12101424440460527869977),(1491,495214403721047781613299474457),(1493,14508622630536774728974344),(1494,999917878962077719),(1495,972895723387936791),(1496,1720444884026351671),(1497,954863184949723189),(1500,29319919527915765965029384),(1501,1148548762098712766),(1503,1612342547366354951),(1504,9150557956290641444996),(1505,1932097572630560800),(1506,9408924967160811716770),(1507,9408852906269715611783),(1509,9445818439365111021713),(1511,138553499295951),(1514,122408425186410819356295234),(1515,119688342092277903713206338),(1516,1121517267924459668),(1517,1148557009912430780),(1518,1148557009912316094),(1519,12987070831177568526368),(1520,9445746397715736666272),(1521,999917328869679127),(1523,29319919473846178935898120),(1526,4686022496003333480486),(1527,29319919527918515347783700),(1528,131957436039359),(1529,9445881522748598763726),(1530,2941209),(1532,4686022496003333480489),(1534,12544348966810663755801),(1536,9408979025201693687970),(1537,77380144799410672321093833),(1541,279803768797938268057018507284),(1542,67103352950414751847989380),(1545,136902082986008),(1547,1914091971422060592),(1548,16711680072),(1549,10330505474288394600455),(1550,113263121064073),(1552,37782510954692559136620573),(1553,119861063303365),(1554,81304430810679363213336642),(1556,65289927305007556807803014),(1557,7969961829224554872966),(1558,972895730435014803),(1559,1612350795582922825),(1560,37782510914157413711216669),(1561,34156213124709237045723168),(1562,9335169514965397217376),(1563,972895731307823254),(1568,9408965514402811355326),(1571,38387564128782287601057800),(1572,9445872506202488479932),(1573,3579078225696647258134),(1576,16711024712),(1577,1387141674270367764),(1579,990910679573217413),(1580,16913186940),(1581,1153061708447310039),(1582,1148555360644874433),(1583,84628017354219986402648089),(1584,12544222866020157857817),(1585,1153061708514443439),(1586,9445881505701805949078),(1587,549711271832923659125763883158),(1588,2535563670948496279326199803977774),(1589,140202162692249),(1590,42540427911501233245348449258996678801),(1592,12544348973407935283220),(1593,1153061708313141438),(1594,9445872495206566863053),(1595,1787953244006555652),(1597,1540300897656692809),(1598,972895731106570390),(1601,120411020517526),(1602,37783433282871452972195881),(1604,972894631594926228),(1608,1121518367436087431),(1609,8191250689517230866567),(1610,9445881521099331322062),(1611,1139547610023682263),(1612,1130525566757953671),(1613,1148557009174143191),(1614,138555176222816),(1616,1153060609002537147),(1619,1153061706366836926),(1621,9445746397715736690721),(1622,77379554490087314971697305),(1623,16711606296),(1625,1540278906215669779),(1626,1139543211977179324),(1628,1148557009039925461),(1630,139102583947292),(1632,2576128490155799620174094440783916),(1634,38388006954232195318456352),(1637,77380661434355418943291554),(1640,2576175538829833561149505236582446),(1641,119311306506264),(1642,16108085391),(1643,9445872500154369015981),(1644,34155733486834876428845064),(1646,968389381894627423),(1647,37783433354930146722947097),(1649,8191286718314249896081),(1650,1153061699789250623),(1651,572024226576769071),(1654,1139542661952872654),(1655,1013430327178862788),(1656,148569429399764334885707350024),(1661,1612349146315546697),(1662,1117002668414541833),(1663,1860047125082218503),(1664,999919528229519510),(1665,89471283784231328468238340),(1666,1148557009912447198),(1667,1657386790648406055),(1668,9408979025202901401774),(1669,7464233777429770583498205906436162),(1673,1139547059999383758),(1675,1022438075987951764),(1676,11437553313092724973609),(1677,1121515609998917656),(1678,2150145887743171664255145149112326),(1679,1612342547567656967),(1680,13577312605487772540976),(1681,24181209932196912868524040),(1683,15238406781245405315094),(1685,77380587570810235804811452),(1686,116551789518869),(1688,67103352950438944727810182),(1690,119687567288493311217205314),(1692,8744770122914773704864),(1697,11437373172956055117849),(1698,9445881522749135642837),(1700,13209409119246548131913),(1701,1396149973036736553),(1702,5192920848324896149784143857287328),(1703,14905446626656480772125),(1704,1387141674538803220),(1706,1477231810236194886),(1708,136342998818837),(1710,2576128492272046993798198600974340),(1714,1265571974269681686),(1716,279803768724151286813908172808),(1718,14647106643980540108804),(1720,1531274456545263635),(1723,1657456611449118793),(1724,122112428487778905861718020),(1725,262463237855265752723526688774),(1726,1121519465470361654),(1727,421971238626495623837783361260723659489286),(1730,119688268305299409180672066),(1733,11363433064927097757716),(1734,1612349144436236329),(1740,106113677393948),(1747,1008875042450939989),(1748,1143983581094977621),(1758,136349643087893),(1760,4686036006802752520230),(1764,1117016417277452433),(1765,1661888741478285334),(1766,37480611401557445557133340),(1767,391853303446970393),(1768,36391186522030295863961056291794813060),(1769,140204377366732),(1770,1062184593451192374615928389652),(1772,136347831214165),(1774,136345952165973),(1777,4169401057656271274006),(1780,9445872497405053116577),(1781,1148555360644636767),(1782,14093884496541143916583),(1785,1148554259522642124),(1788,77078245453455433774923926),(1789,1540278906215882774),(1790,1116961432769323061),(1791,123314344747334449559576642),(1792,1657439573716639854),(1793,2535563671855448907461402672087084),(1794,136347830951989),(1796,421971072473048145111643598972307040837654),(1797,12987016787980898795549),(1799,12986944719391476154397),(1802,7379517332449589927959),(1806,7674777876553801015432),(1807,1080925489729904665),(1809,1139547060267884750),(1810,15237582624165481340969),(1812,172882219891435472147105185094641662697513),(1815,1153061709319733421),(1817,1720444884227940439),(1819,99143871076905710380458054),(1820,15089733919008555704326),(1822,1004372543475998793),(1826,1855523183349235720),(1827,876598),(1828,1013431976379195590),(1830,8117549295912521187534),(1832,8620331124837915797663199229739074),(1833,10330559516384881221654),(1835,114912388505734)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2614025 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ec49d85bb1971 0x1f7c05083b90342 0x2841dc81a1100e 0x170c6e585e882f7) (w 0x37cc2b786650832 0x27c223856e8343 0x24ec12484030a2e 0xce419681a10bba)) (q (w 0x29e40e081091266 0x9413088f506f2 0x38447a88071b9e 0xbd432385a90fbe) (w 0x2e4313864b1692 0x1a1428380a102f6 0xa020d0c0e3002e 0x192c0d084af0672))) (q (q (w 0x1a140bd80b90c4e 0x32c28380e30142 0x37a2065c0a10d0a 0x26720bdc5090d0a) (w 0x15340bd80b900d2 0x5ee07180a101c2 0x128c64b89570171 0x15dc05e41a18d0a)) (q (w 0x388c31382970c8e 0x28405c86850342 0x4d432740bd81c6 0x2f421f83e10fc6) (w 0x23d471189050ade 0x1a140bd85350342 0x32c07180a101c2 0x2f40d08806817b)))) (q (q (q (w 0x93205ec0e30142 0x23a46e780250582 0x2f454d80e111f6 0x30c48941358196) (w 0x32c05e8a9b0002 0x12c448240bd826a 0x192c31382c30312 0x80c06d81990d0a)) (q (w 0x80c06d8b2b01c6 0x2f2061c0a1017a 0x3bc6e8413582c2 0x2e403888cf0f56) (w 0x15e463a844713e6 0x2d2409a84b10ae6 0x36c59580c305ea 0x5c05e82030332))) (q (q (w 0x38434280a101c6 0x92050c2b700e3 0x8f448240bd856a 0xbec66b40c380e2) (w 0x2e206dc68500e2 0x32429c80e38b76 0x36c18d83430436 0x189c17d8c49002e)) (q (w 0xad434285070802 0x1a144f58071032a 0x30c283807105f6 0x32629880848187) (w 0x1c417d868509b9 0xf1c29a8c0c81b7 0x16dc18e800b002a 0x193c30480c901b6))))) (q (q (q (q (w 0x1c417d80e10802 0x388a064c68502de 0x1c411e8195165e 0x2aca06dc0c90d0a) (w 0x1f8c0bf82550396 0x3fc40388291266 0x10140128495146e 0x1c411e81ff056a)) (q (w 0x2bbc29880e10142 0x14240b780db0172 0x11a2064c6850192 0x1c415a40db816a) (w 0x9540e58af4826b 0x9417d8cb51266 0x5fc07088f5026a 0x8f405088071052))) (q (q (w 0x6f45c3416180e2 0x182431f84970afe 0x170c20b416f8c0e 0x95405685ed0132) (w 0x192449985a90856 0x23d4037816f1662 0x1f8c403882902fe 0x24cc0d589868133)) (q (w 0xdcc1cf842b11aa 0x388c23783570132 0x58426d855f0aca 0x1adc37687410f36) (w 0x4fc36186c7138e 0xbec342882902fe 0x23d4403806f0192 0x4d411e87e3004a)))) (q (q (q (w 0x38403880a10186 0x284061823d1b7a 0x28c103409980e2 0xa0a016c3b5005a) (w 0x233c01681b9006e 0xbec32486070c52 0x31c01780fa805b 0x6f45c380b6805f)) (q (w 0x9ec16f802f052a 0x16f43938343119e 0x10dc2b7802d0c7e 0xbec34283bf0a62) (w 0x28442980c308c2 0x1c411e80990336 0x189c071402d81c2 0x388c200864f196a))) (q (q (w 0x8f417d8685005a 0x8f4126402d80e2 0xb4061846100e2 0xbe084894a805b) (w 0x192a01bc3791b19 0x1c631281470e2a 0x332c19085db028d 0x25f46f68a4e8133)) (q (w 0xc92050c30912aa 0x2012051c12903aa 0x18743d340ad8f22 0xb243878d1e816f) (w 0x18041398275035e 0x1242061c289051e 0x128c29982a312ce 0x21545f840e18ce2)))))) (q (q (q (q (q (w 0x38625180e10546 0x4a608081050d25 0x2ae209aca6b1559 0x2bcc46a41478c06) (w 0x234c26c416180de 0x4fc09c8e0f00ca 0x920b7c6c90ef6 0x163c012417b836e)) (q (w 0xed41df850c8313 0x6de1048bee8343 0x7dc100830113b1 0x19a4684899517ba) (w 0x7160c58ce28383 0x237a0e8c23711d1 0x920eac115023a 0x1c48241e38b26))) (q (q (w 0x24c45838d8c83db 0x186c38541ef8b8a 0x1a24339892283e7 0x12ac08a8c2c8403) (w 0x8267128704822b 0x84617584f30c79 0x1e7210dc67b12d5 0x281210ec5450a7e)) (q (w 0xe2422b89db0076 0x89625285b88077 0x8a627981811485 0x8ae2d584ef1309) (w 0x2e629e85430171 0x8b61b5858b11bd 0x8b20fec44103f9 0x9fc18840138026)))) (q (q (q (w 0x8e62578cee846f 0xe2a0d1c6710345 0x2bfc34142438a8a 0x94620384128493) (w 0x69a10ec5350439 0x12941a741a78942 0x3c60c980f084bb 0x45a12fc6150885)) (q (w 0x166c4a141178cda 0x226117808884c3 0x1a0a117c5cd19a1 0xb0c3d4426396e6) (w 0x6760d7819c84df 0x9212dc25b0049 0x9a4012426784ce 0x9ce2ca802484d3))) (q (q (w 0x9213ac2b10049 0x1fc012427b8582 0x1d603a802480ff 0x920f5c1eb0049) (w 0x76c0d24025836a 0x6d60ed81be834b 0x165a0dfc1db0599 0x76c046427f83b6)) (q (w 0xa0e0ed82ca811b 0x2e720edc1db058d 0x814724428f8bca 0x126430a84570a66) (w 0x3546b885c0840b 0x125c1d1849081ab 0x13241cc86908543 0x10400186cf02aa))))) (q (q (q (q (w 0x10840474003817e 0xc5eb81f10aaa 0x318452c83d70696 0x253c358870d1402) (w 0x10408886930d2e 0x29cc3cc86c3027e 0x253a001c0bf01ca 0xc088816d133e)) (q (w 0x1e64361813f0082 0x2742001c0bf01ca 0x8400d82850c06 0x26e4511401b803e) (w 0xc0b586d5139e 0x1e64361813f0036 0x34640d8400381ca 0x1b4436a89551372))) (q (q (w 0x2f5c2e9865c8037 0x1f2c63083d705de 0x7e389871b138e 0xc2400f81cf149d) (w 0x7e17182e70dee 0x25f452782330cb9 0xbbc3ae87530e36 0x5541d883af099a)) (q (w 0x39400d801f02d2 0xb9c37b83090d9a 0x2ac2aa401b85c6 0x7e3598bd7011e) (w 0x5a400f83d10ab9 0x1d744e386d90eea 0x6c2fd82d708d2 0x1b3417380e5027e)))) (q (q (q (w 0x25542d8828a8037 0x6c36186c113ea 0x9c446981290dbe 0xb8c0728101020a) (w 0x6e0c0800305ce 0x7e08d89fd0929 0xd12010c67b13d5 0x170c075404188ae)) (q (w 0x214c15d8cfb1276 0x2ac054878a8157 0x201c48986471272 0x229a054c5750c0e) (w 0x2d4c66080eb9196 0x1e1c4ae87c715ce 0x171429285230f06 0x24ec30d84030576))) (q (q (w 0x24a434286791272 0x2c020aac57511ba 0x14a0b6c7e319fa 0x24c41487e319fa) (w 0x191c06789390152 0x12c440386071a2e 0x23d428283690082 0xfbc0c48933095a)) (q (w 0x7ac2bf4053895e 0xfbc1b480530153 0xda41f780a880a7 0x244c1e4805302aa) (w 0x23d428283690082 0x12bc0c48933095a 0x2a608480ea80a7 0x33f40bf842b1626))))))) (q (q (q (q (q (q (w 0x201c04988290fc6 0x23d20d8c0cf11ea 0x119c49d416d82da 0x66c2b785171262) (w 0x24e453787c702da 0x2ac5ac87890f0e 0x15d468b81b102aa 0x14c0d5857f16ae)) (q (w 0xfbc1f181891266 0xde425888070792 0x14141b480411226 0x14e25784ad11ea) (w 0xc6c49d8e3d02e9 0x31c062885308ce 0x8b4499845b08f6 0x1fc03a85b50b7e))) (q (q (w 0x99c21f80bb07e2 0xda402089130336 0x12bc25688f50a0a 0x31ec04486a880eb) (w 0x24ec30d8327083a 0xf842dd893908ce 0x237449483c90b52 0x2a60548c4680ff)) (q (w 0x2d442e180ff15f9 0x158c054893b18e6 0xc6c03f83f10ace 0xde4429854d133a) (w 0x281c4a9842b0bca 0xaec49d407f92fa 0x159c2b18575192a 0x941f8857f16ae)))) (q (q (q (w 0x2574503807f0b7e 0x17940b6873d0e76 0x1f8c47a8379076a 0x14c05e402599fa) (w 0x14e1b4850507e2 0x37241f180250179 0x12c440383b900a6 0x14141b480411226)) (q (w 0x12bc0c48933095a 0x119c054893a804b 0x23d43f18cfd0856 0xf842dd883900ea) (w 0x12b40c48933004a 0x14141b480411226 0x9625784b1100e 0x18d2029c09b0349))) (q (q (w 0x23d425888071b9e 0x9fa03ac4af095a 0x12bc25680250b6a 0x2a62f2827e80ff) (w 0x25201ac0350129 0xd42bf8d170066 0xb6c5fa8582806b 0x15fc15385c30aea)) (q (w 0x99410f85f71052 0x10f434583f1006a 0xde43f180a91266 0x201c0128dcf114e) (w 0x244c25688f50962 0x12bc28283690082 0x18cc0d2403580fe 0x1d641a1800d054a))))) (q (q (q (q (w 0x345c345826b054e 0x12c42bf827f0c1e 0x66c01c84af095a 0x2540da8074812b) (w 0x2441f88093061e 0x229c03f8035087e 0x244c42980251b9e 0x201c28283690082)) (q (w 0x12bc25688f50962 0x20a2012c4af117e 0xe43f840358ec6 0x325442a865e8083) (w 0xfa03ac5470236 0x1a9c5b2403f88ae 0x1c143558a070f7a 0x170c3008a8880ff))) (q (q (w 0x25545038d8d16ca 0x30a461b40918396 0x25662b87588127 0x2a608283fb0705) (w 0x145c249837303dd 0x2ae22b8c91024a 0x281c4be80b50f45 0x2ee1b98218816b)) (q (w 0x5e2062c3730b4d 0x55624a81258782 0x22da049c4570125 0x35420cdc91f0586) (w 0x26cc1d941a585ca 0x6c645d85ab104a 0x4a0f5c4051619 0x125a004c009001e)))) (q (q (q (w 0xbec324400f880e 0x14f407189768027 0x38e44886ff19da 0x2c00880150459) (w 0x4628485010017 0x22cc01680391135 0x7be0088a3a802b 0x16fc0dd836d16ad)) (q (w 0x7c66e788a88377 0x97411284850015 0xde01b87f88433 0x178a10fc4b11959) (w 0x8961a185f70c66 0x15b421a84ff0015 0x12c40cc821f11c2 0xa04597800a843f))) (q (q (w 0x12640ca809d813a 0x9761bb8b648467 0x272029c09f00a5 0x56c3ec409d8932) (w 0x99e49f860308a6 0xa1614085390015 0xa8e2a383291bf1 0x19943048c990b49)) (q (w 0x2d8449042a58cc6 0xc7c2a382a4854f 0x10602088088557 0x2dc3a585ab0c79) (w 0x2a3c63842b19b0a 0xad627589c712ba 0x224462d83eb0015 0x382a00bc0170cde)))))) (q (q (q (q (q (w 0x66c3ff42bf8302 0xb1e21e800a8583 0x7be299866d03dd 0x17ac2f4824b107d) (w 0xb2e1be85268593 0x5e4519805300a1 0x14609382a3082a 0x125430483730121)) (q (w 0xca402840538922 0x20ec07f805280a3 0x19b4397898a8547 0x2bdc080895a859b) (w 0x234c3b642cf928e 0xa5c3b08947059e 0x14e08d8052859f 0xb465f0872f0015))) (q (q (w 0x7ba169c1cb0fed 0x340a0f7cc9b10aa 0x7409481310dbe 0x224c15b87f08253) (w 0x1860308a528263 0x2e1216ac2710ca5 0xdd413342d785ca 0x140c005426780de)) (q (w 0x486090822c85b3 0x224216fc66f17e5 0x324c1c642ef8012 0x2f8c04842f38782) (w 0xbbc16f40919076 0xbbe079812e85bf 0x322217ac0f30459 0x3d622b849f01ea)))) (q (q (q (w 0x1fea17ecda91211 0x1841cf4301949a 0x93c69040618736 0x373414543038b9a) (w 0x151c600430b8512 0x28bc542430d8012 0x2e2187c0090cd6 0xc464c48c010b76)) (q (w 0x315c5b7803b1781 0x23d201dc49b13b6 0x2dec0494313800e 0x138a18ac759001a) (w 0x136c0fac00903ea 0x2412190c135063b 0x315c18a43239bba 0xc5622b849d17b2))) (q (q (w 0xb1c3438c0300d1 0x220c0428c94858f 0x68c299856903fa 0x10fc00543258ce2) (w 0x128c1924327886e 0x1540518222864b 0x7f430486111cae 0x49c2b48491092a)) (q (w 0x325c33e84a30a6a 0x15664e81db0012 0xc942b489ef058d 0x28e25186710a66) (w 0x2c2dd80450c8d 0x229a022cc971562 0x25423b4223965a 0x22dc56188b2812b))))) (q (q (q (q (w 0x5c60e58170858f 0x3272192c13511f9 0x4d619281351b4e 0x5c43f483090615) (w 0x362c660432584e2 0x207469684f109c2 0x5c43f4881906ee 0x164444d88e90396)) (q (w 0x2ccc46488ff055e 0x1714192432b9206 0x209c0e88823102a 0xabc3b085910c62) (w 0xb1c19580e509da 0x7460f1858b063a 0xc962e283050fd1 0x94c0d68a3f1545))) (q (q (w 0x17140e587e91982 0xc740e883008657 0x27d450380c283a3 0x4fc0d686c30d82) (w 0x29c51243018996 0x81c18d8947027e 0x16f4364800b043a 0x1c6431386290b76)) (q (w 0xb840af864b0c9e 0x1bc0b8894f1502 0x227c0e5859111da 0x234448c867f055e) (w 0x243ff88fd0e3e 0xc7416381d103c6 0x215c41d40a789b6 0x876174827c83a3)))) (q (q (q (w 0x29e053831d0269 0x136c17e80090621 0x4d626d858b062a 0xc8213eccd50cc9) (w 0x23f209ac0a7026a 0xc3464e83151b4e 0x136c05381351246 0x7ac0078b62814f)) (q (w 0x189c1b78c230c82 0x16cc2cc89690dca 0x2422b84db0042 0x302c1b98cdc801f) (w 0x1d04007893314fe 0x4fc36186c713ea 0x22fc00388f500de 0x20a40c080dd08ae))) (q (q (w 0x3e0538807123e 0x1f4c5c381eb092d 0x1b94313836f1846 0x115c2d9859912d2) (w 0x77426541358012 0x33046a785f30536 0x302c1fd8bd50d7a 0x4d4499842714fe)) (q (w 0x1d043cd8d8b1a32 0x1b0436389f512aa 0x23d4037813f0d86 0x18c446e8929000e) (w 0x138406e818104e2 0x3c453882909e2 0x201c45f891f09b6 0x1d0415c400f814e)))))))) (q (q (q (q (q (q (q (w 0x2f5c3638b9b0df2 0x109c605813f0a2e 0x24a400388f500de 0x4d622b846111ba) (w 0x2eac2658bd502e5 0x3740c0806f1816 0x3740c0813482e7 0x57a09ac8071052)) (q (w 0x5bc0b987190396 0x2374494800711ea 0x4d445380dd0302 0x19ec499882909e2) (w 0x29c403891f001e 0x14842e28d0a801f 0xc242e5820e826b 0x4e446988950e96))) (q (q (w 0x1dfc032806b0d96 0x4d42ad8be70cb2 0x5bc3cf87c9084e 0x60431888dd1252) (w 0x1c47a893301ba 0x13c446588a7123e 0x62448f882909c2 0x115c01d406b917e)) (q (w 0x3c035403b8012 0x38a007c0a7100e 0x3c49d89c1061e 0x18c405388bf09b6) (w 0x29c48f83230012 0x3e053891f009e 0x13e0168039114d 0x1254698899d15b9)))) (q (q (q (w 0x136c23b8095001a 0x126430a84570a9a 0x24e441484f7120a 0x3600788bf009e) (w 0x1ae2958531048d 0x24e427b890509b6 0x20a400688bf009e 0xd6c1d0400d801e)) (q (w 0x29e6ec8904812b 0x21209ac1e30019 0x14d42b481f903fa 0x2162518689192e) (w 0x136c34484a303bd 0x3c29a800f001a 0x1562a6805482bf 0xc5440b84f71165))) (q (q (w 0x24297417389b6 0x57c0b9805483bf 0x136c007800d026a 0x344d488be801b) (w 0x24ec19282f2801f 0x63412187d31782 0xab4453893316c2 0xf423f812d19a6)) (q (w 0x2704071413586d2 0x4d411640e39276 0x2a1c62b847501de 0x11fc482845719a6) (w 0x22fc006812d09b6 0x247c0078ddd1272 0x308c0ea8c7c801f 0x24146698c5708ea))))) (q (q (q (q (w 0x1824313882909da 0x4b426d847f12d2 0x3449c800f0cf6 0x3e48f8057123e) (w 0x363209ac2c50019 0xc1c31c8933045e 0x12546a5868b06e6 0x255450387bd0ada)) (q (w 0x314c38286ab00d6 0xab449d88a70c36 0x33c07981d50432 0x129409687f509b6) (w 0x139c17581350332 0x24e427b89050c2a 0x3c45f800d0406 0x13dc4828457150e))) (q (q (w 0x24e409684db08fe 0x3c45f800d0406 0x7d4459400f9052 0x22dc26d881709da) (w 0x3ce006800f0586 0x136c27b81df1165 0x32744c78044826b 0xb0c26d854d026a)) (q (w 0x3c07982c3102e 0x6c09c400d801a 0x6043bf848d0d96 0xb6c107400f81ba) (w 0x1e2449586cb1762 0x1dfc38c879f0f92 0x6e531816f1866 0x171401d88f5084e)))) (q (q (q (w 0x60446e8929001a 0x24cc48280e301ba 0x8b201dc0090c62 0x9cc47a4045846e) (w 0x11fc0078a6301c7 0x60446e8929001a 0x4d65b0893a81e7 0x24cc01d80f381e6)) (q (w 0x247c403882901d6 0xcfc03d89f08077 0x16b4503879b185e 0x1de42fc861d0c3e) (w 0x257c5218a5b0ee6 0x24a447a842714c6 0x24145bd807b91ba 0x24cc1758181001a))) (q (q (w 0x23c2668c2482bf 0x10b4109802302d6 0x308414686d9084a 0x57c2ef8c310bce) (w 0x3401d893905d6 0x60449988dd1252 0x201c41480dd123e 0x6042e2801a8077)) (q (w 0xb7a00dc42701ba 0x6c47a415f8a86 0x24ec00388dd1252 0x3ac499800d02be) (w 0x3aa00dc82919da 0x201c00d890501e6 0xec4148933123e 0x1dd453183128037)))))) (q (q (q (q (q (w 0xbac06e81810d46 0xec00d850f1272 0x247c403800d1052 0x113c440401b9266) (w 0x19444b403b88a2 0x62400d406586b6 0x3ce50a8c528037 0x1f8c67e8429154d)) (q (w 0xba437b415f91ea 0x5be469816b85ca 0x155c2ae844f0a51 0x271c3bf846909d2) (w 0x22fa0b9c6c30d96 0xf2c1a5401b8036 0x11a4237855d0052 0x27d44e3877f1502))) (q (q (w 0x75607286c30d96 0x1c0efca7111e9 0x34414818101ba 0x24cc00d891f100e) (w 0x271c0e4846883f3 0x235c44486c303aa 0x155c2ae852117ae 0x39400784e91416)) (q (w 0x1b0c729400f8302 0x60407287990006 0x1e242538a548007 0x1c3c0db85850a42) (w 0x1144227815b0b8a 0x11a423786030bfe 0x237449489f5138e 0x3940c081df0726)))) (q (q (q (w 0x75617182e7120a 0x1d7404786d902d1 0x44405786b5017e 0x157402e852111ae) (w 0x4fc2748a0b0aae 0x1b0c3ba8b971ca6 0x1b1400182e703aa 0x2414007818101ca)) (q (w 0x11fc006892911ba 0x24cc4518939026a 0x154a001c905123e 0x1dd44a38a7f175e) (w 0x3e21386c30e7a 0x22fc0fc80031051 0x31b2001c01b100e 0x22fc0c88283024e))) (q (q (w 0x1b0c1a989390cf6 0x1bc11f813f0a2e 0x6c00688f502be 0x37448f81810006) (w 0x20a40038009100e 0x18dc3c98260811f 0x27d44ae877f043a 0x146c29086c30d96)) (q (w 0x186c037823f027e 0xb5c5c781e6815f 0x1c4c38b895d0dda 0x32140e5883b19ce) (w 0x21b205fc61b04e2 0x15742ff8451072a 0x1dfc6c5846905c6 0x27d44e38799140e))))) (q (q (q (q (w 0x19436186c10d96 0x24a447a832f10ee 0x16340c080e511ba 0x6c403891f001a) (w 0xe001808f120a 0x28e41e5852104c1 0x11bc31b8bdf0aba 0x1b2c4e3895d0efe)) (q (w 0x20a200dc61b0d86 0x3cc11140038006 0x374006893b0c36 0x13c49c82eb100e) (w 0x2f1c10240658006 0x126422b882900ca 0x37467840658006 0x228c414408f85d6))) (q (q (w 0xc02789390223 0x252001c065120a 0x352032c35b1496 0x280437d846f06b6) (w 0x394382870d0142 0xe00188be82bf 0x56c23484510385 0x1b044fa89c70142)) (q (w 0x28613880e50d86 0x56c6bf8711059d 0x306c080815f1502 0xb9413880a1128e) (w 0x186c072869905d2 0x1e1412b84688143 0x24c43e187c5138e 0x756004820682bf)))) (q (q (q (w 0x29b20efc0090635 0x245a441f98012 0x81600488ce83fb 0x2f12103c0090779) (w 0x2408b420f8012 0x84e0048b62822f 0x2872058c0090161 0x240a2421d8012)) (q (w 0x88e0048598828b 0x297a10bc009042d 0x24633422f8012 0x91e00482f0846f) (w 0x26212bc0091801 0x240f740998012 0x2600482fe83df 0x8ca130c8a31209))) (q (q (w 0xb1400142338d16 0x72c3758d208507 0x33b472642b98b8a 0xb1e22b8c7d1906) (w 0x4b44828cd30236 0x38a2167c47f0006 0x30cc28d852106b2 0xb7e21381b713fe)) (q (w 0x1cf450082cb1369 0x29cc3cc870d1376 0x2a171c0e90f02 0x7141e483c11a02) (w 0x46c28b8bd502f2 0xbc61f38552838b 0x1f8c1718d4f038a 0xc1418482df0306))))))) (q (q (q (q (q (q (w 0x24a400685c50fd2 0x23d4074842711ba 0x2b4418141c58006 0x6340e242df9a32) (w 0xab445341c58006 0x247c1678003038a 0x20a414181351266 0x263445341c5917e)) (q (w 0x8ac58189650b9e 0x109c46e8929055a 0x1ec44be861b11ea 0x247c49c88291432) (w 0x1ee43cd84d50006 0x23d421389391432 0xa167c829123e 0xb3c179c93b18d6))) (q (q (w 0x71449c828304c2 0x71645f89331052 0x5a468583db0bd1 0x1e2c50386d90f2a) (w 0x5d41b981531b1a 0x145c28d8521003e 0x54e08d85c508fe 0x54e0a983e70ab1)) (q (w 0x1e541648d8b021d 0xcc38d86ab138e 0x8b43c58783140e 0x5d41b980c71b1a) (w 0x11fc28b8521003e 0x4b446e8929001a 0x17143f4830501d2 0x60c3f180030236)))) (q (q (q (w 0x189c269864c8067 0xf245b7800b02ea 0x17a417085a905ba 0x1c143ca82891b16) (w 0x21c07e80331c4a 0x54c0c187e3124e 0xc1c08d818d0462 0x9c43f483050612)) (q (w 0x237400682ad114e 0x118431883930006 0xce2e2882901d2 0x330410a81ad1341) (w 0x17143f482710656 0xeb43c285f481fb 0x1ed432a83630f8a 0x43e262851b0c42))) (q (q (w 0x3f46c585510411 0x1fa4118810f1982 0x1f8c04382ad114e 0x106420f8425085a) (w 0x24a400685c50066 0x3a400184a911ba 0x7b449981351052 0x247c45f81c50506)) (q (w 0x11fc28b801e8067 0xab46c688a6803f 0x25f4498801f06e6 0x28642e287b1140e) (w 0xb4a00fc3930006 0xb5c31d80b70792 0xa8c3de8a8512ea 0x1c4c3c187050d56))))) (q (q (q (q (w 0xf448289a50f02 0x237400682ad114e 0x24ec17580030952 0x22fc4148283003e) (w 0x71401989391266 0x46c092401f923e 0x24c418285170ee2 0x18ec3d8897d12ca)) (q (w 0x3410c893b0c36 0xc10189390332 0x22fc101893905d6 0x20a400f80031266) (w 0xf633c81a68067 0xab43558b77114d 0xf449d81f30f7a 0x22fc10181991272))) (q (q (w 0xcc30a89050006 0x2b3200fc829003e 0x46c23f812d19a6 0x115c50f8b6f0006) (w 0xc096890519a6 0x2f3c60e403388fe 0x322454381511782 0x63462980cf05de)) (q (w 0x28643de86ab0236 0x334c019893905d6 0x4b423f890508ae 0x247c45f88290006) (w 0xddc1a54033914e 0xd642ff888b0b0e 0x28042378a5906b6 0x1e0438987830e1a)))) (q (q (q (w 0xf607482710f32 0x140a681430475 0x7dc12281b50686 0x18245ab85f70bc6) (w 0x34ac0d083e507be 0x88c2d980211662 0xbac49c40058cf6 0x72c01e82e1000a)) (q (w 0x194401984610506 0x20a40018929001a 0x247c45f88f5003e 0xce1798005914e) (w 0xb841758b7d1271 0x241414181cb007a 0x34002893b0066 0x23d400f88291252))) (q (q (w 0xa002c8a7123e 0x344c26f4033855a 0x22fc0198004810f 0x255c6418d4c800b) (w 0x80c25285350236 0x664345809d0332 0x7c00188bf000a 0xc2c6801e8007)) (q (w 0x1b412a82b88007 0x173c4d789ba800b 0xb5c42289f0803f 0x3942019c9c712ba) (w 0xd643bc85210a36 0x78c001406d836e 0x2de1758228813b 0x2074074c1811ad1)))))) (q (q (q (q (q (w 0x1baa07ec7fb02ce 0x43e1a8824f038e 0x240c474806f01f9 0xc2c3f440fd8ff6) (w 0x2052092c27102e2 0xabc4544135855e 0x604460892d024a 0x39408785c51ad2)) (q (w 0x11ba092c06f084e 0x92c1ac8d210eaa 0xb84173834313e2 0xc1c18285210a36) (w 0x1fa416f82f105c6 0x1fc20a6c5c5084e 0x5f40a68153995e 0x5363f9867f1002))) (q (q (w 0x109c2ae806d13fd 0x1b40a687e680db 0x109c1fc85c50c62 0x30ca036cb9f01fa) (w 0x27c4127810f030e 0x1b6c213869905ca 0x20041fc88a30d72 0x186c00f822b0b8a)) (q (w 0x12e44c285ad0a36 0x7343ee414d884e 0x53406c837d0596 0x36625c822b17ae) (w 0x79a0a6c2af1131 0x3572044c1c70112 0x2e842aa845106fa 0x271c3a0877f08d2)))) (q (q (q (w 0xd6436186c70d96 0x194037887d027e 0x26d42ff8bbe82cf 0x106c4e38a0708d2) (w 0x59c1ca86c30d82 0x59e037887d027e 0x11a20b4cb0908dd 0x1b044e38a0715f6)) (q (w 0x21f409f83950d86 0x11a401d8ba0830f 0x1b0c36389c70e82 0x18201dc06f02d2) (w 0x113c1be80470e86 0x11a406089b50bfe 0x1c6c0e58196808f 0xf43f340618d56))) (q (q (w 0x72c400801705c2 0xf60c3803a802f 0x28c404885c31c8e 0xb842258b690172) (w 0x271c3cc895508d2 0x189409f86c30d82 0x2a74072806f0cd2 0x10542f040919166)) (q (w 0x151c18f8c650cca 0x14446988928183 0xec0cf894702d6 0x22e435d88c102fa) (w 0x194553810f115a 0x194403788b301ca 0x22c2028c8bd084e 0x2a543f0416b96c2))))) (q (q (q (q (w 0xa9c06081911b32 0x9c40e5812b01fe 0x194410082af113e 0x65e30b80028183) (w 0x1dfc53f80bb0aa5 0x109c36386cb0e82 0x117c12182068177 0x11e45ec8ced0fa6)) (q (w 0x3fc09d80cf025e 0x115c03780bb058e 0x271c4da89088333 0x1cf42ce85c50b8e) (w 0x12541b98a7f1032 0x72c09580ff020a 0x11a20cfc06f04e2 0xec4e389470eb6))) (q (q (w 0x67c723889b001e 0xc2c6a5419f884e 0x272444d41a184e2 0xdcc249844b0342) (w 0x4ec53f8d7701fe 0x1b2c3558a290f36 0x1dfc3bb87790e36 0x43c0cf85170aa6)) (q (w 0x109c0378aa70302 0x11c2fd801e833f 0xec4e3813b08d2 0x391c46188b3001e) (w 0x1bc0cf8297055e 0x3f407284270c62 0x19a401f401f8332 0x11e5b08090807f)))) (q (q (q (w 0x7e00f846b007e 0x72c09580ff058d 0xabc45e409184e2 0x2440cfc8a50333) (w 0xfa048cac700de 0x387c0b341a188d6 0x59e072892511b2 0x240c0b38047126d)) (q (w 0x154a00fc01f0122 0xdcc28b8a7f1456 0x11e2138c371082 0x2ee428b8c910241) (w 0x33c097847906ae 0x2ec02380ff0276 0x11e22b842700de 0x1c3c19f83771031))) (q (q (w 0x25745c081a50066 0xa2c0d68451089e 0x27d44e384690c06 0x49449e403381ca) (w 0xd1c1ac810f0066 0x3c072806502d2 0x109c00f806f01fa 0xce33982aa801f)) (q (w 0x11c00f800f00a2 0x2fc0ad816e801f 0x9c40b88c5319ce 0x2292023c61b00de) (w 0x6140238051855e 0x22f449288d9015e 0xcc45e4047958e 0x3c49a8047126e))))))))) (q (q (q (q (q (q (q (q (w 0x31441d400f803e 0xb1c2a280ff110a 0x1fc40e588db03ae 0x20142e282af0cfe) (w 0x11e09382c6803f 0x202a00fc01f0fe5 0x7e007801f0342 0x24c5ea80ff03a1)) (q (w 0x1fa418380ab0df6 0x20043fa81cb05be 0x54c213822b0b8a 0x109c40589850b5a) (w 0x3c00f8809100a 0x19601987f2803f 0x201200fc00f003e 0x3c00f87fb00da))) (q (q (w 0x1fc400b81da80db 0x1fec036880b106a 0x36200bc00f003e 0x109c40087f50b8a) (w 0x1b4032880a80db 0x7c3fd80171012 0x3404e800f100a 0x2212007c1970006)) (q (w 0x1c5c2a287870bea 0x3fc18a883b19da 0x171404e8197058e 0x5e00788f30006) (w 0x65c00b80471131 0x1f2c06d4017801e 0x2264030875d0f16 0x23a407288b1055e)))) (q (q (q (w 0x1fe40cb800d002e 0x3c47988ef118a 0x23e200bc003013a 0x5e007801702d6) (w 0x23e40a68ba711ed 0x22c401988b10ff2 0x65c001800f002e 0x5e1938570801f)) (q (w 0x4bc12080cf01e5 0x230c30d89d30e92 0x151c421401f88ae 0xce0018315179e) (w 0x236c0958b8303ad 0x19fc44f82710396 0x22dc5758457055e 0x141c035821c808f))) (q (q (w 0x11c3d580658e3a 0x5c4410404788ae 0x1b648c88d104e2 0x24644f82af116d) (w 0x11c64e892300da 0x23c6cc406d80de 0x210412f80ff02fa 0x1414005408f8d12)) (q (w 0x23c035c53100d6 0xc006801f0006 0x374025401f80de 0x1d8445288ab102a) (w 0xd2435580c2811f 0x285c3c187bd035a 0x24e30d86a30c76 0x7c7238b2d011d))))) (q (q (q (q (w 0x1a40358e4906e6 0x340238c9d00da 0x1bc001800f032e 0x20ec3f8401f813a) (w 0x4bc3de81230e36 0x12c30d80cf0c76 0xdcc3f38c9d05d6 0x2104724850701fe)) (q (w 0x20043fa806b045e 0x202c03487ff100a 0x65c006801f0ffe 0x7e001809d001e) (w 0x72c3ae878b03b1 0x1c7c048804780c2 0x247449188fd0b8a 0x76a025c8d11232))) (q (q (w 0x7ea036c2970192 0x2bbc3ea842b0076 0x5400880e5102a 0x19f403782af010a) (w 0x61a042c06d1c8e 0x1f5a047c4191956 0x4fc16d817d066e 0x205c298808f0076)) (q (w 0x22cc02a80e50022 0x391c33e863100de 0x342e2808500da 0x21446140118006) (w 0x67c001800d0022 0x27400f804b00da 0xc0068197001e 0xee60b87168023)))) (q (q (q (w 0x10642d1883b1686 0x6544f4815b11a6 0x9c447f81710dee 0x1562e287e9060e) (w 0x166c2cf80b51515 0x321402a80e5008e 0x171430d827119ce 0x1bc01e813e80ab)) (q (w 0x1d8402a8bb2807b 0x14d40ca883680ab 0x9c40e5812b01fe 0x15448488ab01ca) (w 0x1a40378689055e 0x22cc45c80a080ab 0x2592036c7611126 0x112c18284690f7e))) (q (q (w 0x5f409389d302aa 0xa5c72380e5007a 0x73452e403d8b8a 0x24c40af87c506fa) (w 0x22cc072803d0a2e 0x171403682971c8e 0x70a01ec0551186 0xb540d2815b0202)) (q (w 0x11c0b8812b0ba2 0x39403782710396 0x249449b8903033e 0x4464e803d11b2) (w 0x3c0cb800d0096 0x4600f8003013a 0x3fc3e6803b1075 0x27a40aa8419064e)))))) (q (q (q (q (q (w 0x1fa41828b910a6a 0x1a434482af0fe2 0x1fcc40285c50ffe 0x3c0cb80111016) (w 0x97a008c003013a 0x1a4344806b032a 0xd0a00fc8ed1162 0xc1417081ff1c02)) (q (w 0x186c0ca87e90c76 0x18447b87a10f7a 0x1a2415788990192 0x17143fc88ef118a) (w 0x7c47488b111e6 0x3400888ed11f2 0xc04e800f032e 0x1c7c06088b68023))) (q (q (w 0x11ac01f801f91fa 0x4401987ff00de 0xc0078197013a 0xc3ff806f003e) (w 0x7e008809d001e 0x3840ed833105a1 0x11ac2998671054a 0xcc00f88ec8067)) (q (w 0x65c007809d0022 0x145c178400f8006 0x1f5c08d818b02aa 0x224c3f48005060a) (w 0x171421384ab0566 0x1616188c30586 0x22da008c07f18a5 0x552002c2c3000a)))) (q (q (q (w 0x7e08d8535031e 0x12ac38487e9060a 0xb0c46182c30b8a 0xc007809d000a) (w 0xb0c45e4005801a 0xc00780050067 0x18943348074800b 0x904008403b8956)) (q (w 0x30dc6448373019e 0x8b4648811d0172 0xb0c255845705de 0xb2c1a88d1c8023) (w 0x1e5463882d705aa 0x1ec4382873b0ea6 0x1aec4bd80530896 0xec46080111166))) (q (q (w 0x4b43fa81150956 0x22dc21388b90ca2 0x4616187090586 0xee166814303dd) (w 0x14cc0d4814304bd 0xbac1ee403d8ce2 0x224c40b88b31a96 0xc1401d87e5007a)) (q (w 0x14cc33882a50566 0xcc16184ab0022 0xc007800d000a 0xb0c4584005813a) (w 0xc0078005001b 0x7cc5088b76800b 0x142c88002801f 0x21f2001c0030b16))))) (q (q (q (q (w 0x1e44499400586b6 0xc47a89131276 0x16b41fe8cc08023 0x1d8c66f89c50e0a) (w 0x186c06e84e709f2 0x24e441482eb04e2 0x23d4008891f009e 0x244c40389331276)) (q (w 0x22fc46e89290006 0x5b454f82da8077 0xc48983790fc6 0x924414403d91ea) (w 0x33f40bf8136807f 0xec07540478fc6 0x1e4448f403b917e 0x12e0018913009e))) (q (q (w 0x26c3da815911bd 0x5e45a281750032 0x14e46e80ff121e 0xecc0298d650275) (w 0x237406e84f9007a 0xc48983791252 0x1cfc6aa405391ea 0xfc202ac3d9079a)) (q (w 0xda421f8a651a72 0x13ec01e8053004a 0x136c49488dd08c2 0x2a5c04a403d923e) (w 0x243c20c8a53035e 0x25b42b581070206 0xf448284c101ca 0x267418b80550766)))) (q (q (q (w 0x229c48f8517098e 0x1e442e283790806 0x136c49488dd1b9e 0x22fc0258939083a) (w 0x23d403780031226 0xec499893b100e 0x24e4003824c8077 0x29a029c003007b)) (q (w 0x289a02ac631009a 0x14a030c37f0a4a 0x13201dc03b00aa 0x12c189404d8c62) (w 0xc49c824d117e 0x2412025c93b1266 0x381431d405594ce 0xa1c0ee8aa280d3))) (q (q (w 0x8d445388cb0362 0x2cf44b281090c02 0x2bf43cd8cb30576 0x254c503897d19fe) (w 0x1ef43d887b90d56 0x186c49488dd0c76 0x149429183790b8a 0xc48988f50806)) (q (w 0x1ae45f88071c0a 0x1edc4e7804d00a9 0x201c03480031226 0xec025806b0c36) (w 0x1f0201dc9331276 0xd3440685170b86 0x16a41708707114e 0x244c26d8977132e))))))) (q (q (q (q (q (q (w 0x109c00188290302 0x12e47a804f123e 0x1bc3658c5f01d5 0x12c5318a2d0efe) (w 0x247c1bc8181084e 0x24e44e0804f1052 0xec32889331226 0x201c00188f5117e)) (q (w 0x21641bd89f68097 0x1e41d980d31c72 0x109c2a787b31a6a 0x9c470440558212) (w 0x31a402a40698212 0x15628e851909de 0x3cc27a876706a9 0x121c39e406b8212))) (q (q (w 0x4cc1d9839f0b56 0x237403d806b1c72 0x244c1c083791252 0x1b647a84270006) (w 0x1c644ae87670e9d 0xba403488bb0e26 0x147402a806d05ca 0x42449488dd0a32)) (q (w 0x244c1bc8a79039e 0xd0a02ac8f50006 0x329c2f0825b0c66 0x267418f846718e6) (w 0x229c6e7804b0c62 0xc48988f5100e 0x22fc01d891f0cf2 0x12c453805509b6)))) (q (q (q (w 0x201c499803b0ca2 0x24a46ac806a80ab 0x23d4001891306f2 0xec328804b114e) (w 0x12c7028055100e 0x1da4355803480ab 0x9c4025805501f2 0x229c00189130212)) (q (w 0x60403d4035900e 0x247c41482eb09e6 0x57202ac933100e 0x26744eb8177023e) (w 0x198c316876b0a9a 0x335445f86790632 0x19e418c80698cca 0x22fc01d804b00aa))) (q (q (w 0x12c02a853b006a 0x13402940358076 0x37f4482404b806a 0x13601a80530096) (w 0xd401e804b014d 0x8c63b40358006 0x25d414682b100ee 0x1a0c1758181141e)) (q (w 0x1dd43ae86d90d96 0x11a450087bb138e 0x2504414844d01ca 0x254c499892911ba) (w 0x201c07284690ea6 0x12c482844d006a 0x1a2011c0031226 0x22fc33c83190a76))))) (q (q (q (q (w 0x1344538023123e 0x180c58f40238076 0x252c48940358d82 0x28bc3da403b8006) (w 0xec28f893b0baa 0x20a410d80dd0302 0xc489804f123e 0xee45f8023100e)) (q (w 0x24e430d8083100d 0xc48983790076 0x3c4112403d91ea 0x33f418284db088a) (w 0xbdc4e280f30b52 0x20a406e82eb19be 0x1a2c49c893b0c36 0x201c6e7826904e2))) (q (q (w 0x8c001891311ea 0x11c01a82f68097 0xc47a891319fa 0xd409d404781ba) (w 0x374465806f05ee 0x201c00188f51226 0x267402588a71052 0x24e445f803d123e)) (q (w 0xc48983790076 0x19d201ac93b11ea 0x1e40c0891f161e 0x244c06e82eb008e) (w 0x20a440380030046 0x1ec201ec0230baa 0x170c30c863b15fa 0x122428b86650cc6)))) (q (q (q (w 0x60427982eb0cee 0x23d4001891306f2 0x11e4038023063e 0x1754587843d08cd) (w 0x247c02388288097 0x229c25987b50096 0xd433b85d5007a 0x244c1bc803b1272)) (q (w 0xc47a88bf0046 0x1a2c1348a60806b 0x26741d28d43129e 0x21fc38c870d123e) (w 0x24a446e88a71baa 0x201c07288bf0046 0xee00189130d06 0x201c07284eb1335))) (q (q (w 0xf600189130d06 0x254c23481e11289 0x251c36186c1138e 0x247c4ce868b1196) (w 0x394226803b007a 0x8c4898035120a 0x201c00188f5117e 0xee0c48022806b)) (q (w 0xd5c1098d130dc9 0x16cc3f18a8d1796 0x106421489f50e82 0x4fc69186c30d8e) (w 0x19ec41480dd0302 0x42445383170046 0x244c1bc88bf006a 0xec403806f0006)))))) (q (q (q (q (q (w 0x34d4133403d91ea 0x1a5c4fa89530e82 0x108c36186c10d8e 0x132c691813f035e) (w 0x1bc1bc82eb0302 0x244c49488dd1052 0x356447a88070006 0xec01e8939100e)) (q (w 0x201c01a8103020e 0x46201dc0031226 0x18040d781ad140e 0xb6c54a84cb0d82) (w 0xbac06e806f02fe 0xedc0128a48807b 0x1f8c5a28b0f00be 0x24a446e8829007a))) (q (q (w 0x24e4011868b100e 0xc4898379009e 0xec48f88cb11ea 0x424453831701fe) (w 0xc4898807006a 0x10c2c34025917e 0x1d7430087830d56 0x13dc12487310f32)) (q (w 0x1a0c22680e505d6 0xde446588290077 0x41c47a892911ba 0x201c01a8109114e) (w 0x9448288bf1226 0x163401140258006 0x37ec1444023804a 0x1b0c36089f512a6)))) (q (q (q (w 0xb1401140258276 0x229c138883c806b 0x22fc021c023055a 0xd4001891311ea) (w 0xc49c824d000e 0x12e08881ec808f 0xc489804311e9 0x22fc02380350096)) (q (w 0x154c4e18ae88087 0x35145a84047884e 0x3fc008866f1676 0x8c45f8043031a) (w 0x460018939049a 0xc489826d0ee5 0x135c0fe404d91ea 0x3872029c26b1796))) (q (q (w 0x14c0ef80870872 0x3912029c26b049a 0x11e41bc826d06ae 0x53c0a5822d08b6) (w 0x14c039807d00b6 0x147c02685150fc6 0x63415688a71276 0x153448988f50046)) (q (w 0xc49c824d1052 0x344c63180b0809b 0x13451785d51ba6 0xd407f80110cf6) (w 0x24e41268043117e 0x24e412680070006 0x9fc01a40078006 0x291c32c8d7e8023))))) (q (q (q (q (w 0x1ec438d86ab12fa 0x186c02b863b0f7a 0x24a446e893b0a3e 0xab4453810d0216) (w 0x13600189130046 0x1e341d985af0101 0x29bc349869f0c7a 0x1e0c3c481af12ba)) (q (w 0x1fc6c682d5148e 0x147424086650b86 0x24a446e85170a32 0x19dc2f2810d0216) (w 0x14e0018913063e 0x154c30e869f1bfd 0x1dcc137863b003a 0x9b403f87b10dce))) (q (q (w 0x15c02983790396 0x42c49488dd009a 0x8c15688a7021a 0x44001891311ea) (w 0x1c45f8043006a 0x740258006803b 0x6bc309873c803b 0x34d437c8d6d1c6e)) (q (w 0x381400340358902 0x3bc17a4007803a 0x247c0248022803b 0x292410f4043800e) (w 0x8a025c68b02ae 0x136003891f031e 0x244c25880971209 0x1c48f80230006)))) (q (q (q (w 0x244c04b89050096 0x20a402680110006 0x22fc0118007123e 0x12e283824c8023) (w 0x3e024800f1209 0x4425d8c351272 0x136003891f0046 0x1c48f800f0045)) (q (w 0x10c126400f8022 0x44001800f1272 0x932021c8291276 0x126156868f0092) (w 0x12ec001818f0ada 0x1c48f80230022 0x24ea021c043114e 0x15ca026c829009a))) (q (q (w 0x63c524843b0092 0x8c00884bb0006 0x1344538007123e 0x104445340438086) (w 0x10c0258939001e 0x247c01180031052 0x42007c93b000e 0x22fa007c00f0b1a)) (q (w 0x4425d8043918e 0x3c003891f0046 0xbac2798a42800f 0xa1c6bd828a801f) (w 0x8e0f180068023 0x209c41687911035 0x22c70a87f88093 0x1e44458404b8f22)))))))) (q (q (q (q (q (w 0x14e461804d917a 0x1c00187d1116e 0xc3c887d080ab 0xbc0284057800e) (w 0x201459a80dd117a 0xc3e8851f00ae 0x6040564051800e 0xc3e8804900a2)) (q (w 0x1b0462f4051800e 0x1fe40c0804b1132 0x14402688f3055e 0x1c00187d10092) (w 0x22ac6e7827a8093 0x12440588f900aa 0x1d3400380030fa2 0x3592024c0070092))) (q (q (w 0x35f2025cc5f0212 0x13645b827b1b9e 0x124028c2c111da 0x12600380030fa2) (w 0x15666c85f903a5 0xc3f682c300a5 0x126024819b000e 0xeea029c6251bd5)) (q (w 0xc7c4a98a071a92 0x1894029855b0ee6 0x12c3f94053884e 0x15e1bc8d050b86) (w 0x145c57081090fe5 0x14c449805300ae 0x145c62088bc80a7 0x4244ac802f060a)))) (q (q (q (w 0x201459a88a501ba 0x189400387d100a6 0x265467640538006 0x78a02bc32900e2) (w 0x19a43f9816513f6 0x1f4421382af06f2 0x1240298003000e 0x1524676807080bf)) (q (w 0x15e157805680d3 0x19a4029805f1206 0x1c3e880010092 0x1cac4c440538006) (w 0x31742a0854919da 0x14c0c08a9b0fe6 0x12431280070006 0x1dcc5ad825680a7))) (q (q (w 0x19a457088e70a2e 0x1a202fc3790c4a 0x20541578b950652 0x19a4328805f0212) (w 0x1f443f38827197a 0x4d202fc0070006 0x2a74034c27b1b9e 0x1f4402987e700be)) (q (w 0x14e0018049000e 0x73c3798d4f0e0d 0x25543bf829f1c16 0x1b043658c4b1bc6) (w 0x6041388c5f0212 0x17c02b889880bf 0x23cc3fc881b11d2 0x19a402988c511de))))) (q (q (q (w 0xc3e880010092 0x136c5e14053800e 0x5146a58e2f0e32 0x19a416281c1060a) (w 0x14c02480070586 0x1c1618893084e 0x14c16188bd00a6 0x16c0594057800e)) (q (w 0x1d0410b822114fa 0x16f438b8ced17b6 0xc140a28d4b1c5e 0x1f5c1bc82c50382) (w 0x60c45e88b31126 0x124334805702fa 0x1f4402982c30002 0xb0c40b80070006))) (q (q (w 0x22c400380530566 0x14400380530586 0x14600380030fa2 0x2562029c0030fd9) (w 0x424025802f19ca 0x16ac01a402f81ba 0x20f45418a5b008e 0x202417584f303c6)) (w 0x9c4339802f1002 0x17c379084e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,1761333),(2,227806659595545545146309345285),(3,2031669),(4,1148557009375387700),(5,14631420108),(6,136902620684360),(7,37783433305404294717243421),(8,6247244621162274594912499157671942),(9,9445872513899807907892),(10,139103322144852),(11,77379554490088415019925649),(13,382498484449146446817419844271948442107924),(14,117108257235078),(15,8302007728899733569689),(16,139104395952316),(17,434216),(18,215423631945712128185654738952),(21,130868728892618215167950853),(22,139103321989175),(23,190836675197416147183584417795822518038030743131914269),(24,136353737678900),(25,136905305038960),(26,6277751586088703909038059482705703852700339463806793468420119),(27,886425520027618650485669830680),(28,139103321989303),(29,17614035724256618326869160754831106054),(30,20771337550317701963904630923192377361),(31,1531360218586980377),(32,8301904111468586385432),(33,140204377383128),(34,1139516821147271300),(35,309519165554840921246966292540),(36,1144046261781463093),(38,9187487407806284898329),(39,139104865755329),(40,1139542662154092597),(41,704565),(42,3936248965242493148205833230853201634607235097),(44,16643440692),(48,4686022496005011423311),(50,9335174021313736646805),(52,9187347791269094195225),(63,93394131665618183785996329),(68,115465624975089174067879944),(70,7379346223155702169641),(73,21104030014092484748396365612954492948),(75,47834460495901),(76,77380661434356520065622188),(81,1148554809278431447),(82,123708950913159),(84,807165620775448065564695797783),(85,41376602901658492478743490348995502121),(91,37783433305404294717218841),(92,1148549861341847756),(94,12952436776),(101,76472860084831298301386805),(102,118210050556051),(104,9445872484210108260404),(106,1002834193910409017964586123268),(113,16643588136),(116,279803768724151285164640731144),(118,108207052182773762571419671),(122,968391031631585332),(123,117107988668468),(137,105563385159812),(138,1121514518138265747),(139,140204712927284),(144,118207634522244),(148,6003756667390728781437967131664405),(149,16624574865259053319356424),(151,972895731307413637),(152,100059182432280),(160,1860056472676450342),(162,17114325164),(163,27808430027330176501858324),(170,67103352950435645521920150),(176,22064925534482468568244244),(185,382498318052243203178644266159446566371348),(189,11073388584),(196,1974312),(204,136905305284720),(206,51509734987502575441508606129801043986),(209,1148554810285105371),(212,1148541614467752086),(217,1315079681447600132),(219,314470019017617731374547206164),(220,11611185204),(221,138002468020357),(222,11074052148),(223,1116998272919207977),(228,3062407236757427003399),(234,12483674284),(237,864791194214244393),(239,12953575596),(241,2039848),(244,16711360619),(245,9445818463005751959728),(248,76169041809058655732310041),(250,136903963369685),(252,140204578291884),(258,106115355779217),(262,940945655644529074519124312109),(263,1148550411030372524),(264,14020088505352818434077),(273,139104395731121),(275,12986944728737727979552),(278,9798992004),(281,1085491219684565185),(283,67103426737417438858125462),(284,1121520016971964612),(286,16711688244),(287,240188780772654411993527296020),(289,118761685901447),(291,1153061708514386092),(294,139104865665236),(296,136354408931537),(302,13208310152975129960489),(305,3210116292387920879638),(313,1646632),(314,16711606312),(316,1396163716931960851),(317,16711688232),(318,9445881515600564961423),(319,136355549610025),(320,9445746396066469290144),(322,77379554494590914934702240),(327,136347025743913),(328,12684795956),(329,11074183220),(330,846774597487591476),(332,15237506048676554334263),(334,16107044936),(336,8191322758109136986262),(340,16711606324),(346,15385147560759206051860),(347,12953264180),(350,138546787024920),(351,12987016787980898770969),(352,15033171992),(364,1139532216055480524),(380,106115557072948),(381,139101174472756),(384,153825243599987662908361742903573393604616),(403,123709689569425),(407,84633957858827069777190932),(410,9408965508355497402529),(413,58337386136381010359820311),(415,34156249986663390040768556),(421,32039670540121858879045636),(425,15385147560757058314260),(430,1459208065542299652),(432,4612122917624860950560),(449,12027664488512367419398),(455,1646784),(459,38387564160297588180295721),(481,2535603285634474503648003217399833),(482,33248670142206433546395670),(487,21104030014092484563915417375646023721),(513,572019281391968329),(526,4685981949314176983048),(559,122060287959187),(562,136904230830152),(582,13023815693936053395461),(615,33853833920188962826395664),(638,16710696988),(688,37782510923150869070585881),(702,972894631594598548),(720,1860047123941613609),(736,1823994134176776196),(746,140203907473601),(747,9445746396616225054880),(773,9335137985368415305780),(789,140754602909886),(794,136352394297396),(811,1148557007965921332),(829,17249050865),(833,8322211925),(842,1769950938648330244),(843,1787965337157812228),(845,1751958533056086060),(850,1873515038850056200),(853,3547445),(854,1265541735216627734),(855,1153061707439792191),(861,122609976475774),(866,34155733486817281222803473),(868,3514649),(869,3547417),(880,3252517),(886,3481897),(888,3547433),(889,14942340130748496445506),(890,633901773380077451712814162108),(893,1819512527466643500),(894,1842030525603495980),(912,584376011005927966967048994868),(918,5192923324204827137583255053860917),(921,9408960997608574746814),(932,118210386124932),(933,14610298737421724516418),(939,1062973771168653364),(944,1491011),(947,3514711),(950,14610330271413866733609),(951,1017926228882333748),(957,3514721),(963,3481959),(967,10330424401798520537095),(968,572019281593294921),(969,12987070831176427577376),(973,3481969),(978,4381532852078428455908801713012761),(998,8855121781692070961176),(999,1148541615004549255),(1000,16711860310),(1014,1753174),(1018,548888),(1031,139654687866934),(1033,4686022494354066038822),(1045,1134975282328117273),(1047,1139534415213011092),(1053,1396146124611723286),(1054,3210062261838185570326),(1057,9187478466036428816584),(1064,123709488177287),(1067,1400689310684659750),(1084,3210062270084858322966),(1111,29319845686892426971840520),(1117,309519165997544756919495245870),(1129,14647012062339038109700),(1130,10920801284648174125081),(1133,1153060607526371541),(1137,10330361346456203501573),(1144,589386673542727774707744133008072867201028),(1152,1612350795582660649),(1173,1612459094592331823),(1176,1720444885033427038),(1190,12987070831177568067609),(1194,3383607),(1198,3416445),(1202,1720444885033427006),(1203,1153061708313116883),(1207,38387564173822130957656089),(1208,1130524467246309524),(1209,1139547610023633044),(1210,14020088508101261893661),(1212,16912449632),(1214,3383679),(1223,141303955292256),(1224,18777495591301440033581059819526348804),(1225,1715931934858985494),(1226,1153061709319626942),(1230,16644317280),(1233,16711360552),(1242,841831266642862133021270769670),(1246,9445881507353825247377),(1247,1153061709118365889),(1248,17248010364),(1251,3416405),(1253,10201137176),(1254,327704),(1259,1148541612990840974),(1264,3121511),(1265,1085491219684466881),(1268,9445746394417134698656),(1270,1153060608666992819),(1274,3416373),(1277,240188780329932570168020672537),(1283,3383655),(1285,12987079838376621506589),(1286,9445881507353825247385),(1306,1896059428487610376),(1310,12987070831176628543513),(1320,16644644976),(1325,37782916796576829731733536),(1329,12987016787981905764384),(1332,619045282396224069032445927478),(1336,279803768724151291762180300820),(1345,4612077878327770497053),(1353,1013428677710028948),(1358,105559626096665),(1363,29319845686869884097691656),(1370,108203546837458624910385193),(1374,140203706245310),(1380,9445872500154570547388),(1386,732933046185684404675587416102),(1403,10920801280799883444249),(1410,12544348966810663755796),(1421,136901412061238),(1422,5192928284126414261216808191852756),(1424,1013431976379195542),(1426,138555176222792),(1437,140204712665261),(1440,38387564128785036380258326),(1443,116558434312327),(1447,1139547610023633084),(1454,8191322747111268819079),(1456,140204712845505),(1458,1612342547366469673),(1462,77380661434360918514974908),(1463,136354408882380),(1464,14942159953224739758086),(1466,11437373169107428777991),(1468,9408924968810079289520),(1470,140204713058492),(1475,136353871487108),(1478,684616420914790424),(1479,33853833920188962826453008),(1480,106113677393944),(1484,16711360564),(1488,12101424440460527869977),(1494,999917878962077719),(1496,1720444884026351671),(1501,1148548762098712766),(1511,138553499295951),(1514,122408425186410819356295234),(1515,119688342092277903713206338),(1526,4686022496003333480486),(1527,29319919527918515347783700),(1532,4686022496003333480489),(1534,12544348966810663755801),(1545,136902082986008),(1548,16711680072),(1553,119861063303365),(1557,7969961829224554872966),(1568,9408965514402811355326),(1576,16711024712),(1577,1387141674270367764),(1580,16913186940),(1593,1153061708313141438),(1594,9445872495206566863053),(1608,1121518367436087431),(1610,9445881521099331322062),(1611,1139547610023682263),(1612,1130525566757953671),(1614,138555176222816),(1616,1153060609002537147),(1623,16711606296),(1634,38388006954232195318456352),(1642,16108085391),(1644,34155733486834876428845064),(1651,572024226576769071),(1665,89471283784231328468238340),(1667,1657386790648406055),(1677,1121515609998917656),(1681,24181209932196912868524040),(1683,15238406781245405315094),(1701,1396149973036736553),(1724,122112428487778905861718020),(1734,1612349144436236329),(1758,136349643087893),(1760,4686036006802752520230),(1767,391853303446970393),(1788,77078245453455433774923926),(1793,2535563671855448907461402672087084),(1799,12986944719391476154397),(1810,15237582624165481340969),(1817,1720444884227940439)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2614025 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xbc3f985611181 0x78c5038900805f 0x187c28e87731176 0xd84023855d0bf2) (w 0xbac279800f14b6 0xde421382c31182 0xda017c007005e 0x170c13d863b13c2)) (q (w 0x145c62086650c32 0x13cc339831f008e 0x12e40487f305d6 0x5443db805b1469) (w 0x314c2d580cf0422 0x20f403f80ff006a 0x25c45984b71346 0x230417584f3008e))) (q (q (w 0xde402582c31172 0x109c017817d0302 0x14402987610092 0x2012017c271000e) (w 0x24d42b080338066 0x1c0288053005e 0x28f402a80b6805f 0x13cc1bc84270302)) (q (w 0x1fc41618892806b 0xbc45288a9006a 0x144003876100a6 0xd60378d22805f) (w 0x109c1bc80dd03c6 0x1e6c68385848093 0x147445d833f140e 0x16b42d587730ef2)))) (q (q (q (w 0x157402385f90c3e 0x13cc007836114b6 0x1243fa880905d6 0x32ba007c42706f2) (w 0x1a92007c00f0302 0x60406e806f06a6 0x24d4402800703c6 0x14c0178007001e)) (q (w 0x1c01782b300a2 0xbe6e781e2801f 0xc40f8069102d 0xb0c40b4047800e) (w 0x1c00780470fce 0x23ac2b087f8801f 0x206c0038003001a 0x36007805111ee))) (q (q (w 0x226400382af1161 0x242a006c00f001a 0xc16088ed009a 0x1a006c00d000e) (w 0x36006800f8b22 0x202a023c1e91001 0x42024c8c30586 0xc1c5ba8279033a)) (q (w 0xe5c42b87050612 0x4613881cb1c4a 0x1cb420181a31155 0xce42b685d70a2e) (w 0x76c0658899169e 0x141c4c7812d0046 0x14c3418015095e 0x1c006854d193a))))) (q (q (q (q (w 0x229401688bc8097 0x15340038c9d0096 0x255441d404b801a 0x1360848c530e0a) (w 0x15c42b985050509 0x226c2578281064e 0xcec08387d50076 0xde43448025007a)) (q (w 0x228444c889300de 0x1d8406e854d009a 0x78c175800700a6 0x12e00680070096) (w 0x1cb42eb817d0601 0x2b2403788db05c2 0x22c445c88bd04ea 0xe428384af115a))) (q (q (w 0x1a0c64e898f002a 0xaa01cc12d0a9a 0x6bc0b1874506ae 0x1a5c01a8ba10472) (w 0x15ac3a58419064e 0x145c29184db09f2 0xde4201841d0126 0x1bc01281070206)) (q (w 0xae25782eb01ba 0x19c40d183271379 0x64c257802b1186 0x41c3eb803b1166) (w 0x1bc1bc8025007a 0xabc45688b11172 0x14c01c82eb0046 0x12c0cc800701ba)))) (q (q (q (w 0x102012c00d000e 0x153464e82c30196 0x12400888bc8057 0x15cc28b8c750f9e) (w 0x1fcc0a4801d0ada 0x25cc4e6802b1126 0x400a84af0a0e 0xc64e898f0fa2)) (q (w 0x1c02387f50a9a 0x1f3414080168003 0x441e78b910a2e 0x9f2008c7f50a9a) (w 0x3fc4eb853b063e 0x25c419a85d6802f 0x122c00584db0a2e 0x17e42ff8a930c76))) (q (q (w 0xdc5b280cf0b86 0x25743c3876718a6 0x1c4c38b871913ea 0x1240d180171076) (w 0x11c25780230022 0x1fe41bc868905d6 0x1c00187ed0586 0x4454187fa8023)) (q (w 0x1c16187f104e2 0x9400080030fda 0xa644b24011801a 0x22ea00ec5c512fa) (w 0x38cc5d886390a4a 0x1aac4be87bd1262 0x9c467382890e0a 0x23c2011c61b0b8a)))))) (q (q (q (q (q (w 0x1e2c06b80e7060e 0x2ad40118dc119ce 0x72c1bc82eb0c36 0x352c3578d8c8047) (w 0x232015c955140e 0x2940898151086e 0x11e201ac18f141a 0xd4204836f12ce)) (q (w 0x14dc33884bd141a 0x314c0678a930016 0x19c40d1802b0e0a 0x1fd44e680230092) (w 0x22c41bc82eb008e 0x1fcc25e80030fda 0x8e0068007004a 0x9c40118a831165))) (q (q (w 0xc3f680111126 0x32bc00680250002 0x3c00380250066 0x78c6e784fc8003) (w 0xb0c3f382af102a 0x205c0038003103e 0x162c00340018002 0x14d459040018002)) (q (w 0x1e00a89068007 0x3633c831f18e5 0x282c5ea82270de5 0x142c16c400f9c1e) (w 0x5600388fc8023 0x23d2011c0011731 0x22fa012c0011732 0xae00082b71732)))) (q (q (q (w 0x162c49a882b0f49 0x3274015880908ae 0x12740f1859111ee 0x3dc09740359272) (w 0xe60f188be806f 0xe401dc0010179 0xf6032882e8073 0x22f2020c02b0fe5)) (q (w 0x115c54e8c190f4a 0x227a025c49d0b16 0xf445b404d8552 0xd402088bf0096) (w 0x2e1c24b403d8072 0x7542ec85f704a2 0x7ac3ab87210372 0x4c4f680110c0e))) (q (q (w 0x19ec11180211942 0x417d84570b66 0xe401e803104fe 0xf411e8001006a) (w 0x373c45340358002 0x8fc067857c807b 0x182428f81810e42 0x136c49d88290c0e)) (q (w 0x845be801313da 0xc447a85b30cf6 0x4027891f05f6 0x2cec04c803c8027) (w 0x1e444e0893b16da 0x130c01d80131266 0x22fc17d804f123e 0x24e401888f51226))))) (q (q (q (q (w 0x401a802b100e 0x4a010c1e30027 0xaa40f8403d964a 0x202401a87d1007a) (w 0x401080130056 0x12e3c889ca807b 0x44b98291169d 0x162c0258804809f)) (q (w 0x13c160802b0fa2 0x2e3401a803d0026 0xa72015c0010056 0xaa458d404b92de) (w 0x13c23280010096 0x373c15488a48097 0x146000851f0806 0x12c0288dcf0099))) (q (q (w 0x1f4401580210b16 0xf4009804f006a 0x265400840218002 0x19a44588657063e) (w 0x46000859111f2 0x109c4fd8a691125 0x189415488a5102a 0x162c01781e3101e)) (q (w 0xac010801106f2 0x4c01a87d1007a 0xbc44f404b8002 0x44027804b0552) (w 0x1f4401e802b0042 0x460008013006a 0x445f82b7100d 0x8600080368027)))) (q (q (q (w 0x6a2015c0bd117d 0x552017c93b170e 0xc144ce8535170e 0x401540358a9a) (w 0x1e4c5eb894c8057 0x4a446986ef0ef6 0xa5c3b0813f11c6 0x40e5818100de)) (q (w 0x10a43818258806f 0x79c2ae800f0416 0x1bb43bf808911aa 0x1b1c3658a0712fa) (w 0x1bc14b87610d82 0x4f2007c1cb0302 0x604037800f006e 0x181c3b7400f89e6))) (q (q (w 0x91c315800b1846 0x19dc18f85d5137e 0x22fc007893b0002 0x20a449480111266) (w 0xac01888f50026 0x1bc46bc400b8002 0x1dfc1be802716e2 0x298c66c8aa7115e)) (q (w 0x1d840e5800b084e 0xac47a806f052e 0x13cc00981810062 0x244c00088290022) (w 0x8cc5f689328017 0x126430d88bf006a 0xac008802f0396 0x247c24c80210062))))))) (q (q (q (q (q (q (w 0x373c00089130016 0x4c015803111ea 0x2e00080590002 0x3d411680b91921) (w 0x30aa013c001022a 0x115c017c0ab0242 0x8f401387f28063 0xc402440278002)) (q (w 0x4c42c58033004e 0x78c2c880210022 0x2a013c0010016 0x117c11640318b16) (w 0x346c01387ec8067 0x2a013c00b08c2 0x1644005403583c6 0xf611e88b0806f))) (q (q (w 0x3c413404b8002 0x12c22b802f124a 0x2c2c8849d0042 0xbc48e400f8022) (w 0x12740108457001e 0x3e008800b0b22 0xe11e87490005 0x2c24e8021001e)) (q (w 0x8f435d400f8002 0x15340fa8bcf1086 0x4400585910c62 0x22da007c001001e) (w 0xa008c001047a 0x4005849d0042 0xc00780108007 0x2c01a8031004e)))) (q (q (q (w 0x3e11e88928007 0xe000800b0006 0x22d4000823d0015 0xde443c40038006) (w 0x864aa8d268023 0x19c0f280290739 0x304a013c73b0dce 0x1fca014c001047a)) (q (w 0xa4005402f847a 0x373c01b803c8053 0xd400180290016 0x4005800f0002) (w 0xe000800b0552 0x1a0c49c80091225 0x260008003120a 0x1b0c00d82ed0569))) (q (q (w 0x5ea005c18109da 0xc30581ab02c2 0xcbc0c4400f8002 0x23d400789390016) (w 0x22fc0c0893314a2 0x4b400189051b7a 0x1d8400988a71052 0x244c08482628017)) (q (w 0x2c140e489b4801f 0x2a9c36183f7138e 0x624197806f047e 0x24ec0048a5111ea) (w 0x13b449989290016 0xc4828dbd0302 0x4c4538829025a 0x4e40a386ac8013))))) (q (q (q (q (w 0x9cc09681be8017 0xe9c24b401b8026 0x145c0db40298922 0x72c00580ff0052) (w 0xc48286110b8a 0xe0c2d087728053 0x1a545eb8737057e 0x1484080810511a6)) (q (w 0x17140e581b70016 0x13b41c989290032 0x2e0c08003120a 0xccc2de86f501a1) (w 0x417d800303be 0x145c2e281b68063 0x8b4063803102ea 0xa545a3800b170e))) (q (q (w 0xbec0c0854d0052 0x24ec36287e30322 0x20a4276891316c2 0x4b400189051b7a) (w 0x1140ea40318002 0x145c0bc809f0136 0x77c5c385c5036e 0x24ec01881b9037a)) (q (w 0x244c00d8b610322 0x1f8c0c086831272 0x36f441484ed0d8a 0x9cc0968003120a) (w 0x1d8400988a70012 0xc145fc401b8002 0x7241a5403182ea 0x2fbc1e4848d0b96)))) (q (q (q (w 0x145c5b7894d198a 0xd60c084ed1252 0x2e1c07d80c70061 0x604014800b052a) (w 0x24146de882909da 0x423f812d0006 0x26c066822c8017 0x2e1c1a18179040a)) (q (w 0x6e40de829303be 0x1b143f181910016 0x24146de882909da 0x2e000812d0006) (w 0xd400582e10785 0x1534328861b0d1a 0x18c427681810bca 0x20a40968dbd117e))) (q (q (w 0x1dba005c003120a 0x18240fc82370542 0x33546fc8abd1776 0x4e407f8179013e) (w 0x24ec0b98547063e 0x6042f2847f0016 0x24a400d88bf0322 0x1b143f18761114e)) (q (w 0x241441484ed1b7a 0x4c09682730006 0x60400780010012 0xc48280131052) (w 0x13b4074400b914e 0xac03788291b7a 0xc4828013025a 0x26004800b11ea)))))) (q (q (q (q (q (w 0x78c004400b8b16 0x411e88bc801f 0x22005c0090016 0x325200dc0011732) (w 0xa62a382431932 0x6c015c001005d 0x8f4459401b8012 0x29c2017c0010006)) (q (w 0x205c45880df09da 0x411e4031953a 0x164411e8030806b 0x240078001005e) (w 0xbe2004c01b0016 0x40d9400b8002 0x6e0008634801f 0x45a017c0011a05))) (q (q (w 0x415e40318002 0xf600082a8806f 0x201a000c001056d 0x8c49940458b16) (w 0x162c48f404d900a 0x42c588be809f 0x2472022c04d008a 0x23d2026c009009e)) (q (w 0x133a027c9131b9e 0x23540f3817f1256 0x1b2c3788a07065e 0x9dc5fe875d0ea6) (w 0x1bc494829b0c06 0xba028c8f50396 0x1e3c1ad80d50dc6 0x271c37686c908de)))) (q (q (q (w 0x1bc38987170e32 0x5fc002802e80a7 0x82c34d8b8f0dbe 0x72c03788d503ce) (w 0x17fc12e89b4800b 0x281c3648bfd0f1e 0x1ba437386ef138e 0x1441838309000a)) (q (w 0x20a46de84f700a6 0x24e449487610396 0x22fc4f188f5005a 0x2414022812d0312) (w 0x16026858b0006 0x83c132800b16f1 0x22fc002893b0a66 0x3142002c04d0b16))) (q (q (w 0x22fc45a81e31b9e 0x163401a804e8017 0x114002800b0076 0x22f401a8932800b) (w 0x162c4534005800a 0x247a002c005114a 0x2e00488b7006a 0xee70188bb0419)) (q (w 0x102012c0250ff1 0xde0058037005a 0x18041b98bad0255 0x27a2020c5850b12) (w 0x4fc56a817d064e 0x1043c586cb0de2 0x4b429a881701be 0x72c33e8c970946))))) (q (q (q (q (w 0x171401688b100de 0x25e401688bf0b22 0x240018037002a 0x2c01c80050bca) (w 0xb60768020802b 0xde45980351209 0x201a020c001071d 0xae01280410056)) (q (w 0x50401080a90b11 0x11b2020c5c5140e 0x18c1ae85c108a2 0x64019404580ba) (w 0x1b9c3a98045005e 0x1cd439c86df0082 0x1bf437d869b0b56 0x11fc3b089750c6e))) (q (q (w 0x72c4098309060e 0x14d425089290c36 0x13dc0968dbd10a2 0xe401585c51052) (w 0xdc00a800511ea 0x3b2015c0030016 0xac3d88993140e 0x72c47a84a10a6a)) (q (w 0xe400580050b8a 0xac01a8c188057 0x1401c828f0057 0xb6503802c805f) (w 0x1b841168019001d 0x94c3b6819316ba 0x1b9c46a8af715aa 0x117c00f87f3005a)))) (q (q (q (w 0x128c01a88b90a6a 0x2fe41828307005e 0x2c2f281cb0b8a 0xac1c980150c36) (w 0x2412007c039000a 0x5600188e90b22 0xfa00cc1e301c5 0x171400fc0210ea6)) (q (w 0x201c48981090396 0x6400a88bf0002 0x62c88005001e 0x6000804b11e9) (w 0x1e5445d803b0c6d 0x740e783070f62 0xde45a083c50a46 0x186c2e280610806))) (q (q (w 0x24a40848c59089a 0x4c489824d120a 0x3c00287610006 0x660f180158002) (w 0x3c3f68683000d 0x2642003c0030016 0xf3c00e8027060e 0x72c1bc801117f2)) (q (w 0x543f68761008e 0x186c00780010032 0x1fb46e78005000e 0x6000800f0032) (w 0x24ec47a84a10085 0x1e0048001123e 0x1c1c9827f0071 0x7a003c0050bca)))))))) (q (q (q (w 0x72c45f800d0b86 0x244c0848039120a 0x247c003893b0026 0x1e00180090002) (w 0x1c01a8009116d 0x1c00080488017 0x144c0dd822c801b 0xa422f8145163a)) (q (w 0x4461400f8062 0x3a000c007006a 0x68c33884a30006 0x14cc05180050bca) (w 0x1c00585910e66 0x5c3f940018002 0x8c2c880250022 0xb043f6800d0ce2))) (q (w 0xe400285e50012 0x22c2001c001000e 0x164401a88b51b9e 0xe400380010006) (w 0x229c01a88928003 0x6c45f40018002 0x401e8001052e 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h32 h44 h51 h58 h59 h64 h78 h79 h92 h114 h115 h116 h122 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2614025 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3934,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1066 85),(R u37 Z1974 37),(R u57 Z2927 57)⟩,⟨⟨Z180,Z4039,Z180,Z180⟩,Z1282,Z2188,Z3304⟩,⟨⟨Z515,Z4119,Z515,Z515⟩,(R Z1547 u78 78),Z2358,Z3547⟩,⟨Z790,(R u51 Z1785 51),(R u51 Z2610 51),Z3784⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3952 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1110 85),Z2020,(R u57 Z3117 57)⟩,⟨⟨(R u79 Z335 79),Z4059,(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R Z1366 u28 28) u59 59),Z2254,Z3328⟩,⟨⟨(R u79 Z551 79),Z4139,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1592,Z2390,Z3603⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z1844 u44 44) u52 52),(R u37 (R u21 Z2720 21) 37),Z3832⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3993,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1167 85),Z2054,Z3193⟩,⟨⟨(R u1 Z421 1),(R Z4077 u32 32),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u92 Z1438 92),Z2273,Z3432⟩,⟨(R u92 Z594 92),(R u92 Z1651 92),(R u79 Z2424 79),Z3656⟩,⟨Z936,(R u101 Z1896 101),Z2803,Z3881⟩⟩,⟨⟨⟨Z151,Z4021,Z151,Z151⟩,Z1219,Z2117,(R Z3259 u123 123)⟩,⟨⟨Z473,Z4099,Z473,Z473⟩,Z1500,Z2333,Z3491⟩,⟨Z681,Z1749,Z2463,Z3718⟩,⟨Z995,(R u101 Z1934 101),(R Z2855 u115 115),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3938,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1076,(R u101 Z1987 101),(R u121 Z2940 121)⟩,⟨⟨Z186,Z4045,Z186,Z186⟩,(R (R Z1311 u28 28) u58 58),(R (R Z2195 u44 44) u59 59),Z3309⟩,⟨⟨Z522,Z4123,Z522,Z522⟩,Z1571,Z2369,Z3566⟩,⟨(R (R Z801 u15 15) u32 32),Z1800,(R (R (R u51 Z2619 51) u52 52) u59 59),Z3791⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3958 u60 60) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1129,Z2029,(R u121 Z3138 121)⟩,⟨⟨(R Z349 u69 69),Z4063,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u92 Z1424 92),Z2258,Z3338⟩,⟨⟨Z558,(R Z4156 u60 60),Z558,Z558⟩,(R u79 Z1598 79),(R Z2408 u15 15),Z3611⟩,⟨(R u85 (R u65 Z875 65) 85),(R u116 Z1854 116),Z2753,Z3854⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4000,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1180,Z2061,(R Z3206 u122 122)⟩,⟨⟨(R u65 Z443 65),Z4081,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u92 Z1442 92),(R u37 Z2285 37),Z3437⟩,⟨(R u92 Z603 92),(R u37 (R u1 Z1672 1) 37),(R u79 Z2428 79),Z3663⟩,⟨Z944,Z1905,(R u51 Z2813 51),Z3885⟩⟩,⟨⟨⟨Z158,Z4025,Z158,Z158⟩,Z1226,(R (R Z2140 u44 44) u58 58),Z3291⟩,⟨⟨Z478,Z4103,Z478,Z478⟩,Z1518,Z2340,Z3509⟩,⟨Z693,(R u114 Z1755 114),Z2482,Z3724⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1938 101),(R (R Z2880 u52 52) u64 64),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3943 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1081 21),(R u101 Z1997 101),(R u121 Z2944 121)⟩,⟨⟨Z286,Z4049,Z286,Z286⟩,(R u92 Z1326 92),(R Z2219 u123 123),Z3317⟩,⟨⟨(R Z538 u15 15),Z4129,(R Z538 u15 15),(R Z538 u15 15)⟩,(R u79 Z1582 79),(R Z2379 u78 78),Z3572⟩,⟨(R u79 Z811 79),(R Z1817 u115 115),(R u116 (R u114 Z2687 114) 116),Z3817⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3982,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1140 21),Z2043,Z3158⟩,⟨⟨Z395,(R Z4067 u32 32),Z395,Z395⟩,(R u92 Z1429 92),Z2262,Z3372⟩,⟨⟨Z567,Z4161,Z567,Z567⟩,(R u92 Z1638 92),Z2413,Z3635⟩,⟨(R Z906 u50 50),(R u37 Z1879 37),(R Z2778 u50 50),Z3873⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4011 u60 60),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1194,(R u57 Z2074 57),Z3211⟩,⟨⟨Z460,Z4085,Z460,Z460⟩,(R u21 Z1449 21),(R u101 Z2304 101),Z3451⟩,⟨Z613,(R u101 (R u65 Z1698 65) 101),Z2444,Z3680⟩,⟨(R u51 Z956 51),(R u37 Z1909 37),(R u51 Z2824 51),Z3900⟩⟩,⟨⟨⟨Z163,(R Z4031 u60 60),Z163,Z163⟩,(R u57 Z1239 57),Z2150,Z3296⟩,⟨⟨Z495,Z4109,Z495,Z495⟩,(R Z1524 u32 32),Z2344,Z3515⟩,⟨(R u79 Z771 79),Z1760,Z2486,Z3756⟩,⟨(R u21 Z1046 21),Z1957,(R (R Z2884 u52 52) u64 64),Z3924⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3948 u78 78),Z35,Z35⟩,(R u85 Z1105 85),Z2011,Z3105⟩,⟨⟨Z300,Z4053,Z300,Z300⟩,Z1358,Z2250,Z3322⟩,⟨⟨(R u79 Z544 79),Z4135,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1586,Z2383,Z3578⟩,⟨Z822,Z1831,Z2700,Z3828⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3987 u32 32),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1157 85),Z2047,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z404,(R Z4073 u32 32),Z404,Z404⟩,(R u92 Z1433 92),Z2266,Z3403⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4165 u60 60),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u92 Z1644 92),(R u79 Z2417 79),Z3651⟩,⟨(R u114 Z927 114),(R u101 Z1891 101),Z2794,Z3877⟩⟩,⟨⟨⟨Z139,Z4017,Z139,Z139⟩,(R Z1206 u32 32),(R u121 Z2096 121),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z469,Z4095,Z469,Z469⟩,(R u85 Z1475 85),Z2325,Z3458⟩,⟨(R u79 Z657 79),Z1723,(R Z2459 u64 64),Z3712⟩,⟨(R Z985 u115 115),(R u37 Z1913 37),Z2842,Z3905⟩⟩,⟨⟨⟨Z176,(R Z4035 u32 32),Z176,Z176⟩,(R u57 Z1251 57),(R Z2167 u122 122),Z3300⟩,⟨⟨(R Z506 u78 78),Z4113,(R Z506 u78 78),(R Z506 u78 78)⟩,Z1537,Z2349,Z3522⟩,⟨(R u79 Z775 79),(R u51 Z1773 51),(R u116 (R u114 Z2579 114) 116),Z3761⟩,⟨(R u85 Z1061 85),(R u37 Z1961 37),(R u57 Z2923 57),Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3935,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1068 85),Z1983,(R u57 Z2928 57)⟩,⟨⟨Z182,Z4040,Z182,Z182⟩,Z1288,(R (R Z2191 u44 44) u59 59),Z3305⟩,⟨⟨Z516,Z4120,Z516,Z516⟩,(R Z1551 u78 78),Z2361,Z3550⟩,⟨Z792,Z1787,(R (R (R u51 Z2615 51) u52 52) u59 59),Z3786⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3955 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1111 85),Z2022,(R u57 Z3118 57)⟩,⟨⟨Z336,Z4060,Z336,Z336⟩,(R u92 Z1373 92),Z2255,Z3331⟩,⟨⟨Z554,Z4140,Z554,Z554⟩,(R u79 Z1595 79),Z2394,Z3608⟩,⟨(R u85 (R u65 Z862 65) 85),Z1846,(R u101 (R u85 Z2736 85) 101),Z3833⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3994,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1168 85),Z2055,Z3194⟩,⟨⟨Z429,(R Z4078 u32 32),Z429,Z429⟩,(R u92 Z1439 92),Z2274,Z3433⟩,⟨(R u92 Z597 92),Z1656,Z2425,Z3658⟩,⟨Z941,(R u101 Z1898 101),Z2806,Z3882⟩⟩,⟨⟨⟨Z155,Z4022,Z155,Z155⟩,Z1222,Z2122,(R Z3260 u123 123)⟩,⟨⟨Z474,Z4100,Z474,Z474⟩,Z1506,Z2335,Z3495⟩,⟨Z686,(R u114 Z1750 114),Z2466,Z3719⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1935 101),(R Z2858 u115 115),(R Z3915 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3939,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1077 21),(R u101 Z1988 101),(R u121 Z2941 121)⟩,⟨⟨Z188,Z4046,Z188,Z188⟩,(R (R Z1312 u28 28) u58 58),(R Z2196 u59 59),Z3310⟩,⟨⟨Z528,Z4124,Z528,Z528⟩,(R (R Z1574 u15 15) u32 32),Z2372,Z3568⟩,⟨(R u79 Z808 79),Z1809,(R u116 (R u114 Z2684 114) 116),Z3792⟩⟩,⟨⟨⟨Z61,(R Z3959 u78 78),Z61,Z61⟩,(R u21 Z1130 21),Z2030,(R u121 Z3143 121)⟩,⟨⟨Z366,Z4064,Z366,Z366⟩,(R u92 Z1425 92),Z2259,Z3339⟩,⟨⟨Z562,(R Z4157 u60 60),Z562,Z562⟩,(R u79 Z1599 79),Z2409,Z3613⟩,⟨Z883,Z1862,Z2767,Z3861⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4007,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1182,Z2064,(R Z3207 u122 122)⟩,⟨⟨(R u65 Z449 65),Z4082,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u92 Z1444 92),(R u37 Z2287 37),Z3439⟩,⟨(R u92 Z605 92),(R u37 (R u1 Z1677 1) 37),Z2429,Z3665⟩,⟨(R u51 Z945 51),(R u37 Z1906 37),Z2814,Z3886⟩⟩,⟨⟨⟨Z159,Z4028,Z159,Z159⟩,Z1228,(R (R Z2141 u44 44) u58 58),Z3292⟩,⟨⟨Z479,Z4104,Z479,Z479⟩,Z1519,Z2341,Z3510⟩,⟨Z694,Z1756,Z2483,Z3742⟩,⟨(R u116 (R u92 Z1030 92) 116),(R u101 Z1939 101),(R (R Z2881 u52 52) u64 64),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3944 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1082 21),(R u101 Z1998 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z289,(R Z4050 u32 32),Z289,Z289⟩,(R u92 Z1328 92),(R Z2220 u123 123),Z3318⟩,⟨⟨(R u79 Z539 79),(R Z4130 u60 60),(R u79 Z539 79),(R u79 Z539 79)⟩,Z1583,(R Z2380 u78 78),Z3574⟩,⟨(R u79 Z812 79),Z1818,(R u116 (R u114 Z2688 114) 116),Z3823⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3983,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1142 21),Z2044,Z3168⟩,⟨⟨Z400,(R Z4068 u32 32),Z400,Z400⟩,(R u92 Z1430 92),Z2263,Z3375⟩,⟨⟨Z576,(R Z4162 u60 60),Z576,Z576⟩,(R u92 Z1639 92),Z2414,Z3637⟩,⟨(R Z908 u50 50),(R u37 (R Z1888 u5 5) 37),(R u114 Z2790 114),Z3874⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4012 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1195,(R u57 Z2076 57),Z3231⟩,⟨⟨Z462,Z4086,Z462,Z462⟩,(R u21 Z1452 21),(R u101 Z2311 101),Z3452⟩,⟨Z618,(R u101 (R u65 Z1703 65) 101),(R (R Z2456 u44 44) u64 64),Z3707⟩,⟨Z957,(R u37 Z1910 37),Z2826,Z3901⟩⟩,⟨⟨⟨Z172,Z4032,Z172,Z172⟩,(R u57 Z1242 57),Z2161,Z3297⟩,⟨⟨Z500,Z4110,Z500,Z500⟩,Z1527,Z2345,Z3517⟩,⟨(R u79 Z772 79),Z1765,Z2487,Z3758⟩,⟨(R u21 Z1050 21),Z1958,(R (R Z2885 u52 52) u64 64),(R Z3925 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3949 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1106 85),Z2016,(R u57 Z3106 57)⟩,⟨⟨(R u79 Z331 79),Z4054,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R Z1363 u28 28) u59 59),Z2251,Z3323⟩,⟨⟨(R u79 Z545 79),Z4136,(R u79 Z545 79),(R u79 Z545 79)⟩,(R u79 Z1587 79),Z2385,Z3579⟩,⟨Z823,(R (R Z1839 u44 44) u52 52),(R u37 (R u21 Z2710 21) 37),Z3829⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3988 u32 32),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1158 85),Z2048,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z405,(R Z4074 u32 32),Z405,Z405⟩,(R u92 Z1435 92),Z2267,Z3417⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4166 u60 60),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1647,(R u79 Z2418 79),Z3652⟩,⟨(R u114 Z928 114),(R u101 Z1892 101),(R u114 Z2796 114),Z3878⟩⟩,⟨⟨⟨Z141,Z4018,Z141,Z141⟩,Z1213,(R u121 Z2100 121),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z470,Z4096,Z470,Z470⟩,(R u85 Z1487 85),Z2329,Z3470⟩,⟨(R u79 Z660 79),Z1727,(R (R Z2460 u44 44) u64 64),Z3713⟩,⟨Z989,(R u37 Z1915 37),Z2852,Z3906⟩⟩,⟨⟨⟨Z177,Z4036,Z177,Z177⟩,(R u121 Z1268 121),(R Z2168 u122 122),Z3301⟩,⟨⟨(R Z507 u78 78),Z4114,(R Z507 u78 78),(R Z507 u78 78)⟩,Z1539,Z2351,Z3524⟩,⟨(R u79 Z776 79),Z1774,(R u116 (R u114 Z2580 114) 116),Z3762⟩,⟨(R u85 Z1062 85),(R u37 Z1969 37),(R u57 Z2924 57),Z3929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3936,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1069 85),(R u101 Z1985 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z183,Z4041,Z183,Z183⟩,(R Z1309 u28 28),(R (R Z2193 u44 44) u59 59),Z3306⟩,⟨⟨Z520,(R Z4121 u60 60),Z520,Z520⟩,Z1553,Z2366,Z3563⟩,⟨Z795,Z1796,(R (R (R u51 Z2616 51) u52 52) u59 59),Z3787⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3956 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1112 85),Z2025,(R u121 Z3132 121)⟩,⟨⟨(R u79 Z344 79),Z4061,(R u79 Z344 79),(R u79 Z344 79)⟩,(R Z1393 u123 123),Z2256,Z3333⟩,⟨⟨(R u79 Z556 79),Z4154,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u79 Z1596 79),Z2399,Z3609⟩,⟨(R u85 (R u65 Z868 65) 85),(R u116 Z1847 116),(R u101 (R u85 Z2742 85) 101),Z3835⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3996,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1170 85),Z2057,Z3204⟩,⟨⟨(R u65 Z434 65),Z4079,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u92 Z1440 92),Z2276,Z3434⟩,⟨(R u92 Z599 92),Z1659,(R u79 Z2426 79),Z3660⟩,⟨Z942,(R u101 Z1901 101),(R u51 Z2811 51),Z3883⟩⟩,⟨⟨⟨Z156,Z4023,Z156,Z156⟩,Z1223,Z2135,(R Z3262 u123 123)⟩,⟨⟨Z475,Z4101,Z475,Z475⟩,Z1507,Z2336,Z3505⟩,⟨Z687,(R u114 Z1752 114),Z2472,Z3721⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1936 101),Z2859,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3941 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1078 21),(R u101 Z1995 101),(R u121 Z2942 121)⟩,⟨⟨Z190,(R Z4047 u60 60),Z190,Z190⟩,(R Z1313 u58 58),Z2203,Z3311⟩,⟨⟨Z532,Z4127,Z532,Z532⟩,(R (R Z1577 u15 15) u32 32),(R Z2377 u78 78),Z3569⟩,⟨(R u79 Z809 79),(R Z1814 u115 115),(R u116 (R u114 Z2685 114) 116),Z3810⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3960 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1131 21),Z2031,(R u121 Z3144 121)⟩,⟨⟨Z378,(R Z4065 u32 32),Z378,Z378⟩,(R u92 Z1426 92),Z2260,Z3341⟩,⟨⟨Z565,Z4158,Z565,Z565⟩,(R u92 Z1633 92),Z2411,Z3620⟩,⟨Z894,Z1866,Z2768,Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4008,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1188,(R u57 Z2067 57),(R Z3209 u122 122)⟩,⟨⟨Z455,Z4083,Z455,Z455⟩,(R u92 Z1445 92),(R u37 Z2291 37),Z3445⟩,⟨(R u92 Z610 92),(R u37 (R u1 Z1678 1) 37),Z2435,Z3668⟩,⟨(R u51 Z946 51),(R u37 Z1907 37),Z2815,Z3895⟩⟩,⟨⟨⟨Z160,Z4029,Z160,Z160⟩,Z1230,(R Z2142 u58 58),Z3293⟩,⟨⟨Z484,Z4105,Z484,Z484⟩,Z1520,Z2342,Z3512⟩,⟨Z697,(R u114 Z1757 114),Z2484,Z3746⟩,⟨(R u116 (R u92 Z1033 92) 116),(R u101 Z1940 101),(R Z2882 u52 52),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3945 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1086 21),(R u101 Z2000 101),(R u116 (R u92 Z3096 92) 116)⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z4051,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,(R Z1339 u122 122),(R Z2221 u123 123),Z3319⟩,⟨⟨Z542,Z4131,Z542,Z542⟩,Z1584,(R Z2381 u78 78),Z3575⟩,⟨(R u79 Z813 79),Z1819,(R u116 (R u114 Z2689 114) 116),Z3826⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3984,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1144 21),Z2045,Z3178⟩,⟨⟨Z401,(R Z4069 u32 32),Z401,Z401⟩,(R u92 Z1431 92),Z2264,Z3380⟩,⟨⟨(R Z586 u28 28),Z4163,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1642,(R u79 Z2415 79),Z3641⟩,⟨(R u114 Z922 114),(R u101 Z1889 101),(R u114 Z2791 114),Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4014,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1201,(R u57 Z2080 57),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z463,Z4092,Z463,Z463⟩,(R u21 Z1462 21),(R u101 Z2313 101),Z3454⟩,⟨(R (R Z644 u5 5) u15 15),(R u101 (R u65 Z1704 65) 101),(R Z2457 u44 44),Z3708⟩,⟨Z979,(R u37 Z1911 37),Z2840,Z3902⟩⟩,⟨⟨⟨Z173,Z4033,Z173,Z173⟩,(R u57 Z1245 57),(R Z2164 u122 122),Z3298⟩,⟨⟨Z501,(R Z4111 u60 60),Z501,Z501⟩,Z1530,Z2346,Z3519⟩,⟨(R u79 Z773 79),Z1770,Z2488,Z3759⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1959 37),(R u116 Z2897 116),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3950 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1107 85),Z2017,(R u57 Z3111 57)⟩,⟨⟨Z332,Z4055,Z332,Z332⟩,(R (R Z1364 u28 28) u59 59),Z2252,Z3325⟩,⟨⟨Z547,Z4137,Z547,Z547⟩,Z1588,Z2387,Z3598⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1842 u44 44) u52 52),(R u37 (R u21 Z2716 21) 37),Z3830⟩⟩,⟨⟨⟨Z87,Z3991,Z87,Z87⟩,(R u85 Z1159 85),Z2051,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z406,(R Z4075 u32 32),Z406,Z406⟩,(R u92 Z1436 92),Z2268,Z3427⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4167,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1648,Z2420,Z3653⟩,⟨(R u114 Z929 114),(R u101 Z1894 101),(R u114 Z2797 114),Z3879⟩⟩,⟨⟨⟨Z149,(R Z4019 u32 32),Z149,Z149⟩,Z1216,(R u121 Z2102 121),(R Z3237 u59 59)⟩,⟨⟨Z471,(R Z4097 u60 60),Z471,Z471⟩,(R u85 Z1490 85),Z2330,Z3471⟩,⟨(R (R Z669 u69 69) u78 78),(R Z1735 u50 50),(R (R Z2461 u44 44) u64 64),Z3715⟩,⟨Z990,(R u101 Z1932 101),(R Z2853 u115 115),Z3907⟩⟩,⟨⟨⟨Z178,Z4037,Z178,Z178⟩,(R u121 Z1271 121),(R Z2169 u122 122),Z3302⟩,⟨⟨(R Z510 u78 78),Z4115,(R Z510 u78 78),(R Z510 u78 78)⟩,Z1541,Z2353,Z3525⟩,⟨Z777,(R u51 Z1775 51),(R u116 (R u114 Z2583 114) 116),Z3763⟩,⟨(R u85 Z1064 85),(R u37 Z1971 37),(R u57 Z2925 57),Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3937 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1986 101),(R u121 Z2939 121)⟩,⟨⟨Z185,Z4044,Z185,Z185⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2194 u44 44) u59 59),Z3307⟩,⟨⟨Z521,Z4122,Z521,Z521⟩,Z1566,Z2367,Z3564⟩,⟨(R (R Z798 u15 15) u32 32),Z1798,(R (R (R u51 Z2618 51) u52 52) u59 59),Z3789⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3957 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1128,Z2028,(R u121 Z3137 121)⟩,⟨⟨(R u79 Z346 79),(R Z4062 u60 60),(R u79 Z346 79),(R u79 Z346 79)⟩,(R u92 Z1421 92),Z2257,Z3337⟩,⟨⟨(R u79 Z557 79),Z4155,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1597,(R Z2406 u15 15),Z3610⟩,⟨(R u85 (R u65 Z873 65) 85),(R u116 Z1852 116),(R u101 (R u85 Z2746 85) 101),Z3841⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3998,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1171 85),Z2060,(R Z3205 u122 122)⟩,⟨⟨(R u65 Z437 65),Z4080,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u92 Z1441 92),(R u37 Z2278 37),Z3436⟩,⟨(R u92 Z601 92),(R u37 (R u1 Z1666 1) 37),(R u79 Z2427 79),Z3661⟩,⟨(R u51 Z943 51),(R u101 (R Z1904 u69 69) 101),(R u51 Z2812 51),Z3884⟩⟩,⟨⟨⟨Z157,Z4024,Z157,Z157⟩,Z1225,(R (R Z2138 u44 44) u58 58),(R Z3263 u123 123)⟩,⟨⟨Z476,Z4102,Z476,Z476⟩,Z1517,Z2339,Z3508⟩,⟨Z689,Z1753,Z2478,Z3722⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1937 101),Z2862,(R Z3918 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3942 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1080 21),(R u101 Z1996 101),(R u121 Z2943 121)⟩,⟨⟨(R Z270 u5 5),Z4048,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1314 u28 28) u58 58),(R Z2217 u123 123),Z3312⟩,⟨⟨(R Z534 u15 15),Z4128,(R Z534 u15 15),(R Z534 u15 15)⟩,Z1580,(R Z2378 u78 78),Z3570⟩,⟨(R u79 Z810 79),(R Z1815 u115 115),(R u116 (R u114 Z2686 114) 116),Z3816⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3981,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1133 21),Z2042,Z3155⟩,⟨⟨Z379,(R Z4066 u32 32),Z379,Z379⟩,(R u92 Z1427 92),Z2261,Z3351⟩,⟨⟨Z566,Z4159,Z566,Z566⟩,(R u92 Z1637 92),(R u79 Z2412 79),Z3632⟩,⟨Z897,(R u37 Z1875 37),(R Z2776 u50 50),Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4010,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1189,(R u57 Z2070 57),(R Z3210 u122 122)⟩,⟨⟨Z459,Z4084,Z459,Z459⟩,(R u92 Z1446 92),(R u37 Z2296 37),Z3446⟩,⟨(R u92 Z611 92),(R u101 (R u65 Z1692 65) 101),Z2439,Z3670⟩,⟨(R u51 Z954 51),(R u37 Z1908 37),(R u51 Z2823 51),Z3899⟩⟩,⟨⟨⟨Z161,Z4030,Z161,Z161⟩,Z1231,(R (R Z2143 u44 44) u58 58),Z3294⟩,⟨⟨Z489,Z4108,Z489,Z489⟩,(R Z1521 u32 32),Z2343,Z3514⟩,⟨(R u79 Z751 79),(R u114 Z1758 114),Z2485,Z3752⟩,⟨(R u116 (R u92 Z1035 92) 116),(R u101 Z1941 101),(R Z2883 u64 64),Z3923⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3946 u32 32) u78 78),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1104 85),Z2009,(R u116 (R u92 Z3098 92) 116)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4052,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1341,(R Z2222 u123 123),Z3321⟩,⟨⟨(R u79 Z543 79),Z4132,(R u79 Z543 79),(R u79 Z543 79)⟩,(R u79 Z1585 79),Z2382,Z3577⟩,⟨Z820,Z1822,(R u116 (R Z2698 u115 115) 116),Z3827⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3986,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1156 85),Z2046,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z403,(R Z4070 u32 32),Z403,Z403⟩,(R u92 Z1432 92),Z2265,Z3395⟩,⟨⟨(R Z587 u44 44),Z4164,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u92 Z1643 92),Z2416,Z3644⟩,⟨(R u114 Z924 114),(R u101 Z1890 101),Z2793,Z3876⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4016,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1203 u32 32),(R u121 Z2093 121),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z465,Z4093,Z465,Z465⟩,(R u21 Z1467 21),(R u101 Z2317 101),Z3456⟩,⟨(R u79 Z656 79),Z1712,(R (R Z2458 u44 44) u64 64),Z3710⟩,⟨(R Z984 u115 115),(R u37 Z1912 37),Z2841,(R Z3903 u32 32)⟩⟩,⟨⟨⟨Z174,Z4034,Z174,Z174⟩,(R u57 Z1248 57),(R Z2166 u122 122),Z3299⟩,⟨⟨Z505,Z4112,Z505,Z505⟩,Z1533,Z2348,Z3521⟩,⟨(R u79 Z774 79),(R u51 Z1771 51),(R u116 (R u114 Z2568 114) 116),Z3760⟩,⟨(R u85 Z1060 85),(R u37 Z1960 37),Z2909,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3951 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1108 85),Z2019,(R u57 Z3112 57)⟩,⟨⟨(R u79 Z334 79),Z4056,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R Z1365 u28 28) u59 59),Z2253,Z3327⟩,⟨⟨(R u79 Z550 79),(R Z4138 u60 60),(R u79 Z550 79),(R u79 Z550 79)⟩,(R u79 Z1589 79),Z2388,Z3602⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1843 u44 44) u52 52),(R u37 (R u21 Z2719 21) 37),Z3831⟩⟩,⟨⟨⟨Z88,Z3992,Z88,Z88⟩,(R u85 Z1166 85),Z2052,Z3192⟩,⟨⟨(R u1 Z417 1),(R (R Z4076 u32 32) u60 60),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u92 Z1437 92),Z2269,Z3430⟩,⟨(R (R Z591 u28 28) u44 44),(R u92 Z1650 92),(R u79 Z2421 79),Z3654⟩,⟨Z930,(R u101 Z1895 101),(R u114 Z2798 114),Z3880⟩⟩,⟨⟨⟨Z150,Z4020,Z150,Z150⟩,Z1217,(R u121 Z2106 121),(R Z3258 u123 123)⟩,⟨⟨Z472,(R Z4098 u60 60),Z472,Z472⟩,Z1496,Z2332,Z3488⟩,⟨Z674,(R Z1737 u50 50),Z2462,Z3716⟩,⟨Z992,(R u101 Z1933 101),(R Z2854 u115 115),Z3908⟩⟩,⟨⟨⟨Z179,Z4038,Z179,Z179⟩,(R u121 Z1280 121),Z2170,Z3303⟩,⟨⟨Z512,Z4118,Z512,Z512⟩,Z1544,Z2356,Z3545⟩,⟨Z788,(R u51 Z1782 51),(R (R u114 Z2592 114) u122 122),Z3764⟩,⟨(R u85 Z1065 85),(R u37 Z1972 37),(R u57 Z2926 57),Z3931⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
