import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s2613086 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 16711688361) (lf 1585320401457348688) (lf 3326269)) (node (lf 7674638247921714299016) (lf 6912860231) (lf 13429734148749316948012) (lf 3482023)) (node (lf 999903581619568790) (lf 1712209) (lf 1859763) (lf 138552693194836)) (node (lf 1433647) (lf 9076798002144061571222) (lf 141304358969569) (lf 1433647))) (node (node (lf 13221666949) (lf 12953559227) (lf 15906709701) (lf 3244363)) (node (lf 46732801155093) (lf 1477237857080344584) (lf 69826572574799) (lf 3506557)) (node (lf 15101075617) (lf 132506252353741) (lf 2056315) (lf 16913465468)) (node (lf 1450033) (lf 6376104027) (lf 9482770506746634698944) (lf 1450033))) (node (node (lf 22541666164743) (lf 140200686117039) (lf 9076870068535266394310) (lf 3539287)) (node (lf 14429642887) (lf 7315529805) (lf 9372026984762365821102) (lf 1573027)) (node (lf 10847144907794593103878) (lf 14295916691) (lf 1711436586065690716) (lf 10847144907794593103878)) (node (lf 132503030800529) (lf 12839492372788973043788) (lf 3277079) (lf 132503030800529))) (node (node (lf 13758505101) (lf 811075) (lf 16712081641) (lf 3309923)) (node (lf 10403094669) (lf 7449731143) (lf 9445818463007429755056) (lf 15033958496)) (node (lf 1433773) (lf 118761551593620) (lf 141304358985967) (lf 1433773)) (node (lf 12685058213) (lf 15101321431) (lf 3457321) (lf 12685058213)))) (node (node (node (lf 1204359) (lf 4228341787) (lf 1585320401323032608) (lf 3326271)) (node (lf 1204243) (lf 56630687948871) (lf 16175177901) (lf 3391859)) (node (lf 1318945) (lf 62128917192783) (lf 16712130791) (lf 15772418144)) (node (lf 4228243495) (lf 123709622509781) (lf 141304358772929) (lf 4228243495))) (node (node (lf 4764803079) (lf 16980123837) (lf 127558517031076) (lf 3359055)) (node (lf 7822230218758660702340) (lf 745551) (lf 110620845065368920025317422) (lf 3408255)) (node (lf 1351843) (lf 1080987069898670284) (lf 8523833435) (lf 1351843)) (node (lf 106114751783081) (lf 16846151899) (lf 3195139) (lf 106114751783081))) (node (node (lf 22541666230281) (lf 1564847) (lf 9076870068535266164902) (lf 3293533)) (node (lf 18143619768329) (lf 14027432133) (lf 13577312605488510992432) (lf 2031651)) (node (lf 15503581351) (lf 1744981) (lf 139105067180221) (lf 15503581351)) (node (lf 3959857203) (lf 53332690001999) (lf 3473689) (lf 3959857203))) (node (node (lf 918828891648401540) (lf 1613893) (lf 1117024664621465768) (lf 3506535)) (node (lf 12684796045) (lf 100949364644900102929432590) (lf 811091) (lf 16107700336)) (node (lf 1053944579064430754) (lf 1540282755446358086) (lf 140204578824383) (lf 1053944579064430754)) (node (lf 1564823) (lf 140202699612375) (lf 3195179) (lf 1564823)))) (node (node (node (lf 4630585349) (lf 12550824091) (lf 1153045214564909264) (lf 3375433)) (node (lf 12013707411) (lf 127007486173319) (lf 16980484301) (lf 3449251)) (node (lf 1581217) (lf 62128917192781) (lf 17114783959) (lf 131956831289446)) (node (lf 11879702671) (lf 123709622493337) (lf 141304224686305) (lf 11879702671))) (node (node (lf 13355786375) (lf 1564735) (lf 13208364209916567371846) (lf 3473749)) (node (lf 1252047976952643590) (lf 1794253) (lf 132507192058031) (lf 3539327)) (node (lf 29139809902597) (lf 1728595) (lf 16980598971) (lf 29139809902597)) (node (lf 132504104607919) (lf 53332555817045) (lf 3293443) (lf 132504104607919))) (node (node (lf 84122371432583) (lf 12953559217) (lf 62129454243881) (lf 3408225)) (node (lf 1261025489527668744) (lf 13758931085) (lf 141303419363565) (lf 139649252048936)) (node (lf 26940786663461) (lf 1531274456545656852) (lf 139105000063164) (lf 26940786663461)) (node (lf 1482805) (lf 69825364418639) (lf 3211553) (lf 1482805))) (node (node (lf 13892722831) (lf 11953868503918561476612) (lf 1007723) (lf 3211631)) (node (lf 103364831690892) (lf 14027448463) (lf 2056439) (lf 15033983072)) (node (lf 11879686309) (lf 122610110882003) (lf 9445881521099733975230) (lf 11879686309)) (node (lf 1581237) (lf 14967038159) (lf 3326251) (lf 1581237)))) (node (node (node (lf 13221568645) (lf 68723570860085) (lf 9445746397715736690848) (lf 3490121)) (node (lf 1220629) (lf 5436399685) (lf 1957999) (lf 3391869)) (node (lf 15101075617) (lf 62128917192721) (lf 2023639) (lf 2031723)) (node (lf 16040452263) (lf 1117012018962530456) (lf 141303956250817) (lf 16040452263))) (node (node (lf 13355901063) (lf 140200686117051) (lf 131407277777095) (lf 3408215)) (node (lf 14429642899) (lf 1053962173398220994) (lf 140203773452495) (lf 16644177936)) (node (lf 1368103) (lf 6107619411) (lf 9372081034554964132026) (lf 1368103)) (node (lf 132504104607917) (lf 68725987057749) (lf 3449251) (lf 132504104607917))) (node (node (lf 756688309946753158) (lf 9445602264933595480224) (lf 16712016103) (lf 3514795)) (node (lf 1269907) (lf 5436465223) (lf 9445818464107210014896) (lf 1572931)) (node (lf 10920940892388331913224) (lf 118761551708356) (lf 1720444884832075838) (lf 10920940892388331913224)) (node (lf 1387141674136125476) (lf 140202833862875) (lf 3326247) (lf 1387141674136125476))) (node (node (lf 927837190414786694) (lf 14295801989) (lf 1941613) (lf 3375473)) (node (lf 14966595727) (lf 16040845519) (lf 2056419) (lf 123159530176596)) (node (lf 15906218149) (lf 122609976631495) (lf 141304359002361) (lf 15906218149)) (node (lf 2040001) (lf 1843297) (lf 3473717) (lf 2040001))))) (node (node (node (node (lf 1106053) (lf 1116998272785121432) (lf 12986944728738600452128) (lf 3211583)) (node (lf 7674638256168252850316) (lf 6912925767) (lf 13429788191944845393964) (lf 3506545)) (node (lf 999903581619568782) (lf 6510223439) (lf 1728691) (lf 139652204838996)) (node (lf 3288719399) (lf 9076770979996205891734) (lf 141304358969537) (lf 3288719399))) (node (node (lf 13221798021) (lf 16980091067) (lf 15906709669) (lf 3260747)) (node (lf 14295408787) (lf 1477237857751449608) (lf 69826572574767) (lf 3539325)) (node (lf 123708011454609) (lf 123709085556881) (lf 8523849851) (lf 17047683198)) (node (lf 62125695688745) (lf 6241869907) (lf 9482761497348356702400) (lf 62125695688745))) (node (node (lf 2751537159) (lf 17114341567) (lf 9076870068535266394278) (lf 3359067)) (node (lf 1253401) (lf 6241755205) (lf 1974385) (lf 1597603)) (node (lf 127005338443943) (lf 14698602707) (lf 1711436586065690684) (lf 127005338443943)) (node (lf 132504104607889) (lf 1826911) (lf 3375385) (lf 132504104607889))) (node (node (lf 11610988677) (lf 1614019) (lf 16175145129) (lf 3359079)) (node (lf 12684845205) (lf 5302181903) (lf 1007715) (lf 15436611686)) (node (lf 1532077) (lf 1761367) (lf 141304358953199) (lf 1532077)) (node (lf 1466535) (lf 140202833862863) (lf 3506473) (lf 1466535)))) (node (node (node (lf 1597575) (lf 12819341499) (lf 123710025179345) (lf 3350935)) (node (lf 5570224147) (lf 56630687883271) (lf 139104396091597) (lf 3473779)) (node (lf 53328528744465) (lf 6510223437) (lf 16712130775) (lf 16644833376)) (node (lf 7449468967) (lf 136903762043093) (lf 141304224751857) (lf 7449468967))) (node (node (lf 2617434119) (lf 16980091061) (lf 129757540286628) (lf 3375445)) (node (lf 1237015) (lf 12175328519692063703106) (lf 110621361574202983892762670) (lf 3441023)) (node (lf 1368227) (lf 1080978823360118928) (lf 8523833403) (lf 1368227)) (node (lf 97318524493969) (lf 14967070875) (lf 3227907) (lf 97318524493969))) (node (node (lf 1677860873) (lf 17114325167) (lf 9076870067985174806694) (lf 3211615)) (node (lf 1261025489527685140) (lf 15906513101) (lf 111225344864161882050265136) (lf 2031779)) (node (lf 15503515783) (lf 1531274456545771588) (lf 140754468946156) (lf 15503515783)) (node (lf 3557187603) (lf 69825498701911) (lf 3490073) (lf 3557187603))) (node (node (lf 9731956871) (lf 5704884293) (lf 893035) (lf 3178861)) (node (lf 846764701211852940) (lf 14027448519) (lf 811059) (lf 2031808)) (node (lf 7315267629) (lf 1540282755446358038) (lf 140203773386943) (lf 7315267629)) (node (lf 1368215) (lf 14967070935) (lf 3244331) (lf 1368215)))) (node (node (node (lf 4630814725) (lf 16845856923) (lf 1013431976446263456) (lf 3408201)) (node (lf 10403111059) (lf 127008023044231) (lf 16980484269) (lf 3187075)) (node (lf 1843361) (lf 7584096337) (lf 2089207) (lf 16644882534)) (node (lf 16040468655) (lf 136903762026649) (lf 141304224686273) (lf 16040468655))) (node (node (lf 11208351879) (lf 174826577149998) (lf 13208364209916567371814) (lf 3490133)) (node (lf 10268893319) (lf 1695939) (lf 140203907735759) (lf 83572547584016)) (node (lf 11611218085) (lf 5839167571) (lf 17114816731) (lf 11611218085)) (node (lf 132503030849681) (lf 68725987057755) (lf 3326211) (lf 132503030849681))) (node (node (lf 92918464454791) (lf 17248559293) (lf 7047274537) (lf 3440993)) (node (lf 14563877013) (lf 15906480269) (lf 132507192107185) (lf 12886376500)) (node (lf 10920688686960707141640) (lf 119311307530437) (lf 140754468831420) (lf 10920688686960707141640)) (node (lf 33538661834789) (lf 12913153249393756520526) (lf 3244321) (lf 33538661834789))) (node (node (lf 11745222791) (lf 14295867589) (lf 1941739) (lf 3244399)) (node (lf 103364428988556) (lf 14966972615) (lf 2023651) (lf 15435874371)) (node (lf 15906250925) (lf 119311441748167) (lf 9445881521099197104318) (lf 15906250925)) (node (lf 2039989) (lf 17114587351) (lf 3375413) (lf 2039989)))) (node (node (node (lf 11074117765) (lf 68723570810925) (lf 1153045214162190496) (lf 3539273)) (node (lf 29138736029715) (lf 4765294601) (lf 69826572574823) (lf 3416479)) (node (lf 10805780625) (lf 132506252353743) (lf 17249018089) (lf 2031851)) (node (lf 16040583343) (lf 1117015867454570648) (lf 141303956119745) (lf 16040583343))) (node (node (lf 13356032135) (lf 1581247) (lf 128108608413863) (lf 3424599)) (node (lf 1237127) (lf 1679437) (lf 140203773452463) (lf 12886147096)) (node (lf 25841275035655) (lf 5839151123) (lf 2072701) (lf 25841275035655)) (node (lf 132503030833297) (lf 68725987057741) (lf 3514795) (lf 132503030833297))) (node (node (lf 756688309946753156) (lf 565315) (lf 15638257833) (lf 3539297)) (node (lf 1532059) (lf 6376005711) (lf 8892402629997261095088) (lf 1597632)) (node (lf 11342766245) (lf 118761551708308) (lf 1720444884831944766) (lf 11342766245)) (node (lf 1387141674136125460) (lf 15101321435) (lf 3375401) (lf 1387141674136125460))) (node (node (lf 97316511015053) (lf 954875284410613892) (lf 68727060930637) (lf 3408241)) (node (lf 14966546583) (lf 14966972559) (lf 2056403) (lf 126458065109076)) (node (lf 15906349229) (lf 118211661586583) (lf 141304359002337) (lf 15906349229)) (node (lf 1384601) (lf 53332690051105) (lf 3506485) (lf 1384601))))) (node (node (node (node (lf 1204357) (lf 1531963) (lf 1585320401457348640) (lf 3277119)) (node (lf 7674638256168252850312) (lf 5839052807) (lf 16980517101) (lf 3539313)) (node (lf 999903581619536014) (lf 7583965263) (lf 1126035161941164210) (lf 123159664394326)) (node (lf 4228259887) (lf 9076798002144061472918) (lf 141304358904033) (lf 4228259887))) (node (node (lf 7231862348606289805445) (lf 12953559213) (lf 129757943185604) (lf 3293515)) (node (lf 14295441557) (lf 1477237857751433224) (lf 69826438291535) (lf 3359103)) (node (lf 319523) (lf 132505178579089) (lf 8389615707) (lf 139654889193596)) (node (lf 62125695672361) (lf 6376087635) (lf 3162371) (lf 62125695672361))) (node (node (lf 22541666164741) (lf 1564859) (lf 8781695141208057757862) (lf 3178845)) (node (lf 18143619768341) (lf 7315497029) (lf 62129856946257) (lf 15033720928)) (node (lf 15503532199) (lf 14430134419) (lf 1711436586065559612) (lf 15503532199)) (node (lf 8855301943827497320616) (lf 53332690034775) (lf 3408153) (lf 8855301943827497320616))) (node (node (lf 13758472325) (lf 1630403) (lf 16712016041) (lf 3424615)) (node (lf 12684845197) (lf 7449862223) (lf 1007699) (lf 1572971)) (node (lf 1925293) (lf 52232641470535) (lf 141304358887647) (lf 1925293)) (node (lf 1466519) (lf 15101321423) (lf 3522857) (lf 1466519)))) (node (node (node (lf 1597587) (lf 12685107355) (lf 141302345490649) (lf 3178821)) (node (lf 10134659219) (lf 127008023109831) (lf 139104396091565) (lf 3506547)) (node (lf 158336117121040) (lf 7583965261) (lf 2040055) (lf 138553498501216)) (node (lf 7449600047) (lf 136904298930391) (lf 141304224751841) (lf 7449600047))) (node (node (lf 4764917767) (lf 16980091053) (lf 129757942939812) (lf 3391829)) (node (lf 47830433718291) (lf 1695949) (lf 140203907735783) (lf 3473791)) (node (lf 1351717) (lf 1080987069898670224) (lf 17114833147) (lf 1351717)) (node (lf 132503030849705) (lf 14698569883) (lf 3252619) (lf 132503030849705))) (node (node (lf 2751602697) (lf 2089151) (lf 1908841) (lf 3318163)) (node (lf 1261021641035644936) (lf 14027432077) (lf 13577312605488242360368) (lf 12886278184)) (node (lf 8486285992611741450374) (lf 1531274456545771540) (lf 1153060609606910140) (lf 8486285992611741450374)) (node (lf 1532083) (lf 69825498701903) (lf 3522841) (lf 1532083))) (node (node (lf 96216999387271) (lf 5167947781) (lf 909419) (lf 3309933)) (node (lf 87971266199692) (lf 14966989007) (lf 679987) (lf 16913006716)) (node (lf 4094009381) (lf 1540278906820018198) (lf 9445881521099734106334) (lf 4094009381)) (node (lf 12819161239) (lf 17114587355) (lf 3260715) (lf 12819161239)))) (node (node (node (lf 10000343173) (lf 9224227824150620029082) (lf 1153045214564909216) (lf 3424585)) (node (lf 14161240211) (lf 963883583311200390) (lf 15906480301) (lf 3219847)) (node (lf 12953329809) (lf 6510223377) (lf 16577781975) (lf 16107044971)) (node (lf 12819226791) (lf 1117015867454570708) (lf 141304224555201) (lf 12819226791))) (node (node (lf 13355835527) (lf 12953575611) (lf 13208337187768711561254) (lf 3539285)) (node (lf 1237139) (lf 1794255) (lf 140203907735727) (lf 12886081552)) (node (lf 11611185285) (lf 6107603027) (lf 17114816699) (lf 11611185285)) (node (lf 97318390276241) (lf 68725718605909) (lf 3350935) (lf 97318390276241))) (node (node (lf 92918464454789) (lf 17248559281) (lf 7584161833) (lf 3473761)) (node (lf 14563942553) (lf 1062963875027648652) (lf 141303419363537) (lf 16644472884)) (node (lf 10920940888539839889416) (lf 119311307530389) (lf 2089087) (lf 10920940888539839889416)) (node (lf 33538661834773) (lf 12913288357382577635406) (lf 3277089) (lf 33538661834773))) (node (node (lf 13892706439) (lf 117111747289221) (lf 1958123) (lf 3285391)) (node (lf 103364831641740) (lf 16040714439) (lf 2023635) (lf 2031683)) (node (lf 12684992677) (lf 122610110881991) (lf 9445881518900173848766) (lf 12684992677)) (node (lf 1581225) (lf 17114587343) (lf 3391797) (lf 1581225)))) (node (node (node (lf 13221601413) (lf 1423171021246464044) (lf 13060772241828601151522) (lf 3162443)) (node (lf 46730922074131) (lf 1477237857751449668) (lf 62129856897103) (lf 3441021)) (node (lf 12953329809) (lf 123709085573265) (lf 17249018073) (lf 16644964464)) (node (lf 16040452239) (lf 1117015867454554264) (lf 141303419248833) (lf 16040452239))) (node (node (lf 7305658333200028598407) (lf 17114341567) (lf 127008828350631) (lf 3473751)) (node (lf 14429642887) (lf 5436448837) (lf 131407143362735) (lf 16644243480)) (node (lf 56628003282983) (lf 14430150867) (lf 68727732019261) (lf 56628003282983)) (node (lf 106114751733905) (lf 68725718556749) (lf 3547567) (lf 106114751733905))) (node (node (lf 9731940485) (lf 581699) (lf 136905372803303) (lf 3162467)) (node (lf 1794203) (lf 7449747535) (lf 9445818464107209818288) (lf 14228652116)) (node (lf 11342749833) (lf 972894631594852500) (lf 1720444884026638398) (lf 11342749833)) (node (lf 1387137825643986964) (lf 123710025162959) (lf 3408169) (lf 1387137825643986964))) (node (node (lf 6493974569610265067656) (lf 1630279) (lf 68727060930605) (lf 3441009)) (node (lf 855771900466610318) (lf 16040714383) (lf 2056371) (lf 131955623329876)) (node (lf 15906218125) (lf 9076798002144061571270) (lf 141304359002305) (lf 15906218125)) (node (lf 2039977) (lf 53332689952801) (lf 3522869) (lf 2039977))))) (node (node (node (node (lf 1597573) (lf 4228358203) (lf 1585320401457250336) (lf 3309887)) (node (lf 7674638256168252833928) (lf 6912794631) (lf 16175177933) (lf 3359091)) (node (lf 999903581216882830) (lf 5436465169) (lf 17114800375) (lf 16644751446)) (node (lf 7449485359) (lf 9076798001593970114710) (lf 141304358904001) (lf 7449485359))) (node (node (lf 1105927) (lf 139101174472877) (lf 129757943185572) (lf 3342667)) (node (lf 14295408773) (lf 647245) (lf 69826438291503) (lf 3383707)) (node (lf 811043) (lf 132506252353681) (lf 8389615675) (lf 811043)) (node (lf 62125695639569) (lf 104576584825608357357961242) (lf 3187075) (lf 62125695639569))) (node (node (lf 1677795333) (lf 17114325179) (lf 9076843046387410583718) (lf 3277149)) (node (lf 13745439023113) (lf 7315628109) (lf 13577312605488510992464) (lf 1925283)) (node (lf 11745419399) (lf 8043744303020015894674) (lf 141304224768237) (lf 11745419399)) (node (lf 1466419) (lf 69825498701915) (lf 3424537) (lf 1466419))) (node (node (lf 13758734477) (lf 1728707) (lf 136905372803241) (lf 3457383)) (node (lf 12684894357) (lf 7449731087) (lf 1007667) (lf 1925312)) (node (lf 1532067) (lf 52232641372183) (lf 141304358887615) (lf 1532067)) (node (lf 1564839) (lf 17114603743) (lf 3162411) (lf 1564839)))) (node (node (node (lf 873787397950718084) (lf 16845873339) (lf 141302345441489) (lf 3227973)) (node (lf 10403094675) (lf 118211393151111) (lf 132507057627309) (lf 3252619)) (node (lf 1319057) (lf 5436448785) (lf 17114783975) (lf 139653010145376)) (node (lf 11879702695) (lf 136904298930389) (lf 141304224751809) (lf 11879702695))) (node (node (lf 11208302727) (lf 9298023808194401697964) (lf 1892455) (lf 3424597)) (node (lf 47830433718279) (lf 1679555) (lf 132507192058063) (lf 3506559)) (node (lf 29140078370853) (lf 1080987069898653840) (lf 16980599003) (lf 29140078370853)) (node (lf 106114751783057) (lf 1126021967331868826) (lf 3260675) (lf 106114751783057))) (node (node (lf 2751668233) (lf 17114325167) (lf 7584161895) (lf 3375457)) (node (lf 1261025489527685128) (lf 15906480325) (lf 13577312604388730732592) (lf 16644374568)) (node (lf 1384489) (lf 1531270608053633044) (lf 140754468946108) (lf 1384489)) (node (lf 1466515) (lf 69825364451415) (lf 3195163) (lf 1466515))) (node (node (lf 11745239183) (lf 5704818693) (lf 876643) (lf 3162479)) (node (lf 103364831690900) (lf 16040730831) (lf 1666398938913718322) (lf 17047224446)) (node (lf 7315365933) (lf 1540282755446259734) (lf 9445881521099734106302) (lf 7315365933)) (node (lf 1107989973884518550) (lf 140202699579599) (lf 3309867) (lf 1107989973884518550)))) (node (node (node (lf 11074084997) (lf 1548349) (lf 1153045214564843680) (lf 3457353)) (node (lf 7748434236364146507923) (lf 1035941177349128326) (lf 9298240007368015970476) (lf 3375485)) (node (lf 15100813457) (lf 7583965201) (lf 2023655) (lf 16108052592)) (node (lf 11745419407) (lf 1008925627905638552) (lf 141303956250849) (lf 11745419407))) (node (node (lf 11208417415) (lf 12953575611) (lf 13208364209916567142438) (lf 3359063)) (node (lf 14429642899) (lf 1794243) (lf 132507191861423) (lf 116557896908816)) (node (lf 6641602578041397330052) (lf 5704933395) (lf 16846119099) (lf 6641602578041397330052)) (node (lf 106114751766673) (lf 53332555767885) (lf 3416479) (lf 106114751766673))) (node (node (lf 756688309476966532) (lf 17248559265) (lf 16175145191) (lf 3490145)) (node (lf 155035032051730) (lf 1695823) (lf 9445818464107210014928) (lf 139650057355316)) (node (lf 10920940892388331929608) (lf 119311307415701) (lf 1720444884832075870) (lf 10920940892388331929608)) (node (lf 33538661720085) (lf 123710025195735) (lf 3227943) (lf 33538661720085))) (node (node (lf 13892968591) (lf 13758931077) (lf 2056427) (lf 3342703)) (node (lf 14966595735) (lf 13893165199) (lf 2023603) (lf 2031811)) (node (lf 11611185293) (lf 119311441649815) (lf 9408965512754617893054) (lf 11611185293)) (node (lf 1581209) (lf 9371954918371161194702) (lf 3424565) (lf 1581209)))) (node (node (node (lf 11074183301) (lf 1423205656064114732) (lf 1892579) (lf 3195211)) (node (lf 29138736029701) (lf 1477224662940811272) (lf 62129856897071) (lf 3473789)) (node (lf 15100813457) (lf 132505178595473) (lf 1153058410315186392) (lf 139654083887216)) (node (lf 8781505959783715618958) (lf 1794139) (lf 9482770506747171700960) (lf 8781505959783715618958))) (node (node (lf 1122313) (lf 12953575599) (lf 131407143297191) (lf 3490135)) (node (lf 1761431) (lf 6241787981) (lf 8855513644349823500462) (lf 1572899)) (node (lf 56627600613383) (lf 14698586323) (lf 68726792364093) (lf 56627600613383)) (node (lf 132504104607913) (lf 12839366271999406669900) (lf 3383707) (lf 132504104607913))) (node (node (lf 11611021453) (lf 680003) (lf 132506789404841) (lf 3228003)) (node (lf 14698373275) (lf 6375989319) (lf 9445818464106941382832) (lf 14362869846)) (node (lf 10994736881380318609442) (lf 117112082825364) (lf 14093884496544365527102) (lf 10994736881380318609442)) (node (lf 1387141674136010772) (lf 140202833862871) (lf 3424553) (lf 1387141674136010772))) (node (node (lf 7674566190327676371080) (lf 5839118407) (lf 62129722466349) (lf 3457393)) (node (lf 999887088542466190) (lf 8781650092566125265038) (lf 1859795) (lf 16644735060)) (node (lf 8707709976289488437388) (lf 8191327264458147414166) (lf 141304358969585) (lf 8707709976289488437388)) (node (lf 2039961) (lf 53332555735073) (lf 3178813) (lf 2039961))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xda2393c28306d1 0x194a394c2890792 0x1014395c5c70d22 0x1cbe291855a8e5b) (w 0xd2a398c33306d5 0x5a2399c54109ca 0x156a11cc2390482 0x18dc1b7424189ca)) (q (w 0x1cd606785c30b7e 0x76a39bc2d100d1 0xfbc1be47398142 0x1a9c31b473b8a22) (w 0x1a6239fc6110e7b 0x1d0e32887418d36 0x110a3a2c19d00f1 0x156227bc4f70a02))) (q (q (w 0x13ec2b647478936 0x12142a5474989ea 0x170a3a6c52f0e97 0x28c007474f8e7a) (w 0x1d461ac835b0042 0x152c3a9c4fb06b5 0x1d5e296854a8eab 0xe023acc3330699)) (q (w 0x145414b475b8a22 0x1a923aec37f0702 0x13d41c2475f8d4e 0x1d0433d437f86fe) (w 0x1d862638541070b 0x1d8e2c7858d0dc1 0x1d8c386859b0dd9 0x8dc11f81688e1b)))) (q (q (q (w 0x14b42be854e8ecb 0x1da6353862a8ecf 0x464375476b8c6e 0x15e4376476d8e16) (w 0x163c377476f8b06 0x187a392c76f0e4a 0x14b42a747718d2a 0x1dd6353864e8ee7)) (q (w 0x1a1c27747778d4a 0x15e428f46878b7e 0x1dee12185708ef3 0x1c84391857d0dd5) (w 0x1a0431e477d8e4a 0x1a6c316477f8cce 0x1baa3c1c6510f03 0x18da3c2c6cd08ca))) (q (q (w 0x1e1e1b487758eea 0x18ba32bc6590cad 0xf841c047898d22 0x1e3627285568f17) (w 0x1a4c2ff478f86d2 0x1e4e296854c8f23 0x1bb22e7c6950b9d 0x126c29186e90b16)) (q (w 0x19e23cac55d0ab6 0x12142a947978d4e 0x17bc32686248f33 0x1e3a3cdc15f0556) (w 0x17c2171c2e305ce 0x5a2173c15f0b6a 0x1a6c2fa45f18a62 0x1b2c37b800e8f1f))))) (q (q (q (q (w 0x18cc32c85fa8def 0x5a23cec34f03ba 0x19643194247848e 0x198e35386628f3f) (w 0xd3a3d0c48509ad 0x17bc0af47a389da 0x1e5e3cb86a48bdf 0x3a3d2c24106d5)) (q (w 0xb2c21247a784f2 0x1eae19487a98592 0x1eb615c827306b1 0x1c0e36e85830e05) (w 0x1ebe2fa869b0bb9 0xbcc1d5c3ab07ed 0x14123d8c10501fa 0x13b40ed47b38a6e))) (q (q (w 0xa5419e87508f6b 0x1ede01d812b04ca 0x18ea3dcc1f90d75 0x1ef635587bb8d22) (w 0x1a4430a47bf86d2 0xa8c3e1c6530f83 0x79c2ba47c5880e 0x1f26296856c8f8f)) (q (w 0x16aa359c04d0d65 0x42f587cb8d1e 0x10a40bc84968f9b 0x1a442ef47cf884a) (w 0x1f2c31045df8cfa 0x150a3e5c2ab0002 0x1d0c2a247d188f2 0x1f3a3e9c4090e87)))) (q (q (q (w 0xf2c1b447d584f2 0x18b434d86128faf 0xebe06e83ae8fb3 0x5a23edc491084d) (w 0x16ca111c223045a 0x73428245b38b6a 0x1abc32b84008b6b 0x1f7e0fc85a08fbb)) (q (w 0x10a23f0c6590c7d 0x14bc28247e3825a 0x1f9e08882588fcb 0x14243f4c3970a3d) (w 0x10a23f5c43b07f2 0xdd43e347ed84d2 0x1e1c20243758a3e 0x1fbe13282948f0f))) (q (q (w 0x18bc2dc869d0a81 0xc4c20447f1869a 0xbac24782b88fe7 0x123e13284df09b2) (w 0x135e26f817309ad 0x1f1a3fac38b0a3d 0x9941ba829505e6 0x142421d843f0076)) (q (w 0x1f1e29a816886eb 0x1ec23fbc1f90dbd 0x194c20387f98212 0xa8c17b86150b72) (w 0xc4c0278455052a 0xfe413e82650d9a 0xfe43fc47fb8796 0x5a406d81068ff3)))))) (q (q (q (q (q (w 0xbdc17582f309ae 0x99437386e9052a 0x5240f381eb0ff6 0x1fdc0fc803b0256) (w 0x186226bc43b087e 0x135c37747fb8cb2 0x173226bc14503f2 0x1ff606885cd8b7a)) (q (w 0x1fd43ffc1f90db9 0x1ee421d850909ae 0xc6420344d786ea 0xd443c4869c9003) (w 0x10a423c82690a82 0x13941a64789884e 0x16ec34e86330a8a 0x17de2fb85fb0b72))) (q (q (w 0x16ae2d685ab0001 0xd322d6c12d0f11 0x1a7427685b90c5e 0x18be2fb854503b6) (w 0x18ce1a887d9053d 0xdd4401c1f90ddd 0xd343b587d686eb 0xd243f548058666)) (q (w 0x7e437447eb89ae 0xae429b8168900f 0x137c26c82cb0912 0x7c00d80f29013) (w 0x5c40b481370426 0x78c37385051012 0x962079c12b03f2 0x5240794809823a)))) (q (q (q (w 0x99428f878906e6 0x10f421f843b0a12 0x18bc10b81d1051a 0x2841ba83b90a46) (w 0x1fac26b87b9028a 0x774276834c81e7 0x5523f5c5f50c5a 0x962405c13908aa)) (q (w 0x202a0cac195031e 0x1fac2db85dd009e 0x2841dc80f3100e 0x342079c4d70f72) (w 0x16b4079472d8e5a 0x2841dc843d0876 0xdd429184d70f72 0x135e0fc86cc81e7))) (q (q (w 0x1b5a079c14501e6 0x36c08045ad83e6 0x20360f986d29017 0x3ce079880f83f2) (w 0x136c01182c904f5 0xd0c3d944db884e 0x121c0b482b90f67 0x1092408c4730912)) (q (w 0xb9c33b44db89b6 0xb1616285409027 0x18742d3866b0901 0x16f42f244818556) (w 0x50e0a181688bcb 0x19ae18984550545 0x36c0784815809e 0x16f62de85fc902f))))) (q (q (q (q (w 0x57a2fec3130c65 0x68426d47cd8f9a 0x78c027881102a6 0x7e42d086cd0292) (w 0x56c3f585b70bba 0x14240508789025a 0x155429d81390256 0x1b4a0a9c3490a46)) (q (w 0x9940a984db83f2 0x10f421f843b07f2 0xee414680f30f72 0x204623c854082a7) (w 0x10220a9c1f302a5 0x4b43f548198f86 0x184c13485b70852 0x166438f866b0bfa))) (q (q (w 0x1b5c02780a10dde 0x1faa2fec3b90da2 0x4b43f646d18142 0x28431686d106a2) (w 0x184c33586e88da3 0x13c36986d10b6e 0x17dc0ed46d18772 0x1b4436645f789ce)) (q (w 0x17f62fe85830afe 0x9f40a981f3028a 0x3cc3dc843d0876 0x17ae2f5815e82a7) (w 0xaaa368c04f0541 0x1a0433f46218c42 0x133c36bc6550cff 0xfb41d7471f8812)))) (q (q (q (w 0x5d409b47eb8a66 0x1094011855303c2 0x14120f0c15b0256 0xae4297881b83c6) (w 0x9940f084730922 0x10ec284851f06e6 0x5520f0c28d087a 0x1154335861b0bca)) (q (w 0x207636686e9009e 0x17d431687a303b9 0x56c40e462d8b6e 0x1ee413e8139025a) (w 0x56e0f0858f0b16 0x7720f0c62d0c25 0x1fb414f462d8142 0x1a0430b47a38626))) (q (q (w 0x1e8c3f6c5c90c2f 0x1f6c15c47a381a2 0x20863ec834e903f 0x1542411c7c3080d) (w 0xca404348258926 0x1f6c13d8019003a 0x42c0d086b50852 0x2843d181570212)) (q (w 0x130c1a483f904ca 0x18642dd85e308aa 0x9f4366804f0cd6 0x10f421d8139101a) (w 0x5140ad87b9051a 0x1cac20445bb83f2 0x14bc40f47a381a2 0x209e24984268fb7))))))) (q (q (q (q (q (q (w 0x78c28284770fb5 0x10f421d850904ca 0x1c5c40f47db851a 0xd0c1b9851f0b16) (w 0x10ec28487db04ca 0x56c2dd828d087a 0xdce3c085c482b7 0x16962d385a50001)) (q (w 0x4022d3c1f90dd9 0x56c2d345bb81b2 0x1a042f0415382a6 0x3422f0c5c902b7) (w 0x1d3c1b64717809e 0x207e055836e8fb7 0x20323e3c4770f8d 0x19ba2d6c5ad0b06))) (q (q (w 0x1314254821d0f22 0x81c235818d05ba 0x1504397855702de 0x1a5c35584010a8a) (w 0x18ec2df85b90c9e 0x148c1e587d70c6e 0xee4217827d0b5a 0x9f42fe421d8666)) (q (w 0x20140a2843d0876 0x9f410e81d10142 0x54c07987f70772 0x8ca10ec5a70f72) (w 0x187c34a85ad8c06 0x156c25084a30556 0x18b427381c90aae 0x2841a782690fc6)))) (q (q (q (w 0xedc1d881f30da6 0x1b9436c843d0876 0x16fc31585f30796 0x18ec2dc86ab0c6e) (w 0x16e613e83330fae 0x1b4c2dfc0a11009 0x1c9437485b903e6 0x54c29d827d0dbe)) (q (w 0x8742c5858f0f72 0x16e634885c6843b 0x15ba2e3c1cd0429 0xccc3eb45fd8a5a) (w 0x54c10e87e88cdf 0x10ec1fc85090692 0xc4c411866a82a7 0x1fe426f86e9043b))) (q (q (w 0xf2c14a82f705d6 0x99436686ef009e 0x7ac1b187b904fa 0x10ec01d81e70bfa) (w 0x209a26fc509087e 0xbac3d081c502e2 0xec1b18265052a 0x10fc21d8149087a)) (q (w 0x1b7a26fc14509be 0x137c36e866b8716 0x10ec284851f02a6 0x163c36e44df83f2) (w 0x1d723c8c15309be 0x7ac36f828d067a 0x19ac3aec03b04ca 0x19ae2c783c30796))))) (q (q (q (q (w 0x8723d0c51d09bd 0x1ba436687f9009e 0x9941b1829505ee 0x14bc3d6421d84fa) (w 0xbcc1bc850508ee 0x99410e875d0dbe 0x15e42c7843d0076 0x137c3c8866b0b16)) (q (w 0x79c0f581450f72 0x87628487a103c6 0xa341bcc38b0f6d 0x14ec10e87248cd7) (w 0x9e4214421d89be 0x1c0438180f289bf 0x1f7a381c21d02a6 0x3cc1fc87030aaa))) (q (q (w 0x130c0a9821d0e02 0x1d7604f80d08e07 0x1c0c37e85990db9 0x8740a9870101e6) (w 0x1bf601d87ee82a7 0x3a380c0d901dd 0x1c0e08380d90faa 0x1a640ed84e70a89)) (q (w 0x1bf22dbc5b70bea 0x1dd4203437986f2 0x1a663f680ce8beb 0x20a37ec04f102a) (w 0x3c03187918376 0x3fc12280d902d2 0x101c3ba87d680c7 0x1ad43a883150662)))) (q (q (q (w 0x7ac0f387b1021e 0x99428e837905ee 0xec09583f904fa 0x1b7c37783cb02a6) (w 0x18c3fc40ff83f2 0x1b9c01d812b04ca 0x18e08586b50212 0x36c02e879102d1)) (q (w 0x7b405a8103001e 0xbdc17582f300c6 0x42408586b506f2 0xfe413285a101fe) (w 0x8743dc803b0256 0x7e4373814902a6 0x24c3d387e280c7 0xbcc0818105103a))) (q (q (w 0x4241bc824d05ee 0x4e4095827d04ca 0x1ee421e843b0076 0x1bf2049c14502a6) (w 0xbcc38140ff8156 0x1b9c13282ad05ee 0x24c07f81e706f2 0x9f4031857f0dd2)) (q (w 0x10f421d803b0256 0x1b340a9821d0f72 0x54c335814503f2 0x24e13c836080c7) (w 0x76c07fc09906bd 0xd040e7850482a7 0x28c06c809683db 0x18c07985a6812f)))))) (q (q (q (q (q (w 0x1fd414a4063843a 0x1ff432d40f384ca 0x2140308328843b 0x46e08d829580fa) (w 0xd6a031c1ff00c5 0x37407743798682 0x12a40938812887b 0x75416e818d09de)) (q (w 0x11ac0b784c50432 0x151420085570e5e 0x193c355868d0a82 0x1a9c34886590d2e) (w 0x201431b863b0c7e 0xee429183330cde 0x84c108850482df 0x5be1e5816e83ab))) (q (q (w 0x84623e821b0a85 0x131615587710c95 0x83411743d587aa 0x8be0cb8078841b) (w 0x1bba31bc5090a3d 0xdd4031870f0b36 0x18fe13483608c77 0x1b82325c5df02ad)) (q (w 0x18ec2c080630b06 0xcf41ae437586ea 0x55c2f080d08b07 0x55a31dc04f08aa) (w 0x157a335c455009e 0x10c22afc43109c6 0x1a361b6866f89d2 0x155a37ec3170545)))) (q (q (q (w 0x1e5c26647038936 0x111a3a8c5570e1f 0x1dc62848459083e 0xa923bac4bb02d1) (w 0x1dac1a647a18fb2 0x196433447a78e62 0x88411281688f5b 0x1f7e1f385708f6f)) (q (w 0x130230cc7ad0c31 0x5dc07a47ad85ea 0x1294253879a8fd3 0x1fe620f84428fdb) (w 0xdb23fec6910cf9 0xccc14187590ed6 0x201627184308ed7 0x1d42352c7690d49))) (q (q (w 0x1a0433347518a46 0x1a0613e844a8ccf 0x133c30ac7fd0c29 0x1da60268317054a) (w 0x3ba3fec0db0429 0x12142a6481381b6 0x208e0188446903b 0x20a62a08385099d)) (q (w 0x2415c3170549 0x148c41445b38b66 0x20b61ef837e9053 0xa92417c1730855) (w 0xa0c21b4831809a 0x20d603781049067 0xa8a123c24b048d 0x126c26688378c2a))))) (q (q (q (q (w 0xf7c3ad4839862e 0x20f641082a09077 0x1ad241fc49b0991 0x5c40e24841834e) (w 0x21163e3856e9087 0x211e017803300f9 0x1102332c6910cc9 0xccc3d34691883e)) (q (w 0x1ad40d386e88f4f 0x212e210854a9093 0x1f1a426c5230ab1 0x12d62ba8571096a) (w 0x152c427c4f90855 0x15cc278857490a3 0x15d617e87448ae7 0x8ba39bc01d0e6d))) (q (q (w 0x11dc29c422f8066 0x12fe23a84be88ef 0xd1a14bc265052d 0x98c13d434784ce) (w 0x536095814c84f7 0x125a260c4750981 0x4a409b447388e6 0x125e28587f4826f)) (q (w 0x120a29cc4750f59 0x4940a0448388d6 0x50612d8270824b 0x12a2138c46d0955) (w 0x11bc20e44a988da 0x5960b2848e883b 0x1da2171c3d105c5 0x11b43f6448f834e)))) (q (q (q (w 0x1d1622788388957 0x22d8c5b10001 0x16bc00045a98b52 0x16be2f3815e8003) (w 0x57a2f3c5e902bd 0x1874155415f8bda 0x17b630f82aa8bd3 0xaaa30ec6230555)) (q (w 0x189c155461f8c4a 0xba631482e88557 0x10721d3c643074d 0x198420e46238cbe) (w 0x107632e841c8c4b 0x13ba313c68909dd 0x1a9c17444ef8d16 0xe9e35383a685d3))) (q (q (w 0x172a313c69b0c4d 0x1a4c2d745cb8cb2 0x17a634985e88b5f 0x16a220ec6930839) (w 0x1a542f345a98d2a 0x17b634a85ec8bcf 0x183a2ebc68f0bad 0x1a3c311460f8d1e)) (q (w 0x633a80008c47 0x18720afc67502bd 0x1934324461d8cea 0x16c632685b08c53) (w 0x182230fc64d0c3d 0x182c2ec46098c16 0x180630586008bb3 0x3a159c2b3001d)))))))) (q (q (q (q (q (q (q (w 0x98c007426784ce 0x996132800e84c7 0x3a157c2af001d 0x1b6c00742b7856e) (w 0x3e378800e8c17 0xae2006c00d0571 0x1c15c46438d86 0x2e00582b8800f)) (q (w 0x189215cc6c70c85 0x49c20e4625824e 0x49e0938622883b 0x3a305c6c10c15) (w 0x1154247400f8d8a 0x72c0e487cc891f 0x77c0ed81310c47 0x2c00686f68c87))) (q (q (w 0x111a324c71b000e 0x16aa326c1450a2e 0xdac1b7833b050a 0x5642ef84ce8cb3) (w 0x177e0d380490632 0x197619b83350f95 0xd4232fc3130549 0xa921b9c0d106e6)) (q (w 0x5cc2f846619032 0x18ba0b9c5530a9e 0x4fc3e645f18bee 0x14b42b845f7827a) (w 0x6dc0d781688c5f 0xc2418882aa8ceb 0x1a2627d83828623 0x14bc1f58343075d)))) (q (q (q (w 0x1c6c33a86b88d17 0x42e0468f8d96 0x19b424140018162 0xfcc31740b18c3e) (w 0x126426644838a22 0x19b603880828b83 0x1ad2349c06b0209 0xfac3244695821e)) (q (w 0x34305469b87e2 0x18ba353c0070016 0x17c03e46c38afa 0x1b1e02780ce8d8b) (w 0x150236dc09906b5 0x149c2a246f188e2 0x2dc05e86f68ed3 0x6140c385588f5b))) (q (q (w 0x1f3604c80d08f97 0x1bc23f6c24d0c5d 0xfcc37746f188d6 0xac01684348feb) (w 0x206627e854e8057 0x20e6238846d0aad 0xa8a429c33d06bd 0xc0c1514855809e)) (q (w 0x2166011826290af 0xd3242dc14903dd 0x214a045c09d0116 0x17840ac409d84d2) (w 0x27242fc0d110bb 0x4a442c409d8132 0x21661e1837e8253 0x2162353c6e70d4d))))) (q (q (q (q (w 0x12a242cc0ab04fa 0xf342ad46738ce6 0x12d40dc825890c3 0x218e2c382430222) (w 0x110a432c6770951 0xa92433c4b10292 0x21ae20388698f86 0x21b628c87ad0701)) (q (w 0x10d2437c33d070d 0x1f344294871827e 0x21ac32d82690b9a 0x14c42a847cd880e) (w 0x1eb434d837e90e7 0x6c411c884490eb 0x1922422c5870372 0x70c40448778576))) (q (q (w 0x21e624c85569013 0x20a43dc4af0c91 0x14c42a6487d80ba 0xf341e3862090ff) (w 0xcf41c5835a9103 0xfac1f886a69107 0x221e2bc8792910b 0x17860ab85e1019d)) (q (w 0x22260dc81b102d1 0x344445c72b080d 0x21a64348400911b 0x155a447c19b097d) (w 0x1bc04148918a46 0x1f244ac1b31127 0x15fc28f489780d6 0xbbc26048998a0e)))) (q (q (q (w 0x227613e837c9137 0xb7616e82d90861 0x227e12e825b0539 0x110a450c0e50105) (w 0x141c2aa844106ea 0x10e417a82969147 0x229e1898400914b 0x22a60858315080d)) (q (w 0x22ae24d85230ec1 0x1332456c5130bf9 0x12b442248af8cfe 0xa0c3a248458a1e) (w 0x208e01788229163 0xa5a459c42106b1 0x22d61c1838105e6 0x22de24e82810861))) (q (q (w 0x18e22080630885 0x109245cc41f084d 0x11e445dc459083e 0xcf41c148bd84d2) (w 0x23060a58770917f 0x1d9a461c28306dd 0x107c03147678452 0xd32462c50908b2)) (q (w 0x2bc2d948c78142 0x18841558659015a 0x9fc17182e89193 0xb8e3af873d0942) (w 0x10d2174c77f0861 0x1e5c263477f8efe 0x232e24d87030f2f 0x22c2466c5070c5d)))))) (q (q (q (q (q (w 0x12c41548cf8096 0x1cf4331868c91a3 0x22be45785c88d1b 0x1aaa469c6110545) (w 0x3ec07648d58f82 0xe941a640f781ee 0x107c28240fb8742 0x235e2cd8414874b)) (q (w 0x23661ac802106b5 0x153a46dc7810695 0xf8c2b948dd8452 0x41246fc4b307c7) (w 0xe0a20cc41905e2 0x5e409b48e18a2a 0x2396114855291c7 0x15ca473c4b90895))) (q (q (w 0x1532474c4b307ea 0x1536249852d044e 0xbce1c082f30705 0x23ae285838b0701) (w 0x23323c5c38d0f15 0xe3c1ad48cd8af2 0x141c2c0851e91db 0x18de22c863691df)) (q (w 0xe02478c121082d 0xe2c479c37d0072 0xe1a47ac50b067a 0x165c28f48f7817a) (w 0x109a47cc50b071a 0xdc1c148fb890a 0x23fe24a813691fb 0x147a480c1130829)))) (q (q (q (w 0x1d541b084f50842 0x15c23aac8ed09eb 0x141c447c56d111e 0xa3e147838691db) (w 0x240e27884fb11e5 0x21fa482c3e7082d 0x5f4239487f890a 0x242620f8428920f)) (q (w 0x242e17682ef0ae5 0x227a1d2c5090749 0x113c21886690ff6 0x243624d826104ba) (w 0x1c9c227873f113d 0x21a39fc25f0626 0x243e192889f80c2 0xe02488c29706f9))) (q (q (w 0xe02489c34307d6 0x238c21249158686 0x9340f749178852 0x246e2c887989233) (w 0x1d5a48ec51903dd 0x175c092491f8af6 0x248e0bb81369243 0x3b248cc5131231)) (q (w 0x64c260492580c2 0x24a62878440924f 0x147a2dac5170b69 0x8c09b492b871e) (w 0x24be2128175125b 0x1e642a584f9084e 0x1932498c58b090a 0x113c45b464d883e))))) (q (q (q (q (w 0x5a41118872916f 0x22b612388ac90e7 0x152c0bd820b02d1 0x188c0ed420b8a9e) (w 0x24ce10d85448c47 0x1e414682fb070d 0x193622d864c80f3 0x24d60ce82fd097d)) (q (w 0xe1a3fcc1490ff1 0x1e341b54937817e 0x24e602480d08f1b 0x24ee2bb84fb070d) (w 0x24f629183cb0aad 0x1b2249fc3b90eb1 0x228a35fc6bf03f2 0x13ec1af46c9895a))) (q (q (w 0x250e176841a9283 0x1ff23fcc5170ff1 0x11743644945839a 0x1b26230851e88bb) (w 0x1b6e1c5833d0db5 0x18924a3c3b90be1 0x984093462584c2 0x986130841c824f)) (q (w 0x23aa20ec2d3120d 0x15f42a648eb867a 0x18e28480628a9b 0x2c23c5c50b0f15) (w 0x145403c40b188d6 0xb8e1e882e280f3 0x16602c800300b5 0x16e19782ad0659)))) (q (q (q (w 0xcb622284f30891 0xb8a197c4611261 0xedc15542e3860a 0x13c35944458762) (w 0x13ce3d0834a8893 0x8ac359c58b0f31 0xcec056836c920f 0xe6420a49318506)) (q (w 0x1fb628987ec9293 0x14124a5c2830861 0xdaa4a6c52d0a26 0xa0c1b6494f815a) (w 0x158c2b0850492a3 0x254e25d85768ac7 0x143c22584750ee9 0x1dd64a1841488eb))) (q (q (w 0x250e28883df070d 0x13324aac321082d 0xd624abc1830316 0x5ac05849598712) (w 0x257626384cd12b7 0x155a387c70f0ab9 0x1e6a4afc529079e 0x258635f83cf07a2)) (q (w 0x258e191831d000d 0x152a4b2c57b0fd9 0x13fc1af49678926 0x142c2c5851e92d3) (w 0x12ae35f84aa8a3f 0x17da321c6bf0c85 0x1afc2d245f78d7e 0x16a635f85a88b4b))))))) (q (q (q (q (q (q (w 0x16ca32ec6bf0cb9 0x1afc2d545b38d7e 0x16c635f85b08b57 0xb9a2f7c6bf0bdd) (w 0x1afc2f542e78d7e 0x16be35f85ae8bd7 0x57a2f3c6bf0bcd 0x1afc32c415f8d7e)) (q (w 0x635f80008cb3 0x23223cdc6bf0f35 0x1afc31148c98d7e 0x191e30e86468c47) (w 0x110a21ac2870869 0x51620f814508b6 0x3a35fc3130999 0x1c2400680070016))) (q (q (w 0x25ae2d982aa8e13 0x3d205cc0b90701 0x50a0bdc17d02f6 0x19141df41438256) (w 0x9ac4b5417d8bd2 0x13e428082148bd3 0x191609c8680842b 0x110a0a2c5170289)) (q (w 0x49c310468188ae 0x23de14988f692db 0x1d1a4b7c7ef0895 0x28406647478a46) (w 0x25ce2e680cc92e3 0xa724bac47d0f35 0x143c2b749778506 0x7bc13e881e92f3)))) (q (q (q (w 0x86010827a903f 0x24b6213892d0849 0x1fba4bdc33b0c4d 0xcf44ac497d871a) (w 0x25fe19e88d892b3 0x1cf43af82410e4d 0x22062d588809303 0x23f24c1c04f02b1)) (q (w 0xb9c33b48fd8076 0x261e01d8296930b 0x252a4c4c49f0f35 0x19944c5c72709d2) (w 0xf2c49e86ab0f76 0xc4c1e58400931b 0x1efe3df8702931f 0x1aac27486651295))) (q (q (w 0xa0c24d87030f7e 0x264e01a82969323 0x4da373c1f90dcd 0x94c07a4995803e) (w 0x265e04d896a84a7 0x155a4ccc1c903b1 0x25a4cdc3cd094a 0x25e1a081cf016a)) (q (w 0xc2c15282c30811 0x267602782a48683 0x101420383b30621 0x2b405785b2880b) (w 0x149c10c8542933f 0x17aa4d1c79b1343 0xe43f749a58946 0x26a62918702934f))))) (q (q (q (q (w 0x5ae266816b098d 0x190a4d5c39b06b5 0x23924d6c1df025e 0x29c04949af8b2a) (w 0x26c627184328127 0x17fe2d785ff043d 0x332373c6e70e35 0x133238dc041015e)) (q (w 0x25924d9c2e505b6 0x259637086ef07ce 0x5540ac81830249 0x1260248158936b) (w 0x15444dbc5210aad 0x26ee26387149373 0x9624dec7ed0ddd 0xa6c06649bf8342))) (q (q (w 0x36c07e49c186da 0xccc4e0834e9387 0x218c11284b49383 0x5cc0ca81ee896b) (w 0x16542a7825909e2 0x182411941958dce 0x12ec12785fc8c13 0x9fc4b548638a1e)) (q (w 0x24842f5496b84de 0x27160a584469243 0x14603580510079 0x11c6238846f0d0d) (w 0x271e16c82e1098d 0xb84294c5290555 0x6524e4c55d0ab6 0x81c2ad41959032)))) (q (q (q (w 0x62c265452b8a56 0x24a20c5c1a302ae 0x206622b84ad083e 0x24a60d281a30bd5) (w 0x272e1de83b50c41 0x4924ccc2191331 0x9fc14182ab0bb2 0x17662738540824b)) (q (w 0x25ae135828512d5 0x10ac491c01b1245 0x144c11e86c2939b 0x107c25686808d87) (w 0x144c3bd46818a1e 0x273e22b84248ef7 0x273a4e8c493026d 0x1b9c11c49cf883e))) (q (q (w 0x5a637381688473 0x1f523b2c6e70ec9 0x1b9c11147d58dce 0x1f3e37387ce8447) (w 0x91a3dbc6e70f6d 0x1b9c00342478dce 0x5ce3738172800f 0x2a33ac6e70ce9)) (q (w 0x1b9c006400b8dce 0x22263738888801b 0x82a422c6e71089 0x1b9c456420b8dce) (w 0x21ce3738872915b 0x50a4b1c6e712c5 0x44434a41438dce 0x1b9e22d89088d2b)))))) (q (q (q (q (q (w 0x24262b989350209 0x93e287824f12a5 0x5a23b9c2230ee5 0x3d4077805f01b6) (w 0x9140b449538446 0xfd435349d38492 0x5d42a949d587da 0x1f7e27e87de93af)) (q (w 0x17a24ecc49f0999 0x128c2ac45e984de 0x164418d841693b7 0x274c40581688b23) (w 0x277625184c89017 0xa722d6c5e70b59 0x222412c45e7857e 0x2ec05a86f693bf))) (q (q (w 0x278636b84cc816b 0x209a4f1c9350205 0xc8c32449e58266 0xf94324431d863a) (w 0x27a61f6864893cf 0x234a4f5c10b0d71 0x20124f6c2e304fe 0x124c0b448058936)) (q (w 0x17f62bd85fc93df 0x27724f8c783131d 0x25cc32049dd8f96 0x25d623d897492e7) (w 0x19224f9c1a1119d 0x9ec3e749f581ba 0x27e630b82a293ef 0xda24f4c3f513d1)))) (q (q (q (w 0x267c15549fb84fa 0x41449a857693fb 0x172c3cf89c0926b 0x17ee2f985fb0e7a) (w 0x1aa23cfc1a10ea1 0x1a3446948db91b6 0x1e6a469c49b0506 0x131a4e0c3bd076a)) (q (w 0x138c17448bd917a 0xba64c882830e4e 0x1022271c49b0796 0x9ea4ffc10b0632) (w 0x9240f74a018642 0xd343c184009407 0x2816190841a8f07 0x281e1ed83e50c92))) (q (q (w 0xf9c504c1190829 0x28361f389009417 0x197a507c0dd01d9 0x18542634a119042) (w 0x28561d8896a9427 0x1df42ca83cb0e15 0x40250bc53b0dd6 0xc442fa49f593ea)) (q (w 0x4414d899f06d2 0xa6e17e81048023 0x1c8a2fac52d12cd 0x259e1e183cb0fda) (w 0x5b6103816d0bfd 0x101a174c49b05d1 0x18a2ffc4c70dae 0x28541a746d790f2))))) (q (q (q (q (w 0x1dc243cc7d7069a 0x13ca50ac19d0f62 0x1344154a1984d2 0xccc4f8834c9057) (w 0x286e0ff86ba93e3 0x153411c4a1d83f2 0x18ba2a6c5710473 0x18be296856f05f2)) (q (w 0x13043f781990ee1 0x138e27186e2943f 0x1f8435789b70a9d 0x42c49c49b78e62) (w 0x42c400872b1273 0x28864b987309003 0x55413e81390ee1 0x17e439e815b06d2))) (q (q (w 0x175c4944a238be6 0x132a512c9b502b2 0x110423c89290932 0x9f414c85530b56) (w 0x1a141a7836904de 0x176c2f287810e7a 0x72410b8a250bba 0xccc511862d03be)) (q (w 0x2b4057841f085e 0x132e050804f1442 0x24a24fdc73d13f5 0x16f40ac862d0392) (w 0x25cc4a84a238bca 0x217642e80cc92e7 0x17a2513c25b0bd1 0x1b8a514c0af015a)))) (q (q (q (w 0x231429086e90e06 0x12642a7832f0d5e 0xccc1b589b70fc2 0x1efa4dbc3cb03a2) (w 0x7bc0a486e30506 0x124c37489d302d2 0x14842988553065e 0x744360833309fa)) (q (w 0x153c4db80ab0796 0x26b24dbc1f903fa 0x28451085fb0082 0xfdc17688a0935b) (w 0x7bc08280fd031e 0x92403789ad0156 0x1ad434a82230302 0x14bc19786e91002))) (q (q (w 0x1b64366836309fa 0x15541fc81d10d82 0x63e10b80a10796 0x138e17c88c509c5) (w 0x41407e80dd0d4e 0x60403789ad0156 0x274c35a86950446 0x1ba424984911002)) (q (w 0x85c0c7832f0a96 0x1b643668333136e 0x7f41e581d10d82 0x6060fc8a1d0142) (w 0x146c371849900c5 0x13e429087030aae 0x22860278a20831f 0x21e24d6c0a10796))))))))) (q (q (q (q (q (q (q (q (w 0x1aa435587810f76 0xf2c36c8333031e 0x420c7c58b0dd2 0x232c4da40118192) (w 0x18b42eb83ff09ce 0x17942de8a2301a2 0x1f5a064c0a10b9a 0x1b64199864112d6)) (q (w 0x27b422245d78762 0x34409883ff133e 0x442eb85cd0192 0x2841a6834f0762) (w 0xf2c4d680ad015e 0x27c2008c6d90666 0x4c406445d78142 0x175c222899f008a))) (q (q (w 0x1cf433f87d7138e 0x4431a862b0c62 0xccc1e589ad015e 0x138c1fb40118db2) (w 0x1bc08280fd01ba 0x11e42a882230492 0x2ac056818f0022 0x200435a8695135a)) (q (w 0xf2c0c0858b0dd2 0x1b3419983630aaa 0x7f450e80a10d82 0x1dca008c1f907f2) (w 0x32636088c50976 0x152a0c0c461097d 0x1fb44ea818f8922 0x4439286ef0a5a)))) (q (q (q (w 0x18b2008c1f90a76 0x9a44b587e30396 0x116420f834f06da 0x170c37187810e7a) (w 0xf3c06689730b8a 0x1b6419985fb1142 0xa6a1fbc04f0142 0x1dc450f81e707ca)) (q (w 0x116420f84411182 0x42413e82830dc6 0x173439e80d106d2 0xa6e1b186350c56) (w 0x116420f87e30995 0xa6c1a782690dd2 0xfdc05581d1065e 0x155436c86cd009e))) (q (q (w 0x7f400887630dc2 0xccc50e80a103f2 0x17dc10381da888b 0x10c421b855f09d6) (w 0x288c33386af025e 0x190431e87e10b7a 0x1b8c24d828306d2 0xd3c13785ab088a)) (q (w 0xccc19786e90536 0x2ac36c855503a2 0x13c1fb80ad015e 0x7f436680110dc2) (w 0xa6e0fc8a1d0142 0xf3c1b385e91079 0x2bc056829b07a2 0x1b34199804f07ee))))) (q (q (q (q (w 0x7f450e80a10db2 0x7e4008896503f2 0x4628681f9101a 0x4414dc1f90dc9) (w 0xd3e22786e28023 0x202a1fbc7fd02d1 0x52450a443185f2 0x111421884c0888b)) (q (w 0x7f4366443193a6 0x132e483832e888b 0x11140a784550dd2 0x4da008c1f90022) (w 0x1cc0b444e382ea 0x175e0ce87b08abf 0x1af216bc2d70c91 0x1d922f4c01103ee))) (q (q (w 0x274421445fb8d96 0x21fc4444667884a 0x1ec625d84428ee7 0x1a3c06d85310b8d) (w 0x25223ddc3cb1002 0x5241fb47ed8786 0x111a1fbc51703de 0x78c27b81690bae)) (q (w 0x151c1fb85d7839a 0xfde20f8517125a 0x1c723b9c6cb0ee5 0x8ec12c87730f76) (w 0x1e4a3b9c6d50142 0x1b0e36189e90922 0x65220cc3e50831 0x8a43b9870b0d96)))) (q (q (q (w 0x8ec0888a210156 0x17a436a80a1009e 0x105438547738022 0xd241cc83c30796) (w 0x4443b980c306c6 0x1b3a3b9c5e90022 0x443b9879383ea 0x28444f68a288ee7)) (q (w 0xccc02784551442 0x1e4c4f883b10626 0x285c38e870b0142 0x4438c86f50daa) (w 0x1dcc2ca85930bd2 0x113c38945e983e2 0x1c8c11486c28ee7 0x17a4008853b0efa))) (q (q (w 0x5a40a187b08bd3 0x17a437541438a1e 0x12340b440118022 0x3740338648891b) (w 0x5a22f4c0ef01ea 0x5c427046c3928a 0x109a3d8c92d084e 0x4123ddc92d02e2)) (q (w 0x115c45c47fd93a6 0x20f64e9885a901b 0x1b5e27c85210dad 0x175e4e985010bad) (w 0x1b0a42dc53113dd 0x1b0e2a8849313a6 0x21e62a584f91259 0x88a020c041019d)))))) (q (q (q (q (q (w 0x154a431c54f10c6 0x216e111854f10b6 0x287a43fc1491405 0x1fe40f784bd0176) (w 0x116428481490492 0x199e13d86669143 0x110c220814b0fdd 0x275c41348b98982)) (q (w 0x4d441349078926 0x233612688cc928b 0x26223fcc4bb0ff1 0x18416a4949893a) (w 0x216c2eb883c92cb 0x175e28b841f120e 0xd1a41ec51710fd 0x25ba04ac095075a))) (q (q (w 0xeb603b8073033a 0x219a43fc38912fd 0x97c32e48678a2e 0x197622a882a84bf) (w 0x282a415c46b12e9 0x11b44a4496b8b12 0xeb60cb83ac9293 0x264225ac2430969)) (q (w 0x113c174496f889e 0x25ce18289ec85d3 0x2722092c2850249 0x161c25a497584ba) (w 0x49612e8124896b 0x1b0a12ec83912e9 0x114c38846c38446 0x14c4246471188aa)))) (q (q (q (w 0x1236111854f0aa6 0x7ba4bac3cf144d 0x279a4bfc4f109fa 0xbd44d3498987b6) (w 0x269e38b86ce9323 0x20d64e988351015 0x10da138c98504e1 0x4c40ee49ad8cca)) (q (w 0x116425c88a2936b 0x262420b49b7883e 0x141c3bc49c78226 0x2726164827a8ef3) (w 0x203620f892f1019 0x12640f782310ab9 0x2ac223832d0a02 0x1d7c3eb836b04fa))) (q (q (w 0x15761e585170e7a 0xdaa497c4f90a9d 0x163449549d1815e 0x175c0f288a093a7) (w 0x246a0f2c45910b6 0x175e22b8485101a 0xde2450c9e1080d 0x7e437043798146)) (q (w 0x14243ff892b13ab 0x26f2386c53b0e1a 0x26f644683c30796 0x26f408480c903c9) (w 0x14243ff89d306c6 0x1c3437483130d82 0x19b2064c01108b2 0x17c45c889b0f76))))) (q (q (q (q (w 0x79620f81610926 0x2ec36184bd143d 0x79449684310a8e 0x200444686b50212) (w 0x3243b787250796 0x1ba4360804f0626 0x274c26b853b06c6 0x2314284841f0ffe)) (q (w 0x7e400884590e1a 0x21ea064c7b9065e 0x1eec26c874d04e6 0x107c22b8485084a) (w 0x10c600886ff0e3a 0x151e02783131119 0x10c44b386bd0d9e 0x964298868e8863))) (q (q (w 0x42c11d82290a9e 0x10c635e84310212 0x1c743678a170a8d 0x1af437584310b26) (w 0x7c1b045318192 0x110a336c27909be 0x1bdc1fb814b03ca 0x145c365866d016a)) (q (w 0x22ca0f2c379083e 0x25fc0f785510a06 0x24c05a86f70296 0x8a41cd837903ca) (w 0x1ae429881090476 0x285c2be871d1002 0xd8c1fc84310b26 0x1b3c35e80110dfe)))) (q (q (q (w 0x79606485170dd6 0x5ce12c81af02e5 0x9a4096847910a1 0xc5c32e885f099e) (w 0xfde22a804f034e 0x1db411d822902e5 0x1b2c375870b0b2a 0x19fc30b83f70d72)) (q (w 0x1c2c37585950b92 0x1b3c2eb871d134e 0xbac32443f78e16 0x64c29789c70896) (w 0x9642a784910292 0x8ec11489af10b6 0x1c2c2ca85170d96 0xfdc20f81090dd6))) (q (q (w 0x32606486bd03ca 0x5a20f2c04f0439 0x58442d421d8292 0x17405380f487ef) (w 0x14c603881048863 0xbb404243e587ca 0x10aa176c071020a 0x1baa2ebc49104e6)) (q (w 0x1722386c0c903fa 0x7d4386476f93f2 0x13dc40f40c98192 0x155c1188499065a) (w 0xf2c2ae84e50482 0xcb63af873d0a2e 0x7ba27bc1cb03b5 0x76a2aec247039a))))))) (q (q (q (q (q (q (w 0x28c380470d8392 0x16341c786368e03 0x21464838878903f 0x98a43cc4bd0895) (w 0x9cc15c800b001a 0xb84339487b84f2 0xb861b7878d0cb2 0x5ca32cc2290f31)) (q (w 0x3d40bd87370eca 0x4841cd46738452 0x13ec1af835b0ce6 0x1bfc11488e50a9e) (w 0x26400883630d96 0x502339c6eb0192 0x1cde2d282c30c1a 0xd8c1b583311355))) (q (q (w 0x226e39e80110dfe 0x11541cd863f10d5 0xd8c06380c50626 0x4437f80c90132) (w 0x1c740fa86cf0e16 0x197c1cd863e818f 0x226c308804f08aa 0x1c740fa86cf018e)) (q (w 0x164c37f8a170e16 0xd8c37586730b2a 0x31e06480990022 0x902020c0af0081) (w 0xb843c6836b031a 0xb8619f83ae8483 0x1b8231fc1fd018d 0x1b0a339c0c7103e)))) (q (q (q (w 0xcb436b812b0292 0xcb61e5875f08b2 0x197c4c782850e6d 0x18440278455102a) (w 0x1b6437486cd0c9e 0xcb404d809f0022 0x19cc31f80c70192 0x7e431f80c7065e)) (q (w 0x31c00887ff018e 0x1cf43af82408193 0xcb622a899c8483 0x32606484db018d) (w 0x31a26dc52d10c5 0x33a064c0c91006 0x1b0426d463f9116 0x31c06485790ece))) (q (q (w 0xdaa064c6bd018f 0x26921b5c3cf0672 0xc3426784cd08fe 0x254a23fc6211252) (w 0x1ee406444db821e 0x7dc37540c9818e 0x1fe035807e8ce7 0x77a361c2e710c9)) (q (w 0xd6a36bc1590f5e 0x118444c4737867e 0x1ebe19f83588f1b 0x203211cc2390c5d) (w 0x2036242862f88ae 0x1ae240fc4e906d1 0x1dbc068404b8096 0x1a6634c82a28edf))))) (q (q (q (q (w 0x22ec257874d10f5 0x13723a6c485118a 0x164618d859105f2 0x218e215899506bd) (w 0x262a432c24311d1 0x116c0a1486b8932 0x226627d83589117 0x1d5244dc4f113a5)) (q (w 0x212c3d74755871e 0x108444c47af8a5e 0x99a210c5530a9e 0x13ec0c7800b0572) (w 0x21ec1ac83790126 0x153c210889a831f 0xd3c3744267871e 0x212e01a8104869f))) (q (q (w 0xba20d9c1b302d1 0xf02174c96f09ca 0x208c04343c18c8e 0x208e022899e8c8f) (w 0x12a23aec0450eb9 0x11a2254c557031a 0x4b4215842d083e 0x133c0ac826908f2)) (q (w 0x1360d3804d1062 0xaaa418c1350855 0x11b44dd48998616 0x26c2d9489b88d6) (w 0xa0c36848b3813e 0x22e61e182e88da3 0x7ba3f5c33f0fd5 0xcec4a748c58176)))) (q (q (q (w 0x2bc145868c8677 0x1260d38048920f 0x231211ac2350b8d 0x164c37545c78296) (w 0xbd425f48c58b16 0x25fc1c38199087e 0x144c2b8857309f6 0x11040b28168887f)) (q (w 0x13e4299853510ce 0x161c256884512f2 0xc4c44d4165847a 0xe3447744ad8e2a) (w 0x1c5614d8718897f 0x147a2bdc57b0415 0x12bc348484588c2 0x226e2ce88f08d23))) (q (q (w 0xe1a46bc12111ad 0x21ec1ac48f1852e 0x1ed63da834c929f 0x1afa3a6c58b0e99) (w 0xb6c40f46bf88aa 0xf643bd42db85ba 0x14be29788dc85bb 0x7e437f481f8b2a)) (q (w 0x259e2ca88dc92a7 0x94443d859108d1 0x1524431885103f2 0x13e40fa881f044e) (w 0x89e27d859503e2 0x5cc12c89f30d71 0x1c4c391871d0eca 0x99c48d84930d7a)))))) (q (q (q (q (q (w 0x32429682270aa6 0x259c4a9859503e2 0x9460fc86ca844f 0x89e1288119044d) (w 0x21fc43683dd031d 0x7e4383833d0712 0x89c4a98595103e 0x109c0bb892c844f)) (q (w 0x440fc870684cf 0x2fc0ca4227844e 0x89c40f82b90eca 0x26bc24984910242) (w 0x24da0cac5950452 0x6541ee841705d6 0x8a4090854f09f6 0x65611385190b2a))) (q (q (w 0x107c225812b0439 0x6560fb81948257 0x876175800b052d 0x2402113c3e10829) (w 0xf84480429787ae 0x152627886888573 0x1a022a7c44f12ed 0x18da01dc8190076)) (q (w 0xc5c02645918b2e 0x16561e582e8809b 0x1f12340c4590851 0x25242634689862a) (w 0xce41e78726903f 0x218e230891690a3 0xf4a2f3c2c30bcd 0xbf449d43d3898a)))) (q (q (q (w 0x1316082851105ee 0x23c243fc3c31139 0x15c42b984fb0966 0x94436044b38a22) (w 0x9ac23d873284a3 0x168e2d1856e8e67 0x1dc422188ef0a71 0x1dd244ec50908b2)) (q (w 0x1ebc3aa818f01ce 0x163428689d30842 0xf3c4e840e7871e 0x26c1df85b10672) (w 0x63e314809f0142 0x4662c481191209 0x146405f823b03dd 0x108605f8834877f))) (q (q (w 0x18a6285838d06f9 0x1302399c3bd0e65 0x66622384410332 0x25c23aac38b06b9) (w 0x7e43244775809e 0xabc15987af8d4e 0x1002159c251056e 0xf7c31442b78772)) (q (w 0x10ac0ba87e88c53 0x5c4417417b82f6 0x20be24d894a8fd3 0xdb2478c7e904b1) (w 0x1f642a7436d89ca 0x16a21a5c3330696 0x1604506454f8136 0x13d627a835a8b53))))) (q (q (q (q (w 0xc2c480c3bb0811 0x18fe027863e920b 0x1b22348c28d0d21 0x121c21245998b32) (w 0xcf43aa46c988c2 0x8c00f8754922f 0xbe41be4755867a 0xdfa48dc5150882)) (q (w 0x21a49bc2f505f2 0x3d2040c08101f2 0x502076c0ed041a 0xf5c48a40f9857a) (w 0xaf620f8680841b 0x20b2340c3eb10f5 0x15c42b681e90872 0x7a42b9482d87be))) (q (q (w 0x240c41d8629114a 0x1434416862989f6 0x20b61ef838d0b02 0xf7c1c685810c51) (w 0x7a449b81808c53 0x18a42b8856d0496 0xe342c0850d105a 0x27020c0c4bf07be)) (q (w 0x15e424141e98942 0xc9444a4483849a 0xbde17b8992897f 0x114c40a8619086d) (w 0x15e61e587a68adb 0x962314c7430801 0x7e436a47438f6e 0x1e9e1f984b48dab)))) (q (q (q (w 0x1a020f2c1e50fe5 0x694267468187e2 0xea428241a588aa 0xd6c04680910702) (w 0x24620f8515067a 0x273a1d4c5150d21 0xe1a348c87b090e 0x402416c0bf0a32)) (q (w 0x1fba41dc0bf0222 0x15da01dc8190076 0xa04513481993c6 0x1d2439d48a5850e) (w 0xdf2175c2ef05d6 0x1cee285838b067a 0x153211cc5110471 0x8e22a6c57d0a22))) (q (q (w 0x115c1d442398afa 0x12a6254855a8753 0x1002210c10f0841 0x23822bec3cd0606) (w 0xf0c3e247498526 0x23861c1838104fa 0x23d4475808d04c9 0x14ac11942658e76)) (q (w 0x148c2ad8891031a 0x2812303c61f0c0e 0x183c0a049158b3a 0xa8c07c82a09277) (w 0xa86035808281f3 0x6bc33a87b7102d 0x205e299888e835f 0xb52447c27910a5)))))))) (q (q (q (q (q (q (q (w 0x121c16a495380b6 0x1f224b3c06110f6 0x14b42b8820b0336 0x236413288828337) (w 0xa3a105c33d0716 0x116c4f24265817a 0xb4413d428f883e 0x27c2a747c9803a)) (q (w 0xb6616c82da8a9f 0x43c33a82371385 0x7bc11780fc846f 0xb5216dc1cd01b6) (w 0x6344c2496f939a 0x257c39784a90a56 0x1baa295c523079e 0x27120f9c1f303e2))) (q (q (w 0x1f924afc5170526 0xad426043438686 0x145c2e347e588ee 0x112442481568b8f) (w 0x15ac2b3819a8893 0x175c27185508337 0x66c2258293068e 0x25340f78247051e)) (q (w 0x52c0f9841f0a2e 0xe522b3c4910a5a 0x154427185d70af6 0xa3c0cd844308b2) (w 0x107c28b824b048e 0x66e248852d03e6 0x116421c85fd0729 0x124420f84270bae)))) (q (q (q (w 0xa3e29685508497 0xa3c27181751115 0x145c149819b0496 0x12440a581f3083e) (w 0x11d4116828e8337 0x107c2b381cd0336 0x66e00584910296 0x3043b8891f0735)) (q (w 0x12440cd80390166 0x1f7a059c00b0296 0x103c48c819b849a 0x47402d424b85aa) (w 0x1594101825905aa 0xe6c19e83870ad6 0x145c22587710496 0x107c21589230296))) (q (q (w 0x7ba125c64d03e6 0x16a147c5050ad2 0x92c1c882d500a2 0x138c49181370fd2) (w 0x2c0f9887b0856 0x2ec0a5841f0c9a 0x1dc437540518566 0x250c1ce424b8296)) (q (w 0x7bc28181f70732 0x52c3b8824b047a 0xacc05d80510a2e 0x91c0e685c680a3) (w 0x12ec028849502d2 0x52c20f85170896 0x14612882b30016 0x1254125c87b0849))))) (q (q (q (q (w 0x12ec0b4839908eb 0x15bc0e681f90872 0x8f42c4897f03de 0x5a22b3c41f0a2e) (w 0x1b9c3fc81330aba 0x80c2aec51708b6 0x159c0f9839910f6 0x52c00582930072)) (q (w 0xd1c0cd828e8acf 0xe3c2c084591146 0x52c20f85170ace 0x14401c829304a2) (w 0x238c45d419b8566 0x7f443d8567857a 0x7cc0cd839b072e 0x66e15980510526))) (q (q (w 0x5c424a811b12a5 0x2c0f98923026e 0xacc02880350062 0x46e0cd839110f6) (w 0x91c4bf81f70b45 0x10ac21484950872 0x21ec1c983910236 0x2c0a5841f0a2e)) (q (w 0x14401c82510166 0x3d2059c19b0566 0x1254213826709c6 0x7cc20f81cd02d2) (w 0x1fe406a80d31232 0xe4128800b0296 0x34e15980510336 0x25fc2bb840d0add)))) (q (q (q (w 0x35411e86ea81ab 0x2cc1ca80d30872 0xe4149814b0a2e 0xacc028819b03fe) (w 0x1baa028c19b03f6 0x80a059c1f703fe 0x1aea069c1f30ace 0xccc369879d0142)) (q (w 0x71c09686df0dba 0x11644518563084e 0xd1c20f82030c6e 0x34c167826903e6) (w 0xacc14980510016 0xb344b740d38166 0x67a06ac2d305a2 0x46e25d856f04aa))) (q (q (w 0x9543dd843912f1 0x138c3f34171883e 0x107c4bc8439084e 0x8f40f9897f02e2) (w 0x5c615980390296 0x2a40b8825704a5 0x125420f81f301aa 0xd44bf811b02d2)) (q (w 0x52c11e81ef039a 0x94415980390a2e 0x2cc159800b01a6 0x356281835881a7) (w 0x91c10184951175 0x21ec06a81ef047a 0x9440f9851701a6 0xe4028800b0296)))))) (q (q (q (q (q (w 0x1572028c0b30566 0x4cc0a140b390f6 0xa3c16781cd084e 0x116c20f85170aba) (w 0x1440598347028a 0x52c12882930072 0x239a005c2b30016 0xe60a585170522)) (q (w 0x21ec12588ff0579 0x22ea028c459083e 0x2242059c2d305a2 0x40a069c72f031a) (w 0x6bc043410381b6 0x50e2c388648237 0xb7208bc11707c9 0xfbc17541458a66))) (q (q (w 0x596289816482e3 0x4aa0fdc3f50989 0xa3448d412b8a2e 0xa3e22986d084af) (w 0x20ea148c44f105d 0x11b436142cd8476 0xbae087883485bb 0x6ba1cac41f1139)) (q (w 0x113c46941af823a 0x10e622a847e87cb 0x13223fc8390c0d 0x37c11a404d829e) (w 0x189a06fc5370f6e 0x12a211ac47112da 0x14a433b82ab079e 0x1214427881c88e3)))) (q (q (q (w 0xe3c2d444c58b26 0x3c602f80f089c7 0x2442294c46111f1 0x13ec27882ad1206) (w 0x15764b484288a6f 0x10da2b1c0c11239 0x82a0c6c189031a 0x1d3c3ba443787c2)) (q (w 0xa3a2b3c33312a2 0x289a2b4c3331042 0x6622b5c3cf07a2 0x114441f456f8fde) (w 0x168e2d387208af7 0x16a629980dd1031 0x175e29983ed0ae1 0x289a2fec1310b65))) (q (q (w 0xd441a68335066e 0x189e027872c8c0f 0x32e065882301a1 0xf1415583111201) (w 0x34a188c4050792 0x19d443e44058796 0x127c09e84328c9b 0x127e13f88568867)) (q (w 0x1b4a13ac27506c1 0x6ec0d946778daa 0xf1419c87868367 0x1b0e02f87908377) (w 0x5121d5c3ab01f9 0x1f1c2da41458b12 0x2fc21f46d182d2 0x10041608540887f))))) (q (q (q (q (w 0x258c32642c18776 0x69623e81a48c9b 0xa9201dc1430075 0xad440b46d3808e) (w 0xb1616182c48dab 0x1b9e28785330ae1 0x40a396c23f0f6d 0x40e33a81b70eca)) (q (w 0x19da0dbc6910d4d 0x2014381474f83e6 0x29c05182b28f0f 0x1e7605089468f23) (w 0xeba269c4d30f75 0xbec07e43af87b6 0x7c433b42fb8202 0xf6e0e5897a83e3))) (q (q (w 0x1b60a3806d033d 0x6c444487b71025 0x9cc23941b18222 0x116420f82bd084e) (w 0x8c50047bb826e 0x1f9e04f89968fbf 0x197a3ecc7d906a1 0x12641898455117a)) (q (w 0x197e22c841f00c6 0x19b622c841f0cd9 0x201646087eb0015 0x14240f6866d0565) (w 0x1440064813883e 0x7b43f28533136e 0x58c0b0841f0a12 0x1b9a006c1f30f76)))) (q (q (q (w 0x66c12683ed0a3a 0x66e239892c80a3 0x91c1b8851d0ae1 0x14243fc86d10f8e) (w 0xca21b8c459083e 0x1fe436842ef85de 0x124c0ba88868653 0x107c3bc8371104e)) (q (w 0x24da0bac25108b2 0x203435943ed83d6 0x1a239c1f303fa 0x4dc24381cd0f66) (w 0x1ec23bcc92d02d2 0x122409a84251392 0xe5c05087890ef2 0x142431b81ff0d76))) (q (q (w 0x116443381f30cee 0x1bb429186dd0d82 0x107c22e86ef08e6 0xd141d2477983f2) (w 0x107c4af8129039e 0x236c49e41cf88b2 0x11dc0e786df0666 0x8c13d81630562)) (q (w 0x1094213892d04d2 0x12641fc877909a2 0x1bbc22c8063095e 0xee40f9841f08ba) (w 0x7e436e84730dda 0x17c0ea816888e7 0x218c1ab80f501de 0x1f4431740ef8862))))))) (q (q (q (q (q (q (w 0x1ad434a80ef042e 0x1abc3a086571152 0x1b7c49e83cb0d52 0x1b0424c85090716) (w 0x18c25781b7067e 0x1d34376852308b2 0x3be20f845d0dde 0x1ad434a864704c5)) (q (w 0x1abc32b88a906f2 0x756360893d0796 0x1fdc4af80910251 0x109c133827903aa) (w 0x18dc26884d5084a 0x6dc35d86ed01de 0x142423981ff0e9a 0x1bbc25788670932))) (q (q (w 0x7f40f984d308ba 0x7e422c841f00c6 0x3be050893e8123 0x158400688051025) (w 0x3240fe86370cda 0x107c03181f30186 0x1ad2006c9b708b2 0x210c23c80810bbe)) (q (w 0x5c12587e30166 0xcfc1a987d509be 0x7b41d285710c16 0x78c3d587f908aa) (w 0x26dc3f7844703ce 0x7f4366851d0a12 0x116420f86e907f2 0x14cc23a86a68103)))) (q (q (q (w 0xc02840b38f8e 0x3405981ed0102 0x94428489b70ff2 0x7cc06180c906c6) (w 0x197a006c459083e 0x1aac35687c10cfe 0x24f400686ee80a3 0x7f4366804f00a2)) (q (w 0x116420f80630932 0x30c06486ed0dd2 0x197c366400d83e6 0x7f4366804f0dd2) (w 0x3bc31886170cfe 0x324376800d0dba 0x286c0f986770186 0xcd416f83d4801b))) (q (q (w 0x9a427988690c66 0x125437684250772 0x13042aa837102ea 0x107c03182ad0576) (w 0x28437286d904a2 0x115418981f30cee 0x7f4366804f0dd2 0x3436f81ff0d76)) (q (w 0x13943c4405188b2 0xee4134813509e6 0x1b7437687cf13ee 0x199a040c6e90626) (w 0x1b3422a8081128a 0x42443e40818dd2 0x17342f280d10892 0x111c17e86850272))))) (q (q (q (q (w 0x199c29c84c1098e 0x66c0e2837108f2 0x1441778081125a 0x18c24c83f90a12) (w 0x1b740508251083e 0x11540f986770626 0x7f4366804f0dd2 0x3436f81ff0d76)) (q (w 0x185440a405188b2 0x11e413e8129898e 0x12ec25e892d0332 0x1b3422a805102c2) (w 0x7cc28481fd0626 0x1ba420f80630932 0x14622c81ff0d76 0x9f418984550251))) (q (q (w 0x12f4496819908f2 0x126420f81610976 0x2892094c6cd0dd2 0xcb401682690fc6) (w 0x17943e08775102a 0x131c342867d0b9a 0x8143728313009e 0x19dc496816908f2)) (q (w 0x73a09ac6cd08aa 0x130421284270ac2 0x4d404082ad092a 0x18dc3668129009e) (w 0x1b74050805103fa 0x7cc33b8509085e 0x94420f80630932 0x1b7c0ff86bb0dd2)))) (q (q (q (w 0x14622c8091001a 0x4a426080b31025 0xe2c19e81fd04ae 0x257c0ff86bb00a2) (w 0x7cc284800d0dbe 0x94422c841f00c6 0xc2b7400d8122 0x1f3c0bc8137055a)) (q (w 0x107c28488bb057a 0x7e4006405188b2 0x18e1c686e0801b 0x42408f884110bd) (w 0x19dc36e80a101da 0x248c35d804f08aa 0x4dc3aa86e9003e 0x22ec15e812d02f2))) (q (q (w 0x168436681f303fe 0x2060fc80630c6e 0x1b842c6838d052d 0x4dc0fc8491000e) (w 0xaf40f988bb02f2 0xdec48e4091851a 0x1b4412383750a06 0x24404085550ff2)) (q (w 0x5e41288459083e 0xdfa040c8bb057a 0xdc431b856503d6 0x11642848441088e) (w 0x18c1f64091883e 0x111c22080910332 0x22ec15e81790102 0x9440fc841f0a12)))))) (q (q (q (q (q (w 0x8342d0408188b2 0x9dc00340918686 0x58c3b184768167 0xd141678505125a) (w 0x21ec05982b304f6 0x257c31b81e30122 0x2fc04081f303f2 0x110414688a30886)) (q (w 0x18c20f84590a12 0x158429c409183f2 0x24b40e781610a92 0x7cc22c841f084e) (w 0x244c38440b38c6e 0x6640b085388253 0x4a42c688ef0336 0x18dc49b80b3059e))) (q (q (w 0x20405f809100c6 0x7cc22c841f0a12 0x41a031c00d03f2 0xbf44098505012a) (w 0x23040f181e705f2 0x14e41ca84c10fca 0x66c040c16102c6 0x116420f85090b1a)) (q (w 0x1682048c63703e6 0x24204ac7050192 0x2044964091859e 0x142404a858d0122) (w 0x11640ff8637083e 0x1b82040c1f303f2 0x18dc0fc80810b02 0x7ac4c887708103)))) (q (q (q (w 0xca402840818102 0x1f3c33682b1068e 0x141288459083e 0x7cc45d8179026e) (w 0x16343824091857a 0x144fb40958192 0x11dc2828813068e 0xab415a819b02c6)) (q (w 0x228c0a581e30fde 0x24404084430882 0x14240ff8637012a 0x2060f98459083e) (w 0x58c1a384771035 0xad413d819b000a 0xe3c4be8051055a 0x110c0a5844103e6))) (q (q (w 0x24620f850908b2 0x66c1d2816308ed 0x14415682b506a6 0x116420f850901e6) (w 0x2442d081e3072e 0x11040f981f90102 0x142422c84430296 0xbd44be4091883e)) (q (w 0xd1c0f183a4812b 0x27dc0b180050fca 0x52415682b50336 0x107c28484470332) (w 0x161c781f308b2 0x58449682cf0335 0x107c02880050a72 0x24437081f308b2))))) (q (q (q (q (w 0x2a002c1f90102 0x2400189f70562 0x107c45189b7012a 0x1b9a004c38f08b2) (w 0x1c4fb400b87b2 0x28408f86b680a3 0x172c3fd80d10cba 0x13c22a81550bc6)) (q (w 0x1aec36681090cee 0xb2409684170dd2 0x1254212842704d2 0xe3c12885710f8e) (w 0x2c02883e70b02 0x24223813903ce 0x1fe44ea838f0b02 0x107c2848005136e))) (q (q (w 0x7e4031808108b2 0x160ff81f3001a 0x1b7a004c0110e09 0x18c00281ff0192) (w 0x1b82002c1f903e6 0x3b2028c1f9071e 0x248c00f86e10226 0x22ec15e88630912)) (q (w 0x132c20f81f903e6 0x109c3ef87b0803f 0x44c0f980ec80c7 0x121c01087c90996) (w 0x7cc2cb80630912 0x7c370841f08b2 0x275200fc1f900a2 0x34002801f0b22)))) (q (q (q (w 0x1c04159400583fa 0x21fc34c400d8862 0x13c47080ab0c7e 0x255403280f6803f) (w 0x861d78113000e 0x14619e838b06b1 0x18a2003c275000d 0x268a031c3b30a4a)) (q (w 0x2437c40658422 0x20625c83e28013 0x20a048c53f091d 0x20e49384c1033a) (w 0x1b7a04ac3c30e75 0x1b7a059c6dd0022 0x20aa076c6e1071a 0x1cac4ff40f38942))) (q (q (w 0xafc4a440f79272 0x2e2083c4c9099e 0x2f430540b9868a 0x1184495411f816e) (w 0x4d610784768253 0x1428383d90da9 0x66e3ee89a882eb 0x181a0cec6810415)) (q (w 0x160a0dbc4e9116e 0x70c44f41c584f2 0x2dc2dd41cf823a 0x756088824307e6) (w 0x320f1c0a7111d 0x14c20f3c061108e 0x13ec1ae41eb87ea 0x6617780190aee)))))))))) (q (q (q (q (w 0x11e023809f0199 0x10f4507822500d1 0xf6a034c2b10222 0x141c09441f38a4e) (w 0x91e1398050841f 0xd820ddc3b30375 0xe5c3c6424b84e6 0x98e2bf88e884af)) (q (w 0x432133c24d0bad 0x1f2c26642758ba2 0xc3415242778946 0x7440544279858a) (w 0x80e0e882028153 0x19da09bc1d1026d 0x744197422b8456 0x31e0e880c684f7))) (q (q (w 0x1bea064c1d10191 0xf4a0e8c6ff000a 0x148c2ac872f05ca 0x55c32282a2852f) (w 0xad609781de82af 0xaba15ec09f1369 0x404324806b01b2 0x2d42d481eb020a)) (q (w 0xabe1288513049a 0xb161c4833d129d 0x2552167c51110dd 0x442d142e58226) (w 0xbd600286ea85df 0x58c35c868f0d89 0xe0c206838682c7 0x1e3c3c087b485f3)))) (q (q (w 0x13ac219862285fb 0x77c0ed812f0262 0xcb60d189d88653 0x10606580411165) (w 0xc42065c1150235 0x19bc1b4411b8082 0x1274144873d0cc6 0x161446f43118792)) (q (w 0xcfe3048470865f 0x10c21a1c3ef10f5 0x253a1a2c229023a 0xe2c19e83eb07e2) (w 0xd4e26b86ce868f 0x139c10b87390455 0x115c5571372 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3173137230899041058820),(2,2040039),(3,8043753310768690528389),(4,1139533865390080096),(5,9445881510652964200638),(6,959370085461532806),(7,1008886589873487968),(8,16979255381),(12,23295425663328979656730324974697896842064867434629),(15,40878142403238241188206586426852376601),(16,5192915901400552931151704545722501),(21,13208337187768711176199),(28,1148544913740783751),(29,1148550411634524353),(32,1012719580152844824450391343129),(35,1261037034399776773),(36,89464680084040120937947153),(37,136349105725449),(38,7464738912279247242942081120149521),(40,136903627808964),(44,92369178460297),(45,131956429430928),(49,4612122919274396909628),(50,4237311749177297981555786200275051154778791982),(52,986394431199510660),(54,8781505959783715446919),(60,571993285661066193087746924678),(63,7674566190327542120583),(64,9445881510652964102334),(65,628946084324630586615332479116),(69,12544200348019135275027),(72,37783101245989972903010321),(73,14497259653),(74,1121514519011049567),(75,1745043),(78,118211794739221),(84,7822104116319625445429),(88,37480722203628425615786028),(89,139102583947456),(90,16644235396),(92,1108007568621101203),(99,9335092916379678318617),(100,1139537709519003701),(101,7674714818461429760136),(105,1720444885033271343),(106,118761551593651),(111,986394433817002146),(115,139104932864213),(118,1121515617112555606),(119,102763306790158905553362969),(120,846771848440135825),(121,2576175538829833561149505236582446),(123,34155733486817281222803473),(124,99143871166979901547937796),(125,1531276106215890964),(127,117112082825237),(129,67102504229050576308150414),(131,500914421643819640010615308132436888911916),(139,1013423728363749521),(140,140202833739969),(141,3925312291963820732886496538083335138504343577),(143,118210386124932),(146,32039855025575894637199399),(147,26643054691),(148,9445854497302610976981),(149,1071983718196265132),(154,1144052860663316669),(155,774711505958502453),(160,1459212463857246212),(161,140203907473601),(162,140202833830081),(166,1035923583082487942),(169,93095147369165524635656242),(171,446499651826177397732060170598082555486216),(173,3481897),(175,1806001728584532012),(177,74960522038530166714597392),(178,9408924972660920164514),(180,102266259734690),(181,13577312605488242360365),(182,4575269946479180365861),(183,314474552673922235021151223861),(184,9445881502405955821775),(185,633901771793504325789705044113),(186,9445881520549575532763),(189,1017921279536398484),(190,262472305979671137239970709570),(192,140204444491991),(197,7464659628803211030386869069488136),(198,13208337187766832455727),(199,551314261484843848226273820464185927213077),(202,16980385985),(204,628947897750361596845895565510),(205,314474553079777631738687881296),(206,1121514519011041442),(210,13577366650331427348521),(215,869292045734387852),(216,1085473624947966100),(217,1085469776657268881),(219,59489849110446716093548894898014552070),(221,4612122917624860950560),(226,972895731307413637),(231,8892267504963391987848),(232,14227914836),(234,140202162528403),(240,12138340443856163864596),(241,14430150789),(242,34155733486817281692606484),(243,64382863906322722646655121),(244,172884213875458018691234231915361341915180),(245,9408771827179080302737),(246,1126035161941188755),(248,1581108),(249,126035128822244115048996883),(253,9408807865323961450646),(257,1116998271979683893),(261,1121518367436087458),(262,9076811514592278274198),(263,9445881520549642641621),(264,14020088513050473570349),(266,1022421581635739802),(270,1035947775090065607),(273,139100905914530),(275,1153045214162247840),(277,7748643116132403422042906184818713),(279,113260906021007),(282,69294386217543248529812264674453372978),(283,7121240438656440869006),(284,9408979006508989161634),(288,8376949636931804880066890956980228),(291,136903627808973),(293,118761551667348),(295,1148555359436914863),(296,163),(297,1157531217844928652),(299,77078208564471987105857688),(302,123324527485173324740878398),(303,32039670540121858879045636),(304,26106183779),(305,1148554810352066750),(306,9076798001593970188423),(307,140754603131099),(312,311994441502579288907440308268),(314,215510721765392),(315,945897415875457571913156132911),(316,940933566386332928226974343176),(317,1139547611097006133),(327,12101528030948404568089),(328,13208440776058034995287),(330,594278926303732231058777817224),(331,63473212974266446591045718230008610878),(333,2039915),(336,7674638256168252833927),(341,15053020595190753755202),(343,631424382291833152558794416260),(345,9798992004),(346,11363464594522804396052),(347,12987070831177568526416),(348,140752589619415),(350,11363433067675876794373),(352,114860939934234693262360653),(354,1013429777355940046),(358,122060220670106),(359,9408839394920943370390),(363,136354073247823),(364,108211478896886720404004943),(365,74356538820644806855934096),(366,33854018585804027250196524),(368,137453853434069),(369,1860056472676393039),(370,1153054010859307213),(371,1842030525603495980),(372,572019281996005463),(373,999893686149103761),(374,62568921720526574835605640),(375,8322211925),(377,9076770979996205965462),(378,1892544),(379,15436669071),(380,77682560721752317327098006),(381,932349587209011350),(382,15384998935372755279892),(392,124825760307802113252712527),(398,1117016417277452433),(404,3992252637190523771924464676606262510482522118),(406,111225344837137533896089641),(407,1148550411231813822),(413,1540282755445891091),(415,4259615214973086985745635910923229260908281902),(416,106397573658627413568126984),(417,9408843900169972523205),(418,1139527816666292357),(419,136904164696277),(421,34155954847771458531885124),(423,131956831944809),(425,1376296),(437,1540300897656692758),(438,1540298698364862486),(441,27808430103891370167140360),(444,14497259667),(447,999917878962077846),(450,3121521),(467,124826092304153396034289690),(468,132506655056079),(469,5152286703870634715870868393869454),(470,9076838540038198648975),(471,137454054760658),(479,118210453455014),(480,307041169708493863709275947074),(489,262472306053458114634320543810),(498,38387564200843730399445000),(507,140754468315298),(514,14093884498192760496175),(524,77379554463060768196919446),(526,138554573168781),(528,999917326320287889),(536,959370085461532805),(538,13208337187768711299079),(539,1121520016703529122),(540,65804250032558405567460275649184743465),(543,9445881515600565166270),(546,16711680040),(571,1144052860663316666),(575,7748194943147316844747545991725117),(576,277331515939624790701357154348),(577,140204713124055),(582,1153060609002422434),(583,508966136084504593),(587,1153058409375523029),(591,12101532540046865457160),(596,945896811412547764048678862926),(597,314470321470415540720478142508),(598,1657456611449176161),(601,5192928280801130306443336580513926),(602,9408947495606255362210),(607,8892253977669620867212),(608,1144046262788145326),(610,9335137976572322480292),(621,1139506374109200529),(625,140204444491989),(631,1909593318791725106),(634,9445872513348710080660),(635,1387141674135879699),(655,9335174030110970544343),(660,136905372737751),(661,519972560685205588777075241721917551910956),(663,140754468692161),(664,8191286718314249896081),(667,9261301474976778084557),(675,34155733495824480947347476),(676,1130522268155822230),(678,77078356178955873983930530),(679,14499438108649850052614),(686,1044952224692994196),(687,837764099563708551),(689,968378385436033159),(691,31133049971380634846961686),(692,31133049971388881184170004),(693,314468810017979611403778146310),(694,279807698139001511263187812377),(697,1153061708313116862),(698,131401304367238),(700,38386973855493776128262164),(701,111225861386506744732450857),(702,1585336894333091919),(714,572019281996030039),(716,1121531563320475841),(721,2064508),(722,1751936540138848260),(723,16913473660),(725,1787965337157812228),(726,477416199010238508),(727,1751958533056086060),(728,1823994134176776196),(729,1842008532686258180),(730,1126026915603955899),(731,15385147558008749203476),(732,3449113),(734,3547445),(735,314466089824205014045945143321),(736,13577880060690558484528),(739,127006345150599),(742,3547417),(743,3219739),(747,1153061708849963198),(748,1711436585126035507),(752,257506036793998641153001570312),(754,3547433),(755,1477237858623922246),(756,9150512905448880078996),(757,1783483730447679532),(758,14499618272979467206722),(759,1819512527466643500),(760,4612100396326377136148),(762,140754603188397),(763,2150190453584585897409895756611588),(765,136352395419820),(766,123615100264526885496700934),(767,279807698323500492044639010848),(768,3350845),(771,102762605791365006471888902),(775,3252549),(779,3481929),(780,2941257),(782,14794766178158820032578),(783,14942340130748496445506),(784,14610298737421724516418),(786,27112816739),(787,29319919527894322736472084),(790,11363577184513824161817),(797,34153925476212827893211156),(801,51177427936563469212387987541813526534),(804,136354073264332),(805,13614165527149926465544),(806,4564081961016287986060375486480517),(811,3514721),(812,140754468872385),(816,31435650392705808942235656),(817,3383655),(818,3449191),(821,10920981424784978264089),(823,13208364209916567248966),(825,2031769),(826,869296994543485073),(831,3481969),(832,122609976647877),(835,1860053722890649650),(836,31435650401707508222795784),(837,16980336855),(838,124825649627337670324174870),(839,1116998822943662096),(840,8892371094902989766861),(841,8191210140627239051399),(845,136354408882380),(850,3137877),(857,139104932995260),(863,13577312605487772336169),(865,8892267487368991350926),(867,1261030437799796758),(868,1121528813534683332),(873,12101532530699741110277),(875,257509664014224383754369138696),(877,136903627808789),(888,208915598762076),(891,136349240836228),(894,12101573076290661130248),(896,117110606135443),(897,14093884496544566927454),(900,1008926177124515936),(902,1387141674538803220),(903,314470926191642825358326612016),(904,131956831232041),(906,107),(907,1261030437799796756),(909,10330568516986596392967),(911,279807093712985204193264795680),(914,141303955308668),(915,1540287703718486098),(916,12618036870511105556559),(918,106115691421858),(919,1720444885033271358),(920,1540282755446382614),(921,14021056788619625930829),(922,28412966809682178847457288),(923,120411020501140),(926,3383639),(927,4169428084752600719427),(928,3416445),(929,77378373754329416970027168),(930,38387564200834382403084296),(931,14093884498193834369086),(932,8523368657784918950023),(933,140754468946161),(935,52),(936,314474553079809160784370073648),(937,138003206545556),(939,140754603188460),(940,1531274456680013844),(941,9408839395470833500310),(942,10330415394599735599109),(943,3383679),(944,309521886228302930912586989648),(946,106115691282594),(947,17114833089),(948,1711436584052031547),(949,3800443658184345960468),(950,16644317280),(951,31435023104301719850483720),(953,136354877808745),(954,10330559516385485201430),(955,3137889),(957,1153061709118423233),(958,17248010364),(959,12654934865557425012774),(960,3416405),(961,29319919527918515348176916),(962,15637938216),(963,945894393560867997995703713862),(965,1121520016703504534),(967,3416373),(968,14295408774),(969,16644579368),(970,945863872685284079609118965822),(971,14130714927699797540944),(972,140754468872380),(973,262470492037476332793191841836),(974,4612122914324513988633),(975,438269161913992367455987286096),(976,1535784652907249672),(977,29319845686869884097691656),(978,115465033918152339079282710),(979,9408947495605785600162),(980,127558517137613),(981,8855482114753982767310),(982,136353871487108),(983,14631420108),(987,106115557081250),(988,16711352344),(990,3137879),(991,314473646385412919117069566022),(992,3449161),(993,2892105),(994,31435650401713008331194376),(996,14228693133),(997,1720444884831576111),(998,4361245458677495114858771834413064),(999,9298240004618700030148),(1001,37783433305410893599178784),(1003,12618144956902162448454),(1004,1481734860644581396),(1005,1265559329550417942),(1008,3514711),(1011,2150158270771006118239077379776518),(1012,124257968726189),(1013,17114554581),(1014,633900261816929527805710106719),(1015,117661570228358),(1016,37783433354950489835978772),(1017,1585329197751697440),(1018,122609976475774),(1019,16711860310),(1021,3514697),(1022,8191129076934129139854),(1023,16711843924),(1024,34155733495824480477544465),(1025,17047691390),(1027,16712073328),(1028,9445818439365111021713),(1029,8191138089631076319382),(1031,2039860),(1032,1711498158918287452),(1034,12101573072442370629657),(1039,500914421643819640010504582637496452988972),(1042,139104999669933),(1044,314474553079800153584981114928),(1045,309519165997544756919495245870),(1046,122060220809414),(1048,1062973770028130437),(1049,13208364209916567281702),(1051,1661885442473639944),(1054,127005539819670),(1058,1139547611097399511),(1059,6494006103054195196039),(1060,1080969473349263401),(1061,8191250689517230932103),(1062,1720444885033402430),(1064,1540300898462031959),(1065,118211795779732),(1066,12101532530699875459097),(1068,972895723387936791),(1069,140754468323490),(1070,257506036793989630105254789128),(1072,14093884496543492988990),(1075,1085495069049110703),(1076,31435650401719606072344584),(1077,108211479504873220928684119),(1078,9150584978438899777668),(1080,108202698242201285109817351),(1081,1139540459775164578),(1082,9150557956290641444996),(1083,136354073264205),(1084,74357461319989076585472166),(1085,119861063303365),(1086,7674638256168252850309),(1088,2576128492272046993798198600974340),(1089,136903627808916),(1090,122609976574144),(1092,1085473625552068770),(1094,29319919473846178935898120),(1095,118211795386501),(1096,1720444885033402462),(1097,7674638264415596716172),(1098,8892267488468502978700),(1099,6493974569610130817159),(1100,123314344747334449559617602),(1101,1085491220154286273),(1104,279807698175895012607363776544),(1106,32040334654437557770166290),(1107,1585329197751713884),(1108,1585320401456799761),(1109,314474553079800153585719410768),(1110,9445881522748464136354),(1111,10367579136662780379184),(1112,38387564200843728251920392),(1113,15089733919008555704326),(1114,74357424381469331744276614),(1116,1004372543476129879),(1119,9076770979996407218326),(1121,1540287703718486038),(1122,17249050865),(1123,12544200348022960726041),(1124,56826646987983072070380302455355416580),(1125,314473646385435442613838397520),(1126,140204713124062),(1127,38387564200843728251985937),(1128,12101573076290526978065),(1130,3137865),(1131,1121520017173315777),(1132,118761551708293),(1134,140754468946113),(1138,140754468831425),(1141,1121518367436087446),(1142,633902378359608698477062373582),(1144,633893611654915903385171763360),(1145,9076798002144061571207),(1146,1121518367436087431),(1147,9076838537839242788999),(1149,1139543212446990500),(1150,9076770979996205637767),(1153,1130525566757953671),(1154,1585335794821341216),(1155,124825649627337670323806215),(1156,633902377990588238711661789334),(1157,1153061706366836926),(1158,572019281995890755),(1159,8892253978219376681096),(1161,1108005919353659542),(1162,8892344072205176938656),(1163,1121514519011033236),(1164,140199679279254),(1166,968378385436033174),(1168,32040297616812779986280454),(1170,923325894877151377),(1171,1144046262788145329),(1172,14610330271413866733609),(1175,140754468757692),(1176,1540287703248216083),(1177,14020088513049064284205),(1178,5172633493308612027649046307143830),(1180,10330613552982870097937),(1181,1787975236655292420),(1184,138003005079700),(1188,279808000370424893023302664236),(1189,13208364209916567371863),(1191,981903480318476494),(1194,9445818456959444689056),(1195,13577312602188096593959),(1196,123709488275652),(1197,37480722203628425615786033),(1198,61147003104704681136571173945312116802),(1200,2576128491667288936085707345477676),(1202,1062963875027648657),(1203,72845824371578628805861521),(1204,124808865546388),(1205,140202833805505),(1209,4685981958660562739208),(1210,2576128491667288976624701799546886),(1215,138001461330070),(1216,15237582618667923464254),(1217,10920940892388331913241),(1219,126457663250599),(1220,136354543165644),(1222,38388006954236044213231703),(1223,12987079847173117673559),(1228,1387177408666705956),(1229,14093884496543895789647),(1230,12101532530699741241369),(1231,15089828501747556081668),(1232,1711436585125765173),(1236,14093884498193834369118),(1238,15532653963203970646054),(1240,13208422760010325221414),(1241,13577312602189103489072),(1247,9445602264933595349041),(1248,2535563671855448907461402672087084),(1251,1153057859149889740),(1253,119688268305299409180672066),(1258,16711942240),(1261,14093884496544566591535),(1262,945897415875457571913424764975),(1263,633898145016045481903791554720),(1268,140204377366732),(1269,1116971878934913049),(1274,74961592098329422049050774),(1277,1860096053819924562),(1278,2150158273491163044391430960373764),(1283,77380403125888047340257440),(1284,1153045214564909249),(1287,120407261872268),(1289,12138466567739165966416),(1292,59543433953165718906863624),(1294,2039832),(1299,32039855016569794759639046)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613086,get4 s2613086 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613086 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x87215bc313056d 0x13ec1be84110a6e 0x1f2c0c189b086af 0xd6646187068307) (w 0x24721b4c4910f5d 0x30606081470492 0x4c419485f70869 0x77c27581c90396)) (q (w 0x7420a3c45303b6 0x10bc00287210772 0x7460a7827a8397 0x9ee18c88af1271) (w 0xd4a18cc7970ab1 0x11941a942018402 0xfc41f587088653 0x6e60dc817e86e3))) (q (q (w 0x83a03fc06100fd 0x164c32c420f8b0a 0x31e06180c686eb 0x99a0bac58102e9) (w 0xf841b842678a26 0x37e0b380de86e3 0x1a077c0ef05dd 0xab43484007814e)) (q (w 0x73e19281ce82cf 0x23b20b7c16f05dd 0x14b42a6437b800a 0x9c623682708707) (w 0x1202196c4510659 0x43c006439588d6 0x40e0888102801b 0x3ca0c1c1870305)))) (q (q (q (w 0x91416d40f38946 0x79e08781e6830f 0x14aa16dc4f106ad 0x119c1a942a98552) (w 0x6d60da835286af 0xd4a0d4c1a906a5 0x6fc1a941bd837a 0xe5e2318352837f)) (q (w 0xd4a1d2c45b06a5 0x7f41a943d588be 0x7d60fa835283fb 0xd4a0e0c1c106a5) (w 0x6ac1a941ad835a 0x15602a83528357 0xd4a029c05306a5 0x5741a941338266))) (q (q (w 0x5360a7814c82bb 0x16209bc14f026d 0x53c2344059829e 0x15e0a7805686a7) (w 0x1320a7c14f0405 0x5e409b404d8986 0x77a0bcc4250852 0x139c0a940ff81fe)) (q (w 0x4b421584790a86 0x9d207fc74101fe 0x744a041538a9e 0x77e4628798803b) (w 0x80e35786690f0d 0x9d60df859d09c1 0x1c741ecc4550f25 0xe3c158816707b7))))) (q (q (q (q (w 0x9d437542f585ea 0x114c38e8321090e 0x113417a87130ee6 0x12c37e4275871e) (w 0xe3c3c942f58d72 0x1c8c45c810087c7 0x23436581190eca 0x60c032408d811e)) (q (w 0x148c467897310a2 0x124439081190e46 0x1c6415d84790596 0x1ac0a640658dea) (w 0x48c04682b2811f 0x60e0d782a0811b 0x1b2c0bc8969011a 0x23609189590e0e))) (q (q (w 0x32c00b80150ab9 0x1c4c36581f1011a 0x1940f8408d871e 0x1d0439e86630ebe) (w 0x1ae417a86130c22 0x125438e8353011a 0x9d424382cb083a 0xf8c0ca804f0506)) (q (w 0x1c1c38983910d7a 0x1961c7827312b2 0x10b42f2812d0091 0x130c17a83530c36) (w 0x4dc0f840498d72 0x8544ef408d8036 0x25a409080e901c2 0x16743b2808d0856)))) (q (q (q (w 0x1c7419082d500ce 0xa0c36582750092 0x1c4c1c886bd07c6 0xe3c13989590e0e) (w 0xc8c4b2404980ca 0x1bac13980650092 0x6ac4494049871e 0x1edc478816880cb)) (q (w 0x1dec2b985350976 0xf9c033c23d083e 0x9cc02486cb0242 0x2361c786eb0b12) (w 0x4e420689bf0c75 0x25044bf81010132 0x8ec09a84770426 0x36c492818681c3))) (q (q (w 0x145c15685b506aa 0x5a424a883081d3 0x52c0a482b301d2 0x145c0f686cb04e6) (w 0x60c00640e9883e 0x85c35c80610646 0x185c33f80ff009a 0x17142e4878f02b6)) (q (w 0x140c1af809901a2 0x8ec07080e903de 0x9d41fc80ab0eda 0x145c027841f0d96) (w 0x1d3c06387210dd6 0x256438383910d7a 0x1240b3871d04e6 0x3e2070c38f0562)))))) (q (q (q (q (q (w 0xaf411a88c906ca 0x183c39e878f009e 0x6242f040e98c42 0x7242f789db030a) (w 0x8441b5861f01d2 0x1d0439e875f0c2e 0x33c2e285c30b92 0x1c8c291897301c2)) (q (w 0x9d41a482bb011a 0x1c7421786f50e32 0x1c8402782b102ce 0x1c1c1c886bd018e) (w 0xe3c024827312b2 0xe3c37587930e9e 0x3860fa86ea811b 0x382074c0a70169))) (q (q (w 0x3fe1c78391029e 0x4d604b81830565 0x53e084838f0d96 0x19e419c83cf13f5) (w 0xeb4267817d007a 0x5a44b988290296 0x25c0c387230566 0x69c18b8119016a)) (q (w 0x12540a786b900b2 0xaec15682d508f2 0x1bd436587190692 0xac40b3871d083e) (w 0x234070804f0212 0x31c39083f904ea 0x256438383910d7a 0x12428b838f04e6)))) (q (q (q (w 0x5dc09b403d81fe 0x107c01e82d30856 0x9cc1c7804901c2 0xb4c00d842a807b) (w 0x16405380248037 0x464041812a804b 0x59c15684310442 0x6c16a84950562)) (q (w 0x66202cc273083e 0x16401281190846 0xc3f7801b05aa 0x59c20f82ad007a) (w 0x23407081090562 0xe3c13989590722 0x6e07f80490a2e 0x57c12e86050465))) (q (q (w 0xbd413b896105ce 0x1a1429189990422 0x1e3c3a0875f0ff6 0x176c2f185e50e46) (w 0x4b40ac80670bba 0xb2c35c842b034e 0xc04207840b063a 0x1c6415d80ff0036)) (q (w 0x1c7420f86f50d96 0x13c08482b102ce 0x1c8413a808d01c2 0x1c1c1c886bd018e) (w 0xe3c024827312b2 0x5402b401b8e9e 0xf647e88b4804b 0xa6014802d0199))))) (q (q (q (q (w 0xdc202cc27d0129 0xbdc0824067848e 0xc9403f408386fe 0x22d401888be80ff) (w 0x2362858005067a 0x36406d855f0565 0x1c3204ac101020a 0x17f415540c78432)) (q (w 0x3fe415847b1332 0x53e0d28271098d 0x1c6a0bbc053112d 0x5e6057828b0fb6) (w 0x11602281310dad 0x214a0ccc5110f4d 0xda43ab41ed90f6 0x84e11c838307d2))) (q (q (w 0x4da10ac1950db9 0x2c3d740238046 0x4844aa400b8102 0x8d60908742826f) (w 0x89a047c06f011d 0xaf446442278712 0x8e639384ed0672 0xacc0f780a70041)) (q (w 0x1cc27c850109fe 0x5240cf83ad00ee 0x94404b82350962 0x5fa010c23b0a2e) (w 0x1de099805f036a 0x144c1f9824d1269 0xfcc126843e82ff 0xcbc2eb87ae836b)))) (q (q (q (w 0x1c43d742478b0a 0xeec29f881e84bb 0x124c03b42718766 0xed429f810680ef) (w 0x25fc047822e820f 0x2fc0bf81fb020a 0x48c326408f849a 0x5360cb814c82ff)) (q (w 0x18a0cbc14b0565 0x24840928219078a 0xa14141831312ae 0x9840f985a480c7) (w 0x4c40a0860d0b5e 0x18c33581550346 0xa0c18981a5009e 0x62c0a74063850a))) (q (q (w 0xa0c031847b1342 0x13c40a899d093e 0x532031c7410626 0xb9412340338066) (w 0x10e0218a26824b 0x4920a7c2190ed1 0x4962898585049a 0x556027849f0471)) (q (w 0x14e02980550565 0x1ebc159806102ed 0xdc1c3405583c6 0x45414a4037930e) (w 0x62e0f182b282ef 0xc4c0d28271028d 0x97404241f3818e 0x1eba042c10f121e))))))) (q (q (q (q (q (q (w 0x7044878085063e 0x7061cf85ec810b 0x4cc0dc87c90859 0xfc421041338912) (w 0x1244249868b0f5e 0x9404341fb84a2 0x1ebc3d584db00c2 0x1d24179883d0876)) (q (w 0x13ec27e854912fe 0x7ec0b9855104aa 0x1a2c114841f0a2a 0x1eba123c2510476) (w 0x3f41f880e5097e 0x8b4124806f0842 0x1a2c08780bf0446 0xfc43fe40e584a2))) (q (q (w 0x2fc18f80710d86 0xa8a087c251021e 0x87a021c29d0086 0x87e0ed81dd025e) (w 0x88e25181a30d7d 0x5b60ed816d03b9 0x8aa124c90d0de5 0x11e4115c5bd0ebe)) (q (w 0x101c2ff865b0c9e 0x95624d83cd0612 0x1eba12ec4fd0aa1 0x136427c84b70f52) (w 0x12143a5868b09c2 0xc543e64261835a 0x1922138c6b90096 0x2dc159416782ce)))) (q (q (q (w 0x9440ce805084eb 0x59e1d48166833b 0x4013888f0565 0x1b1c06880990136) (w 0x1bd41b185b90eba 0xdc4bf4001809e 0x98c2b884b309f6 0x142c002824d017e)) (q (w 0x432940378afe 0x23ec01184248137 0x1184242874b09f2 0xfcc01b40238b16) (w 0x5c416d837a806f 0x16040ba83df0822 0x8b427d882482e3 0x94405f84210702))) (q (q (w 0x1de116807682eb 0x8b61c6858d0571 0x13fc10e851b0f51 0x2fc3c5820d06fe) (w 0x104c20a850b000a 0x5c2106c3e1071a 0x8b42d34171800a 0xd1c2cc86dc84ef)) (q (w 0xee4376428b8a16 0xa2c2cc82958dc2 0x1ea2145c50b108a 0x122c2a584e109f2) (w 0x8c1ab81ad110a 0x6b6128848d02c2 0x23140d681d10401 0xa5614a86dc835b))))) (q (q (q (q (w 0xe2c0d6829d83f2 0xd5c13041ad8516 0x94424681610046 0x6b4105829d118a) (w 0x1fec40a402384a2 0x19e20b0c44f0406 0xa044ae86850456 0x14ec442849102c2)) (q (w 0x113c189849b0db2 0x9544ad41ad8786 0x126c29d85ff1142 0x10b2101c44f0626) (w 0x6ac164807d02ba 0x184439806500de 0x42408586b500ee 0xca444284910406))) (q (q (w 0x1b8c36c83c3035a 0x1d12032c251000a 0x1ad4424837f04fa 0x13c3748175017e) (w 0x1ba42858065088a 0xedc1d880050dc6 0x19636e86bb0dc2 0x1ba435a884904f5)) (q (w 0x108428e83f682bb 0x2840d6815d04a2 0xd3c37486e30936 0xedc1d88445000a) (w 0x1b7435d80650dc2 0x4141bb82fe80cb 0x6440c9805b07e2 0x124412c81730f5e)))) (q (q (q (w 0x216c0888553047e 0x16e12882290a5e 0x8c0ce81f900c9 0x57624d831880cb) (w 0x199433f81f30f09 0x1ac435586ad0b7a 0xf0c04c844d0e06 0x148c1058883092e)) (q (w 0x1ba437182950b42 0x1b8437286d90dda 0x5ce1288555000a 0xa8a0bac21b0569) (w 0xa04119829711aa 0x57c3cd8605060a 0x1a14083814682bf 0x19ac2ed85e50cc6))) (q (q (w 0x5d40af81a3027a 0x11441de83b5018e 0x7e40b94107809e 0x1bba011c02300ca) (w 0xd0a032c1f90906 0xa54105805107d2 0x1f9a028c2510dde 0x1420afc281050e)) (q (w 0x8e011806503f2 0x232c1fd805b003d 0x14844728479067a 0x1c74189845511ba) (w 0x52443c401f8e16 0x192400f8713051a 0x14640ef885b0922 0x8a449788e50a5e)))))) (q (q (q (q (q (w 0x8c35e82510dd6 0xf0430b8340803f 0xf1c1e685c90ca6 0x1c642a380d10002) (w 0x115402783490dea 0xbc0b188728003 0x9742b1806b0182 0x42c35c81fb001a)) (q (w 0x8ec08880970002 0x1bac114871d0a76 0x994159400184a2 0x1a2c04b868103da) (w 0x404c8853111e 0x1af43858519067a 0x6011801f118a 0x7e088823f04b1))) (q (q (w 0x1bac114885b0352 0x21dc1e0402f84a2 0xf0c1e383cd04ca 0xcf41a486f50e32) (w 0x1d94176805480a3 0x44403b81bd00a6 0x23da029c2510d16 0x2643b988530d02)) (q (w 0xcf4028888d04e2 0x1ae4085804b0626 0x1d9434d809480a3 0x13c42a888250922) (w 0xc05e805300a2 0x44434587010316 0x94438e82290a76 0x1c2c01788c50dd6)))) (q (q (q (w 0x1460858270805f 0xba009c0130281 0x601186bd0002 0x4391877d0425) (w 0x94429d80230dd6 0xbe01180e08003 0x172413e86171029 0x1c2c1ce871706fe)) (q (w 0xf0c1fd80bf0d7a 0xbc37f86bd0142 0x8c38580010e3a 0x1a6c298864880a7) (w 0x474345823b017e 0xe74123803c80ab 0x9742a883bf09f6 0x146411480bf03f6))) (q (q (w 0x28440086b9023a 0x1c2c35e871d0dfe 0x4375802f00a6 0x1bac11481df0046) (w 0x1cb408040018046 0x44405b80d90e02 0xd40c5402f84a2 0x8ec05f882d020a)) (q (w 0x1bac1e18111005e 0xd61dc86ff067a 0x8c38580010e42 0x16f43328146807b) (w 0x1aac0af853f08fa 0x26a40b088cb0d62 0x115429183b30776 0x38c07e40538626))))) (q (q (q (q (w 0x249c00f807300cb 0x1a0422588530982 0x107c0a5829307e2 0x62c029871311ee) (w 0x155419e86f50e32 0x25c08885190e3a 0x1bac11d83b90dfe 0x384390803d017e)) (q (w 0x1af400085550b3e 0x1a2200fc0230e16 0x3c201ec6b90096 0x23da029c225023a) (w 0xcf40b383eb0a2a 0x1de425882c80e7 0x44419280610305 0x14435c40b784a2))) (q (q (w 0x8ec03b869b016e 0xcf4039871308a6 0x1460f187ad0222 0xbc039c68110a5) (w 0x78c02882b30146 0x1bfc00f80e1006a 0x1af400087210772 0x7e011870b0dd6)) (q (w 0x1c841dc81e30dfd 0xbe011870b0002 0x1eb4159884b059d 0xfcc12181d50222) (w 0x7c391802f006b 0x439083b90dfe 0x601186eb0e16 0x7e01f81cf0095)))) (q (q (q (w 0xb12011c1e30069 0x872017c3d707ba 0x240c28a8875075e 0x25643c8827311e6) (w 0xe2419e81e306b6 0xcf446c886c806b 0xd4209404b8712 0x14613786d2806b)) (q (w 0xbe4281814d077d 0x146405f810505ee 0xbc411783be8147 0x20b4082831d0a06) (w 0x8ec05f82cd01ba 0x1e3c08340bd8242 0x2f2060c0a10b8a 0x28c082841705ee))) (q (q (w 0xc051c1210476 0x2a42f440bd8156 0x36403ac22500ea 0xb340518095020a) (w 0x2f412881210476 0x1bfc06087750156 0x1c641fc83630096 0x65439086bd0dea)) (q (w 0x38438e80010dd6 0xe2401a404b8e26 0xb7c41b89b2806b 0xc5c3a880a387a6) (w 0x1e6a054c455034e 0x1714097878f018e 0x13c050877510ba 0x56c30b8156817b)))))))) (q (q (q (q (q (q (q (w 0x3c625181e881c7 0x16b42f281890cd5 0x3c4266870f0d0a 0x1a7c2fc8211018e) (w 0x69c18b80a301c6 0x1bd438c86b90aea 0xef41da80a10a46 0x32a051c455009e)) (q (w 0xc7411285e9002a 0x28c210805d022e 0x1c841fc83630006 0x8ec0828515032a) (w 0xb3406e8121017e 0xaca001c2510dd6 0x364001809500ea 0x8ec05f82cd020a))) (q (q (w 0x1bac09080e10e3a 0x94437f86bd0002 0x5600a82528007 0x4c429f84f70b65) (w 0x56426489c10276 0x19fc0ba80c70cd6 0x17142e4878f02b6 0xaac22a804f0142)) (q (w 0xa03ac3bd076a 0x484025841f006a 0xf8400086eb0e46 0x16240da40038002) (w 0x437580030097 0x25606e82cc8007 0x4dc44d831b0c92 0x437580030b3a)))) (q (q (q (w 0x804001c00107c2 0x2822051c003088a 0x4001859b071a 0x10da065c00107c2) (w 0x424106410184a2 0xd8c02780c101a2 0x1b940c086ef07f2 0x28400286e30db2)) (q (w 0x9dc35d81010dba 0xc05180cb0dd2 0x400185290002 0x7fc37581f70003) (w 0xcd445240018002 0x86c2f54003866e 0x27433040a38432 0x1154189804f03ca))) (q (q (w 0x4d4165825c813b 0x1540f38061077e 0x343d6806b046e 0x42408586b9068a) (w 0x1af40008229013a 0x15612880e10e16 0x260c13c893b1251 0x75c2f287410f82)) (q (w 0x196c32886530432 0x1fcc33087d3013e 0xc4c027871903ca 0xb4321409d88aa) (w 0x33440a8223034a 0x1714309867b0b7a 0x13c2a285b70d46 0x6ba016c5230626))))) (q (q (q (q (w 0x1ee128823700f6 0xb4210809900e5 0x1ec12c8217044a 0x42c35c80bf0476) (w 0x167c291809d0212 0x439180550e42 0x1c7407086f50e32 0x94435e870b0692)) (q (w 0x216420040238046 0x184c3288775102a 0xda2016c3130b8a 0x107c1be842b051a) (w 0x81c0ae87130a2a 0xaac1e18601043e 0x42be84010162 0xc4c29d86f50e32))) (q (q (w 0x2184303405588aa 0x2054111802902da 0x17343af87c10cfe 0x196c32786530caa) (w 0x18b4096812f00aa 0xcc419a826904d6 0xd341a884ed09ca 0xb43c7878105fa)) (q (w 0x1c6429d868b073a 0x1c7400086ff0142 0x38437580230e16 0xf0c3cf40298d7a) (w 0x2fc11d838104b2 0xcc419a80f30a32 0x1e043a0834d0a82 0xe741898455005a)))) (q (q (q (w 0x3dc35c811d0dea 0x85c29180010142 0x1bfc070879d0432 0x1c842cf870b0d7a) (w 0x8c38e87230052 0x2fc3ad40298dd6 0x1e041a683f30662 0x384000839d005a)) (q (w 0x1af437f80a10e16 0x1c7437580230052 0x150448283948047 0x1e3c3a0865b02ea) (w 0xf1c1e685c50b9a 0x148c027862701a2 0x15611d88088053 0xacc03b80b70d35))) (q (q (w 0x25c05f823b03c6 0x1ce35c8111067a 0x26c20440c18216 0x1ca04dc0970002) (w 0x304375809b062a 0x38435e870b0dd6 0x150439040738046 0x4b409784c5072a)) (q (w 0x13b427283030c5a 0xd3407d82170812 0x1e043a082fd0cb6 0x1734134826b0f1e) (w 0x1c5c31383730b8a 0x13c05084c30dea 0x231411480548137 0x9ac1ca40558dd6)))))) (q (q (q (q (q (w 0x15042be80c1866a 0x1d0432d834d06a2 0x148c2e285cd0f02 0xd4406085408197) (w 0x3063c08741069a 0x5c06d81b902d1 0x2254012805701d6 0xc9403084870542)) (q (w 0x5e12881c3039e 0x146408789130f5d 0x1dd40558017004b 0x1e7410d82170196) (w 0x66439180550e42 0x26c084810b0d72 0x38437a8001073a 0x28438580230986))) (q (q (w 0x1bac35e80730dfe 0xbc01a401784a2 0x142011c0170242 0x1c8a017c26f0fb2) (w 0x107c21540358096 0x18b4096842d06a6 0x1504276826908f2 0x1e043a0834d06a2)) (q (w 0x148c05085c50f1e 0xcc48e404b8002 0xce17b882d0a06 0x156082807700f1) (w 0x1541988a190fd1 0x644347880b062e 0x36c11d81050cea 0x156128841f059a)))) (q (q (q (w 0x11ec19a80f30151 0x19fc2e080e280af 0x20a402b834d0c62 0x15e22a81a7062e) (w 0xc741598015010d 0x1ae4210805f00d6 0x107c02a825900ae 0x41406c80dd0066)) (q (w 0xd8c1f0823b059a 0x1c841fc86f50e32 0x14640908455032a 0x6dc1a6401584a2) (w 0x1aa435587810cca 0x2ac00a40559352 0x1c74027804b0eea 0x2842f88219042e))) (q (q (w 0x8c37f80010d7a 0xd400b81950e42 0x5637580e1002e 0x1eda011c25102d1) (w 0x944444403584a2 0x15e12888ac8097 0xbaa02fc2510969 0x9440b2407384a2)) (q (w 0x1e6128823680ef 0x6c2043c2510365 0x944081409b84a2 0x32e12882348153) (w 0x60a06cc2510269 0x9440bf40eb84a2 0xe5c09985fa81ef 0x1bfc05085f1042e))))) (q (q (q (q (w 0x2842f8821704b2 0x409082270dfe 0x5c2ce81950e42 0x1af43758015037e) (w 0x19241d4803281f7 0x2fc04a82e5020a 0x542ce83e10476 0x5c375812101f6)) (q (w 0xbcc489894e802b 0x19cc00a4017867a 0x266c3bb857c802b 0x53c399879a8067) (w 0x20aa04ac7810e82 0x7f400a40fb8432 0x68c09e864a8207 0x163c02d4107865a))) (q (q (w 0x16e1c680050dc6 0x131c13583c70161 0x26742be840102d6 0xc4c30986510cf6) (w 0x57438a816c821f 0x18b4019812f0162 0x9ac27684e5066a 0x1e3c3c08351069a)) (q (w 0x16c24d8107021e 0xc4c12487110a76 0x1ffc050804f000a 0x7e4371405b8716) (w 0xf1c07d40b1800a 0x66c45585f10066 0x2c408385a70a46 0x1c44050804f00b6)))) (q (q (q (w 0xc4c124838b0ffe 0x220202dc7b9000a 0x21542018337050e 0x1e0430b865b069a) (w 0x9ac2e285c90b9a 0xbc027837301a2 0x181c274887081f7 0xc0c3c08663069a)) (q (w 0x3ec14c85c50b86 0x3ee027837301a2 0xf1c12f83950fe1 0x2154200826b050e) (w 0x148c019802f133a 0x16e02d8806821f 0x2752096c7a106a1 0x19bc1a64133871a))) (q (q (w 0x17142e187810cc6 0x4d61b980d10532 0x215202dc05b0265 0x1e0430b834d0006) (w 0x13c09685c50b92 0xac30c80428007 0x181c2748335050e 0x200a015c34d0116)) (q (w 0x54000810300b6 0x16e09a80028087 0x1e8c3fa8109011d 0x155402786dd0142) (w 0x7e435d86e90626 0x3b2045c0050716 0x10c081808b03f2 0x10e00a800106c6))))))) (q (q (q (q (q (q (w 0x196c40a80590801 0xc4c2e485cd0c2e 0x5e285801680b3 0x5c05586db0199) (w 0xca00bc04f00b2 0x3341a6802b09ca 0x1b8c01680030f02 0x7e438a86ef0dba)) (q (w 0x284189804f000a 0x1438880170ffe 0x1002001c8070906 0x9f41e188150f86) (w 0xc4c28588bf11d6 0xf0c47a8274802f 0x7141ae826910d2 0x5c05580cd0132))) (q (q (w 0xcf4189804f00b2 0x15b200bc0050e22 0x2542fb89490502 0xcd43a086f1018e) (w 0x13b40ee812f066e 0x2843c78781069a 0x9ac05881070b4e 0x284017812d04b6)) (q (w 0x1438887ff005a 0x5c1898003009e 0x408187b9100e 0x712001c043002a) (w 0x23d405c800f0f22 0x10c080850b00ce 0x52007c0150006 0x5400189d5045a)))) (q (q (q (w 0x13c02d80d0802f 0xd3435287468057 0x1e2c04183310462 0xac0848005017e) (w 0xae24d87150142 0x1aac143813f1359 0xac1e189a900aa 0x126c38a86dd0142)) (q (w 0x7e437780050dc6 0x169c40380050e22 0x10c00089d5002e 0x3c00a81030006) (w 0x52007c0150f72 0x3c0b8800313aa 0x540ff80150086 0x47c34088ea8007))) (q (q (w 0x3e1c581c5122e 0x9200bc1f90029 0x1ad445a808d00fe 0x14084810b017e) (w 0x961c5833d0a16 0x940148099001d 0xe2c230851f0dda 0xc26180150002)) (q (w 0x1aec08186ef0db2 0x394359400f802e 0x156c25385ac804b 0x1aa408783fd1122) (w 0x86c06086130ca2 0x148c3ce80330432 0x42c35a80250dda 0x3c36e80a101f6))))) (q (q (q (q (w 0x1b6400184c30002 0x40c22986bb0dca 0x1400b86e30dde 0x14a43704001802a) (w 0xc00a80170002 0x7fc0018015006e 0x16543854001802a 0x1c1c06481950e26)) (q (w 0x284c2f340038002 0x5f2007c2c7057e 0x5638c86f50692 0x289c09881e100a1) (w 0x2bc056899f0602 0xe6405085670826 0x3c15580150dfe 0x1c2c1e183a10eda))) (q (q (w 0x165424d828305d2 0x25cc38c86f50e26 0x13c00084550e0e 0x19412c400f8d7a) (w 0x1ae41ad868f00d6 0x7bc4008503039a 0x2ec28b823b1166 0x44437b80270296)) (q (w 0x167c15583790126 0x72c1d983bb0736 0x1c6437a83f90796 0x1c8c001872112e6) (w 0x438e84550e0e 0x1a4a00ac6bd009e 0x8ec4c4800d016a 0x150c10b80178862)))) (q (q (q (w 0x123c30986b90e82 0xb1c16182bf054a 0x1c8c29184550576 0x13bc0c78624804b) (w 0x1cbc2d681c9018e 0x18f435685f90422 0x126425180e30d3e 0x13c0d383170ea2)) (q (w 0xa6217852308aa 0x45c11080f70169 0x8ec324801700e2 0x18407587908057) (w 0xc74015801b0496 0xf3c1cf80290d72 0x1db4012817d0746 0x1bac385841f0a2e))) (q (q (w 0x13c39189730692 0x4383871d08aa 0x1d2012c6f50e32 0x11543ba80bd0946) (w 0x112014c3b5077a 0x2b44cf8a270122 0x2840d38029015e 0x11544b983b50556)) (q (w 0x1d2014c3bd009e 0x5d407889c10346 0x2842e2878f018e 0xac08687168057) (w 0xed430e85d50052 0x9437f80a1077a 0x1c6437a800f002a 0x1bac001872112e6)))))) (q (q (q (q (q (w 0x1c7422a87070e46 0x1af4070804f0002 0x5c03080d8801f 0x1efa00ac1210862) (w 0x8a00bc28907a2 0x6c324402581b6 0xc3754029929e 0xe391871d0e42)) (q (w 0x7d4020804d0219 0x1c1c375871d0dea 0x434020402b8002 0x17942e6802a805b) (w 0x19fc34e87c10d46 0xaac37583d90d3e 0x1c6437a861d0baa 0x1c74391869705c6))) (q (q (w 0x332015c0010e0e 0xac35e403386ce 0x15143508657131e 0x3c39180030a46) (w 0xae00087070e3a 0xd9c3218153019d 0x13442a81a5050a 0x1bd44ee81f5009e)) (q (w 0x11ec37585230e32 0x1c1c391871d061a 0x9a43e740378002 0x179402688d1074a) (w 0x19fc34e87c10d46 0x4aa021c41f0d3e 0x16c42f7817b040a 0x190c134826d0132)))) (q (q (q (w 0x6944ce827d050a 0x1ae4091879310aa 0xdc24c833b0086 0x1bd41ed89dd098e) (w 0x1734375853b0e32 0x1cf435185bd0bca 0x1a743e086970ebe 0x263c385869f0cfe)) (q (w 0x148c2a286a10cae 0xaec00087070e46 0x107c38e830d08f6 0xc35e87130056) (w 0x4c152402b801e 0x19f42f287c102b2 0x1ae2009c4cd0d0a 0xc0418b8037802a))) (q (q (w 0x1e4c02781a30026 0x188438584a30c1e 0x1bd41e883cb12c2 0x1c7439187070e32) (w 0x4e1a480010dd6 0x173418b83130059 0x68c2ea86b10ea2 0x187415584a301a6)) (q (w 0x38402789730f36 0x1c1c38c86f50026 0xf64000871d0e46 0x86410b86eb0e3a) (w 0xac00186bd0436 0x112c04481968027 0x126428b85ab0862 0x9f4142826d0d72))))) (q (q (q (q (w 0x21544ce804d0ec2 0x1bd43c984550872 0xa9c10c82170e32 0x1f0435185e5061a) (w 0x48434f867f0d3a 0x1a8432b898f0e16 0x1c8c291847b0a82 0x107c00087070e3a)) (q (w 0xc00786bd0e26 0x4e01586eb0026 0x74c027845502b1 0x614093868703ea) (w 0xb8c426879b0c42 0x11ec07985e50ebe 0x1d643f886350c56 0x4c37f80a10666))) (q (q (w 0x1bd401582190436 0x438386bd0e32 0xc291871d001e 0x35a009c6eb0e46) (w 0x82411986030b9e 0xe9c19d872f01a6 0x148c34b873d0ebe 0x43838339079e)) (q (w 0x1cbc06985ac8057 0x52016c3cf0ebe 0xe7c02686b9063a 0x231c37f401588aa) (w 0x19e44c7870b002a 0x176c308862b0c9e 0x24cc10b81f5005a 0x1c64015814f0a8a)))) (q (q (q (w 0x148c38e800f0d7a 0xce439186eb0006 0x4e00087070026 0x3fc0ec81510af5) (w 0x1d1c275818d03ea 0x19fc49882911066 0x1cf4331875f120e 0x1a8c34b869f0b7a)) (q (w 0x148c38c86f50a8a 0xa0c21787730936 0x1c1c17483d1079e 0xc0401b40158002) (w 0x13c08381a31162 0x1c2c217877303ea 0xc340ae402b8b2a 0x148c3cd85ad1056))) (q (q (w 0x1c1c01586bc805b 0x6343a3402b8002 0x1d6431586630ebe 0xb401586ff0142) (w 0x5410b82190436 0x1dcc14183cf07a2 0x1c1c38c86f505d2 0x10bc37586bd0002)) (q (w 0x1c8c001800f0026 0x6c20d40038e3a 0xc3b38720801f 0x13ec01440138dd6) (w 0x171c43d80d4802b 0x1fac04b82b30072 0xfe41cd841f0126 0xa6001823d0002))))))))) (q (q (q (q (q (q (q (w 0x1624005801b12d5 0x8f4014802b8e16 0x112a014c6eb0006 0x9640bb85650062) (w 0x1e408281eb0a02 0x1ac05a814b0b8e 0x8f42878431001a 0xa4389400d8222)) (q (w 0x3340eb89828053 0xc602785cd0bca 0x72c01bc96b0e15 0x437580290732) (w 0xc38980130a76 0x5600a877a8053 0x12e407a82d10c91 0x1d4c1278577006a))) (q (q (w 0x1fac121850f06c2 0xcc40a40398222 0x171430981f5009e 0xce00087070b6e) (w 0xe6c01980990071 0x1af4000871d0e16 0x52019c3c30006 0xcc2c481450102)) (q (w 0xf0c001823d0e26 0x27429e871e802b 0x3435c810b034e 0x1c2c18981f508aa) (w 0xd2435e80030e3a 0x6c504400d842e 0x5400685890016 0xc11e87130786)))) (q (q (q (w 0x7d422a80628017 0x19542f287c10cfe 0x100432d86510ca6 0x1c1c38c86f50626) (w 0x155438e86bd0002 0xc11e802b0006 0x2e389800b0692 0x1c2c15b83671029)) (q (w 0x19440fa877512d6 0x18c43c085cd0c2e 0xe6405087590c6a 0x1c74383800b0dfe) (w 0x1af400086eb0006 0x21f2005c0290026 0x1c4054807d0032 0x1c053805d055a))) (q (q (w 0x444289823d055e 0x46c0fa400d8fd6 0x186c30b85cd0caa 0x3435c82f50216) (w 0xa0c21787190dea 0x1c2c1e1871d089e 0x7d200ac0010e0e 0xd6431e8617102a)) (q (w 0x1c74383870b0506 0x1ae4085803c8033 0xb2406a89188053 0x18415980d9108e) (w 0xfd44f4807b000e 0x1fac00c800d0156 0xe6c2178003012e 0x113c3858029023a))))) (q (q (q (q (w 0x438382830e3a 0x41cd80150d7a 0xcaa006c0030d7a 0x105c18e890b0092) (w 0x8f421781211412 0x2c00681450b12 0xf9c37580030026 0xc0058013001a)) (q (w 0xf244fe400d8dd6 0xbc3b5826b078a 0xc4c1dc834b0f06 0x28401b8333089e) (w 0x2c00686ff0732 0x1c1c38c86f50026 0xc38e86bd0002 0x1bac1ba80038dd6))) (q (q (w 0x2140e086028017 0x31c01f804f0466 0x1b4012400d819a 0x21f405a86f705f6) (w 0x4e18f80710d86 0x9a400ac28f03e9 0x1ae4006809906c2 0x22a4202872f1336)) (q (w 0x193c35781110582 0x17342de87410c2e 0x18e431e873d0fc2 0xf2c1cd83590c82) (w 0xc38c86f507f2 0x1c8429186bd0dd6 0x438387130016 0xab418d89c6801b)))) (q (q (q (w 0x283c00e82e08033 0xc844c4864900d2 0xa8c18784aa803b 0x185c063817510a2) (w 0x17243c7873d0d1a 0xa0c06685c50b86 0x271a012c453009e 0x74007c59d001e)) (q (w 0x1bd435c80250132 0x1c4c35e80010e0e 0xc2ce80190e42 0x74193800e803b) (w 0x34385876d03ea 0x1c8c00586eb0006 0x3e1908118801b 0x1bdc39a80b713d5))) (q (q (w 0x17c00f80070786 0x3c385839b012e 0x50c28982670c92 0x1c4c141800d0b0e) (w 0x437580030e0e 0x101419f400d8d7a 0x196c06382c10f4a 0x1e3c3a0873d0ebe)) (q (w 0x3342e285c30b9a 0x130c13f81f5009e 0x3e1e58523085e 0x1734066804f03e9) (w 0x1bd4007836f0c82 0x1af437580030e32 0x1c8c1e580c90e42 0xdaa007c0010e0e)))))) (q (q (q (q (q (w 0x19c415584a90f7a 0x9fc142854f1166 0x24cc0a782dc803b 0x9a414f83ff0606) (w 0x1abc202889106c2 0x1b1c00e836f0fc2 0x193c16081f5009e 0x90434b85c30c22)) (q (w 0xf2c0078099013e 0x1c6437a87230a46 0x10bc35e80030986 0xe6c38380c90e42) (w 0x1bac006800107f2 0x437580030076 0x3a40c3400f801a 0x70c025809b0032))) (q (q (w 0x145c2ce80010042 0x34007870b0eda 0xf52006c6eb0006 0x1c8c2e680770eea) (w 0x1dac2bc86350e26 0x28400183b901de 0x438382ef0d7a 0x1cf43f68730801f)) (q (w 0x16740fa87750b86 0x1bfc007870b0eda 0x1bac0018707001a 0x1ca006c6bd0002) (w 0xd4112806f0756 0x12640e188090026 0x1c8c1e5898d0052 0x1c1c14183f90476)))) (q (q (q (w 0x42c3b7400f8222 0x2dc35c801d862a 0x175c00386490dee 0x25c00781430a26) (w 0xfe41cd823b0006 0x13c00087070506 0x192200fc4530d7a 0x50c28985d70496)) (q (w 0x7c04c8097001e 0xe6c11d80030d7a 0x1c4c229800107f2 0x196c1608154801f) (w 0x1e3c3a0873d0c2e 0x17142e185c90b9a 0x2dc37b401f88a6 0x8a003c0070c92))) (q (q (w 0x14c07e806f01be 0x4c003c00701ba 0x12640e18115012e 0x1c8c1e5898d0052) (w 0x2c390800f0b0e 0x1c4c14180e108a6 0x3411d80ab0006 0xe6c37587070d7a)) (q (w 0xeb2005c00107f2 0x52441e819f0a02 0x8ec12c80350962 0x61a007c1110a2e) (w 0x70c02580db05f6 0x2232010c1110476 0x4a011c3150216 0x44411d8007095e))))) (q (q (q (q (w 0x1e28b8021012e 0x19c439b82d70951 0x2642a7875f0496 0xf2c45480230c9e) (w 0x1c1c37a87230a46 0x13c00184c30002 0x1c35c85870d7a 0x1c840fa8021001e)) (q (w 0x2c21780c90a2e 0x2ac00183f90736 0x1c1c35e800d015e 0x27d2003c6eb0002) (w 0x2452005c59d026e 0x6400589890036 0x1c2c3b680030b3a 0x3411d80ab000e))) (q (q (w 0x289c00a40078dd6 0x185c3938729078a 0x3bc31586310e7a 0x2b405786eb0e32) (w 0x438383330d7a 0x1064503800a801f 0x3c385876d0b3a 0x8ec05580030e26)) (q (w 0xe6437f86eb001a 0x11fa005c001000e 0x1d7c10d82a90616 0x18ac13f879d0f06) (w 0xee4077816f0796 0x3e17783330142 0x1c2c2ce80210195 0x107c3918867001e)))) (q (q (q (w 0x10bc28b803b08ae 0x8ec00386ff0016 0x1c6437a800d0156 0x130c35e80010e0e) (w 0x492001c6eb0006 0x7dc001400787ce 0xe140d240038dd6 0x114c3e2400b8422)) (q (w 0x1654371400d8506 0x4e377800f8dd2 0xa00ac04f0edd 0x7e4001401983fa) (w 0x1cf4331886a8037 0xa0c42a861100ae 0x2941c984f48043 0x17d41e180210d76))) (q (q (w 0x4c1898725119a 0x1b8400786e30dda 0x1fdc00287110036 0x1ffc00c80010006) (w 0x400187f705de 0x169a007c003100e 0x4e001800f01ce 0x4c00782150b4d)) (q (w 0x400187f705de 0x400d86de801f 0x8605880028027 0xdb415e80af0b55) (w 0x17ac41585410bb2 0xf1408d83fb029e 0x8c0fc86d88047 0x229c1dd82388047))))))) (q (q (q (q (q (w 0x12b40d280230e7e 0xc4434186551262 0x17342de87410e7a 0x184c30887fb0c2e) (w 0x13c40a81070c36 0x1438882830626 0x4c00780030042 0x8e00189d50032)) (q (w 0x340dd80411131 0x201c001400d809e 0xc3dc8023004b 0x2682011c00303fe) (w 0xb42de874101fe 0x9c056861b0c26 0xf9442a800b020e 0x104c04983010566))) (q (q (w 0x235c08986d90dca 0xba44b983c3079e 0x13c1c783790a46 0x1bba005c0b10506) (w 0x1fdc00581f909c6 0x1c44011800f0002 0x287400180050032 0xa005c0250006)) (q (w 0x25d2005c00b0ffe 0xccc29182e9002e 0xf9c1268908802f 0x1b9400b86ef0b02) (w 0x2b4089800503f2 0x5e42b385690156 0x4c05880a10666 0x2c011800f0006)))) (q (q (q (w 0x201c0018a1d0032 0x25a436440058006 0x93413187af10f6 0x1372005c57f04ce) (w 0x215418083ff1022 0x18e431e87410c2e 0x5e1ff8544801f 0x16f430b86a310aa)) (q (w 0xaf2011c1db0bf2 0x16b42d589810be6 0x8c10c821b0146 0x215418389ca8047) (w 0x18f43c086170eb2 0x4342b587270c72 0x640e88004804b 0x165c09440278006))) (q (q (w 0x215401880168053 0x3c3a086170342 0xdbc32086390c7a 0x1f5c09c877e802f) (w 0x71c27584ed03de 0x2b425380228057 0x129400680c5015e 0x148c00f8453131a)) (q (w 0x3a011c3cb0506 0xac3eb8245010e 0x5c055802309da 0x2634252800d0932) (w 0xa0c291801f08a6 0x24cc2d7400f8796 0x3e41ff860d029e 0x18f43a0861710aa))))) (q (q (q (q (w 0x13c1b780470c72 0x1f843578794802f 0x13b401587d70462 0x114c28680ab0046) (w 0x1b9436c83cb0506 0x42c35a800f002e 0x7c25384a5001a 0x1b943768523131a)) (q (w 0xf2c013801b0db2 0xd24001850d000a 0x4c141801908a6 0xa4370400d8042) (w 0x1434002800d0036 0x7e4059400d8006 0x1b7414a85be801f 0x84141800f0036))) (q (q (w 0x400680130006 0x854004400f87f2 0x11bc4a540098022 0x214416c84ab0556) (w 0x1cf433180c702ea 0x3442e285c30f1e 0xa0c229804f002a 0xa0c22980248023)) (q (w 0x16cc00885ab0ba6 0x2b4199817904de 0x2842b4826b0ace 0x2842b4829b04b6) (w 0x6400180210ffe 0x4c00780090b46 0x259a004c00d0002 0x93413187af064a)))) (q (q (q (w 0x1bbc35a857f04ce 0xc002801d0036 0xa0c229804f0012 0x1bba006c0130032) (w 0x3404c81f90016 0xc00287ff0012 0x83c370400b8042 0x1ffc00581f90dde)) (q (w 0x2e0048003000a 0x7e4377800704ad 0x30c00280030002 0x600583490012) (w 0x7fc00087b90005 0xe0f880018006 0x1baa000c001101d 0x10006))) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h32 h36 h44 h58 h59 h64 h78 h79 h91 h92 h100 h110 h114 h122 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2613086 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u92 Z1438 92),(R (R Z2456 u44 44) u64 64),Z3604⟩,⟨Z402,(R u36 Z1771 36),(R Z2776 u50 50),Z3830⟩,⟨(R u79 Z773 79),Z2011,(R u121 Z2943 121),Z4122⟩,⟨Z1129,Z2219,Z3296,Z1129⟩⟩,⟨⟨(R u65 Z70 65),(R u78 Z1529 78),(R u114 Z2579 114),Z3665⟩,⟨Z475,(R (R u36 Z1842 36) u44 44),Z2814,Z3878⟩,⟨(R u78 Z819 78),Z2051,Z3105,(R Z4165 u60 60)⟩,⟨Z1182,(R u37 Z2278 37),Z3314,Z1182⟩⟩,⟨⟨Z149,Z1588,Z2641,Z3724⟩,⟨(R u91 Z558 91),(R u37 Z1908 37),Z2856,(R Z3988 u32 32)⟩,⟨(R Z962 u27 27),(R u121 Z2100 121),(R (R Z3179 u58 58) u64 64),(R Z962 u27 27)⟩,⟨Z1227,(R Z2354 u14 14),Z3427,Z1227⟩⟩,⟨⟨(R u78 Z288 78),(R u37 (R u1 Z1678 1) 37),(R u114 Z2684 114),Z3773⟩,⟨(R u78 Z702 78),(R u37 Z1970 37),Z2911,(R Z4070 u32 32)⟩,⟨(R u85 Z1060 85),(R (R Z2169 u110 110) u122 122),Z3239,(R u85 Z1060 85)⟩,⟨(R u92 Z1325 92),(R u79 Z2415 79),Z3512,(R u92 Z1325 92)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1461 21),(R (R Z2461 u44 44) u64 64),Z3612⟩,⟨Z406,Z1782,(R u114 Z2792 114),Z3835⟩,⟨Z777,Z2019,(R u121 Z3027 121),Z4136⟩,⟨(R u21 Z1140 21),Z2250,Z3300,(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u78 Z1542 78),(R (R u114 Z2591 114) u122 122),Z3680⟩,⟨Z509,(R u37 Z1879 37),Z2829,Z3882⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z2058 u100 100),(R u57 Z3117 57),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1213,(R u101 Z2316 101),Z3319,Z1213⟩⟩,⟨⟨Z158,(R u91 (R u79 Z1596 79) 91),Z2645,Z3747⟩,⟨Z570,(R u101 Z1932 101),(R Z2881 u64 64),(R Z4011 u60 60)⟩,⟨(R u91 Z980 91),Z2117,Z3193,(R u91 Z980 91)⟩,⟨(R u57 Z1242 57),Z2387,Z3436,(R u57 Z1242 57)⟩⟩,⟨⟨(R Z296 u69 69),Z1712,(R Z2698 u100 100),Z3791⟩,⟨(R u78 Z714 78),Z1983,(R u57 Z2926 57),(R Z4075 u32 32)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2191 u44 44) u59 59),Z3252,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u92 (R u91 Z1373 91) 92),Z2420,Z3519,(R u92 (R u91 Z1373 91) 92)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1490 85),(R Z2482 u110 110),Z3652⟩,⟨(R u65 Z440 65),Z1810,(R u114 Z2796 114),Z3861⟩,⟨(R u79 (R u78 Z806 78) 79),Z2025,(R u121 Z3037 121),Z4150⟩,⟨(R u85 Z1158 85),Z2262,Z3304,(R u85 Z1158 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1553,(R Z2615 u59 59),Z3712⟩,⟨(R (R Z538 u15 15) u27 27),(R u101 Z1891 101),Z2839,Z3886⟩,⟨Z897,Z2064,(R u121 Z3138 121),Z897⟩,⟨Z1217,Z2330,Z3325,Z1217⟩⟩,⟨⟨Z172,(R u92 Z1643 92),Z2654,Z3759⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 Z1938 101),Z2887,Z4033⟩,⟨Z990,(R (R Z2143 u44 44) u58 58),(R (R Z3209 u110 110) u122 122),Z990⟩,⟨Z1288,Z2399,Z3470,Z1288⟩⟩,⟨⟨(R u79 Z335 79),(R Z1737 u50 50),(R u37 (R u21 Z2720 21) 37),Z3820⟩,⟨(R (R u78 Z721 78) u110 110),(R u101 Z1988 101),(R u121 Z2935 121),Z4086⟩,⟨(R u85 Z1103 85),Z2197,Z3260,(R u85 Z1103 85)⟩,⟨(R u92 (R u91 Z1421 91) 92),(R u79 Z2426 79),Z3525,(R u92 (R u91 Z1421 91) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1507,Z2486,Z3658⟩,⟨Z459,(R u36 Z1819 36),Z2806,Z3874⟩,⟨(R u79 Z813 79),Z2031,(R u121 (R u91 Z3041 91) 121),(R Z4156 u60 60)⟩,⟨(R u85 Z1168 85),(R Z2273 u100 100),Z3308,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1583,Z2626,Z3718⟩,⟨(R u91 Z554 91),(R u101 (R Z1904 u69 69) 101),Z2849,(R Z3915 u60 60)⟩,⟨Z936,(R u57 Z2076 57),Z3155,Z936⟩,⟨Z1223,Z2341,Z3333,Z1223⟩⟩,⟨⟨(R Z192 u100 100),Z1656,(R u114 Z2675 114),Z3763⟩,⟨(R u79 (R u78 Z645 78) 79),(R u37 Z1959 37),Z2907,(R Z4065 u32 32)⟩,⟨(R Z1015 u28 28),(R (R Z2164 u110 110) u122 122),(R (R Z3233 u59 59) u64 64),(R Z1015 u28 28)⟩,⟨(R (R Z1310 u28 28) u58 58),Z2411,Z3506,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R Z349 u69 69),(R u114 Z1758 114),Z2753,Z3826⟩,⟨(R u79 Z759 79),(R u101 Z1998 101),(R u121 Z2939 121),Z4115⟩,⟨(R u85 Z1109 85),Z2207,Z3291,(R u85 Z1109 85)⟩,⟨(R u92 (R u91 Z1427 91) 92),Z2435,Z3568,(R u92 (R u91 Z1427 91) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u92 Z1446 92),(R Z2457 u44 44),Z3608⟩,⟨Z403,(R u36 Z1773 36),(R Z2778 u50 50),Z3831⟩,⟨(R u79 Z774 79),(R u36 Z2016 36),(R u121 Z2944 121),Z4123⟩,⟨(R u21 Z1130 21),Z2220,Z3297,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u78 Z1536 78),(R u114 Z2580 114),Z3666⟩,⟨(R u78 Z492 78),(R (R u36 Z1843 36) u44 44),Z2815,Z3879⟩,⟨Z823,Z2052,(R u57 Z3106 57),(R Z4166 u60 60)⟩,⟨Z1189,(R u37 Z2281 37),Z3316,Z1189⟩⟩,⟨⟨(R u36 Z151 36),(R u79 Z1589 79),Z2642,Z3733⟩,⟨Z565,(R u37 Z1910 37),Z2859,Z3992⟩,⟨Z969,(R u121 Z2102 121),(R (R Z3180 u58 58) u64 64),Z969⟩,⟨Z1228,Z2382,Z3432,Z1228⟩⟩,⟨⟨(R u78 Z290 78),(R u101 (R u65 Z1692 65) 101),(R u114 Z2686 114),Z3784⟩,⟨(R u78 Z703 78),(R u37 Z1971 37),(R u57 Z2923 57),(R Z4072 u32 32)⟩,⟨(R u85 Z1062 85),Z2170,Z3242,(R u85 Z1062 85)⟩,⟨(R u92 (R u91 Z1369 91) 92),Z2416,Z3514,(R u92 (R u91 Z1369 91) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1475 85),Z2466,Z3613⟩,⟨(R u1 Z421 1),Z1785,Z2793,Z3839⟩,⟨Z795,(R u36 Z2022 36),(R u121 Z3028 121),(R Z4138 u60 60)⟩,⟨(R u21 Z1142 21),Z2252,Z3301,(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u78 Z1545 78),(R (R u114 Z2592 114) u122 122),Z3707⟩,⟨Z512,(R u37 (R Z1888 u5 5) 37),Z2832,Z3883⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z2060 u100 100),(R u57 Z3118 57),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1214,(R u101 Z2317 101),Z3321,Z1214⟩⟩,⟨⟨(R u36 Z159 36),(R u91 Z1597 91),Z2646,Z3752⟩,⟨(R (R Z588 u28 28) u44 44),(R u101 Z1934 101),Z2882,(R Z4012 u60 60)⟩,⟨(R u91 Z982 91),(R (R Z2138 u44 44) u58 58),(R (R Z3205 u110 110) u122 122),(R u91 Z982 91)⟩,⟨(R u57 Z1245 57),Z2388,Z3437,(R u57 Z1245 57)⟩⟩,⟨⟨(R u79 Z331 79),(R u36 Z1723 36),(R u37 (R u21 Z2710 21) 37),Z3810⟩,⟨(R u78 Z718 78),(R u101 Z1985 101),(R u57 Z2927 57),(R (R Z4076 u32 32) u60 60)⟩,⟨(R u21 Z1080 21),(R (R Z2193 u44 44) u59 59),Z3257,(R u21 Z1080 21)⟩,⟨(R u92 (R u91 Z1375 91) 92),(R u79 Z2421 79),Z3521,(R u92 (R u91 Z1375 91) 92)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1493 85),(R Z2483 u110 110),Z3653⟩,⟨(R u65 Z443 65),Z1811,(R u114 Z2797 114),Z3866⟩,⟨(R u79 (R u78 Z807 78) 79),(R u36 Z2028 36),(R u121 (R u91 Z3038 91) 121),(R Z4151 u60 60)⟩,⟨(R u85 Z1159 85),Z2265,Z3305,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1574 u15 15) u27 27) u32 32),(R Z2616 u59 59),Z3713⟩,⟨(R u91 Z546 91),(R u101 Z1894 101),Z2840,Z3895⟩,⟨(R u114 Z922 114),(R u57 Z2067 57),(R u121 Z3143 121),(R u114 Z922 114)⟩,⟨Z1218,Z2332,Z3327,Z1218⟩⟩,⟨⟨Z173,(R u92 Z1645 92),(R u36 Z2657 36),Z3760⟩,⟨(R u92 Z607 92),(R u101 Z1941 101),Z2889,(R Z4035 u32 32)⟩,⟨(R Z1010 u28 28),Z2145,(R (R Z3210 u110 110) u122 122),(R Z1010 u28 28)⟩,⟨Z1293,(R Z2404 u15 15),Z3471,Z1293⟩⟩,⟨⟨(R u79 Z343 79),(R u114 Z1755 114),(R u101 (R u85 Z2736 85) 101),Z3821⟩,⟨(R (R u78 Z722 78) u110 110),(R u101 Z1995 101),(R u121 Z2936 121),Z4089⟩,⟨(R u85 Z1106 85),Z2198,Z3261,(R u85 Z1106 85)⟩,⟨(R u92 (R u91 Z1424 91) 92),(R u79 Z2427 79),Z3563,(R u92 (R u91 Z1424 91) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1518,(R Z2487 u110 110),Z3660⟩,⟨Z462,(R u36 Z1822 36),Z2811,Z3875⟩,⟨(R u78 Z814 78),Z2045,(R u92 Z3096 92),(R Z4157 u60 60)⟩,⟨(R u85 Z1170 85),(R Z2274 u100 100),Z3309,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u91 (R u79 Z1585 79) 91),Z2630,Z3719⟩,⟨(R u91 (R u79 Z555 79) 91),Z1905,Z2850,(R Z3925 u32 32)⟩,⟨Z942,(R u57 Z2080 57),Z3158,Z942⟩,⟨Z1224,Z2343,Z3337,Z1224⟩⟩,⟨⟨(R Z193 u100 100),(R u37 (R u1 Z1666 1) 37),(R u114 Z2677 114),Z3764⟩,⟨(R u79 (R u78 Z647 78) 79),(R u37 Z1960 37),Z2908,(R Z4066 u32 32)⟩,⟨(R u92 Z1017 92),(R (R Z2166 u110 110) u122 122),(R (R Z3234 u59 59) u64 64),(R u92 Z1017 92)⟩,⟨(R (R Z1311 u28 28) u58 58),(R u79 Z2412 79),Z3508,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z382,(R Z1760 u100 100),Z2767,Z3827⟩,⟨(R u79 Z763 79),(R u101 Z1999 101),(R u121 Z2940 121),Z4117⟩,⟨(R u85 Z1111 85),Z2211,Z3293,(R u85 Z1111 85)⟩,⟨(R u92 (R u91 Z1428 91) 92),Z2439,Z3569,(R u92 (R u91 Z1428 91) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1447,(R (R Z2458 u44 44) u64 64),Z3610⟩,⟨Z404,(R u36 Z1774 36),(R u114 Z2790 114),Z3832⟩,⟨(R u79 Z775 79),(R u36 Z2017 36),(R (R u121 Z2945 121) u122 122),Z4124⟩,⟨(R u21 Z1131 21),Z2221,Z3298,(R u21 Z1131 21)⟩⟩,⟨⟨Z87,(R u78 Z1540 78),(R (R u114 Z2588 114) u122 122),Z3668⟩,⟨(R u78 Z498 78),(R (R u36 Z1844 36) u44 44),Z2823,Z3880⟩,⟨(R u21 (R u1 Z842 1) 21),Z2053,(R u57 Z3111 57),Z4167⟩,⟨Z1195,(R u37 Z2287 37),Z3317,Z1195⟩⟩,⟨⟨Z155,(R u91 (R u79 Z1591 79) 91),Z2643,Z3742⟩,⟨Z566,(R u37 Z1911 37),Z2862,Z4000⟩,⟨(R u91 Z971 91),(R u121 Z2106 121),(R (R Z3181 u58 58) u64 64),(R u91 Z971 91)⟩,⟨Z1230,Z2383,Z3433,Z1230⟩⟩,⟨⟨(R u78 Z291 78),(R u101 (R u65 Z1698 65) 101),(R u114 Z2688 114),Z3787⟩,⟨(R u78 Z705 78),(R u37 Z1972 37),(R u57 Z2924 57),(R Z4073 u32 32)⟩,⟨(R u85 Z1064 85),Z2181,Z3245,(R u85 Z1064 85)⟩,⟨(R u92 (R u91 Z1370 91) 92),(R u79 Z2417 79),Z3515,(R u92 (R u91 Z1370 91) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1481 85),Z2467,Z3632⟩,⟨(R u65 Z434 65),Z1808,Z2794,Z3840⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u36 Z2023 36),(R u121 (R u91 Z3029 91) 121),Z4139⟩,⟨(R u21 Z1144 21),Z2255,Z3302,(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u78 Z1546 78),(R (R u114 Z2593 114) u122 122),Z3708⟩,⟨Z516,(R u101 Z1889 101),Z2837,Z3884⟩,⟨Z883,(R Z2062 u100 100),(R u121 Z3132 121),Z883⟩,⟨Z1215,(R u101 Z2320 101),Z3322,Z1215⟩⟩,⟨⟨(R u36 Z160 36),(R u91 (R u79 Z1598 79) 91),Z2647,Z3756⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1935 101),(R Z2884 u64 64),(R Z4019 u32 32)⟩,⟨Z985,(R (R Z2140 u44 44) u58 58),(R Z3206 u122 122),Z985⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2390,Z3439,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨Z332,(R u36 Z1725 36),(R u37 (R u21 Z2716 21) 37),Z3816⟩,⟨(R (R u78 Z719 78) u110 110),(R u101 Z1986 101),(R u57 Z2928 57),(R Z4077 u32 32)⟩,⟨(R u21 Z1081 21),(R (R Z2194 u44 44) u59 59),Z3258,(R u21 Z1081 21)⟩,⟨(R u91 Z1384 91),(R u79 Z2424 79),Z3522,(R u91 Z1384 91)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1496,(R Z2484 u110 110),Z3654⟩,⟨(R u65 Z450 65),(R Z1813 u100 100),(R u114 Z2798 114),Z3868⟩,⟨(R u79 Z811 79),(R u36 Z2029 36),(R u121 Z3039 121),Z4154⟩,⟨(R u85 Z1166 85),(R Z2270 u100 100),Z3306,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u91 Z1580 91),(R Z2618 u59 59),Z3715⟩,⟨(R u91 (R u79 Z550 79) 91),(R u101 Z1895 101),Z2841,(R Z3903 u32 32)⟩,⟨(R u114 Z928 114),(R u57 Z2070 57),(R u121 Z3144 121),(R u114 Z928 114)⟩,⟨Z1220,Z2335,Z3328,Z1220⟩⟩,⟨⟨Z179,(R u92 Z1650 92),(R u36 Z2666 36),Z3761⟩,⟨(R u92 Z610 92),(R Z1957 u110 110),Z2893,(R Z4047 u60 60)⟩,⟨(R Z1013 u28 28),Z2147,Z3211,(R Z1013 u28 28)⟩,⟨Z1294,(R Z2408 u15 15),Z3472,Z1294⟩⟩,⟨⟨(R u79 Z344 79),Z1756,(R u101 (R u85 Z2742 85) 101),Z3823⟩,⟨(R (R u78 Z723 78) u110 110),(R u101 Z1996 101),(R u121 Z2937 121),(R Z4097 u60 60)⟩,⟨(R u85 Z1107 85),Z2201,Z3262,(R u85 Z1107 85)⟩,⟨(R u92 (R u91 Z1425 91) 92),(R u79 Z2428 79),Z3564,(R u92 (R u91 Z1425 91) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z1521 u14 14) u32 32),(R Z2511 u50 50),Z3661⟩,⟨Z463,(R (R u36 Z1839 36) u44 44),Z2812,Z3876⟩,⟨(R u78 Z817 78),Z2046,(R u92 Z3097 92),(R Z4162 u60 60)⟩,⟨(R u85 Z1171 85),(R Z2275 u100 100),Z3310,(R u85 Z1171 85)⟩⟩,⟨⟨Z139,(R u91 Z1586 91),Z2636,Z3721⟩,⟨(R u79 Z556 79),(R u37 Z1906 37),Z2851,(R Z3937 u60 60)⟩,⟨Z943,(R u121 Z2093 121),Z3167,Z943⟩,⟨Z1225,Z2346,Z3339,Z1225⟩⟩,⟨⟨(R u78 Z284 78),(R u37 (R u1 Z1672 1) 37),Z2678,Z3765⟩,⟨(R u79 (R u78 Z648 78) 79),(R u37 Z1961 37),Z2909,(R Z4068 u32 32)⟩,⟨(R u92 Z1029 92),(R Z2167 u122 122),(R (R Z3236 u59 59) u64 64),(R u92 Z1029 92)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2413,Z3509,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z400,Z1765,Z2768,Z3828⟩,⟨(R u79 Z771 79),(R u101 Z2000 101),(R u121 Z2941 121),Z4120⟩,⟨(R u85 Z1112 85),Z2217,Z3294,(R u85 Z1112 85)⟩,⟨(R u92 (R u91 Z1429 91) 92),Z2444,Z3570,(R u92 (R u91 Z1429 91) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u21 Z1449 21),(R (R Z2460 u44 44) u64 64),Z3611⟩,⟨Z405,(R u36 Z1775 36),(R u114 Z2791 114),Z3833⟩,⟨(R u79 Z776 79),(R u36 Z2018 36),(R u121 Z3026 121),(R Z4130 u60 60)⟩,⟨(R u21 Z1133 21),Z2222,Z3299,(R u21 Z1133 21)⟩⟩,⟨⟨Z88,Z1541,(R (R u114 Z2589 114) u122 122),Z3670⟩,⟨(R u78 Z503 78),(R u37 Z1873 37),Z2824,Z3881⟩,⟨(R u21 (R u1 Z849 1) 21),Z2057,(R u57 Z3112 57),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1201,Z2299,Z3318,Z1201⟩⟩,⟨⟨(R u36 Z156 36),(R u91 Z1592 91),Z2644,Z3746⟩,⟨Z567,(R u37 Z1913 37),(R Z2880 u64 64),Z4008⟩,⟨(R u91 Z979 91),Z2112,Z3186,(R u91 Z979 91)⟩,⟨Z1235,Z2385,Z3434,Z1235⟩⟩,⟨⟨(R u78 Z293 78),(R u101 (R u65 Z1703 65) 101),Z2691,Z3789⟩,⟨(R u78 Z709 78),(R u37 Z1974 37),(R u57 Z2925 57),(R Z4074 u32 32)⟩,⟨(R u85 Z1069 85),Z2188,Z3246,(R u85 Z1069 85)⟩,⟨(R u92 (R u91 Z1372 91) 92),(R u79 Z2418 79),Z3517,(R u92 (R u91 Z1372 91) 92)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1482 85),Z2478,Z3635⟩,⟨(R u65 Z437 65),Z1809,Z2795,Z3854⟩,⟨(R u79 (R u78 Z805 78) 79),(R u36 Z2024 36),(R u121 Z3036 121),Z4140⟩,⟨(R u85 Z1156 85),Z2261,Z3303,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1548,Z2594,Z3710⟩,⟨Z521,(R u101 Z1890 101),Z2838,Z3885⟩,⟨Z894,(R Z2063 u100 100),(R u121 Z3137 121),Z894⟩,⟨Z1216,(R Z2325 u110 110),Z3323,Z1216⟩⟩,⟨⟨(R u36 Z161 36),(R u79 Z1599 79),(R u36 Z2653 36),Z3758⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 Z1937 101),(R Z2885 u64 64),(R Z4031 u60 60)⟩,⟨Z989,(R (R Z2141 u44 44) u58 58),(R (R Z3207 u110 110) u122 122),Z989⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2394,Z3443,(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨(R u79 Z334 79),(R u36 Z1727 36),(R u37 (R u21 Z2719 21) 37),Z3818⟩,⟨(R (R u78 Z720 78) u110 110),(R u101 Z1987 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4078 u32 32)⟩,⟨(R u21 Z1085 21),(R (R Z2195 u44 44) u59 59),Z3259,(R u21 Z1085 21)⟩,⟨(R u91 Z1393 91),Z2425,Z3524,(R u91 Z1393 91)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1500,(R Z2485 u110 110),Z3656⟩,⟨Z455,(R Z1814 u100 100),Z2803,Z3873⟩,⟨(R u79 Z812 79),(R u36 Z2030 36),(R u121 (R u91 Z3040 91) 121),Z4155⟩,⟨(R u85 Z1167 85),(R Z2271 u100 100),Z3307,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u79 Z1582 79),(R Z2619 u59 59),Z3716⟩,⟨(R u79 Z551 79),(R u101 Z1898 101),Z2842,Z3907⟩,⟨Z930,(R u57 Z2074 57),(R u121 Z3150 121),Z930⟩,⟨Z1222,Z2340,Z3331,Z1222⟩⟩,⟨⟨(R Z191 u100 100),(R u92 Z1651 92),(R u114 Z2674 114),Z3762⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1958,Z2906,Z4049⟩,⟨(R Z1014 u28 28),Z2158,(R (R Z3232 u59 59) u64 64),(R Z1014 u28 28)⟩,⟨Z1305,Z2409,Z3501,Z1305⟩⟩,⟨⟨(R u79 Z346 79),(R u114 Z1757 114),(R u101 (R u85 Z2746 85) 101),Z3825⟩,⟨(R u79 Z757 79),(R u101 Z1997 101),(R u121 Z2938 121),(R Z4098 u60 60)⟩,⟨(R u85 Z1108 85),Z2205,Z3263,(R u85 Z1108 85)⟩,⟨(R u92 (R u91 Z1426 91) 92),Z2429,Z3566,(R u92 (R u91 Z1426 91) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z1524 u14 14) u32 32),(R u121 (R u114 Z2516 114) 121),Z3663⟩,⟨Z473,(R (R u36 Z1840 36) u44 44),Z2813,Z3877⟩,⟨(R u78 Z818 78),Z2047,(R Z3099 u122 122),Z4164⟩,⟨Z1180,Z2276,Z3311,Z1180⟩⟩,⟨⟨Z141,(R u79 Z1587 79),Z2639,Z3722⟩,⟨(R u91 (R u79 Z557 79) 91),(R u37 Z1907 37),Z2855,(R Z3987 u32 32)⟩,⟨Z946,(R u121 Z2096 121),Z3178,Z946⟩,⟨Z1226,(R Z2351 u14 14),Z3341,Z1226⟩⟩,⟨⟨(R u78 Z287 78),(R u37 (R u1 Z1677 1) 37),Z2680,Z3769⟩,⟨(R u78 Z654 78),(R u37 Z1969 37),Z2910,(R Z4069 u32 32)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2168 u110 110) u122 122),(R Z3237 u59 59),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R Z1314 u28 28) u58 58),Z2414,Z3510,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z401,(R u36 Z1770 36),Z2769,Z3829⟩,⟨(R u79 Z772 79),Z2009,(R u121 Z2942 121),(R Z4121 u60 60)⟩,⟨Z1128,Z2218,Z3295,Z1128⟩,⟨(R u92 (R u91 Z1430 91) 92),Z2450,Z3598,(R u92 (R u91 Z1430 91) 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
