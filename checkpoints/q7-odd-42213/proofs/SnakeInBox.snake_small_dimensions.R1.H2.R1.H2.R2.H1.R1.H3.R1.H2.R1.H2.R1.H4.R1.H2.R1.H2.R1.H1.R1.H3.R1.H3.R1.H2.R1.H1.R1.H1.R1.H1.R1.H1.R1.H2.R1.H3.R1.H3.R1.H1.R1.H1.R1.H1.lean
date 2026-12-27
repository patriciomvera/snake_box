import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s2613086 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117659824472116) (lf 57349) (lf 57349)) (lf 101716168335525) (lf 5436465169) (lf 62129856946281)) (node (lf 13758505101) (lf 11215841098488869093392) (lf 122609976631495) (lf 141304224768189)) (node (lf 30238247673863) (lf 136901614297257) (lf 16980353229) (lf 3326231)) (node (lf 1319057) (lf 14295867589) (lf 61029808365607) (lf 3293533))) (node (node (node (lf 10000343173) (lf 1736788) (lf 10000343173) (lf 10000343173)) (lf 1532077) (lf 123709085556881) (lf 9445818464107209818288)) (node (lf 44533509529617) (lf 12282405043) (lf 1117015867454570708) (lf 69827176415294)) (node (lf 17593863946248) (lf 4228341811) (lf 123710025162959) (lf 3326245)) (node (lf 99517413531813) (lf 6979977224) (lf 8121032807) (lf 3162479))) (node (node (node (lf 11208351879) (lf 126458199326806) (lf 11208351879) (lf 11208351879)) (lf 12684992653) (lf 14698602707) (lf 137454121795762)) (node (lf 12013756563) (lf 103916265447603) (lf 14967070931) (lf 141304358969585)) (node (lf 12550627475) (lf 68723570810925) (lf 53332690051105) (lf 3309873)) (node (lf 56628540153895) (lf 7315628109) (lf 139104396091565) (lf 116557896908816))) (node (node (node (lf 2751602697) (lf 139654620758136) (lf 2751602697) (lf 2751602697)) (lf 11879702671) (lf 121510599237829) (lf 16980599003)) (node (lf 117108257235091) (lf 34088551858198) (lf 12839492372788973043788) (lf 3227907)) (node (lf 12819112091) (lf 1432213954964701230) (lf 9445746397716005191888) (lf 3227973)) (node (lf 127005875364007) (lf 7449731087) (lf 13503584177088541343790) (lf 138548666662936)))) (node (node (node (node (lf 1106053) (lf 136351522422836) (lf 1106053) (lf 1106053)) (lf 101716168319113) (lf 7583965261) (lf 508967238281003056)) (node (lf 918828891648401540) (lf 132503030849681) (lf 122060287959238) (lf 141304224653501)) (node (lf 47832446984199) (lf 136901614280857) (lf 69825498701915) (lf 3326235)) (node (lf 15100813457) (lf 116561924366468) (lf 60480119693350) (lf 3318163))) (node (node (node (lf 11074117765) (lf 1966192) (lf 11074117765) (lf 11074117765)) (lf 3288703013) (lf 1080987069898670224) (lf 1007699)) (node (lf 7674566190327676371080) (lf 12282388627) (lf 1117015867454554264) (lf 141304358985919)) (node (lf 828750302635262088) (lf 12819341499) (lf 15101321423) (lf 3260711)) (node (lf 12148088997) (lf 745551) (lf 66528037642281) (lf 3285391))) (node (node (node (lf 1122313) (lf 126458870415456) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 51132995625029) (lf 17181909176)) (node (lf 29138736029715) (lf 101716973625493) (lf 16846119067) (lf 141304224751841)) (node (lf 14832378011) (lf 139100906021045) (lf 53332622934048) (lf 3277117)) (node (lf 56628003266567) (lf 14027432077) (lf 15906480301) (lf 131951059927056))) (node (node (lf 92918464454791) (lf 16040452263) (lf 972894631594852500) (lf 16846119099)) (node (lf 10268876933) (lf 101717107957927) (lf 139103053766869) (lf 3318163)) (node (lf 14966841499) (lf 140200551866551) (lf 9445746397715736690848) (lf 3195211)) (node (lf 1035923583082487942) (lf 16040730831) (lf 132507192058031) (lf 1376296)))) (node (node (node (node (lf 1089541) (lf 116560447045686) (lf 1089541) (lf 1089541)) (lf 828755251310133384) (lf 6510223377) (lf 141303419363565)) (node (lf 11745239183) (lf 132503030800529) (lf 119311441764505) (lf 1139548160517701820)) (node (lf 10256777044238822162438) (lf 1116994424628740248) (lf 69825364451415) (lf 3277089)) (node (lf 123705863905425) (lf 127008023044231) (lf 130857387704518) (lf 3228003))) (node (node (node (lf 13221798021) (lf 117661971955796) (lf 13221798021) (lf 13221798021)) (lf 7315234853) (lf 6107603027) (lf 679987)) (node (lf 7674638256168252833928) (lf 33538661834773) (lf 6241869851) (lf 1153061709118554334)) (node (lf 972878685320454280) (lf 12819325107) (lf 17114587355) (lf 3195179)) (node (lf 11611185285) (lf 1794255) (lf 68727060930637) (lf 3187075))) (node (node (node (lf 1677795335) (lf 139653010145376) (lf 1677795335) (lf 1677795335)) (lf 4228243495) (lf 50583239802948) (lf 2056315)) (node (lf 46730922074117) (lf 846776247694688404) (lf 68725987057755) (lf 1157564759124410592)) (node (lf 14832328845) (lf 16980091061) (lf 141302345490649) (lf 3211583)) (node (lf 10847144912193109417990) (lf 15906611405) (lf 69826572574823) (lf 100065759117336))) (node (node (lf 92919001325701) (lf 8781505959783715618958) (lf 52232641470487) (lf 68727731888189)) (node (lf 117108257235077) (lf 104465954169010) (lf 139103322218709) (lf 3178773)) (node (lf 999903581619568782) (lf 17114325175) (lf 1892579) (lf 3342667)) (node (lf 22542605918217) (lf 13893165199) (lf 140203773452495) (lf 126455112319016)))) (node (node (node (node (lf 4630618117) (lf 131953610063926) (lf 4630618117) (lf 4630618117)) (lf 483373) (lf 132506252353743) (lf 141303419347121)) (node (lf 13892968591) (lf 3959857203) (lf 136904298930389) (lf 69827243532351)) (node (lf 18143619768329) (lf 4228358203) (lf 12913288357382577635406) (lf 3195173)) (node (lf 29139809902597) (lf 5436383241) (lf 1071983720075411622) (lf 3195245))) (node (node (node (lf 2617319431) (lf 136353669906516) (lf 2617319431) (lf 2617319431)) (lf 15906250925) (lf 12470404365078758055954) (lf 2056371)) (node (lf 3422740499) (lf 32988906012692) (lf 14967087323) (lf 1148555359906676926)) (node (lf 155037179789339) (lf 16845856923) (lf 17114587343) (lf 3326251)) (node (lf 30239724216359) (lf 6241787981) (lf 16980517101) (lf 92368640737296))) (node (node (node (lf 1677795333) (lf 136355548954736) (lf 1677795333) (lf 1677795333)) (lf 7449600047) (lf 119311307530437) (lf 8523833435)) (node (lf 10182981044251920580612) (lf 34638307680279) (lf 68725987057741) (lf 3162371)) (node (lf 990895282853200020) (lf 69823216705591) (lf 141302345474209) (lf 3326271)) (node (lf 100616656707719) (lf 6376005711) (lf 69826572574767) (lf 123155503644696))) (node (node (lf 756688309946753156) (lf 62125695688721) (lf 6308945942) (lf 68727664771132)) (node (lf 14295670933) (lf 101717107974313) (lf 16980386013) (lf 3211543)) (node (lf 53328528744465) (lf 5704884293) (lf 15168209060) (lf 3277139)) (node (lf 468396903785332744) (lf 8781650092566125265038) (lf 1080995317645164718) (lf 139649252048936))))) (node (node (node (node (node (lf 155653) (lf 123157382692916) (lf 155653) (lf 155653)) (lf 101716705222823) (lf 62128917192783) (lf 62129856946257)) (node (lf 112711552868493) (lf 11216124826914795126800) (lf 999917878962176198) (lf 139105067180253)) (node (lf 47830433718279) (lf 136901614297241) (lf 9298167940976811344076) (lf 3244315)) (node (lf 1843361) (lf 117111747289221) (lf 60480119693410) (lf 3342685))) (node (node (node (lf 11074084997) (lf 1753174) (lf 11074084997) (lf 11074084997)) (lf 1532079) (lf 132505178579089) (lf 1153054011731607728)) (node (lf 2951695233922430500872) (lf 12550840499) (lf 1008925627905638552) (lf 69826371108926)) (node (lf 17593863929864) (lf 4228341787) (lf 140202833862871) (lf 3162407)) (node (lf 95119098552453) (lf 57179973910536) (lf 66527500754985) (lf 3211631))) (node (node (node (lf 13355835527) (lf 131955757547606) (lf 13355835527) (lf 13355835527)) (lf 15906349229) (lf 14430134419) (lf 2039929)) (node (lf 14161240211) (lf 101716973740197) (lf 16846151899) (lf 141304358969569)) (node (lf 14698373275) (lf 1423171021246464044) (lf 53332689952801) (lf 3326257)) (node (lf 56627600613383) (lf 14027432133) (lf 132507057627309) (lf 117657408552976))) (node (node (node (lf 2751668233) (lf 139654889193596) (lf 2751668233) (lf 2751668233)) (lf 16040468655) (lf 119311307415701) (lf 16980598971)) (node (lf 12147925139) (lf 30239925518358) (lf 123709890978005) (lf 3252619)) (node (lf 14966595727) (lf 1432213954964668462) (lf 8302034753247350751392) (lf 3293509)) (node (lf 127005338427527) (lf 495447641426616334) (lf 13503584176538181550126) (lf 139648178307096)))) (node (node (node (node (lf 1204357) (lf 138550545711156) (lf 1204357) (lf 1204357)) (lf 6789194545579406164104) (lf 5436448785) (lf 4169459615997977296944)) (node (lf 9731956871) (lf 97318390276241) (lf 122060220809414) (lf 1153060609606910172)) (node (lf 10256632912558071889926) (lf 136901614182553) (lf 53332690001999) (lf 3178785)) (node (lf 10805780625) (lf 127008023109831) (lf 131407143526599) (lf 3342687))) (node (node (node (lf 13221601413) (lf 2031736) (lf 13221601413) (lf 13221601413)) (lf 4094042157) (lf 1080987069898653840) (lf 1007667)) (node (lf 7674638247921714299016) (lf 12550824083) (lf 1794139) (lf 141304358887647)) (node (lf 972865490711117960) (lf 12685107379) (lf 17114603743) (lf 3309863)) (node (lf 11342749829) (lf 181425459019852) (lf 7584161833) (lf 3309935))) (node (node (node (lf 22541129293831) (lf 131956428636256) (lf 22541129293831) (lf 22541129293831)) (lf 3288719399) (lf 51132995624981) (lf 140754200232120)) (node (lf 46730922074131) (lf 846777897163571364) (lf 9224371956933029675162) (lf 141304224686305)) (node (lf 10403094669) (lf 16980091067) (lf 53332622835744) (lf 3309885)) (node (lf 56628540137479) (lf 14832738501) (lf 139104127393965) (lf 138548129792016))) (node (node (lf 92919001325703) (lf 12819226767) (lf 990909030104334484) (lf 1144052860663316666)) (node (lf 12147957909) (lf 105015777091751) (lf 14832853205) (lf 3326211)) (node (lf 104464343318670) (lf 17114325179) (lf 9445746396616225063072) (lf 3244363)) (node (lf 1035927981531652230) (lf 14027448463) (lf 140203907735759) (lf 116559507521576)))) (node (node (node (node (lf 1409359877) (lf 117659958689846) (lf 1409359877) (lf 1409359877)) (lf 828759099802173576) (lf 7583965201) (lf 132507192107217)) (node (lf 13892722831) (lf 1080961229026328744) (lf 136904298930391) (lf 1153060608667254972)) (node (lf 1253401) (lf 1116994424628641944) (lf 69825364418639) (lf 3293473)) (node (lf 1351717) (lf 117661570228358) (lf 130857387704486) (lf 3309923))) (node (node (node (lf 7231862348606289805445) (lf 123159530176596) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315365933) (lf 5704933395) (lf 67076786634802)) (node (lf 1543675923) (lf 29140480991253) (lf 6376087635) (lf 1153061709118554302)) (node (lf 7969822190145161560200) (lf 12819325083) (lf 140202699579599) (lf 3244331)) (node (lf 12148056197) (lf 14631420108) (lf 68727060930605) (lf 3219847))) (node (node (node (lf 2751537159) (lf 131956831289446) (lf 2751537159) (lf 2751537159)) (lf 3154436111) (lf 50583239802900) (lf 8523849851)) (node (lf 46732801155093) (lf 846777897163456660) (lf 68725718605909) (lf 1157564759124345056)) (node (lf 12684894357) (lf 16980091053) (lf 123709890961617) (lf 3244351)) (node (lf 100617059377319) (lf 15906480269) (lf 62129856897103) (lf 1245208))) (node (node (lf 92919001391241) (lf 1450033) (lf 6308946002) (lf 68726792364093)) (node (lf 117110136316053) (lf 101167352135846) (lf 15101305045) (lf 3227925)) (node (lf 122058542678158) (lf 17114325167) (lf 15906414757) (lf 3178833)) (node (lf 26940786663433) (lf 16040845519) (lf 140203773452463) (lf 131952670539816)))) (node (node (node (node (lf 2483200005) (lf 136351656640566) (lf 2483200005) (lf 2483200005)) (lf 483375) (lf 123709085573265) (lf 1153054011731837136)) (node (lf 927837190414786694) (lf 3557187603) (lf 123709622493337) (lf 69826438225983)) (node (lf 18143619751945) (lf 4094124083) (lf 123710025195735) (lf 3227941)) (node (lf 29140078338053) (lf 6979977284) (lf 66528037642343) (lf 3244397))) (node (node (node (lf 2617434119) (lf 138552693194836) (lf 2617434119) (lf 2617434119)) (lf 12684992677) (lf 14430150867) (lf 1859795)) (node (lf 3025491222364862709779) (lf 29140413874196) (lf 14832853203) (lf 141304359002361)) (node (lf 1269907) (lf 9224227824150620029082) (lf 9371954918371161194702) (lf 3178801)) (node (lf 25841275035655) (lf 7315529805) (lf 16175177933) (lf 98965710602256))) (node (node (node (lf 2751537157) (lf 138554572243056) (lf 2751537157) (lf 2751537157)) (lf 4058562945784431820814) (lf 119311307530389) (lf 8523833403)) (node (lf 10182981059645083369476) (lf 30239992635415) (lf 68725718556749) (lf 3187075)) (node (lf 990895282853200012) (lf 69823216672815) (lf 141302345441489) (lf 3350935)) (node (lf 127005875314855) (lf 7449747535) (lf 69826438291535) (lf 126454038577176))) (node (node (lf 9731940485) (lf 26941055115281) (lf 122610110882003) (lf 563017030879117372)) (node (lf 117110136283269) (lf 101717107974297) (lf 139103053717709) (lf 3227927)) (node (lf 158331889188880) (lf 5167947781) (lf 129757540286628) (lf 3178845)) (node (lf 468400752277372936) (lf 1712209) (lf 1144046262788145326) (lf 100067638165556))))) (node (node (node (node (node (lf 155655) (lf 126455917625396) (lf 155655) (lf 155655)) (lf 101716168335497) (lf 53331750412305) (lf 62129856946225)) (node (lf 11610988677) (lf 97318524493969) (lf 122060287959250) (lf 139105067180221)) (node (lf 47832447000599) (lf 101716973658265) (lf 1826911) (lf 3277083)) (node (lf 10805780625) (lf 13758931077) (lf 495453140528414758) (lf 3211615))) (node (node (node (lf 13221568645) (lf 1835104) (lf 13221568645) (lf 13221568645)) (lf 12483674284) (lf 132506252353681) (lf 1153054011597390000)) (node (lf 97316511015053) (lf 12148170899) (lf 1117012018962530456) (lf 141304358985967)) (node (lf 101715094446217) (lf 8254906427) (lf 15101321431) (lf 3211559)) (node (lf 11611218085) (lf 647245) (lf 7047274537) (lf 3244399))) (node (node (node (lf 13356032135) (lf 138552827412566) (lf 13356032135) (lf 13356032135)) (lf 15906218125) (lf 981902380739747986) (lf 141303956054201)) (node (lf 945853788618653843) (lf 101716973740181) (lf 14967070875) (lf 141304358904033)) (node (lf 10805797013) (lf 1423205656064114732) (lf 53332555735073) (lf 3178813)) (node (lf 30239724199943) (lf 14832771277) (lf 16980484301) (lf 123154966773776))) (node (node (lf 79790579942186610048679940) (lf 12819226791) (lf 990910679573217476) (lf 17114816731)) (node (lf 14295408787) (lf 34088551759894) (lf 139103322218715) (lf 3260675)) (node (lf 14966841505) (lf 11732696719070832541742) (lf 9445746397716005191840) (lf 3342661)) (node (lf 127005875298439) (lf 14027448519) (lf 140203907735783) (lf 98967321215016)))) (node (node (node (node (lf 1204359) (lf 139650057355316) (lf 1204359) (lf 1204359)) (lf 828759099802173604) (lf 62128917192781) (lf 508967238012370992)) (node (lf 96216999387271) (lf 132503030833321) (lf 123709622509781) (lf 1153060609606910140)) (node (lf 10256777027746147745798) (lf 833265998702641304) (lf 69825498701911) (lf 3211553)) (node (lf 15100813465) (lf 118211393151111) (lf 127008828350631) (lf 3162467))) (node (node (node (lf 11074183301) (lf 2064508) (lf 11074183301) (lf 11074183301)) (lf 7315267629) (lf 1728595) (lf 811091)) (node (lf 7674638256168252850316) (lf 837769598330101906) (lf 6376104027) (lf 141304358887615)) (node (lf 972878685320454292) (lf 12685107355) (lf 140202699612375) (lf 3326247)) (node (lf 99517413499013) (lf 1695949) (lf 8121032745) (lf 3342703))) (node (node (node (lf 1140924423) (lf 136354475212896) (lf 1140924423) (lf 1140924423)) (lf 4228259887) (lf 46734814781461) (lf 16711876792)) (node (lf 46732801122323) (lf 846777897163571348) (lf 1810525) (lf 141303956250849)) (node (lf 12684845205) (lf 12685058221) (lf 53332488618016) (lf 3326269)) (node (lf 10846928735012546469894) (lf 15906480325) (lf 1135039063399170220) (lf 139647641436176))) (node (node (lf 84122371432581) (lf 16040583343) (lf 990910679573102740) (lf 2072701)) (node (lf 14295441557) (lf 105015642841255) (lf 16980353243) (lf 3350935)) (node (lf 122056529363086) (lf 12819292335) (lf 1859683) (lf 3260747)) (node (lf 1384489) (lf 14966972615) (lf 140203907735727) (lf 117659019165736)))) (node (node (node (node (lf 2483101701) (lf 123157516910646) (lf 2483101701) (lf 2483101701)) (lf 828759099802157192) (lf 62128917192721) (lf 132507192107185)) (node (lf 11745222791) (lf 1466419) (lf 123709622509721) (lf 2089087)) (node (lf 18143619768341) (lf 1116994424494424216) (lf 12913153249393756520526) (lf 3326241)) (node (lf 29140078370853) (lf 126457663250566) (lf 127008761233574) (lf 3342691))) (node (node (node (lf 1105927) (lf 126458065109076) (lf 1105927) (lf 1105927)) (lf 11879686309) (lf 6107619411) (lf 2056419)) (node (lf 3422724115) (lf 33538661720085) (lf 8255168603) (lf 1153061709118423230)) (node (lf 155035032051730) (lf 16845889723) (lf 14967038159) (lf 3260715)) (node (lf 810742502202318980) (lf 1679437) (lf 1639371844329504812) (lf 3342715))) (node (node (node (lf 1140924421) (lf 138553901154406) (lf 1140924421) (lf 1140924421)) (lf 7449468967) (lf 46734747664404) (lf 8389615707)) (node (lf 46732801122309) (lf 1499191) (lf 53332555767885) (lf 1157564758855909600)) (node (lf 846764701211852940) (lf 1135011022429913260) (lf 141302345474265) (lf 3277119)) (node (lf 96218610196615) (lf 8707854109071898083468) (lf 62129856897071) (lf 116558433779736))) (node (node (lf 756688309476966532) (lf 26941189333009) (lf 51682885648406) (lf 68727664902236)) (node (lf 12147925125) (lf 104465954168998) (lf 139103322218701) (lf 3277077)) (node (lf 122058542629006) (lf 1144019321196298414) (lf 15839543492) (lf 3211601)) (node (lf 26940786647049) (lf 14966972559) (lf 131407143362735) (lf 136350717116456)))) (node (node (node (node (lf 4630683653) (lf 138550679928886) (lf 4630683653) (lf 4630683653)) (lf 163831125229612) (lf 132505178595473) (lf 1153054011731837104)) (node (lf 1187857) (lf 3959873587) (lf 136903762026649) (lf 69827176546398)) (node (lf 17593863946260) (lf 4094124059) (lf 140202833862875) (lf 3260709)) (node (lf 1315075283132653572) (lf 5369266184) (lf 7584161895) (lf 3309933))) (node (node (node (lf 11208302727) (lf 139652204838996) (lf 11208302727) (lf 11208302727)) (lf 11611185293) (lf 14698586323) (lf 1859763)) (node (lf 12013707411) (lf 270245118056103956) (lf 16846135515) (lf 141304359002353)) (node (lf 1532059) (lf 1548349) (lf 1843297) (lf 3244337)) (node (lf 56628003282983) (lf 6241755205) (lf 16175177901) (lf 100065222246416))) (node (node (node (lf 22541666230281) (lf 139654083887216) (lf 22541666230281) (lf 22541666230281)) (lf 11879702695) (lf 121510330785989) (lf 13946306041455445753914)) (node (lf 10268876947) (lf 34638307581975) (lf 12839366271999406669900) (lf 3195139)) (node (lf 990895282450497676) (lf 1432179320012849198) (lf 123709622460577) (lf 3178821)) (node (lf 127004935774343) (lf 7449862223) (lf 69826438291503) (lf 131951596797976))) (node (node (lf 95117487743109) (lf 62125695672361) (lf 119311441748167) (lf 68726725247036)) (node (lf 30238247673875) (lf 136901614297269) (lf 14832804045) (lf 3277079)) (node (lf 158336117121040) (lf 5704818693) (lf 15839297700) (lf 3244381)) (node (lf 468400752277356552) (lf 6510223439) (lf 1144045712428351662) (lf 1474612))))) (node (node (node (node (node (lf 141838207991812) (lf 131953475846196) (lf 141838207991812) (lf 141838207991812)) (lf 101716705222821) (lf 6510223437) (lf 508967238281003088)) (node (lf 13758734477) (lf 132503030849705) (lf 118761685926086) (lf 141304224653533)) (node (lf 47832446984211) (lf 136901614280873) (lf 53332690034775) (lf 3293467)) (node (lf 15100813465) (lf 14295801989) (lf 57181517660198) (lf 3293535))) (node (node (node (lf 10000375941) (lf 1884262) (lf 10000375941) (lf 10000375941)) (lf 1417261) (lf 1080987069898670284) (lf 1007715)) (node (lf 6493974569610265067656) (lf 12550856883) (lf 1117015867454570648) (lf 141304358985951)) (node (lf 119309428072601) (lf 4501284810151336230938) (lf 140202833862863) (lf 3227943)) (node (lf 99517145063557) (lf 745549) (lf 8121098345) (lf 3260783))) (node (node (node (lf 891803995215036551) (lf 139652339056726) (lf 891803995215036551) (lf 891803995215036551)) (lf 8707709976289488437388) (lf 1744981) (lf 17181909208)) (node (lf 1220629) (lf 103916265447589) (lf 14698569883) (lf 141304224751857)) (node (lf 12684894363) (lf 12685107381) (lf 53332622934096) (lf 3244349)) (node (lf 56628540203047) (lf 15906513101) (lf 16980484269) (lf 126453501706256))) (node (node (lf 84122371432583) (lf 11745419407) (lf 990910679573217428) (lf 17114816699)) (node (lf 117110136283283) (lf 105015777091763) (lf 15101305051) (lf 3293443)) (node (lf 12819062927) (lf 12819325111) (lf 9445746397716005126304) (lf 3162443)) (node (lf 819750800968704134) (lf 14966989007) (lf 132507192058063) (lf 100066832859176)))) (node (node (node (node (lf 9798992004) (lf 1490998) (lf 9798992004) (lf 9798992004)) (lf 792726454291169416) (lf 7584096337) (lf 508966138500743216)) (node (lf 113809185431687) (lf 132503030833297) (lf 136903762043093) (lf 1153060609606779068)) (node (lf 10256777044238889312262) (lf 1116994424628740264) (lf 69825498701903) (lf 3244321)) (node (lf 15100813457) (lf 127007486173319) (lf 131407143297191) (lf 3195235))) (node (node (node (lf 13221666949) (lf 2080894) (lf 13221666949) (lf 13221666949)) (lf 4094009381) (lf 5839167571) (lf 811059)) (node (lf 7674638256168252850312) (lf 1482805) (lf 6241869907) (lf 140204578824383)) (node (lf 972878684850651272) (lf 16845873339) (lf 14967070935) (lf 3162411)) (node (lf 12148121765) (lf 1794253) (lf 1941613) (lf 3252619))) (node (node (node (lf 22541666164743) (lf 138553498501216) (lf 22541666164743) (lf 22541666164743)) (lf 7449485359) (lf 51132995510293) (lf 140754200232120)) (node (lf 29138736029701) (lf 828761849185206420) (lf 53332555817045) (lf 1157564759124410608)) (node (lf 12684845197) (lf 139100905971885) (lf 123710025212121) (lf 3162431)) (node (lf 10847144907794660253702) (lf 13758931085) (lf 1957999) (lf 98966247473176))) (node (node (lf 92918464454789) (lf 16040452239) (lf 1761367) (lf 68727732019261)) (node (lf 99516071190661) (lf 855785096552530086) (lf 123709890928845) (lf 3211529)) (node (lf 122058542678170) (lf 140200551833775) (lf 23757373539) (lf 3293515)) (node (lf 26940786663461) (lf 16040714439) (lf 132507191861423) (lf 123156577386536)))) (node (node (node (node (lf 4630585349) (lf 126456051843126) (lf 4630585349) (lf 4630585349)) (lf 385069) (lf 101553901350691461298487312) (lf 141303419347153)) (node (lf 13892706439) (lf 3691421747) (lf 136903762043033) (lf 69827243663455)) (node (lf 13745439023113) (lf 1531963) (lf 12913288357932669026382) (lf 3178789)) (node (lf 24741763391493) (lf 126458200121478) (lf 130857387475110) (lf 3178861))) (node (node (node (lf 1543577607) (lf 131955623329876) (lf 1543577607) (lf 1543577607)) (lf 12685025453) (lf 5839151123) (lf 2056403)) (node (lf 5570207763) (lf 32988906012708) (lf 4501428942933745877018) (lf 1153061708313116862)) (node (lf 155037179535378) (lf 12550824091) (lf 17114587351) (lf 3309867)) (node (lf 1368103) (lf 5436448837) (lf 1639378441399271468) (lf 83572547584016))) (node (node (node (lf 22541666164741) (lf 139653412798566) (lf 22541666164741) (lf 22541666164741)) (lf 4228243471) (lf 50583239688212) (lf 8389615675)) (node (lf 10182836929063844724740) (lf 34638307680295) (lf 68725987057749) (lf 1157563659344281824)) (node (lf 990879889287708812) (lf 1564735) (lf 123709890961569) (lf 3309887)) (node (lf 127005338443943) (lf 1695823) (lf 69826572574799) (lf 117657945423896))) (node (node (lf 756688309946753158) (lf 62125695688745) (lf 5839142934) (lf 68727664902204)) (node (lf 14295408773) (lf 104465887019174) (lf 15101305037) (lf 3326229)) (node (lf 1318945) (lf 1613893) (lf 15839543460) (lf 3162451)) (node (lf 468400752277372964) (lf 16040714383) (lf 140203773255855) (lf 138549740404776)))) (node (node (node (node (lf 4630814725) (lf 139650191573046) (lf 4630814725) (lf 4630814725)) (lf 1433773) (lf 132506252353741) (lf 1085498367919390896)) (node (lf 26940249612297) (lf 3691405331) (lf 136904298930329) (lf 69827176546366)) (node (lf 13745371906056) (lf 8254890043) (lf 15101321435) (lf 3309861)) (node (lf 1315079681447600132) (lf 6979878920) (lf 62129454243881) (lf 3342701))) (node (node (node (lf 13355786375) (lf 123159664394326) (lf 13355786375) (lf 13355786375)) (lf 15906218149) (lf 14295916691) (lf 1728691)) (node (lf 14161191059) (lf 32988905898004) (lf 14832853147) (lf 141304359002337)) (node (lf 1794203) (lf 68723570860085) (lf 53332690051153) (lf 3260721)) (node (lf 30239321546759) (lf 7315497029) (lf 139104396091597) (lf 1179664))) (node (node (node (lf 1677860873) (lf 138555109113976) (lf 1677860873) (lf 1677860873)) (lf 12819243183) (lf 117112149942421) (lf 17114833147)) (node (lf 99516071190675) (lf 34088551858214) (lf 12839492374438441861196) (lf 3219847)) (node (lf 990895282853150860) (lf 1432213954964701238) (lf 141302345441441) (lf 3195205)) (node (lf 100617059360903) (lf 6375989263) (lf 13503521126143398363182) (lf 136349643374616))) (node (node (lf 11611021453) (lf 62125695639569) (lf 122610110881991) (lf 141304224768237)) (node (lf 47830433718291) (lf 101717107875993) (lf 16980353237) (lf 3293463)) (node (lf 1319065) (lf 1459212463857246212) (lf 1892455) (lf 3277149)) (node (lf 97318121824421) (lf 7583965263) (lf 1974385) (lf 116560312827956))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xcf4432c4ff0d21 0x21a6036800e90cf 0xd34169486b80ce 0xbc20d6c0f5035a) (w 0x69c169486d8542 0x194c350486f81ea 0x21ce217847490e3 0x21d611d823d02a9)) (q (w 0x21de33a862908a1 0xae243cc6290d41 0x21f614b887b81a6 0xb8a43fc5330905) (w 0x572440c5870c5e 0xb7a441c3cf0796 0x67410e835b0372 0x1b6c37187170e66))) (q (q (w 0x221600386d90dc2 0x164a443c26f0135 0x41408e48898c7a 0x22362e8869e9117) (w 0x1a2a447c6370d61 0x224e33088918b72 0xeca44ac05f0241 0x11d244bc5290a3e)) (q (w 0x39400748998c62 0x1194233802f1137 0x227e31b8466913b 0x1a2a450c29705c1) (w 0x10bc22948a38cbe 0x37c077800e914b 0x99417581ea914f 0x1ca63d487289153)))) (q (q (q (w 0x20ac455c30b0fd1 0x22be35d88a2915b 0x20b4458c6c91049 0x22d60c381309167) (w 0x119a45bc3050fd1 0x1aec41648b981e6 0x228a45ec82f1177 0x20bc45fc8290b72)) (q (w 0x1ecc3b448c1905a 0x231632f868e9187 0x4aa463c42f08e5 0xdcc11248c9830e) (w 0x233635d86469197 0x2092467c59b0c19 0x234e09888d1830e 0xbd246ac8bd1055))) (q (q (w 0xdc417848d786e2 0x1fa417f880e91b3 0x1f4a46ec7d311b7 0x149424248df915a) (w 0x238e314869c91c3 0x22dc3e948e588e6 0x23a632f868c91cf 0x42a475c6bf1189)) (q (w 0x1be408648ed8df2 0x95c12982de91df 0x95e0bf816c84a7 0xaea478c08702b5) (w 0x16bc34848f3852e 0x16e434948f5899a 0x1ba637486fe91ef 0x1dba37fc8b70ff9))))) (q (q (q (q (w 0x8741d587370f12 0x23ee2f6822491f3 0x239247ec2a50599 0x1bb439c43e187c2) (w 0x10ec2334739843a 0x24060ec82f491ff 0x1212481c3510d1d 0x5fc09549058a6e)) (q (w 0x1bee3d786fa920f 0xeca484c4ff08cd 0x2436275890b89fa 0x892380c6ed0e01) (w 0x10bc22a490f846a 0x244e09d800e9223 0x89248ac3510599 0x1aec324436986d2))) (q (q (w 0x24661838648922f 0x1a8248dc5250911 0x16e430d491d8cb2 0x248631f82f2923f) (w 0x1582491c6610995 0x16e430e492589ea 0x24a627683b2924f 0x872495c63108a9)) (q (w 0x174435147378e6e 0x24be27c8902925b 0x24c625c83cb0765 0x24ce2e0828d0c49) (w 0x227248ac2a11229 0x3840074935921a 0x16bc2bb493781e2 0x24ee26686789273)))) (q (q (q (w 0x24dc234893108cd 0x130c353866a9263 0x24c424246a78446 0x1ae249ec43b1263) (w 0x24fe29b89050c6e 0x15d24a0c6530cf1 0x109c4a1c3c3078e 0xfec2dd861e928b)) (q (w 0xecc1c08464928f 0x252e06e800e9293 0xf342e6494d81d2 0x1316262853a929f) (w 0x25460b9816b07da 0xae24a9c6690c81 0x230c3d149558c62 0x11ca4abc5df0756))) (q (q (w 0x13342a349598a1a 0xe4c21d893492b7 0xddc1cd4935808a 0x257e1ab82de92bb) (w 0xb7a4b0c18102e5 0x197c3584963852e 0x259e0bb854a92cb 0x1b823dbc0610f6d)) (q (w 0x1c39989698f5e 0x1b6c3ae837e92d7 0x17324b6c3ab0ece 0x25be2ba8579047e) (w 0x173411c823f0429 0x25ce335864092e3 0x25d61a4834f0449 0xeac00389690ed5)))))) (q (q (q (q (q (w 0x1b7436f88ec92d3 0xcd433546df800e 0x23b6154864105e2 0x5d24bbc3390cd5) (w 0x6dc17149798276 0x25f61c3896e92f7 0xb3a4bfc297056d 0x10bc4ac49818542)) (q (w 0x261611c85769307 0x132a4c3c13f0995 0x15da4c4c13f09da 0x198c320498b8b8a) (w 0x3c112898d8556 0x15d42bb8385034a 0xd4c112498f8b8a 0x140449449918696))) (q (q (w 0x5b419983749253 0x1bb4375437582e6 0x1bb615280c48dd7 0x15e411c8619129d) (w 0xc1c0d48577042a 0x265606384569327 0x19d249cc9390ce9 0x266632089978ca2)) (q (w 0x8924cdc5af0ce9 0xb3c16683670476 0x3a4cec2a110da 0xa9c320499f81c6) (w 0xb0c174830c9343 0x23f607188fc9347 0x19d24d2c2a70449 0x103c2a349a78ca6)))) (q (q (q (w 0x26ae0c985789353 0x8924d6c6610c81 0x198433183b30b96 0x24a44c886930d1e) (w 0x26c62518646935f 0xb7a4d9c3770af1 0x17141d949b58c56 0x26e60c982ba936f)) (q (w 0xe4a4ddc40f0a95 0x11fc32349bd87da 0x270602289bd137f 0x270e323847f0945) (w 0x24e24e2c40f0a99 0x41417249c789ae 0x79c10089c69393 0x1adc32882650c92))) (q (q (w 0x163c02289c10d62 0x270c35b49c18b1a 0x270e223853d05d6 0x271e31182390c35) (w 0x163c4e089c30c91 0x26fe4df86b69383 0x20844e1c48f0c8d 0x203a4e6c8231397)) (q (w 0x1adc1ab82eb1392 0x1140db839307da 0x163c32489cd08de 0x97410181e69393) (w 0x26f64de86b6939b 0x27063e989c11391 0xe824e4c6670449 0x18c4e7c5ab081e))))) (q (q (q (q (w 0x274e0bb895093a3 0xb8a4eac10508f1 0x276608289d7852e 0x20a24edc50d13a9) (w 0x27761c983e50c46 0x27744efc9d10fd1 0x1140f3825d13bb 0x274e29e89d293c3)) (q (w 0x11cc21689770c81 0xe4c1d883ed02ea 0xba41c983f10cda 0x11428689e105d6) (w 0x25de2c788230b1a 0x20ba4f1c5ab03f5 0x2754407497792ee 0x20324f3c50d13cb))) (q (q (w 0x27664f3881f13b2 0x208c4bb81db060e 0x27043e989cb036e 0x272e20a854a92ef) (w 0x24e24bbc9770c91 0x20bc26b858d0ca6 0x1a4f4c6490402 0x24e2370c6e30dc2)) (q (w 0x270441746e38326 0x27b6318845293d7 0x34c26b89ef8576 0x163437189770fa6) (w 0x27ac329897709ae 0x27ae0bc854c8dc7 0x3c33584c90189 0xb0c16481b30c82)))) (q (q (q (w 0x79c18684c98446 0x115a4f8c6490cda 0x88433549f386ee 0x19040da83af13eb) (w 0xc417482fd0712 0x16bc2bb857513e2 0x27c633686530cea 0x15e42d7837710ed)) (q (w 0x79c26489f78aee 0x19b44f8880d05fa 0x5ba264c4d7088e 0x11f426449f1827a) (w 0x163429e86470946 0x25dc4f486e3088e 0x132632480451382 0x6d2371c44112a5))) (q (q (w 0xefc33a49538062 0x1b6c3cb85b492ef 0x267a4e0c3ab0ece 0x269417849e9805a) (w 0x15d24fdc1e113f3 0xebc47649fd9336 0x15dc018800f0712 0xa8416548ed8aea)) (q (w 0xa9c19a864093ff 0x28060f0822513f6 0x21bc501c2a5001d 0x75c112486f859a) (w 0x193423e88ec940b 0x281e1ab869e91db 0x27f2504c0d311e5 0x115a4fec4d70ca6))))))) (q (q (q (q (q (q (w 0x135c3fe8a0b81a6 0x8724fec9fd06ee 0x16344fe496b92d6 0x283603183a093fb) (w 0x280a4fec9fd0fa5 0x27fa501c2cd0366 0xf341c44a0f835e 0x15e4509c0251423)) (q (w 0x28560d489930aee 0x88c0f382fd11d9 0xa941d786410cd6 0xc400783890886) (w 0x23b602285750aee 0x266a50bc2fd1301 0x23b250cc65309ae 0x27f450c85770352))) (q (q (w 0x19b4223858d0d2a 0x27ae20789ea93fb 0x97405588290f7e 0x199c360822504ce) (w 0xf0c1e7864111da 0xe2403a8443054a 0xc40d481af001e 0x1d602285750aee)) (q (w 0x3c22182a51331 0x23b62d780450366 0x20ba4ccc4110a99 0x79c10f85cd0d82) (w 0xf341c4802f142e 0x1d450a88ed0af2 0x27ba03ac66d008a 0x64c4d948ed81a6)))) (q (q (q (w 0x1ff406988ed08ae 0xa5c15c49b389ae 0x27f403a89b293df 0x135c22387d30b1a) (w 0x1ccc10e40758992 0x26ce31782de8e67 0x27f622986290ce9 0x48a50ac063073d)) (q (w 0x1dac1d54a1782ee 0xd341a382248ed7 0x286e31486789433 0x99435c4a1d88a2) (w 0x216a50fc1e70c72 0x2172510c6bb0d82 0x288651088630d8e 0x288e481863905a1))) (q (q (w 0x28963328531130d 0x894513c5c90aed 0x199433382010766 0x99417586b103ce) (w 0x191c32489bf08fe 0x110c4c64a29808a 0x6ac0d2800f044a 0x28ae0188388931b)) (q (w 0x1a4c163823b0369 0x15d401883890796 0x268e10089a2945b 0x28b610084471459) (w 0xecc33089a30c81 0x11f43248a2d0b8a 0x268e1c5858d0c8e 0x1fa4516c9d11051))))) (q (q (q (q (w 0x28c649582ba945f 0x268c519c6c7145d 0x1144c649a38fa6 0x26364d181d70b1a) (w 0x20a24d1c0d30575 0x3041564a358d8e 0x28de03f82468183 0x132c32083370449)) (q (w 0xecc343867f0b8e 0xeca343c98f0aee 0x28e6220898f9316 0xe2c2c680450d0e) (w 0x14bc1d9468783ae 0xe2c2c686871316 0xe2c0eb89af131a 0x28ee03d815e8d0f))) (q (q (w 0x1f4a51ec2fd13fd 0x1ee24efc68713be 0x1ee6091806300be 0x21b24c7c661131d) (w 0x171c2bb4a3f85fa 0x290e1bb84549483 0x263e174898f0c81 0x16344c78a411401)) (q (w 0xe2c2c68a390716 0x28e651a8648931f 0x163c32289271051 0x28e402281e704ba) (w 0x263434389df131e 0x249e31586a08d0f 0x277c3438a350c8d 0x263626a84508d0f)))) (q (q (q (w 0x1b6636d86d9000d 0x1d603a86871059 0xb32343c10508ed 0xbf450c8a3d13d2) (w 0x34c45246db8542 0x1a1a4efc4d7131f 0x14142a449e9885e 0x28e626b8548946b)) (q (w 0x1ff251ec1e10db5 0x203a36dc1e10db6 0x291e2178a458d0e 0x208c4ef80450db6) (w 0x1b6e41687d300ea 0x22f2524c1010241 0x1d4411866d1306 0x1d441ae46db8db6))) (q (q (w 0x293609f83b29497 0xb92527c65f0d65 0x1b6c4d84a5186ae 0x1d629e844700ea) (w 0x784410848f13c1 0x1d43e9858f03ae 0x33c09146db8c8e 0x11bc4ee87d293c3)) (q (w 0x29024eec58f008a 0xf9448f8293046a 0x1634022846f0726 0x247e4ee858f0db6) (w 0x277631183e50725 0xe4c1f6896513b1 0x247c0ed830708de 0x1f4c2c78045036e)))))) (q (q (q (q (q (w 0xe2c4d7491f8c92 0x191c36d853d0946 0x1b6c24788228db7 0x208236dc647123e) (w 0x1434411407580ea 0x31c2668466923f 0x294e27483b293b3 0x295623484670796)) (q (w 0x121252bc4fb14a5 0x296e2478a598876 0x268248fc505123e 0x1b6a52ec2250cfe) (w 0x28ce0ed87d31466 0x13fc44e843b1045 0x1d448f89e5008a 0x208a44ec7d31466))) (q (q (w 0x2274247880f13b6 0x227603a87d31466 0x22f248fc48f1269 0x1b6e36d866d113a) (w 0xb8a44ec1b3001d 0x24d608284770c62 0x5d24f2c3870af1 0xc40074a33828e)) (q (w 0x298613f81fa94bf 0x1ae251ec0451479 0xe2c48f4a6386e2 0x299e022839294cb) (w 0x29a616f835712a1 0x2b2535c13b02b1 0x18ac33c4a6d80fe 0x247c5334a6f8572)))) (q (q (q (w 0x1f4c0db8934923f 0x299c532882294cf 0x2b2533c80f00ea 0x3c0428a71851e) (w 0x5b41b3813b044a 0x1efc0c0896114e7 0xf941f6854b0822 0x784022839307e2)) (q (w 0x14f436d86d314ce 0x2586411882f0a1a 0x274a53ac4110a95 0x1efc0bb804514e6) (w 0xfc41f283ed02f2 0x14f43698961123e 0x78403a86db0fa6 0x1b04517491f94ce))) (q (q (w 0x299c0ed87d3123e 0x11b203ac07514ca 0x1aa4335491f870e 0x18dc50082f10442) (w 0xaa432046a98c72 0x4ec0624961887e 0x274e21f82a901ca 0x1fa2517c36b0d71)) (q (w 0x299e4078a6583b6 0x1b6c03a84c91059 0x13264e1839280eb 0x193436dc3090ff9) (w 0x1d453bc49d14e7 0x2bc040842694f3 0x29f60c58a7b814e 0x208a53fc6db00e9))))) (q (q (q (q (w 0x208445e8a819306 0x1d432684971507 0x192253cca7914fe 0x1d453c8a858db6) (w 0x2a1e061844494f3 0xc0c544c4970c99 0x2882546c0751517 0x28861cd85ab1306)) (q (w 0x6d400584451401 0x25bc2ba85790b7a 0xabc2c68a2106ee 0x211403a830314f2) (w 0x7e2500c1db0fee 0x1b40da4a219356 0x15e430c85bd015e 0x1b405446198aea))) (q (q (w 0x18641c4802b151f 0x103c3e5885b0316 0xeb41578a010822 0xe4c1f883e50762) (w 0x76c2c68a8d008a 0x297230cca7900ea 0x2c2bb8a41088a 0x1902500c3890062)) (q (w 0xa9c0058a5d888a 0x19fc2e38225036a 0x280650085750af2 0xeb40f082af0c32) (w 0x2a3402283930762 0x186653c81db0b1a 0xec430c8a011075 0x1145468393075a)))) (q (q (q (w 0x29e40ed81e1055e 0x1d418186490b1a 0x280624e864c8c33 0x186603a83030c32) (w 0x262c546c9530ae9 0xe242bc4a918b8a 0x1904156800b036a 0x2a4e54883b30cc2)) (q (w 0x2a4454984410765 0x79c10f8223127a 0x125c1c5864d0616 0xabc03a858d008a) (w 0x188a49ec61914f2 0x10fc4844a938d8e 0x614057812510d6 0x2982435c3f107ca))) (q (q (w 0x280443587bf00c2 0x20a42d58a83093a 0x79c12e8393036e 0x5ca435c04503da) (w 0x21ac3248647024e 0x79c12e82651526 0xfc41f283ed03da 0x2082435c0450726)) (q (w 0x28044118a619306 0x163c321886b115a 0x21ae49e861900ea 0x5fc40f829714d1) (w 0x29e403a853d036e 0xe4c1f886bb0c32 0x25944174619808a 0xe4c1f6886b0c32)))))))) (q (q (q (q (q (q (q (w 0x18662c78045127a 0x20b2435c13f02b1 0x4ec0b546198c32 0x29a602483a0927b) (w 0x254409d82ed14b9 0x1aa6354817f04ae 0x19ac52eca870c81 0x25440b683330182)) (q (w 0x29e60bf81728667 0x5fc1994a8384ca 0x2a1e1858a008667 0xce619c83370c81) (w 0x2a4e2d983410ced 0x30424086a70c81 0x1206111816b02e6 0xabc29e858d12a2))) (q (q (w 0x79c0bf826504ce 0x1d402283030616 0xcca54ac6190cda 0x14f4199c2af0cda) (w 0x14f42c686a8952f 0x12409446a98cda 0xfc43548a969533 0x125c1c983b107da)) (q (w 0x11454a8a010c9a 0x1aa630c80750b1a 0x230e1d588c30f09 0x1ec54745198a32) (w 0x2a561968354951f 0x3a517c667145d 0x4a409d8a9780e2 0xdc40f3830b02da)))) (q (q (q (w 0x5cc022894d04ca 0x1141c983ed07e2 0x99c04d4a9b82ee 0x3c09d816c953b) (w 0xf941f88a8f153f 0x2a6c3544aa187da 0x6145504a9b80ea 0x2a8603a80450726)) (q (w 0x1532551c4d71389 0x2a8c30c4aa5882a 0x2a9c4cc87c8954f 0x2a6c550861909ae) (w 0x15324ccc6a90d82 0xfb453c4a9b89ae 0x79c13382650726 0x208450083030616))) (q (q (w 0x26664cc8075008a 0xc2c0f38265127d 0x11424b864d0606 0x1d42c786a91332) (w 0x24fe184864c8d53 0x99c132817f0901 0x114181830b03ce 0x125c49f864d0cda)) (q (w 0x120630c80750b1a 0x1ff24ccc6a914fd 0x256441746a98d52 0x2a864118a7f885e) (w 0x6cc1674aa78902 0x28bc54182249553 0x8541528a969507 0x8ec11b81e7059e))))) (q (q (q (q (w 0x2a0e4538a83043e 0x2a0c4378a1f0599 0x26642c78aa7147a 0xe4c1f883ed114e) (w 0x11424080750d52 0x1d44cc8a011042 0x79c18586488903 0x1aa62408075008a)) (q (w 0x1d4453c3030c91 0x127432349998902 0x28f65158576943f 0xe4c1d685cd12de) (w 0x11bc4ee846f0cda 0x191a4eeca1f008a 0x287c4ee8831092e 0x26f64df89bc93bb))) (q (q (w 0x277432384971501 0x2664354821f04ba 0x16342c780750902 0xccc40649bf8c32) (w 0xec41f686490612 0x26fc32384970726 0x99c1328a1f137a 0x186424089990d52)) (q (w 0x1634022853d00ea 0x127c32340758b1e 0x79a240c8510667 0x99432483030616) (w 0x12060228481137a 0x1f6440a8935107d 0x208c52388208c33 0x191c30c84990fa6)))) (q (q (q (w 0x28a230cc075036e 0x163c2c686190716 0x163417589bc8b1b 0x1636324858f008a) (w 0x20ba30cc193057d 0x1d42c784810b1a 0x5bc1f88a4c8903 0x278a2c6c89702e6)) (q (w 0xf342bb46a980c6 0x25bc4a985769333 0x127c49f49bd8b9a 0x27761f28562937f) (w 0x20bc36180751049 0x10ec23444818902 0x28a618182f093c7 0x128a526c48f0c99))) (q (q (w 0x18b42c14a838716 0xb2a555c477154f 0x8e43468639046a 0x2abe20983a0955b) (w 0x1a72558c091015d 0x1b343244ab38ba2 0x2ade2b88594956b 0x89255cc07f02bd)) (q (w 0x14842414abb8be6 0x2afe2218486957b 0x1d7a560c52b0d69 0x114179475f8f66) (w 0x2b161f785fa9587 0x23e2563c23d02bd 0x161a564c5db0bba 0x15c42c94acb8c5a)))))) (q (q (q (q (q (w 0x2b3e0e08588959b 0x1a72568c6270b05 0x10642b44ad38ca6 0x2b5e292856895ab) (w 0x2b6620c85210ad1 0x8609880210259 0xb4a56dc4cd08d9 0x127c3264add81d6)) (q (w 0x2b8620983a295bf 0x2441384ae380c2 0x2b9e0f082ee95cb 0xcea574cacb08ed) (w 0x123452c4aeb827a 0x2bbe09e815895db 0x1a32578c5af0af5 0x174441a4af38b72))) (q (q (w 0x97c4874af5906e 0x2bde01f8594921f 0x2b4a57cc0f308d1 0x942bc4afb8ba2) (w 0x2bfe31a86b295fb 0xe8a580c63d0595 0x18f41674b0386ee 0x2be621d8af8960b)) (q (w 0x1222375c6eb000d 0x1841d14b078a46 0x2c2e04881729613 0xda2586c08b015d) (w 0x9a4177436986de 0x21b413282f2961f 0x148c2424b118542 0x2c561ab82f49627)))) (q (q (q (w 0x17443044b17836e 0x2c6e0c887be9633 0x5ca58ec32f0c81 0x2c7e1b682f504ce) (w 0x57a590c4250161 0x8d41494b238052 0x2676588899c964b 0x1622593c09307f1)) (q (w 0x1040534b298ba2 0x13c42334b2b807a 0x2cbe2b88590965b 0x2cc63df827f1051) (w 0x2722599c6530d3d 0x2cd635b86b50bda 0x2cd259bc2a111b1 0x2ce62f28a2f1196))) (q (q (w 0x1a2c59dc6350af5 0x8941b586b4967b 0xfdc4434b3f9392 0x2a760208a9c910f) (w 0x2cda060c3370181 0x124457c433785f6 0x2a3e0c58a8e95f3 0x1632556c34f1559)) (q (w 0x144c1f0458d8306 0x2d062ce8b2887c3 0x1a5a1c0091299 0x1b7400346e78dce) (w 0x1e37280068dbb 0x872372c72f0439 0x1cd410e472f8e62 0x1cc63b383aa843b))))) (q (q (q (q (w 0xeaa39ac7690755 0x1dbc1d547678eda 0xeae3b883aa8ed3 0x10e23b6c7790871) (w 0x1e442b744398eee 0x1dc63ca856e8edf 0x15ba3bbc78f0add 0x1e342b747798f26)) (q (w 0x19763da865c8adf 0x1c8a3a7c7b10e9d 0x1ec43d047238f62 0x1b963d886e48f1b) (w 0x10e2398c7b10e61 0x1ec42b744398f62 0x1c663d987188adf 0x1b723c7c7b30f31))) (q (q (w 0x1ecc39746dd8f66 0x1cd63d987348e5f 0x1bca3bbc7b30eed 0x1ebc38d46f38f5e) (w 0x1c9e3d787268e37 0x1dba3b0c7af0ec1 0x1ea438e476f8f5e 0x1e463d487a68e3b)) (q (w 0x1a39fc7a90e7d 0x1ea410e40078f52 0x1d9e3d48766843b 0x1c4a383c7890e0d) (w 0x1e243b147138f12 0x1e063c487808ec7 0x1b9a3c3c7890f0d 0x1e243b446e78f12)))) (q (q (q (w 0x1d663ad87588ed3 0x1c22390c75b0e41 0x1d6c39647098eb6 0x1bde3ad86f68e5b) (w 0x1c523a6c75b0e99 0x1d6c3a147158eb6 0x1d6e4fd82f48e87 0xaea3c4c5ab15c5)) (q (w 0x2bc433e47938c5e 0x11b423484cd0c76 0xa6c14c896a8f2b 0xafc15c81990f33) (w 0x1e9e0ed85948f43 0x186e2dd841f0c35 0x1ea628e85270765 0xbc23d7c2430d1d))) (q (q (w 0x179430e47b186d2 0x201c2e888048f67 0x27ee0d382ce8f6b 0x149c571c4190ac1) (w 0x2d1e21f800e968b 0x1740fe4b499172 0xddc2354b4b84fe 0x2d3e2e7869e969b)) (q (w 0x2d4612f826b014d 0x25a25a9c02d0595 0xe8a5aac4330862 0x24ac15c4b57881e) (w 0x6f40e1896a9257 0x2d6e32f86b496b3 0x2d760c981b703ed 0x24725afc0fd0dc1))))))) (q (q (q (q (q (q (w 0x10341d5491d8a12 0x18dc2434b618806 0x153447a860e96c7 0x2d961518aea91eb) (w 0x2d9e2e785050d61 0x198429784411311 0x2da622180c49313 0x2dae071813b054a)) (q (w 0x1bf2595c14b1655 0x44608886fd800e 0x2db63b4879d0b6d 0x3f45b7c29f05c1) (w 0x2dce267845096e3 0x2dd626785090a91 0xd8a5bbc53716b5 0xeca1afc35f0436))) (q (q (w 0x18c417043638a5a 0x2dee331868e96f3 0x1bd25bec0930159 0x6043df4b7f800e) (w 0x2e0e0e085869703 0x2e1627f80f908cd 0xb8a5c3c3d10d1d 0x16bc3034b89837e)) (q (w 0x2e3603f80a69717 0x10342a64b8f8116 0x2e4e1ee86069723 0x4825afc10116bd) (w 0x17443034b9580c6 0x1b943a28342972f 0x1d525cdc31f1733 0xc645cec361043a)))) (q (q (q (w 0x19f45cd8674973f 0x2e8614e86329737 0x19e25d1c5350911 0x1b9c38f4ba58cae) (w 0x934127869e974f 0x93412786a29753 0xb4415083129757 0x26d45d44bad85a6)) (q (w 0x1cea4dac24d0496 0x2ec61418baf8dca 0xb7a3b9c7310ee5 0x2b925d9c29d06b2) (w 0x1af44b24ae586da 0x2ede1b88b5a976b 0x25d25dcc6bd16b5 0x18bc2c34bbb84d2))) (q (q (w 0x93412582e4977b 0x2f0612682de977f 0x1d025e1c22b0cf9 0x2dfc06d4bc58ec6) (w 0x2dfe29b882e81b7 0x48a5e3c5e510a9 0x160a5e4c05701a2 0xec2c34bcb87ba)) (q (w 0x2f3e29b8862979b 0x188a5e8c32506c1 0x25d41684bd38bca 0x1dfc06584e097ab) (w 0x2f5e3b587670dc2 0x112c25780b70871 0x112e32d86a0816f 0x20bc5ecc6bd1051))))) (q (q (q (q (w 0x10ec2354bdb905a 0x2f7e2d7868a97bb 0x143c2a583db0d39 0x2f8e1fe83a097c3) (w 0x48a5f2c0b301b5 0x10441d14be780c6 0x2fae0f082f697d3 0x7e25f6c04f1491)) (q (w 0x8b45e14bef8036 0x1ae42f286d69787 0x7c41714bf18d6a 0x2fd6282887097e7) (w 0x10ec5fbc0f908d5 0x2fee1ab86a097f3 0x23a25fec65b0d3d 0x2b25ffc34f0b82))) (q (q (w 0x281a600c093083a 0xe2c1fc4a078b9e 0x14d4049841d0bce 0x300e35e88c487f3) (w 0x21da602c1b705ed 0x2702603c3b70776 0x1eb42ef4c098466 0x30362e082469817)) (q (w 0x19e2607c66315d5 0xd445d64c118caa 0x17a40f08592975b 0x2ffe35e8bfe9827) (w 0x1ae21b2c75506c9 0xda435a4c158c6a 0x306621d848a982f 0x114260dc1b703f1)))) (q (q (q (w 0xd9c1124c1d8862 0x307e331869086cf 0xeca610c1c103f1 0x173c34e4c238cc2) (w 0x309e03d80ac984b 0xe7a614c6630d19 0x18d42c94c2b86ee 0x30b636085e50d62)) (q (w 0x1d435886350b21 0x30b63608c2d0bca 0x2864617c3731669 0x14243b44c31869a) (w 0x14243b54c338a1e 0x10c45b94c358a1e 0x10ec247846696e7 0x270e36089c2986f))) (q (q (w 0x30e629785350765 0x182261dc6bb11d1 0xfbc35c4c3d8bc6 0x31061f28426987f) (w 0x1652621c639059d 0x2072622c48b0c76 0x195433a4c4789ae 0x164413481e69893)) (q (w 0xcf433e4c4b8b2a 0x2d4e5a982cc989b 0x30ea627c26d0bf1 0x12f43354b87970e) (w 0x3146221800e897b 0x2724112836b0d65 0x57a629c28f0512 0x13ec4514c558102)))))) (q (q (q (q (q (w 0x2440564c578b7e 0x1aca62dc28918b3 0x317e2f68c5d86e6 0x29a573c36d15cd) (w 0x314c3114c618116 0x318e360864698a7 0x2fa2632c3e90bf5 0xff41cd4be980be)) (q (w 0x31a63b1879c98cf 0x2d7c635c1cb05c5 0x31b639b87330dce 0x3a637c3db0b05) (w 0x2bc058808b00f6 0x1a4037800e98e3 0x31d60e982ee98e7 0x189c35c85cf0b09))) (q (q (w 0x164a63bc6790ca2 0x1a54240c5910902 0x31ee24b864a98f3 0x26a53ac17914e9) (w 0x26e0b7816d04d6 0x11ca63ec6c30c95 0x13c42364c7f8a0a 0x320e24a88e09903)) (q (w 0x2bda642c5af0af9 0x16ec2be4af7807a 0x31f624f8c7c990f 0x3226179803d025d) (w 0x151a645c921090d 0xddc5784c8d8a0a 0x12141f68394991f 0x160a649c4871923)))) (q (q (q (w 0x16843f84c958ba6 0x325e58285788fe3 0x11aa443c8870d71 0x18e44434c99887a) (w 0x326e5658472910f 0x21c41ab82f5036e 0x173c5174c9d8b42 0x16f40d78576993f)) (q (w 0x328e2d387f29943 0x1a44652c57308d5 0x329e16686390c7e 0x32a62c880750b25) (w 0x1922655c5710aed 0x1b40944cad8d82 0x15c42ba4caf81d2 0x2c3e1368b0e9963))) (q (q (w 0x2ada659c43b090d 0x1b1c3244cb583ca 0x32e60db82f4996f 0x114a65dc5711951) (w 0x175c34e4cbd81a6 0x3fc08186ea997f 0x330e1d584791983 0x175c1f0c3e107c5)) (q (w 0x331638d876a87c7 0x23fa663c37708c9 0x17c5704cc9891a 0x333627886929997) (w 0x283a667c05f155d 0x3d44cf4cd1869a 0x13442838548933f 0x12b4259845299a7))))) (q (q (q (q (w 0x335e2b8864099ab 0x3366232802f08cd 0xb4c16682a514bd 0x33760c3856499b7) (w 0x32ea66fc2970c65 0x17b435b4ce18b9e 0x3396137817299c7 0x126c45c4ce78d6e)) (q (w 0x33a60c485629173 0xb4a675c09902e5 0x33be1828ced8352 0x2412678c5e50d61) (w 0x2772482c43b0922 0x149c35b49dd8a42 0xe7a67ac5eb19e7 0x33e60958cf78092))) (q (q (w 0xe7a67dc3eb02e5 0x8fc0da4cfd8b5a 0x34062f8859899ff 0x1ada681c52919d5) (w 0x14e435b4d058a56 0x1c6c0ce4d078bd6 0x342e32f892e9a13 0x121a686c5c50d21)) (q (w 0x1212687c48507da 0x5dc0af4d11891e 0x238624988e09a27 0x34560c280730251) (w 0x11a268bc6bb16b5 0x21fa68cc4670796 0x14cc6884d1b8716 0x3476277846c9a23)))) (q (q (q (w 0x17ea68fc38d0911 0x16542c881e307e6 0x194c5a78cba9a43 0x348e3668646969f) (w 0x12246908d258926 0x2c1e1c88493160e 0x6d2693c5b90aed 0x60c2b24d298b92)) (q (w 0x34b631a8c789a57 0x1ad2697c2c70aed 0x4aa698c6b1189e 0x5e44e54d3381da) (w 0x34d61c6848a9397 0x124469bc0ed1211 0x18dc3474d398876 0x34ce0bf8d329a77))) (q (q (w 0x2cca69ec6370909 0x10fc2334d3f8ba2 0x30a62dc8c289a83 0x15e26a1c2450b99) (w 0x14a42b14d458ae2 0x352628d89229a8f 0x1ada6a5c4f308cd 0x158a6a6c3e707d2)) (q (w 0x90c2e64d4f8306 0x354e27384ca9aa3 0x1a8a6aac4410909 0x3b461b4d578a0a) (w 0x356623182ce986f 0x356e21180810161 0x18726aec35111ed 0x18726afc62507d2))))))))) (q (q (q (q (q (q (q (q (w 0x17ac3114d618bde 0x359626b84509ac7 0x23fe079849111fd 0x359e220852f0909) (w 0x4b26b4c3030c99 0xdc417b4d6b831a 0x23da6b7c63f1adb 0x1af43454d718d96)) (q (w 0x192a6b9c65f0b72 0x1afc4514d75893a 0xbca6bcc4f11aef 0x3cc1674d7b83b6) (w 0x94017812e9afb 0xf401f8c8a9aff 0x36061818a009917 0xb3a6c1c4cd0d21))) (q (q (w 0x6d26c2c1a901be 0xbe41664d87847a 0xbe40d489809b13 0x118e23185789b17) (w 0x3636407810511bd 0x272450c836b16c9 0xa3c1448b65844a 0x12141c88c509b1f)) (q (w 0x3a40074c518912 0x364e13185fa9b23 0x36560d482a30595 0x26442f482870c39) (w 0x10bc23b4d978d26 0xf0425683aa9b33 0x36762f285969b37 0x367e1ac835b11f1)))) (q (q (q (w 0x21ca6d0c4990c8d 0x8ec4a94da3820a 0x18d42bb89538aea 0x1b1c2dc88f70d16) (w 0x161c12a81cc9b4b 0x15c43d34da78b06 0x36ae1de839a9b53 0x36b62d884090cea)) (q (w 0x36be1d081190a95 0x307a64ac59d1929 0x1baa6d8c2251322 0x28726d9c0cd01aa) (w 0x11046a44db589ae 0x1afc5604d4989ca 0x169c4294db78c6e 0xda45274db98b42))) (q (q (w 0x41444c82e09b77 0x36f619482249133 0x36fe347868b0486 0x19dc00d86eb1b35) (w 0x370615b86790572 0x19e23ccc7990571 0x12840964dc38682 0xa6c00f86de9b8b)) (q (w 0x113c15c82bf052e 0x372624a84889b8f 0x6726e5c5c90af5 0x1b9c38d81091712) (w 0x19f26e6c7370e66 0xfdc2fc4dcf8462 0x373c15b4dd184de 0x42423b4dcf8682))))) (q (q (q (q (w 0x375628688729ba7 0x25026ebc3c30c3d 0x3ec4fd4dd9899a 0x376e2918dc893f7) (w 0x266a566c1e11599 0x238c23a4ddd899a 0x17602e812291c7 0xe226efc63f059d)) (q (w 0x6bc5204de18366 0x37962f28a4e9bc7 0x122a6f3c33d0d21 0xe6a2c5c6410b16) (w 0xc2463d4de9877e 0x1ae431b848a98f7 0x37b62828ab29bd7 0x1a726f7c6c30c91))) (q (q (w 0x4a26f8c6530a1a 0x16d433b4df382fe 0x37de2dd83889beb 0x164c6fcc3ef0725) (w 0x37f603581289bf7 0x19326ffc5e518f1 0x1b2c4484e018602 0x2e4626a8b909c07)) (q (w 0x1a3a702c3010c91 0x11846584e0789fe 0x382e31b846a9c13 0x2ac2703c65f1c0d) (w 0x23da706c073050a 0xf9c2b54e0f89fe 0x384e32c86329c23 0x5ca70ac3b909c1)))) (q (q (q (w 0x256270bc08d06da 0x2baa70ccbe10c52 0x135c5374e1b854e 0x387e06382ba9c3b) (w 0x28aa710c5010d15 0x1a4c2bb85750a02 0x1892711caf30c6a 0x2cb2712c5bf083e)) (q (w 0x25ca713c43b091a 0x62c0954973827e 0x350e1e98d429c53 0x2d126f2c6bd1bc9) (w 0x10ec6884b458d8a 0x36161828d849a23 0x224a715c2ff1bf9 0x197c5c344e989d2))) (q (q (w 0x23065ed88c0970f 0xf8a638c18118e1 0x2403c43e38a26 0xeb4214407780ee) (w 0xa946c240798856 0x10ae35d8b868853 0xf8a5c3c4db180d 0xf3c0ad43e387fe)) (q (w 0x13541d54c078796 0x13e46ae4d85899e 0x288c31b8ca49abb 0xd4427f868f0d26) (w 0x16b43f84ca581f2 0x1ede03187b68fe3 0x7e2716c7710c65 0x2592717c1c3009e)))))) (q (q (q (q (q (w 0x7041714e318d7e 0x198427689029c67 0xd4436388f69c6b 0x388e2dc8e229c6f) (w 0x1b1c71b84ff06a2 0x388e3638e229c6f 0x47a71cc3fb0741 0x38f60828e3b80c6)) (q (w 0x15dc71fc3cb1455 0x10dc07f84769c83 0x391625285649c87 0x391e18c831b05bd) (w 0x93c12689b30b09 0xe6c2168b4c9367 0x41408f4b4d88e6 0x392e32f86409c93))) (q (q (w 0x174423b803b0b11 0xeac3b486eb0ef2 0x114a726c62d07c6 0x7641084e4f8c5a) (w 0x1e1428b4e5180d6 0xa7c1714e538e6a 0x114272bc1071cab 0x178a72cc4db12ee)) (q (w 0x1bc406b4e5b84aa 0xc146e24e5d8db2 0x231c1ec83a09b8b 0x3986114819e9cbf) (w 0x1902731c5f30b2d 0x17cc35c4e658d4a 0x2aee55d85989ccf 0x2592708ce110ac9)))) (q (q (q (w 0x135c2a34e698d76 0x41c0848e5c9cd7 0x148c2454e6d820a 0x107c27b85669cdf) (w 0x12bc25985469ce3 0x92c12a860c895f 0x32fe3148cbe9ce7 0x181c306822d16d9)) (q (w 0x1db6259876c9ceb 0x36f26c4c2a11b11 0x55c0ac826b0482 0x43212bc16f04ae) (w 0x43617082df0076 0x3142135c03f0911 0x1a726dec00b0a4a 0x5b273bc6590a22))) (q (q (w 0x144c47c4e798312 0xa6443d4e7b8a22 0x108420d83b29cfb 0x3a0635f8bb69cff) (w 0x11aa741c5c70d15 0xee42a44e858c76 0x1b1c3234e878a96 0x3a2e1fe88f89d13)) (q (w 0x3a363ed80730f8d 0x3a3e3ee849d106d 0x73a748c6c71c09 0x1dfa749c6e70e56) (w 0x385670a8e958ece 0x164a74bc88905e5 0x187a74cc57103b6 0x2e9c0ce4e9b8bfa))))) (q (q (q (q (w 0x1ccc39381cc974f 0x3a7e207860c9d3b 0x704171862f0b09 0x71c1ad89629d43) (w 0x3a9622184849d47 0x832578c63d15e1 0x1a2a753c2130046 0x90c0af4ea98c72)) (q (w 0xbec5884eab848a 0x3abe135812a9d5b 0x3ac6398877b09b9 0xe5424444b18962) (w 0x6c5d34eb398a2 0x181a75ac2b70572 0x3ade2eb869d07b2 0x1dbc0e485dd0b11))) (q (q (w 0x23e41d5876b1b66 0x3ae628984728393 0x27fa1b2c21d06c9 0xe442ca49ff85f2) (w 0x2cc72e4ebb83ba 0x142c283876a9d7b 0x3b0612785de9d7f 0xbc44d2c1d31349)) (q (w 0x1ec2761c30105ea 0x2aa24d2c2f5134a 0x1ae2762c0ef05f6 0xf1c2b14ec786d2) (w 0xde44b44ec987a2 0x27ee17c89fa9d97 0x3b3614b810505c1 0xe4a767c50d10e1)))) (q (q (q (w 0x1142c84ed1807e 0x1dbc3b54ed38b26 0x3b5e1c8848a9dab 0xb7a76cc3930b31) (w 0x70416f4edb8b02 0x34c08f4edd852e 0x3b862d988f89dbf 0x414771c1c113ad)) (q (w 0x3b9e0e081fa9dcb 0x1a1a774c02f0711 0x15da775c2e30c62 0x10dc3194a8d951a) (w 0x3bbe3b786329ddb 0x4a2778c6990c65 0x41c23a4ef381d2 0x3bde27985669deb))) (q (q (w 0x3be60828b790d0d 0x121277dc4930725 0x8bc3974efd9242 0xbfc17a4eff8e4a) (w 0x3c0e43c84729e03 0x2ba2477c6dd11dd 0x70464d4ae98212 0x3c1e38d87329e0b)) (q (w 0x3c2632a84d30ce9 0x3412785c3711581 0x2ef416f4d0586ae 0x2c5443c4bbd8382) (w 0x3c3e03181fc9e1b 0xe52788c7390f59 0x175447c4f13808a 0x3c5e32986769e2b))))))) (q (q (q (q (q (q (w 0x103c2ce8daf08f1 0x3c6628689ba9b5f 0x1caa78dc42d08a5 0x2d0278ecda70dce) (w 0x2a9c2394b418382 0x103c28685469e3f 0x3c8e069892a9e43 0x3c960c3802118a1)) (q (w 0x31b2793c0430729 0x1cca794c0cf0192 0xb40da4f2b96be 0x3cbe26885469e5b) (w 0x3272798c0fd0239 0xa6415b4c9d8a1a 0x2ece5d98bb09e67 0x143c79ac5db0d39))) (q (q (w 0x3ce600e8be49e6f 0x1e5a60ec4d31839 0xa6c0884f3b8dca 0x1dce3b984169e7b) (w 0x153279fc0cb023d 0x3d0620383a3077a 0x39f27a1c71302f9 0xa7c3194f45867e)) (q (w 0x3d262eb860c9e8f 0x7ea7a5c0630745 0x6fc3704f4d84a2 0x196c47c4f4f8e66) (w 0x12b433a4f518cb2 0x13445b04f538caa 0x19da7aac5490a96 0x21b27abc657067e)))) (q (q (q (w 0x8ac47c4f5985f2 0x3d7611686069eb7 0x1dfc26f4f5f8c1a 0x3d861de877f8ece) (w 0x3baa7b1c4d50a99 0x362a7b2c1050072 0xc8c09c4f67818e 0x3dae39787249ed3)) (q (w 0x3ac27b6c3b90c1d 0xee43034f6f8b62 0xe6a7b8c5b10cea 0x3dac0e74f7387b2) (w 0x3dd62d886069ed7 0x2b462e88ad11119 0xe227bbc42f1cb1 0x104c7394f798016))) (q (q (w 0x3df603389069ef7 0xbd47bfc1b70b11 0x3e0e2668f209f03 0x2acc7c2c6270b09) (w 0x1d141a24f878ba2 0x70472b47458dca 0x3bce0388ef29f13 0x1b827c5c2590c19)) (q (w 0x34243994f8d8212 0x3e3e0e58ae89a13 0x3e4612882590b09 0xe2237ec6fd0219) (w 0x1246154f93804a 0x3e5e26b86789f2b 0x183a7ccc37d08ad 0x6dc4b14f9b8466))))) (q (q (q (q (w 0x3e7e06a86e09f3b 0x3e860278103023d 0x3e8e1ee83d90c19 0x7f2740c52b1d01) (w 0x330423b4fa5803e 0x7ec01b8d989f4f 0x99c0f44fa98386 0x35b41b881730082)) (q (w 0x3127d5c52b0306 0x1e0c26f4fad81c6 0x11dc2398cc119aa 0x10bc2298455077a) (w 0x3ec61d484de9f5f 0x14ac1b886c50d6d 0xdc46f24fb38bca 0x3ede2698c109f6b))) (q (q (w 0x300c3488b8b1051 0x20ba601c82f0cbe 0x3ee6412880f1d02 0x7e40fe824b03a1) (w 0x139c27b83b29f77 0x4746608d8489ef 0x10bc22985410a16 0x3efe2898fb89f7b)) (q (w 0x3f0634886510d39 0x37d26aec6cb1ab9 0x1cc447c87970cae 0xa846b64df589a6) (w 0x7ec10b81d09f87 0x7467dd8e61033e 0x330450683d90755 0x1dec7df87309f8b)))) (q (q (q (w 0x3efe2a0866d09be 0xc6c5fe85810c65 0x9ec6fa8e7b0632 0xeac38a817d04fe) (w 0x3eac41785130ca6 0x203c412882d0542 0x15fc1258541085e 0x174473a4df59f7e)) (q (w 0x7e40828df49f7f 0x2f2400b801f03fa 0x115466a83bd1f8a 0x37d6463842f08a6) (w 0x3f0e4078fc3105d 0x3eec39287350a26 0x7e40db81051bea 0xef47e28017003e))) (q (q (w 0x231c66a8fa108a6 0x37d671d842f08aa 0x3f1e08b844f073d 0x3c1128e170111) (w 0xa411e813b027a 0xd440af8bad02b2 0x203c412882d0306 0x2eb67e38df4847b)) (q (w 0x209441782a11f55 0x3f1475f8511101e 0x1c7c0e8857f0dc2 0x40c36e87250dce) (w 0x20b20e8c2af020a 0x269c412823d09f2 0x141408986430a2e 0x40c36e8785018e)))))) (q (q (q (q (q (w 0x2edc417423d820a 0x153411e4e17901e 0xe9c1da83b7077e 0x2eb422881d1074a) (w 0x32c06888c7085e 0x11dc6fa8117022a 0xde41d541d1885e 0x7e473081fa847b)) (q (w 0x150400b8122975b 0x10bc22a84531f7a 0x7460e887e89beb 0x1d2c1a1821706c1) (w 0x3eae36e86e70ea2 0x1d123a4c21d0e91 0x34c3fe4fbd8456 0x33547e284769f8f))) (q (q (w 0x10bc2298455077a 0x3ddc1d54fc5918e 0x3f2628885130ca6 0x7467e281d11f8d) (w 0x3447e2c37d08a9 0x3eea0e8c1d1085e 0x1cbc1ee87250b06 0x7e40fe824b11f2)) (q (w 0x3f2e0e887e89f8f 0x293a7e6ce810fa1 0x3912527c5f306e6 0xa7439b4fcf8d8a) (w 0x3ac17d89149fa3 0x300a48ac82d101e 0x5c7d24c0386a2 0x3e1c58b892c9f4b)))) (q (q (q (w 0x245648a87d2962f 0xbc27e9c1e50b29 0x2fba7eac65117f6 0x6c0fe4bef8026) (w 0x9d43994fd78026 0x3f6e7e587d29fb3 0xd9a7eec22d03f9 0x3f7e3ad836786da)) (q (w 0x22127f0c3590895 0x11a442c297032a 0x24543fe4fe38116 0x196c18c86a0922b) (w 0x7ec12a860a9fcb 0x1794597460b84ee 0x3fa67dc882c9fcf 0x1cca7f5c7790c65))) (q (q (w 0x1daa7f6c27d04ee 0xbda7f7c4db09a6 0x9ec7ec4ff186d2 0x3f664c88af284f7) (w 0x3cca7f9c4f91049 0xe947d84f33867e 0x3fd605986de9f63 0x7da7fbc31f0cb9)) (q (w 0x7da7fcce471fda 0x6644794ffb8372 0x8f42284ffd81aa 0x40061df867c9fff) (w 0x20b2801c62b0ce9 0x2f5441648bf917e 0xda45ad4bd58ffa 0x224434588190b8e))))) (q (q (q (q (w 0x186459e50058cbe 0x18662dc88f7067a 0x3f6259ec0370741 0x9cc1fd86210bda) (w 0xec01b81fb0742 0x11dc2dc865f0dbe 0x20527ecc42f0d7a 0x2edc40c5007976e)) (q (w 0xec01b81f8a013 0x401442e500b88ee 0x1864416500590b6 0x11542668377200a) (w 0x2f6c282842f08a6 0x14147ec9008a00b 0x354066882f105a 0x20927eccbdb200a))) (q (q (w 0x106461150058d96 0x61c2b38891083e 0x40147f988250fa6 0x3f64286882d1052) (w 0x3f664638fcb0a0a 0x3db2804c3bf0c1d 0x1f8a7b6c77f0782 0x401c4284fcd9f9a)) (q (w 0x361e0148d86a00f 0x1a440af86350af6 0x3e8c2568f6ca01b 0x2d8480483aa9edb) (w 0x403e1df8b6ca013 0x404641786bf1049 0x404e32f8a63101d 0x39d42e78505105e)))) (q (q (q (w 0x405626a853f105a 0x403280bcbb7101d 0x8941d985c70a02 0x4f413783f71322) (w 0x5fc0b78173027e 0x405c80986ad0fa6 0xddc4168505105e 0x40542298451018e)) (q (w 0x10bc7f4850b0a0e 0x3f6415788c71f96 0x379e6f382b89fd3 0x10bc2298f6108a9) (w 0x231c28685110a26 0x196c73d500d9fd2 0xacc0fd863304ee 0x402c029803b032a))) (q (q (w 0x39341d58db308ee 0x3542898511085e 0x3a80ac379019a 0x31c4613901980ce) (w 0xecc3df841b0126 0x3db41da827304fe 0x4ec80a84510efe 0x3fcc0c38257027e)) (q (w 0x141421788250fa6 0x31c28985110a1a 0x3fa44638fcb201a 0x11da613c82d1fb2) (w 0x41c36c46df8dbe 0xef426f877b08ee 0x3f6608380ba9edb 0x1b847f4c10708ed)))))))) (q (q (q (q (q (q (q (w 0x33541de8f6d1d7e 0x374c7fe845308aa 0x9642f04f6d885e 0x1de40e08edd0b12) (w 0xa5c1d484b50c66 0x19721d4c7ad085e 0x16243b88633064a 0x18ca32ec29712c6)) (q (w 0x7c43b882b71fee 0xf741d0865d0382 0x1e2c14b851707b2 0x391c4d582b68cbb) (w 0x3b742c485d506c2 0x18cc2b687790382 0x36cc32e84b50752 0x33400387550dce))) (q (q (w 0x1976217829706ee 0x70476e869b0b11 0x1444289823c9fef 0x38b232ecdb30cba) (w 0xb8c17081c10d32 0x40361dc839a9c5b 0x197422884ad09be 0x231c7b68db30f06)) (q (w 0x309c2178dd31ffa 0x36141bc845089bf 0x1b8426f850b1d7e 0x231c7b680cd1b66) (w 0x309c2178dd31ffa 0x19767d185b489bf 0x309e217829b0dbd 0x6f428b8ac90b11)))) (q (q (q (w 0x1cd447c876f0f0a 0x7c41d04f6d8ed6 0x96a80ac7710b12 0xd7c1d081f503e2) (w 0x144c80a87590e72 0x3db41ec83df07ba 0x65419f86710c66 0x135c61382bb0572)) (q (w 0x10bc66a845309b6 0x9dc13a8416984f 0x1dd40dd83a103f6 0x105e39a88f900a6) (w 0x1dd61ec8b3d08ed 0x65414c8417882e 0xcfc20b4b3da016 0x402c0ca8b3d0572))) (q (q (w 0x114c26d84d7184e 0x3f1a20bc42f19aa 0xafc31782990682 0x40cc80170576) (w 0x115466a84db082e 0x1b7a20bc42f08a6 0x2cf621780cd01aa 0x309e2b885e50b25)) (q (w 0x394a7e3cb3d082d 0x3edc800842f0eea 0x3f1c80582b51282 0x137c20b842f089e) (w 0x16d280dcfcb118e 0x1da4029879d139e 0x142c283867d077e 0x402c0ca82b52036))))) (q (q (q (q (w 0x137c20b844f1f8e 0x3f1e2178fcb118e 0x1b7a085c10b08ed 0x14c1cf46df885e) (w 0x105c7e38b3d2037 0x105e26f88c71f96 0xf641ee86eb2029 0x18cc23b8f6d020e)) (q (w 0x136c0ca833f0ce2 0x23cc66a82b909ae 0xa5c6e98ffd08a6 0x3dcc7f74f6d885e) (w 0x3db406686e1089e 0x3f1e7fe842f1ba6 0x3edc0e082b51ff1 0x12d41d486330ee2))) (q (q (w 0x3ff406686e10dce 0x374c7b68db31f92 0x1cda1d4c42f052e 0xad419f827b1ff6) (w 0x15346e7867d02f6 0xeac28b83b7077e 0x19f213dc78b052e 0xadc0ca81f50cba)) (q (w 0x7da0fac3a5052e 0x1cdc0dc8963049a 0x195c0fa82b50682 0xe8456787710c66) (w 0xea413d83d907ba 0x3f243858fc708a2 0x1b6437386e10f3e 0x3f2c7b680cd1b66)))) (q (q (q (w 0x374c7fe84df118e 0x7d620b842f052e 0x144c4279011200d 0x3faa13dc5050a16) (w 0x1c7a1d4c6970ba2 0xec23b44178ec6 0x1c7c26fc053175a 0x197600087750ed2)) (q (w 0x1b7a34bc0b308ed 0xde432e8697003a 0x18d42ba4697885e 0x205436588188dbf) (w 0x7d47e589148eeb 0x1f4c19b882e922b 0x38c219bc7fd101e 0x2dba7b6c9750be6))) (q (q (w 0x3db44134b6f820e 0x2b3c412882f11d6 0x23ae2828e5307ba 0x3bc614f8ef116dd) (w 0x1de4778837d0dd5 0x5c0fc4f6d885e 0x3f1e72b86eb003e 0x3db67e381c11ed9)) (q (w 0x10bc32e87690756 0x33543fe88eb0a26 0x114c22a83bd099a 0xe8a475c82d085e) (w 0x374c36e4fcb8026 0x3fe62e381b49fd7 0x173c317895f0d6d 0x3fee0e08acf0b0e)))))) (q (q (q (q (q (w 0x1f1280ace6d08ed 0x38a63ec84a11c52 0x7480ec42f2029 0x139427a83b2a03f) (w 0x2dbc7e58feaa043 0xee43c28b5b06ae 0x40442828e530a2e 0x407c22884ad105e)) (q (w 0x10bc48a88c711d6 0x3dcc0f681f50cda 0x231c0fa88eb203e 0x3fae0f6866d122a) (w 0x1dfc73683b91f95 0x7d447584770cda 0x231c7f585130a22 0x7b4336891508a2))) (q (q (w 0x7480a4e6d885e 0x2454475842f1cda 0x7b4463866d03ea 0x39b65f78e5c91d7) (w 0x3f2e0e08e5715d2 0x181c307824f0bc5 0x7d400e8e5c9fd7 0x10bc6e981ed03a2)) (q (w 0x40560f6866d122a 0x40525e8cbd10c65 0x19b448a842f1fd2 0x2fbc06b501583da) (w 0x300c3fe501f9cae 0x407c601c1c11cb6 0x1da439887ab0de2 0x1144266853f09aa)))) (q (q (q (w 0x7440fa842f202a 0x1434285866d122a 0x7b446388eb0a0e 0x1eac6018fc69cb7) (w 0x13543b4865d1b0a 0x114c22a84cd0a7e 0x24540fa842f1cb6 0x141c286850b0cda)) (q (w 0x23ae0f688c711d6 0x6e405a8bd116dd 0x1d6400e8fc70dd6 0xeac75f876f0cba) (w 0xde4283850d0a16 0x7b40fa88c7085e 0x141c0fa81d10d2e 0x20b205ac1ed118e))) (q (q (w 0x23ac21780b51aca 0x2f467fa8476816b 0x35c37a871d09bd 0x42a26fc0050002) (w 0x6c7dd872b0dd2 0x137c5e880030026 0x178c13b860e8007 0x10bc001410b8c0e)) (q (w 0xe0f681d103ea 0x179421286c518a5 0x20bc41387bf1052 0x7d480e44df9c52) (w 0x1ba600e800303da 0x12b472984db1059 0x1a7c13e8ec097a3 0xa7416b8fd71cf6))))) (q (q (q (q (w 0x1eac77886331cba 0x1da43b781bf0372 0x136c7f786f7203e 0x7d42178fc90ca6) (w 0x7b446384ad03a2 0x23ac4638bd1105a 0xc3748451016a 0x1ba41cd4003885e)) (q (w 0xe463800307b2 0x398205ac6571741 0x1bd48058fa90e3a 0x7d421780d71cba) (w 0xcda06bc1ed03a2 0x359400e80d71f12 0xc0fa81d1085e 0x35e0f688c70a1a))) (q (q (w 0x7d406b8fcb1229 0x35e00181ed03a2 0xbec0c38cf70251 0x1ff440787d3104a) (w 0x74419b85110d2e 0x31c0f688c703ea 0x74473640d781ae 0x395c57481ed03ea)) (q (w 0xe06b80030382 0x7b40fa81d1066d 0xdb465c81f881af 0x4a40c98a190092) (w 0x61c0758981059a 0xbec06b850d104a 0x1f4c463880f0542 0x7b40fa87fd03a2)))) (q (q (q (w 0x2d47f6860c81af 0x124030877109be 0xdf472f86e10dd6 0x1974321846f088e) (w 0x7d43fe80eb08aa 0xf7456783d90fa6 0x33547298477020e 0xc22984d709b6)) (q (w 0x231c0e888eb105a 0x74606b842f03da 0x144c7e487691ed9 0x335426d865d03a2) (w 0x20b406b845308aa 0x7b40fa88c7085e 0x7ea001c00311d6 0x94459940d7806e))) (q (q (w 0x367c72941d184aa 0xb5e65e87d283eb 0xf645c944df8ffa 0x374c6d9465d9ca6) (w 0xb3c578867c8d2f 0x6a464b46e9867a 0x6942de85768deb 0x13602683a08def)) (q (w 0x402438a8db302f6 0x9e613c817a8e3b 0xefc1d588f90e2a 0x19e433e8bc30cae) (w 0x10bc22889c50e3a 0x6942de857c91d7 0x2ba66e788f8922b 0xb42374c6e905a5))))))) (q (q (q (q (q (q (w 0x15f431e85af189a 0x31c22883770af2 0xc3f481a9105a 0x2bc6452842f09be) (w 0x1ba645b81a90dd1 0x8f245bc3711349 0x203c11ecdd31b66 0x1ba43fe842f116e)) (q (w 0x26963f480c706ee 0x10bc4d2823d11b9 0xddc37487fd0226 0x1ad211ec7e9018e) (w 0x26961b888d90c72 0x9e638782790e65 0x374c40788dd1349 0x23ac19f82790dc2))) (q (q (w 0x1b5c4e285430e3a 0x8f411389151052 0x7437487fd019a 0x142c2838d6506ee) (w 0x1414321842f0a7a 0x44c41680030fd2 0xca41aa423d818e 0x22409d816f02aa)) (q (w 0x1c4039806b001e 0x1bd40bf8e710252 0x209436280c70a0a 0x394a37ac377122a) (w 0x1c7631384b51796 0xadc75a82310cf5 0x1ccc1248b3e8cf7 0x1c7433d833f0682)))) (q (q (q (w 0x1b841bc8b39104e 0x237406682971ba6 0x7448a86f50dfe 0x1414217845106ee) (w 0x44c41680030fd2 0x8f441288290d8a 0x5ca33dc82f15e2 0xdc446c8d15110e)) (q (w 0x17542c446f59c56 0x197238ec779038e 0x1c7431984b50cde 0x3ad419f8733096b) (w 0x374c6e786e10dce 0xde437a880f052e 0x2344066801d0a0a 0x11441bb86e90ffa))) (q (q (w 0x20b4063867b085e 0x20bc11e80030fd2 0xe9c28b465d95e2 0x1b9c14b84b5074a) (w 0x36cc3c580cd003a 0xcfc399842f1ba6 0x374c6e786e11d6a 0x33432e88dd052e)) (q (w 0xddc00e86e90ffa 0x31c11e867b08a2 0x20b400187e9085e 0x22945788113105e) (w 0x31c1a88cec847b 0x10bc26f80030fd2 0x12d417c8a44896b 0x1f4c00187e9114a))))) (q (q (q (q (w 0x12d611e842f09be 0x2cfa26fcaa517b5 0xdcc671465d98be 0x197c5ff865c8cdf) (w 0x197455288288cbb 0x5dc0c287bf09be 0x11bc6e2882f0cda 0x3ffa26fc53d0c86)) (q (w 0x203c6e9865d9b66 0x137c3fe817f0dea 0x1fa42178447018e 0x137e452882f0006) (w 0x23746e9865d08a5 0x142c28384df0dfe 0x8f42828003085e 0x1a2a26fc4b50226))) (q (q (w 0x353451283b3078e 0x264432f83731b6e 0x3fcc4688567118a 0x23a232ec8250a0a) (w 0x1974417467b8b8e 0x137c11e9011096a 0xa8c47d86b8847b 0x34c3e844b58c72)) (q (w 0x10bc34b44df8ff6 0x1a5e5e68da68cbb 0x1bd2374c07b0065 0x18ac15b471d82fe) (w 0xbec17c8fda910f 0x1f64069880291d7 0x221e443867891f7 0x1adc4d2cdd102e5)))) (q (q (q (w 0x2a961b98ce6948b 0x2bc63ee80d3100d 0x1ada59cc3731ccd 0x2a9459f4b938b9e) (w 0x23164c888c49743 0x2f5a38ec2ff0e39 0x41406881211eca 0x135c256880f0fa6)) (q (w 0x8f428584d50a82 0xd4467787e897a3 0x2f4441680c717af 0x2f4611e84d70006) (w 0x37125ffcdf50fa5 0x1fde3fb80eb02fe 0x1fdc5ebc0eb17ad 0x11bc2238bd117fe))) (q (q (w 0x135c29e80030c86 0x6a44ff47f7847a 0x2cde4758b3693ff 0x291c3e947f78fee) (w 0x2a6654c83a097a3 0x394c26d8bd71059 0x1fdc11e84ad0006 0x3ac54c47f797a2)) (q (w 0xf6400186ff02fe 0x2ffe1be839a97af 0x1fde5e88bd70fed 0x31d25e8c1a91a89) (w 0x2cdc3fb4bd786d2 0x24405347f78ffa 0x231635f88c4966f 0x2092601c1db1ba1)))))) (q (q (q (q (q (w 0x892626c23d09ae 0x1f42629c287051a 0x137e15784df1bea 0x1b845b78f691fb1) (w 0x197415d8455003e 0x1c242178dd3052e 0x1f742e78e748e13 0xdc432f86bd0d72)) (q (w 0x34c62fc7e1176e 0x1c2426f853f0a0a 0x135475f850b1b0a 0x31d63fb823d095a) (w 0x142c2828df518bd 0x361438484df18ea 0x142c29f84d51d7e 0x137e3fb823d095a))) (q (q (w 0xef4256827b0efd 0x23ec4f4842f08aa 0xabc11e84df0fb2 0x1fa213dcc4d0fee) (w 0x137e46d817f0dea 0x1fc37ac13d0449 0x317e4c8815f02b2 0x13543b58709101d)) (q (w 0x8f4256850b1b0a 0xdc44804c758fee 0x37407487e9001e 0x1ae226fc8db09be) (w 0x1af446b81731806 0x31d2601c17f06e2 0x1dac384800309be 0x12b42858d8509aa)))) (q (q (q (w 0x1fdc282827b047a 0x197c601900689bf 0x9ec282881505fe 0x137c42780030fde) (w 0x36cc22a427b989a 0x394c28b83bd0f16 0x1c243be478b895a 0x12b43c58fb10f06)) (q (w 0x9ec384c42f1ba6 0x1fdc11e8c4d09be 0x137e0c9857c84f7 0x181c2d78673057e) (w 0x394c1ee83d91052 0x60c7e7853d095a 0x1f4c069845506ee 0x190c217846f088e))) (q (q (w 0x9ec3fb84cd0a0a 0x672601c23d09b6 0x8ac1a24c4d8e2e 0x1c540be82990146) (w 0x48c15d82bf0e9a 0x5c00f80190f06 0x11541ec83df1f62 0x34c7d780010f16)) (q (w 0x14f43fb823d085e 0x3f343f0401984f6 0x6613d8c030032 0xdc438e89011299) (w 0x141446d880f0fd2 0x1fa200cc0190006 0xd0462640a38006 0xdf46e388f30db2))))) (q (q (q (q (w 0x394c1ec839b089e 0x11dc08384db095a 0x10bc6e9853d0006 0x8f43fb801913d2) (w 0x14f411e870904f6 0x20bc3fb801904f6 0x1ff4475880e8033 0x6600c88c6847b)) (q (w 0xeca13dc1790f7d 0x1a4a1efc5310a72 0x4ec12b47098476 0x1e0e32a84b68e3b) (w 0x26da3c5c0d30fa5 0x35ea3fbc5270a3a 0x175430648eb8552 0x31361508d7a9807))) (q (q (w 0x2bbe4c88aef0449 0x31d66bd863d0f4d 0x2dbc64bc251039d 0xdf41cf4cb99cae) (w 0x339e6608fc899c7 0x3d400781d905e5 0x33b61508d8b01c6 0x28c3e989e9101e)) (q (w 0x27a44734cf78ffa 0x27a43e74d158006 0x8f667b823d1a2a 0x74c3e7c36d05e9) (w 0x89267bcd8912ea 0x1c40944d158676 0x13346fe871d001e 0x1414677833d1282)))) (q (q (q (w 0x642868825030e 0xd444374d6581d6 0x143441281871bfa 0x3ac6b2882d0032) (w 0x8f400186ff0146 0x133447b40a38ffa 0x28e05188c6847b 0xe7a437c0110dd5)) (q (w 0x35961be84550026 0x36260c384f90e39 0x1baa6d3c37d1d95 0xb426dbc0cb01a2) (w 0x176434f4dc59432 0x11dc01b839e9b8f 0x37f61dc83a29beb 0x3a62709c7711c25))) (q (q (w 0x1152714cda9158a 0x28c2178df5167a 0x1e2c22a4e5b8226 0x396c051842f0f17) (w 0x37ce0638df29cb7 0x159a72fc231056d 0x399e3658e618832 0x39b61b389f10449)) (q (w 0x240273dcb1f122a 0x209c0078d3f06ae 0x2a6474c8b4301ba 0x1b3c2b383fb18ca) (w 0x190c3368e7b1052 0x13341bb80190d2a 0x2a6617f8187163e 0x1dfa5a1c6cb1059)))))))))) (q (q (q (q (q (q (w 0x14441de850d1532 0x141472d80190a26 0x39ee1ab8f809533 0xcfc3198f770391) (w 0x250445282b10682 0x28c00c842f0ca6 0x4ec1b3816e8393 0x38ac1bb800f122a)) (q (w 0x36240074ec1830e 0x61c7158ec110b6 0x38a47464d8980e2 0x17fc7268413179a) (w 0x12423b83a11b12 0x31c0668df31b66 0x6434a842f114a 0x61c58f81130146))) (q (q (w 0xeac1bc837d05fe 0x2a640e4850506f2 0x6428885131cb6 0x72600c850d104a) (w 0x143428985111ec1 0x7244074a998032 0x11dc67387d28393 0x396c0e4842f06fa)) (q (w 0x2a6472d4ce78032 0xdc71c4a9999ce 0x111c25284770ac6 0x2cf4321842f08de) (w 0x22943f084f90306 0x339c2178cbd0fb2 0x6428681c91532 0x33920e4c0a30a0a)))) (q (q (q (w 0x1e9c2c98ac506da 0xc0e487e89533 0x3543708fee8007 0x72622a8451019a) (w 0x1b7a001c003118d 0x292a36fc8910b72 0x8fc1124a4b8e5e 0x339e117819c967b)) (q (w 0xeaa6c4c2bb0572 0x41c3758da7201a 0x10bc6e984771aca 0x6428985110006) (w 0x369c3758e129acb 0x35944634df386fa 0x14442898da69acb 0x374c22880191c27))) (q (q (w 0x10bc6b28453019a 0xe46380a30006 0x38142c486cd0f69 0x369c1cf4019900a) (w 0x1ed66fd85948147 0x2e626b2cac50b25 0x38ae12c8dfb8466 0x381271ccf670ff9)) (q (w 0xc4154e4d8d9a 0x3a3626688a49cb7 0xa34760ced10425 0x9b456283ef044a) (w 0x18f417a88890f4e 0x201a765c2f3054e 0x260c4018e4d1a7e 0x3b2c40282f506ae))))) (q (q (q (q (w 0xc67688090d2a 0xdb46df480588de 0x260c40186c909f2 0x3934402880a9c9b) (w 0x33b440482f30c72 0x2032402c2f50006 0x2016676880511ae 0x202400c89831005)) (q (w 0x33b40ed81b70006 0x135c2294019900a 0x200c35d880b100b 0x20242178def1c0a) (w 0x38e400c880d0006 0x694520401999da 0xc0417c8808901b 0x164a00cc0030032))) (q (q (w 0x14a41d94ced8bd2 0x39362948e669c73 0xe6a778c04915c1 0x1a45c74f618776) (w 0x2b761a88adc971f 0x5ca7b3c5c70449 0x29041124f6984be 0x3e061e583889edb)) (q (w 0x25d46ca8b011ed9 0x3656108821504ba 0x3a7b6c5f318f1 0x15da7c4c07100d6) (w 0x28442bb494f929e 0xb4a7d7c5791f53 0x9747d8c0eb1432 0x10a47c482150422)))) (q (q (q (w 0x1b8475f4fc78352 0x3e240d48d949f93 0x3e266db83aa9b2b 0x19244c98a130aed) (w 0x264e0d4857117a2 0x90c1e68ab50b99 0x2c1416985790aee 0xbc5084a138352)) (q (w 0x160a508c5790aee 0x1f6c3ee8fcb8ba2 0x3f2c40c4fcd8fc6 0x3f344138687103e) (w 0x28442b68ab5085e 0x264c0d48def1426 0x246425186c9088e 0x6423784470c9a))) (q (q (w 0x83200ccfc71cb6 0x32a44ba8bbb04c6 0x8924c9cb0505a6 0xb3416982a30342) (w 0xa2c5c74a139432 0x3f1e0e38584971f 0x1142770c5b11dc1 0x3f3e26b8fcd885e)) (q (w 0x32c47ecc5cf1715 0x643fe4fdb9976 0x3ffe24f864e8033 0x3a4a803c1051ba9) (w 0x17dc35c500b9ce6 0x64183882aa02b 0x1b0c32340198006 0x407e1c4896ea03b)))))) (q (q (q (w 0x36fa811c11b0745 0x643fe502584da 0x30be6178b3e8033 0x38c2214c4291b29) (w 0x15c46934d958be2 0xc161828428a04f 0x37fa214c05f0741 0x281467650298ae2)) (q (w 0x18d4331902b844a 0xfbc6298ec0a05b 0x35ec63a82a71112 0x14408f4c7583b6) (w 0x40c60ed8ecaa05f 0x1ae2819c5f10725 0xbd281ac1731ba2 0x40de0ed8e990d5a))) (w 0x26160d28985041d 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,66527433515093),(3,220453289377796),(12,761165517469425716),(16,972878685320454277),(38,57179973492743),(46,184665178586120209),(58,1121523314164293729),(59,92369178460297),(60,131956429430928),(77,8191282198221545406598),(81,31435392106762476749651974),(90,563003834994483255),(91,1751951388109856789),(96,100067639189659),(107,3837138962656239214599),(109,3099287203109908037636),(133,7423673909982550660257605707481129),(134,84023517582450822507331602),(136,3173083187703512612868),(214,101167217877125),(228,37782068178787747295043590),(232,69827377356839),(250,237713202851774116047855476780),(270,220455974060076),(286,1153060609002537053),(297,30239925592079),(299,8191345248616328667284),(309,999917878961578119),(316,119687825367244666030006296),(317,79171347030041),(363,684597726600118325),(386,139100369002649),(409,140754200305817),(411,69272856854552),(412,124258908332187),(431,174830805049398),(433,1148540514956067020),(434,4648863265240792809516),(435,12819292332),(436,140200551833772),(442,9371945888628964851854),(468,122106193763040056035655730),(469,224306412503116),(495,17114587340),(496,4685968442364122497103),(497,69826572378191),(508,1085494518219399313),(523,2662693),(532,57179973558289),(533,1148557009912176828),(540,14351972260597132320786),(549,69825297104955),(561,1017932827092877461),(576,1121527164602957950),(599,53332421533776),(600,3542193743102302847003),(602,77077913330979720920457388),(606,1144052860663341242),(610,9371954918370892693659),(612,9445854479158320095366),(623,15839297573),(628,1153060609002791125),(635,15101305038),(652,4649007398023202455628),(695,26106183779),(709,75566682310035130728202418),(710,123708749963454),(773,34156139369251540314693640),(780,77380587593326033843429396),(781,1153054011731747021),(814,15089828512194930057237),(823,1153061708514443439),(829,1153061709319471277),(835,47834259185689),(843,88859885128367217240768535),(851,1157563659545469103),(852,508933148923707417),(876,213856219611140),(877,136901614051380),(878,216055242866692),(879,1153060609002799300),(880,218254266122244),(881,1017933926738911410),(882,213858904293420),(883,222652312633348),(884,7231862348606625349765),(885,224851335888900),(886,945855437886095507),(889,3252501),(890,11678351515),(891,132506319167657),(893,3252503),(894,212944427136656475319624056836),(895,101715093651496),(896,3350807),(899,3318043),(900,9445872506202152607909),(905,3318049),(906,3350817),(908,3219749),(909,3252517),(910,8191345248616261517459),(912,3350821),(913,3186983),(915,3252519),(916,3285287),(918,3350823),(919,216057927548972),(920,213861052039244),(921,217707194990636),(922,216060075294796),(923,222105241501740),(924,224854020571180),(927,3285297),(929,3350833),(930,558479892791279660),(932,174276485693484),(934,3350845),(935,3187007),(940,3350847),(941,1040435979876753580),(943,3219781),(944,3252549),(945,3318085),(947,220458121805900),(948,222657145061452),(949,217709342736460),(950,14757823148216879308818),(951,26643054691),(952,27381252195),(953,33853465129440271045066768),(954,9482765964655509372982),(955,26374619235),(956,27112816739),(959,4575224926977527496780),(960,3318109),(961,4612109407376003186714),(963,3318111),(964,62126970707985),(965,684593878107979829),(966,3187055),(967,3219821),(968,3285359),(969,54429382639636),(970,65289853454961072554352700),(972,18135842856281024290144260),(976,18135842856281025699545094),(979,1040455772025577641),(980,140202833862860),(983,9445872513899875238061),(984,1148519072331612332),(985,9445881516151260635312),(986,1040455773099180166),(987,83572547723273),(988,756683904383131668),(999,101167352111270),(1016,126455112474729),(1019,1148557009107034335),(1026,563003285440184340),(1030,139103388934313),(1074,1139548160517644476),(1075,1139548160517644349),(1076,689131017068421254),(1077,990912327162527892),(1078,104465954169013),(1079,224859053506566),(1080,69827377741886),(1081,51682885672982),(1082,779213455983067284),(1083,563009333223923780),(1084,69825297276990),(1085,382838957232504857),(1086,382838957366747161),(1087,9408812373322977894598),(1088,468430989786660886),(1089,923346238124015764),(1090,2576009637333004807194080471728132),(1091,563000534983155748),(1092,130857387319462),(1093,391843406298685460),(1094,572024230469492798),(1095,1153061708313116883),(1096,1153060609606951132),(1097,1153060609002799323),(1098,17593863946257),(1099,15101321420),(1100,423386197889835033),(1101,117107988676740),(1102,99516876472454),(1103,1130524467246309524),(1104,34088551882774),(1105,1153061709319864540),(1106,50583374045204),(1107,140754199961753),(1108,1035932930072174726),(1109,136901614051368),(1110,101715094208552),(1111,1148557009912430812),(1112,141304224751712),(1113,141303955292256),(1114,1013428675763445896),(1115,1148519072331563177),(1116,8302025742199402438809),(1117,141304358969468),(1118,141303955308668),(1119,1153061707104354416),(1120,120954735788144),(1121,192970331111500),(1122,1148557008301686958),(1123,6308946005),(1124,1013428673683030152),(1125,140200551858348),(1126,140204713124056),(1127,4464621033075656753200),(1128,10805780576),(1129,972878684850552928),(1130,141295700902008),(1131,140200082071718),(1132,140200082071730),(1133,101715093667880),(1134,101708449775640),(1135,101712878960664),(1136,136904298914002),(1137,572017632124526614),(1138,69826371108951),(1139,101716972601368),(1140,1153061709319864508),(1141,1040432681274646675),(1142,414377898519330841),(1143,3172948079714691497988),(1144,8117490733721517818010),(1145,30240126828564),(1146,5132068656567198261872026636910624),(1147,1153060609002799292),(1148,3320765255823988736044),(1149,8264952076524132671509),(1150,103366442524819),(1151,990910129817165977),(1152,855785096552456327),(1153,1153060609606779061),(1154,140202162692249),(1155,118757524668552),(1156,1139529467276443796),(1157,121510666346702),(1158,14832804046),(1159,105015844151461),(1160,47834460618772),(1161,10402971780),(1162,132504305901737),(1163,140204713124024),(1164,140754199945385),(1165,123709555400902),(1166,69825498669118),(1167,990910679572709509),(1168,116010826260646),(1169,9335052421375286984858),(1170,77380587521269540660576461),(1171,69825297104947),(1172,16980353230),(1173,382843355748802580),(1174,572019281996005438),(1175,1153060609606820021),(1176,65289927318523853717840006),(1177,9445872508950126370985),(1178,47832447107097),(1179,117108257235078),(1180,1017903684128817244),(1181,121504424476732),(1182,104464343261326),(1183,136903694655641),(1184,69827377725500),(1185,15168315597),(1186,1080988170416955598),(1187,1085498365838753873),(1188,8117549295912521187534),(1189,84122639843460),(1190,10268876934),(1191,9298240001318218727588),(1192,76775054650753708889211022),(1193,8707881120222623891621),(1194,45633759518740),(1195,33854018585810625662386222),(1196,69825498636370),(1197,121502545199184),(1198,13221298256),(1199,105007051849766),(1200,1126024165952250003),(1201,34088551882790),(1202,1153061709319880926),(1203,88517196365904),(1204,3320765255821304053764),(1205,2140029502323630850052),(1206,3320792278522472734724),(1207,1135039062660972740),(1208,76171182140342292813521032),(1209,76776087722471079198212251),(1210,139100905971886),(1211,563017029805252677),(1212,122058542571662),(1213,91812912316438),(1214,9298240001319292731525),(1215,32989040255012),(1216,828762948898160788),(1217,69825498636373),(1218,1017908634884292744),(1219,1126021967399051474),(1220,16980336855),(1221,139103389196452),(1222,436895898602676292),(1223,414379000178581529),(1224,16980091054),(1225,5132066193685692036443966587175009),(1226,81919790981188),(1227,137997098778716),(1228,124258572869796),(1229,130300517498972),(1230,101167352160404),(1231,12147925126),(1232,1126024165750956215),(1233,382835108740366361),(1234,8855513642150263242912),(1235,69827377856604),(1236,62128917299292),(1237,15168208933),(1238,1139534965237235890),(1239,140754468585646),(1240,9445854485206171025560),(1241,3837386668333064380454),(1242,69822679752751),(1243,139104127500494),(1244,90713266470932),(1245,62128917299232),(1246,76171182090802696644034728),(1247,136904298635417),(1248,4132561614353581309996),(1249,1148554810352132309),(1250,62128917282848),(1251,1153054011731607725),(1252,140204578291884),(1253,508960090515251217),(1254,833265998501306502),(1255,62128916865032),(1256,62128916865049),(1257,14295687315),(1258,51682885427225),(1259,30240126844950),(1260,972894631594008597),(1261,572010484828921881),(1262,68010194893611054185111712),(1263,4612122915425703338009),(1264,238708374114467845),(1265,972895731307806868),(1266,124259109470341),(1267,819724957680066585),(1268,47834460512281),(1269,508960090381033489),(1270,50583239548948),(1271,32989040254996),(1272,122058542899360),(1273,108308070047764),(1274,1144052860663316653),(1275,1017903684128571477),(1276,855785096552497324),(1277,7859137233649826865285),(1278,563009333223923732),(1279,103366375415977),(1280,136903493353625),(1281,6936804533563104067718),(1282,1040433780048076967),(1283,131404458352762),(1284,382836208453320729),(1285,414377899526103065),(1286,57179973689369),(1287,846777897297813677),(1288,124259042361493),(1289,828761848916811924),(1290,57179168383001),(1291,88512363921416),(1292,12685058222),(1293,68725651431484),(1294,563000536661000252),(1295,140754200207513),(1296,8338811084021038366728),(1297,77380587498732848476881044),(1298,140202498285778),(1299,124258572673188),(1300,1121500773102272665),(1301,116561924366501),(1302,131947905228825),(1303,140203706269883),(1304,382843355278901268),(1305,999903583565783182),(1306,122602056810528),(1307,8707709976289488437393),(1308,563003286044188704),(1309,8117414157133011886213),(1310,1062973771102126277),(1311,136901949841589),(1312,139103388934308),(1313,108307600261140),(1314,77380661375804228358357152),(1315,100061397295129),(1316,247715573369208839),(1317,283758665985802284),(1318,136903627808952),(1319,1153061709319823535),(1320,105007051751446),(1321,1139532216055480524),(1322,9335025395928628052116),(1323,139103053717710),(1324,122060287959253),(1325,136904097587413),(1326,75566202636138020875944091),(1327,108312969494662),(1328,116556756164695),(1329,1148555359906676919),(1330,127005875298344),(1331,127004800630824),(1332,9194766416),(1333,990895282853150867),(1334,7674638263316085088398),(1335,563000534983155732),(1336,72845455256526777146785932),(1337,136903694426164),(1338,53332622385169),(1339,136903493099572),(1340,122058542620814),(1341,594278926303732231058777817224),(1342,594278926303732227210487120008),(1343,139644487000149),(1344,117656267792469),(1345,69823731201487537983512728),(1346,140754199715892),(1347,136903493230745),(1348,136903627571353),(1349,136903627563161),(1350,1062973768954380456),(1351,936832844864536709),(1352,9335070427524841701544),(1353,563017031214342189),(1354,1135011022027194523),(1355,761192459464155270),(1356,5152326320370186281180438895837344),(1357,563003285440167968),(1358,113260906021007),(1359,999887087737028740),(1360,139652338819157),(1361,563012082338537504),(1362,1153061707238989984),(1363,60480119693395),(1364,828761849185075333),(1365,495453140528324630),(1366,9445872477612233072813),(1367,62129386430472),(1368,7674638264415596716168),(1369,572024230469492830),(1370,136905372737720),(1371,15503769766),(1372,8117414164280642797713),(1373,77077544414117043620905126),(1374,8302007728900404797638),(1375,118761685827731),(1376,1153061709118447806),(1377,896317493198864519),(1378,1144046262788087982),(1379,8117414164280978440340),(1380,38387490413869084560539692),(1381,57181517537318),(1382,130857387352239),(1383,495453140528062505),(1384,572019282063188030),(1385,69827377872990),(1386,77380144799411771631329440),(1387,9445746394417134698656),(1388,77380144799408473029337248),(1389,972894630654935133),(1390,1139511872942538905),(1391,136904298659993),(1392,508963937061052424),(1393,77380144799411771899838671),(1394,8781474434586324025489),(1395,1040432681274720431),(1396,2535529008627396288674104045092910),(1397,1126004373065261234),(1398,123709958054101),(1399,9335043388884110278804),(1400,8855247886883912065045),(1401,1153060609606951100),(1402,8855473099851636269140),(1403,127008760733831),(1404,968391031027835033),(1405,572025879736934494),(1406,124255820914821),(1407,1153061708313157822),(1408,1022420481855627428),(1409,108308875313160),(1410,1022418282630906004),(1411,9187519004481194483847),(1412,468418346275381265),(1413,999903582626250897),(1414,7674638256168252801159),(1415,1076461478293684399),(1416,101167352160431),(1417,1148541614534877394),(1418,101167352037439),(1419,55617339782623201795563614),(1420,4685981960860727042096),(1421,123705863905296),(1422,1017928977191755954),(1423,999900284628361376),(1424,72846082459336082153635976),(1425,8117414159882596286597),(1426,1080961229026295973),(1427,8781650092566125265041),(1428,572019282063188006),(1429,53198897996225465208152199),(1430,9335065929974743187604),(1431,15973802182),(1432,131951059410985),(1433,69827377872958),(1434,9445881516150320775340),(1435,6494042131851214160008),(1436,1148555359436914863),(1437,138004548583588),(1438,130304611565733),(1439,1153061707238981804),(1440,572019281995685929),(1441,141303419248764),(1442,9408924968811891458255),(1443,117112149426308),(1444,66498890031610683836121220),(1445,4169432557562009690129),(1446,66498779058369930642251856),(1447,9187518950048657055806),(1448,7047444454062500708488),(1449,846777897163571333),(1450,3136320334185749331972),(1451,508963939007627272),(1452,31131979875570177766735876),(1453,1153061709319749822),(1454,752191854459879465),(1455,1787959290313760772),(1456,1837530776884428881),(1457,138003206561990),(1458,140199880671404),(1459,1153061709117513823),(1460,968371786755506323),(1461,14429888659),(1462,4575283472122610548780),(1463,47832917008403),(1464,34088551653395),(1465,53332421550148),(1466,572010485097603104),(1467,1153061709319692478),(1468,45633893752854),(1469,1153060607593251003),(1470,7674777876553801015436),(1471,14967038078),(1472,1318928),(1473,468430992672481321),(1474,1139529467276443829),(1475,68725181653069),(1476,247725470047715335),(1477,1067415241476603984),(1478,6494033124651959435400),(1479,779215655006249095),(1480,508960089911697440),(1481,1153061707239112815),(1482,22542136057878),(1483,4685981960860727042128),(1484,274751466596843564),(1485,4612172457768168833068),(1486,567488191557648428),(1487,567488191758975020),(1488,1153061707238965408),(1489,118761685901510),(1490,68725651243067),(1491,1623493642813708484612),(1492,69827176046639),(1493,69825296998447),(1494,88255421988844984502124548),(1495,167679415926828),(1496,4132331908230449299472),(1497,314470621930798349222781698064),(1498,1148557009375576286),(1499,1153061709319749815),(1500,1148557009375445182),(1501,1139542110049312935),(1502,468430990256562217),(1503,30239858483222),(1504,247725470584791078),(1505,68725651152941),(1506,2662705),(1507,9408974517205159870566),(1508,382828510462550021),(1509,468430992672809039),(1510,468430992672219143),(1511,1135029716073300092),(1512,127006747828393),(1513,9445881516150924902576),(1514,6567824606745649446964),(1515,77075810226508335091646633),(1516,141304359002224),(1517,141295700902000),(1518,990910129817288852),(1519,1153060609606778989),(1520,572024229395554336),(1521,57181114851336),(1522,3099287204209620992004),(1523,22542136057876),(1524,468427692124086289),(1525,1040435979809603759),(1526,247720521641435143),(1527,468396903785209861),(1528,631425591586668718407550746814),(1529,2029367050631890780169),(1530,122604070346814),(1531,990909030104334517),(1532,990910129817288885),(1533,105011884277854),(1534,69826370846779),(1535,57180309553157),(1536,8892262985418631422092),(1537,4169432591649823129647),(1538,104465887019047),(1539,923346238124064922),(1540,4132561614353581310013),(1541,15053047628335000698926),(1542,76473450268042321884119180),(1543,1139515171947372722),(1544,68725651497020),(1545,1085494518957400239),(1546,1148548762098712766),(1547,9445881521098123042988),(1548,122060220833990),(1549,752158315127275528),(1550,68725584339012),(1551,1139540462862303419),(1552,3837386668332527419400),(1553,139105066926284),(1554,131400163344478),(1555,140203907670182),(1556,1153060609002537147),(1557,13221298184),(1558,9408961006405741690977),(1559,1153061708514443436),(1560,9445881516150320767157),(1561,1824027674583752780),(1562,1783495277937418316),(1563,1121517267924459673),(1564,14967038156),(1565,1148557009912430780),(1566,7423673909982550660257605573017646),(1567,9408965499558397796542),(1568,1080987069898653895),(1569,1130504673687797908),(1570,1040453574143295654),(1571,9297978721614351212598),(1572,68726725247067),(1573,8523413684433464918150),(1574,1040432681274745001),(1575,1080995317645164735),(1576,1040453574210543748),(1577,132503634845865),(1578,8117490733720645304465),(1579,9445881522748665798861),(1580,7674638264415596716172),(1581,8892267488468502978700),(1582,1153061709118554287),(1583,9335043388883304874129),(1584,6493974569610130817159),(1585,140204444623064),(1586,1144046262788169902),(1587,57181114851396),(1588,2990405),(1589,463901001544548359),(1590,2089231806845254059076751080964100),(1591,468430992672694351),(1592,936845489315389576),(1593,92918531629193),(1594,8892371092702020165801),(1595,5172564151737207253092909745405990),(1596,1148554810150936802),(1597,1153058408234393753),(1598,1148554809278136473),(1599,14965989458),(1600,9335065929974743072916),(1601,123709488251033),(1602,13154680941),(1603,132504910069924),(1604,65288783485265699161669767),(1605,7969961814929762754695),(1606,122602056810576),(1607,124255820685381),(1608,8486475169637500248198),(1609,1035946675981140102),(1610,62129319985231),(1611,10847144917140509089798),(1612,990912328840544404),(1613,468430992404308006),(1614,455617247499303321650634432599),(1615,140202632241263),(1616,132506319233197),(1617,1080956277666684968),(1618,140754468642997),(1619,626464158657640977000998150292),(1620,1121527164602957921),(1621,15839584420),(1622,140204444623032),(1623,828750302635237509),(1624,15839584452),(1625,118761685950662),(1626,127006882062471),(1627,139104932995256),(1628,88859811269309687924940806),(1629,136905171460193),(1630,414377900465627161),(1631,572019281391935567),(1632,1842020078028251140),(1633,28413077566733106960080900),(1634,161084493905996),(1635,990910679573217349),(1636,1013430876867567764),(1637,508963937061117969),(1638,9445872506202488479932),(1639,62129386496017),(1640,101167352160429),(1641,563003285842878496),(1642,52232909922324),(1643,137454457340082),(1644,990910679573217413),(1645,7268863942938726662278),(1646,9445746397716005191833),(1647,549493036112338997),(1648,136904700715105),(1649,57180308963333),(1650,1076482369484349600),(1651,1315084628981489668),(1652,8302034753247350751377),(1653,999912929481842848),(1654,1085494518957334694),(1655,846776247090618516),(1656,9445881521099398504670),(1657,9445881514501254799550),(1658,9445881516150522241214),(1659,9334881264245931319444),(1660,7969714099905478066244),(1661,999914030134444192),(1662,66525017219080),(1663,1067452079008948356),(1664,9408879933364501004454),(1665,1013423728363954336),(1666,1153061708313141311),(1667,1153061708514320574),(1668,2140029502325107499012),(1669,1153061709319774389),(1670,1139548159443837116),(1671,118761685926095),(1672,1148554808607285455),(1673,990895282047778849),(1674,75564874335436931207626906),(1675,1148557009912316094),(1676,972894631594926228),(1677,9408879927867479834831),(1678,8302007727800557535380),(1679,999917878962151559),(1680,76775645023140106882039943),(1681,136905372737752),(1682,136905372737751),(1683,139104396001444),(1684,8744680027829260558468),(1685,1153045214564942040),(1686,1148555910400819431),(1687,1062973769558466741),(1688,77380661420845722727334094),(1689,118761551241352),(1690,999917328870793351),(1691,1139529467276443801),(1692,139102651064473),(1693,1153060607593439420),(1694,138003609223383),(1695,572025879736934462),(1696,990910679572709523),(1697,138554573168781),(1698,15503753380),(1699,8302025743848535875744),(1700,1139534415481462938),(1701,1013428677710069908),(1702,1153061706366836926),(1703,1013431976714764496),(1704,1135039063399170237),(1705,9224385468831423414426),(1706,122060489294039),(1707,122604070223934),(1708,65592084914379326806704292),(1709,8892253978219376681096),(1710,139104395993269),(1711,1153054011597381808),(1712,9445818463005751771311),(1713,9445881516149381390512),(1714,76775645023140105271230630),(1715,14698610903),(1716,136903694672025),(1717,1013428675763445908),(1718,140200014921894),(1719,140201894011046),(1720,1139543211977179324),(1721,140204713058524),(1722,1153058408100200601),(1723,1148557009039925468),(1724,1148557009039925461),(1725,1040432681274720425),(1726,7859141737249454194841),(1727,972885833756647557),(1728,136903493345433),(1729,1139548160517439581),(1730,1837521980522930254),(1731,98967322140813),(1732,10773137257317103992836),(1733,100617462030484),(1734,6826115028381251993623),(1735,1148550408278778001),(1736,84122639941766),(1737,1144046262788145329),(1738,9408979015306290381007),(1739,77380587593334832286630057),(1740,5839167510),(1741,1837528577726980174),(1742,1148550411634393254),(1743,38386715538020300621275180),(1744,140754200305877),(1745,423386199433338905),(1746,9335174030110164943016),(1747,3320796782121629925382),(1748,127006882062505),(1749,57180846424141),(1750,563017031214760013),(1751,4169428084752600719385),(1752,1139540462862188716),(1753,1842018980395655174),(1754,563003285440069692),(1755,1842018978516606982),(1756,131956831363177),(1757,9445881522748464226476),(1758,1040455223477985427),(1759,9445872513898734149806),(1760,2535603286540910613948541442342918),(1761,563017029805056045),(1762,815249400767217812),(1763,572024230469156911),(1764,1013431976379072665),(1765,1017926228882333860),(1766,1764713253186827332293595865694212),(1767,563000534513369133),(1768,131957436235919),(1769,47834259185671),(1770,572010484829167638),(1771,8892402629995449065648),(1772,121504558719036),(1773,1148541614467629209),(1774,130306959974522),(1775,950360688592978068),(1776,954875284410507429),(1777,139103388999853),(1778,1148557009375518910),(1779,76473782525632611971645460),(1780,59930363691085),(1781,9408911456363406213310),(1782,1004372544080191591),(1783,140204444491960),(1784,572025879535558743),(1785,2576118585124475645575046105284614),(1786,468422195505823751),(1787,1085497816552874116),(1788,131406002446470),(1789,490925898380771374),(1790,468425493705162760),(1791,1148554810352263394),(1792,136903694672041),(1793,1139548160853287132),(1794,140754199961769),(1795,1153061709319676092),(1796,1062976520485282005),(1797,1130524467044843668),(1798,7674633757517434527889),(1799,1153060609002741948),(1800,9445746396616225054880),(1801,38386900045998382567800838),(1802,37480131907821365780660300),(1803,1153060607726960694),(1804,572010484829118496),(1805,1126004373065261239),(1806,4612122914324513988628),(1807,81917173448740),(1808,1153060609606910157),(1809,1139547611097366716),(1810,9445872508951267483824),(1811,1139534415213011092),(1812,9372026980360896495785),(1813,4095668111361614233652),(1814,1010197458956893768208167018518),(1815,3837386660635610390535),(1816,1148557009174143198),(1817,463901001544704022),(1818,140754468692149),(1819,139104932995253),(1820,123710025187532),(1821,22541666271252),(1822,391843406902665236),(1823,121510263562405),(1824,1062973771706171589),(1825,5838675987),(1826,5192910944804581875748044407046296),(1827,33539064520742),(1828,391843405828882440),(1829,1148557008368713906),(1830,9335137992517053178016),(1831,54432000286740),(1832,6789226070776663449735),(1833,4649011904371877331020),(1834,30239120080915),(1835,47832447107091),(1836,563017029335531597),(1837,136346421878869),(1838,1918569481602930360324),(1839,490925348289396781),(1840,77380144799411771899764896),(1841,1148544911861473446),(1842,9482775003198496850098),(1843,76473450434700800018735264),(1844,1148557009912447198),(1845,563003286044188752),(1846,999899734268543136),(1847,1148541614467727558),(1848,9445818456959444689056),(1849,508963937866604583),(1850,307043285955930541509908742220),(1851,69826371084375),(1852,1013431972284997774),(1853,6789226038337043488831),(1854,382838957635182617),(1855,123709689569425),(1856,140204712927415),(1857,1153060609606779053),(1858,1022438075987951764),(1859,53332622811168),(1860,139104932995288),(1861,29319771904421380357472300),(1862,121501874036756),(1863,9187559531922454118424),(1864,1139547611097129129),(1865,30829305680793252013326340),(1866,191870819483724),(1867,1071983717256716454),(1868,130857387352233),(1869,628946386445504106124769886382),(1870,17531416839961858464342022),(1871,508967238012510256),(1872,4058752127205888040982),(1873,572013781216305199),(1874,122060287959187),(1875,828759099802173573),(1876,1153060608667254963),(1877,1067474069577007252),(1878,100617462079641),(1879,67103352950413652806238343),(1880,3542193746401240399948),(1881,8191327264457878454404),(1882,18135842874295424141901830),(1883,4686022496006420889679),(1884,69824827506767),(1885,1040455773166313607),(1886,1918569482702643314692),(1887,1783478785128718412),(1888,64685132304258521911074982),(1889,1121500773102223529),(1890,824258249557745797),(1891,9408965508355497320620),(1892,8744770122914773704864),(1893,76775312905162494016037030),(1894,391847256133115929),(1895,572025878663061566),(1896,117661570228361),(1897,130857387704455),(1898,459421593857802316),(1899,1040453574143393927),(1900,71939609680763667063554182),(1901,4095641109555126394930),(1902,463904850171043881),(1903,382835107062530056),(1904,37783101318059662709833774),(1905,463901001746030614),(1906,3800421122591875735577),(1907,3837386668332997222408),(1908,116561924366485),(1909,391843406701338646),(1910,549493036447842323),(1911,1787996129121157170),(1912,617055278336606225),(1913,828755250907390085),(1914,423386199232012307),(1915,9445746397715535364256),(1916,47832917008409),(1917,9187491977934352736390),(1918,8191327264456402460838),(1919,1328595429071634469),(1920,855784545857093785),(1921,69825297309758),(1922,3837386689776091324457),(1923,161082346160172),(1924,68726725238869),(1925,1153061709118447799),(1926,6789226069124912496723),(1927,468400752277356569),(1928,201764276387884),(1929,126457663250599),(1930,279808000370424894123485380652),(1931,69827377856572),(1932,572019281593294880),(1933,116004651442196),(1934,257522661627019228698657210372),(1935,495453140528382039),(1936,572019281593335895),(1937,382843355748802585),(1938,69823768117495883099472025),(1939,126457663250575),(1940,2089231806845364757556692634509333),(1941,17531453733450004876681220),(1942,810742502202318997),(1943,563003286044237904),(1944,247715573369307155),(1945,68723436593188),(1946,572024229798330447),(1947,572024229798355023),(1948,3099363781346339233798),(1949,200664764760108),(1950,25993897608793307228454916),(1951,382819713698390024),(1952,468427692728123400),(1953,222657547345936),(1954,562996686625349657),(1955,549493036112338963),(1956,4685981958660092977200),(1957,468418346275381273),(1958,3837206520499544596488),(1959,143617668984422448746939432964),(1960,4686026980362446815276),(1961,68726725271643),(1962,15053106176229332729888),(1963,68726724976693),(1964,104465887043753),(1965,27203708975711765798461486),(1966,4169459613797343174701),(1967,508967238012370989),(1968,59930363666500),(1969,436895898468458528),(1970,391843405828792327),(1971,139104127238318),(1972,999896435800670350),(1973,30829748429675369062522886),(1974,1148554809681133743),(1975,309519165997571786765207502926),(1976,4612235519711716900941),(1977,57180980633668),(1978,4612194985665400275021),(1979,563017029469773901),(1980,116561924366483),(1981,508963935651946513),(1982,972861642084851847),(1983,91816603746407),(1984,121510263562372),(1985,995365344221339735),(1986,554003234286264358),(1987,4685981958661636603942),(1988,27203967239144241109311494),(1989,4169432579004298559535),(1990,14647106637931078631428),(1991,468430991934283783),(1992,468430992672546863),(1993,116561924366473),(1994,13221568616),(1995,563017030140862524),(1996,50583239294981),(1997,4169432579004164341805),(1998,91813382119477),(1999,14647097629632178044934),(2000,391835709247488007),(2001,508963938873499696),(2002,468412297619251205),(2003,1842020081853472772),(2004,1017930077240066180),(2005,311979932732338774043544043524),(2006,945855439496757395),(2007,124259042361476),(2008,828761848916770969),(2009,1148550411634614455),(2010,1148557009375518903),(2011,68725584339004),(2012,139096677417014),(2013,727940178934492589958258294790),(2014,558479892791304238),(2015,2576173062949496708950326680076364),(2016,76473265944723366846775390),(2017,99516943417398),(2018,46734747271173),(2019,4058752127208773836847),(2020,29319956398883712532529156),(2021,572019282063188066),(2022,50583374045252),(2023,563003285574426692),(2024,1819484489450373164),(2025,1040455772025577607),(2026,9261094287950891442270),(2027,468400752277233669),(2028,1076490610653593680),(2029,75264155549540376290009168),(2030,4021858607171692167176),(2031,127005942538412),(2032,69825297080375),(2033,891803995416363143),(2034,69825297096763),(2035,140203907670214),(2036,47834259185683),(2037,906210194089666828644727259214),(2038,1783487578738401321),(2039,1783494178157273166),(2040,1148518522240204966),(2041,16980353120),(2042,1992356458997481521156),(2043,38387232159454799996559401),(2044,9335119953376042066052),(2045,77380661294670157846077481),(2046,382836208453361669),(2047,1153058408905506969),(2048,563000536124137532),(2049,68726725247027),(2050,141304224686176),(2051,4685909891720541560857),(2052,1010193228048634083570570797104),(2053,2292169807571370176393482675994628),(2054,57180846399556),(2055,4575283472122610491436),(2056,141304223744096),(2057,1148557009174118454),(2058,9408965499558397722799),(2059,1153061709319749686),(2060,689131017068421252),(2061,57179168382983),(2062,140204444491992),(2063,9298240001319225622660),(2064,139103322218702),(2065,3837283092687386517525),(2066,9445872513900009455807),(2067,139104396042404),(2068,140204444623079),(2069,8892371099299224060073),(2070,9335183037310157815977),(2071,13745371906055),(2072,9371986438618468507817),(2073,9408915964910768808070),(2074,77078245453459833969164448),(2075,9482774998797631545513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613086,get4 s2613086 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613086 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b7a81cc1db0f69 0x7c4954adf8616 0x3b0e1b38ec2a077 0x115281ec5d11555) (w 0x2b0c007503f9b4e 0x290e521857ca083 0x3c1e6807112e1 0x18f415485790aee)) (q (w 0x12455750439ca2 0x7ae12e81ea955f 0x4b2822c44519ad 0x61c038806b1296) (w 0x722469c49f11a6 0x234c41241c99b4e 0xc0f688ad1cb6 0x136c26988f8915b))) (q (q (w 0x67400f845491a7 0xd6c823c6e50e2e 0xcfc1a08ecd1412 0x40c81f504990fa) (w 0x11dc289851101fe 0xc0481888271566 0x1b34414842f08de 0x20bc329801901a6)) (q (w 0x4124407503f8d86 0x1f4c41780d3207e 0x7b42178e5b0d86 0x22b645688250032) (w 0xc45688b310bd 0x40fe1288b9e915b 0x412e766904985c6 0x22b279dcf3b0b69)))) (q (q (q (w 0x103c735504d94fe 0x3c0d190429cd7 0xdc446c89010552 0x722821c8b70d82) (w 0x11cc217850b0a0e 0x203c0848107085e 0x237c3e98d992086 0x22b400c81ed0006)) (q (w 0x32f472d904d105a 0x64217882d09ae 0x107c1c441c9915a 0x27c61b589f0915b) (w 0x38a4821c36d05ed 0xcf443e504d83b6 0x41461208156a09f 0x40c2791c3771e45))) (q (q (w 0x72470250538602 0x3ffc3e950559cb6 0x7240f6800311be 0x14ac6954fff9cb6) (w 0x416609f8156a0af 0x3b341718251208d 0x21f419f83411412 0x41544078297020a)) (q (w 0x3ffc06981ed085e 0x28a27ffc82d0032 0x237c3244a2986e2 0x396c0e481ed0006) (w 0x10bc41284d7197a 0x664168fff0032 0x268a0e4c4190bf9 0x25aa65ec2970326))))) (q (q (q (q (w 0x1054306496b8396 0xd141ad8748882b 0x231627c88c48e93 0x35827ffc33d02bd) (w 0x35861a5899118a6 0x35846148c531abd 0x33b41124c298b72 0xd9c17b863d054e)) (q (w 0x358611787449abf 0x171c52150478632 0x22c472d4a43834a 0x143445e50558032) (w 0x415400c866d1cb6 0x396e20883a08033 0x1dfa00cc019118d 0xc04325477f8812))) (q (q (w 0x416e4c8868ea0ab 0x3b3252ec0c114b9 0x64324505d86ae 0x415625190548033) (w 0x21cc282905d0d69 0x3094654505d8cbe 0x7b46c68d98984b 0x6600c83010c86)) (q (w 0xe2277fceff039d 0x35144c587b50012 0x28241718193036e 0x22160cc8884a0bf) (w 0x159a7fbcff708e5 0xdd2830c3ed07ca 0x418e2fa83f307ee 0x41961378951156d)))) (q (q (q (w 0x419e2fd826904da 0x49c83189291b4a 0x11bc29e8cbb0c8e 0x6416a8695055e) (w 0xccc4125069904e 0x8f2834c64920d2 0x3fdc834423d867a 0x6421787d30fd2)) (q (w 0x41a62088b089fef 0x3fdc3e988a7101d 0x3fde29c8964914f 0x1ad4835c3571db9) (w 0x3fdc2f883f3104e 0x1fa432f8303101e 0x2d6a7fbc9290032 0x1ace32f86b307e6))) (q (q (w 0x197c3478ff7122d 0xdcc63f8b5a922f 0x245e21789171322 0x12ec35a83310c81) (w 0x171c1d982250972 0x197c474842b0d1e 0x245c4174ff79322 0x1f4a453c8a70fa6)) (q (w 0x419a453c8a7150a 0x37e46254917a0c6 0x22f44c188b0950b 0x245a453c66d114e) (w 0x5e402e491782fe 0x11bc22389b080bb 0x15dc27a8a2a9363 0x419e2dc8da51962)))))) (q (q (q (q (q (w 0x3eec0fe87271fd9 0x28240f8811ea0db 0x34c082829705c6 0x41c613482f4a0df) (w 0x1fa282ec10520b9 0x41be00c88a720de 0x3a32839cab3104d 0x9244c84e8d81a6)) (q (w 0x26441b786b2a0eb 0x20a445f8af31252 0x3fda359c65f0cda 0x15c465d85f10be6) (w 0x1714494868a917f 0x197c80b853907be 0x41bc4c188bd105e 0x18c76f4ff78cda))) (q (q (w 0x144c28880a2a0df 0x41bc08180ff118e 0x6445387e900c6 0x38c47f990248147) (w 0x22c4439850516b6 0x20bc32f8ff7104a 0x4147dc48738146 0x229c7fb80a310e6)) (q (w 0x17d460d85928147 0xecc0318b41104e 0x89417e880f0b8a 0x198c0c9823f059a) (w 0x288c34986350c72 0x1fa44128ff3125e 0x31c71b88290032 0x1ff44538e3506a2)))) (q (q (q (w 0x229c71d89830146 0x283a00cc0190fd2 0x28fc588836712ea 0x21ce082880f05fa) (w 0x28c3fe88a70032 0x405c29c89288033 0x19ec59f48c79b46 0x19ee5ad837312ea)) (q (w 0x19ec28288c71205 0x197c05187fd114e 0x22f200cc019105e 0x64458866d1baa) (w 0x28c3fe88a710e6 0x28e29e89b08033 0x32ec6d285e71251 0x16ac2d28829104e))) (q (q (w 0x190c324830b11be 0x19ee15787d30032 0x20a400c85ab0fd1 0xb5448b48738d8e) (w 0x32ec34a853d08de 0x229c829880e914f 0x1b1c34a846f10e6 0x231e2ce8826914f)) (q (w 0x19ec3638829114e 0x264a33dc7d30032 0x209c0d485711422 0x20a42d5859d0fd2) (w 0x209a453ce370612 0x16ac2d288292052 0x22f4417864911be 0x1f4c45387fd0cf6))))) (q (q (q (q (w 0x64321866d088e 0x19ec08980a28cf7 0x229e1f98e6c8147 0x17ea481c1e120c9) (w 0x229e1b38903114e 0x414c2868da3101d 0x28c439869508de 0x3692051c67b104e)) (q (w 0x1fa42cf88291d1a 0x6433d80a3055e 0x41546c68dd490e7 0x111c324887303da) (w 0x44c29e864308de 0x290c76148738cf6 0x34c2179007101e 0x20a42cf87e90cf6))) (q (q (w 0x6405188730d8e 0x20a42ce80a290e7 0x6443987fd1c6e 0x1ff482e880e8147) (w 0x11bc223891920aa 0xc32439c1130a7a 0x167c4148e370d66 0x22fc41388730fd2)) (q (w 0x28c45e882f0c92 0x64336867b0226 0x20a471b90668147 0x19ee2b881ed0b56) (w 0x15c4237844720bd 0x1ff44078d8d052e 0x19ec3f489191c0a 0x1f4c3248643088e)))) (q (q (q (w 0x22c43238825093e 0x229233dc0190146 0x203c069887d047a 0x20a448c8e050ffa) (w 0x209c2d2859d0fd2 0x209424f87d30cf6 0x6405188b10c8e 0x28e71b87fc8033)) (q (w 0x254211ec0950449 0x3fe42bc467b84de 0x17cc2c946b38aea 0x240e0d4902690e7) (w 0x165248bcd650b29 0xba444482250cf6 0x339c43e467b854e 0x179c1d9492f9412))) (q (q (w 0x89450288729327 0x26c62d0882690e7 0x89450285f50b25 0x283e33086630766) (w 0x20ac511c5ad0005 0xa1c30f4a438032 0xf0c6d885e91623 0x15d40d583890796)) (q (w 0x209c2b8880d1a4e 0x16e452187e90b42 0x644158003088e 0x2d6e2d388289487) (w 0x6441580031486 0x290e276868e8033 0x1a4c60dc5c10449 0x1a3c31a86631826))))))) (q (q (q (q (q (q (w 0x170411b861c9acb 0x2ac61448ab09b1b 0x8920a1c1430995 0x8d43124da39c36) (w 0x15c47208cb09bab 0x38c600481b49c37 0x37565468dd50aed 0x390654682350aed)) (q (w 0x3a3633084ed0d21 0x892465c36b1195 0x3b0e31a86631826 0x5527fbc36702e5) (w 0xd9c5f54245848a 0x18d43288c2497d7 0x36ee2f98dba984b 0xa4a7fcc505176d))) (q (q (w 0x98605880a904c2 0x3f7c1b3863d0cf5 0x19ee181812c8527 0x368a7b3c6631ecd) (w 0x368e34885c706ce 0xada710c5c51c41 0xd5c5605007910a 0x414e0278120a04b)) (q (w 0x1a4a82ac0091509 0x3d9e4c8868f1ece 0x1aca82ec1e12085 0x4196004905f8712) (w 0x164c2c881e50725 0x1c2452050678bf6 0x8ec2bd47098b8e 0x33762828cdca0ef)))) (q (q (q (w 0x3a7a83cc053139d 0x6c4520507b8b56 0x41fe2e78e9ea0fb 0x2b32840c4f91ecd) (w 0x174c78a50838be6 0xdc44d28a629e2b 0x42160ca82b6934b 0x1c247b3829317d5)) (q (w 0x3a451d42938ae2 0x2fae31c8fd49477 0x131e06184c70889 0x3f5615389a10676) (w 0x7ea843c3771255 0x9bc76c508980a6 0x27ea76cc099012a 0x124452c49fb8542))) (q (q (w 0x3b161508ec494b3 0x3132845c2ff1201 0xbfc7284c4d85f2 0x38963658e249ca3) (w 0x3b9a58cc59b1631 0xc0481b4ee78b46 0x3c962928f24a11b 0x3b62831c5f120c5)) (q (w 0x5fc12b4ed984ce 0x26ce0e389b284af 0x2ff2002c0051971 0x18d45074cb986b2) (w 0x3eae18c8faa941f 0x329a47ec35111f9 0xd4407c82d309fe 0x2e3e0c08b8e994f))))) (q (q (q (q (w 0x33da792c4951e49 0x37438e4cf785f2 0x368e4c88da28e3b 0x25a2847c3e50b21) (w 0x214a4b4c40900b6 0x306a848c5ab0b4a 0x264434786930cc6 0x424e02f81229837)) (q (w 0x297284ac5111b4d 0x76c54c4a5d827e 0x425e31c82f69533 0x39b284cc2330c11) (w 0xe7a84dc3671616 0x25a62d5839b12d2 0x5ba788cf110bc5 0x66415d509d827e))) (q (q (w 0x14e41b99014a13f 0x1b6036812aa02b 0x42862b885f118f1 0xdd2851c41b0acd) (w 0x38843d44f699ed2 0x1fbc2d188488f53 0x328e2d68ca2a14b 0xbc2853c3c30711)) (q (w 0x254c65550a98c7a 0xbfc45b49538ae2 0x42ae17f8c74916f 0x1af461381ff0f65) (w 0x365a0ffc5b91956 0x1ece36585b909f2 0x205a856c5a11091 0x2dec11250af8b42)))) (q (q (q (w 0x18d43474b7b92ea 0x18f41538872a163 0x76c1b482ef2167 0x42d61368e2885df) (w 0x201a85bc5a71031 0xa6c15d50b98b4e 0x42f60818474a177 0x128a85fc6c91b41)) (q (w 0x3a242dc8da51c12 0x38246d08e1a9c13 0x382636385b91b4a 0x386e2dc89531ae1) (w 0x43062b887091fbd 0x209283fc5ab20fd 0x19b445988211b42 0x13fc45f8292a187))) (q (q (w 0x42fc237812302ee 0x64861880f1042 0x31947208b7c917f 0x87c2e3807f20ce) (w 0x1efc0bb88a70ae2 0x22f428689cb0246 0x203c03188bf1176 0x1fa4336846f1052)) (q (w 0x430c65d8821217e 0x1f4c2378e090032 0x2794016846c914f 0x229c41548bf870e) (w 0x20dc7da883c914f 0x2df62868bea9397 0x1ebe32f87af1145 0x1f3a632cbe70fd1)))))) (q (q (q (q (q (w 0x13fc86047cf83c2 0x6441083151f6b 0x419e453880f0c86 0x368a860c0191041) (w 0x1d6c178821f0c72 0x1a423adc643062a 0x2df47ef89910b82 0x87c1b886d5105e)) (q (w 0xc5429e8fdf0eb6 0x190c00c882109fe 0x41b414c82ba8eb7 0x41b614a82f696fb) (w 0x203c453875b20cd 0x3f7c10f90808eb7 0xc547da883320cf 0x6647dd4fb58c86))) (q (q (w 0x171c615857a9f77 0x16a45be81930ae2 0x3ed48028fdf1052 0x642bf8fa10eb6) (w 0x190c18a8c650232 0x57a3adc7fd114e 0x38ea453c07b01ee 0x1d6e40787e90eb6)) (q (w 0x14a45bec09302e5 0x5cc1f380ae9857 0xe042bd43e78126 0x8a43074c658b8a) (w 0x1d6c3e94e3b8462 0xc048468eca8eb7 0x364c1074ecb83b6 0x97e12f82249f6b)))) (q (q (q (w 0x164c3d3905d1589 0x76c34790b10c72 0x425c5038592a163 0x170434886350ca2) (w 0x203443950c39abe 0x2792862c63d054e 0x35b2863c5710356 0x222417b50c5a18a)) (q (w 0x21e434e83570b9e 0x432628689590c52 0x76c86490c5105d 0x3ed2862c75b104a) (w 0xaec3d3819307de 0x76c14a863d1112 0x3ed457b90389f6b 0x3a627dad04d0c7a))) (q (q (w 0x53423550b5a16a 0x9bc2c6816b079a 0x18fc4448ea90f4e 0x26441b3905d0c7a) (w 0x13c40ed818306a6 0xbdc5038d8c8b1b 0xae414a862b1abe 0x76c3658d65067a)) (q (w 0x6441084f11f6a 0x14f47dc846f1d02 0x23143d78dba8f4f 0x1ff2462c4f10d7e) (w 0x203c862875b0f4e 0xda415382f68eb7 0x281e0ed90c88f4f 0x3bfa6c6c2990571))))) (q (q (q (q (w 0x27bc18c825100a2 0x23cc17082e31c92 0x1ff46ddc105052e 0x3a063ad81ed0afe) (w 0xa5c4798bf31b75 0x38f43f24bf3820a 0x15fc7408e4917e6 0x394535475b8eb6)) (q (w 0x1d6e3ad87d294d7 0x416a5f9c10908f1 0x3a065278e4989fe 0x165477fc3e50765) (w 0x19842358a050702 0x3ed62b886370cc6 0x2a622c6c58d1035 0x169c3034a998ae2))) (q (q (w 0x431654c8818a0b7 0x431482d85cf0b25 0x16bc1a58a050b1a 0xfec7da868f0d16) (w 0x15c438486950ace 0xfbc1d9434b89e2 0x28141c085950b26 0x18dc331866108d6)) (q (w 0x60c1a5458d8ae2 0x1d6c06387b30697 0xd4c6af4fb58a0a 0x359627f81db1aca) (w 0x9bc8588a330525 0x359474c8e29216a 0x14147da881509fe 0x425a149c69508de)))) (q (q (q (w 0x2392519c65117f6 0x225a472ce990b9e 0x1c241a5858d1c42 0x1d6c06384f10ae2) (w 0x239440a434b8f66 0x4202149c2930696 0xfec7a587e715ce 0x11ac1bb81830ace)) (q (w 0xd2e27886370c72 0x203a2c6d0671035 0x31c1a58e831fbe 0xeca1a5cca309e2) (w 0x38841d947e78702 0x147c3f3846b0c6e 0x31c1a584f10a52 0x13c470d434b8b1a))) (q (q (w 0x20943ad83150696 0xa4e00c88210526 0xd2e1498a07101d 0x18dc31f8ae71b45) (w 0x11bc25384ff1212 0x203c29e80c70b1b 0xa4c3ad834b062a 0x2a62149c0191042)) (q (w 0x239428281830d2a 0xa4c34a86d5101e 0x147c3f3846c8697 0x23960288120912f) (w 0xe3c04b81e5008d 0x1fc3f3800f00ee 0x57c535846b010a 0x264457786370cc2)))))))) (q (q (q (q (q (q (q (w 0x1de0c18b1f1b46 0x1dc2a88529112d 0x1a5436a84f9018e 0xa4c40783150eb6) (w 0x1de00c88210696 0x18ec67689912185 0x76c27f84a71212 0xd2e00c883308de)) (q (w 0xc5400c858d1065 0x17fc36587750696 0xa4c3ad80c700ee 0x2424216895880ef) (w 0x14f4063846f094e 0x1d6c00c80771042 0xa4e1db839e80ef 0x23921a5c10320a5))) (q (q (w 0x784519458d8206 0xddc2d3839e912f 0x3d946e9842d08d6 0x20844148e9309fe) (w 0x6476682e306b6 0x261a472c297020a 0x28ce27f8661087a 0x3fb40fe811b1729)) (q (w 0x6fc2d488850dc2 0x3b3417183591052 0xa5c08280c711ca 0x15fc41580c9019e) (w 0x276c3d9882491cb 0x13fc70d88248f67 0x2a6428684789533 0x41400c88210f66)))) (q (q (q (w 0x1dc3ad87fd11ca 0x1ece0ca8dcc80ef 0x203c472cecb1c09 0x209254cc07708de) (w 0x2fee03b8ae7a17e 0x33862868ce111c5 0x368a6b2c1151e31 0x432461281e109fe)) (q (w 0x35946704c258a1a 0x1dc3ad8c251032 0x1dc2378e0917f6 0x1de00c88211532) (w 0x208403b89db17f5 0x290c1d940778032 0x2094462882e9487 0x1eca462c077101e))) (q (q (w 0x409476647b3852e 0x2094417865f0d7e 0x415a462c8c500ee 0x20cc25286bf09f2) (w 0x6423788c5107a 0x197c74048c580ee 0x1e8c6cd8fea9533 0x1b743758475138a)) (q (w 0x319c6fa81170236 0x11b4216837716ae 0x169c20784a71212 0x32406780c708de) (w 0x20ac41484ff0a7a 0x1d6c03b88c50afe 0x20ba3adc0191042 0x1af454c48c580ee))))) (q (q (q (q (w 0x20425fdc75b118a 0xd5c28288991396 0x197c35e8de519e2 0x1d6c2ff8bfb107a) (w 0x39a23adc0770032 0x2a6244cc5f10a72 0x23163ad88c50d76 0x22644c8842b1485)) (q (w 0x20f435d865f149e 0x1d6c03b8019118a 0x2a2215c7fd00ef 0x1323adc02b004a) (w 0x10d423a404d8826 0x1f4a462c5111133 0x1bc406c49cb8856 0x6c15b46f18db2))) (q (q (w 0x10dc77a4a438de2 0x2fee0c08c5e949f 0x1bc47fa843708e9 0x338605986f0984b) (w 0x35961ad81b912c5 0x158a6f2c0ed1395 0x16641fd87e707e6 0x4ac024803f0746)) (q (w 0x126c236837703ca 0x23ae17f88ea9beb 0xe3c2cc83f7008d 0x1e2458d8df4808f) (w 0xbfc46d88291946 0x2c6e24d82d51912 0x64441487890f7d 0x946bf812b11b6)))) (q (q (q (w 0x13c416a8b1b001e 0x10f421f863b0c7e 0x126c6408377165a 0x20944e58de51056) (w 0x2a604580a88323 0x77403580470fcd 0x18ec6408387001e 0x126c596843d087e)) (q (w 0x6441878de51396 0x11c0768d6a808f 0x1ce2023c9cb0936 0x2dbc5278e2d04a2) (w 0x221421b81071cae 0x23cc4f7822f052e 0x2c6e0848b888323 0xea20c8c2970322))) (q (q (w 0x2dbc0df84710dce 0x391c5fe8fe505c2 0x23cc0cc819106b2 0x11c41d44191852e) (w 0x196c5fe82e10d42 0x2c6c44286e706b2 0x11c4124b2d852e 0x2e2620f83b2808f)) (q (w 0x13c42b58e1109d2 0x11c0c386cb0936 0x1ce460540479396 0xa5c52189ee89d3) (w 0x2b9c02388249487 0xf7c3378e48808f 0x254a605c65f18ae 0x18b42394c898b72)))))) (q (q (q (q (q (w 0x5ac26281729aff 0x19021f3c09107ce 0x18c423944c5887a 0x37d623085749bcb) (w 0x224436f86610fcd 0x224c3f346df9852 0x32ec65885e708c2 0x396a449ce890b72)) (q (w 0x17cc65d4c2980be 0x11ac06386189c0b 0x15ec796846a9c13 0x38a628e8cf09c37) (w 0x1b7a480c901001d 0x10f469b46df89e2 0x70449a4d378936 0x126c0c68e10926b))) (q (q (w 0x78c1c785989c5b 0xd5c5c94e498bea 0x41477c8b939556 0x369431a8d2e9cd3) (w 0x16e44488cb711ee 0x34be2168cc6996f 0x3652463c8c71051 0x141423c4d958a4e)) (q (w 0x2ada734c1051cd2 0xd6439b42018402 0x11cc16e88789d03 0x3f5a741cc9b08f2) (w 0x293c765c6f11f7a 0x2c6c2868d651fca 0x19b44604ef5852e 0x401a78cc4ff0bfe)))) (q (q (q (w 0xa5c58d8a4f06b2 0x209c6028c9a9e5b 0xabc6448f2d101e 0x23dc19e85b91d52) (w 0x224432886a106ae 0x1ff2602cf190a1a 0x30166028f19994a 0xadc58d844b1109)) (q (w 0x112e14b8a4f1e5a 0x1fa42d684ff1809 0x3cb61448224980b 0x24c0c280af046e) (w 0x18c03087d90f8a 0xe6c1cf83fb0092 0x429470483770fce 0x30143f782af1912))) (q (q (w 0x224433086630c6e 0x1f1465288028f8b 0x1f1670784ff180a 0xf7c60b4c059052) (w 0x395c3784c17901e 0xa5c58d8ee50382 0x2a6654c88269c13 0x7044f78bef1c11)) (q (w 0x383e1a887fc9c13 0x1bc254cce091531 0x6454c4e09949e 0x197c60b85a9067a) (w 0x383c45185c50f5e 0x1fa460284ff105e 0xd72451c82f1c0e 0xc964968ab3064a))))) (q (q (q (q (w 0x209a54cc65117bd 0x203c4e58315162e 0x16a432182af0896 0x3b42078b4c962f) (w 0x2c5c5efc82909fe 0x20a42d4833d0a1a 0x383c3e288a30fd2 0x2acc3148472962f)) (q (w 0x1f2620887c8980b 0x16a42258ef50321 0x225c4078f190a1a 0x198c5598225104e) (w 0x1a4c34785c70ca2 0x44c28680190cda 0x194483941919f06 0x13fc652868f1396))) (q (q (w 0x1fa4414850d0322 0x6463e288a3162e 0x2c62225c0f308d5 0x20923e2cab31532) (w 0x3a5427041918322 0x228e02b8cc0912f 0x5ca54cc05713c1 0x272c4134b178116)) (q (w 0x24b41288324982f 0x10d423943259f0e 0x152470c80191c2a 0x17fc5ed850d0a96) (w 0x381e29e81910cda 0x385634e82590bbd 0x273c1cd805b06fd 0x3866398875d081e)))) (q (q (q (w 0x3a5633689bb17b5 0x190c74a86950da9 0x381e29e81911c0e 0x142c2838e1917b5) (w 0x643368e070a1a 0x381e3f4853d0322 0x10362068dab0a99 0x19b4743850d17b6)) (q (w 0x16b429e81911c0e 0x16bc26f4e078fd2 0x183c0fe84df86ee 0x3a5613f80611612) (w 0x3b96398870b02f5 0x319c8348b4d080e 0x10b421a846b06ee 0x381c27f80ed08e6))) (q (q (w 0x2d3277ac7e90226 0x103c2a384cd01da 0x181c64f82249ecb 0x197c59c85af0b8e) (w 0xecc1b98cea993f 0x13fc0768a3317f6 0x38641da8e950f7e 0x141c2a18bdb105e)) (q (w 0x3bd4282850d0a16 0x64400c866d0fd2 0x33ae70381770a7a 0x11cc2168cc7073d) (w 0x19b45ed850d198f 0x1f4c03189d109fe 0x11bc67584a70fd2 0x33ae29e81910c86))))))) (q (q (q (q (q (q (w 0x33ac703c5ad0fd1 0x18b434b847899d7 0x24c53c4e1988e6 0xa2614483e694f3) (w 0x29421f3c41d0765 0xbec4ce4a51836e 0x3ed620383aa9deb 0x1efc0768e0d18bd)) (q (w 0x2d32706c4cd02fe 0x26447e04fbd87f6 0x3fae2e786110bd2 0x326c23981b71e19) (w 0x203c50388271e1b 0x1daa503c1ed11b6 0x18a421a87271e6e 0x33aa7fac4731c32))) (q (q (w 0x152c20883fb1c1a 0x2c445774e0d8a92 0x365c4068feb1f7a 0x230474188270ae2) (w 0x5dc33684ff01da 0x383467585ff0b72 0x281c4604aef97be 0x2bbc33684ff0bfe)) (q (w 0x281e7b2882919d6 0x2302577c1071f19 0x17fc286866d09fe 0xdfa588ca071183) (w 0x2f7e1d0839b002e 0x383675f8d978ec2 0x15346d58e83881e 0x2c4400c8829081e)))) (q (q (q (w 0x1af480b4b11940e 0x10dc7f44dab8a0a 0x19603286ef0dba 0x3a0c1df860f013e) (w 0xe8400b88c11052 0x7b400c8f8f0736 0x2c442a1811319d6 0x327c2ba46ef940e)) (q (w 0x7fc414839b06ee 0x33ac37788270ae2 0x281c58885430a0a 0xe8400b806483ff) (w 0x20ba032cf8f0736 0x7fe503850d03fe 0x203c4d29037176d 0x33ac0f688db1b56))) (q (q (w 0x2c440bb8a070a0a 0x1434417865f03fe 0x6c0ce41ff940e 0x2f6c60588288ddf) (w 0xe6a460c6950cda 0x41427f84771a5e 0x129c460840f0fa6 0x7fc29e864308de)) (q (w 0x181c1e08896940f 0x33c06486ea9623 0x2c46588854c9817 0x1f4a64fc50d105d) (w 0x327c4ea8d2f83fe 0x2f5c4ba4a07940e 0x27fc15082f9069e 0x327e17c8ca697af))))) (q (q (q (q (w 0x20ba741c9bb1181 0x281c67581ed1fea 0x305a741ce831d0e 0x206260bce8303fe) (w 0x1a5a5eccbd91ff2 0x48c66080150f26 0x142c5884697823a 0x1cb434b47938a0e)) (q (w 0x1a5c0678fa68d2f 0x141c5b087928d2f 0x404c2e78aa70d2e 0x643368dab17b2) (w 0x14145038ceb03da 0x14343fe882f1a5e 0x103c5884697982e 0x1ae435e85cf10a6))) (q (q (w 0x215c1b88bb70cbe 0x142c2838697102e 0x272c60b85050a1a 0x281c0ff80190cda) (w 0x1e4e503880e8d2f 0x314c0e981a90419 0x27fc17c834912ea 0x1e4c4148ceb0d2e)) (q (w 0x39c4804aa79376 0xbe44fd8cf706e2 0x2a9c286882f101e 0x1a5e34b8a0719d6) (w 0x240627f80f917f5 0x23066978daf1181 0x129c4718119198d 0x11bc0e98ae50b9e)))) (q (q (q (w 0x185c6d849fb8522 0x3c6398c71171e 0x317c60d80f701ca 0x20a427f829113f6) (w 0x14f4321882f0f7e 0x5e40bb81ff19d6 0x23043c98d2f0d2e 0xec39481cc8c2f)) (q (w 0x3e1c4718bab0eaa 0x13fc2e887c5064a 0x185c2ff882f0daa 0x7b429e86431182) (w 0x385a192ca0719d6 0x269230bc66d17b6 0x17fc41781770cbe 0x185e282850d0c2e))) (q (q (w 0x272c30b8325104d 0x1e4c34b8a0703fe 0x7fe6758793193e 0x169c42e43258b42) (w 0xc9619288268c2f 0xada182c3050fa5 0x1ff4507829710ce 0x20342ba81930702)) (q (w 0xc142dc85711956 0xc16407832519d6 0xc1408989030855 0x7fa182cceb064a) (w 0x272a0ffc30516b6 0x11bc19289032156 0x215a182c1ff19d6 0xda485a442b8b42)))))) (q (q (q (q (q (w 0xe4c62689cb2116 0x36a42b883ef101a 0x7fc18283251d32 0x6420ffc46f19d6) (w 0x386a0c8c1ff200a 0x60c7264305a0ee 0x18dc33083050fce 0x16e46b88e030c6a)) (q (w 0x1b2c652819109e2 0x7fc41241918322 0xeac43786b2860b 0x160c2c4856d0386) (w 0x28341bb83b707c6 0x174473b8a151c86 0x38b469b83b2864b 0x1a5e2788d790b8a))) (q (q (w 0x1a5c4178cdd1809 0x3ee2394c4f10936 0x1ca43e98935064a 0x209c65181ff1052) (w 0x1ca63f483050322 0x22fc1fd895d0d65 0x1f4c24d81870ac6 0x14142c1856d064a)) (q (w 0x209c41485d1180a 0x7fc3f487292022 0xc1427881911946 0xbda359cca5064b) (w 0x189c0db869f06ae 0x203c15085830b12 0x209c41485d1159e 0xc9435990110fd2)))) (q (q (q (w 0x6460c88ca303fe 0x2892192c5cf1a09 0x1a5c3e946b3887a 0x1ca601e82f68d2f) (w 0x2c623c9cb7908ed 0x741cf47c58452 0x21be7218f1c90cf 0x20ba460c1031555)) (q (w 0x7fc80883050d2e 0x2aac16e85888d2f 0x1b7a481c5d111c7 0x240c41449fba00a) (w 0x1a5c0ff819113f6 0x6dc7804903860a 0x20a440785d10b12 0x1f4c0ff819113f6))) (q (q (w 0xc1434b83571206 0x27ec56888289207 0xc1448181ff0322 0x1b2c36f46978d2e) (w 0x1a5e2d086968dbf 0x3ee2481ce69105d 0x7fc808890303fe 0x11e434d8aaa93f7)) (q (w 0x2a9e0828ecd140f 0x1b7420480590741 0x9440e687250e6a 0x160c2c486270d3e) (w 0x17441f188c11cee 0x390c4fd8aa71052 0x73618286df03da 0x20bc5eb8903101d))))) (q (q (q (q (w 0x7340ff90110ffa 0x3be2481c1910d2e 0x203a4fdc105140e 0x7344fd87fd193e) (w 0x36e40c886971206 0x6460c883050dbe 0xdec0e6c059073d 0x145c72987850dba)) (q (w 0x2aac23c843507ba 0x390c0828f8f0d0e 0x6460c888268a2f 0x11a34bc1e505ed) (w 0xb42023c19103fe 0x1b7e34881ff8ae6 0x1a423c2c313194d 0x39244ba8bd50ae6))) (q (q (w 0xe041c3800f0766 0x18dc31f843f087a 0x126c07988b91902 0xabc27885710cda) (w 0x240c32187849207 0xb540c88305008e 0x281e65280468f0b 0xa840c8905d12e9)) (q (w 0x1efc82e8900954f 0x2a9c16881931696 0x203c65188290542 0x1f4c50386cb0fd2) (w 0x64418280471206 0x1e1602380f90f0a 0x2bdc4448263041d 0xa8c0078a05044a)))) (q (q (q (w 0xd4436f4901854a 0x283c48080f917a2 0x3194278880d218e 0x1e1402385710352) (w 0x20aa023c191060a 0xfbc2fc41918d8e 0x425c24582690b1e 0xc1635a86b70c6e)) (q (w 0x192225fc4bf0a05 0x1922281c301211a 0x1b7e44482f50d5a 0xbd23c2c4932039) (w 0x168c2c149019e26 0x3bf41ab8d569207 0x179c5974a0785ea 0x25564aa8452941f))) (q (q (w 0x1b82449c6c71125 0x6e47a74aa7819e 0x1b847f786f095cb 0x14a467d85629623) (w 0x2e3e1df85b496f3 0x2ede63783d91afd 0x33c5728b5f05c5 0x79a5ebc2970192)) (q (w 0x2f662c98591008a 0x208a60bc4e51a55 0x31964108c5f808e 0x190c0c189891c89) (w 0x3cf2519ca3309ca 0xae401b8059052e 0x2082639c11d0246 0x28ce60b8a330936))))))))) (q (q (q (q (q (q (q (q (w 0x1f02640c04505ed 0x147c5194c9f80be 0x331e5d481fa9467 0x56c0ac80270111) (w 0x15e431d8482804f 0x33ae292856499bb 0x1a8a60bc51b182d 0x1aca67bc50f0bae)) (q (w 0x16741cd46b389d6 0x31041f4859099f7 0x1642620c3c3084e 0x472682c5f10716) (w 0x20a2695c1210026 0xbc2697c8251376 0x34de1b382f70406 0x1a4c348865f0da9))) (q (q (w 0x15e4012820e9aaf 0x1146134d718356 0xd048424d799fce 0x30967048c249aff) (w 0x36ae0d98b0513c9 0x114c01b801716a9 0x380e08e812308ae 0x2042664c0f91991)) (q (w 0x208a704c8130032 0x386e6328e178006 0x16da716c4131d29 0x3012722c7390f3e) (w 0x19547704e4d8a1a 0x2d9c23c4e838cae 0x14442394b679556 0x944b84f01886a)))) (q (q (q (w 0xeb41e18e9a92e3 0x8447288a969d37 0x23ae47582ff03b6 0x2a5e00c80471065) (w 0x15d21b1c53306c5 0x11ca78ec57919fe 0x403279ec435095a 0x230c28a4f4f877a)) (q (w 0x31be637839a9187 0x34327b2c5c50af5 0x35437e4d0d8a02 0x37aa37ec297019a) (w 0x3e360b983f107ee 0x16227cfc0cd1f3d 0x10cc2294fa78396 0x5b27dec0cd1f73))) (q (q (w 0x3fae244809b07e2 0xe527fac3f102e5 0x2c5469f4ff987ca 0x46c5818bdc962b) (w 0x2ebc1405005818e 0xde42d88876975f 0x18ac33882b8a00f 0x4036279846c8ce3)) (q (w 0x2b12809c52315d9 0x405e55b8593203a 0x15921e2c3c50ac9 0x13cc664502589c6) (w 0x10d428890bc9993 0x34c06484dd0dce 0xe4a3c0c781019e 0x3ffc33b5037a0c2))))) (q (q (q (q (w 0x246a7ffc5af1a86 0x14dc245491b892a 0x401e26d9006a0a7 0x418606580d10dcd) (w 0x16542c882690bf5 0x41ce2478468a0cf 0x2fda56dc0c715b5 0x369c2284bf7899a)) (q (w 0x141c23b8109020e 0x2b1a83bc4730a16 0x2b1e755857b0476 0x420621a8f5308e5) (w 0x421620785070a8d 0x2d92806c49b2019 0x18a423b508b835e 0x131633284c4a11b))) (q (q (w 0x1b7242cc5ab10b1 0x1b0c82b50a58192 0xaf64f682bca157 0xb324f6c4d710c5) (w 0x21ba340c6390d02 0x1532437c05900a2 0x42f620390b189b2 0x2852861c38b141d)) (q (w 0xfac0534a158b4a 0x16ec2ba43eb8162 0x43262858478a18b 0x41ca865c43b20e5) (w 0x41ce21d8031005a 0x1f9c866c4fd08c9 0x12e41f687e6a19f 0x434621d8c51090e)))) (q (q (q (w 0x434e2c883f30905 0x43561f783f30911 0x482610c0631841 0x2a9a86bc0510076) (w 0xe2c55e4aa78192 0x2ac0b180b0957b 0x29260288a4882c7 0x3c3a86cc33f15c9)) (q (w 0x5fc38e50db8b5a 0x55c54a815e8e3b 0x412682482e0952b 0x193a86ec3b706fd) (w 0xffc3bf464f8d9a 0x437e28d8d548eff 0x438620c86cd0ac1 0x1f9a871c497127d))) (q (q (w 0x13ac23350e58a5e 0x4036076900ca1cf 0x43a621f80e708cd 0x43ae1158229057d) (w 0x3aca240c5710901 0x1b145e950ed8a4a 0x34761c08d1c97a7 0x4aa877c49f0c9d)) (q (w 0x13ec23250f181d2 0xc3227dc7e70766 0x43ce3238649092e 0x17f262dc42318b5) (w 0x2b1474b45fd9802 0x10645c44e978f9e 0x3c9e1f88f26a1eb 0x15dc2bc83cd12e1)))))) (q (q (q (q (q (w 0xe4465949718356 0x2bfe57f8ca8a1ef 0x2b9287cc4c70671 0xd6c5cc50fb853a) (w 0x14d487250fd86b2 0x87c2d78a8ca1cb 0x9f430750ff8c0e 0x11481b51018b56)) (q (w 0x40de2b88b2f0b26 0x16442c980451399 0x25ce19c8972a207 0x312882c13d02a9) (w 0x130c32040c58556 0x11a205ec0bd090a 0x10ec05e846721a2 0x16ec65840bd8ae2))) (q (q (w 0x441e1d987e721a3 0x2f2884c1790245 0x433c1d9510b8016 0x443637183b2a19f) (w 0x443e02c80510dc1 0x44467f38d790725 0xb8c1708725192d 0x44561bc8456a227)) (q (w 0xfa41f2888f10fd 0x445e24b8d5490ff 0x120e247843b0905 0x31aa642cc850cf9) (w 0x18443474c6b979a 0xa9c69b51198d22 0x15da629cc53051a 0x14cc5da4b5d96ba)))) (q (q (q (w 0x6c22a4bb58bd6 0x263269bc19f06fa 0x3854350498d86f2 0x446e03380a89c2b) (w 0x151a84dc1812135 0x2b4a88ec50f07fa 0x250418c86751c56 0x3aea715c65310e2)) (q (w 0x2d54228511f8ae2 0xe44243512181a2 0x448e15482f2890f 0x226a464c0ed1191) (w 0x13ac4c3489b81ee 0x44965af876a930f 0x225282cc4eb20b1 0x43741cf489582f2))) (q (q (w 0x22c05651278742 0x44ae3328d30a253 0xf52896c38717b9 0x16ec1ea407980f2) (w 0x315a897c0810fce 0x9b44b24c578d7a 0x36fe32f86b51b7e 0x443c3b551318d7a)) (q (w 0x44d6030817aa267 0x203289bc26d0bf5 0xf3c1c4480d8ae2 0x33c85251398056) (w 0xca411b825ea14b 0x33c00a88f2846f 0x31a486e425f93c2 0x278600f8231171e))))) (q (q (q (q (w 0x121431f8f7f05ed 0xe4c1f68c3e98d3 0x15c46fc8594987f 0xb326fcc443001a) (w 0x44ee150832905d6 0x3f5443682c71f5d 0x10fc31b800b0ae2 0x37e42c94faf8886)) (q (w 0x15c405f8faf2276 0x3ebe1648a109bf3 0xcd437680e710da 0x15c46fc86410672) (w 0x38c16846ed8542 0x8940d785770486 0x1bb4150857103c2 0x15dc2de913681c7))) (q (q (w 0x190411282c90d5e 0x2fc82e82f705e6 0x16541f786ed0542 0x2fe2b880e30b26) (w 0x6bc2bb824305a1 0x38c82e822481c7 0xa842b886ed017e 0x6cc5088aa8817f)) (q (w 0x16540f2800e8ddb 0xa842b886ed2082 0x111458e4aa9817e 0x16f41d882d1044a) (w 0x6cc2bb83931422 0x3e042ba4b1d8012 0x25d42dc8ec32232 0x164c1c7905d0bf6)))) (q (q (q (w 0x378c15081e50b2a 0x37e605f800f0ae2 0x37c44198a230fdd 0x3b0e411882b05f2) (w 0x1fe441e8a2310c1 0x2aa417c8ec3108e 0x17d41c985949553 0xb444ba81e1159a)) (q (w 0x37e400481b31422 0x20b46fcc2a10ae2 0xd241124aa99552 0xe1407182d10b9a) (w 0x2c742bc85771422 0x2b340f2800f0366 0xa842b885930b22 0x25d468a4acd817e))) (q (q (w 0x197c2f98369098e 0x15c46f18df91c96 0x15da58ecacd0542 0xebc2e6896f1bc2) (w 0x15c44e48641088a 0x179458e80bf0542 0x28440714d15959a 0x37e61508571035e)) (q (w 0x15d430886130ac1 0x130425d83af0712 0x2aa419a8641088a 0xbf417d82f7094a) (w 0x7942ca8ac3158a 0x173c05f82a10ae2 0x89405f800f159a 0x1582725cdf91a2a))))))) (q (q (q (q (q (q (w 0x19041d984c10976 0xcbc2f386110c26 0xb4455484a50b9a 0x15dc50882fd070a) (w 0x3b140d986ed0af2 0x15c41128d151c96 0x2c7456685cf0542 0x1306150905d1bf2)) (q (w 0x10f43f390c50765 0x163c17b83350c82 0x304c65082250542 0xcd62f384c10ae2) (w 0x3a309c1e51139 0x79430986ed93ca 0x2fc19a85950c27 0x1bb219ac4c10ae2))) (q (q (w 0x164a376c00f0366 0x130405f85710c26 0x38c22f85788c27 0x1abc1b48641035e) (w 0x165482e82f7158a 0xa842b886ed03ca 0xcd430984c1017e 0x2fc37643358c26)) (q (w 0x18c67e44c18ae2 0x2aa61c88fd28c27 0xecc1a485e70b99 0x297c1c282d10aee) (w 0xbe2b8800f005e 0x1b8c017889d0af1 0x16440f08df9044a 0x130405f82a10b2a)))) (q (q (q (w 0xbe2b883351552 0x78467686850b99 0x1b8c22082250c82 0x28441c282d10766) (w 0x3c0d985790aee 0x130405f82a11bf2 0xbc1c585711552 0x11044d6402f866a)) (q (w 0xecc1c28f64817f 0x285c2b343358366 0x3a260c3fb0732 0x147c73c4685a246) (w 0xd3c168489d827e 0x199c55d434f835e 0x19ac1d885fa935b 0x2b360d78dca9577))) (q (q (w 0x13162f884c50765 0x1fb63f580190fd9 0x1ede3db8b3103f5 0x2c7632086af05ed) (w 0x15d267eccb5001d 0x1e9c1124d158fce 0x351484181a50f4f 0x372c18a88d69b97)) (q (w 0xe4401784a50fce 0xb9c56044a583ca 0x11143248b1d0c72 0x129424c86c318f2) (w 0x33f41c881e50ae2 0x33fc65842e7801e 0x2b063f384a59a8a 0xb9c25384a311ca))))) (q (q (q (q (w 0x3c67e8391005e 0x13f453e807885cf 0x361c0da82350b92 0x10c01f83b3005e) (w 0x126c3f3800f19fa 0x15c43f3857905ce 0xc0c36f8ac280f3 0x21643fa423583ca)) (q (w 0x385c41046df9946 0x1e436f882b0feb 0x33f417382350722 0x6947284079801e) (w 0xb9c03c8859916e 0xc4004079801e 0x241a3ffc7ff1012 0xfc6b682951c3e))) (q (q (w 0x8d436f87ff03ca 0x216401781930722 0x1e42e485711a2a 0x17242bb800f0766) (w 0x420c3d385710766 0x129211ac00f03ca 0x274441b44a5805e 0x1e9e3f587d51066)) (q (w 0x1eec2d5840f1611 0x1e2c40387e51006 0x2ac41187a7085e 0x15c418a901d1c82) (w 0xf341e18377005e 0x79425288d7079e 0xfc1c880790766 0x8d611a800f0086)))) (q (q (q (w 0x32c2252c63f2199 0x129417b83690b92 0xecc0f282350fce 0x372a03cc00f00f2) (w 0x69443942358fce 0x2c741e682a70aee 0x111474c85711b96 0x7941c88079046a)) (q (w 0x340203cc00f0766 0x351211ac1e5071e 0x15c43f38d151a52 0xf4c1e78cb08f17) (w 0x2b14111866a879f 0x10c4269878287a7 0x1e9e27783b28f07 0x37ea3ddc2a7121d))) (q (q (w 0x38fc81347e58632 0x28623ffc5b91962 0x2844677859303ae 0x21ca400c5710352) (w 0xb4a401c6350cce 0x18c46e948079406 0x152c2688e8a9013 0xb8a42cce870a92)) (q (w 0x36fa45bc2e1192e 0x115a472c4f90d7e 0x437c73f4907a242 0x269c1bd8f60921f) (w 0x2b2439b8f4f0dce 0x3b6c05a437b8bba 0x14441bd8471053a 0x3e3c4388b6f0f26)))))) (q (q (q (q (q (w 0x11cc21a837a9407 0x280c1ac869b149e 0xeec6f4437b9f1e 0x2b4a501cf4f134e) (w 0x2b0e4388a7d84b2 0x2bb2584c13d02e1 0x14bc88b4aed8a4a 0x28ee0c58a3a963b)) (q (w 0x36aa615c1891855 0x14cc43f4c9781f6 0x232624d88c890ff 0x3e324c3c43d130d) (w 0xe2c8694ca38a72 0x33f62ce8fca99df 0x2b3a4d6c6351359 0x15c480b4cff8b46))) (q (q (w 0x343632f8d0c9a03 0x30826b6c3cd1d35 0x32485d4c218b4a 0x372e06a8fc49b57) (w 0x3a52437c06310dd 0x168442a4df98b56 0x69417790309bf7 0x34c40542ef91d6)) (q (w 0x8ec0af480b8fc2 0x2a52475cd87152a 0x18ca70bcd431d56 0x194c599835720da) (w 0x24546af4e1f885e 0x38fe0ed891106ee 0x194c70f8f771da9 0x10bc23985131cee)))) (q (q (q (w 0x164c12e8bd89c3f 0x19947144e4b8c3e 0x168c42a4e298d8a 0x31c6c5880a9ca3) (w 0x272412e85929b17 0x43d44e3425d8c6a 0x39e636285e51c52 0x83c10a88a90d69)) (q (w 0xecc01286650a3a 0x106420f83890012 0x16f448a81a50c4a 0x1b1473c87f1051a) (w 0xc22388cb0fe3 0x14ac22387f1166a 0x216a3f8c6c50006 0x1fc441448a98b4e))) (q (q (w 0x164a3f8c0030b4e 0x3712528c6b714a2 0xa5c85c81a9133e 0x2cd632186df052a) (w 0x253a6e2ced50c65 0x42e410f8bd10352 0x14446e28297166a 0x11bc81c90b708e6)) (q (w 0x36e42bf85710dbe 0x3ae43298f770c86 0x10bc00180191152 0x2f440d48fa8929f) (w 0x413485b4b358ae2 0x42e46e28295052e 0x242398511166a 0x194c7bb8eb9129e))))) (q (q (q (q (w 0x36e445486170afe 0x190c00c84470dbe 0x244236fc003085e 0x14441d58da71b66) (w 0x10bc2398f771d72 0x38fa4a7c29b0c56 0x31d417f8d8b9b16 0x64237894f103a)) (q (w 0x387c6c5494f806a 0x3a6463a85cf05fe 0x31d62bf801908de 0x3ae423985110ed1) (w 0x194c7bb86330ef2 0x253c63a881d1b17 0x1b7c2178019105e 0x362a4a7c1dd0afe))) (q (q (w 0x244263ac57f085e 0x1cb432e80051be6 0x19762178eb9052e 0x22414884251619) (w 0x13340c3806b152a 0x114448a80c71016 0xed41bc83891222 0x1dc466f86590756)) (q (w 0x10bc2238eb90cba 0xd400487f10dbe 0x15fc63a801903da 0xa5c2238009166a) (w 0x1fc441787f1129e 0x242238b350ffa 0x22470380028113 0x385428883aa8113)))) (q (q (q (w 0x370c2da465d8f5a 0x36cc588879f134e 0x1cb632980d5019a 0x36646e280b91b4d) (w 0x10bc488845309a6 0x16b446d40b99eee 0x1c72405c7d10006 0x2cd43fd82b11276)) (q (w 0x31c0948071001e 0x1c7400742b1888e 0xac422984cd1de6 0x40e43e881871016) (w 0x14142b8808908de 0x3ae423985111b8a 0x10bc2bf86531eee 0x207a158c0031c0e))) (q (q (w 0x374c15887f92072 0xc217846f0b5a 0xac62b880890fe2 0xac615881031b31) (w 0x10bc75c86530171 0x2e46db865c8173 0x3ddc2178eb90afe 0x3e2408f465d8ca6)) (q (w 0x1b7c2ff865c8ff7 0x207a32ec2b10fe2 0x19743fc90390d0e 0xc217846f0b5a) (w 0x2262b880890fe2 0x15dc01286150429 0x2f440d48b351002 0x1fc4417465d8ae2)))))))) (q (q (q (q (q (q (q (w 0x2e439686fe8ff3 0x10bc75c80030b5a 0x1ff2400c6531eee 0x200432e80b90e5a) (w 0x3ae42bf85ff088e 0x1f4c3298f77085e 0xac43fc80031c0e 0x20b43f886df0112)) (q (w 0x26c400140898032 0x8c44bf40898112 0x269a05cc3411e2e 0x1cc43bd8ee109ba) (w 0x195425686788563 0x4840808db68cbb 0x101c7b1472d8246 0x1bac6db8f308fe3))) (q (q (w 0x1cb6396805900a2 0xd4627c835102bd 0x1fe641080891045 0x2f040fb48019056) (w 0xc6c18c82e09017 0x20fc49a884891b7 0x3ec8658d45122b 0x283a49dc1b3070e)) (q (w 0x15c486283b3071e 0x13cc24c90aa929f 0x2f063658ccc961b 0x392a072c0e51a81) (w 0x15c40d981a9214e 0x193263accb11956 0xf1456b4ccd860e 0xfc87643c58a4a)))) (q (q (q (w 0x12540c380210262 0x11c41a4d419236 0x33544614d8b8032 0xf6c1ec8ad29be7) (w 0xa9c37b822487b7 0x264443246f78c7a 0x94412c85889c3f 0x392e0bf909c9c7f)) (q (w 0xc243254e798a62 0x3a2e28f90248c97 0x32c274ac52514b5 0x17cc4e44e9b87a2) (w 0xf1477f8ad69d73 0x22ce45986469d87 0x1112762c39320cd 0x4fc6a94ed5875e))) (q (q (w 0x3b6e31c86b09aa7 0x2b1476c826d12a1 0xeb4004901e92a3 0x3b662b890671896) (w 0x3ec2779c3931895 0x2bfa798cb65035e 0x1ad27b0c6c10bca 0x7ea7b1c6650a62)) (q (w 0x69454a404f809e 0x385c65885772272 0x10c1384f658ae2 0x22e22cbc1e30b2e) (w 0x225a7bbc43d09c6 0x14347864f81895a 0x3bc06f90409e1b 0x10cc6d34f898542))))) (q (q (q (q (w 0x3e3622b84530862 0x2c4a7d4c2a105e5 0x2fe27e2c4950886 0x136c3b94fcb89fe) (w 0x1c040864fd389a6 0x10c421983ab1b3e 0x228c0914fd58c62 0x2d8485848a3823a)) (q (w 0x3d5428585070756 0x405e2868ac29eab 0x1cd488782930741 0xa4e2f087a30f4a) (w 0x11b2812c3770c25 0xa3c79650318706 0x40e61fd8a0c9e5b 0x28442bb8ddd1ec9))) (q (q (w 0x19b40c18c510356 0x28d26eec5710926 0x41fc65d4a3589ae 0x3b4457b8c4a9ecb) (w 0x4106850911095ef 0x3c222c6c58d0dd5 0x41363cf83ab0b6a 0x194c4d387e50cf1)) (q (w 0x41fe2d68a0ca0db 0x1c7a538c07f14e1 0x31fc35c50ab9e86 0xeca63fc637085a) (w 0x179471486c50c36 0x8944e489a08c37 0x42e62e48d14a163 0x3c2430383ff0e61)))) (q (q (q (w 0x122c2c786b88e63 0x433632f86d6a177 0x1b2869d139048d 0x2edc1d5406d81d2) (w 0x92c1278588a1db 0x151c1dd8674a1eb 0x14fc706511789b2 0x448e1bc9068a243)) (q (w 0x369a880c5b32201 0x1424770513b979a 0x1bac21b8476a27b 0x1641d1513f95de) (w 0x40be080902ea283 0x43c2674c4f319d1 0x3c94628830f00e2 0x44ae1d8912aa1e3))) (q (q (w 0x181c306822d175d 0x2ebe5aa8454845b 0xcea8a1cff52041 0x6e4405433b8cd2) (w 0x2b562938ad49017 0x25da730c5271cc1 0x15c46504977877a 0x451e33286b4a28b)) (q (w 0x196c14e8359064d 0x20264048b1aa293 0x118e580846305a5 0xc3a492c6cb1249) (w 0x452e095812d00e6 0x21aa8a6cbf31849 0x25dc47c486b89d6 0x21e465f8d9ea29f)))))) (q (q (q (q (q (w 0x3c15482f690f3 0xbc3fe4cbfa23e 0x454e39d8280a2a3 0x35f287dc29f21f5) (w 0x44aa6bec2a105f6 0x34c70e512b8a5a 0x45565c784569c3b 0x120230ac6151c81)) (q (w 0x72430e44818bca 0x455e56484e88393 0x2214479811703f1 0x3b8c1ac80fd0202) (w 0x354a8acc1c112c6 0x26cc12d451f8a3e 0xd6c12985dd038e 0x456e12f8b5e9aa7))) (q (q (w 0x20da8aec9b504b5 0x2e928afc0470032 0x9446b04ba5867e 0x458617182e111b6) (w 0x2284171825112d5 0x14b46aa496b852e 0x5bc1fa816aa2c7 0x3bb614d8eec87eb)) (q (w 0x20f28b2c8d308a5 0x20f28b3c7e31dbe 0xbd28b4c8470112 0x8c415f516b807a) (w 0x45be1a08f1722db 0x20fa6c5cd8b1081 0x292c4385171952e 0x15dc1c085cca2e7)))) (q (q (q (w 0x6d48bac5711a8a 0x15dc1218244a2ef 0x42e41d9424390ea 0x2f645628ed8848b) (w 0x191c36186cd0ae2 0x42e615680be90eb 0x203481687ff1121 0x45e63ff8cb6a05b)) (q (w 0x22b28bdd1030c45 0x15748bd48ad8062 0x15dc0d98a8c8abb 0xeb44b785cd0712) (w 0x164410f81e30726 0x45f62b88bd90b26 0xfbc562913719c9 0xc0437b8d7a99cb))) (q (q (w 0xbd237bc5711826 0xe1c74d4d7b83ca 0x22fe2b888bf12fa 0x3a6e15c80c91d69) (w 0x3ad665a86b300f1 0x15c44b088bf001d 0xbc435686d2a2ff 0x32a429e83030c92)) (q (w 0x2b028c0c2a90ae2 0x258455d86652142 0x45dc110821f0ae2 0x19148a34ac1805e) (w 0x460e1b888d70a62 0x11ec17886450d69 0x42c44e483690c7e 0x42ea23dc5712106))))) (q (q (q (q (w 0x61425191830882 0xdc429880b10cca 0xfdc4a283b30bf6 0x46162b88ca90a7a) (w 0x2aa8c3c3e9084d 0x15c46549187230a 0x420c85851858a7a 0x36a42818e96a313)) (q (w 0x30ea281c30103b6 0x11ec52085c70476 0x388a11dc571119a 0x29060178e911912) (w 0x8942dd82a72219 0x429c6ea4c3b951a 0x30ec2de81b10aea 0x191c18184a31272))) (q (q (w 0x194c609802f0c92 0x37fc4178a41105a 0x110c66b4c3b8ae2 0x15c45548a5f0552) (w 0x3a466f888229913 0x8841d7866b1912 0x15dc54680310712 0x14f461d86110aea)) (q (w 0x20bc65485e70b9e 0x135c01785711bfe 0x30ee4108a41105a 0x32a42e7848f1d21) (w 0x37fc4178893105a 0x2f452f4e918ae2 0xe1c6f888231552 0x191c30885750aee)))) (q (q (q (w 0x224c883882d1d22 0x20bc2f385cf1876 0x15c465486f71bfe 0x3ad48bf4893901e) (w 0x191c45f86a51582 0xbc08989cb0a06 0x297e85085711952 0xe1c510c1b71441)) (q (w 0x35ec1c9800f0b2a 0x1ab4352864512c2 0x2b0685085ab0ae2 0x2c940b18b4b0f7d) (w 0x279401189ab079e 0x1ad4007845912fa 0x420c2d5896119ae 0x165417582e9128a))) (q (q (w 0x2b0432490a10726 0x14f428187e900c6 0x58e2b88ca91052 0x9164e486650489) (w 0x240f2918305cd 0x297c122896102c6 0x272c23790a12106 0x20bc2b8802f0226)) (q (w 0x15c465485cf1be2 0xbc08989cb105a 0xb9e298909c82c7 0x20b40b189df1041) (w 0xbc3fe81131396 0x1e248c287be82c7 0x9401583850472 0x6c46a2857706ee))))))) (q (q (q (q (q (w 0xbbc3f48d691052 0x4604007908308de 0x192436986ad1af6 0x14f46c088210032) (w 0x1f4c18185711952 0x3b54858453182c6 0x46048418531137a 0x192417780190da6)) (q (w 0x1f4c1818d811042 0xbc2b8846f02c6 0x135c4f941638a7a 0x8ec2e4882d0aea) (w 0x32a41d685fb08f6 0xbc3fe80d30ae2 0x58c4118a8b0fa6 0x114431489388477))) (q (q (w 0x407c26b83770362 0xbbe410882d12de 0xbbe177907d20bd 0x8ec1778b8b1519) (w 0x20842b88ca90b9e 0x20a42d5802f081e 0x16ac87f85030fd2 0xbc281840f0fd2)) (q (w 0x20a42b88ca90b9e 0x103c2d586068477 0x87c298ca8d0b5e 0x1fa441485cf0ae2) (w 0x14c629887e892c3 0x15d42bb86a51911 0xbbc1d685c90bf6 0x380432389610a62)))) (q (q (q (w 0x32a42e7802f0476 0x58c41188290ae2 0x45fa11dc80f1126 0x25842fd8245119a) (w 0x123c21d8e0119de 0x58c4118aa90476 0x15c4654880f005e 0x1e243e041639126)) (q (w 0x3b1211dc7eb106e 0x8fc0da83ad0012 0x15c46588d4512de 0x14c6249882485df) (w 0x20840698a171529 0x361c3e980630ffa 0x15c44b783d1005a 0x351411f81b520e6))) (q (q (w 0x1fa40178a8b1962 0x1b242498c169127 0x32c42e283b3104a 0x1222449c8930716) (w 0x164423d86470d56 0x14c486a447b8ae2 0x224c2c8847b20ce 0x15c46588d45047e)) (q (w 0x2fc86f86d288f7 0x25f61c283b29127 0x2a3411088b10cd5 0xe2422183cd0c82) (w 0x224c3f3897d001e 0x2aa4323864d05d2 0x31e42c9847b005e 0x14c42b885910716))))) (q (q (q (q (w 0x2d8c3528ac49127 0x15dc5468c89043e 0x27ce323802f0ae2 0xf3450bcd670765) (w 0x224c29890d513e6 0x11ee407816308f6 0x45fc32084c702e9 0xba417583f307ee)) (q (w 0x34042fd8abb196a 0x224e10f8221158a 0x19342b886c9137a 0x1b4a4f9c647005e) (w 0x27ca52fc83f1396 0x224c54649f3879a 0x15c452f86c913e6 0xbc6b4864d0c8e))) (q (q (w 0x27ce06989109127 0x191c44986c31049 0x11148c482ee9127 0x15c44b788bf075e) (w 0x32c411f81b50016 0x20fa52fcd45005e 0x407a560c9cb0d92 0x19048bf84450016)) (q (w 0xec44de82210cd6 0x7941748393075a 0x224c2c9859118f2 0x191c3268ac114be) (w 0x224e01785711ad2 0xbb4324855f02e5 0x19ac32082ed85d2 0x26f40058221088a)))) (q (q (q (w 0xec41f883ed0712 0x126477d82ef075a 0x164c0f28591005e 0x27d466b466b8ae2) (w 0xeb41d88459137a 0x128c2b884c905de 0x19ac369864905d2 0x7942c8802f1126)) (q (w 0x3bea264c5710b26 0xbb466b466b87de 0x8840058abb088a 0xfcc1fb89bd203e) (w 0x419c0f083ad0762 0x126401785710b2a 0x2a341e689bc85db 0xbbc1768ac5043e))) (q (q (w 0xbba176c02f0ae2 0x87c54689bd079a 0xec62b88ac505df 0x2aec41984590c81) (w 0x26f41bb822113e6 0x78417483ad12de 0x19241d8859520ce 0x132417687d90da6)) (w 0xbc3fe88930ae2 0x5d3 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(2,10847144930335655264275),(3,220453289377796),(12,16979255381),(16,972878685320454277),(19,66498447197157976790220944),(23,15503646901),(35,139102516093015),(38,62129386430471),(39,3837138962656239230983),(46,436871705521192977),(50,257522661221307960915172458512),(54,972865490711093381),(58,1121523314164293729),(59,76473081297118850762317849),(60,5172608729973542731650409788752004),(68,123703179010133),(77,8191282198221545406598),(81,139104932995124),(84,7674566190327542120583),(90,563003834994483255),(91,1751951388109856789),(92,572025875844210733),(94,69823546729544850930294916),(95,1139534965237276850),(96,100067639189659),(98,945858736420978835),(107,3837138962656239214599),(109,3099287203109908037636),(113,1017913033534840980),(114,120960776315027),(133,7423673909982550660257605707481129),(134,84023517582450822507331602),(136,3173083187703512612868),(161,9224371956933029675195),(177,136904700600374),(200,141304224686200),(214,101167217877125),(228,5192925804921273132645967149269166),(230,57179168251909),(232,69827377356839),(245,1035927981732978822),(250,237713202851774116047855476780),(255,8744644003431160627348),(256,1040440377990258853),(270,220455974060076),(278,279807698175818431620207411216),(282,9408879933364500881543),(283,12819341489),(285,8855392010870228418628),(286,102266125279367),(289,1017908634280214676),(290,9408970005357451133102),(297,30239925592079),(299,999920073891324052),(302,9408970011955728621740),(303,247727118711201797),(304,594274089346039146732810502280),(309,999917878961578119),(316,119687825367244666030006296),(317,79171347030041),(324,5152328794134201801638031882592392),(329,2555860942180439221039072754737170),(344,21104030014089462360109902238228889646),(350,3394583748519789887508),(363,684597726600118325),(371,140202430939296),(372,345768760524454976080270102627375997780055),(375,5152356033651396709912130891407528),(386,77380661375799829842084023),(402,1153061707439792191),(409,140754200305817),(410,9335070434673412186245),(411,69272856854552),(412,124258908332187),(413,8080529691580627828890),(421,391835709717291015),(423,1139510223473844372),(424,9335065910729732423820),(431,174830805049398),(433,140202699579596),(434,4648863265240792809516),(435,12819292332),(436,140200551833772),(442,9371945888628964851854),(445,314474553005995162341541863468),(468,122106193763040056035655730),(469,224306412503116),(482,9445746394417134674080),(487,15503827085),(489,76776087835077566113988807),(493,69827377635407),(495,17114587340),(496,4685968442364122497103),(497,69826572378191),(499,1085487370991141009),(501,7637744768020833730696),(506,113812205469850),(508,1085494518219399313),(518,508963939007701024),(522,4169459613798484017169),(523,2662693),(532,57179973558289),(533,1144040757646008425),(540,14351972260597132320786),(549,8117526774614708363417),(561,8006846298077017841828),(573,9187559539625948414006),(576,1148554810352263294),(577,1121518367436087494),(579,1040450275608510599),(594,972894631259308211),(599,53332421533776),(600,3542193743102302847003),(602,77077913330979720920457388),(606,1144052860663341242),(607,9298167940976408625307),(608,633893310382813228819342893076),(610,77077839584555616085573810),(611,117661972979867),(623,7315431461),(628,33854018585804027250196524),(635,15101305038),(637,9335034404777351594190),(641,1121528264114233513),(651,38085000704551694606196761),(652,4649007398023202455628),(655,137454054760658),(664,136903762042976),(686,42540184515161070490359503445657305249),(695,26106183779),(709,75566682310035130728202418),(710,15089828483055858368516),(715,8781690615065086386311),(766,5152328798668263857952305454391436),(773,34156139369251540314693640),(777,66525017219097),(778,8892407128095840411816),(779,1144046255204147305),(780,77380587593326033843429396),(781,1148550411634614478),(805,1153058408301502617),(807,1121528813467664568),(814,68725852823612),(821,9187555032727920631942),(823,1153061708514443439),(824,563017579627978772),(829,9187451426842921345172),(832,9482766002593493065876),(834,828762947891282052),(835,47834259185689),(843,1040435979809603719),(851,1157563659545469103),(852,508933148923707417),(857,17114554581),(876,213856219611140),(877,136901614051380),(878,216055242866692),(879,1144046254868324437),(880,218254266122244),(881,1017933926738911410),(882,213858904293420),(883,222652312633348),(884,7231862348606625349765),(885,224851335888900),(886,1017930625921990790),(887,1315075283132653589),(888,3099161102320341663748),(889,3252501),(890,11678351515),(891,1121528813870047401),(893,3252503),(894,212951378718396210410770571270),(895,101715093651496),(896,3350807),(899,3318043),(900,1153060607996166317),(905,3318049),(906,3350817),(908,3219749),(909,3252517),(910,122060555886739),(912,3350821),(913,3186983),(915,3252519),(916,855784546460835975),(918,1842018980529963033),(919,216057927548972),(920,963155133665348427031205552204),(921,217707194990636),(922,216060075294796),(923,222105241501740),(924,224854020571180),(927,3285297),(929,3350833),(930,558479892791279660),(932,38387969849055071787474988),(934,3350845),(935,3187007),(940,3350847),(941,7674732831760427630725),(943,3219781),(944,3252549),(945,3318085),(947,220458121805900),(948,222657145061452),(949,217709342736460),(950,14757823148216879308818),(951,26643054691),(952,27381252195),(953,33853465129440271045066768),(954,9482765964655509372982),(955,26374619235),(956,27112816739),(959,4575301489820661661777),(960,8214690355266556165292223898001429),(961,563001636575420442),(962,140204444491991),(963,3318111),(964,62126970707985),(965,571994192466255513928947007620),(966,3187055),(967,3219821),(968,3285359),(969,47832917008406),(970,65289853454961072554352700),(972,18135842856281024290144260),(976,18135842856281025699545094),(979,1013431426824708302),(980,9445881522749269876959),(983,1153061709319733421),(984,1148519072331612332),(985,1764713253186938012756388855562244),(986,1040455773099180166),(987,8855121781695761948710),(988,756683904383131668),(989,860288146155643045),(994,38387859393796452441759781),(996,1080943082923106385),(999,127005942538415),(1010,490926998093725742),(1011,119861063303365),(1014,1139528367697362984),(1016,53332018831392),(1018,117661972242536),(1019,1148557009107034335),(1020,123709421158521),(1021,222854899623069623167546884102),(1023,1139543212379840724),(1024,136354543091924),(1025,1148555909192319145),(1026,563003285440184340),(1027,846777897163325574),(1028,47832447131655),(1029,3837170492802037260324),(1030,139103724478633),(1068,37782510954677715259981856),(1074,1139548160517644476),(1075,57176013996037),(1076,689131017068421254),(1077,986405429000274068),(1078,104465954169013),(1079,31435871780660138572193801),(1080,69827377741886),(1081,9408879933363091505321),(1082,5111783784083553156683691185258664),(1083,563009333223923780),(1084,314470925601283958557255327788),(1085,382838957232504857),(1086,382838957366747161),(1087,9445881502405955821775),(1088,468430989786660886),(1089,923346238124015764),(1090,314454301432251563378183651334),(1091,563000534983155748),(1092,130857387319462),(1093,391843406298685460),(1094,572024230469492798),(1095,1153061708313116883),(1096,1153060609606951132),(1097,616566683636664911883597578336),(1098,53327991848977),(1099,4575211414528975290444),(1100,51683154124822),(1101,14295408774),(1102,123709756153998),(1103,1130524467246309524),(1104,34088551882774),(1105,15089828488004130512916),(1106,50583374045204),(1107,8117526762517664243845),(1108,1135039055815188585),(1109,136901614051368),(1110,8892344070006422151333),(1111,1148557009912430812),(1112,141304224751712),(1113,136903694188640),(1114,1013428675763445896),(1115,88859811125191751070040070),(1116,8302025742199402438809),(1117,141304358969468),(1118,141303955308668),(1119,9298240004068273201285),(1120,4058752127208035393543),(1121,3542202753600629358668),(1122,69825095983126),(1123,16108011625),(1124,123709353566344),(1125,17114325164),(1126,140204713124056),(1127,4464621033075656753200),(1128,10805780576),(1129,37782363340203724858834988),(1130,141295700902008),(1131,140200082071718),(1132,140200082071730),(1133,33539064520726),(1134,101708449775640),(1135,101712878960664),(1136,136904298914002),(1137,4058752127208035704887),(1138,140204712927454),(1139,101716972601368),(1140,1153061709319864508),(1141,76170444013854373186896020),(1142,414377898519330841),(1143,3172948079714691497988),(1144,8117490733721517818010),(1145,30240126828564),(1146,5132068656567198261872026636910624),(1147,1153060609002799292),(1148,3320765255823988736044),(1149,8264952076524132671509),(1150,139100570427539),(1151,990910129817165977),(1152,8486430124843791220919),(1153,544996034964373545),(1154,140202162692249),(1155,27808430148951558582378502),(1156,1139529467276443796),(1157,121510666346702),(1158,14832804046),(1159,1013428677844279441),(1160,47834460618772),(1161,10402971780),(1162,69521499733009299931471897),(1163,9372026980363782176934),(1164,140754199945385),(1165,123709488152729),(1166,69825498669118),(1167,990910679572709509),(1168,116010826260646),(1169,9335052421375286984858),(1170,76473450434700799750308045),(1171,69825297104947),(1172,16980353230),(1173,382843355748802580),(1174,572019281996005438),(1175,88254721026087579625398276),(1176,65289927318523853717840006),(1177,9445872508950126370985),(1178,463918594066292761),(1179,117108257235078),(1180,1017903684128817244),(1181,5050874652828844000791237478391833),(1182,104464343261326),(1183,136903694655641),(1184,69827377725500),(1185,15168315597),(1186,1080988170416955598),(1187,1085498365838753873),(1188,8117549295912521187534),(1189,84122639843460),(1190,10268876934),(1191,1085494518420635783),(1192,5152326322788222405887375858786464),(1193,1062976518337495208),(1194,414377898989232148),(1195,33854018585810625662386222),(1196,69825498636370),(1197,121502545199184),(1198,13221298256),(1199,105007051849766),(1200,72544367760975465362554977),(1201,34088551882790),(1202,1153061709319880926),(1203,88517196365904),(1204,34155475169364698986594310),(1205,255033179546553311831286497284),(1206,3320792278522472734724),(1207,1135039062660972740),(1208,9298240001317346287749),(1209,9372081020809457844379),(1210,139100905971886),(1211,68727664648261),(1212,122058542571662),(1213,91812912316438),(1214,119860593467525),(1215,32989040255012),(1216,828762948898160788),(1217,69825498636373),(1218,1017908634884292744),(1219,137453853434069),(1220,16980336855),(1221,139103389196452),(1222,53332018872397),(1223,414379000178581529),(1224,16980091054),(1225,1085498917339742412),(1226,81919790981188),(1227,137997098778716),(1228,124258572869796),(1229,130300517498972),(1230,101167352160404),(1231,12147925126),(1232,1126024165750956215),(1233,382835108740366361),(1234,77078245453459833969107104),(1235,69827377856604),(1236,62128917299292),(1237,15168208933),(1238,9408970008105223291046),(1239,140754468585646),(1240,15436030057),(1241,468430989786751023),(1242,69822679752751),(1243,139104127500494),(1244,90713266470932),(1245,62128917299232),(1246,76171182090802696644034728),(1247,136904298635417),(1248,4132561614353581309996),(1249,1148554810352132309),(1250,62128917282848),(1251,1153054011731607725),(1252,140204578291884),(1253,1139537711398584407),(1254,833265998501306502),(1255,62128916865032),(1256,62128916865049),(1257,14295687315),(1258,51682885427225),(1259,30240126844950),(1260,972894631594008597),(1261,572010484828921881),(1262,68010194893611054185111712),(1263,4612122915425703338009),(1264,4132561611055247695909),(1265,972895731307806868),(1266,124259109470341),(1267,819724957680066585),(1268,47834460512281),(1269,508960090381033489),(1270,9372080965826292457557),(1271,32989040254996),(1272,140202632241312),(1273,391859901389250585),(1275,1017903684128571477),(1276,855785096552497324),(1277,4685941425714160394265),(1278,563009333223923732),(1279,103366375415977),(1280,136903493353625),(1281,69827377823821),(1282,1040433780048076967),(1283,65289927187904618432553070),(1284,382836208453320729),(1285,414377899526103065),(1286,57179973689369),(1287,132506654990534),(1288,124259042361493),(1289,828761848916811924),(1290,56629412569113),(1291,118761685893324),(1292,12685058222),(1293,68725651431484),(1294,563000536661000252),(1295,140754200207513),(1296,8338811118659882524680),(1297,66526292647977),(1298,140202498285778),(1299,124258572673188),(1300,1148554806459515033),(1301,116561924366501),(1302,131947905228825),(1303,140203706269883),(1304,382843355278901268),(1305,9445872500154771120212),(1306,1004371442890612768),(1307,8707709976289488437393),(1308,563003286044188704),(1309,990895282383364229),(1310,1062973771102126277),(1311,136901949841589),(1312,9335174030110903402679),(1313,25389656068923175989297158),(1314,77380661375804228358357152),(1315,100061397295129),(1316,30238717452295),(1317,283758665985802284),(1318,136903627808952),(1319,51682885427219),(1320,633902377916805768217620832278),(1321,1139532216055480524),(1322,9335025395928628052116),(1323,139103053717710),(1324,122060220833945),(1325,136904097587413),(1326,75566202618122520841584795),(1328,116556756164695),(1329,1148555359906676919),(1330,127005875298344),(1331,127004800630824),(1332,9194766416),(1333,990909028627644563),(1334,7674638263316085088398),(1335,563000534983155732),(1336,8892267487368991350926),(1337,136903694426164),(1338,53332622385169),(1339,136903493099572),(1340,999912929481662609),(1341,594278926303732231058777817224),(1342,572025878461538351),(1343,139644487000149),(1344,117656267792469),(1345,69823731201487537983512728),(1346,72241841135667322746634374),(1347,136903493230745),(1348,136903627571353),(1349,136903627563161),(1350,1062973768954380456),(1351,936832844864536709),(1352,9335070427524841701544),(1353,563017031214342189),(1354,76170444013856571874508940),(1355,1139533859148005463),(1356,238713322386694149),(1357,563003285440167968),(1358,113260906021007),(1359,999887087737028740),(1360,139652338819157),(1361,563012082338537504),(1362,1153061707238989984),(1363,1787958190802116614),(1364,1040455773166428295),(1365,495453140528324630),(1366,9445872477612233072813),(1367,75324130656273),(1368,8892267488468502978696),(1369,572024230469492830),(1370,136905372737720),(1371,15503769766),(1372,8117414164280642797713),(1374,8523409190731657134287),(1375,118761685827731),(1376,636377653938295084474554318944),(1377,69827377741871),(1378,1144046262788087982),(1379,8338919220998489505940),(1380,38387490413869084560539692),(1381,57181517537318),(1382,1017926228882399405),(1383,495453140528062505),(1384,572019282063188030),(1385,69827377872990),(1386,77380661380305078804144288),(1387,9445746394417134698656),(1388,77380144799408473029337248),(1389,972894630654484501),(1390,1139511872942538905),(1391,136904298537113),(1392,508963937061052424),(1393,77380144799411771899838671),(1394,17531453724441157293981700),(1395,139104932765792),(1396,2535529008627396288674104045092910),(1397,1126004373065261234),(1398,15101255893),(1399,1787976884513071108),(1400,8855247886883912065045),(1401,1153060609606951100),(1402,8855473099851636269140),(1403,69823804974949733726748809),(1404,968391031027835033),(1405,572025879736934494),(1406,124255820914821),(1407,77380661416341023655182433),(1408,1022420481855627428),(1409,108308875313160),(1410,1022418282630906004),(1411,9187519004481194483847),(1412,999903583431557262),(1413,999903582626250897),(1414,140204444491989),(1415,1076461478293684399),(1416,309513120224451282288920018948),(1417,1148541614534877394),(1418,55617339958271285253775463),(1419,999903581619495047),(1420,4686017992406793510960),(1421,391843407506776071),(1422,136903896260761),(1423,999900284628361376),(1424,72846082459336082153635976),(1425,8117414159882596286597),(1427,8781650092566125265041),(1428,572019282063188006),(1429,53198897996225465208152199),(1430,2576145820408806596963043438116868),(1431,15973802182),(1432,131951059410985),(1433,69827377872958),(1434,1040448074303217796),(1435,6494042131851214160008),(1436,1148555359436914863),(1437,138004548583588),(1438,130304611565733),(1439,1153061707238981804),(1440,572019281995685929),(1441,141303419248764),(1442,9408924968811891458255),(1443,117112149426308),(1444,66498890031610683836121220),(1446,66498779058369930642251856),(1447,9187518950048657055806),(1448,7047444454062500708488),(1449,846777897163571333),(1450,3136320334185749331972),(1451,508963939007627272),(1452,31131979875570177766735876),(1453,16107118697),(1454,8707881108122894729257),(1455,1787959290313760772),(1456,1837530776884428881),(1458,140199880671404),(1459,77380661420770947412713494),(1460,968371786755506323),(1461,14429888659),(1462,4575283472122610548780),(1463,47832917008403),(1464,34088551653395),(1465,53332421550148),(1466,572010485097603104),(1467,1153061709319692478),(1468,8302025743848468627616),(1469,9445872497403442348204),(1470,999912929481719953),(1471,14967038078),(1472,1318928),(1473,468430992672481321),(1474,1139529467276443829),(1475,68725181653069),(1476,1085491219885859022),(1477,1067415241476603984),(1478,6494033124651959435400),(1479,1639371844329447468),(1480,508960089911697440),(1481,633902377325937933077214388246),(1482,22542136057878),(1483,4685981960860727042128),(1484,274751466596843564),(1485,4612172457768168833068),(1486,567488191557648428),(1487,567488191758975020),(1488,1153061707238965408),(1489,118761685901510),(1490,68725651234869),(1491,1623493642813708484612),(1492,69827176046639),(1493,69825296998447),(1494,88255421988844984502124548),(1495,25692551701197325070286852),(1496,4132331908230449299472),(1497,314470621930798349222781698064),(1498,1148557009375387855),(1499,468430991934496847),(1500,1148557009375445182),(1501,1139542110049312935),(1502,468430990256562217),(1503,30239858483222),(1504,9335137998564702724284),(1505,68725651152941),(1506,2662705),(1507,9408974517205159870566),(1508,382828510462550021),(1509,468430992672809039),(1510,468430992672219143),(1511,1135029716073300092),(1512,127006747828393),(1513,9408924972110761820336),(1514,6567824606745649446964),(1515,982941922646356913473246666773),(1516,8781690634856698331304),(1517,141295700902000),(1518,990910129817288852),(1519,1459223459510485068),(1520,572024229395554336),(1521,57181114851336),(1522,3099287204209620992004),(1523,22542136057876),(1524,468427692124086289),(1525,1130504673821712478),(1526,247720521641435143),(1527,468396903785209861),(1528,631425591586668718407550746814),(1529,51682885427207),(1530,122604070346814),(1531,959382182505652317),(1532,990910129817288885),(1533,1139531663681945745),(1534,69826370846779),(1535,57180309553157),(1536,8892262985418631422092),(1537,4169432591649823129647),(1538,572019281996005463),(1539,923346238124064922),(1540,4132561614353581310013),(1541,1842001386330562566),(1542,76473450268042321884119180),(1543,1139515171947372722),(1544,68725651497020),(1545,1085494518957400239),(1546,1148548762098712766),(1547,9445872500154771898583),(1548,122060220833990),(1549,1153060609002799278),(1550,68725584339012),(1551,1139540462862303419),(1552,463901000940683289),(1553,139105066926284),(1554,28412966872728175315566596),(1555,140203907670182),(1556,57181114408977),(1557,123708951216273),(1558,9408961006405741690977),(1559,1153061708514443436),(1560,9445881516150320767157),(1561,1824027674583752780),(1562,1783495277937418316),(1563,1121517267924459673),(1564,14967038156),(1566,7423673909982550660257605573017646),(1567,9408965495159814340742),(1568,8855477611154355396805),(1569,1130504673687797908),(1570,1040453574143295654),(1571,9297978721614351212598),(1572,68726725247067),(1573,8523413684433464918150),(1574,127005875413161),(1575,1080995317645164735),(1576,1040453574210543748),(1577,132503433519273),(1578,8117490733720645304465),(1579,1148557009375371469),(1580,7674638264415596716172),(1581,8892253977669620867212),(1582,1153061709118554287),(1583,139102583955577),(1584,6493974569610130817159),(1585,140204444623064),(1586,139102583201876),(1587,57181114851396),(1588,549710667369923768267649646695),(1589,3837386691972967055367),(1590,2089231806845254059076751080964100),(1591,468430992672677956),(1592,936845489315389576),(1593,3173110225794890932244),(1594,72846562344937013403631797),(1595,5172564151737207253092909745405990),(1596,1148554810150936802),(1597,1153058408234393753),(1598,1148554809278136473),(1599,1148548761024708695),(1600,896320791733747847),(1601,123709488251033),(1602,882795695307456572),(1603,132504910069924),(1605,7969961814929762754695),(1606,122602056810576),(1607,124255820685381),(1608,8486475169637500248198),(1609,1035946675981140102),(1610,62129319985231),(1611,117110337872005),(1612,990912328840544404),(1613,468430992404308006),(1614,455617247499303321650634432599),(1615,954842291477094409),(1616,132506319233197),(1617,1148536116372553888),(1618,140754468642997),(1619,139102516609205),(1620,1121527164602957921),(1621,15839584420),(1622,140204444623032),(1623,828750302635237509),(1624,15839584452),(1625,118761685950662),(1627,9445872513350387859624),(1628,69826370822199),(1629,136905171460193),(1630,743140671451734041),(1631,69823399038481075803570308),(1632,1842020078028251140),(1633,28413077566733106960080900),(1634,161084493905996),(1635,38387896246718663949074440),(1636,123709488275637),(1637,508963937061117969),(1638,136903694655657),(1639,62129386496017),(1640,101167352160429),(1641,563003285842878496),(1642,52232909922324),(1643,137454457340082),(1644,990910679573217413),(1645,7268863942938726662278),(1646,8191327264457342091428),(1647,549493036112338997),(1648,3099161103420054618116),(1649,57180308963333),(1650,9372026984761560457376),(1651,1315084628981489668),(1652,8302034751048126169233),(1653,9445746396616225120416),(1654,1085494518957334694),(1655,8523413694331284504783),(1656,9445881521099398504670),(1657,9445881514501254799550),(1658,9445881516150522241214),(1659,572019281593229374),(1660,7969714099905478066244),(1661,62129319837764),(1662,69826572509282),(1663,544996034964021289),(1664,75264487748621270187884710),(1665,1013423728363954336),(1666,1148544913740849359),(1667,1153061708514320574),(1668,2140029502325107499012),(1669,1153061709319774389),(1670,140204712763580),(1671,118761685926095),(1672,1148554808607285455),(1673,990895282047778849),(1674,1062973771504853198),(1675,1148557009912316094),(1676,972894631594926228),(1677,9408879927867479834831),(1678,1013428677710028948),(1679,999917878962151559),(1680,76775645023140106882039943),(1681,136905372737752),(1682,136905372737751),(1683,139104396001444),(1684,8744680027829260558468),(1685,17593863946245),(1686,1148555910400819431),(1687,131956428488736),(1688,77380661420845722727334094),(1689,118761551241352),(1690,999917328870793351),(1691,10773281390098171396133),(1692,139102651064473),(1693,1153060607593439420),(1694,138003609223383),(1695,572025879736934462),(1696,1013428127484280985),(1697,138554573168781),(1698,15503753380),(1699,8302025743848535875744),(1700,1139534415481462938),(1701,1013428677710069908),(1702,1153061706366836926),(1703,1013431976714764496),(1704,1135039063399170237),(1705,4685941425712012869679),(1706,122060489294039),(1707,76473708756679523212951740),(1708,65592084914379326806704292),(1709,8892253978219376681096),(1710,139104395993269),(1711,1085494516071628966),(1712,558479892791279653),(1713,9445881516149381390512),(1714,571987392802971689),(1715,14698610903),(1716,136903694672025),(1717,1013428675763445908),(1718,76775681912113108056670382),(1719,140201894011046),(1720,1017910284151734405),(1721,140204713058524),(1722,1153058408100200601),(1723,1148557009039925468),(1724,140203907670151),(1725,1040435979876753543),(1726,959367338091905177),(1727,562979093835259945),(1728,136903493345433),(1729,1139548160517439581),(1730,1837521980522930254),(1731,98967322140813),(1732,10773137257317103992836),(1733,1139537163924217958),(1734,32989308690452),(1735,1148550408278778001),(1736,84122639941766),(1737,1144046262788145329),(1738,1148557008704381135),(1739,1787986232308531276),(1740,5839167510),(1741,1837528577726980174),(1742,1148550411634393254),(1743,38386715538020300621275180),(1744,140754200305877),(1745,1139548159443656878),(1746,9335174030110164943016),(1747,3320796782121629925382),(1748,127006882062505),(1749,29139474259987),(1750,563017031214760013),(1751,4169428084752600719385),(1752,1139540462862188716),(1753,1842018980395655174),(1754,563003285440069692),(1755,1842018978516606982),(1756,131956831363177),(1757,30830818381368988665061396),(1758,1040455223477985427),(1759,1153061709319749852),(1760,2535603286540910613948541442342918),(1761,563017029805056045),(1762,36876001039406278252265522),(1763,572024230469156911),(1764,1013431976379072665),(1765,46734747541509),(1766,1764713253186827332293595865694212),(1767,563000534513369133),(1768,131957436235919),(1769,47834259185671),(1770,77380144848953566018568360),(1771,8892402629995449065648),(1772,121504558719036),(1773,1148541614467629209),(1774,338961118978922015650238555695071896772730),(1775,950360688592978068),(1776,954875284410507429),(1777,139103388999853),(1778,6308945971),(1779,76473782525632611971645460),(1780,59930363691085),(1781,9408911456363406213310),(1782,1004372544080191591),(1783,140204444491960),(1784,572025879535558743),(1785,29017724939481407440912404),(1786,1062973771706212565),(1787,1085497816552874116),(1788,62127776014353),(1789,1135033558257049705),(1790,468425493705162760),(1791,1148554810352263394),(1793,27808430148951556166459412),(1794,1148554809680715873),(1795,11275280489),(1796,1139528367697477686),(1797,1130524467044843668),(1798,31435650406220457189179468),(1799,16980090932),(1800,9445746396616225054880),(1801,38386900045998382567800838),(1802,110621398517234025747955790),(1803,76171182140351088638034068),(1804,88859885128365020432220200),(1805,139102583201896),(1806,4612122914324513988633),(1807,1139548160517644462),(1808,140754468946125),(1809,1139547611097366716),(1810,1139543211977056432),(1811,1139534415213011092),(1812,1148550411634614491),(1813,572025878461775924),(1814,62129386627089),(1815,3837386660635610390535),(1816,810742502202318983),(1817,463901001544704022),(1818,140754468692149),(1819,139104932995253),(1820,123710025187532),(1821,508963937866588197),(1822,391843406902665236),(1823,57181517373487),(1824,1062973768954421416),(1825,5838675987),(1826,4575283464424686731308),(1827,33539064520742),(1828,1040455772629491847),(1829,122060489080985),(1830,572019281996030039),(1831,54432000286740),(1832,9298194909241751183401),(1833,4649011904371877331020),(1834,30239120080915),(1835,47832447107091),(1836,563017029335531597),(1837,57181114343432),(1838,1918569481602930360324),(1839,490925348289396781),(1840,77380661380305079072579744),(1841,1148544911861473446),(1842,9482775003198496850098),(1843,76473450434700800018735264),(1844,77380660763244850986803225),(1845,563012082338611285),(1846,999899734268543136),(1847,1148541614467727558),(1848,9445818456959444689056),(1849,508963937866604583),(1850,307043285955930541509908742220),(1851,69826371084375),(1852,140202430939289),(1853,6789226038337043488831),(1854,382838957635182617),(1855,123709689569425),(1856,14905541203348301398060),(1857,4612240023311276949550),(1858,1022438075987951764),(1859,53332622811168),(1860,139104932995288),(1861,9445746396066469290144),(1862,139104060399804),(1863,9187559531922454118424),(1865,30829305680793252013326340),(1866,136904298914005),(1868,130857387352233),(1869,18135842874295424141959174),(1870,17531416839961858464342022),(1871,508967238012510256),(1872,4058752127205888040982),(1873,572013781216305199),(1874,122060287959187),(1875,828759099802173573),(1876,1153060608667254963),(1877,1067474069577007252),(1878,100617462079641),(1879,67103352950413652806238343),(1880,3542193746401240399948),(1881,8191327264457878454404),(1883,4686022496006420889679),(1884,1148555909729673388),(1885,1040455773166313607),(1886,1918569482702643314692),(1887,1783478785128718412),(1888,64685132304258521911074982),(1889,77379554472072916932026528),(1891,9408965508355497320620),(1892,8744770122914773704864),(1893,168797335660604134706836356310732061687814),(1894,391847256133115929),(1895,572025878663061566),(1896,117661570228361),(1897,130857387704455),(1899,1040453574143393927),(1900,628949711139086504742790545576),(1901,1153061708313116851),(1902,463904850171043881),(1903,382835107062530056),(1904,37783101318059662709833774),(1905,463901001746030614),(1906,3320765255822310834192),(1907,4464575966839121977352),(1908,116561924366485),(1909,391843406701338646),(1910,549493036447866899),(1911,1787996129121157170),(1912,617055278336606225),(1913,69823804974949733726748806),(1914,100617461899412),(1915,9445746397715535364256),(1916,47832917008409),(1917,9187491977934352736390),(1918,8191327264456402460838),(1919,119860794851527),(1920,8523571287),(1921,69825297309758),(1922,3837386689776091324457),(1923,161082346160172),(1924,68726725238869),(1925,1153061709118447799),(1926,55617339782618253926080599),(1927,468400752277356569),(1928,38085258954455229361668140),(1929,126457663250599),(1930,34156250045217882449068076),(1931,69827377856572),(1932,140754468642868),(1933,116004651442196),(1934,1017921280006226052),(1935,495453140528382039),(1936,572019281593335895),(1937,887255859863134233),(1938,1040455223410622617),(1939,15436669071),(1940,2089231806845364757556692634509333),(1941,17531453733450004876681220),(1942,132503634845841),(1943,563003286044237904),(1944,1148519072197361817),(1945,68723436593188),(1946,572024229798330447),(1947,572024229798355023),(1948,3099363781346339233798),(1949,4132561606655657492524),(1950,6241869911),(1951,382819713698390024),(1952,468427692728123400),(1953,222657547345936),(1954,562996686625349657),(1955,549493036112338963),(1956,4685981958660092977200),(1957,468418346275381273),(1958,3837206520499544596488),(1959,6980083789),(1960,4686026980362446815276),(1961,68726725271643),(1962,15053106176229332672544),(1963,68726724976693),(1964,104465887043753),(1965,27203708975711765798461486),(1966,4169459613797343174701),(1967,508967238012370989),(1968,9408961006405741428833),(1969,140754602909886),(1970,9187518942350196211753),(1971,140754468700334),(1972,9371945888629166178446),(1973,30829748429675369062522886),(1974,1148554809681133743),(1975,309519165997571786765207502926),(1976,4612235519711716900941),(1977,57180980633668),(1978,4612194985665400275021),(1979,1013430326977274009),(1980,116561924366483),(1981,508963935651946513),(1982,972861642084851847),(1983,91816603746407),(1984,4575220423377497473100),(1985,995365344221339735),(1986,554003234286264358),(1987,4685981958661636603942),(1988,7342632904285299613845),(1989,4169432579004298559535),(1990,414377900196921350),(1991,468430991934283783),(1992,468430992672546863),(1993,116561924366473),(1994,13221568616),(1995,563017030140862524),(1996,50583239294981),(1997,4169432579004164341805),(1998,91813382119477),(1999,1787975784867209222),(2000,391835709247488007),(2001,508963938873499696),(2002,468412297619251205),(2003,495453140528062471),(2004,101167352160422),(2005,38083487882362272186679300),(2006,945855439496757395),(2007,1017930076434899093),(2008,828761848916770969),(2009,1148550411634614455),(2010,1837521980321570894),(2011,68725584339004),(2012,50583239294995),(2013,5963285945831363350983996258435077),(2014,50583239565331),(2015,2576173062949496708950326680076364),(2016,76473265944723366846775390),(2017,99516943417398),(2018,1148541614467260563),(2019,4058752127208773836847),(2020,29319956398883712532529156),(2021,1139528917520515253),(2022,50583374045252),(2023,563003285574426692),(2024,1819484489450373164),(2025,309518863286488021993932832784),(2026,2576078971043255406898245378867224),(2027,468400752277233669),(2028,1076490610653593680),(2029,75264155549540376290009168),(2030,4021858607171692167176),(2031,127005942538412),(2032,69825297080375),(2033,891803995416363143),(2034,69825297096763),(2035,140203907670214),(2036,47834259185683),(2037,67103352950413652873314438),(2038,1783487578738401321),(2039,1783494178157273166),(2040,1148518522240204966),(2041,16980353120),(2042,999912930085945504),(2043,999899734134227086),(2044,126457864577158),(2045,77380661294670157846077481),(2046,382836208453361669),(2047,623994324093756107126853312634),(2048,563000536124137532),(2049,68726725247027),(2050,544758604907153001017950543893),(2051,68727060734029),(2052,1010193228048634083570570797104),(2053,2292169807571370176393482675994628),(2054,123709353918617),(2055,4575283472122610491436),(2056,141304223744096),(2057,140202833797333),(2058,140204511453359),(2059,572025878663061551),(2060,689131017068421252),(2061,57179168382983),(2062,140204444491992),(2063,9298240001319225622660),(2064,139103322218702),(2065,3837283092687386517525),(2066,108310015844377),(2067,139104396042404),(2068,140204444623079),(2069,8892371099299224060073),(2070,9445872508951670194345),(2071,30238247649287),(2072,8117540287063461625989),(2073,9408915964910768808070),(2074,77078245453459833969164448),(2075,77380034145970576674177184),(2076,114905944760345),(2077,3136216737647807332357),(2078,4685981958661636546582),(2079,567488191758958631),(2080,1148554810352263382),(2081,100617260753062),(2082,75566387103578757971460242),(2083,558480992504234021),(2084,4648854256392002174998),(2085,2555799030065094259274660068925462),(2086,123315045791160495952724012),(2087,851227062508625945),(2088,8117418667880270217364),(2089,140202162667718),(2090,72241841135667322746634373),(2091,1153061707440685272),(2092,986405427121127564),(2093,544997684701659216),(2094,127005875388591),(2095,76472896973821895287046276),(2096,1824004580007124998),(2097,1076487318427582624),(2098,76472896973821895287046279),(2099,9372026980363782439110),(2100,468427692124217361),(2101,860244157368016937),(2102,4686035995257410584622),(2103,382835108136296470),(2104,1076464776895717551),(2106,16980090927),(2107,3579082729299831832631),(2108,62128916865031),(2109,508967237542346793),(2111,66525822525465),(2112,68726725238871),(2113,140203236188335),(2114,508960090381574231),(2115,887255859863134228),(2116,468400752277372935),(2117,140199880671397),(2118,8255102998),(2119,1071983720075501775),(2120,131956831232041),(2121,17593863929873),(2122,314465485176818754946649440262),(2123,138001461469350),(2124,4169459613796068098093),(2125,122058073014417),(2127,238718270792957957),(2128,140204444541135),(2129,77379554490089513927573649),(2130,1769943792292634630),(2132,124807321944247),(2133,161084896190480),(2134,1035951067718557792),(2135,1035927977974374454),(2136,9408857406568660320428),(2137,9408879909723121746089),(2138,9372026980361433440425),(2139,1080963974248079414),(2140,626465972267852926118792691858),(2141,631424986422665533904655990951),(2142,68725986926624),(2143,139104932864213),(2144,16980279383),(2145,132506655056079),(2146,132506319429828),(2147,127007888580741),(2148,53332153065494),(2149,1121514519011033236),(2150,9482775009797043257568),(2151,981903480318476494),(2152,132506654974148),(2153,71334445664062866655125668),(2154,131406136795343),(2155,21442624430087),(2156,2535452245765937192140834678652932),(2157,544961945942655001),(2158,1459212464192790532),(2159,123709756735703),(2160,75264524615086170844102863),(2161,136903627546777),(2162,122609976647877),(2163,986407079945846932),(2164,990910679572979859),(2165,29140346839060),(2166,123314270987379752888311884),(2167,1121528813467402393),(2168,41210753663090956627257500137589833881),(2169,9445854480256220954792),(2170,57181517258799),(2171,1040450275608535175),(2172,1017931177758515355),(2173,2029371555881054167044),(2174,4685756755037546512428),(2176,563012081197359145),(2177,8781690634856899723441),(2178,846779545021481100),(2179,1085494518420775118),(2180,436862909092601864),(2181,8523382169133892935827),(2183,218254735982601),(2184,1148550411634524366),(2185,118478493705750165850341382),(2186,50583239761940),(2187,563017030140936269),(2188,9335178533711067709628),(2189,7674566194725924208775),(2190,69825498677327),(2191,127008022798471),(2192,31435650406223755925422156),(2193,3837359663229853573137),(2194,27203708975708465048772612),(2195,1459223459509895172),(2196,7674638256168252833927),(2197,9445881515601102069975),(2198,990910129816895621),(2199,596753597899371894327016530065),(2200,1148557009375445212),(2201,3320765255821773914121),(2202,1297059234885861385),(2203,1144046262788145343),(2204,14228693133),(2205,2109625644049869889767679763603474),(2206,2576175538829759720132764454305838),(2207,15091224629178926153732),(2208,468418346275250181),(2209,76472860125379091265732768),(2210,132506654777517),(2211,1153061707239350462),(2212,571990141984759834),(2213,614083548195233385059802316945),(2214,28412966872745217947246596),(2215,309521885379608566890307633196),(2216,15503646772),(2217,14314894102872073764880),(2218,110016382146546708460699668),(2219,2576143351783574328584661903982636),(2220,38387232159432809629687833),(2221,14646962521644095184919),(2222,38387453335714109019439118),(2223,1139542655241158743),(2224,4575067280097163911190),(2225,140202431152343),(2226,309510702520629220342969499668),(2227,76774611649632621593542664),(2228,9371959417022582866041),(2229,855785096552194183),(2230,490925348289355796),(2231,572025875709927444),(2232,1139533865389334624),(2233,38388006882153158119112748),(2234,9298240004068071538852),(2235,623994323872363664041674342532),(2236,77380587629366378084597928),(2237,633898146676437117014570901686),(2238,623994324130699164561282875560),(2243,1080995317242536140)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613086 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2480f83af00f1 0x31e4850866b001a 0x451a176c4990ae2 0x16ac0fc43b18a3a) (w 0x2bc448843f780c6 0x27cc3f54459906e 0x11643e987fd07ee 0x15d42bb83770326)) (q (w 0x126435a89c90b92 0xec41d9852b0d86 0xbb42ca81b705d6 0x420c4128def0d86) (w 0x224c2b882e92142 0x203c017816308f6 0x2092174c47b1046 0x11ec44982e9093e))) (q (q (w 0x20fa174c80f02c6 0x127c6c088210032 0xbac4e5882285d7 0xbc23d889305d2) (w 0x2902174c80f02c6 0x16e47448cb71bea 0x2092175c5710d8e 0xfc450742ed8932)) (q (w 0x153c2738b090766 0x60c54a43b18aae 0x89441283670762 0x43142de8d87005a) (w 0xbc6588d451e3a 0xec617585711826 0xfde2bb88ad1ba9 0xbac0c1802f1529)))) (q (q (q (w 0x16f42dd8ee92272 0x15c401786cd07ee 0x19a425d8cd685d7 0x2684197815488b3) (w 0xbac2ab8459088a 0xe24153800b21f2 0x16f42dd82251dd2 0x124c366913907ee)) (q (w 0x20942b88c13005e 0x2092017c2ed0762 0xba401782eb9a46 0x140a017c163101e) (w 0xbe407802f0dee 0x3a0b1c1d71cc5 0x1632174c8a714d6 0x461a1d8c0cf0192))) (q (q (w 0x10842b543c98792 0xe2c290848887ef 0x11ee18187d28843 0x12ee292890f0ac5) (w 0xeac1d8c3b11145 0x152c74384d107fa 0x243466c44c98a92 0x140e07c899c89cf)) (q (w 0x153e00c89df1059 0x37822b5c95120cd 0x15d42bb90f91106 0x17a430882251432) (w 0xbba2c6c5711942 0xb5424f88751a46 0x552177c571005e 0x2c85c4155897e))))) (q (q (q (q (w 0x4192005d05f0766 0x2b142fd8c4b075a 0x1b2432344bf8ae2 0x1bde36986468cd7) (w 0x224e15280e705a1 0x228e095806d2031 0x275244cc5071131 0x18442bb48a78a0a)) (q (w 0x10ec2478464915b 0x284c5828f6c88cb 0xa14760491181f2 0x200c0eb8163202a) (w 0x244407c81a11426 0x200e69686b882c7 0x4f4320832b02b5 0x8fc70b822508b6))) (q (q (w 0x35145e883cf09fa 0x9143f383b31a2a 0x15c424090a11eda 0x58a0adc82f0d66) (w 0x2e040ad4163860e 0x11bc25182af00ee 0x1ff20adc53d0226 0x128c417815b02c6)) (q (w 0x1efc29e811308de 0x56e0178105112a 0x350c6a282070161 0x42844a28d150fce) (w 0x1efc5c080490ae2 0x41429e8895023e 0xbc4ef88210d66 0x33343fe864d105a)))) (q (q (q (w 0x20bc0ad8c63119a 0xecc27e8e1682c7 0x42843598b811a2a 0x208408288950ae2) (w 0x2334631882d13be 0x58c3fe80c7005e 0x56e417815b199a 0x58e1d9890d2061)) (q (w 0x81e2f885391005 0x21c0af816102b9 0x24c5c6416189fa 0x15c44b88b34847f) (w 0x12060d4846288b7 0x1f4a401c53718a1 0x1f4a488c821150e 0x5ba4a8c82515be))) (q (q (w 0x1aac3528a5d02fe 0x32ec324845b0d5a 0x260c4178cad0ae2 0xc2c223802f05aa) (w 0x208c4a889110cda 0x1a9601d86fc8617 0x1bf641680191045 0xc2e3e989110616)) (q (w 0xa5c17086a505bd 0x2fc1988d168d4b 0xaac66b43318a5a 0x2a243e949118cc6) (w 0x190c0f6830b11be 0x45ec2a990368617 0x19242b8802f05aa 0x43ec17245538c8e)))))) (q (q (q (q (q (w 0x22c4323495185c2 0x25c6412849f1163 0x2f624cec49f14e5 0x2de410f89a18bf6) (w 0xb542b888bf22ee 0xabc0c3849f005e 0x27ce4ce84f30d9a 0xccc4f989bf05dd)) (q (w 0x3b244be8cb085df 0xe441c5800f0766 0x2c7448d8dbd0a4a 0x127c0c3897105de) (w 0x33ca177c357104a 0x127c80e49718be2 0x1f4c1778825137f 0xb447542ef8616))) (q (q (w 0xf446a2818d036a 0x87c54689bd079a 0x19b416a844710ea 0x348c2b8802f055e) (w 0x3e74680402d893e 0x208445f9177043e 0xbbc0178d23005a 0xc2c157866d093e)) (q (w 0x127c53987d3104a 0x127c45987d3104a 0x15aa016c7d3104a 0x1434207896720c6) (w 0x14f401782d51046 0xb465d85711052 0xecc10f8a9085df 0x233458e90d50bf6)))) (q (q (q (w 0x233449f88d505de 0x20b42b88cbb0c8e 0xbbe016830b0c86 0x19b429e86950ded) (w 0x43621e8c02d05de 0x21d615b856b8682 0xab2459d0a1105d 0x24fc8bb800d0442)) (q (w 0x15c445f8cd71de6 0xb541d98665087a 0x22cc417866d005e 0xe0418582ef07a2) (w 0x22cc7e788209167 0x208c01682ef06ee 0x24fc2e48e309167 0x32c46a2896f1de6))) (q (q (w 0xbc16a85712142 0xbbc336830b1166 0x3f6a177c3d1105e 0x1fa42d5802d081e) (w 0xeca459c8290616 0x31441c28967963a 0x32ec32390a10d56 0xbbc1e8882f005a)) (q (w 0x172472042ef9166 0x1832130c2610162 0x49c13087bf04fe 0x20a43f485ab0612) (w 0x35147988d28824f 0x17cc22883771962 0x2480f83cf024e 0x173c16a8af71de6))))) (q (q (q (q (w 0x20bc85089451976 0x15c429e802f1306 0x6441684d7085e 0x125c411849d1042) (w 0xbbc414802d081e 0x438c54041278616 0x23ac092864c84c3 0x208c0c584970162)) (q (w 0x98430a8da51306 0x20842bb83cb105e 0x16ec86883cf1bfe 0xc2c2b88cbb220e) (w 0x108c1d783ad005a 0xeb48834125824e 0x32346284261875e 0x135c4c18823092e))) (q (q (w 0x20bc2088e23105a 0x43444be8dff12a6 0xeb415785710b76 0x208409287bf075e) (w 0xb4185812704c2 0x438c6568aa0824b 0x208409287fd0db6 0x496093802d04c2)) (q (w 0x260c41783df1859 0x3a24438882c84c3 0x1274631882f0a1a 0x49441182611042) (w 0x335a177c127005a 0x130c21e8221055a 0x18441d9800d151a 0x15c465d85e7150a)))) (q (q (q (w 0xb4185802f05aa 0x208424e893f143e 0xb4092882304c2 0x392c1d94261824e) (w 0x9842b88ca90bce 0x49c01682ef06ae 0x179c4b34261824a 0x49413085711952)) (q (w 0x1e2a016c02d024e 0x88415684c5075e 0xe2c29a8482824b 0x42842fa84be824f) (w 0x1f4a130c02f05aa 0x10f4873402d805a 0xc260c2911a85df 0x152a185c9991a89))) (q (q (w 0x1aec6df43d19f02 0x17ec13780ac8907 0x3ec48f44bf9b26 0x1b4a07dd0e9001e) (w 0x335c2bb867f0c22 0x119c16282c91cca 0xb162b8864d0c8e 0x130e2f387e7129d)) (q (w 0x7fe31f845f03fd 0x185623682c91a89 0x1b4c1a481ff0d21 0xe0407184c5044a) (w 0x10f4261861508be 0x78c16286370c7e 0x191c2b88b2f156e 0x18520ffc0fb0c9a))))))) (q (q (q (q (q (q (w 0xe3c21e864d0fce 0x164a1a4c0fb03fe 0x1141a48571058a 0x45d207dc0fb03fe) (w 0x10f410f84670592 0xe3c02287e71a02 0x348c87485710dda 0x7fe335864d0c2a)) (q (w 0x2cbc69083e91a9d 0x1bb480e81ff20ce 0x3ec69190e90ae2 0x88c25e40fb8ffa) (w 0x2a141528bd919ae 0x15c401782d5001e 0x7fc8318ed283ff 0x25bc22e87e7157a))) (q (q (w 0x1b0c2ac8571117e 0x348c666802f05aa 0x191c27884ef09c6 0x894161845883ff) (w 0x17a43088cab1a2a 0x335a162d1450ae2 0x88c152843f097a 0x179c7698bd9001e)) (q (w 0xb543f7893b0766 0xd262b8802d005e 0xd2465d85e70589 0x333432386c10c9a) (w 0x42843f342c583fe 0x15c4323896f0da6 0x13fc27584fd058a 0x3ee3fe80fb03fe)))) (q (q (q (w 0x407a0ffc18f07ed 0xb162b8917d20aa 0x20821a4d0c11045 0x27a4017438f81f6) (w 0xe3e411838f005a 0xfde0d9897d1a89 0x1aac850916318a2 0x11662b8864718f2)) (q (w 0x335c35383d317b1 0x3c75982a50886 0x108432390df07ee 0x2c1c666802f05aa) (w 0x11643698ed90ae2 0x191c666802f05aa 0x10861c787fd01f6 0x12fa22cc6591185))) (q (q (w 0x15c44a283b3079e 0xb0c09d8b6888bb 0xe444c5800f0592 0x435419a90670766) (w 0x15c44128cbb1312 0xe3c21086c9119a 0xe3e3fe864d0c8e 0x184465581b318a1)) (q (w 0x209428286471976 0x344c51c44219a46 0xf2c89c8821105a 0x6cc16482c70712) (w 0x32ec3088cb11956 0x1934744842105d6 0xb242c642eb8c8e 0x193465d86111956))))) (q (q (q (q (w 0x3ec3fe82eb0c8e 0x27a441942c9871e 0x348c17582c9107e 0xb401780fb071e) (w 0x13dc0ac40fb8ffa 0x17a411290f90306 0x2ad47d791450bce 0x3ec01681130946)) (q (w 0x154a164c7fd0ae2 0x15c401782d50aba 0x37dc6a242eb8d9a 0xb2400482c70aee) (w 0x2ad418382eb150a 0x15c43fe802f05aa 0x3ec01681130946 0xbae2b8830a8593))) (q (q (w 0x335c75c83d31db1 0x111417581af0586 0x2a1400682c5075e 0xbc16a8571060e) (w 0x13d41638692858b 0x308a185c98b0b8a 0xe3e5bd868f0bea 0xe3c27286832089)) (q (w 0x351465882c3058e 0xb146f1830b0712 0xb54542800d0012 0xb0e1838571005e) (w 0x1a0c66b84c702e1 0x60c65890370aae 0xc2c0078389054a 0x2f642c9826704ca)))) (q (q (q (w 0x15c47698efb07da 0x1914161917d165e 0x3ec01681130946 0x1ff401782d5060e) (w 0x210c3c487c2858b 0x94055823b0032 0x6cc6a283772272 0x3bec13383e5058a)) (q (w 0x2f642c991030fda 0xb0c8be8b2f1da6 0xbc16a83070c8a 0x44c25185710ffa) (w 0x45f2055c0fb005a 0x154422d8ed919ca 0x19246f786c90abe 0xb5425182c90156))) (q (q (w 0x1ff40168113005e 0x2ae07d853101f6 0x208a11dc40b0755 0x2592161c8250926) (w 0x3562162c5f10a66 0x2f440d4902b0656 0xb262b891450902 0x2aa185c6451949)) (q (w 0x20ba055c0fb05da 0x1ad441742ed93b6 0x10b423a85050a1a 0xb408280ab0c6e) (w 0x44fc75f432b805e 0x15342a58f5509b2 0x11ac7b187e6871f 0x20bc57f85f1121a)))))) (q (q (q (q (q (w 0x3e4195802f13b6 0xb4089846f0946 0x1ff4055853d01f6 0x34ac028838e8657) (w 0xe3e082840f0242 0x4141c78b950fe5 0xbc4ed882f1ec2 0x329c41680ab005a)) (q (w 0x128c3fe832b0c8a 0x3ec016811308de 0x2862195c0ab0a7a 0x13f4040815f1c0a) (w 0x2ac10386b30766 0xbc17687fd01f2 0x3ec089846f0946 0x5e43df81770a7a))) (q (q (w 0x81e01680ab0656 0x1b4a176c30b194d 0x24640ad86950592 0x11bc25182ed060e) (w 0x2ac29e802d0226 0x81e10387fd01f6 0x10f415183390675 0x17a42618a19044a)) (q (w 0x15c48a28cbb150a 0x1ff401782d5091e 0x1ee2164c0ab01f6 0x220c0bb80c70302) (w 0x253c50c8339180e 0xa8c37190c30766 0x17a43fe9145044a 0xb408984a31976)))) (q (q (q (w 0x15c4055853d01f6 0xc2c31b8aea8617 0x89416482a31432 0x32ec2f487fd228a) (w 0xce47d6430b8156 0xc2c625847d001e 0x89415186e307ee 0x45142b8802f05aa)) (q (w 0xb2425190c30ffa 0x14f407d802d0226 0xb260558cbb0bd2 0x1172185cf650155) (w 0x9fc5c087bf20c6 0x20a465d89890616 0x44c17684a30fd2 0xb429e80fb0ffa))) (q (q (w 0x2ac34a802f05aa 0x1cdc2d88c3285db 0x9f45698cb90c0e 0x32ec18585cf04ee) (w 0x20b4414840f0b56 0xbb4055802f0fd2 0x336a164c2c905db 0x407c3228ee90012)) (q (w 0xebc296914712de 0x15c407d848f0ffa 0xecc84582ea8657 0x286441190a10656) (w 0x2ac1038cbb0be6 0x81e164882f0ffa 0x17cc10386bb135d 0x20bc0558cbb2142))))) (q (q (q (q (w 0xb244178f610592 0x22b465d42078156 0x246405585710352 0xcae10382c98ffa) (w 0x3e44cf8ebb0945 0xe4447e800e8677 0x16541098ed10da6 0x98c2fa85f31d4e)) (q (w 0xcee19d8a1303ae 0xb408985711976 0xc1c055853d01f6 0xcac10387fd1232) (w 0x17ec1f9858a840f 0x18f431a826d0d5a 0x3e4251432b8c76 0x9b419d8a130656))) (q (q (w 0xc1c48c82c91976 0x3ec3fe802d0226 0x3ee10380ab0a7a 0xeca164ccbb0155) (w 0x3e446586b302c2 0x17c43fe826d1432 0x90a0b0c2c9040e 0x232c5c08a6d02ce)) (q (w 0xc2c139827f0f7e 0x5847d787e91052 0x1ab42f88649128a 0x3ec055853d0ffa) (w 0x5861648571040e 0x3ec0b082ed105d 0x20b20b0d02901f7 0x2ac3fe8e37169e)))) (q (q (q (w 0x3ec0b0882f06ae 0x1fdc6df40ab840e 0x15c451e8cb081f7 0x248638ef282c3) (w 0x198466b40098ae2 0x26dc68a4167887a 0x59e1568167040f 0x208a121c43f1221)) (q (w 0x44c05582af00ee 0x25e400742ad805a 0x40b48bc42c988fe 0xbb6156848f0d8e) (w 0x419c1378d710591 0x8942c98d93226e 0x203488f8873140a 0x9be15682ed0ae2))) (q (q (w 0xf2c10f88af1341 0x2c2e28cb1151a 0xabc01782d504de 0x15c4156848f0156) (w 0xcc41d9400b85da 0x2a345ec85c50bf6 0x2ac157802f05aa 0x88611182210ae2)) (q (w 0x419c23f89290995 0x15c422083310672 0xab4176800b0cc6 0x3c221891084df) (w 0x9bc1d982eb0356 0xab40058221223e 0x4f40ae400b85da 0x171c13482251322)))))))) (q (q (q (q (q (q (q (w 0x44e450883ad02c2 0x110c00781ab1a8a 0x16441308ab7223e 0xb408984931506) (w 0xabc156848f0ae2 0x586176800b0156 0x1334110ca0b1041 0x6ac6a2837702c2)) (q (w 0x98488f8443001e 0x44c2498a830b22 0x123c1768571005a 0xab400580ab055e) (w 0x2a0c2c883f30916 0xb408985710016 0x2e156848f0926 0x2f43f341618c8e))) (q (q (w 0x59a130c465001e 0x17ec1c98223001a 0x3a0b3c57120ce 0x245c11281dd0486) (w 0xbc16a81670bea 0x2c74480ab055e 0x59e863880d0ae2 0x33bc88f8a5704c1)) (q (w 0xc3486381670876 0x1aec2b8864d1976 0xbc16a8ae702c2 0x2ac157802d0226) (w 0x43520b3c8210016 0x32f417542238016 0x35c400784471ef2 0x88c83380751b26)))) (q (q (q (w 0x15c446681671976 0xbc16a830d223e 0x44c32680ab055e 0x1d60058e89005a) (w 0x1d465885c5142d 0x208c0058cbb0446 0x2ac08982af00ee 0x88c597400b805a)) (q (w 0x32f417583b30716 0xabc0898ac11312 0xbc01680ab02ce 0xb8a005c1610016) (w 0x139a03ac29710ea 0x1de21d848f024e 0x882093c00b1059 0x2ac016896f06ee))) (q (q (w 0x27c20b0c5710016 0x69425f88730a6e 0x1efc0b082eb079e 0x418c4a2802d02f2) (w 0x32ec01782d502ee 0x32c20b0c53d0ae2 0xddc4f88d45167a 0x258436984570a6e)) (q (w 0xb540bb816121e6 0x14f4005802f055e 0xb405580d3088e 0x103c54d85ff1976) (w 0x26e449c416189ae 0x20a46ff882f0ca6 0xbc14b857102c2 0x2ac01684d701a6))))) (q (q (q (q (w 0x242c0724161824e 0xc3488f800f017a 0x1dc2b8864d19de 0xb54410848f0876) (w 0xabc0168113005e 0x3a03bc1610156 0x377205ed0c701ca 0x19341868d230a4a)) (q (w 0xabc01782d50926 0x194c01681130156 0x2f20b0c785105e 0x1934186816109e6) (w 0x15c44128493160e 0xbc16a8077105a 0x2ac157802d0226 0x47203bc8230016))) (q (q (w 0xd445b8725214a 0x15fc17181b70f6a 0x41423780ab052e 0x15c4017802d00ee) (w 0x1ccc5eb8e3c817b 0xa5c08282e30372 0x4145ca80bc82c3 0x2f6017802d00ee)) (q (w 0x1e2430783bf06fd 0x5f413f84130b56 0x178c7ba876a82cf 0x10d40b3840f17c6) (w 0x1e8c3bc875d016a 0x1b8437386d90e1a 0x3b3458d8359214a 0x41bc2d58063052e)))) (q (q (q (w 0x38f406780c9020a 0xa5c6bf81610436 0x1dc016802f0afe 0x1fa205ac0bd0156) (w 0xbc05a89db02b6 0x208205ac02d00ee 0x20bc3618da11b32 0xbc0168077020a)) (q (w 0x9b4453817282cf 0x245c2c987b50086 0x59c34a897b156e 0x4142378297104a) (w 0xb403b80ab005e 0x5dc2ff80b50ae2 0x14741d94043817a 0x2d60ff85651c22))) (q (q (w 0x3bcc8bb800d0249 0x20b2004d0a10012 0x1da021c00b0086 0x2f6017802d13b6) (w 0x4961a08e5f0ced 0xe4c32482011a89 0x2bc2f391390116 0xa4421286230162)) (q (w 0x11bc01687eb193e 0x1243668da100ee 0x47c08e81771b32 0x1dc01781051c7a) (w 0x34c4104167805a 0xb4055816703ff 0x5820b3c6cd1b42 0x20920b0c2971afe)))))) (q (q (q (q (q (w 0x20a441780bd02ce 0x2465d40bd8086 0xabc16a88370ae2 0x277c021846f0016) (w 0x56c093802f0156 0x1dc05e8695005a 0x1dc05e846f2082 0x2f423790408013)) (q (w 0x366441b400b80ee 0x2c42586c31b42 0xb403b81050012 0x2605e8043005e) (w 0x3c52005c3070ff9 0xb6304860f0772 0x50a017c4f301c9 0x2f7a021c4410a5e))) (q (q (w 0x1c7c49740778b62 0x119205ec6e70157 0x439452d412789fa 0x56e6f68a5a8287) (w 0x1ac431086511335 0x8065fb87fc82cf 0x1ff2110cbbf1f15 0x14e45be422396a6)) (q (w 0x164067811e8487 0x9a647387fc84c3 0x9b61ed850f0a8d 0x3dc4289835b0561) (w 0x39dc5698b331972 0x2eac306426f8ca6 0xfc7fc42ad8bb2 0x3c9c03f8a6d014e)))) (q (q (q (w 0x3e5c60489a68563 0x142432984d71406 0x243489642c98a1e 0xbb666487fc85d7) (w 0x249207cc0f90ff9 0x14dc6174307883e 0xcae0768d188617 0x11b2198ce432265)) (q (w 0x3e7a19cc4fd0702 0x3ac3fe433b9ba6 0xe3e51f87fc81d7 0x5160ba814502e5) (w 0x492152c2a50ff9 0x390c88743938c62 0xee63608d06875f 0x18321e7c3711ec5))) (q (q (w 0x3a6a1e9c5d91752 0x2a4c19f83f78532 0x16844fd44218ca6 0x10fe1188b18884b) (w 0xe8a222c40f2201 0x1ff222dc9770812 0x6843fe434d869a 0xb2e16587fc8343)) (q (w 0x1ff2167c2cf0ff9 0xb343fe41ad835a 0xbf617e87fc859b 0x1ff2079c0f30ff9) (w 0xb4c3fe42d185a2 0x3d607a87fc85a7 0x1ff206fc0df0ff9 0x3bc3fe40e781ce))))) (q (q (q (q (w 0x69e0d387fc81df 0x1ff217cc2f90ff9 0xa843fe42fb85f6 0xb0616087fc8543) (w 0x1ff2151c2a30ff9 0x6a43fe4347868e 0x6be0d787fc8353 0xc520d9c1b30ff9)) (q (w 0xabc1864315855e 0xc461578310861b 0x6d2187c2af061d 0xabc1aa41b5855e) (w 0xb1e16387fc86ab 0x30222eca190ff9 0x2be43fe40c1855e 0x11f655687fc88bf))) (q (q (w 0x1ff223fc9750ff9 0x2c143fe44819602 0x12fe5c287fc897b 0x1ff2261cb6b0ff9) (w 0x2fe43fe44c59692 0x132e61887fc898f 0x1ff2271cbbb0ff9 0x33443fe44e5933e)) (q (w 0x13ae45c87fc89cf 0x1ff2278cc7b0ff9 0x23fc3fe44f59302 0x15466c787fc8a3b) (w 0x1ff22a9cd5d0ff9 0x3ab43fe45579c6a 0x15767ac87fc8ab3 0x23ea2c5cfc30ff9)))) (q (q (q (w 0x12d43fe458d855e 0x178e62687fc896b 0x1ff22f3cbd10ff9 0xabc57845f596ca) (w 0x18564ff87fc8bf7 0x1ff2310cfb10ff9 0x329c3fe462395ba 0x1a0e68587fc8cff)) (q (w 0x272a347cc970ff9 0x438c3fe4693855e 0x1aae1578a948d4f 0x1ff2225c44b0ff9) (w 0x1bb43fe46818d02 0x1bb656687fc8d93 0x1ff219ac3350ff9 0x32843fe40e381c6))) (q (q (w 0xd3e1a787fc8f13 0x385a3c5c8070ff9 0x3ddc3fe47b5855e 0x1fae63a87fc8f73) (w 0x1ff21a8c3510ff9 0x310c3fe47ed9f52 0x1fce7e587fc8fdf 0x1ff23fbcddf0ff9)) (q (w 0x21b43fe48079f12 0x21ce6be87fc90db 0x1ff243ac2af21e1 0x3bd43fe45038a06) (w 0xabe157914a9107 0x1ff2231c4630ff9 0x45143fe48939126 0x192e32587fc914f))))))) (q (q (q (q (q (q (w 0x1ff622a86311345 0x2c200bc017002a 0x2441a48ad8846 0xf7446148399072) (w 0x22be329869f10e2 0x47a459c3db0741 0x40ec15f48b996be 0x169c71648bf81aa)) (q (w 0x23ae0ca82be91cf 0xa5c1718d651e55 0x23f61ac888491f7 0x16ec31283c30af9) (w 0x242e067909e91ff 0x6544b1835911f5 0x2ea47ad48fb8332 0x3adc3048f530632))) (q (q (w 0x3dc45698b331e2e 0x433435b49118ca6 0x18ec24549198d72 0x24961c585331a0a) (w 0x24e641c80191081 0x24ee33382a30c81 0x24fe22e8ab90be9 0xb422fccb0f0bf1)) (q (w 0x25224a2c2a3068e 0x15e24a4c48d0876 0x126c6b5494f897a 0x3c6078891e92a7) (w 0x9ba48fc1831ce1 0x367c599426f9be2 0x25962dc8bc092c3 0x21124b3c46f18c9)))) (q (q (q (w 0x25d641d884f15da 0x20944108aed18c9 0x259c416497992ea 0x20b24bcc97912f7) (w 0x30ac81049818032 0xfec20985670f7e 0x266641485a70c1a 0x894331832d15e5)) (q (w 0xcb61a4852502de 0xbdc53381c91265 0x7262e081ed101e 0x3aa424583f12041) (w 0xcb42e081c90c7e 0x5cc34a899918a6 0x72640783490a4a 0xcb614a86391bcd))) (q (q (w 0x299c4138df31f0d 0x1f4c069832d05ee 0x30ac8108563092a 0xffc1dd84130f7e) (w 0x182430685af07f6 0x7245a188290b4e 0x7b441285251302 0x111c41683490aba)) (q (w 0x7264128183101e 0x246c24a91430975 0x1843e987bf030e 0x1fa470381fb00c6) (w 0xd2441285250392 0x9644bc8447105a 0x9241ad824d04a2 0x441c41441c986ae))))) (q (q (q (q (w 0xcb6004882b0b4e 0x20c2e484f707a9 0xf56220851e8107 0x2fac7ef80830766) (w 0x1efc06983151be6 0xfec1ff841322a2 0xe7c83f837706f2 0x14f423787e900c6)) (q (w 0x2bb441085a70226 0x20e004882b1052 0x42d46c98d71197d 0x20c0ed85711d32) (w 0x9f47a840838d2a 0x1a8c35486a10bb2 0xbc46f981b706ae 0xef43f483151242))) (q (q (w 0x10b422984551b52 0x44c237848b0c7e 0xe2c8a880d30012 0x208429e808307ae) (w 0x20e414852515da 0xa544d190251355 0x20bc46c80091056 0xc5457688210106)) (q (w 0x7b4089800922a2 0x2bf44c241db8ae2 0xaa4859800f034a 0xffc89943bd8ae2) (w 0xe7c1cd84d30866 0x15f225dc45708aa 0x12ec1bb84c11716 0x694416900709ee)))) (q (q (q (w 0xbdc7f886ad101a 0x169c74c85cf077a 0x178c06980091056 0x14944928c450722) (w 0x1fa45338aed1042 0xb54041882f03b6 0x369c0e640839052 0x10cc1ff840916aa)) (q (w 0x2f42f341cd8862 0x7341cd837706fa 0x3f445b41cd8866 0x24bc38b87230db2) (w 0xddc1be85e7052e 0x15fc3f481cd08aa 0x2441585a7205e 0x1b84387817c839b))) (q (q (w 0x104c07e837d03b7 0x41fc091811f073e 0x169c81781cd00c6 0x20b20e6c0091056) (w 0xcf47078da71822 0xc4c83f878b07fe 0xddc22785e70fd2 0x20ac41481130722)) (q (w 0x32c06980c70012 0xecc0408350877b 0xeac7f784ab105a 0xffc204818f120e) (w 0xef4665839b0f7e 0x169c1c58db70dc2 0x32c06880d3018e 0x14f4004882b039a)))))) (q (q (q (q (q (w 0x2bb4410880f1052 0xc8413e8f06877b 0xb8c0fd8bad049a 0x179c3f481bf05ca) (w 0x404028839f06ee 0x73406980d1077a 0x169c4078aed1042 0x14f4004882b1052)) (q (w 0x242928874839b 0x1b342784321892a 0x12ee0ca8fdc877b 0x3f52278c3e515ad) (w 0x147e2298457077e 0x44f22aec3c10b69 0x40544c845e387a6 0x197c345868d1252))) (q (q (w 0x95412c89628bcf 0x16a413b860d04b3 0x8642ae8f568d5b 0x203631586768abb) (w 0xeca43ac2771805 0x10f41d94925944a 0x16f40d7857c9267 0x142c2e98f1e92f3)) (q (w 0x2666662819c930b 0x267e21d848d1a95 0xb424d0c6c519e9 0x1ec60049ab835e) (w 0x29f448e49af8aa2 0x1e744e086e51866 0x19cc2da911d0f2e 0x26f612c869e9373)))) (q (q (q (w 0x26e24e5c2fb0a05 0x13f462a49b98466 0x14ce29987e693bf 0x383a4f9c5131565) (w 0x3f04315833d10f6 0xc644dc487b8d3a 0x3e5c26b89a7222e 0x11524dcc65310e2)) (q (w 0x234c60849f5885a 0x19941ea49fb91f2 0x27fe365856687ab 0x417429b86d51d51) (w 0x355c1a989912136 0x103c82d4a058012 0x283e1ff86069417 0x1ff2509c4950909))) (q (q (w 0x15d42bb83770326 0x19c09447fd81a6 0x286606986a480cf 0x437a512c4331e8d) (w 0x39cc7c24a398926 0xe6a51ec5d107a6 0x3e1251fc379080e 0x3e8a125cba90496)) (q (w 0x14621ecc3d91eba 0x29762678a4189aa 0x67421883791989 0x23b42298457003e) (w 0x7145cc4a5f81a6 0x71608088db05ca 0x236e4b1803b1141 0x55689c83cb02a9))))) (q (q (q (q (w 0x380a1e5cf9f1f19 0xb42535c457076e 0x103c3bf4995932a 0x29ce2d690888eff) (w 0x2fa53ec5292145 0x423a05fcd490182 0x646324a8187d2 0x2a16082903c9507)) (q (w 0xbaa4dec35b1379 0x1dcc6cb42eb81ee 0x144c1f047738ed6 0x410a1f0c3db0bb6) (w 0x1b5478c41df83be 0x2a2607c8e27150f 0x19e2546ce990fd1 0x18543f449d993b2))) (q (q (w 0x59e26681668c2b 0x124c291888f0909 0x4354627488f8d86 0x223e0048493111e) (w 0x27f2194c32906a9 0x40436c49fd89ae 0xe445b4a9181fa 0x1c8c54889d71dbe)) (q (w 0x3a0201cc92f0e2e 0x2042391c35b0172 0x40cc2ca4a95988e 0x5540af4aad8b26) (w 0x2ace0e6882482ab 0x2ad61d9897d190d 0x1f0a01cc2970071 0x1fa23e0c7c10032)))) (q (q (q (w 0x8543f441a98352 0x1f0e2d08bbc842b 0x37e06f82a5059d 0x1f22136c26d1fa9) (w 0x2bd474f47c9881e 0xb2a55cc83d106e 0x14642a44abb8c7e 0x18e41664ac18fe2)) (q (w 0x2b362d48002958b 0x2b7628983db1699 0x2b7e430842b0005 0x3c12035c06b0fd1) (w 0x2bae2868ae78b4a 0x254a4ecc9d913dd 0x8443f4495381da 0xffc86e89688423))) (q (q (w 0x1ecc36c86ad0eba 0x10dc14b8b1b0332 0x219a4b4c33f086a 0x23cc3788af180b6) (w 0x16b421b8a4312d2 0x11da4b4c2971636 0x3ccc3998af115de 0x35fc2d688f31016)) (q (w 0x3a0c61e4a43852e 0x1eb40f786330ca6 0x1ccc39c8e570ede 0x7be0cc82970f66) (w 0x4142c981b71dd5 0x2bc618c8bfc8f5b 0x371a579c3dd09d1 0x16c45cb4af78392))))))))) (q (q (q (q (q (q (q (q (w 0x2bfe00d8ce095f3 0x13940af4b0191b6 0x2c1e04080a8960b 0x5aa587c3771839) (w 0x335428a4b198116 0x204c0238e08963b 0x3e345e6906e964b 0x393c1178c9514be)) (q (w 0x169c06988ed12aa 0x443c5e6811e965f 0x10cc1bc876b1f1a 0x114c22b8cd5192a) (w 0x1a4259ac5a71c9e 0x236c7c64b3d9676 0x1b146d046a58d4a 0x2d2e3638f189693))) (q (q (w 0x2d3606384ff08d5 0x209a5a7c3990a95 0x19a40214b538012 0x2d8e29a8d1e8087) (w 0x1b249ccd8b1271 0x62c657406d8316 0x2da63628e6096cb 0x29f20b1c0f702c5)) (q (w 0x246984a7d8312 0x201e17d880696d7 0x21b22cbc5e90b2d 0x167c43a486d85f6) (w 0x2de60048bf090eb 0xba2341c6bf0d05 0x63c05a42e98302 0x92e127824a816b)))) (q (q (q (w 0x3f4a127c0091231 0x62c451491989ae 0x24fe0c0893e9147 0xdea3d9c1990f65) (w 0x34400b437b8b42 0x3463368ffe802f 0x1fa2145c28b0fd1 0x68c3f4428d851a)) (q (w 0x6860d087e88347 0x1fa2180c3010fd1 0xa1c3f442918522 0xa1614287e8850f) (w 0x1fa2101c2030fd1 0x1c43f4407380e6 0x1be03787e880e3 0x1fa2034c0690fd1))) (q (q (w 0xbfc3f441a7834e 0xbe617c87e885ff 0x1fa20e9c1d30fd1 0x75c3f441d583aa) (w 0x7760ee87e883af 0x1fa20d2c1a50fd1 0x8143f441ab8356 0x82610487e8840b)) (q (w 0x1fa20ecc1d90fd1 0x8343f4400b8016 0x82e10587e8841b 0x1fa2109c2130fd1) (w 0x7b40f3420f841e 0x7a60f681e883cf 0xc4a0dac1ed0369 0x7b418a431383da))))) (q (q (q (q (w 0xc360f6830c862b 0x9ba0f6c1ed061d 0x12ec78b426f8006 0x6a42bc430f8682) (w 0x125c455864c8977 0x2dee0ec800e8fd3 0x9647e34b85901e 0x142c5cf8dc0971b)) (q (w 0x35fc3138e5704b2 0x70467f8ae71dba 0xa5c2d08f8f1706 0x2eee13281e69757) (w 0x2a0a5dfc3010c91 0x63c5904bc188de 0x47c00a82ba9643 0x2adc6fd4bd1819e))) (q (q (w 0x7640f28e5097af 0x2f660d2820e83cb 0xfc5f8cd5f051a 0x7946fd8bd70b5a) (w 0x82434241e59152 0x1c434242098046 0x16f4655468585fe 0x2fc41048d5f17af)) (q (w 0x2fde4548dfb0b5a 0x45825fcc2ff05e5 0x1bc0584c039522 0x2fda603c07d0516) (w 0x12220f2ca6503ca 0x163c6e44bf78952 0x22b22c7cb790d72 0x17cc12748ad8522)))) (q (q (q (w 0x3ee43734c0986e6 0x143c6c24c11a0c2 0x23e2611c54d0a96 0x1364287853f07a6) (w 0xa1c1124c2b8ca6 0x3c9c2454c2d851a 0x40d40b98637185f 0x20c2618c17f0a6e)) (q (w 0x22c0f44c3b8a4a 0x310e3b29126987b 0x2f7a507c5d3141d 0x1bac3b5876507fe) (w 0x311e02c8051221e 0x6d2625c28518b1 0x18b434340298052 0x1f8402387d4989b))) (q (q (w 0x1a4c0238938989f 0xd5c781469388de 0x314e532893985ea 0xa6479986ef0571) (w 0x316638c872f067e 0x240263ac1d905e9 0x240621d8cb31a1e 0x4c40968c8b1295)) (q (w 0x5040624c798042 0x5068358c30818b 0x10ec8b18d11219d 0x1ae2426c84d18f7) (w 0x2e0c2e7862f12be 0x117a4afc1c1159e 0x32446594c87870e 0x15c40d589e49913)))))) (q (q (q (q (q (w 0x30e41c0812693cb 0x17447bf8a06824f 0x322e7938172940f 0x409c4274c918912) (w 0x3bc0d382d2992f 0x69e2118b0681df 0x32ca644c43b1911 0x10ec6498c9f807e)) (q (w 0x29943424ca18012 0x8540f582108d0b 0xbcc3dd821283d7 0x74c11247bb85ea) (w 0x1ec41b482a705ea 0x235c1548b7a854f 0x8f40074ca591b2 0x5bc0b9813b027a))) (q (q (w 0x174473d8ad0847b 0x13d60d484f4994f 0x32a600f801d11e5 0x1eca521c9691485) (w 0x32be47989ef067e 0x181a659c33f1b19 0x7d265ad1011e22 0x15c45104cb79b5a)) (q (w 0xf0479d4a21984e 0x32fe5328ab69977 0x1fc630c06918c1 0x1eec1084cc58516) (w 0x2ed44948d729993 0xe5460c8bf6999b 0x78c1c889ac97ef 0x26b61be8ba683c7)))) (q (q (q (w 0xf411281a10429 0x1414573403d83aa 0x13f45ee4ba79ff6 0x75c6764cd18fce) (w 0x349c7128a2a99b7 0xcbc31a8c2d0aea 0xcbe2dc88f71122 0x220a571c52115c5)) (q (w 0x40846df4807900e 0x3c8a162c523058a 0x34c47b8619067a 0x6d2441c7d10c33) (w 0x45443f540318062 0x6a42be4ce18b72 0x2f4c4e3825c99cb 0x6945134bd38bca))) (q (q (w 0x199c1d985f3044a 0x15c435a91470d6e 0x6c41c28b3a944f 0x148c7fd41b18b92) (w 0xf601e820c870b 0xf147458ad90765 0x17260488c3c878b 0x330a1e2c48d0789)) (q (w 0x11cc31884351216 0x2cee7458e3895b3 0x29a5ebc1a517ad 0x233c13980af0792) (w 0x1a42053c5cf1ba2 0x44ea467c4cd1322 0x115c7dc8cd51796 0x103c46785471c9e))))) (q (q (q (q (w 0x30f680888211052 0x91a679c5371349 0x33d60d2807f0516 0x34062e381a50aed) (w 0x1ac683c071001d 0x1b5c32f8cf29a17 0x2dea688c80f0c86 0x34423ddc7bb0346)) (q (w 0xaa46854b7b82fe 0xbfc46c81311a23 0x2dec2508b2502fe 0x188a250c6430dae) (w 0x2fda5bdc6ff0352 0x122431f83ef1902 0x14dc1b8848514c6 0x190c254865f07df))) (q (q (w 0x128440786430dae 0x190c36b8db91c36 0xbe40ec87ec8943 0x344e6dc87f48fdb) (w 0x345e40880031025 0xc1629b83710609 0x1286689880f0942 0x3e6a68fc44f0735)) (q (w 0xdcc4674d218456 0x14645078c310b5e 0x34bc3f8854d095a 0x197c6dc846f0d2a) (w 0x348e414840f104e 0xcf42e38c3d11d1 0xdcc4508a1913de 0x5dc81a83571196)))) (q (q (q (w 0x20844138b7f1a46 0x128423786950cbe 0x393c64a48e99b72 0x30c41ab8a190d4a) (w 0x2084413882909ae 0x128408988e9105a 0x1dfc1d148e988de 0x115c22a80150862)) (q (w 0x1dfe06a8ca911e6 0x23a668988e91049 0x1882618c1a90415 0x2a9431041a18342) (w 0x135c2a681770352 0x2dfc5bd86d7105a 0x208441487f5081e 0x1bfc6dc86950c86))) (q (q (w 0x1c5a474c82511d2 0x232a552c92f1806 0x122481a8b7b8562 0xac42444c3d8a6e) (w 0x283a689c8cb0516 0x1e7c1ee83d90b6e 0x153454d84ad0a32 0x209c69787f10e5a)) (q (w 0x36e4414840f0006 0x197c689903487b3 0x2cd408d83a08e5b 0x1cb441684d71cd6) (w 0xf640bb81790f7e 0x1f4c3fa840f16fe 0x1a5441088271052 0x23a425484a11b72))))))) (q (q (q (q (q (q (w 0x34f435a43d98c86 0xf661ec88248943 0xb9e65182e70765 0xc2c46586110d71) (w 0x12ec67289790c6a 0x31c0aa46118a6e 0x44e46da8457067a 0x8520aac4d706ee)) (q (w 0x2514143803d1a0e 0x1bfc06f80eb0c42 0x44a4007472d8352 0x30041d98ab50846) (w 0xa440d486112272 0x1fd466683d88c23 0xa9a474c8270b42 0x203c46e8215034a))) (q (q (w 0x189c63549798226 0x1dac4e083cb0cea 0x300614b8dcf0b42 0x12ac635c0930765) (w 0x356c0578c010957 0xa4403989790316 0xfec1fe84110f7e 0x135c2ff87f10a9a)) (q (w 0x6940aa857c92f3 0x17b46f54c018b7a 0x27c40b982251e4e 0x300434a8b7f1196) (w 0x1fd41ec897902ee 0x23a441688270b42 0x17b61ec872d1042 0x23b44fe84df08ad)))) (q (q (q (w 0x25e626b80d309bf 0x1efc2618b810c21 0x1f4c8b189791852 0x23a441685ed0952) (w 0x208441385a10fea 0xf6641283d90c86 0x23922f6c2ff1169 0x184632f86bf0f52)) (q (w 0x148c35f8ff31b7d 0x14f43218801105a 0x12542f647a987b2 0x27bc063812a8bdb) (w 0x1c5a472cd0b092a 0x32a40ce8f150e62 0x115447984d30ce6 0x4ac21680c708a6))) (q (q (w 0x3f1468584951626 0x239419f8341200e 0x342c2f6880f031a 0x200441388291f8a) (w 0x36e41ec86430f52 0x11542168e6e8bdb 0x2a4c64a89988e63 0xae415f862b0c5e)) (q (w 0x1ea680388bf1f6e 0x325450786731c9d 0x234c87a802c91cb 0x239452f84d30ce6) (w 0x20b465987a90682 0x20a43e980d30c22 0x36e41ec85ed104e 0x3abc6838132805b))))) (q (q (q (q (w 0x1bfc24a80eb031a 0x2540b641339f8a 0x53622e84e5029a 0x2bc040808f0765) (w 0x17b673f808fa252 0x5cc31b8f271cdd 0x892308c523206a 0x44a4057807f011a)) (q (w 0x17b489590df0ab6 0x139427a408d80d2 0x18422adc7ed05f2 0xffc30645ed8306) (w 0x401c7db8f1513f6 0x13dc20d8c068f53 0x1fb603f8b05001e 0xdac3f6828b0119))) (q (q (w 0x60c26185ed1196 0x148c09987d2811b 0x1b948a987a88267 0x17b61ab85ec86d7) (w 0x1d9c00383ff17fd 0xb8409b81010e0a 0x2dc432b829d064e 0x234124845c800f)) (q (w 0x1c66787bf06d6 0x3edc2ad880f0bda 0x4cc341882d200e 0x1e6dc88271052) (w 0x1c11388cb0c21 0x6a455d40078306 0x1f4c13484951626 0x1efa099c007067a)))) (q (q (q (w 0xcf40998ccf011a 0x190c4008829000e 0x20840168db907b2 0x2ed4810832e800f) (w 0x3d8c1d9402d8d8a 0x358a046c6c51342 0x6a447f83b30832 0x59c5b441338d8a)) (q (w 0xf541d984190bd6 0x148c3628183123e 0xdae185828d02cf 0x17d21eac2551d39) (w 0x20020d0c6ff0342 0x20b2016c643005a 0x1b14400802d06d6 0x1e32183d9000e))) (q (q (w 0x115a016c1b70419 0xdae06980391952 0x282443e82971549 0x156e02a8ae087b3) (w 0x2d5c00a801311e5 0x34f461e40139952 0xe844bb83308bdb 0xcc6207898519f6)) (q (w 0x368c6ab85f7136d 0x298c4c48149028e 0x51e0ba865f0a6e 0x258c14581b70415) (w 0x4720a4c3571196 0x1b5c1824175a2b6 0x39e412183b28417 0x171c67a4243830a)))))) (q (q (q (q (q (w 0xf745c58d56860b 0x17de26684cf0a32 0x2652341c8071bb5 0x15f42bb83770c7a) (w 0x32123f6c5af0f53 0x137a403ca1d06ee 0xdaa26fc81d152a 0xcf43f6436b89ae)) (q (w 0x3c544d986088fdb 0x33c1a0867318da 0x23cc6d58f33056e 0x3422304c59b052e) (w 0x27bc4798cb30682 0x152c2fb854c91a7 0x109a2fbc6431722 0x2c41f58247078e))) (q (q (w 0x28fc5b643c780fe 0x151c1bb8f7316e6 0x181c2d788cf0aea 0x232c12785cf1ebe) (w 0x15c4336865f1a02 0x234a472c40f1812 0xd5c50c89631ce6 0x239436b882d144e)) (q (w 0x14dc321840f0026 0x15c4682880f08de 0x20945ad8829000e 0x20a42d387f491cb) (w 0x3322472c8e511d3 0x2aa453282ff0d0a 0x24a46d148ff8ae2 0x239447f87d2932b)))) (q (q (q (w 0x18fc17b4999800e 0x15c468083692162 0x12124dbca652106 0x44c2548b7f1ade) (w 0x299434a86431332 0x2396474800711ca 0x25f68b1897d0af1 0x25f2162c6bf0589)) (q (w 0x148c24a8c510356 0x1cc24bec5711a0a 0x34c4d18039003e 0x15fc4be87d3039a) (w 0x2394003880f052e 0x7343fc88e4839b 0x125417f8efc839b 0x20e04187d28e63))) (q (q (w 0x299447285230e62 0x23944008007039a 0x2f5c4e441cd8c86 0xb7c1ab8b7f0d72) (w 0x336c0db8a67052e 0x179434a8571184e 0x4132398c007039a 0xde40838dcf0dd6)) (q (w 0x374c2288d9906fa 0x444453383d7052e 0x208c21785ff184e 0x20941a4882d09ae) (w 0x1cc60e680070e62 0x18d45e98d051711 0x38a4362852319e2 0x190c0e687311002))))) (q (q (q (q (w 0x103c80541cd800e 0xdac3eb47318026 0x239606989fc86d7 0xb4a4bec5a70fb9) (w 0x15e450883cd1aa2 0x26662b881a90aee 0x27da4fdd151101d 0xb3a4fbc5710352)) (q (w 0x336c50882250546 0x283e2b888a70352 0x89250ec2a30595 0x14b4220893b1812) (w 0x3404682898b0766 0x1c0e685710352 0xa2c0584a67905a 0x1a54ac18100fe))) (q (q (w 0x2a9626b81cd13ee 0x299a582c4d713ed 0x17d2533c825154a 0x2a962b888a719b6) (w 0x2dce66d86351671 0x1c53381cd1549 0x7340038b050dfa 0x1eb440a46fd904a)) (q (w 0x3f8a533c57122a2 0x2a961c881dd00d2 0x365481080fb1aed 0x3ee37e80070d7e) (w 0x13340c18a111d55 0x15e41e685cd13ee 0x1c2b881a90aee 0x1bf407d882d039a)))) (q (q (q (w 0x4cc1018a0e81f7 0x1c07d8e29184e 0x8fa07dc6fd039a 0x3ec41041338516) (w 0x1d841bf839a81f7 0x1b820e6c40f0ed6 0x26ea101c727000a 0x339a11fd0bd1d7e)) (q (w 0x1b9c47989ef0e3e 0x234a35fca4f184a 0x1445080d90442 0x366379872715de) (w 0x2adc556803f1991 0x3542379ca650ae2 0x41c476346fd879a 0x29ca1b7c21f06de))) (q (q (w 0x348c2544a0f8386 0x5dc2e78c690c86 0x203c6798a6306e2 0x3ec2d4865f0a6e) (w 0x2e0481a4a73904e 0x1a544738b7f160b 0xd5c00c88230cbe 0x208c53988271dba)) (q (w 0x29ce41480fb0032 0x208c5ffc20b101d 0x3ec5668a730c86 0x14147358bce9803) (w 0x425c2e48a9c979f 0x2a766798ca302e6 0x3096242863712bd 0x1a543218bcf0952)))))))) (q (q (q (q (q (q (q (w 0x29cc0a080fb0b52 0x5064138c0101f6 0x3b8c83c801311dd 0x135c7de8acd0b52) (w 0x20b442084d7165e 0x3ec5668c010282 0x2fda0a0c82914e6 0x18fc64086b921aa)) (q (w 0x29ce24284890c6e 0x2a720a0c1411049 0x203c0c18a9d86e2 0x2cbe0a080fb0a46) (w 0xd5c612855f0c21 0x148c5978edd1ff6 0x209c07d85a30282 0x2cbe13381e88abf))) (q (q (w 0x504044855f1045 0x30242f889948283 0x203c32f814114c6 0x26560c58c548abf) (w 0x157e41685370abd 0x298e33686430415 0x157a3cccf9f0f31 0x1a422afc80f14c6)) (q (w 0x298e49483b30b96 0xd5c2e388cf0d49 0x89453183d71946 0x30244c489f11322) (w 0x44c237814102fe 0x298e416855f0cbe 0xcfc5e7c6571f2d 0x23bc13b80d69803)))) (q (q (q (w 0x2b944b189d7173a 0x35fc26b8fbd1802 0x16a4237869514c6 0x157c7fe82970226) (w 0x35e29b882501f6 0x157e46b863f2175 0x35c07d89d10fa5 0x298e13b907a81af)) (q (w 0x41bc35480fd0ad5 0x20a406b88248ad7 0x163e2c782f681af 0x163a61ec1ed1e49) (w 0x284c31b863f06e2 0x190c1628c3d0a46 0x163e07d80d70282 0x20b406b82c50281))) (q (q (w 0x236431c855e858b 0x20e041880e8abf 0x35e2c780d70282 0x41bc2b58b5f1fd9) (w 0x21f44858cb30283 0xb1414b87d301a6 0x20a407d858f01ae 0x3ec566882301af)) (q (w 0x3ec5668822858b 0x163e51188428ad7 0x35e07d80d7058a 0xe2c829863f069d) (w 0x262468685f50766 0xb16604847f01d6 0x257a61ec5a912bd 0x1a54413833716fe))))) (q (q (q (q (w 0x16a4416865f0226 0x8924afc0d701f6 0xb144af493b9276 0x1a545bf80d7105a) (w 0xfbc61e880e858b 0x3ec16286430952 0x1a545bf865f104e 0x257e0e086a887df)) (q (w 0x200a1f7c3ef1059 0x30242fa81ad0952 0x3ec32191510626 0x14dc1f782c501ae) (w 0xb1675e8804835b 0xfbe0898695066d 0x30f672e8ebd1ca9 0x209c36b8ffb07dd))) (q (q (w 0x3ec2d480d70c86 0x2e6a1f7c1ad0cda 0x9dc13e8ea10c0a 0x2b2c402895f022a) (w 0x209c3e98bff0382 0x135c33685a90c86 0x35c07d83ef1546 0x6b21f7c537035a)) (q (w 0x323c784495f9546 0x323c3034bff983a 0x2ffc28c83dd1ee6 0x2e848038571035e) (w 0x5dc23786950a8e 0x1b5c20784d70b52 0x19b407d80d70c86 0x14dc4af83ef035a)))) (q (q (q (w 0x3d459182d0835b 0x257e254848487df 0x1ef20d6c1ad1049 0x3ac451812b155e) (w 0x3f1407d85a9030e 0x35c0d684950d06 0x1ef602981f88d07 0x228c0958aaf0f8d)) (q (w 0x3ec2d48683184a 0x148c24a80d701d6 0x1172341c1ad1f8a 0x18fc01182d11672) (w 0x3c589812b0c6e 0x148c24a80eb1d5e 0x6b406b86831f8a 0x2abe61288268d07))) (q (q (w 0x1a0e0d681870d05 0x28424d5c34d1355 0x117449f84818902 0x3ec54e880e9627) (w 0x6b404181ad0a46 0x1a0c3e94b238d06 0xe142aa8b129743 0x9cc30885ed06e6)) (q (w 0x7040c986a90f6e 0xc4c5d088271842 0xb54341852301ae 0x3ec0d685a91646) (w 0x13943c545558c86 0x78c0d9800e8bdb 0x11740a68b390fde 0x39ba0a6c4c3069a)))))) (q (q (q (q (q (w 0xb4c27283911576 0x7e40db859483c7 0x15c403181e30326 0xd3615186e283c7) (w 0x2e84559814d03c5 0xb54291853d0626 0x155407d85a91646 0x1a0c32180d7035a)) (q (w 0x28da06bc1ad0306 0x53670781af0b8e 0x6b65f6906117cd 0x15ac06bc0d71051) (w 0x35e07d80d70b1e 0x2eb20f1c4a914e5 0x2fbc54881170e2e 0x35e06b88208aab))) (q (q (w 0x32ba2b5c60b1969 0x163e14b8b1b0de2 0xefc74184371b89 0x36c5f181b921f6) (w 0x3d2c880860f1fae 0x38f403188090d52 0x36e0828899081e 0x28c2020c041165d)) (q (w 0xefe0cc80d51f4a 0x208c2cacccd1059 0x3a305c0d71302 0x35e484189c90362) (w 0x16bc3f541b196f2 0x17945bc86510cea 0x6547c883648c23 0x1a0e33c88870c4e)))) (q (q (q (w 0x7dc31682b51009 0xd041b28b591f22 0x3ef41df8c010d06 0x4ec0d8436589ae) (w 0x2dfc0bf82e702de 0x209c40786950fa6 0x34c1a091548363 0xd940d88e1d11ca)) (q (w 0x19b41ab80d70bfe 0xd7c3a8878f09ae 0x16b430580fb0d2a 0x15c0cf41b181f6) (w 0x7dc0fd8c77045e 0x45442c58827036e 0x1a54407833716fe 0x6c42d6805781f6))) (q (q (w 0x1a541af87510e32 0x182c26b835701f6 0xb9e51188228363 0x6c641280fb0362) (w 0x135c6da8b8f0cf9 0x2f6c5bb882c86cb 0x208c1ab85ff0d2a 0x23ba341c0d71302)) (q (w 0x3ef47fe803700c6 0x1b8c2d681fa8dc7 0x3ef46bf8ae513ae 0x135c7fe82971802) (w 0x1c8469b880a8dc7 0x195c3cb879f0dca 0x19e41b28a1b0c56 0x45544fe46f189ae))))) (q (q (q (q (w 0x1d1c1a1471989ae 0x40fc0fb819f0e36 0x115a0cfc6f10632 0x67a378cfa51fae) (w 0x67e26b86f10dc6 0xe64030817b0a99 0x1d5c3898c110e8f 0x7dc0fe81bf06c2)) (q (w 0x1bc46da867d0462 0x19f610b821909ae 0x1d5c06587130e8d 0x21dc0df83611f56) (w 0x8cc0fb81fd13fa 0x135c378867d045e 0x1b8c0cf82170432 0x16b407d40cb8b5a))) (q (q (w 0x1a5423780ca833f 0x6c407d80d70bfe 0x2de441340cb8d06 0x3ec06582e68363) (w 0x247c04640cb904a 0x1b141ab852b03fb 0x209a065c0cb01ae 0x179407d82e79ff6)) (q (w 0x22441185230d6e 0x114a1b0c0d70d8a 0x7dc63b82b51596 0x3ef41df8c0116b2) (w 0x13c608467d89ae 0x15c2c5871f036e 0x1a5433e86f1066e 0x2d72027c4d701f6)))) (q (q (q (w 0x3ec33a8c270b5e 0x305432884d701ae 0x13c41385e516f2 0x182c33680d7104a) (w 0x2b2c162404f8a6e 0x1bc477381c1006e 0x2f1c35b403789ae 0x2f6c29b8bb9177a)) (q (w 0x3ec06b85ff0d2a 0x30047de8ae480af 0x209a162c4d712c6 0x135c37882c50c22) (w 0xb5406b8bbd104a 0x13c02b866d01f6 0xb14412404f8196 0x14dc02740579ffa))) (q (q (w 0xcde1b8881c809f 0x203a2cac59501ad 0x14c6d3461186e2 0x1a0e308804e8cfb) (w 0x1b8e6138d791775 0xdc08b8acb1009 0x209a01bcee70382 0x35c01b87578dc6)) (q (w 0x254407d859505aa 0x165426b80570de2 0x1a0c07d804f0196 0xdcc49f4037904a) (w 0xc01b8822809f 0x135c1a08886806f 0x15e07d81950c16 0x6dc0fb822f18ed))))))) (q (q (q (w 0x27ec5bf88270b16 0x15c26b80fb0d2a 0xc41188250c16 0x208a02bc611006e) (w 0x35fa0fbc0030b2a 0x8cc33a458b852e 0x19b40d842338cf2 0x1d5c41185370363)) (q (w 0x18ac32882df0382 0x32c0fb84d70466 0xb5400180d7006e 0xde412805701f6) (w 0x268435a86650765 0x1b1448f85230d8a 0xc41180d70a46 0x1b8a02bc611006e))) (q (q (w 0xe141b0882705aa 0xc411805701f6 0xde06b80370d8a 0x3cea02bc3710dc5) (w 0xda065d0031cb2 0x12c0fc4037833e 0xad47cf882716b2 0x1e5c38c836501aa)) (w 0x17fc39986e51762 0xdc5e18fbd01ae 0x12e26b80fb174a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,66527433515093),(2,10847144930335655264275),(3,1148544363044741160),(4,2040039),(5,136901613223976),(9,4169432588349610565637),(11,382835107062423557),(12,16979255381),(16,972878685320454277),(19,66498447197157976790220944),(20,774709855079800873),(22,828759099465596967),(23,123709555384467),(24,887303695665373225),(27,1148534461332889648),(28,30830744594392693826854916),(30,56221839806623085169639464),(32,126455045546025),(33,120960977658043),(35,139102516093015),(37,42373807844777393386451045164146663470),(38,62129386430471),(39,9408830374523186585652),(43,1148550411634335785),(46,436871705521192977),(50,257522661221307960915172458512),(51,6789122479188067098759),(52,79723788034088),(53,84121834545192),(54,118757524643973),(55,79723788017704),(56,84121834528808),(57,84122371432488),(58,309501634506904309066553769988),(59,97927603583770078795694160),(60,5172608729973542731650409788752004),(65,8855477610603995136054),(68,123703179010133),(70,1148550411231789246),(71,65894131807253458274287751),(77,8191282198221545406598),(81,139104932995124),(83,326710787595983853626409625164066079957072),(84,7674566190327542120583),(85,122104643975297196517171204),(90,9445881507354093748369),(91,1751951388109856789),(92,572025875844210733),(94,210466431364069377427413975044),(95,76472897032376939128995893),(96,100067571884085),(98,115461271486611),(101,20771662165437333248005844519287636012),(104,72544293924448577694703738),(107,140203840405625),(108,36264903326672848703105871815657863095327349997572),(109,1393950399820045201701611512736938624844898329),(111,828752501658509364),(113,1017911383931650100),(114,120960776315027),(115,117107988783156),(117,10268876852),(119,6936804518167793008680),(120,990910679572750469),(121,117108257234996),(122,10000310324),(124,14295408692),(125,140201960611880),(133,7423673909982550660257605707481129),(134,84023517582450822507331602),(136,3173083187703512612868),(146,563017027187785773),(147,136904164696277),(153,7637731257221951586344),(160,20771479556892768090213700853664260100),(161,136903627808965),(162,122058542588046),(163,347130056125355791329631151315901436141710),(164,5172487397642821860797395763634216),(166,1139507474359001140),(170,623989487468036862131703652437),(173,75263565330298909039140967),(176,37782141857665005685907481),(177,981903480318443653),(179,9408924968811555586173),(186,14646962521644095184916),(200,141304224686200),(207,140201960611945),(208,1148513572759175208),(209,95118829854760),(210,11611185192),(211,8892253969422276952199),(212,11073388584),(213,11074052136),(214,14942245535912384790553),(215,11611185204),(216,77078245381397839736709222),(217,11074052148),(218,774709854475821097),(226,18740600954530314533937159),(228,4686031507602916499503),(230,279805884528879642936584273924),(232,69827377356839),(233,100617059360808),(234,96218475716648),(235,127005338427432),(236,100616522227752),(237,3541923490836615577604),(238,127004801294376),(239,100617260753031),(241,42374172972746025171570093860045906072),(242,76170849855710601470091304),(243,819750800901324841),(244,1035923583015108649),(245,69520023849405603923410984),(246,1116994424627699753),(247,93546427804269036253209593955560716112317604988002341),(250,237713202851774116047855476780),(251,9408794308890715816021),(254,9445881516150522364094),(255,116551789518869),(256,959382182504931380),(257,119989651124386389173518340),(258,101716033871912),(259,1139534965170151630),(260,6752256019234743697448),(261,77078319276470423518896311),(262,828759099600830504),(263,792724804889280552),(264,828753601908244520),(265,828759099600601128),(266,828759099466383400),(270,220455974060076),(272,34155991687203214269472790),(273,846777896961876020),(278,279807698175818431620207411216),(281,68727664771117),(282,9408879933364500881543),(283,12819341489),(285,1837518131426869265),(286,999903582424924292),(287,14610384318460303433760),(289,1148530067917447313),(290,9408970005357451133102),(293,572014334193311791),(295,77077876509571710413684926),(297,30239925592079),(299,999920073891324052),(300,61026586763311),(302,9408970011955728621740),(303,247727118711201797),(304,29138736037893),(308,101708315557912),(309,999917878961578119),(310,172884213550892417266390405701732030316568),(311,314474553374970580061811040311),(316,119687825367244666030006296),(317,79171347030041),(322,97318524297256),(323,132503030849576),(324,5152328794134201801638031882592392),(325,97318390079528),(326,132503030833192),(328,132503030603816),(329,2555860942180439221039072754737170),(336,12282388532),(337,12550823988),(338,12013690932),(339,1148519072331563048),(342,4685981958661032509487),(343,614083548195143309218628640821),(344,8486398587000874860689),(350,3394583748519789887508),(352,103916265431092),(353,136903761068118),(354,2535541386516041477569866304397316),(355,103916265316404),(356,38388006963243243065303125),(357,846777896962129972),(358,846777896961998900),(359,828760198978109492),(360,846774597487591476),(361,846777896022474804),(363,684597726600118325),(371,77380661330763826118189097),(372,990909028627521670),(373,118211795861637),(374,123709488275508),(375,120411020501140),(380,101717106917416),(381,101717107744820),(382,136901614297140),(383,101717107744808),(384,136901614297128),(386,1139514071428767784),(387,9335137992517187469517),(388,936832844864520327),(389,1153061708514386092),(390,833265996822650921),(391,38388006927186405009727496),(392,1116994424628510773),(393,1116994424628510761),(394,1116994422614433833),(400,69823768085951990318964789),(402,1153061707439792191),(404,1135012122142801973),(405,972894631594926233),(406,1040451374985887849),(407,77380587593328784234414120),(408,2535603291982036226585181542866969),(409,140754200305817),(410,9335070434673411792948),(411,1148556456263385142),(412,118761551667348),(413,119989097713071823046221845),(419,12685107252),(420,16980295892),(421,391835709717291015),(422,1017933926738911284),(423,1139508573870653492),(424,9335065899184054960180),(426,1135011022429847605),(431,174830805049398),(433,140202699579596),(435,12819292332),(436,140200551833772),(437,35559932123022095662882227213973233704),(439,9408965499556854161583),(442,9371945888628964851854),(445,314474553374961569013124489260),(455,136901949841460),(457,563017029201076269),(468,122106193763040056035655730),(469,224306412503116),(471,218258896789513),(472,15089828494601804316697),(476,1148554810352066750),(478,9187564039927040778292),(479,3837305602440192925701),(482,9445818456958974992544),(483,4868332958840008307124918316834952),(484,1080995317242536077),(485,14647129172425581174790),(487,140754602909879),(488,307038449625372706996845379616),(489,4686022496006152257583),(490,33549831559837081724575750),(492,37479836602273154287738884),(493,69827377635407),(495,17114587340),(496,572025879065714767),(497,69826572378191),(499,1085487370991141009),(501,7637744768020833730696),(503,8117414167029421744180),(506,113812205469850),(507,18136064248735107538690054),(508,1085494518219399313),(518,508963939007701024),(522,4169459613798484017169),(523,2662693),(528,314474553079579449162203340806),(530,4686017986907825692697),(532,57179973558289),(533,1144040757646008425),(540,14351972260597132320786),(543,38387859393793699971702821),(546,563012082338209833),(549,8117526774614708133940),(556,38387933104204405648506956),(557,4612235519711314026504),(558,12685000756),(559,968391031027605556),(561,8006846298077017702452),(562,1121517267924459716),(573,136901614297112),(574,9445872477611964604468),(575,139100905914420),(576,7822266265148872368180),(577,1148557009912316124),(579,1040450275608510599),(592,9445881505704557863102),(594,972894631259308211),(597,112159917989979),(599,53332421533776),(600,3542193743102302847003),(602,77077913330979720786182196),(605,124257967702056),(606,1022418281489924148),(607,1139529467276443700),(608,633893310382813228819342893076),(609,14429610036),(610,66498890031595289398247476),(611,990910129817288756),(612,309514329740850451647054479385),(613,9445881516150320767028),(623,5111692161706581791722850352308244),(625,1139542110049198132),(626,10000318516),(627,101167352094772),(628,33854018585804027250196524),(629,8302025742199402209332),(632,77379554463065167384600736),(634,828762946682650664),(635,15101305038),(637,9335034404777351594190),(641,117110337888308),(651,38085000704551694606196761),(652,4649007398023202455628),(654,990910129816936500),(655,21103705443539299784353635982117109780),(664,136903762042976),(665,9408843900169972523205),(679,436896998315434009),(680,1148550408010080308),(681,139104395993140),(682,257508152820024850473084444693),(683,140754468692020),(684,100617059246132),(685,508963937061052421),(686,13429792697192867651637),(687,77077544396111991228793015),(693,171523084407766836593014130278595991773192),(695,26106183779),(709,562980193548214313),(710,8264825944947502260245),(711,20770952211765379494974515999617990660),(715,8892371079507343696007),(740,1035919733248090153),(753,172884214058004657791356654391719614857274),(755,140754603188460),(758,103366442139700),(762,140199410892852),(763,23112671034642966243817785195325129997404638674976),(764,72544367756486159990448306),(765,8855121764102300934165),(766,5152328798668263857952305454391436),(772,170161290326072807555842582317547299045401),(773,1148534461534511189),(776,17114325046),(777,66525017219097),(778,103366374359080),(779,1144046255204147305),(780,77380587593326026394345497),(781,1148550411634614478),(784,828757999954894900),(785,1139511871801598004),(805,1153058408301273140),(807,1121528813467664568),(814,68725852823612),(821,139104932864216),(823,1153061708514443439),(824,563017579627978772),(829,9187451426842921345172),(830,27203967239140393892331529),(831,139102516609076),(832,9482766002593492795444),(834,8523220004907456184360),(835,47834259185689),(839,117110337478708),(841,9334737114967692730421),(843,1040435979809603719),(850,227806962269929492498805596184),(851,136903627317300),(852,508933148923707417),(853,76170443977821176980406325),(854,36574175367821401210085417),(857,17114554581),(863,1906761929699564268486966881861636),(868,1017930623573082164),(876,213856219611140),(877,136901614051380),(878,216055242866692),(879,1144046254868324437),(880,218254266122244),(881,9408924972108479905833),(882,213858904293420),(883,222652312633348),(884,7231862348606625349765),(885,224851335888900),(886,1017926228882333748),(887,1315075283132653589),(889,9408879926765887610920),(890,11678351515),(891,9372081033455855206616),(893,3252503),(894,1135039063399112893),(895,101715093651496),(896,3350807),(899,3318043),(900,1153060607996166317),(905,3318049),(906,3350817),(909,3252517),(910,122060555886739),(912,3350821),(913,14905541237433698803765),(915,3252519),(916,855784546460835975),(918,132501419229224),(919,216057927548972),(920,18777455063629802973214156958652841990),(921,217707194990636),(922,216060075294796),(923,222105241501740),(924,224854020571180),(927,3285297),(929,3350833),(930,558479892791279660),(931,87046238094972701852762121),(932,38387969849055071787474988),(934,3350845),(935,3187007),(940,3350847),(941,7674732831760427630725),(943,3219781),(944,3252549),(945,3318085),(947,220458121805900),(948,222657145061452),(949,217709342736460),(950,14757823148216879308818),(951,26643054691),(952,27381252195),(953,277330004413415394239366922256),(954,9482765964655509372982),(955,26374619235),(956,27112816739),(959,37480869840635256956690437),(960,8214690355266556165292223898001429),(961,563001636575420442),(962,140204444491991),(963,3318111),(964,132506319167540),(966,3187055),(968,3285359),(969,47832917008406),(970,65289853454961072554352700),(972,982950083080106754056984248324),(976,18135842856281025699545094),(979,1013431426824708302),(980,8707709969686982205492),(982,8781690634850322014233),(983,1153061709319733421),(984,1148519072331612332),(985,215419098289421144135301373970),(986,76171182140351087295758389),(987,8855121781695761948710),(988,1013430326977044532),(989,55617339989817374775771176),(990,468396903785332743),(992,1139528367697166352),(993,544992183921860649),(994,38387859393796452441759781),(996,131951059804241),(999,127005942538415),(1010,490926998093725742),(1011,119861063303365),(1012,136903627317288),(1013,72846562344937013403631668),(1014,6051022999119355945012),(1015,1130504672546816052),(1016,53332018831392),(1017,1139528917520515124),(1018,117661972242536),(1019,950360687451996212),(1020,123709421158521),(1021,222854899623069623167546884102),(1022,1062973762578063385),(1023,1139543212379840724),(1024,136354543091924),(1025,1148544913069760644),(1027,738659064540209212),(1028,47832447131655),(1030,68726724984883),(1052,116556286443604),(1062,77077286114673363073826912),(1068,37782510954677715259981856),(1074,1139548160517644476),(1075,57176013996037),(1076,689131017068421254),(1077,986405429000274068),(1078,104465886814260),(1079,31435871780660138572193801),(1080,69827377741886),(1081,959367336950964276),(1082,508963388110790697),(1084,314470925601283958557255327788),(1085,626468994618899092284591743001),(1086,382838957366747161),(1087,9445881502405955821775),(1088,468430989786660886),(1089,5192923329040604049862136034672693),(1090,314454301432251563378183651334),(1092,130857387319462),(1093,391843406298685460),(1094,572024230469492798),(1095,9408961005855583166655),(1096,1153060609606951132),(1097,959370085729984564),(1098,53327991848977),(1099,4575211414528975290444),(1100,53332421566486),(1101,14295408774),(1102,123709756153998),(1103,1130524467246309524),(1104,34088551882774),(1105,972861642084860049),(1106,50583374045204),(1107,132506654711860),(1108,1135039055815188585),(1109,136901614051368),(1110,72845344517507293060857896),(1111,38388006891177951707627582),(1112,139104932790368),(1113,572025879132758024),(1114,1013428675763445896),(1115,88859811125191751070040070),(1116,14646962506250126950404),(1117,141304358969468),(1118,141303955308668),(1119,46733271146501),(1120,4058752127208035393543),(1121,3542202753600629358668),(1122,69825095983126),(1123,16108011625),(1124,123709353566344),(1125,17114325164),(1126,140204713124056),(1127,1139548160517324893),(1128,10805780576),(1129,37780961243521341462839300),(1130,141295700902008),(1131,140200082071718),(1132,140200082071730),(1133,34088551882759),(1134,101708449775640),(1135,101712878960664),(1136,136904298914002),(1137,4058752127208035704887),(1139,66528037117969),(1140,131955758366841),(1141,270245117720600596),(1142,414377898519330841),(1144,8117490733721517818010),(1145,30240126828564),(1146,5132068656567198261872026636910624),(1147,1153060609002799292),(1148,3320765255823988736044),(1149,38385424153325907137044505),(1150,314455812589526081664652034054),(1151,1040449723704746024),(1152,69521204589672050697109687),(1153,544996034964373545),(1154,140202162692249),(1155,27808430148951558582378502),(1156,1139529467276443796),(1157,238718270792998917),(1158,14832804046),(1159,1013428677844279441),(1160,4686036006805437251688),(1161,10402971780),(1162,69521499733009299931471897),(1163,9372026980363782176934),(1164,37783064352511172675223568),(1165,123709488152729),(1166,69825498669118),(1167,1153054010859307213),(1168,116010826260646),(1169,9335052421375286984858),(1170,1148538865353081036),(1171,69825297104947),(1172,16980353230),(1173,382843355748802580),(1174,572019281996005438),(1175,88254721026087579625398276),(1176,65289927318523853717840006),(1177,117112150016204),(1178,463918594066292761),(1179,117108257235078),(1180,6789226069124912496727),(1181,9408857406568056324148),(1182,104464343261326),(1183,9408830365177337749556),(1184,69827377725500),(1185,15168315597),(1186,102815344263220),(1187,1085498365838753873),(1188,8302025744948517314766),(1189,84122639843460),(1190,10268876934),(1191,882806693041438772),(1193,123709353820313),(1194,414377898989232148),(1195,33854018585810625662386222),(1196,69825498636370),(1197,121502545199184),(1198,13221298256),(1199,74961665957369359715942552),(1200,314474552969038610054706028588),(1201,34088551882790),(1202,1139543211977121980),(1203,139096341798996),(1204,20771641885502098480742676638441218072),(1205,255033179546553311831286497284),(1206,3320792278522472734724),(1207,1135039062660972740),(1208,9445881510652964102334),(1209,9372081020809457844379),(1210,1134975282261442644),(1211,68727664648261),(1212,563003285439946777),(1213,68177841807444),(1214,1080947481573662744),(1215,32989040255012),(1216,8322211925),(1217,69825498636373),(1218,4169432591650964299855),(1219,137453853434069),(1220,16980336855),(1221,139103389196452),(1222,53332018872397),(1223,414379000178581529),(1224,16980091054),(1225,1085498917339742412),(1226,8117490733720175542417),(1227,137997098778716),(1228,76171182113325093094850600),(1229,130300517498972),(1230,136904298405940),(1231,123709488275604),(1232,1148550411231813822),(1233,382835108740366361),(1234,77078245453459833969107104),(1235,69827377856604),(1236,62128917299292),(1237,97868145918004),(1238,25692219515673418200662022),(1239,77077913263409231419187252),(1240,15436030057),(1241,468430989786751023),(1242,69822679752751),(1243,1148557008704036904),(1244,4686036006254808907861),(1245,62128917299232),(1246,572024226576769071),(1247,140204444491929),(1248,4132561614353581309996),(1249,1148554810352132309),(1250,62128917282848),(1251,1153054011731607725),(1252,140204578291884),(1253,117110270533684),(1254,833265998501306502),(1255,62128916865032),(1256,62128916865049),(1257,14295687315),(1258,51682885427225),(1259,30240126844950),(1260,534854480019374285745644036149),(1261,572010484828921881),(1262,68010194893611054185111712),(1263,7859236316688711581841),(1264,4132561611055247695909),(1265,972895731307806868),(1266,127007888285736),(1267,819724957680066585),(1268,47834460512281),(1269,508960090381033489),(1270,9372080965826292457557),(1271,32989040254996),(1272,140202632241312),(1273,4686022496006085206095),(1274,116004181540884),(1275,8522958762590473715752),(1276,855785096552497324),(1279,76473450434700800018743456),(1280,136903493353625),(1281,69827377823821),(1282,5132043912277876361743058515452049),(1283,534855083523314612758058434663),(1284,382836208453320729),(1285,544997684701659233),(1286,57179973689369),(1287,544992182982221831),(1288,124259042361493),(1289,1013431976379170969),(1290,56629412569113),(1291,118761685893324),(1292,3173222820734921252885),(1293,68725651431484),(1294,846779546632224820),(1295,140754200207513),(1296,77077913371515410933161992),(1298,549493036313665555),(1299,77380661335267432591769640),(1300,1148554806459515033),(1301,116561924366501),(1302,131947905228825),(1303,140203706269883),(1304,382843355278901268),(1305,9445872500154771120212),(1306,1004371442890612768),(1307,8707709976289488437393),(1308,136904298946775),(1309,990895282383364229),(1310,4685981958661636489263),(1311,57181114900557),(1312,311990209856341742286021501006),(1313,20771641885502098480616574748557869080),(1314,77380661375804228358357152),(1315,100061397295129),(1316,30238717452295),(1317,283758665985802284),(1318,136903627808952),(1319,51682885427219),(1320,633902377916805768217620832278),(1321,1139532216055480524),(1322,9335025395928628052116),(1323,139103053717710),(1324,122060220833945),(1325,136904097587413),(1326,38084742414104216319205454),(1327,27808430148938912588169241),(1328,116556756164695),(1329,508967237542338601),(1330,127005875298344),(1331,71939609671691588635885593),(1332,9194766416),(1333,27808430162463454560198676),(1334,7674638263316085088398),(1335,563000534983155732),(1336,8892267487368991350926),(1338,53332622385169),(1339,136903493099572),(1340,999912929481662609),(1341,594278926303732231058777817224),(1342,1153045214430617745),(1343,139644487000149),(1344,127008761323727),(1345,139102583201879),(1346,38387564205356126589870105),(1347,76776124715054913644306484),(1348,76776124715054913040326708),(1349,136903627563161),(1350,130857387352104),(1351,936832844864536709),(1353,563017031214342189),(1354,936843839980765224),(1355,1139533859148005463),(1356,238713322386694149),(1357,563003285440167968),(1358,631421964071223009182487937065),(1359,999887087737028740),(1360,139652338819157),(1361,563012082338537504),(1362,1040449721154461736),(1363,1787958190802116614),(1364,1040455773166428295),(1365,495453140528324630),(1366,9408879933364970504326),(1367,631418941461499045827131662377),(1368,8892267488468502978696),(1370,1085487370789486725),(1371,15503769766),(1372,628946083992607151607748657200),(1374,8523409190731657134287),(1375,118761685827731),(1376,311990209745647764845791658016),(1377,69827377741871),(1378,1130506872912248884),(1379,8338919220998489505940),(1380,38387490413869084560539692),(1381,57181517537318),(1382,544997683157966889),(1383,495453140528062505),(1384,572019282063188030),(1385,69827377872990),(1386,77380661380305078804144288),(1387,9445746394417134698656),(1388,28412966845735167001436185),(1389,972894630654484501),(1390,544757998046270071656327864399),(1391,9372063008604333727829),(1392,508963937061052424),(1393,77380144799410672119767247),(1395,463922444504588329),(1396,2535529008627396288674104045092910),(1397,4685936918815998140457),(1398,15101255893),(1399,1787976884513071108),(1400,69826370838587),(1401,33854018585813373099032620),(1402,8855473099851636269140),(1403,38387970114800438842490927),(1404,38388006967746843095203917),(1405,572025879736934494),(1406,124255820914821),(1407,3099219650765100589062),(1408,207992666979528472166138044437),(1409,108308875313160),(1410,77078245453459833969164304),(1411,7674768860557446545543),(1412,999903583431557262),(1413,999903582626250897),(1414,140204444491989),(1415,108310284689493),(1416,309513120224451282288920018948),(1418,55617339958271285253775463),(1419,999903581619495047),(1420,855771900466569351),(1421,391843407506776071),(1422,105784551419031454325784596),(1423,999900284628361376),(1424,8892344050210917417096),(1426,1139528365683712054),(1427,8781650092566125265041),(1428,572019282063188006),(1429,53198897996225465208152199),(1430,2576145820408806596963043438116868),(1432,131951059410985),(1433,69827377872958),(1434,299615645461923311531780677652),(1435,6494042131851214160008),(1436,1148555359436914863),(1437,77379554494590914934702240),(1438,9335115471768526487716),(1439,1153061707238981804),(1440,572019281995685929),(1441,141303419248764),(1442,9408924968811891458255),(1443,117112149426308),(1444,1148554810352214229),(1445,1139547611097374772),(1446,1139527817807560725),(1447,436900845532217353),(1448,7047444454062500708488),(1449,2039910),(1450,3136320334185749331972),(1451,508963939007627272),(1453,16107118697),(1455,1787959290313760772),(1456,1837530776884428881),(1457,118761685901447),(1458,101165338599557),(1459,77380661420770947412713494),(1460,9408924968811891384480),(1461,77380661420850671200747726),(1462,4575283472122610548780),(1463,47832917008403),(1464,34088551653395),(1465,9408924972110560223272),(1466,572010485097603104),(1467,1153061709319692478),(1468,77078319285472674971369662),(1469,77077507399027857300914321),(1470,999912929481719953),(1471,14967038078),(1472,1318928),(1473,468430992672481321),(1474,752181410978512936),(1475,68725181653069),(1476,1085491219885859022),(1477,1067415241476603984),(1478,3837386691972967079983),(1479,1639371844329447468),(1480,508960089911697440),(1481,633902377325937933077214388246),(1482,22542136057878),(1483,4685981960860727042128),(1484,274751466596843564),(1485,4612172457768168833068),(1486,567488191557648428),(1487,567488191758975020),(1489,118761685901510),(1490,68725651234869),(1491,77380660763244850986803241),(1492,69827176046639),(1493,2555893131643738328004791447756841),(1494,88255421988844984502124548),(1495,25692551701197325070286852),(1496,4132331908230449299472),(1497,314470621930798349222781698064),(1498,1148557009375387855),(1499,468430991934496847),(1502,468430990256562217),(1503,140754199961640),(1504,16979533911),(1505,68725651152941),(1506,2662705),(1508,382828510462550021),(1509,468430992672809039),(1510,468430992672219143),(1511,563003285440004155),(1512,238718269719232517),(1513,77380661425349872177651920),(1514,6567824606745649446964),(1515,132506654711848),(1516,792728653314195496),(1517,141295700902000),(1518,990910129817288852),(1519,1459223459510485068),(1520,572024229395554336),(1521,57181114851336),(1522,3099287204209620992004),(1523,22542136057876),(1524,468427692124086289),(1525,1130504673821712478),(1526,247720521641435143),(1527,468396903785209861),(1528,8892371075658381590568),(1529,51682885427207),(1530,122604070346814),(1531,614087780985317719877992251526),(1532,824256599484997672),(1533,1139531663681945745),(1534,69826370846779),(1536,563003285439995957),(1537,963154829515184409838279139332),(1538,572019281996005463),(1539,7674624745369370665000),(1540,9408920468511067455663),(1541,1842001386330562566),(1542,76473450268042321884119180),(1543,1139515171947372722),(1545,1085494518957400239),(1546,1148548762098712766),(1547,9445872500154771898583),(1548,122060220833990),(1549,1153060609002799278),(1551,1139540462862303419),(1552,463901000940683289),(1553,15053115174631689027616),(1555,140203907670182),(1556,57181114408977),(1557,21104030014091880470053096371689832492),(1558,132503634845736),(1559,1035949974516023439),(1560,6789194543928124538920),(1561,1824027674583752780),(1562,1783495277937418316),(1563,1121517267924459673),(1564,14967038156),(1565,1013432525932642388),(1566,16624648652234798334525444),(1567,9408965495159814340742),(1568,8855477611154355396805),(1569,1837525828209016836),(1570,1040453574143295654),(1571,279805884270598199905282572297),(1572,68726725247067),(1573,7674633752568625463336),(1574,54431664496665),(1575,5608368711287790272536),(1576,1040453574210543748),(1577,69822255308792517060386856),(1579,1148557009375371469),(1580,14499703821029274386472),(1581,8892253977669620867212),(1582,1153061709118554287),(1583,139102583955577),(1584,6493974569610130808872),(1585,140204444623064),(1586,139102583201876),(1587,57181114851396),(1589,119860458823823),(1590,2089231806845254059076751080964100),(1591,468430992672677956),(1592,936845489315389576),(1593,3173110225794890932244),(1594,855785096552177704),(1596,7969961814929762943129),(1597,1148554808674410709),(1598,1148554809278136473),(1599,1148548761024708695),(1600,896320791733747847),(1601,123709488251033),(1603,968391028141760564),(1604,1035946675981164678),(1605,1035949973442117792),(1606,122602056810576),(1608,8486502191785355755680),(1609,1035946675981140102),(1610,62129319985231),(1611,8892371098198235644000),(1612,990912328840544404),(1613,468430992404308006),(1614,455617247499303321650634432599),(1615,972895731307323527),(1616,1121515068901204105),(1617,1148536116372553888),(1618,1148519072331235368),(1619,6789226047683496312935),(1620,37936842579973),(1621,15839584420),(1622,140204444623032),(1623,309511305987302251089151295506),(1624,15839584452),(1625,68723436593172),(1627,170161456479574757457284161268728447033388),(1628,69826370822199),(1629,4132561616001506328620),(1630,743140671451734041),(1631,127006882062376),(1632,1842020078028251140),(1633,28413077566733106960080900),(1634,779210706197209128),(1635,38387896246718663949074440),(1636,828762947891298344),(1637,508963937061117969),(1639,62129386496017),(1640,8043748807169063624852),(1641,563003285842878496),(1642,52232909922324),(1643,137454457340082),(1644,990910679573217413),(1645,1085494518957334568),(1646,8191327264457342091428),(1647,549493036112338997),(1648,9335137999664616996916),(1649,57180308963333),(1651,1315084628981489668),(1652,8302034751048126169233),(1653,9445746396616225120416),(1654,1085494518957334694),(1655,8523413694331284504783),(1656,9445881521099398504670),(1658,1062952877763469352),(1659,572019281593229374),(1660,7969714099905478066244),(1661,62129319837764),(1662,69826572509282),(1663,544996034964021289),(1664,139103388934184),(1665,1013423728363954336),(1666,1148544913740849359),(1668,2140029502325107499012),(1669,84122438541352),(1671,118761685926095),(1672,824257148368265256),(1674,1062973771504853198),(1675,7896161326732369788982),(1676,972894631594926228),(1677,9408879927867479834831),(1678,1013428677710028948),(1679,468425494242131989),(1680,508963937866719277),(1682,136905372737751),(1683,139104396001444),(1687,131956428488736),(1688,77380661420845722727334094),(1689,118761551241352),(1690,999917328870793351),(1692,139102651064473),(1693,1153060607593439420),(1694,138003609223383),(1695,572025879736934462),(1696,1013428127484280985),(1697,138554573168781),(1699,8302025743848535875744),(1701,1013428677710069908),(1702,1153061706366836926),(1704,1135039063399170237),(1705,4685941425712012869679),(1706,122060489294039),(1707,76473708756679523212951740),(1709,8892253978219376681096),(1711,1085494516071628966),(1712,558479892791279653),(1714,571987392802971689),(1715,14698610903),(1716,136903694672025),(1717,1013428675763445908),(1718,76775681912113108056670382),(1722,1153058408100200601),(1724,140203907670151),(1725,1040435979876753543),(1727,562979093835259945),(1729,1139548160517439581),(1730,1837521980522930254),(1732,10773137257317103992836),(1733,1139537163924217958),(1736,84122639941766),(1740,5839167510),(1741,1837528577726980174),(1742,1148550411634393254),(1743,38386715538020300621275180),(1744,140754200305877),(1745,1139548159443656878),(1747,3320796782121629925382),(1749,29139474259987),(1750,563017031214760013),(1751,4169428084752600719385),(1752,1139540462862188716),(1753,1842018980395655174),(1756,131956831363177),(1757,30830818381368988665061396),(1758,1040455223477985427),(1759,1153061709319749852),(1760,2535603286540910613948541442342918),(1761,563017029805056045),(1762,36876001039406278252265522),(1763,572024230469156911),(1765,46734747541509),(1766,1764713253186827332293595865694212),(1767,563000534513369133),(1769,47834259185671),(1771,8892402629995449065648),(1772,121504558719036),(1778,6308945971),(1780,59930363691085),(1783,140204444491960),(1784,572025879535558743),(1785,29017724939481407440912404),(1788,62127776014353),(1790,468425493705162760),(1793,27808430148951556166459412),(1797,1130524467044843668),(1798,31435650406220457189179468),(1799,16980090932),(1801,38386900045998382567800838),(1802,110621398517234025747955790),(1804,88859885128365020432220200),(1806,4612122914324513988633),(1807,1139548160517644462),(1808,140754468946125),(1809,1139547611097366716),(1811,1139534415213011092),(1813,572025878461775924),(1814,62129386627089),(1815,3837386660635610390535),(1817,463901001544704022),(1821,508963937866588197),(1822,391843406902665236),(1823,57181517373487),(1825,5838675987),(1826,4575283464424686731308),(1827,33539064520742),(1828,1040455772629491847),(1829,122060489080985),(1830,572019281996030039),(1833,4649011904371877331020),(1837,57181114343432),(1843,76473450434700800018735264),(1844,77380660763244850986803225),(1845,563012082338611285),(1846,999899734268543136),(1849,508963937866604583),(1850,307043285955930541509908742220),(1854,382838957635182617),(1855,123709689569425),(1858,1022438075987951764),(1860,139104932995288),(1862,139104060399804),(1863,9187559531922454118424),(1865,30829305680793252013326340),(1866,136904298914005),(1869,18135842874295424141959174),(1871,508967238012510256),(1873,572013781216305199),(1874,122060287959187),(1879,67103352950413652806238343),(1880,3542193746401240399948),(1883,4686022496006420889679),(1887,1783478785128718412),(1889,77379554472072916932026528),(1891,9408965508355497320620),(1893,168797335660604134706836356310732061687814),(1894,391847256133115929),(1895,572025878663061566),(1896,117661570228361),(1897,130857387704455),(1899,1040453574143393927),(1901,1153061708313116851),(1902,463904850171043881),(1904,37783101318059662709833774),(1905,463901001746030614),(1906,3320765255822310834192),(1907,4464575966839121977352),(1910,549493036447866899),(1911,1787996129121157170),(1912,617055278336606225),(1915,9445746397715535364256),(1916,47832917008409),(1919,119860794851527),(1920,8523571287),(1921,69825297309758),(1925,1153061709118447799),(1926,55617339782618253926080599),(1927,468400752277356569),(1929,126457663250599),(1930,34156250045217882449068076),(1931,69827377856572),(1932,140754468642868),(1933,116004651442196),(1935,495453140528382039),(1936,572019281593335895),(1938,1040455223410622617),(1939,15436669071),(1940,2089231806845364757556692634509333),(1942,132503634845841),(1943,563003286044237904),(1945,68723436593188),(1946,572024229798330447),(1947,572024229798355023),(1948,3099363781346339233798),(1949,4132561606655657492524),(1950,6241869911),(1951,382819713698390024),(1952,468427692728123400),(1953,222657547345936),(1954,562996686625349657),(1956,4685981958660092977200),(1957,468418346275381273),(1958,3837206520499544596488),(1959,6980083789),(1961,68726725271643),(1963,68726724976693),(1967,508967238012370989),(1971,140754468700334),(1972,9371945888629166178446),(1973,30829748429675369062522886),(1975,309519165997571786765207502926),(1976,4612235519711716900941),(1981,508963935651946513),(1982,972861642084851847),(1983,91816603746407),(1985,995365344221339735),(1990,414377900196921350),(1991,468430991934283783),(1992,468430992672546863),(1993,116561924366473),(1994,13221568616),(1995,563017030140862524),(1996,50583239294981),(2000,391835709247488007),(2001,508963938873499696),(2002,468412297619251205),(2003,495453140528062471),(2009,1148550411634614455),(2010,1837521980321570894),(2011,68725584339004),(2013,5963285945831363350983996258435077),(2014,50583239565331),(2015,2576173062949496708950326680076364),(2020,29319956398883712532529156),(2022,50583374045252),(2024,1819484489450373164),(2027,468400752277233669),(2028,1076490610653593680),(2032,69825297080375),(2033,891803995416363143),(2034,69825297096763),(2035,140203907670214),(2036,47834259185683),(2037,67103352950413652873314438),(2038,1783487578738401321),(2039,1783494178157273166),(2041,16980353120),(2042,999912930085945504),(2043,999899734134227086),(2046,382836208453361669),(2048,563000536124137532),(2050,544758604907153001017950543893),(2051,68727060734029),(2052,1010193228048634083570570797104),(2054,123709353918617),(2055,4575283472122610491436),(2057,140202833797333),(2058,140204511453359),(2059,572025878663061551),(2060,689131017068421252),(2061,57179168382983),(2062,140204444491992),(2065,3837283092687386517525),(2066,108310015844377),(2067,139104396042404),(2071,30238247649287),(2074,77078245453459833969164448),(2076,114905944760345),(2083,558480992504234021),(2084,4648854256392002174998),(2085,2555799030065094259274660068925462),(2087,851227062508625945),(2088,8117418667880270217364),(2091,1153061707440685272),(2092,986405427121127564),(2096,1824004580007124998),(2100,468427692124217361),(2102,4686035995257410584622),(2103,382835108136296470),(2106,16980090927),(2107,3579082729299831832631),(2108,62128916865031),(2109,508967237542346793),(2111,66525822525465),(2112,68726725238871),(2113,140203236188335),(2114,508960090381574231),(2115,887255859863134228),(2118,8255102998),(2120,131956831232041),(2121,17593863929873),(2122,314465485176818754946649440262),(2123,138001461469350),(2124,4169459613796068098093),(2125,122058073014417),(2130,1769943792292634630),(2132,124807321944247),(2133,161084896190480),(2134,1035951067718557792),(2135,1035927977974374454),(2136,9408857406568660320428),(2139,1080963974248079414),(2142,68725986926624),(2143,139104932864213),(2145,132506655056079),(2146,132506319429828),(2148,53332153065494),(2149,1121514519011033236),(2152,132506654974148),(2153,71334445664062866655125668),(2155,21442624430087),(2157,544961945942655001),(2158,1459212464192790532),(2159,123709756735703),(2160,75264524615086170844102863),(2162,122609976647877),(2165,29140346839060),(2166,123314270987379752888311884),(2167,1121528813467402393),(2170,57181517258799),(2171,1040450275608535175),(2174,4685756755037546512428),(2176,563012081197359145),(2178,846779545021481100),(2179,1085494518420775118),(2180,436862909092601864),(2181,8523382169133892935827),(2183,218254735982601),(2184,1148550411634524366),(2185,118478493705750165850341382),(2186,50583239761940),(2187,563017030140936269),(2188,9335178533711067709628),(2190,69825498677327),(2192,31435650406223755925422156),(2193,3837359663229853573137),(2194,27203708975708465048772612),(2195,1459223459509895172),(2198,990910129816895621),(2199,596753597899371894327016530065),(2200,1148557009375445212),(2202,1297059234885861385),(2204,14228693133),(2208,468418346275250181),(2212,571990141984759834),(2214,28412966872745217947246596),(2215,309521885379608566890307633196),(2216,15503646772),(2219,2576143351783574328584661903982636),(2220,38387232159432809629687833),(2222,38387453335714109019439118),(2223,1139542655241158743),(2224,4575067280097163911190),(2226,309510702520629220342969499668),(2227,76774611649632621593542664),(2228,9371959417022582866041),(2229,855785096552194183),(2230,490925348289355796),(2231,572025875709927444),(2232,1139533865389334624),(2233,38388006882153158119112748)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613086 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdc02590f5104d 0x21b45bf81e28097 0x12c34a8643101e 0x208c41286110c16) (w 0x12e07d85ad0006 0x3004162824d1739 0x35626b8bc31ffa 0x18ac318829d0195)) (q (w 0x2e745cf8bce8197 0x7044d980cb05be 0x1a5441384d71786 0x3ec01b80d70bfe) (w 0x67c02581f7104a 0x199486883b28097 0x151c4a383b28197 0x375a0cfc5050a5a))) (q (q (w 0x272406583b30b7a 0x203c8418b790cca 0x135c861819f0cda 0xdc139804b0bca) (w 0x182c411805701ae 0x35c025800301f6 0x16bc4cb81b080af 0x430c37187eb033e)) (q (w 0x12c2f2857f04e6 0x35441182d509ae 0xdc30580570d2a 0x209400180d701f6) (w 0x15e45c87328097 0x12e07d85ad0095 0x182c01b827302cd 0x35c02580891046)))) (q (q (q (w 0x4ec43480b0806f 0x21c2118f2d0116 0x27c40b9909b02de 0x4442025c1810486) (w 0xdc40fe40b18a72 0xdc41040cb8d8a 0xba206ac905006f 0x10ec80a89911a6a)) (q (w 0x2c1207dc4ff0cbe 0x3d3c270416786ae 0x59c4508b5f0efa 0x27141d084ad00be) (w 0x19b401b84471a5e 0x20a44128013081e 0x387a0b3cdb90cbe 0xecc1b988cb0b96))) (q (q (w 0x1efc35980fb206a 0xdc0b3817702f2 0x203c41287d30cbe 0x3ee34a8b7f01aa) (w 0x30c42b682c10c81 0x355c28c84e3192a 0x181c13985af0782 0x36e432185cf1d3e)) (q (w 0x59e25684cd081e 0x23d439e89b30501 0x2dc423f8227221e 0x1ae41ab83731196) (w 0xe84024805f02ce 0x1a544dd89c50a0a 0xdc32f843b08de 0x190c36b880f01f6))))) (q (q (q (q (w 0x2094414840f104e 0x59e6dc80d50fa6 0x3e427f804f2069 0x5dc0bc8b7f0f7e) (w 0x3ec41287d302ce 0x1a5432186d70cbe 0x131a027c0d5006e 0x59e28c8c6706ee)) (q (w 0xfa4465828b14d9 0x34c435a86b10126 0x1a4037800e833f 0x78e07c82d08363) (w 0x29c0c981490d6d 0x20b485e8b810c12 0x13c321831101f6 0x2714256880f104e))) (q (q (w 0xe8402f87bf0092 0x20a420789bb0a0a 0x3543e98db9104a 0x20b485e8166814f) (w 0x12b426680a71b7e 0x1a544dd89c50a0a 0x20a4027803708de 0x3062053cdb9104a)) (q (w 0x2914465828b0562 0x5dc0bc8b7f0f7e 0x13c41287d3014e 0x13e06a80370d2a) (w 0x29e24882ff1201 0x122c81a8f27028d 0x10ec321865f06e2 0x190c105804f006e)))) (q (q (q (w 0x44c2027c537009e 0x3ee62b8bb514a6 0x1a4037891302ad 0xa446ad84fd0102) (w 0x3c0408c60828f 0x1f4a0a4c2eb0766 0x122a0abc03714b2 0x6a410741679e26)) (q (w 0x48c4338be483ef 0x7f601b84470242 0x13a0a4c1810291 0x3362027c0372026) (w 0x12446288d1b14ae 0x10ec76b42438876 0x5e4849424d806e 0xf343df8b4d0583))) (q (q (w 0x2ce44c88e1f05d2 0x197c01b843b124a 0xdc52b804f049a 0xb161c5848a849b) (w 0x90c3e9843b049a 0x90e412804f006e 0x13c24889e518a1 0x236c398424d806e)) (q (w 0x9121b0cb7112c6 0x2de412786350be2 0xdc604836106ae 0x13c41482458afe) (w 0x90c12687d3101e 0x248c1034243904a 0x197c52b8cd70182 0x8e410642078ae2)))))) (q (q (q (q (q (w 0xaac11281a50aee 0x1abc188800f19ae 0x164c24883910be6 0x258c0db84850916) (w 0xdc4f2843b0c86 0x1b5c51383570ae2 0x42dc2b88d05040e 0x13c21d86430486)) (q (w 0x10ec1624207806e 0x3ac45744243806e 0x93e2488c50849b 0x123401b89e51005) (w 0x81e01b8207009e 0xe7a155c04f136e 0xaac1054365a21e 0x1532103c2070c86))) (q (q (w 0x404c103420b87a2 0xe0c1d94207806e 0x1acc48684c7001e 0x13c21d8ed70986) (w 0x10ec1628037040e 0x22b2027c037009e 0x81e3df8b810102 0xecc245803f1852)) (q (w 0x1acc027843b1a6a 0xf5c1d9403f806e 0x12402f8519040e 0x15341d0854b09a2) (w 0x328a103d0bd08de 0x2fdc0498a6d1196 0x10443df8b810522 0x29a405742ab87f6)))) (q (q (q (w 0x2fdc148841d0126 0x81c0bb81790f7e 0x20b4359803f0556 0x241434a864302ae) (w 0xdc02780fb104a 0x3ee07d882c807f 0x9ec10342ab806e 0x170c30f83fb0846)) (q (w 0x28bc61686950766 0x90c3e986b3009e 0x89401b89050556 0x13c5b985e5145e) (w 0x2d7c4eb403f807e 0xfe01f8824840f 0x2de460a8cdb1391 0x26c401f427b8bca))) (q (q (w 0x28bc5eb8224807f 0xfc02785e516e6 0x229c0eb893a807f 0x3d5a027cc270ae2) (w 0xfa155c2191382 0x2e9201fc0372026 0x26cc636879b0aba 0x55a162c0fd16be)) (q (w 0xe16414803f13a2 0xdc07d83d1904a 0x3b8c1628ee681f7 0xa5c485858b104e) (w 0x90c88342c5901e 0x16b403186b3058a 0x55c2ff803f006e 0x7a207dc3d101f6))))) (q (q (q (q (w 0x235c31c804506de 0xc5421d848b11b2 0x3ec52c803f0c86 0xdc42af4045806e) (w 0x3ec52c8315008a 0x116321803f006e 0x19fa07dc2b10915 0x2fb40fe41e98626)) (q (w 0x35606a87d283fb 0x7f2110c2211739 0x24ea0fec03f00c6 0x1f9c1d985710dda) (w 0x5cc6518f270122 0xbaa121c43b0916 0x2dea158c181135e 0x3c121848b1dae))) (q (q (w 0x154415884c30d66 0x7f40bb81790f7e 0x16b401b843b101e 0xe1402280d5007e) (w 0x30a45c08ca281ab 0x122c1b88c81072a 0x45442d682a10876 0x3540ab8037007e)) (q (w 0x190c0f4403f808a 0x404c01f8824808b 0x2f7201fc537006e 0x62c6ad40d58fce) (w 0x12440798d1882af 0x33441d941fd8876 0xac64c4882c8487 0xac44108aa31051)))) (q (q (q (w 0x269c6e189c08563 0xbae4c48862858b 0xe340ec89210915 0x11bc520883c86df) (w 0xe1601f84ad07ae 0x13542078fbf104d 0xe1425683d709ae 0x20844dd840f0a9a)) (q (w 0x26ec52e854c870b 0x16621c6c40f08de 0x248431e848b07e6 0xe2c17f8a6517f2) (w 0xfc1c6883c872b 0x18ec2e78590871b 0x135c26a848b1cea 0xf462568505081e))) (q (q (w 0x3d3c44b86531b89 0x204414b848b085a 0x1414256838d07a2 0xe2c1ca89bb0a9a) (w 0x103c1eb83850afe 0x103c7df87da870b 0x33721c6c03f0fc6 0x31441cd83770356)) (q (w 0x135c26a838d0716 0x26ec2a68505095a 0x103c1c287d50952 0xe161eb853d0c86) (w 0x31622180dd0189 0x23cc4f7837d19cd 0xe362a68d1f0736 0x20a2062c0c50449))))))) (q (q (q (q (q (q (w 0xac615883b3070a 0xf5c1c2c9890765 0x2a6c267851910c6 0x103c4e289bb1722) (w 0xfc237885d107a 0x443c0ce8daa872b 0x30d439080171a42 0x2e44611812318e6)) (q (w 0xf464dd840f01a6 0x30ac1d080510841 0x262441d86531526 0x27144dd84ad081e) (w 0xa021f4c46f07a2 0x3d7c6cd87431852 0x20d457a824b1416 0x2714207803f1572))) (q (q (w 0x11bc1e889bb0a1e 0x110c1c584888887 0x26ec28283e90766 0x14f432181130952) (w 0x36aa1f4c2b1072a 0x30d438d910f19ce 0xe645d744c7802e 0x131c1ccc54b07fa)) (q (w 0x48c639801700a2 0x20dc2fd87f1002f 0x44c237839507d2 0x26442fb42b18562) (w 0x23cc40f82ff163e 0x16dc3cf8721033a 0xdf422786071ebe 0x14640bf8c6707ba)))) (q (q (q (w 0x14141da853d08de 0x153426b8863099e 0x1f8c4dd803f081e 0xe56158803f107a) (w 0x4a437580351299 0xe341d488dd0536 0xe6c1be84491cea 0x14140bf871d1a16)) (q (w 0x30d438d8c33099a 0xeac207854d09ae 0x26ec28783b50a12 0x208415883950fa6) (w 0xe562c08a24871b 0x34021c6c38d1051 0x2447938db10ae2 0x9cc0c08a7b0b8a))) (q (q (w 0x17c2448fa30f9a 0x48c28c88630092 0x11bc41e80d31536 0xac41da83ad007e) (w 0x14f432181130952 0x12b42668505081e 0x9ce1c689bb138a 0x143c62880110399)) (q (w 0x12b4139844307a2 0x11bc4dd89c50a0a 0x44c25482b1076a 0x7361c6853d0c86) (w 0x20dc42e85fb002d 0x11bc1c68113039a 0x5e15883b5007e 0x15d442b856d1795))))) (q (q (q (q (w 0xecc1bb85bf21a2 0x14644c483d718ce 0x153425684d710c6 0x7363f8803f08de) (w 0x55c05784ab1581 0x1f34039818b0522 0xfec20883fd0a7e 0x73601f846f039a)) (q (w 0x55c05780930709 0x218c039818b0522 0x10441fe89190f9a 0x7342a5854907f6) (w 0x17fc01f883d0fc6 0xdbc6c84157802e 0xe540e741cd8252 0x391c65c810d11b6))) (q (q (w 0xd146cf821b0cb6 0xa5c47989ef045e 0x203c46e81cc839f 0x262438e83b3039e) (w 0x143c282846f105a 0x1c9c37d84d7099a 0x5fc619874b186a 0x21c0d28246839b)) (q (w 0x2c7c4c88e6d051a 0x20b40e6880f0b7e 0x73c46e817f0a0a 0x1bec3938c330e96) (w 0x11bc28784d7186a 0x1fc45ba8d1f14d2 0xbfc09440878a9a 0x31c455880c4839b)))) (q (q (q (w 0x1efc0398291152a 0x73e1fd80c582fe 0x1f4c04382478822 0x27ba043c157002e) (w 0x152a0abc8f31ac2 0x152c20887d3039e 0x2ba043c017010e 0x21c41041cf98d6)) (q (w 0xecc54d82ea810f 0x2d3a139c3d707fa 0x2d5426784550a32 0x6046ad82731c06) (w 0xfc23787cd0522 0x16402487f101a6 0x31ca139c05100be 0x48c3f8846f098e))) (q (q (w 0x144139839901a6 0x34c3f8812300b2 0x356c0e742739042 0x9cc04341cf8302) (w 0x194c1624017802e 0x73a043c5090a1e 0x73e1488d5b07ce 0x732139c03f105d)) (q (w 0xaa4685800f01d2 0xaa617f8c7505e2 0x3a47c68035001d 0x73a01ac0c701ba) (w 0x96435142b194d2 0xbae0ab82c586b6 0xaa45f5836d1b45 0x5dc46e882d101e)))))) (q (q (q (q (q (w 0x5c2a084cd04e6 0x347c0ab42a989ae 0x135c1548fe1058a 0x5c13985450a82) (w 0x203c53481cc8553 0x20a20e6c1770a86 0xfec208840f018a 0x447401a81cd0a8e)) (q (w 0xde45ab403584e6 0x18341168d9f013e 0x20a41ac835b1ebe 0x150c28486a50d36) (w 0x20a204fd11d08de 0xd404f8547081e 0x11346e2409f84e6 0x36cc1cd8fa706f2))) (q (q (w 0x68c60640c5852e 0x3c4c88225010a 0xed41d980970132 0x20b40ab80c50756) (w 0xde41cd4085985a 0x21204cc087012f 0x5bc0b9813d0276 0xd6c1ac80991c96)) (q (w 0x1a941ab86990d36 0x11bc28285430a12 0x2162ff911d02ee 0x27c04282470a8d) (w 0x5c154803504e6 0x32a436e40358fa6 0x43450c86f908ae 0x2167de829711b6)))) (q (q (q (w 0xae204ccfe51cf9 0x23e41ae8d21124e 0x133c0698d850eb2 0x175c156809909aa) (w 0x27e04c82ad045a 0x150404f82b11051 0xfc0bb882f0a8a 0x27e6b381790f7e)) (q (w 0x23b44aa822f14bd 0x20bc069809f223a 0x44c2548017007e 0x27e01a853d0c86) (w 0x4641d1837d07b1 0xa5c2a284d722c2 0x115a0e6ca0910fa 0x734123cfbd135a))) (q (q (w 0x21f4504902f045e 0xd40698017013e 0x135c7f082ea802f 0x5c41040358a82) (w 0x27e2e88360802f 0x27a0e6ccb906b2 0x26d4116409f8d36 0x27e0e6809f0c1a)) (q (w 0x5c40788ff1361 0x336c6d842a98fa6 0x15c43ff85b91a02 0xac685b90af103a) (w 0xb162dc8d011b61 0x5c158866d09bd 0x20a2158c2a901a6 0x26c42d38a6517e2))))) (q (q (q (q (w 0x34c091804905d7 0x20b4104902685e3 0x29941758aa51052 0x26c43df85a712f2) (w 0xaa415882f102f2 0x24a41624209802e 0x16bc0aa85748553 0x20b426b89a702fe)) (q (w 0x20a466d90c30552 0x1f4c4d885a70ae2 0x55600b82730a7a 0x40bc81389ed048d) (w 0x64c069842b0c2e 0x21f414b89a3045e 0x3f844de8744848f 0x11542a084d70c52))) (q (q (w 0x34c654825f08ae 0x21f414b89a3045e 0xaa42d080388553 0x5c01f8155048e) (w 0x426a00bc8210412 0x25742ba41558a6a 0x142426784b68413 0x2d5432d8bfd0646)) (q (w 0xde41be8e4516da 0x32542c281f30746 0x3d7c2d782090ada 0x174443a907b1416) (w 0x5c413840f20f2 0x26240aa83b283e7 0x20a20aac5c50b8e 0x39aa0f9c27303e6)))) (q (q (q (w 0x826329840f0bc6 0x30044d3911d1052 0x9cc0f9824789ae 0xaa6578874483e7) (w 0x13343df81551409 0x142477242b18a7a 0x44742a68547147e 0x37e415842c5881e)) (q (w 0x274416242b1881e 0x5c2078df90562 0x7ce13981f3101e 0x9cc0f982471059) (w 0x316c1d941f39052 0x426c0b58535029e 0x26441a9836d0122 0x3fda0a7c9890302))) (q (q (w 0x10740498a710a6a 0xa459e42478302 0x57c31a9139158e 0x18fc24540298d22) (w 0x5cc1338f2705ee 0x19f41d042b186da 0xc244a642c58736 0x204211899505d7)) (q (w 0x53c4c483b30a02 0xbc642a87c7048e 0x44e44c8894d02bd 0x15c46588c131552) (w 0x430c1d9815f8b7e 0x32c2184c9890ffe 0x409c2dc815f1456 0x43c05d415f899a)))))))) (q (q (q (q (q (q (q (w 0x2cf483a88f8821f 0x6d2191c193032a 0xd1451d8b3d044e 0x6d619182bf067a) (w 0x24ac191c1950689 0x347c0da83771462 0x135c2668d850e9a 0x240a0dac4d5099e)) (q (w 0xd1679b85db0c4e 0x7e20dac5b90369 0xe82029c0530386 0x2d54087436f80c2) (w 0xefc507831d0dd6 0x86c14c82830572 0x43e3a187010432 0x1efc08781b51059))) (q (q (w 0x135429f8d1f06de 0x44c2ff846f1b0a 0x10441b7410f89ae 0x22fc5078798836b) (w 0x86410d8fe50506 0xa404082ea8437 0x91c0a789890766 0xfec416817f0b72)) (q (w 0x6d43df817b0a96 0x135c6c28715021e 0x203c08981f3099a 0xa600b8273068a) (w 0x14c114824b0505 0x10443a083cb141e 0x28fc1628c33186a 0x43e7de83450a12)))) (q (q (q (w 0x247410d8e3f06b9 0x1c3c39a874f0e7e 0x5ec386870b0e22 0x151c2a48411080e) (w 0x5c1a28029021e 0x44c13981f30bfe 0xbc40af882c8053 0x135c29f817f06de)) (q (w 0xae419182ba821f 0x113c80d8db282bf 0x3854315865b02be 0x1da43a687ab021e) (w 0x133c26b85ff1b0a 0xc24413410f89aa 0x86e0bb815f905a 0x43c28783fd0a96))) (q (q (w 0x9cc0f9801709ae 0xb12087c029101e 0x57a162c509223a 0x5fc1628407010e) (w 0x203c13981f30bfe 0x5c0878fbd0052 0x26e410d8548810f 0x17fc014810f010e)) (q (w 0xa6407827303e6 0x34c5f385451419 0x10b416b40878fa6 0x3582087c505090a) (w 0x3e3401d8629198e 0x23b404c845312aa 0x1f4c069806320de 0x21c88e810f1372))))) (q (q (q (q (w 0x190c13980290952 0x7cc2ff80170a7a 0x391c0f889ce8053 0x1ab44f788f302ae) (w 0x2d546e24087881e 0xd645f08edd11b6 0xa5c0ab80350cb6 0x135426784d71ffa)) (q (w 0x24f400740359aca 0x19c5fd8b650122 0x19e0bf87bf03da 0x65437581bf0f79) (w 0x13542678d9f1b0a 0x33450c844f18ce 0x11bc4178ffd006a 0xd60148017007e))) (q (q (w 0x286434d8a3f1ce9 0x151c284911d010e 0x2e941044087881e 0x21e88e8087134e) (w 0x55c7c681bf1c8d 0x3141d5409993de 0x151c284869b0d32 0x21c41440c5a23a)) (q (w 0x26e2043c46f04e6 0x30e45be40cd8592 0x13b41d9810f8f7e 0x1f4c0bf80670a02) (w 0x10441bc80c480cf 0x19c41640c5a0d2 0x34c50c8357018a 0x11bc3218099018e)))) (q (q (q (w 0x9cc6b2911d05aa 0x21c2ff8273019a 0xa60148017006a 0x298a01ac13d07e9) (w 0x411c15d40678bb2 0xdfc63340878572 0x1e740cc89c10ec6 0x8647ab855d1e66)) (q (w 0x208204cc4d109b2 0x38841b140c58052 0x33624186bb0cbe 0x152a0afc8cb0479) (w 0x73a0f8c50f0806 0x7ce02481cf8302 0xeca104c6390d21 0x187431a85ef1286))) (q (q (w 0x16e444889890c4a 0x91c0a4421b850e 0x11920a4c9d30522 0x4394232423d8286) (w 0x8f6266823c858b 0x16f40d290d30af9 0xd9c4fc42c9851a 0x18dc0b3909685af)) (q (w 0x241b883b90d6a 0x16e43fe41678d82 0xc0c63c42eb8ae2 0xc42ba42f1892e) (w 0x16e444886351a4e 0x14dc0b340318d8e 0x28e45c44167861a 0x21fc69e8b6a8613)))))) (q (q (q (q (q (w 0xc7636185230ac2 0x3a182c3530609 0x2bc03d83e51fc6 0x4ec0d88b5114f6) (w 0xa140c0816d02e6 0x59c65640af8122 0x14bc07d909a82cf 0x51207dc1810882)) (q (w 0x1aac11288cb0122 0x3bfa0a2c18113e2 0x437c244863b1286 0x1494249856311c2) (w 0xc76249831c8647 0x170434586350e11 0x74c16b43638062 0xdbe85482f51a02))) (q (q (w 0xc742b090e10611 0xc2624986c30a46 0xf1218ec66b1059 0x389c4b286cb02a6) (w 0x247c73383b282a7 0x1b2c2928183070b 0xe3636588910cc2 0x2da4362891f0765)) (q (w 0x2b8c1d943958306 0xc1e3658307182e 0x409a1ccc6cb065d 0x133416243a98326) (w 0x135c41642c59042 0x3a2416283ad904a 0x189431a8942858b 0xa1c61c85bf0d16)))) (q (q (q (w 0x133460d821f0062 0xeb441043bf8322 0xf0c65e857c878b 0x123c1df83c487a3) (w 0xc410d42c5858a 0x6442668c1b043e 0x70447d89a28063 0xc41e24191852e)) (q (w 0x39d2018c2c514b6 0x1354267866d03e2 0x7c62ce840f0ba2 0x2be0b98265015d) (w 0xd9c16b81d305e9 0xd4c47841d38602 0xdbc0e9816902ca 0x312a0b4c3011872))) (q (q (w 0xc140408db107a2 0x26ec0bb81790f7e 0x30e40b485c5101e 0x18d446741698a0a) (w 0x74c1b685c71a02 0x2ba10dc30106de 0x171463540918122 0x26240488db106ea)) (q (w 0xa1459b4091860a 0x5e404887be815f 0x5a410d81f102ee 0x1a5441384cd145a) (w 0x1f4c41288290012 0x246018823d1042 0x209c1e2865302b5 0x56e004882d1052))))) (q (q (q (q (w 0x27bc659834111f1 0x7c61a088ea82d3 0xc6018809102b5 0x24626680cd105d) (w 0x296c232852d0a65 0x244266882f078a 0x7c1bf40318062 0x3b5c4f2800e8123)) (q (w 0x33c15d415b8876 0x20aa10dc37f0122 0x14844a440318062 0x30bc0b6423d8a36) (w 0x5ca132c441027e 0xdf48a042c5985e 0x20ac249831c85eb 0xae21a9c031063b))) (q (q (w 0x230c1ff86070ce6 0xc04407829715f6 0x124c29e846f0c9a 0x20bc00488270ba2) (w 0x34c26d84d30612 0x231c2668a5b1042 0xd4c29280091052 0xc26018882b0fa6)) (q (w 0x18c09181770645 0x133474a882101a6 0xc441583090fa6 0xc6018882b1a4a) (w 0xe2c2c883f30915 0xc8e3f4882a8613 0x167c5ab43538062 0x4ac0248b531052)))) (q (q (q (w 0x2084063844f092e 0xd6c04384cd186e 0xbc440782971dba 0x2d4c066882f02fe) (w 0xf1474484cd0cda 0x13344128353186e 0x336018882b092e 0xd5c2928c8b1235)) (q (w 0x2344178880f1dba 0x2d4c066853d0fd2 0xc6018882b0012 0xd6c1298e7322b9) (w 0x9e37a8026819b 0xd4e19f83410e65 0x27021b7c9890291 0x115c33a843106f2))) (q (q (w 0x91c50b437588a6 0x474855892e86fb 0xefe14b80d317a2 0xefc07e8f990179) (w 0x282205ec0d3205e 0x41bc81780fd110a 0xefe0698a6f067e 0x122c31f804105ed)) (q (w 0x54c1cc40419e4e 0x13e41c6439989f2 0xf462e8907a871b 0x10ec6878d6709f5) (w 0x106020817287af 0x3c92070c0e11a15 0x9fc1e843d985fe 0x4b406e8d0a87a3))))))) (q (q (q (q (q (q (w 0x448c61940dd8262 0xfa620885470b4a 0xfa40bd8a351921 0xd6439787370e1a) (w 0x8921f4cedd06ae 0xfce0578991220a 0x264414581a3078d 0xf1e03d80af07e6)) (q (w 0x12a1f9c33f1dc1 0x30cc055404b86e2 0x203c055c547222a 0x34c20782f50602) (w 0x103c17a80aa87eb 0x17c58140ab81a6 0x171c0d287bf0afa 0x74c4074305860a))) (q (q (w 0x20a420780ab060a 0x243e98821118e 0x20bc2498825091e 0x1efa055c82b0062) (w 0x16bc40781d319ea 0x67415e833d125e 0x2e5c2d98c330e3e 0x5e44168afb15f2)) (q (w 0x2d4c2ce89c505ea 0x20843e9840f01a6 0x20ac0188829091e 0x1c6c1a940ab8156) (w 0x209215ec92f1d46 0x20bc41584930156 0x10c479b8e748157 0x115c22983790c52)))) (q (q (q (w 0x42443368b530ba2 0x20840698009081e 0x14241f94305891e 0x2bec5cb8a6f1e6e) (w 0x2d4c43a882d0ca6 0x208484880d3060a 0x1f4c004840f091e 0x6f412581fa860b)) (q (w 0x3cdc1a08374837b 0x20a2125c6531c3a 0x2ac4178531060a 0x232a055c82b0062) (w 0x1aec5bb85e70b8e 0xfce055882b060b 0x57e0d581a502bd 0x10c42be8f151715))) (q (q (w 0x115c229837706f2 0x387419f834102be 0x20b45bf88c702bf 0x244e28177104e) (w 0x123c05588210d2a 0x103c1f980311056 0x20ac24781ff1052 0x20ac23782c30fa6)) (q (w 0x2a745af880e8357 0x5dc70e906f06a6 0x48c43a8b7f105a 0x2084069882705ea) (w 0x20a4207869500c6 0x424424783050fa6 0x2ac0d582c30012 0x2082055c82b08de))))) (q (q (q (q (w 0x20ba0d5c0ab07ae 0x16740d5864d07ea 0xc441580ab16a6 0x2ac41586f71052) (w 0x20aa0d5c7d30a7a 0xc160d580ab119a 0x5dc5bf815f1059 0x31ec41080d3138a)) (q (w 0x1a5401888270b3a 0x20ac00480ab0356 0x3b1a0afc40f060a 0x57c41441ab9392) (w 0xc1646f864c82bf 0x57e0af882b0156 0x57e0af8a2d0fa5 0x22c21ebce7f0ad1))) (q (q (w 0xfce41580ab02be 0xfd63238e950da5 0xfcc1fa901d1099 0xfd641580ab02be) (w 0xaf405e841305e9 0x167441080d313de 0xc04413882f101e 0xc1441680090c9a)) (q (w 0x57c1f980ab0062 0x2f641483f51056 0x20ac05e901d1049 0x8f205ec15f0156) (w 0x208215ec5210f4e 0x102182c80f077e 0x34fc1ab8c3b0306 0xc162378827060a)))) (q (q (q (w 0xc140698f1b11c1 0x20b4414882f0012 0x57c018882507e6 0x2f61fa882b017a) (w 0x1f4a182c3571921 0x57c41240bd817a 0x1b0c44784a082bf 0x2ac05e815f0a46)) (q (w 0x2f619180ab9056 0x1efc0c28c8d1921 0x57e76e83d106ae 0x103c24b8303101e) (w 0x57a181c009104e 0x203a0afc827081e 0x209c181815f140e 0x248488497105e))) (q (q (w 0x61c648415f904a 0x209c76e83570a4a 0x203c0c682f08607 0xbc600484970606) (w 0xc0e0c38ec31235 0x2ac05e82f102bd 0x57e41480311056 0x424424b8b7f155d)) (q (w 0x203a178c0090d2a 0x57c17883bf9516 0x2ae05e882b0156 0x14246198b6115f1) (w 0x1efc5988414817b 0x34c19e895482bf 0x3a2424788211c46 0xd4c81783ca85e3)))))) (q (q (q (q (q (w 0x3a8c41080d31c3a 0x432a1e5c6531e6e 0x49c52d41438286 0xbc441683cb024f) (w 0x3e4a178c009104e 0x69410a857d1ada 0x74c10f828d0b7a 0xbc44078301149a)) (q (w 0x1f4c4128009105e 0x20ac05580311a4a 0xc2c82782c883a7 0x2efc407428d9042) (w 0x1b044e187d3051a 0x74e055882b03a6 0x324c65081a706f9 0x240bb81790f7e))) (q (q (w 0x50a0d3c48f0876 0xc340d38be7018e 0x74c055882b149a 0x53c71141438fa6) (w 0x53c125882c829f 0x2f9c40781790f7e 0x50c41080d30322 0x1f4c05585ff0062)) (q (w 0x24413882f03a6 0x349441241439056 0x2ac4158143029f 0x2ac41581d302ce) (w 0x3ec147909a8287 0xcac61c41678a5e 0x64624b843b14b6 0x35fc751817f07d1)))) (q (q (q (w 0x125c14b8e89105a 0x2441387e90226 0x20bc1df81911042 0x50c24b8c63029e) (w 0xc6018882b0156 0x2c52055c0c112e5 0x5ca060c5d11efe 0x38b40be41438b92)) (q (w 0x6460be83b0829f 0x33c4f78cb306b9 0x1d5456188711986 0x2b0c52541a78ece) (w 0x22320e9c51110e2 0xe82125c6531496 0x222c064828da21e 0xbc620785411d7e))) (q (q (w 0x2fcc60590c90755 0x412a186c10513de 0xcae1a08105052e 0x29d21bec5af1955) (w 0x18d461f43bf8a1a 0x36742c988891902 0xd521e5ca6506e2 0x416443586690482)) (q (w 0x29946af4241930e 0x299484b8b7887a3 0xfce31c89a487d3 0x4a21fac5a51935) (w 0x256c23343fd9a16 0x105669087448807 0x29941798d111991 0x274c1fe42f385fe))))) (q (q (q (q (w 0xff607682ff02fe 0x109a144c36d0511 0x68c1f580330706 0xce1458c0700fa) (w 0x1cca03ec073039d 0x4fc12b41a395de 0x4c212bc52b072a 0x61c6b580e181c2)) (q (w 0x369a098c49b05fe 0xe0e21784511e02 0x3b424d802f1145 0x32e29580ca872b) (w 0x109e4148e4d104d 0x20ba215c59d1509 0x12643264441884e 0x34fa221c82b0602))) (q (q (w 0x2b3a224c5d111c6 0x20ba192cedd064a 0x1104412444d98fa 0x2d9a227c8230012) (w 0xc0415344518cbe 0x11462288105101e 0x114446f8d750fa5 0x20b446384ff0f5e)) (q (w 0x245a9844f1176 0x2084018882b1046 0x113e01888231302 0x22f45068a1f0fa5) (w 0x42444128427081e 0xc441588230012 0x208c4c08821089e 0x23a227c8290062)))) (q (q (q (w 0xa1405786b70792 0xd5459f88cb05d2 0x11aa228c1810d66 0x31841d9889b0786) (w 0x1fc54a828b07d6 0x67c31b866708a2 0x9c21e1c1810d66 0xa14057808f0792)) (q (w 0x6044658b09044a 0x23e0c08cc50116 0x11b401580330289 0x226c0c080e5001e) (w 0x2960528b088057 0x51603d80330d55 0x20b21e4c17f0cf5 0x26042278821217e))) (q (q (w 0xfae41580311046 0x30d45cb876100ed 0x2bec207859d15f2 0x113e018882280ef) (w 0x1122228cb531055 0x41441aa44498b3a 0x6c444d82e90276 0x67c1e1866700d2)) (q (w 0x6c4047802a833f 0x1aaa015c6b301ca 0xba41948225014a 0x23c142828b1136) (w 0x29a4052c6b30426 0x240cf802b0c8a 0xae41583eb0cda 0x24c09988cb02e5))))))))) (q (q (q (q (q (q (q (q (w 0x243401540e594d2 0x6dc3df8b8101ca 0x231c20782e30852 0x2414b81050882) (w 0xae22785051056 0x7645c2889b0289 0xc0405281b1101e 0x29640789d30362)) (q (w 0x2c241128151015d 0x2434049813302e2 0x1efc5c081b1014a 0x203c1b889d30852) (w 0x19b40048441118e 0x113c282882b07d6 0xca015c40f0056 0x6c41538ca501ee))) (q (q (w 0x5e418087bf13a6 0x27544dd880f02ee 0x113c01580090882 0x302015c8251056) (w 0xac41440338b3a 0x3ed2015c82513a2 0x2962a58cd30762 0x1f4a015c02b1051)) (q (w 0x39641588df1402 0x6744bf40f78056 0x20ac24e87d28267 0xac3e941458056) (w 0x5fc534812a82a3 0x20940a880ed081e 0x2407b9091028a 0x1b454f41459056)))) (q (q (q (w 0x14e43e48f7d0126 0xce402483b30742 0x2bac42e817f0256 0x2062036c7dd01da) (w 0x3dc848806d0792 0x2094411800910a6 0x1f7407682ef0062 0xac41581451d1e)) (q (w 0xfec214402b888e 0x1b0c05a85610f7e 0x209c4638449105e 0xfac00480311046) (w 0xac279882b0932 0x14144ea844e80db 0xac221880f00da 0x1f4c46f895280db))) (q (q (w 0x158a036c02b00da 0x301428281832072 0x2d65a9849909e6 0x2d407bcb0d105d) (w 0x424401580311046 0x2d6415800900da 0x3de5a98b4101ed 0x203c3e9847b12a5)) (q (w 0x20ac03680b501ee 0x2142015c8290056 0x2082036c83d0a9e 0x113c01588250a9e) (w 0x10bc19d88a4816b 0x203c1f98a2881ef 0x3afc3e9817f01ee 0x11cc41783790a0a))))) (q (q (q (q (w 0x135c726842f1f9a 0x2094411882116a6 0x20ac0048031016a 0x2d6414802b07d6) (w 0x113a015c02b1041 0x51601580f7948e 0x1adc31c8d4d0bf1 0x14ac78583710ace)) (q (w 0x20ba0a8c0090d86 0xc040c181510066 0x2d4c0a2898f099a 0xfac05a802b089e) (w 0x127c06e40339056 0x2d446f81830fa6 0x4252019c0331056 0x5163298c0513e6))) (q (q (w 0xcc0a8c935101d 0x5c6415844f16a6 0x1b0c29583711489 0x60c0048145105e) (w 0x3e846cc8a1501fe 0x113c5a9817101a6 0xac05a83eb1056 0x1b0c192402b8066)) (q (w 0x2d4c4078b41105e 0x11ec0608b52828b 0x51423d87d3089a 0x20ac00490910056) (w 0xae01980b507d6 0x20a2019d0870af9 0x3a14862402b8056 0xdc41dc83b30fce)))) (q (q (q (w 0x209205ac6c1079e 0x20ac5df844f13ce 0x47c0f987be8183 0x41441786b3112a) (w 0x17c0e787be828b 0x107459341718092 0xf7c1d983970bd6 0x1efc0e7814700d2)) (q (w 0x24018817702f2 0x484359802b1056 0x41441786b302e2 0xac2278145018e) (w 0x2efc4108825101e 0xb5a060c0c11056 0xa4410a82890f76 0x274c3df8b810362))) (q (q (w 0x276c4078301077e 0x20bc415802b0062 0x1b044108825089e 0x306015882b0182) (w 0x3043668da11041 0x3dc060c82b0056 0x114a07bc82b177e 0x34c07b86cd075a)) (q (w 0x20ac0608019085e 0x114200cc44f0056 0x306227801902a2 0xcfc1a08a4b1e05) (w 0x384c23940f78572 0x366450a8fa101fe 0x318a0a2c42f01a6 0x13fc1b141518946)))))) (q (q (q (q (q (w 0x20ac00c802b0d8e 0x73e3668da0833f 0x3da0f9c63112b1 0x176c05281150bba) (w 0x11e40f9850d1be2 0x67c416850d05aa 0x114422780190182 0x2940e78824814b)) (q (w 0x1872052c82b0056 0xa3c2de807f0bfa 0x51441040f7843e 0x294227801908a2) (w 0x5162898f34814b 0xecc4868423225d 0x1b041e783710772 0xac884882f0f7e))) (q (q (w 0x18c052882b0182 0x243405a40198032 0x31c41783710772 0x30441080a50032) (w 0x209200cc82b0056 0x208400c882f1692 0x66052882b0056 0xc441780cb02a1)) (q (w 0x304089802b1056 0x6600c8447014a 0x161a052ccc11885 0x271c1b440b584aa) (w 0x392060c9a10bd6 0x1f4a072c8210032 0x2b9c407419f8032 0x2d4c0cf849d1ad2)))) (q (q (q (w 0x208c415882f0a1a 0x39607288210062 0x318a0f9cb930f25 0xac410819f093a) (w 0xaa072c82b01ca 0x3944158825039e 0x5443f140e59042 0x14f4223802b1056)) (q (w 0xc400c88231306 0x3940188aa082a3 0xac41588ab195a 0x2b9a0a8c0e502a2) (w 0x38cc577898d1d7e 0x10bc6e5882b16a6 0x208c0728151052e 0x32b453f41518062))) (q (q (w 0x208c015882b039f 0x203a018c0e50062 0x64415803108f6 0xccc0cf401982a2) (w 0xac00c88250d9a 0x75c62240199056 0x43941d988270716 0xe0427f8f671312)) (q (w 0x20b421d84ff08d6 0xae432184a7018e 0x2422015c019052e 0x46c4e240318876) (w 0xc442d88a916ae 0x278c2338377099a 0x213a018c0c70876 0x64018846709fe))))) (q (q (q (q (w 0x2952018c43b018e 0x1f6c3f0857119de 0xac411843b0062 0xae14b82b9018e) (w 0x103c04f90051375 0x36e4429885717d2 0x31c23583770032 0x190c36a40318876)) (q (w 0x3764018409f8032 0xc614b82b910ae 0xe046a18d5102b9 0x2ac2bc857708c2) (w 0x2122055c43b0ae2 0x64c16a80ab0062 0xa5c15c80c712fe 0x6432184a70cda))) (q (q (w 0x3961ad8d088157 0x1f8c0a8c37d1e2d 0x15c4677415d8fb6 0xc621d8031033f) (w 0x2d5c05c80511d35 0xc442188470b4e 0x25fc0c9879506ee 0x6414b82b9018e)) (q (w 0x212421d819e8063 0xbbc3f38031107e 0xa5c15c80c70f2a 0x25fc0c9815d0156) (w 0x213a015c09f0056 0x119c42d88631f06 0x374c846842d13b2 0x129c17182511d26)))) (q (q (q (w 0x11bc34981051d9a 0x25fc00d86430056 0xa5c15c80c9018e 0xa3439940318032) (w 0x734207836106b6 0xac0ae8c4e813f 0x644bf8193088e 0x734072402b8062)) (q (w 0x2d6c41483610026 0x6414b82bb045e 0x103c690809e8063 0x20a42d3809f8192) (w 0x449a018c0190062 0x2ae3998761221e 0xc64128031105d 0x3963998f6b040d))) (q (q (w 0x33614b82590199 0xae01580310fa5 0x21f441889db1079 0xdac06680868063) (w 0x169c2078361013e 0xa5c4ed88431062 0x211a043c019002e 0x5c018808700da)) (q (w 0x21e2018c02b0032 0x115420485050862 0x4465482f518a2 0x268c41f822f0072) (w 0x21242d386df10fa 0x212c41988510b1a 0xac25482970062 0x1f5a008c0190c86))))))) (q (q (q (q (q (q (w 0x1f643ea80030052 0x64015801112fa 0x17447af8c6c8023 0x16846a9840f039a) (w 0xae4064897f0036 0x1c0a014c019052e 0x1424450813716be 0x196c7f08359064e)) (q (w 0xae4064897f0036 0xa4414402b852e 0x103c0e684148053 0xa5c2d08d5300ee) (w 0x280c61940318032 0x111c018882880db 0x5c47440298052 0x3a7a014c0190052))) (q (q (w 0x642d082591366 0xa6014882e8063 0x32463682310f89 0xa5c4bf82b90036) (w 0x354c0ab40778032 0x174465c82970b42 0x2cd410d40878032 0x5f47b886731996)) (q (w 0x21c3298afb1222 0x1ccc3b0807702ea 0x174465c87370e26 0x6414b85a11aa6) (w 0xa5c6a98733154e 0x174465c85a11f4e 0x8ac84c40878032 0x32e403b8087013f)))) (q (q (q (w 0x212c42885d11aa6 0x442d082970052 0x2f457d40298032 0x4c3a2813280ef) (w 0x103c7af87330e36 0x1cdc39c80771972 0x17440188f5f1972 0x1f743ec87e3081e)) (q (w 0x6400885a10052 0xae414d828c8023 0xa048044029881e 0x3d045ab8179017b) (w 0x1da401480c9221e 0x292c39d891d19ee 0x1ccc39b87390dca 0x336349882c8053))) (q (q (w 0x12bc21c41338032 0x67438b856f0c66 0xadc15c801b0192 0xa432d82991cfa) (w 0x143c34e4137881e 0x13640d3415d8bae 0x143479081331e5e 0xa432d815d026e)) (q (w 0x403c5ab4137881e 0x18ac3298e9b00a2 0xf4c50585090a1e 0x6409b85d9055a) (w 0x46c2064137881e 0xd7448e83a10756 0x103c36e86eb0ea2 0x20b427f9004833f))))) (q (q (q (q (w 0x69e00c8823002e 0x67c0e6c0510741 0x38ec6d582bf019e 0x86410b8f5f0bae) (w 0x82a09bc40f026e 0x67e20789c51e9e 0x81e02c801f16ad 0x1cf40bc80bd0735)) (q (w 0x674390871b033e 0x103c4118017088e 0xaec10385d70bb2 0xc6418d891d0032) (w 0x4dc69081330e8a 0xe6a05ec5d9081e 0xcfc525891d229e 0x17642eb80bd0ca6))) (q (q (w 0x2f620781371a42 0x14242878de916d9 0x103c6908745055a 0x645788a0b033f) (w 0x2ccc1e98a4a840f 0x2bc410382138ca6 0x103c09b8d21017a 0x183c39e8280817b)) (q (w 0x3d041e0805f221e 0x69c20789c50416 0x34c2078d210266 0x176409b80bd0192) (w 0x116c47c41338bae 0xd4c525910f123a 0x175c0998653067e 0x103c09b8d210bb2)))) (q (q (q (w 0x67a05ec0bd0192 0x2f45058af10426 0x6420781371a42 0x645ad80111052) (w 0xfdc01440bd905e 0x7342e88f5f147a 0xa600c85a1081e 0xa4578824b0e89)) (q (w 0x103c2e88a3d1ebe 0x20bc41480190b42 0x1f4c4128011017a 0xa6207907e8023) (w 0x4205ecfe50e89 0x2822008c82913a2 0xa5c7fe887d1806 0x4600888248267))) (q (q (w 0x1cdc09bc763224d 0x642d68ba5033f 0x9dc7a68dc6834f 0x1cbc386817c840f) (w 0x34c10bccb30427 0x18c32982071526 0x34d210cc0190b5a 0x443e9422b8a6a)) (q (w 0xe6c0488f328023 0x30cc26b87610e6e 0x42f44dd854d186a 0xfc62f4091881e) (w 0x44416801901ae 0x210412288128463 0x141433685a7007e 0xbc2122c0191376)))))) (q (q (q (q (q (w 0x27144dd90bd0b4e 0x8c4122880f0032 0xfc41142458022 0x373c110424b8032) (w 0x169c14b8361020a 0x203c00c8ba5081e 0x91412586950a82 0xc32110c0110462)) (q (w 0x26a426884d90656 0x1a541258221101e 0x209a110c0110462 0x19b4008837107d2) (w 0x8c44dd85050442 0x19b428283e8848b 0x226c44f425186e2 0x23e3598b79011e))) (q (q (w 0x2a431e8c410949 0x2040b1800f0d2e 0x6c404783df0a72 0x13344e986b30f7e) (w 0x209c53282511352 0xfc25380d706e2 0x8c433686430022 0x5e40bb82210032)) (q (w 0x2152040c829048a 0x2744040408f9b16 0x32cc56d8ba48103 0x13240648fc88153) (w 0x2a645f390bd0696 0x206040882882c7 0x208c110c0471059 0x8fc08c908c848b)))) (q (q (q (w 0xe8428383af0662 0x642d0840f1b5e 0xa06285829284a3 0x8c441182511051) (w 0x640408011007e 0x292485291128023 0x20614b8dbb020a 0xffc20484351ca5)) (q (w 0x46c1d0868708f2 0x642d38dbb020a 0x4600888248237 0x202448580c903b5) (w 0x41fa0edc2971c7a 0x2a4c65b423187fe 0x11e48468c95086a 0x4147668c4d0d0e))) (q (q (w 0x1f4a128c0190b4e 0x9e430740118022 0x3afc5d28dcf0b62 0x5ec02686bf0a82) (w 0xa5c00980d90e1e 0x25a47f44279881e 0x103c00986ad0b1e 0x134484242898032)) (q (w 0x42c2d88734851b 0x42e385878d0e1a 0x1d7c08583a517bd 0x14940ad410b8e1a) (w 0x2bb4008415b9b7a 0xab601c8820854f 0xab2041c083104d 0x642d388210efe))))) (q (q (q (q (w 0xab615380110106 0xb8e73f8b070765 0x15c45468fd90ae9 0xab6156882285e3) (w 0x14f4099870b029d 0x20840698be70b4e 0x4457680830032 0x392099c2ad1046)) (q (w 0x292412f89bd0842 0x33aa0a7c6531526 0x1b3c246818309e6 0xab633680190c86) (w 0x1c4c654855b02f9 0x32cc817873701ca 0x194c4de80b90b4e 0x1347a140e58032))) (q (q (w 0x275c1708e930e46 0x39406780c9022a 0xa5c2d38653137a 0xab4411404d8032) (w 0x440a7808281cb 0xe4041414f8266 0x20f4069812300b2 0x4409980e5029e)) (q (w 0x642d38cce81cb 0x3940268082829f 0x20bc09980110a7a 0x267c410404d9046) (w 0x3965f380c701a6 0x23f202bccb300ad 0x275c1708075037e 0x242c02b80c9022a)))) (q (q (q (w 0x53c10c4075852e 0x1d40418010822b 0x169c32982071526 0x449a041c01900c6) (w 0x169c0cf42198ec2 0xab654980630032 0x32cc7fe814110f9 0xa6c777414181a6)) (q (w 0x4447f78b550ce2 0x39cc01d83ff1f1a 0x9dc86d86a90332 0x401c2d388e70426) (w 0x640698cb303e2 0x20c41e91670282 0x4429e80e5054e 0x20e02680630266))) (q (q (w 0x16bc072d0250af5 0x15c47998f570326 0x2a645f380d3055a 0xab20a0c8410032) (w 0x84e5498217019e 0x3ccc0c9857101c9 0x85c06380d10426 0x504473811502ee)) (q (w 0x194c54985a7040e 0x13cc00c884100c6 0x81c0a081151062 0x18c04188470ca6) (w 0x169c008853d009a 0x24b2026c1330032 0x2bdc1ff840908b2 0x20e2d38a3d0392)))))))) (q (q (q (q (q (q (w 0x64875843f057d 0x13cc11e8ce881a3 0x3440638e270f96 0x3d7c04f83fb0826) (w 0x12342e880190b4e 0xa64525869e81cb 0x21c15482b90c56 0x6429e80830ba2)) (q (w 0x208471389748107 0x20c06380d30a7a 0x3940ff80d08107 0x642d38083013e) (w 0x13400888230ba2 0x27e04f80d08107 0x292a041c083105d 0x32cc04380d19c7e))) (q (q (w 0x194c5498d3f0b4e 0x311c1d040e58032 0x3dc457d88c307b6 0x642d385d10ca6) (w 0x34208ac0c901a6 0x21c08a865d067e 0x2bec69f85a701ca 0x20bc00c86531526)) (q (w 0x13400880830a7a 0x20e2e8809e809b 0x21e4118e271041 0x13204fc4f30479) (w 0x2274171404d8496 0x33402640e58116 0x3eec37041158032 0x109443141338e4e)))) (q (q (q (w 0x218a0a0c46f1506 0x7262379169008e 0x2bdc34f8af11495 0x20c31786270572) (w 0x5040e485d119fa 0x169c008853d022a 0x3c5a041c019009a 0x169c00189411ede)) (q (w 0xba20a0c01907c6 0x274c0d88a7d01ca 0x2e043df86cf09e6 0x50419e814f101e) (w 0x14f4321916f03a6 0x20bc00c8cb30cda 0x169c00188211b76 0x3dec35440e58032))) (q (q (w 0x169c3998fed02fa 0x3fc099870f0032 0x7c471e8fa1023e 0x39403180ff97ce) (w 0x6465985a70a7a 0x34fc8b780d081cb 0x642d3882f1966 0x20c29e80e504a2)) (q (w 0x862041c04d0022 0x33c00c85a70006 0x45c62140d180c6 0x17444608aab1816) (w 0xc00881c9022a 0x33c00c85a7009a 0x25b41cf40e58106 0x169c001845b022b))))) (q (q (q (q (w 0x46c04041338032 0x10242d8856a8103 0xc09981150cae 0x6411880630b4e) (w 0x280c62381328237 0xc32983e31e02 0x39441780190b4e 0x13404180cf0192)) (q (w 0x6c454a909a8107 0x1acc29589d31cfe 0x20c11080d681cb 0xbc2099c019009a) (w 0x1efc2098ccb06ee 0x209c40780190b4e 0x39440b41419b76 0x39600c8dbb01ae))) (q (q (w 0x10f4858828b17b1 0x17c4768800d00f2 0x2a3465f8aad2106 0x36532857113ca) (w 0xba203cc80d0571 0x13cc2958371162e 0x34407414f831e 0x446dd814101ca)) (q (w 0x20c06b804d08de 0x8d468a400d8032 0x274c2b889e5001e 0x209c0c187b50d66) (w 0x35c02384f3101e 0x14f434a80190102 0x20c008800d018e 0x32cc07f400d809a)))) (q (q (q (w 0x20603180190b4e 0x11d43198cc10ee1 0x46c32a84350cba 0x6486d82b50566) (w 0x76c09040e5819e 0xd7a07fc063020a 0x12c406883270ea6 0xab40d3833f0532)) (q (w 0xc08d83a70caa 0x33c11880630b4e 0x9fc07f827704fa 0x3400c808101ca) (w 0x20c34a80110a7a 0x1efa006c133009a 0x20600c85a7199e 0x3ac2068cc951d61))) (q (q (w 0x197450d85d31b5a 0x11e423b8aab211a 0x39600c85a70006 0x203a052c1170149) (w 0x3d3c06840ff84a2 0xae4537862f1e7a 0x34600c85a70006 0x3fc068833d029d)) (q (w 0xcfc12640d18a7a 0x10d42e985d51b5a 0x2aac84680e50c62 0x642d3800308ee) (w 0x3fe06780a481cb 0xc29e80e501a2 0x4404080190b4e 0x6404180d7009a)))))) (w 0x36414800d0266 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,66527433515093),(2,10847144930335655264275),(3,1148544363044741160),(4,2040039),(5,136901613223976),(6,131951596314649),(9,4169432588349610565637),(11,7933054781343073214504),(12,983093),(16,972878685320454277),(19,66498447197159077107204240),(20,544997683828695065),(21,38386973711363192876605465),(22,828759099465596967),(23,123709555384467),(24,4169428084749983195183),(25,8707601839863068270612),(26,113812205691040),(27,17114497145),(28,30830744594392693826854916),(30,56221839806623085169639464),(31,17114521721),(32,69521425950588290358050857),(33,120960977658043),(34,76472417223339398754893865),(35,139102516093015),(37,9408924967160140472465),(39,9408924972109753909288),(41,468430988847120391),(43,2535437389880744603344391999913988),(46,436871705521192977),(50,257522661221307960915172458512),(51,572019281592967209),(52,79723788034088),(53,84121834545192),(54,14942434725583869714527),(55,79723788017704),(56,84121834528808),(57,84122371432488),(58,21104029870475420226951290270915960840),(59,1010281480482142292326658924641),(60,563009331076177940),(62,1085487367232561192),(66,27808467073957205939494936),(67,1139534410715676756),(68,123703179010133),(70,1148550411231789246),(71,1035945570361876582),(72,2576175538829575252668935467008032),(75,57180309553229),(76,2535578530460909125386590803632169),(77,8191282198221545406598),(79,123710025162965),(81,139104932995124),(82,31435281421765298142486532),(83,69521167687164059169529896),(84,7969952814323684827189),(85,257516917753600506715787378692),(87,6457081081462711713832),(88,1148550411634598102),(90,499956740155785263),(91,1751951388109856789),(92,572025875844210733),(94,4686031492757160575020),(95,76472897032376939128995893),(96,77380661380305078267273399),(98,7933054781343543337013),(101,140203907621047),(102,5608368711288796930101),(106,8117549295362765340820),(108,36264903326672848703105871815657863095327349997572),(109,1393950399820045201701611512736938624844898329),(110,972878685320454184),(111,828752501658509364),(112,65289853400915678338392104),(113,1017911383931650100),(115,117107988783156),(117,10268876852),(119,6936804518167793008680),(120,990910679572750469),(121,117108257234996),(122,10000310324),(123,77380624486819677278044305),(124,14295408692),(125,8486488680434570231953),(127,31435281421780691439509525),(133,48020917240859311832254813382495567913),(134,84023517582450822507331602),(135,7933032308980910915600),(136,3173083187703512612868),(138,31435392102258881014595588),(146,563017027187785773),(147,16711868629),(152,1013427026428895272),(155,1824015029326905348),(161,69521425837985653746442281),(162,572024229798273103),(163,72845639868082702519509032),(164,72845824380588575295676456),(166,1139507474359001140),(168,1040421682399911996),(169,1139543211977138389),(170,1139541012282531985),(171,4575053769298483200020),(173,8523409190731657158696),(174,572024230469443663),(175,72540862348138216845746217),(176,37782141857665005685907481),(177,37782510923149768753676313),(179,8892366591853252239505),(180,309512213530320777191709065236),(184,1085487359648276489),(186,14646962521644095184916),(200,1012721998336620022627687407632),(207,31435170624218811854815236),(208,1148513572759175208),(209,26296276646654006083641348),(210,11611185192),(211,2535529006813085086932788597293060),(212,11073388584),(213,9408911456361258533036),(214,14942245535912384790553),(215,11611185204),(216,80274080735272),(217,11074052148),(218,57181114540049),(222,4685941425711475925000),(226,18740600954530314533937159),(228,9371959368638165622871),(230,57179973558279),(231,9187564017379133022293),(232,69827377356839),(234,96218475716648),(235,127005338427432),(236,100616522227752),(238,127004801294376),(239,100617260753031),(241,959370086669647924),(242,76170849855710601470091304),(243,819750800901324841),(244,76473708635052641626783785),(245,69520023849405603923410984),(246,1116994424627699753),(247,93546427804269036253209593955560716112317604988002341),(249,633902377325937933077214322710),(250,237713202851774116047855476780),(251,792724803009544232),(254,968391031631585332),(256,959382182504931380),(257,119989651124386389173518340),(258,101716033871912),(260,1139540462862303411),(261,37480279454750158468251680),(262,828759099600830504),(263,792724804889280552),(264,828753601908244520),(266,828759099466383400),(269,97926090784100854744367129),(270,220455974060076),(272,117106310848599),(273,846777896961876020),(277,118211594543239),(278,279807698175818431620207411216),(280,544997682620735513),(281,68727664771117),(283,12819341489),(285,1837518131426869265),(287,14610384318460303433760),(288,76170517976495792168534069),(289,981902930562629780),(290,117662039375993),(291,1085485721589309585),(295,8523395679382884524164),(297,30239925592079),(299,9408924968811890942100),(300,61026586763311),(302,9408970011955728621740),(303,247727118711201797),(304,29138736037893),(306,1035949974784499872),(308,101708315557912),(309,999917878961578119),(310,172884213550892417266390405701732030316568),(311,314474553374970580061811040311),(313,14429438073),(316,1393950399820045201701611512736939174063775768),(317,5172638443557279826236934899204136),(320,171520924371698961261224644000339621781522),(322,97318524297256),(323,132503030849576),(324,20771479603945370985476444727068139544),(326,563012082338586711),(328,132503030603816),(329,2555860942180439221039072754737170),(336,12282388532),(337,12550823988),(338,12013690932),(340,4686031501553253597228),(341,37783064338996525166714933),(343,614083548195143309218628640821),(344,8486502191233452335264),(350,1013432526336352469),(352,53327991832593),(353,136903761068118),(354,8486502191235264397472),(355,103916265316404),(356,1085484071046717480),(357,846777896962129972),(358,846777896961998900),(359,828760198978109492),(360,846774597487591476),(361,846777896022474804),(363,101167352103084),(371,77380661330763826118189097),(373,9335137995806527103001),(374,123709488275508),(375,120411020501140),(377,127005875183656),(380,101717106917416),(381,101717107744820),(382,136901614297140),(383,101717107744808),(385,9445746395516713492633),(386,8486502191785355509823),(387,76473450434700800018809047),(388,1040455773166649551),(389,1153061708514386092),(391,38388006927186405009727496),(392,1116994424628510773),(393,1116994424628510761),(394,1116994422614433833),(398,123709487546488),(400,69823768085951990318964789),(401,118207768625192),(406,1040451374985887849),(407,77380587593328784234414120),(410,9335070434673411792948),(411,1148556456263385142),(412,118761551667348),(418,4686017986908496977961),(419,12685107252),(420,16980295892),(422,1017933926738911284),(423,1139508573870653492),(424,9335065899184054960180),(425,1783494176009527342),(434,1787986231234338834),(435,12819292332),(439,76473450389659853459169320),(442,309521886191328365325746274324),(445,314474553374961569013124489260),(446,15503491181),(449,38386789365533940914470918),(450,633901773564549401548370428064),(454,139104395993303),(455,136901949841460),(457,563017029201076269),(458,123709353566353),(460,1139543211977138216),(468,139104396042277),(469,224306412503116),(470,138553498247253),(471,218258896789513),(472,15089828494601804316697),(478,9187564039927040778292),(482,138553499222109),(483,5132043908648479122925895566794792),(485,77077913403059857161379880),(488,1085494516071628840),(489,4686022496006152257583),(490,33549831559837081724575750),(491,77379554490088415019925649),(492,8523409190179753369640),(493,69827377635407),(495,17114587340),(496,572025879065714767),(497,69826572378191),(499,1085487370991141009),(503,8117414167029421744180),(506,463922444504473638),(508,1085494518219399313),(510,117110270533672),(513,65289853518002667821711440),(523,2662693),(530,4686017986907825692697),(531,1080990362929733719),(533,4685981958110806728729),(544,1144046262183272535),(546,563012082338209833),(549,8117526774614708133940),(557,4612235519711314026504),(558,12685000756),(559,968391031027605556),(561,8006846298077017702452),(574,9445872477611964604468),(575,139100905914420),(576,7822266265148872368180),(579,1040450275608510599),(600,3542193743102302847003),(602,77077913330979720786182196),(605,124257967702056),(606,1022418281489924148),(607,1139529467276443700),(608,633893310382813228819342893076),(609,14429610036),(610,66498890031595289398247476),(613,9445881516150320767028),(625,1139542110049198132),(626,10000318516),(627,101167352094772),(628,33854018585804027250196524),(629,8302025742199402209332),(632,77379554463065167384600736),(634,828762946682650664),(635,15101305038),(641,117110337888308),(651,38085000704551694606196761),(654,990910129816936500),(655,21103705443539299784353635982117109780),(680,1148550408010080308),(681,139104395993140),(682,257508152820024850473084444693),(683,140754468692020),(684,100617059246132),(686,13429792697192867651637),(695,26106183779),(709,562980193548214313),(711,20770952211765379494974515999617990660),(715,8892371079507343696007),(758,103366442139700),(762,140199410892852),(777,66525017219097),(778,103366374359080),(780,77380587593326026394345497),(781,1148550411634614478),(784,828757999954894900),(785,1139511871801598004),(805,1153058408301273140),(807,1121528813467664568),(814,68725852823612),(823,1153061708514443439),(831,139102516609076),(832,9482766002593492795444),(834,8523220004907456184360),(839,117110337478708),(851,136903627317300),(852,508933148923707417),(857,17114554581),(868,1017930623573082164),(876,213856219611140),(877,136901614051380),(880,218254266122244),(881,9408924972108479905833),(882,213858904293420),(883,222652312633348),(884,7231862348606625349765),(887,1315075283132653589),(889,9408879926765887610920),(893,3252503),(894,1135039063399112893),(895,101715093651496),(899,3318043),(905,3318049),(906,3350817),(913,14905541237433698803765),(916,855784546460835975),(918,132501419229224),(919,216057927548972),(921,217707194990636),(922,216060075294796),(923,222105241501740),(924,224854020571180),(929,3350833),(930,558479892791279660),(931,87046238094972701852762121),(932,38387969849055071787474988),(941,7674732831760427630725),(945,3318085),(948,222657145061452),(949,217709342736460),(950,14757823148216879308818),(951,26643054691),(952,27381252195),(953,277330004413415394239366922256),(954,9482765964655509372982),(955,26374619235),(956,27112816739),(960,8214690355266556165292223898001429),(961,563001636575420442),(962,140204444491991),(963,3318111),(964,132506319167540),(968,3285359),(969,47832917008406),(976,18135842856281025699545094),(980,8707709969686982205492),(982,8781690634850322014233),(984,1148519072331612332),(985,215419098289421144135301373970),(987,8855121781695761948710),(988,1013430326977044532),(992,1139528367697166352),(993,544992183921860649),(999,127005942538415),(1010,490926998093725742),(1011,119861063303365),(1013,72846562344937013403631668),(1014,6051022999119355945012),(1015,1130504672546816052),(1017,1139528917520515124),(1018,117661972242536),(1019,950360687451996212),(1020,123709421158521),(1021,222854899623069623167546884102),(1023,1139543212379840724),(1024,136354543091924),(1027,738659064540209212),(1028,47832447131655),(1052,116556286443604),(1068,37782510954677715259981856),(1074,1139548160517644476),(1077,986405429000274068),(1079,31435871780660138572193801),(1080,69827377741886),(1081,959367336950964276),(1085,626468994618899092284591743001),(1086,382838957366747161),(1088,468430989786660886),(1089,5192923329040604049862136034672693),(1093,391843406298685460),(1097,959370085729984564),(1098,53327991848977),(1100,53332421566486),(1107,132506654711860),(1111,38388006891177951707627582),(1113,572025879132758024),(1114,1013428675763445896),(1115,88859811125191751070040070),(1118,141303955308668),(1121,3542202753600629358668),(1122,69825095983126),(1124,123709353566344),(1125,17114325164),(1128,10805780576),(1129,37780961243521341462839300),(1130,141295700902008),(1134,101708449775640),(1137,4058752127208035704887),(1139,66528037117969),(1145,30240126828564),(1147,1153060609002799292),(1148,3320765255823988736044),(1155,27808430148951558582378502),(1157,238718270792998917),(1158,14832804046),(1159,1013428677844279441),(1160,4686036006805437251688),(1162,69521499733009299931471897),(1163,9372026980363782176934),(1165,123709488152729),(1166,69825498669118),(1172,16980353230),(1176,65289927318523853717840006),(1177,117112150016204),(1178,463918594066292761),(1179,117108257235078),(1180,6789226069124912496727),(1183,9408830365177337749556),(1184,69827377725500),(1186,102815344263220),(1189,84122639843460),(1190,10268876934),(1191,882806693041438772),(1193,123709353820313),(1195,33854018585810625662386222),(1196,69825498636370),(1199,74961665957369359715942552),(1200,314474552969038610054706028588),(1201,34088551882790),(1203,139096341798996),(1204,20771641885502098480742676638441218072),(1205,255033179546553311831286497284),(1206,3320792278522472734724),(1207,1135039062660972740),(1208,9445881510652964102334),(1209,9372081020809457844379),(1210,1134975282261442644),(1211,68727664648261),(1213,68177841807444),(1215,32989040255012),(1216,8322211925),(1217,69825498636373),(1218,4169432591650964299855),(1220,16980336855),(1221,139103389196452),(1224,16980091054),(1225,1085498917339742412),(1226,8117490733720175542417),(1228,76171182113325093094850600),(1229,130300517498972),(1230,136904298405940),(1231,123709488275604),(1235,69827377856604),(1236,62128917299292),(1237,97868145918004),(1240,15436030057),(1241,468430989786751023),(1244,4686036006254808907861),(1245,62128917299232),(1246,572024226576769071),(1247,140204444491929),(1248,4132561614353581309996),(1250,62128917282848),(1253,117110270533684),(1254,833265998501306502),(1256,62128916865049),(1257,14295687315),(1259,30240126844950),(1261,572010484828921881),(1262,68010194893611054185111712),(1263,7859236316688711581841),(1264,4132561611055247695909),(1266,127007888285736),(1268,47834460512281),(1269,508960090381033489),(1271,32989040254996),(1274,116004181540884),(1275,8522958762590473715752),(1279,76473450434700800018743456),(1281,69827377823821),(1284,382836208453320729),(1287,544992182982221831),(1288,124259042361493),(1289,1013431976379170969),(1290,56629412569113),(1292,3173222820734921252885),(1294,846779546632224820),(1296,77077913371515410933161992),(1302,131947905228825),(1305,9445872500154771120212),(1307,8707709976289488437393),(1311,57181114900557),(1313,20771641885502098480616574748557869080),(1316,30238717452295),(1317,283758665985802284),(1319,51682885427219),(1320,633902377916805768217620832278),(1324,122060220833945),(1328,116556756164695),(1330,127005875298344),(1331,71939609671691588635885593),(1333,27808430162463454560198676),(1335,563000534983155732),(1336,8892267487368991350926),(1339,136903493099572),(1340,999912929481662609),(1344,127008761323727),(1347,76776124715054913644306484),(1348,76776124715054913040326708),(1351,936832844864536709),(1353,563017031214342189),(1355,1139533859148005463),(1365,495453140528324630),(1368,8892267488468502978696),(1370,1085487370789486725),(1371,15503769766),(1374,8523409190731657134287),(1375,118761685827731),(1377,69827377741871),(1378,1130506872912248884),(1379,8338919220998489505940),(1380,38387490413869084560539692),(1381,57181517537318),(1382,544997683157966889),(1384,572019282063188030),(1385,69827377872990),(1386,77380661380305078804144288),(1387,9445746394417134698656),(1388,28412966845735167001436185),(1390,544757998046270071656327864399),(1391,9372063008604333727829),(1392,508963937061052424),(1395,463922444504588329),(1398,15101255893),(1399,1787976884513071108),(1401,33854018585813373099032620),(1405,572025879736934494),(1406,124255820914821),(1407,3099219650765100589062),(1408,207992666979528472166138044437),(1413,999903582626250897),(1415,108310284689493),(1416,309513120224451282288920018948),(1420,855771900466569351),(1421,391843407506776071),(1422,105784551419031454325784596),(1424,8892344050210917417096),(1426,1139528365683712054),(1428,572019282063188006),(1429,53198897996225465208152199),(1430,2576145820408806596963043438116868),(1433,69827377872958),(1437,77379554494590914934702240),(1440,572019281995685929),(1441,141303419248764),(1442,9408924968811891458255),(1443,117112149426308),(1445,1139547611097374772),(1449,2039910),(1450,3136320334185749331972),(1451,508963939007627272),(1455,1787959290313760772),(1457,118761685901447),(1463,47832917008403),(1464,34088551653395),(1471,14967038078),(1472,1318928),(1473,468430992672481321),(1475,68725181653069),(1477,1067415241476603984),(1478,3837386691972967079983),(1479,1639371844329447468),(1482,22542136057878),(1484,274751466596843564),(1485,4612172457768168833068),(1486,567488191557648428),(1489,118761685901510),(1490,68725651234869),(1491,77380660763244850986803241),(1492,69827176046639),(1493,2555893131643738328004791447756841),(1494,88255421988844984502124548),(1496,4132331908230449299472),(1497,314470621930798349222781698064),(1499,468430991934496847),(1502,468430990256562217),(1504,16979533911),(1506,2662705),(1508,382828510462550021),(1510,468430992672219143),(1513,77380661425349872177651920),(1514,6567824606745649446964),(1515,132506654711848),(1517,141295700902000),(1519,1459223459510485068),(1520,572024229395554336),(1521,57181114851336),(1523,22542136057876),(1524,468427692124086289),(1527,468396903785209861),(1529,51682885427207),(1530,122604070346814),(1533,1139531663681945745),(1536,563003285439995957),(1540,9408920468511067455663),(1541,1842001386330562566),(1543,1139515171947372722),(1547,9445872500154771898583),(1551,1139540462862303419),(1552,463901000940683289),(1555,140203907670182),(1556,57181114408977),(1558,132503634845736),(1561,1824027674583752780),(1562,1783495277937418316),(1564,14967038156),(1566,16624648652234798334525444),(1567,9408965495159814340742),(1569,1837525828209016836),(1572,68726725247067),(1576,1040453574210543748),(1577,69822255308792517060386856),(1580,14499703821029274386472),(1582,1153061709118554287),(1586,139102583201876),(1587,57181114851396),(1590,2089231806845254059076751080964100),(1591,468430992672677956),(1599,1148548761024708695),(1600,896320791733747847),(1601,123709488251033),(1603,968391028141760564),(1604,1035946675981164678),(1608,8486502191785355755680),(1611,8892371098198235644000),(1612,990912328840544404),(1613,468430992404308006),(1614,455617247499303321650634432599),(1615,972895731307323527),(1619,6789226047683496312935),(1620,37936842579973),(1621,15839584420),(1623,309511305987302251089151295506),(1624,15839584452),(1625,68723436593172),(1628,69826370822199),(1629,4132561616001506328620),(1637,508963937061117969),(1642,52232909922324),(1645,1085494518957334568),(1647,549493036112338997),(1648,9335137999664616996916),(1649,57180308963333),(1652,8302034751048126169233),(1654,1085494518957334694),(1656,9445881521099398504670),(1660,7969714099905478066244),(1661,62129319837764),(1663,544996034964021289),(1664,139103388934184),(1665,1013423728363954336),(1669,84122438541352),(1671,118761685926095),(1675,7896161326732369788982),(1678,1013428677710028948),(1682,136905372737751),(1683,139104396001444),(1689,118761551241352),(1690,999917328870793351),(1692,139102651064473),(1693,1153060607593439420),(1694,138003609223383),(1695,572025879736934462),(1696,1013428127484280985),(1699,8302025743848535875744),(1701,1013428677710069908),(1704,1135039063399170237),(1705,4685941425712012869679),(1706,122060489294039),(1707,76473708756679523212951740),(1714,571987392802971689),(1715,14698610903),(1724,140203907670151),(1725,1040435979876753543),(1727,562979093835259945),(1729,1139548160517439581),(1732,10773137257317103992836),(1740,5839167510),(1743,38386715538020300621275180),(1745,1139548159443656878),(1750,563017031214760013),(1752,1139540462862188716),(1756,131956831363177),(1757,30830818381368988665061396),(1758,1040455223477985427),(1760,2535603286540910613948541442342918),(1761,563017029805056045),(1762,36876001039406278252265522),(1766,1764713253186827332293595865694212),(1767,563000534513369133),(1778,6308945971),(1783,140204444491960),(1784,572025879535558743),(1785,29017724939481407440912404),(1790,468425493705162760),(1797,1130524467044843668),(1798,31435650406220457189179468),(1799,16980090932),(1801,38386900045998382567800838),(1802,110621398517234025747955790),(1804,88859885128365020432220200),(1813,572025878461775924),(1814,62129386627089),(1815,3837386660635610390535),(1821,508963937866588197),(1822,391843406902665236),(1823,57181517373487),(1825,5838675987),(1827,33539064520742),(1828,1040455772629491847),(1830,572019281996030039),(1833,4649011904371877331020),(1837,57181114343432),(1844,77380660763244850986803225),(1845,563012082338611285),(1846,999899734268543136),(1855,123709689569425),(1858,1022438075987951764),(1862,139104060399804),(1874,122060287959187),(1879,67103352950413652806238343),(1880,3542193746401240399948),(1883,4686022496006420889679),(1893,168797335660604134706836356310732061687814),(1894,391847256133115929),(1895,572025878663061566),(1897,130857387704455),(1899,1040453574143393927),(1901,1153061708313116851),(1906,3320765255822310834192),(1907,4464575966839121977352),(1910,549493036447866899),(1912,617055278336606225),(1915,9445746397715535364256),(1916,47832917008409),(1920,8523571287),(1926,55617339782618253926080599),(1927,468400752277356569),(1931,69827377856572),(1932,140754468642868),(1935,495453140528382039),(1940,2089231806845364757556692634509333),(1942,132503634845841),(1945,68723436593188),(1947,572024229798355023),(1948,3099363781346339233798),(1949,4132561606655657492524),(1951,382819713698390024),(1952,468427692728123400),(1954,562996686625349657),(1956,4685981958660092977200),(1957,468418346275381273),(1961,68726725271643),(1963,68726724976693),(1972,9371945888629166178446),(1976,4612235519711716900941),(1990,414377900196921350),(1991,468430991934283783),(1992,468430992672546863),(1994,13221568616),(1995,563017030140862524),(2002,468412297619251205),(2003,495453140528062471),(2009,1148550411634614455),(2011,68725584339004),(2014,50583239565331),(2024,1819484489450373164),(2027,468400752277233669),(2032,69825297080375),(2034,69825297096763),(2035,140203907670214),(2037,67103352950413652873314438),(2041,16980353120),(2042,999912930085945504),(2048,563000536124137532),(2051,68727060734029),(2054,123709353918617),(2058,140204511453359),(2059,572025878663061551),(2060,689131017068421252),(2065,3837283092687386517525),(2066,108310015844377),(2067,139104396042404),(2084,4648854256392002174998),(2091,1153061707440685272),(2092,986405427121127564),(2096,1824004580007124998),(2100,468427692124217361),(2102,4686035995257410584622),(2107,3579082729299831832631),(2111,66525822525465),(2112,68726725238871),(2118,8255102998),(2125,122058073014417),(2130,1769943792292634630),(2134,1035951067718557792),(2142,68725986926624),(2143,139104932864213),(2145,132506655056079),(2152,132506654974148),(2155,21442624430087),(2157,544961945942655001),(2158,1459212464192790532),(2159,123709756735703),(2162,122609976647877),(2165,29140346839060),(2166,123314270987379752888311884),(2167,1121528813467402393),(2171,1040450275608535175),(2174,4685756755037546512428),(2176,563012081197359145),(2179,1085494518420775118),(2181,8523382169133892935827),(2183,218254735982601),(2184,1148550411634524366),(2187,563017030140936269),(2188,9335178533711067709628),(2190,69825498677327),(2192,31435650406223755925422156),(2194,27203708975708465048772612),(2195,1459223459509895172),(2198,990910129816895621),(2202,1297059234885861385),(2204,14228693133),(2212,571990141984759834),(2214,28412966872745217947246596),(2216,15503646772),(2219,2576143351783574328584661903982636),(2220,38387232159432809629687833),(2223,1139542655241158743),(2226,309510702520629220342969499668),(2228,9371959417022582866041),(2229,855785096552194183),(2230,490925348289355796),(2231,572025875709927444),(2232,1139533865389334624),(2233,38388006882153158119112748)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2613086 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d2008ced7001d 0x2bcc599404d9aca 0xe7203aca4b10e2 0x2064bb817d0816) (w 0x302c5d2879f0ab9 0x20e71e880902c2 0xad415981bb1b81 0x2ea428990db03f6)) (q (w 0x18c00c85ad1586 0x1e72068c6530192 0x3d5c2ae83c10f02 0x20c03181a700ea) (w 0x16b418780d1019e 0x2cca068c0630032 0x2b2447c80d79c7e 0xf847808a0322de))) (q (q (w 0x39600c8cb30b42 0x1dac06783af0229 0xf847808a0301ca 0xe7a072c0190b42) (w 0x23cc4698ca9002a 0x1f4a08ac653137a 0x25a40f7400d801a 0xf8c2c588f31966)) (q (w 0x371208bc0191aca 0x2cb421b8107118a 0x3c5c4bf85b10332 0x290a08dc653052e) (w 0x45c08d8019056a 0x5e464b411787c6 0x23cc0c9805f0246 0x258c72387488237)))) (q (q (q (w 0x1efc148820d036e 0x23cc11781930236 0x396c412411b93de 0x51c1d9413380be) (w 0x20b41fc8b811312 0x31c09987bf1046 0x190c41383110236 0x210208dc019001a)) (q (w 0x4ce00c8849002e 0x6441980171061 0x5c81388448283 0x4cc0068c970032) (w 0x46c0a08a090326 0x2bb4411411b901e 0x23ca0a3c11b0267 0x20ea0a7c82d0752))) (q (q (w 0x209c0a780d3071a 0x46c0068823028e 0x20443ff8882828f 0x207440b877502a6) (w 0x46c29e81471026 0x210208dc00d0bfe 0x208a0a3c857007e 0x58600c814f84e6)) (q (w 0x2f5c1e8411b8236 0x46c006818f904e 0x89402191068237 0x15c45eb8cdb121a) (w 0x6664138043a186 0x213a0d3c823001a 0xbac42241bb85d6 0x69c0a081bb002e))))) (q (q (q (q (w 0x69e00688270032 0x56a0ddc1531045 0x79440e415b891a 0x6ec0ad884483a7) (w 0x1b2c3ff832e82b7 0x26f418b87448377 0x11541648629044a 0x2824654819b067a)) (q (w 0x74c069803910fa 0x6ec41d857119b6 0x6441381a702b6 0x33c208dc11b001a) (w 0xfc32f86bd0162 0xfc42240b1905e 0x51c00c80b110c6 0x334006811b0032))) (q (q (w 0x409465840b18032 0x2c400680cd8b72 0x2c641688270032 0x38542ef850912c1) (w 0x46e32990bd17c2 0x1e8c3d290a502e9 0x26f405c811b1492 0xf6c70a411b8ca6)) (q (w 0x69e021882282b7 0x135c8b7911d06e9 0x209c0d3814101a6 0x3441286530bfe) (w 0x13408d41418162 0x642d68063061e 0x2c400685ff101e 0x7ea026c8250282)))) (q (q (q (w 0x46e3298ba903a2 0x1d45d28c010131 0x16b4031811b061e 0x64c1be41a78032) (w 0xc3c03a8f331eae 0x642d680630236 0x69e2ff81a71092 0x13400680b105aa)) (q (w 0x3b5c04d404d8282 0x89404e842d027a 0x336c164817d08aa 0x15c419e825f1952) (w 0x34c43e80392186 0x1c340c185251042 0x2e429e8aed18b2 0x1344138653137a))) (q (q (w 0x203c411800d0162 0x16f419e80328073 0x34c1e882c9034a 0x208c4138aed1042) (w 0xce01c804d001a 0x242c41080d300ad 0x3d1403a4039852e 0x17fc57680391022)) (q (w 0x34411811b061e 0x642d6804d0162 0x18ca01cc03300c6 0x15743cb856f016e) (w 0x1d414c8cb3174a 0x18c08d830f0ca6 0x342ff80190b5a 0xe416a80330162)))))) (q (q (q (q (q (w 0x1c4c02880808067 0x1b9c86b851303ea 0x23144eb84790e46 0x41476680cf0192) (w 0x194c4ed8dbb0172 0xe601980b1101e 0x1368b78cb300e9 0xe6006818f0071)) (q (w 0x15e2ff8083034d 0x46c00180d10099 0x6404185ad00c6 0x2c401c80570a7a) (w 0xce00685ff0066 0x214201cc019029e 0x1eb2026c83f007e 0x203a02bc5e50ae2))) (q (q (w 0x209c2f280570796 0x20bc01c846f001a 0x1d6c51040578066 0x15c40078a810126) (w 0x1efc6bd89d32222 0x343218371062a 0x5e400c80370b5a 0x2094031816302ee)) (q (w 0x11bc413882f101e 0x17fc01980390106 0x1d600680b100ae 0x20642b80cb102d) (w 0x2044178fb3101d 0x342ff808300ea 0xe402b80330162 0x64c616802c8067)))) (q (q (q (w 0xae447983171c8e 0x187a016c29702ae 0xfec1488bfb0bde 0xddc5f483a30f7e) (w 0xb4063846b01aa 0x262427f85b902e2 0x5c21d882d0622 0x354c16a800d0c86)) (q (w 0x6401982970b42 0x1efa016c8251046 0x203c00b8c2906de 0x16840068823105a) (w 0x209401680190066 0x14f47f98618805b 0xe40a988208073 0xb44118b43105a))) (q (q (w 0xb600c814f001a 0x3ca2015c33f0055 0x9844694039852e 0x16846a980b90072) (w 0x269a02bc019052e 0xe8c20385451e76 0x15c5af81191952 0x354c399803902ea)) (q (w 0xac05c82970b42 0x32a41cf402b8032 0x15c0ba8b5f0232 0x16846a98cb30e66) (w 0x15e00c80b9052e 0x45241e085db0961 0xcfc7ab8ba51972 0xe602b80d30072))))) (q (q (q (q (w 0x1cdc525806d10e1 0x25dc81140578b42 0x35a036c407217a 0x1d600c85a10bba) (w 0x2065d284d10555 0x13443b5896d06c9 0x33c0698f371b86 0x1684329806d0192)) (q (w 0x1d404080570032 0x1684329806d1e6e 0xac01c40578032 0x168414b8d530172) (w 0x3ec0a4402b8032 0x5c16087bf0522 0xac40788230afe 0x2c7201cc0190bfe))) (q (q (w 0x2ccc43887870bb6 0xae2036ca4b0e6e 0xb247c8833d0c5e 0x9242ee8e6d1666) (w 0x2bb4410818300da 0x203c41185a10a4a 0x45bc65985ff0056 0xe601c88250032)) (q (w 0x15c410899f1049 0xac01c80c701a6 0xcc00685ff1046 0x16d4624402b805a) (w 0xe8c203854502d2 0x32a402c879f18ce 0x1684636873904be 0x23cc11782971966)))) (q (q (q (w 0x53a016c01913de 0x2aa015c0190056 0x2a5c42740398b42 0x1d64bd801880db) (w 0x642d0800301ca 0x20e592881c8103 0x1b9c317871f1b11 0x48c081805910de)) (q (w 0x390c2d0888b023a 0x3194416409b8032 0x38fc01640ab8032 0x6472185a11d9a) (w 0xae42a08de4805b 0x379415d40b194de 0xe7c1d0801f0a86 0x2de00c85a100b2))) (q (q (w 0x1b643b18051224d 0xf52028c7170e3e 0x160c2c384770076 0x67415d862f0c62) (w 0xd0401dc0190b42 0xb405880b700a2 0xc2ff80751966 0x26c00c8e430b42)) (q (w 0x984117896a805b 0x390c08288f313de 0xf542c340759966 0xaec1a0862f0b06) (w 0x1641cf801f057e 0x6465985a10002 0xd048b6807880b3 0x1d402c80510076))))))) (q (q (q (q (q (q (w 0x390c2d080031966 0x32c041403b8032 0xb403685170392 0x642d0846f0076) (w 0x2d4149402d8102 0x2aac316843507ba 0x390c2d0847908ee 0x33c052803b8032)) (q (w 0xc2ff8081005a 0x3401580190b42 0x3f9415c402b8066 0x283c5e68bb10c5e) (w 0x1e82016c0190b42 0x3c3a016c02d017a 0x45ca028c19521d6 0x41fc2a1802d1966))) (q (q (w 0x14408f8be70582 0x168403181bd22b2 0x18bc5e6402d8032 0x7ea02cc7a10572) (w 0x1c542c0817d0142 0x437425987650c66 0x3f944858df31186 0x1d142ed8299063e)) (q (w 0x1640168be70552 0x18c08f8051037a 0x184c83f83b70b42 0x3cec7a940758032) (w 0x1e1c2ed8515074e 0x1cdc52586a10d3e 0x16403a833f0ca6 0x47c8ac81bd005a)))) (q (q (q (w 0x642d0805100c6 0x1062928040805b 0x642ff802d029d 0xb60158033001a) (w 0x283c10d8bc50505 0x82c088839f0822 0x2e5401c8f410532 0x16848ac8063037a)) (q (w 0x18ca01cc019068a 0xa0c50740598eda 0x1d743b286d90e86 0x15c01c8179224e) (w 0x6f406480cf01a6 0x642d0915900c6 0x642d0819e8073 0x15e06780d300c6))) (q (q (w 0x31c4ba80871049 0xe62ff803901a6 0x2e942ae81370f39 0x34c2ff80570072) (w 0x168403181bd019e 0x302c62140398032 0x34c01c81951c5e 0x642d08063019e)) (q (w 0x91c0b382428073 0x6401c814e80af 0xac019800d005a 0x2d0c77b8820805b) (w 0x3941d8806d02ee 0xc780850d0756 0xedc56c850507f6 0x168483f8bb7142a))))) (q (q (q (q (w 0xcdc04640398032 0x2084260804709de 0x17fc0368bdb0392 0x1c5413a819080db) (w 0x1e7c7878cb31e76 0x1b48408b8f13c2 0xedc00c80030bfe 0x2f9c2a18e5300a2)) (q (w 0xedc56c8505126a 0x168483f8bb7142a 0xec07f80190072 0xac01680030072) (w 0x17fc00c80330b42 0x8bc479400d801a 0x343e9402b93de 0x11c40ad839c801b))) (q (q (w 0x32a400a8633116e 0x1ccc6e6876f0002 0x1e8c14b88f31966 0x26f462c8725000a) (w 0x2c0417040018ca6 0x1614b83591e66 0x280c1f0837b12c1 0x5600c85a11e02)) (q (w 0x2c442c183dd08e5 0x4940cd86270c52 0xac4bf81071b9e 0x642d082971f1e) (w 0x40041cd402b8682 0x2562016c40709b2 0x492019c6530726 0xae14b802b211a)))) (q (q (q (w 0x642d680991749 0x2f8c38691348073 0xe442c84e90e5e 0xc80b850d1be2) (w 0x1b8a01dc0190b5a 0x444420c89710182 0xe439b40518d8a 0x642d68003202e)) (q (w 0x1840de88f88073 0x16b450187730556 0x280c3b480390032 0x16b40018f0107c2) (w 0x420487640398032 0x640018f3b17be 0xe82036c7390eca 0x101c26c839b0e8e))) (q (q (w 0x16b439b871300da 0x70c64d406d8032 0x3ccc26c912115fe 0x16b40018cb3174a) (w 0x1843b940758032 0x280c01c830f0066 0x16b40018f0107c2 0x1bbc4f740398032)) (q (w 0xfc42e407992fe 0x34d400740819086 0x10ec3f3912d21ca 0x208c04489668107) (w 0x166c03b4087a2e2 0x10cc05d40778032 0x35fc3158a92811b 0x5ec20291568133)))))) (q (q (q (q (q (w 0x15242a38ad30f06 0x1b9438587371866 0x2c609d8fea8137 0xc8205acbd319e1) (w 0x4aa05bc00d031a 0x12540c38dbd1a16 0x27c12740bb801a 0x305c181409f93ca)) (q (w 0x306641800c817b 0x32600682ff01b9 0x2d2065c3d90019 0x2ea05ac4190a4e) (w 0x1f3c48b40bb818e 0x1bca067c2ff14ca 0xd4c03c40d185fe 0x337c2b7876f0e2e))) (q (q (w 0x26f405c80c1085a 0x1e6065880f0ca6 0xecc1bb89f51579 0x23cc0c9898b0af2) (w 0x2ec2b8800d092a 0x203c2b8882d017e 0x27c03c88210196 0x1e64138823001a)) (q (w 0x1e40a380cb016d 0x1e641280191046 0x3204fc2f30019 0x3205bc80f0262) (w 0x15c406740bb81da 0x3061bb8ae0817f 0x32e095802f1a15 0x2e40c38001018e)))) (q (q (q (w 0x17fc04f880f105a 0x209424d8019008e 0x2092000c00d00f2 0x3043df409f816e) (w 0x4ac157896f0092 0x169c08a80c71a3a 0x20a40c385710c86 0x434a80bf013e)) (q (w 0x1e402388250936 0x11c416800d0032 0x186a000c0790032 0x2fa04fc6c5016a) (w 0x27c41740b581a2 0x34070812c816f 0x3060c3800c817f 0xabc0958ef10f7d))) (q (q (w 0x642d3800d0c86 0x2ec68e896f06ee 0x2d424d85711052 0x4060800d016e) (w 0x1e4412846f008e 0x209404488210032 0x6413801900f2 0x24dc17f8685025d)) (q (w 0x3205ac49121ee 0x232c13d40b787fa 0x3f9c8888bd707da 0x6411081608183) (w 0x9e406c823e819f 0x3408985a7081e 0x4532069c0190002 0xadc00d800d0226))))) (q (q (q (q (w 0x4a00dc2970572 0x6400080d30b4e 0x11bc29e80c081a7 0x20bc0008019008e) (w 0x58406780d31052 0x1f2060c57f088e 0x344407407d8d66 0x11bc00680c1105e)) (q (w 0xe72060c019029e 0x21640bd841100aa 0x1cdc389800d0226 0x14347f080b9202e) (w 0xd4c10180cf9952 0x111c41690170036 0x42868bf3008e 0x3462bf80c10032))) (q (q (w 0x3042868c53101d 0x34446e857f0002 0x396a060c00d0226 0x4ac19687bf0092) (w 0x5fc6878d67055e 0x124421d8487126e 0x4321800d1046 0x6416a80c10afe)) (q (w 0x208c05a880e81a3 0x2d600680c101a2 0x30601b8a61105d 0x15fc00088230032) (w 0xd2441640d1816a 0x400b80d081a7 0x2d600c80b50afe 0x209a068c037105d)))) (q (q (q (w 0x2e341a940d5816a 0x25dc824862715de 0x38341cd8055005a 0x1f43df84111cb6) (w 0x44c015882f052e 0x1f622380d5001a 0x4c01881a303e5 0x190c03e88290dae)) (q (w 0x44c015882f0a7a 0x6402380d5001a 0xb489040138a0a 0x111c009833f174a) (w 0x1b9c6548c6e8027 0xcfc88b873711f2 0x18a43168435038e 0x11cc64d8a4f0036))) (q (q (w 0x26c47c7802b0026 0x35405a800d0226 0x11c41684470032 0x38fc12d40138032) (w 0x71c12989b304b2 0x32a467c401b852e 0x2e7439b8b6f0dce 0x3e540544031801a)) (q (w 0x6c0c380310256 0x26c405d8f8f0056 0x64006849b0226 0x11c4168001016a) (w 0x208c00988250032 0x4c05b880e8027 0x203c05c837a8027 0x6e00c8df1104e)))))))) (q (q (q (q (q (q (q (w 0x52009c013016a 0x34089880f0056 0x126c07680ca8057 0x20940068031830e) (w 0x64023882d0026 0x20f2009c823016e 0xac000407d95be 0x190c003807d0036)) (q (w 0x600c80b50026 0x6e00c8bc11059 0x190c03e40018002 0x6405a8013000e) (w 0x32744c18834800f 0xbfc0098019016a 0xae003800d0002 0x190c01588011049))) (q (q (w 0x3c32015c0130032 0x417f807d8b42 0x2d40478007001a 0x27fa054c0190056) (w 0x1cac70c850509f2 0xfec20584010ed2 0x12403983a10f82 0x45c40c38f0105aa)) (q (w 0x1684653915f0152 0x417f80b5011e 0x20b400c8007001a 0xe12009c0130056) (w 0x24e2039c6cb09f2 0x253403981d90a0a 0x1b2c51980130252 0x16840c38ca722be)))) (q (q (q (w 0x1c006800105fe 0x45c44c080b5011e 0x64015882d0152 0x141420140019046) (w 0x342c03584110162 0x5fc157812b0f7e 0x124400c86430176 0x1e000843b001a)) (q (w 0x3424880bb1a95 0x400388250876 0x6400b8000800f 0x17445c54013800e) (w 0xfec4148d3d0d22 0x133419e8563060e 0xd5c50c808513de 0x12540c385251922))) (q (q (w 0x20844078825105a 0x1c05a800d0226 0x4237801300f2 0x42378019029e) (w 0x28642ed8df28057 0xd5c5018b3310e2 0x12540c685251922 0x34410880f104a)) (q (w 0x11bc0098079000e 0x53c05a80010056 0x1e00c800108de 0x1c05a89b10031) (w 0x29c0b28a58800f 0x2d400b8491017e 0x3400382ff0032 0x125441240138002))))) (q (q (q (q (w 0x34003817f0192 0x34ca000c0010026 0x1e0068c89193e 0x343c00390f71261) (w 0x64062800d0876 0x12440624007904a 0x209400c8007001a 0xecc20f86ce800f)) (q (w 0x190c4ee85650ac6 0x246c24a8019007e 0x252a009c525001a 0x22d4096802104d6) (w 0x2bf200bc4950a4a 0x4ac757800f0046 0x14f446884950a4a 0x368c00940218c76))) (q (q (w 0x114c62884cd0562 0x10b401080c701d2 0x3a9450988210c6e 0x437c00b81ed15da) (w 0x14f432188d10a4a 0x40068007092a 0x400c85ad0032 0x4e1c58ba2800f)) (q (w 0x5e22380070155 0x1ecc4bf8ecb11e5 0x2c6c2868fe1149e 0x359414b800d0226) (w 0x1c41140218002 0x293c067858e8047 0x44c6b280230a1a 0x5c0008447001a)))) (q (q (q (w 0x1b8c29c8ff48057 0x20a400091071fce 0x2eac413882f0d66 0xac011800d02fe) (w 0xa2400c80170002 0x4011800d0226 0xae4078447002e 0x7b401589531049)) (q (w 0x640008643001a 0x44c0028cb28057 0xb7423c4005801a 0x1ccc65786e117de) (w 0x3b3c2868005149e 0xa5c58d858b1aca 0x8ec5d840738002 0x16c7eb88b30746))) (q (q (w 0x32bc2c784351952 0x1ce43b78eed0c66 0x359414b80050e66 0x42c580150ca6) (w 0xea002c00d0226 0x3408980390066 0x35fc03640158002 0xfd412a80750c62)) (q (w 0x445c77280908067 0x194c80b850d02ba 0xa3404c800d0226 0x261439a40398002) (w 0x13640bd870d0216 0x3408989a91376 0xee146840f0002 0x1b6015800701a5)))))) (q (q (q (q (q (w 0x1c1c09a8a3f0135 0x30046b28fbd0e6e 0x44c418884709ae 0x2094036858b006e) (w 0x1c0158d17001a 0x20f203ac0190002 0x1b403a800300e6 0xac68b8037104a)) (q (w 0x20b203ac019000e 0x6403a853d010e 0xc0024079800e 0xdc8b48d170046) (w 0xac003807500f2 0x9b466f40058032 0x269c03b87710b62 0x135c60087370e72))) (q (q (w 0x3594036858b0ca6 0x40898831108e 0x20940028d17006e 0x64003802b001a) (w 0x20f4039802080db 0x4412806d159a 0x1c0158d17006e 0x45a010c0050032)) (q (w 0x2b3400d826f0ba2 0x1401091690046 0x44c01580371a2e 0x1c00c8001001a) (w 0x24cc20c8d46800b 0x3b40c68d1d08ce 0x89200dc49b09e6 0x10745388367006a)))) (q (q (q (w 0x277c1d940218126 0x2c64007402b90d6 0x416403f807b06ce 0x2b1a01ac9d3027e) (w 0x14ec3f3909b1d0a 0x1ce17787e680db 0xd601a890d00d9 0x24c5588a8f2031)) (q (w 0x274c01a841d0042 0x340c580ed000e 0xfc453881aa8043 0x3f9c20e81e107da) (w 0xd62f29111184e 0x3c31f87291191 0x126c1c3802f08ce 0x13cc006900d01da))) (q (q (w 0x5600a8022805f 0x20943df81b50001 0x5600a882e80db 0x11e423980331e3d) (w 0x8c000800d0226 0x5401a88268067 0x340c58005000e 0x3200ac8290066)) (q (w 0x141441480210096 0x1400b806d002a 0x38b43df4015904a 0x1f9c70540218002) (w 0xdc453c86b5121a 0x6432182410dae 0x20bc006818b01da 0x5c01c803b0a0a))))) (q (q (q (q (w 0x542ff8021013a 0x20940238003000a 0x158a001c0190046 0x2d1420c882f17ea) (w 0x126c017807306ae 0x13cc80680ed031a 0xc002800d105a 0x1600c8023008e)) (q (w 0xe5441488e70f7d 0xc00c8001000a 0x1c00c87f5001a 0x600080190b5a) (w 0x343a001cd391059 0x3a002c43b0922 0x1e243838b157e 0x2192006c0030489))) (q (q (w 0x29da00ac0011c1e 0x14f454340178002 0x209472688bc8033 0x42fc3258b531052) (w 0x208c415849d0146 0x44168003001a 0x36000834c8007 0x454402b4021844a)) (q (w 0x2d1c02740238002 0xbe0008d7913ca 0x2f9c090801d0149 0x17d2019c063142a) (w 0x18d400a40359356 0x40d485b91a4e 0xe600187d2802b 0x2a2200cc6430031)))) (q (q (q (w 0xee000803f0c86 0x6200ac82d002a 0x7da00cc03f0002 0x414381d500d2) (w 0x11c00a88228097 0xb540224015905a 0x20c3f940458002 0x224c4c484ff01f2)) (q (w 0x439400840478002 0x3a008c43b070e 0x43942458c810986 0xa841b3843b070e) (w 0x13e1a787f30002 0x1efc00080f90045 0x16b440780239852 0x5401c8003008a))) (q (q (w 0x564168019105a 0x20b400a81531049 0x5401d882c802b 0xb540f44015848a) (w 0x4005864c8033 0x40d480468077 0x44168e0f105a 0x20b40018018808b)) (q (w 0x13a001c001008a 0x206c150882d01f2 0xe00080150006 0x10ec001848f097d) (w 0x20aa001c001105a 0x1aec78c4015802a 0x54005867e8033 0x2d2a022c001105a))))))) (q (q (q (q (q (q (w 0xbf433f40478002 0x1a540048440809f 0x24d4027881480af 0x11402380571092) (w 0xc41180390012 0x44168015217e 0xc00c882e8007 0xe0008015105a)) (q (w 0x56000800b0c91 0x14741d984b91aa9 0x7f400080050922 0x1f4c00cc001000b) (w 0x439640399046 0x1140a88426808b 0x3cc37f82d3067a 0x1f4c00081a90006))) (q (q (w 0xc43e940398072 0x2ef201cc039104a 0x3244413804786ae 0x1efc61c818518a2) (w 0x7f4643837720d2 0x208c2d6849108be 0x13e00080391056 0x3c88580070fcd)) (q (w 0x117c248843b090e 0x3242003c001190e 0xaf44138187008e 0x16b424880070f72) (w 0x13c4158823104a 0x255a003c0010072 0x134456e88f9088a 0xd6c88b906d099a)))) (q (q (q (w 0x3b3c5698ae706b2 0x194c286882b0b5a 0x11e00080f30006 0x15a4716841b0f7d) (w 0x14a400d86cf1052 0xecc41585ad030e 0x209424d87b91a3a 0x19b40798007008e)) (q (w 0x401c86950006 0x1bf42bc40078fa6 0x6a4001866d1956 0x2434225401b8002) (w 0x1acc01cd0150fce 0x1fbc3fb885d0342 0x1bfc07981a9008a 0x1544b640478002))) (q (q (w 0x33ec032802d0742 0xa34413840f130a 0x208c2238db9008e 0x640188825067a) (w 0xb4c00180450036 0x1bfc07981a9097a 0xe431040198002 0x3cc3f787f70d66)) (q (w 0x1bfc00c88610002 0x6600080070352 0x3172018ce7f19d1 0x243422e8e0b0be6) (w 0x4359802b0fce 0xb43f286748057 0x17843d1873509b2 0x2ef45c18e3f0c4e))))) (q (q (q (q (w 0x2b9c2c4850b0a0e 0xb600085ad0382 0xcf4100857305a1 0x187c2d786770cea) (w 0x31fc25a865104ba 0x17941f683e5187e 0x44447f38d790dc6 0x20bc0168827114e)) (q (w 0x11bc07982d50bfe 0xb60008003029e 0x14e42668c09127d 0x62c0bd802b0a9a) (w 0x43df853d01e6 0x38b414688270216 0x20bc4148ba7081e 0x14f42d6802d0dae))) (q (q (w 0x53c001866d088e 0xd2015c0070032 0x3c4262863f1c92 0x34741d984f309d6) (w 0x15c43dc80f30936 0x1b14173402d8002 0x11bc417852700a2 0x3cc24d8d1d0766)) (q (w 0xd600085ad0f72 0x15b44b78f950255 0xe62d681871706 0x149c71680310f8d) (w 0xc62d6885710a6 0x61c59d83d70f99 0x19b442e86cf1c5a 0x126c68e87b90006)))) (q (q (q (w 0x2092023c00101e6 0xe40188047005a 0x126c68e83b30cda 0xc2d687b901e6) (w 0x53c0158825006a 0x20ac00080070032 0xdcc58540078fa6 0x14ac07c84f3127e)) (q (w 0x3f4200cc0010312 0xae17282e10372 0x6c25d88930021 0xe1c03786e88023) (w 0x3dc112804b001e 0x3e426189450302 0x1efc016c0010352 0x19b43688c290d2a))) (q (q (w 0xc634a80070006 0xd615280e7059d 0x20942bf80311051 0x208c41481991046) (w 0x20a402189b08063 0xb2018c0311046 0xfc001866d0da2 0x1f3401880810086)) (q (w 0x134003803f1852 0x3ce4160402d8062 0xe60008be9112a 0x211a016c02d1045) (w 0x16840a38043005e 0xb60188081005a 0x7341ac80390459 0x103c1e98d3f0ba2)))))) (q (q (q (q (q (w 0x42018c6530b4e 0x111c01888270ae2 0x42ff80030352 0x1c0168823104a) (w 0x276c4124011829e 0x238c71f8280805b 0x209c721879308f2 0x20bc414802f1362)) (q (w 0x4401681051132 0x145c4244031800e 0x2144425802f215a 0x44003802d0062) (w 0x15c42f88a50805b 0x20bc73483df104e 0xbbc19c83b313b6 0xc33686d701f2))) (q (q (w 0x1c08984a7020a 0x442d3800108de 0x46412802d0bfe 0x400882ed1045) (w 0x30b42cb8224805b 0xbc15181e2805f 0x3c5c19e8893001e 0x2f5c77c85af06ae)) (q (w 0x10944138cab13ca 0xbe00081a90006 0x1b144d88e69104d 0x20a4017882f013e) (w 0xb60088007005a 0x174c0fa8eb10465 0x238c8468dad086a 0x169c23c879308ee)))) (q (q (q (w 0x83c0d887be805f 0x1b24665823903ba 0xf3444983770b9a 0x15c4655801b0976) (w 0x17fc0d480030cda 0xbc413401b8002 0x4142d3801b088e 0x4429e802d0266)) (q (w 0xd2008c0070006 0x44415401b8002 0x21442f28a668023 0x1ddc02c402d8002) (w 0x21c42ef87a30f22 0x51c32988b31666 0xb7416d81c10372 0x2f9c09080b30aaa))) (q (q (w 0xbe00080630b5a 0x3b9c0de82291765 0x18c2d681c11842 0x5e401ac8270063) (w 0xe62238003005e 0x25dc5d6841706fd 0xc40508f4b003e 0x16b40e08c211dce)) (q (w 0x7e000865300c6 0x209400f82ed1081 0x111c001802f0072 0x3262018c14f0002) (w 0x441c81280f9121a 0xe641180012186 0xc201fcaed1049 0x7c01740318072))))) (q (q (q (q (w 0xbe0188828803f 0x208c0178029007d 0x37f2014c0070022 0xd6c8368eb112ee) (w 0xc32984471df2 0x25dc7a5402f8002 0x269c11989c10776 0xba018c5ad0ca6)) (q (w 0x16b403188b313b6 0x440018105118a 0x1eb2017c0070052 0x15c419c82ef1326) (w 0x14f425388271052 0x31c49a846f0226 0x1c01480111c7a 0xb4028882e8073))) (q (q (w 0x24d4413882908de 0x1c01480110072 0x16c45cd402d805e 0x11b413b896d099a) (w 0x440406d8377003a 0x22642078b57094e 0x11bc08984470a7a 0x24d403185a9020a)) (q (w 0x471e80c70462 0x44014802d104a 0x1efa003c003000e 0xbc003882f0032) (w 0x4401685a91c5a 0x143e840079056 0x272a002c0011046 0x1c00287d30002)))) (q (q (q (w 0x1e003880e800b 0x417d807d104d 0x443d8882e8023 0x454443982fb035e) (w 0x20943e980010542 0x254a002c005000e 0x143e9800105f6 0x14240184005800e)) (q (w 0x16b403188b31c56 0x8dc8b540118002 0x76417c820d0422 0x3e427a40198002) (w 0x209200ec00105f2 0x441182ed0046 0x2092011c005000e 0x208c41482ed13a2))) (q (q (w 0x1c00e80230002 0x32ec78b4023800a 0x10b423940299282 0x41fc1bb854308d2) (w 0x3e44138033142a 0x129c0009151088e 0x8c23781130a7a 0xb60028007003a)) (q (w 0x39b40b9826705ed 0x10b4239850506ce 0x13cc0bb837708d6 0x209c4128033142a) (w 0x454422380f91356 0x8c01680010542 0x16b40028007003a 0x164158007003a))))))))) (q (q (q (q (q (q (q (w 0xec0024007824e 0xe046a88576803b 0xc336894f097a 0x208a001c0f90002) (w 0xa1c01e4007800e 0x118c000845d068e 0x6a400d800f003a 0x4002800b0d1e)) (q (w 0x1400b87d28037 0x6c49a8826802f 0x1c00b80050012 0x7400184628037) (w 0x6c00281a90016 0x24d400b40038002 0x244138003000e 0x140a001c80f000a))) (q (q (w 0x4001800505fa 0x46c187a88007 0x349c31a8e0f000b 0x1fb44d340078b72) (w 0x7aa00dc807002f 0x89200ec00f00e2 0x11f40ea847f143a 0x403582150422)) (q (w 0x8440eb847e8047 0x3c00e807101de 0x8e00080df0046 0x25a00dc0010035) (w 0xb628489c1170e 0x2fec4ca83e71561 0x470780eb030a 0xb1c60f8224805f)))) (q (q (q (w 0x338481388a70bd2 0x42dc80030ffe 0x34ec18483b28067 0x155c70780eb132a) (w 0x3e5a01cc0010ae2 0x1143e94017802e 0x269c119802c807f 0xf142d689b9223a)) (q (w 0x20b4329853d1042 0xbc3df402d8006 0x7040fc804900c2 0xb440198193104e) (w 0x8240758e8d0d02 0x133470788f70d22 0x43a017c0010b72 0xd5c1bb817f20d2))) (q (q (w 0xb7c2bd89290a02 0xa5431e82090382 0x16e465582d1104e 0x10e00080eb1c1e) (w 0x7e47c6805b1879 0x11600081c100a6 0x1fac3ff8ac52231 0x64c02288270066)) (q (w 0x16e470780eb0086 0x203c01780031042 0x16b4017911d0002 0x17fc01f880f005a) (w 0x34fa016c7d3029e 0x194c41383d320da 0x14f441683c51332 0x20a42d3840f04d2))))) (q (q (q (q (w 0x9a431180010006 0x432017c0010352 0xac37d80b3053a 0x142428f88f91b3e) (w 0x440488e8c33186a 0xf148038e6b134e 0x19c207853d105a 0x209a015c14f1042)) (q (w 0x16bc30380390ba2 0x20a42668e0f1aae 0x14f400180370daa 0x25c39a40338002) (w 0xc410817b0e1a 0x44742a689a90a12 0x38b43df802b0066 0x20a401785a9081e))) (q (q (w 0xb4001814f101e 0x754108402b9046 0x20ac01587d2805b 0x1e2431e89aa8057) (w 0xc060402f8002 0x1a015c82b0056 0x257a003c0010352 0x34ec2e283b30a6a)) (q (w 0xc4c48e0f1aae 0xc41040338002 0x1e003882c8073 0x5a021c03909ae) (w 0x10c00380010ca6 0x1e00080390352 0x5e001853d0789 0x2f245f091250239)))) (q (q (q (w 0x9c4595816a8087 0x21ec35085cf06ae 0x2e0479680430a82 0x36c402e80950f7e) (w 0x130c0d780c7001e 0xc4c16582cd0446 0x82432886631046 0x5c2dc8e0f0d22)) (q (w 0x44c26684cf09aa 0x1c01580391306 0x4441640178002 0xac00380170bfe) (w 0x3c69a89288087 0xb340d9863f0412 0x143c53580c705a6 0x130c2a4854d0a0a))) (q (q (w 0x33401a40458002 0xc4c707804502f2 0x260c2ff81131046 0x5c003802b0072) (w 0x20bc00080430b72 0x1e4078003006e 0x241c3708fa513ed 0x1dac41386010c0a)) (q (w 0x247469f8b33038a 0x16c40ae90fd16e2 0x25044d386530b66 0x20bc1d6882d1052) (w 0x400180370a7a 0x5e0158039000e 0xc1a486d50065 0x44c29e84cd0067)))))) (q (q (q (q (q (w 0x3a01ac003006e 0x12a45b184e5078e 0x2e0449484c30362 0x20a44f580330f7e) (w 0xdc089853d0692 0x28b401a80010006 0x203c0158007002e 0x44cd87a8800f)) (q (w 0x1c4154017867a 0x208c0e78038800f 0x400386db0d4e 0x16f451b402b8fa6) (w 0xc2c2a884cb035e 0xae0158828806b 0x10e00083471439 0x3c07a8025129d))) (q (q (w 0x10c616803d042a 0xf600081a90986 0x20b2021c48105a5 0x11600380010146) (w 0x2c01d803d0945 0x12e0c98c20808f 0x11a026c2910f7d 0xc29e80070226)) (q (w 0x194c00b40478002 0xf1432986790096 0xc410866d0a7a 0x2dfc01a87be8097) (w 0xd6000882f02f2 0xc2c09180c7005d 0x12c41786c1006a 0x11c03189351046)))) (q (q (q (w 0xac0228009104e 0xae414880f000e 0x10a017c4970259 0x2c01ac0010006) (w 0x852021c0010352 0x128c14284c30362 0x2c021864d08ba 0x11600080030352)) (q (w 0x2712023c0010d4d 0xc0238349078a 0x11e01580070a7a 0x5dc36d80eb005d) (w 0xf1483b402f8002 0xbc4118349085e 0xe429e8003008e 0xbe40787d3000e))) (q (q (w 0x14f434a8e0f0da5 0x5402180010bfe 0x5e402287be8087 0x135c089853d138a) (w 0xe4321804311aa 0xbc003802b002a 0x10e00084c2800f 0xbc01589d1000d)) (q (w 0xae00082cc800f 0xd0a017c00105a1 0x415040458002 0x12e00082a2808f) (w 0x6ca027c001035d 0x470740518002 0x156000838e80a7 0x267202bc00108b9))))) (q (q (q (q (w 0x427140598002 0x18600084e680b7 0x1562032c0010aa5 0x45ea40678002) (w 0x1b600085f480d3 0x43f2037c0011731 0x419a40718002 0x1d600080e280e7)) (q (w 0x454203bc001069d 0x43f540798002 0x1f6000835080f7 0x139203fc00120d9) (w 0x445340818002 0x21600082fa8107 0x1b6a043c00105f9 0x4075408f8002))) (q (q (w 0x24e00080f48123 0x12ea04ac0010779 0x400540978002 0x26600081a88017) (w 0xbe204dc0010dfd 0x406f409d8002 0x2860008614813f 0x17b2051c00109e9)) (q (w 0x40a640a58002 0x2a600089aa814f 0x1552055c00107dd 0x40fb40b18002) (w 0x2644035802c8003 0x26c04f8035003a 0x125405e401d8132 0x1c41188251686)))) (q (q (q (w 0x1f4c01c8981105a 0x1b3400a402d9052 0x1ae0038824802b 0x14943e181870609) (w 0x20aa04fc4950afe 0x193a04ac09f012a 0x2fbc588409f811e 0x11cc709838308aa)) (q (w 0x11dc2d28109020e 0x194c21781c1028a 0x13dc82b40b39046 0x27c43086c515aa) (w 0x17ac76d409f831a 0x95c03684f70152 0x2184362852b0cde 0x2cc048809f093e))) (q (q (w 0x1ac04a80030ff2 0xb601c802d007e 0x1f4a01fc08f21dd 0x2ad2016c829005a) (w 0x14946b38c5100a2 0xb441390c3092a 0x1ac044882300d6 0x30c4b9402d8072)) (q (w 0x12c0558159001e 0x33b41c8822500ae 0x1b60418571156e 0x1ac016803f1055) (w 0x1a2401a402d8fa6 0x26404d8cab0046 0xb601688288047 0xa61ac80710051))))))) (q (q (q (q (q (q (w 0x18c414e80b122c9 0x1ba01ac2df05ca 0x7e41248e47045e 0x16bc0db81e71e2e) (w 0xc03d8ed30b26 0x443c671403f8ae2 0x1be39b87330dce 0x1b41c88093001d)) (q (w 0x5c7db406d956e 0x22cc3fd401789a6 0x17c026800080f7 0x72c16e807b0092) (w 0x136c3298017036e 0xeca000c0990036 0x8942bb8d030b76 0x18cc09e82270ada))) (q (q (w 0xb640b7826500de 0x15fc04c80fd0202 0x22040c183570a4a 0x194c4d880011596) (w 0x15fc1cc882d0072 0x1c457835b06b2 0x136c329801708de 0x20b401c80990036)) (q (w 0x6016806b0732 0x15c01391391641 0x8144e680970b76 0x20c6558cdb03ba) (w 0x60c413806d0ae2 0x264001803d0086 0x6c26680010732 0xdc41680390132)))) (q (q (q (w 0x53c03583990006 0x1ac692882b08de 0x5e032882c8003 0x15fc00f401b80d6) (w 0x8a40148034803f 0x30844598ee7037a 0x7c0e085a300c6 0x6c016800108de)) (q (w 0x434458788c2803f 0x89400683b3076a 0xfc2e785e915a6 0x430c03185ad1166) (w 0x1c41385710106 0x6c00f803908de 0x11bc0a7802d0002 0x60358d251056))) (q (q (w 0x200441189350029 0xb403580010006 0x209c0048800801b 0x4001800d002b) (w 0x18f404b400180d6 0xc03e802f2272 0xea006c0530132 0x4414401b8926)) (q (w 0xe9c26d80308003 0x6000880e803f 0x1f4a013c5d119fd 0x1f4a00ec82d003a) (w 0x76416801d0046 0x246c0c384f11a81 0x1a5424a809b0d9e 0x17fc321866d00d6))))) (q (q (q (q (w 0x7600e87d30002 0x6c00e83230fbd 0x18ec162401d80d6 0xc0c1800d1422) (w 0x1ac41685250132 0x17fc6dc8ad106ae 0x197426e400d8002 0x1b94038807f0ef6)) (q (w 0x32e400389110b66 0x17443298f7115a6 0x8e0008d3f06b6 0x4e407e829f0119) (w 0x3e9c8308cd500de 0x16cc10e87050e6e 0x17445698cb91222 0x340118d3f06b6))) (q (q (w 0x7400085ff1b72 0x6c415400d904e 0xba006c00d00d6 0x1a2011c2250096) (w 0x340405782250096 0x332c41687bf0312 0xddc508801d0b4e 0xf341c480252272)) (q (w 0x1ac00180990aee 0x342b880970002 0x75c01083b2803b 0x862c885930716) (w 0x8e02d81d70045 0x8c48b8263041d 0x7442f8d010042 0xe240128a110036)))) (q (q (q (w 0xc04c8577079a 0x42ff806b0d2a 0x760068571012e 0x169c75b8d9f05bd) (w 0x269c41084db09a6 0x20ac00086530006 0x1d448b8295036e 0x19b42e6821f044e)) (q (w 0x25c2d783cd003a 0x342b88a110aee 0x17fc00180990036 0x3603586950002) (w 0x340008027104d 0x86035831d003b 0x4c6288d6700e5 0x4e24a85710a4a))) (q (q (w 0x3da4056814b0055 0x3b5c045863f02da 0x14944c480a51cfe 0x961ff8f488047) (w 0x8441680130fa5 0x5f40d6401380d6 0x9dc39b40278e26 0xb6c090402984fa)) (q (w 0x1c3c32c817d0c66 0x10243708b550ed6 0x6e439b8e3b032e 0x9486d86a9037e) (w 0x16a401380630052 0xa607e8f3e804b 0x14c3df83130045 0x239c0048b81105a)))))) (q (q (q (q (q (w 0x1a5401080130226 0x20ac035800d0002 0x92009c0210012 0xe82010c0270ef2) (w 0x21c44578f530c06 0x16a4329845b1666 0x1efc4878ad68047 0x1f4c24a81870d9e)) (q (w 0x17fc34a866d0c86 0x18c0148020804b 0x9e3a580448043 0x18c01183590041) (w 0x15fc01c8e2d004a 0x11bc00385a9003a 0x4009806b001a 0x209c0e08b288027))) (q (q (w 0x3600680010b56 0x4c00680091055 0x1ac0018800801b 0x10ac41c400d801a) (w 0x1f4c16181051b32 0x34321803b00b2 0x1ac00080070006 0x345a08b528027)) (q (w 0x342000c0010026 0x3641580010006 0x20946f780590fc5 0x20f2009c00b000e) (w 0x6c6f7884713d2 0x34005801300d6 0x38b2005c0010006 0x441740138b56)))) (q (q (q (w 0x6e4df87d28003 0x4006878500d5 0x209400d8000803b 0x2452000c00d000e) (w 0x740068009000e 0x52003c00b0002 0x40038823126a 0x203c001800b003a)) (q (w 0x26400c80808003 0x4050809d0146 0x260c48142800f 0x3c0ef8c0f0449) (w 0x22005c0470086 0x26003800100f2 0x360288093005d 0x154000806106cd))) (q (q (w 0x3200ac001010e 0x1fd2006c001008e 0x11bc413882b0b46 0x1c00080790006) (w 0x21403082d68033 0x6e00087d300ce 0x2e02983670015 0x1743df828f014d)) (q (w 0x340058077018e 0x1c000804700a6 0xf14008400b8036 0xc414800b105a) (w 0x209400388230036 0x3c31b822a8017 0xcc006868d1252 0x44c021805302aa))))) (q (q (q (w 0x3636a80010036 0x3dc418c8c33004d 0x34fc57d89410466 0x3441683c50ca6) (w 0x2c2ff85d102be 0x208c34a8003104a 0x403c88270b46 0x5c414400b800e)) (q (w 0x31c00f8df2801b 0x18c43880a91166 0x60c020835706ce 0x209c2d1801b008e) (w 0x2c006853d000e 0xe400080791046 0x171c3288004801b 0xd9c34f8991009e))) (q (q (w 0x624020835706da 0x174400380130f7e 0x160008079104e 0xbdc0db80090f6d) (w 0x144168d3f06ae 0x2c292800d0bfe 0x11c41388230b46 0xe4089800100f2)) (q (w 0xdc417801b000e 0x5400c80031056 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  intro h15 h28 h32 h35 h44 h58 h59 h64 h75 h78 h79 h96 h100 h114 h116 h122 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u36 := (R (R (R Z4067 u32 32) u96 96) u100 100)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613086 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4040,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1017,(R u36 Z2018 36),Z2860⟩,⟨(R u78 Z288 78),(R Z1203 u32 32),Z2207,Z3188⟩,⟨Z520,Z1429,(R u78 Z2375 78),Z3430⟩,⟨(R u79 (R u78 Z805 78) 79),(R u114 Z1755 114),Z2607,Z3747⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4068 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1062 85),Z2052,Z2909⟩,⟨Z373,(R u121 Z1265 121),(R Z2270 u100 100),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u21 Z1458 21),Z2413,Z3496⟩,⟨Z920,(R (R (R u36 (R Z1843 u35 35) 36) u44 44) u164 164),(R u36 Z2655 36),Z3818⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4126,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1110 85),(R u121 Z2102 121),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u65 Z449 65),Z1315,(R u101 Z2313 101),Z3295⟩,⟨(R u78 Z650 78),Z1518,Z2439,Z3550⟩,⟨Z945,(R u37 Z1913 37),Z2794,Z3907⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4166,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1158 85),Z2154,(R u121 Z3137 121)⟩,⟨Z489,(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2354 u14 14),Z3321⟩,⟨(R u79 Z753 79),(R (R Z1577 u15 15) u32 32),Z2482,Z3635⟩,⟨Z980,(R u37 Z1974 37),(R Z2830 u53 53),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4047,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1029,(R u36 Z2023 36),(R (R Z2881 u64 64) u184 184)⟩,⟨(R Z296 u69 69),Z1218,(R (R Z2221 u75 75) u123 123),Z3199⟩,⟨Z532,Z1436,Z2385,Z3449⟩,⟨(R u79 Z812 79),(R (R Z1760 u97 97) u100 100),(R (R (R Z2619 u35 35) u59 59) u179 179),Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4075 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1077 21),(R Z2062 u100 100),(R u57 Z2924 57)⟩,⟨Z401,(R u121 Z1277 121),(R Z2275 u100 100),Z3241⟩,⟨(R Z612 u75 75),(R u85 Z1475 85),(R u79 Z2417 79),Z3503⟩,⟨(R u114 Z924 114),(R u37 Z1879 37),Z2665,Z3823⟩⟩,⟨⟨⟨Z141,Z4134,Z141,Z141⟩,Z1129,Z2122,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨Z462,Z1328,(R u101 Z2322 101),Z3302⟩,⟨(R u78 Z701 78),Z1533,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3602⟩,⟨Z955,(R u101 Z1935 101),(R u114 Z2798 114),Z3914⟩⟩,⟨⟨Z173,(R u85 Z1168 85),(R Z2167 u122 122),(R u121 Z3150 121)⟩,⟨(R u78 Z496 78),Z1369,Z2361,Z3326⟩,⟨(R u79 Z766 79),Z1592,Z2486,Z3663⟩,⟨(R Z985 u81 81),(R u101 Z1987 101),Z2839,(R (R Z4019 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4054,Z35,Z35⟩,(R Z1039 u116 116),(R u36 Z2029 36),Z2887⟩,⟨(R u79 Z334 79),Z1227,Z2253,(R Z3209 u122 122)⟩,⟨(R Z538 u15 15),(R Z1443 u96 96),Z2394,Z3472⟩,⟨Z821,Z1811,(R (R Z2641 u116 116) u123 123),Z3769⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4114,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1083 21),(R u57 Z2070 57),(R u57 Z2928 57)⟩,⟨Z405,Z1294,(R u37 Z2285 37),(R Z3258 u123 123)⟩,⟨(R Z616 u75 75),(R u85 Z1484 85),(R u79 Z2424 79),Z3519⟩,⟨(R u114 Z928 114),(R u101 Z1895 101),Z2767,Z3866⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4140,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1140 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3105⟩,⟨Z474,(R Z1339 u122 122),Z2332,(R Z3313 u96 96)⟩,⟨(R u78 Z706 78),(R u78 Z1545 78),Z2467,Z3608⟩,⟨(R Z962 u17 17),(R u101 Z1939 101),Z2811,Z3924⟩⟩,⟨⟨Z181,Z1180,Z2183,Z3168⟩,⟨Z500,(R (R Z1390 u75 75) u123 123),Z2367,Z3412⟩,⟨(R u79 Z774 79),(R u79 Z1598 79),(R u121 (R u114 Z2516 114) 121),Z3670⟩,⟨Z992,(R u101 Z1997 101),Z2849,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4061,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1046 21),Z2045,Z2900⟩,⟨(R u79 Z346 79),(R u57 Z1242 57),Z2261,Z3227⟩,⟨Z570,(R u21 Z1449 21),(R Z2408 u15 15),Z3489⟩,⟨Z897,(R u36 Z1831 36),(R Z2646 u123 123),Z3811⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4121,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1106 85),(R Z2086 u33 33),(R u121 Z2941 121)⟩,⟨(R u1 Z420 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2304 101),(R Z3263 u123 123)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u85 Z1493 85),(R u79 Z2428 79),Z3525⟩,⟨Z941,(R u37 Z1907 37),(R u114 Z2790 114),Z3900⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4162,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u21 Z1144 21),Z2145,(R u57 Z3117 57)⟩,⟨(R Z481 u14 14),Z1353,Z2343,Z3317⟩,⟨(R u78 Z720 78),Z1566,Z2477,Z3612⟩,⟨Z970,(R u37 Z1960 37),Z2815,Z3931⟩⟩,⟨⟨(R Z193 u100 100),Z1192,(R (R (R (R Z2195 u35 35) u44 44) u59 59) u171 171),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z504 78),Z1422,(R u78 Z2371 78),Z3424⟩,⟨Z795,(R u36 Z1723 36),(R (R (R u114 Z2591 114) u116 116) u122 122),Z3703⟩,⟨(R (R Z1013 u28 28) u148 148),Z2009,(R Z2855 u117 117),Z4033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4041,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1020,Z2019,Z2862⟩,⟨Z289,(R Z1206 u32 32),(R Z2217 u123 123),Z3192⟩,⟨Z521,Z1430,Z2376,Z3445⟩,⟨(R u79 (R u78 Z807 78) 79),Z1756,(R (R (R Z2615 u35 35) u59 59) u179 179),Z3749⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4069 u32 32) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1066 85),Z2053,(R Z2910 u116 116)⟩,⟨(R Z376 u136 136),(R u121 Z1268 121),(R Z2271 u100 100),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u21 Z1461 21),Z2414,Z3498⟩,⟨Z921,(R (R (R u36 Z1844 36) u44 44) u164 164),Z2656,Z3820⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4129,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1111 85),(R u121 Z2106 121),Z3052⟩,⟨(R u65 Z450 65),Z1316,(R u101 Z2316 101),Z3296⟩,⟨(R u78 Z654 78),(R (R Z1521 u14 14) u32 32),Z2444,Z3551⟩,⟨Z946,(R u101 Z1932 101),Z2795,Z3908⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4167,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u85 Z1159 85),Z2158,(R u121 Z3138 121)⟩,⟨(R u78 Z491 78),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2356,Z3322⟩,⟨(R u79 Z759 79),(R (R Z1578 u15 15) u32 32),Z2483,Z3639⟩,⟨Z981,(R (R Z1983 u35 35) u167 167),(R Z2832 u53 53),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4048,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1036,(R u36 Z2024 36),(R Z2882 u184 184)⟩,⟨(R u79 Z331 79),Z1220,(R (R Z2222 u75 75) u123 123),(R Z3205 u122 122)⟩,⟨(R Z533 u15 15),Z1440,Z2387,Z3469⟩,⟨(R u78 Z814 78),Z1808,Z2632,Z3757⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4076 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1078 21),(R Z2063 u100 100),(R u57 Z2925 57)⟩,⟨Z402,(R u121 Z1280 121),Z2276,Z3245⟩,⟨(R Z613 u75 75),(R u85 Z1478 85),(R u79 Z2418 79),Z3505⟩,⟨(R u114 Z925 114),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u36 Z2666 36),Z3824⟩⟩,⟨⟨⟨Z147,Z4137,Z147,Z147⟩,(R u21 Z1130 21),Z2124,(R (R Z3101 u122 122) u123 123)⟩,⟨Z463,(R Z1336 u122 122),Z2325,Z3304⟩,⟨(R u78 Z702 78),(R u78 Z1536 78),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3603⟩,⟨Z956,(R u101 Z1936 101),Z2799,Z3916⟩⟩,⟨⟨Z175,(R u85 Z1169 85),(R Z2168 u122 122),(R Z3155 u117 117)⟩,⟨(R u78 Z497 78),Z1372,(R u78 Z2362 78),Z3327⟩,⟨(R u79 (R Z771 u75 75) 79),(R u79 Z1595 79),Z2487,Z3665⟩,⟨(R Z988 u81 81),(R u101 Z1988 101),Z2840,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4055,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1040 u116 116),(R u36 Z2030 36),Z2888⟩,⟨(R u79 Z335 79),(R Z1230 u96 96),Z2255,(R Z3210 u122 122)⟩,⟨Z565,(R Z1445 u96 96),Z2399,Z3473⟩,⟨Z883,(R (R Z1813 u97 97) u100 100),(R (R Z2642 u116 116) u123 123),Z3773⟩⟩,⟨⟨⟨Z87,Z4115,Z87,Z87⟩,(R u21 Z1085 21),(R u57 Z2074 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u1 Z408 1),Z1296,(R u37 Z2287 37),(R Z3259 u123 123)⟩,⟨Z617,(R u85 Z1487 85),Z2425,Z3521⟩,⟨(R u114 Z929 114),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2768,Z3868⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4150,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1141 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3106 57)⟩,⟨Z475,(R Z1340 u122 122),Z2335,(R Z3314 u96 96)⟩,⟨(R u78 Z709 78),(R u78 Z1546 78),Z2472,Z3609⟩,⟨Z967,(R u101 Z1941 101),Z2812,(R (R Z3925 u32 32) u96 96)⟩⟩,⟨⟨Z184,Z1182,(R (R (R (R Z2191 u35 35) u44 44) u59 59) u171 171),Z3178⟩,⟨Z501,(R (R Z1391 u75 75) u123 123),(R u78 Z2368 78),Z3415⟩,⟨(R u79 (R Z775 u75 75) 79),(R u79 Z1599 79),(R u114 Z2586 114),Z3689⟩,⟨Z995,(R u101 Z1998 101),Z2850,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4062,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1050 21),Z2046,(R Z2906 u116 116)⟩,⟨(R Z349 u69 69),(R u57 Z1245 57),Z2262,Z3231⟩,⟨Z576,(R u21 Z1452 21),Z2409,Z3491⟩,⟨Z900,(R (R (R u36 (R Z1839 u35 35) 36) u44 44) u164 164),Z2652,Z3813⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4122,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1107 85),(R u121 Z2093 121),(R u121 Z2942 121)⟩,⟨(R Z429 u137 137),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2307 101),Z3291⟩,⟨(R u79 (R u78 Z645 78) 79),Z1496,Z2429,Z3545⟩,⟨Z942,(R u37 Z1908 37),(R u114 Z2791 114),Z3901⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4163,(R u36 Z157 36),(R u36 Z157 36)⟩,(R Z1154 u151 151),Z2147,(R u57 Z3118 57)⟩,⟨(R Z484 u14 14),Z1355,Z2346,Z3318⟩,⟨(R u78 Z721 78),Z1571,Z2478,Z3613⟩,⟨Z971,(R u37 Z1961 37),Z2823,Z3933⟩⟩,⟨⟨(R u78 Z284 78),Z1194,Z2197,(R (R Z3183 u58 58) u190 190)⟩,⟨Z505,Z1423,Z2372,Z3425⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u36 Z1725 36),(R (R u114 Z2592 114) u122 122),Z3742⟩,⟨(R (R Z1014 u28 28) u148 148),Z2011,(R Z2856 u117 117),Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4043,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1023,Z2020,Z2863⟩,⟨(R u78 Z290 78),Z1214,(R (R Z2219 u75 75) u123 123),Z3193⟩,⟨Z522,Z1434,Z2382,Z3446⟩,⟨(R u79 Z808 79),(R u114 Z1757 114),(R (R Z2616 u59 59) u179 179),Z3752⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4070 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2057,(R Z2911 u116 116)⟩,⟨Z382,(R u121 Z1271 121),(R Z2273 u100 100),Z3239⟩,⟨Z605,(R u21 Z1462 21),(R u79 Z2415 79),Z3500⟩,⟨(R u114 Z922 114),(R u37 Z1873 37),(R u36 Z2657 36),Z3821⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4131,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1112 85),(R Z2112 u97 97),Z3097⟩,⟨(R Z455 u75 75),Z1317,(R u101 Z2317 101),Z3298⟩,⟨(R u78 Z698 78),(R (R Z1524 u14 14) u32 32),Z2450,Z3598⟩,⟨Z953,(R u101 Z1933 101),(R u114 Z2796 114),Z3909⟩⟩,⟨⟨Z162,(R u85 Z1166 85),(R Z2164 u122 122),(R u121 Z3143 121)⟩,⟨(R u78 Z492 78),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2358,Z3323⟩,⟨(R u79 Z760 79),(R Z1579 u15 15),Z2484,Z3641⟩,⟨Z982,(R u101 Z1985 101),Z2837,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4049,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1037 u116 116),Z2025,(R (R Z2884 u64 64) u184 184)⟩,⟨Z332,Z1221,Z2250,(R Z3206 u122 122)⟩,⟨(R Z534 u15 15),(R Z1441 u96 96),Z2388,Z3470⟩,⟨(R u78 Z816 78),Z1809,Z2636,Z3765⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4077 u32 32) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1080 21),Z2064,(R u57 Z2926 57)⟩,⟨Z403,(R Z1282 u81 81),(R u37 Z2278 37),Z3246⟩,⟨(R Z614 u75 75),(R u85 Z1481 85),Z2420,Z3506⟩,⟨Z926,(R u101 Z1889 101),(R u36 Z2667 36),Z3825⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4138,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u21 Z1131 21),Z2126,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨Z469,(R Z1337 u122 122),Z2329,Z3307⟩,⟨(R u78 Z703 78),(R u78 Z1543 78),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3604⟩,⟨(R Z957 u17 17),(R u101 Z1937 101),(R Z2803 u117 117),Z3917⟩⟩,⟨⟨Z178,(R u85 Z1170 85),(R Z2169 u122 122),Z3158⟩,⟨(R u78 Z498 78),Z1378,(R u78 Z2365 78),Z3328⟩,⟨(R u79 (R Z772 u75 75) 79),(R u79 Z1596 79),Z2488,Z3666⟩,⟨Z989,(R u101 Z1995 101),Z2841,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4056,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1041 u116 116),Z2031,Z2889⟩,⟨(R u79 Z343 79),Z1235,Z2256,Z3211⟩,⟨Z566,(R Z1446 u96 96),(R Z2404 u15 15),Z3475⟩,⟨Z894,(R (R Z1814 u97 97) u100 100),(R (R Z2644 u116 116) u123 123),Z3774⟩⟩,⟨⟨⟨Z88,Z4117,Z88,Z88⟩,(R u85 Z1103 85),(R u57 Z2076 57),(R u121 Z2939 121)⟩,⟨(R u1 Z414 1),Z1305,(R u37 Z2290 37),(R Z3260 u123 123)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u85 Z1488 85),(R u79 Z2426 79),Z3522⟩,⟨(R Z930 u81 81),Z1905,(R (R Z2776 u50 50) u53 53),Z3872⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4152,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u21 Z1142 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3111 57)⟩,⟨Z479,Z1341,Z2340,(R Z3315 u96 96)⟩,⟨(R u78 Z718 78),(R Z1548 u96 96),Z2473,Z3610⟩,⟨Z968,Z1957,Z2813,Z3929⟩⟩,⟨⟨(R Z191 u100 100),Z1188,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z502 78),(R (R Z1392 u75 75) u123 123),Z2369,Z3417⟩,⟨(R u79 (R Z776 u75 75) 79),(R Z1601 u96 96),(R (R (R u114 Z2588 114) u116 116) u122 122),Z3690⟩,⟨Z1001,(R u101 Z1999 101),Z2851,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4063,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2047,(R Z2907 u116 116)⟩,⟨Z353,(R u57 Z1248 57),Z2265,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u21 Z1455 21),Z2411,Z3493⟩,⟨(R (R Z906 u17 17) u50 50),(R (R (R u36 (R Z1840 u35 35) 36) u44 44) u164 164),(R u36 Z2653 36),Z3816⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4123,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1108 85),(R u121 Z2096 121),(R u121 Z2943 121)⟩,⟨(R u65 Z440 65),(R (R Z1313 u58 58) u154 154),(R u101 Z2310 101),Z3292⟩,⟨(R u79 (R u78 Z647 78) 79),Z1500,Z2435,Z3547⟩,⟨Z943,(R u37 Z1910 37),(R u114 Z2792 114),Z3902⟩⟩,⟨⟨⟨Z158,Z4164,Z158,Z158⟩,(R u85 Z1156 85),Z2148,(R Z3129 u53 53)⟩,⟨(R u78 Z486 78),Z1358,(R Z2351 u14 14),Z3319⟩,⟨(R u78 Z722 78),(R (R Z1574 u15 15) u32 32),Z2479,Z3632⟩,⟨Z972,(R u37 Z1972 37),Z2824,Z3936⟩⟩,⟨⟨Z285,Z1195,Z2198,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z515,Z1424,(R u78 Z2373 78),Z3427⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u36 Z1727 36),(R (R (R u114 Z2593 114) u116 116) u122 122),Z3745⟩,⟨(R (R Z1015 u28 28) u148 148),(R u36 Z2016 36),(R Z2858 u117 117),(R (R Z4035 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4046,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1026,(R u36 Z2022 36),(R (R Z2880 u64 64) u184 184)⟩,⟨(R u78 Z293 78),Z1215,(R (R Z2220 u75 75) u123 123),Z3198⟩,⟨Z528,Z1435,Z2383,Z3447⟩,⟨(R u79 Z810 79),(R u114 Z1758 114),(R (R (R Z2618 u35 35) u59 59) u179 179),Z3755⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4072 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1076,(R Z2058 u100 100),(R u57 Z2923 57)⟩,⟨Z400,(R u121 Z1274 121),(R Z2274 u100 100),Z3240⟩,⟨Z610,(R Z1470 u157 157),Z2416,Z3501⟩,⟨Z923,(R u37 Z1875 37),(R u36 Z2664 36),Z3822⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4132,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1128,Z2117,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨Z459,Z1325,(R u101 Z2320 101),Z3301⟩,⟨(R u78 Z700 78),(R u78 Z1532 78),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3601⟩,⟨Z954,(R u101 Z1934 101),(R u114 Z2797 114),Z3911⟩⟩,⟨⟨Z172,(R u85 Z1167 85),(R Z2166 u122 122),(R u121 Z3144 121)⟩,⟨Z495,Z1368,(R u78 Z2359 78),Z3325⟩,⟨(R u79 Z764 79),(R u79 Z1591 79),Z2485,Z3661⟩,⟨(R Z983 u81 81),(R u101 Z1986 101),Z2838,Z4018⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z4050 u32 32) u96 96),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R Z1038 u116 116),(R u36 Z2028 36),(R (R Z2885 u64 64) u184 184)⟩,⟨Z333,Z1224,Z2252,(R Z3207 u122 122)⟩,⟨(R Z537 u15 15),(R Z1442 u96 96),Z2390,Z3471⟩,⟨(R u78 Z818 78),Z1810,Z2639,Z3767⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4078 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1081 21),(R u57 Z2067 57),(R u57 Z2927 57)⟩,⟨Z404,Z1288,(R u37 Z2281 37),Z3252⟩,⟨(R Z615 u75 75),(R u85 Z1482 85),(R u79 Z2421 79),Z3517⟩,⟨(R u114 Z927 114),(R u101 Z1891 101),Z2753,Z3854⟩⟩,⟨⟨⟨Z149,Z4139,Z149,Z149⟩,(R u21 Z1133 21),Z2135,(R (R Z3104 u116 116) u122 122)⟩,⟨Z473,(R Z1338 u122 122),Z2330,(R Z3312 u96 96)⟩,⟨(R u78 Z705 78),Z1544,Z2462,Z3606⟩,⟨(R Z959 u17 17),(R u101 Z1938 101),Z2806,Z3923⟩⟩,⟨⟨Z179,(R u85 Z1171 85),Z2170,Z3167⟩,⟨Z499,(R Z1389 u123 123),Z2366,Z3352⟩,⟨(R u79 (R Z773 u75 75) 79),Z1597,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3668⟩,⟨Z990,(R u101 Z1996 101),Z2842,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4058,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1044 21),Z2035,Z2899⟩,⟨(R u79 Z344 79),(R u57 Z1239 57),Z2259,Z3225⟩,⟨Z567,Z1447,(R Z2406 u15 15),Z3488⟩,⟨Z895,(R (R Z1815 u97 97) u100 100),(R (R Z2645 u116 116) u123 123),Z3810⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4120,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1104 85),(R u57 Z2080 57),(R u121 Z2940 121)⟩,⟨(R u1 Z415 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2299 u173 173),(R Z3262 u123 123)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u85 Z1490 85),(R u79 Z2427 79),Z3524⟩,⟨Z936,(R u37 Z1906 37),(R (R Z2778 u50 50) u53 53),Z3895⟩⟩,⟨⟨⟨Z155,Z4153,Z155,Z155⟩,(R u21 Z1143 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3112 57)⟩,⟨(R Z480 u14 14),Z1352,Z2341,(R Z3316 u96 96)⟩,⟨(R u78 Z719 78),Z1553,Z2474,Z3611⟩,⟨Z969,Z1958,Z2814,Z3930⟩⟩,⟨⟨(R Z192 u100 100),Z1189,(R (R (R (R Z2194 u35 35) u44 44) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z503 78),(R (R Z1393 u75 75) u123 123),(R u78 Z2370 78),Z3420⟩,⟨Z777,Z1712,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3697⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z2000 101),Z2852,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4064,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1060 85),Z2051,(R Z2908 u116 116)⟩,⟨Z370,(R u57 Z1251 57),Z2268,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u21 Z1456 21),(R u79 Z2412 79),Z3495⟩,⟨(R (R Z908 u17 17) u50 50),(R (R (R u36 (R Z1842 u35 35) 36) u44 44) u164 164),Z2654,Z3817⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4124,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1109 85),(R u121 Z2100 121),(R u121 Z2944 121)⟩,⟨(R u65 Z441 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2311 101),Z3293⟩,⟨(R u79 (R u78 Z648 78) 79),Z1507,Z2437,Z3548⟩,⟨Z944,(R u37 Z1911 37),Z2793,(R (R Z3903 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4165,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1157 85),Z2152,(R u121 Z3132 121)⟩,⟨Z488,(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2353 u14 14),Z3320⟩,⟨(R u78 Z723 78),(R (R Z1576 u15 15) u32 32),Z2480,Z3633⟩,⟨Z979,(R u37 Z1973 37),(R Z2829 u53 53),Z3937⟩⟩,⟨⟨(R u78 Z287 78),Z1201,Z2201,Z3186⟩,⟨Z516,Z1428,(R u78 Z2374 78),Z3428⟩,⟨(R u79 (R u78 Z804 78) 79),(R (R Z1737 u33 33) u50 50),Z2594,Z3746⟩,⟨Z1016,(R u36 Z2017 36),Z2859,Z4039⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
