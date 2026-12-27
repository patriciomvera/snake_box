import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s2595842 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 20804059158) (lf 16712016041) (lf 141838207991812)) (node (lf 7674566190327676371080) (lf 1646665) (lf 210015244730462) (lf 7674566190327676371080)) (node (lf 88520954929301) (lf 6107603027) (lf 3227975) (lf 88520954929301)) (node (lf 8560081976655523119240) (lf 6510338127) (lf 123156577386536) (lf 8560081976655523119240))) (node (node (lf 11074117765) (lf 33539064504349) (lf 202317522370640) (lf 11074117765)) (node (lf 29139004497941) (lf 745551) (lf 3252619) (lf 29139004497941)) (node (lf 121506840682637) (lf 120960574963908) (lf 3490135) (lf 121506840682637)) (node (lf 15906218149) (lf 193520556818524) (lf 1835104) (lf 15906218149))) (node (node (lf 11208417415) (lf 46734412161093) (lf 2056371) (lf 11208417415)) (node (lf 99516339658901) (lf 15906480269) (lf 3522847) (lf 99516339658901)) (node (lf 1315075283132653572) (lf 1108007568553853078) (lf 3342701) (lf 1315075283132653572)) (node (lf 3288703017) (lf 1153045214430625952) (lf 3288703017) (lf 3288703017))) (node (node (lf 110511187370119) (lf 56630687948871) (lf 3080313) (lf 110511187370119)) (node (lf 47830433718279) (lf 53331750395977) (lf 3522869) (lf 47830433718279)) (node (lf 10847144907794660253702) (lf 12839366271999406604316) (lf 3219847) (lf 10847144907794660253702)) (node (lf 1482805) (lf 128108608413863) (lf 1482805) (lf 1482805)))) (node (node (node (lf 9798992004) (lf 136901614280857) (lf 200118431744044) (lf 9798992004)) (node (lf 1204243) (lf 1477220814650114056) (lf 141304358887647) (lf 1204243)) (node (lf 101715631349909) (lf 14698586323) (lf 3457353) (lf 101715631349909)) (node (lf 1433773) (lf 6376054863) (lf 117661166649416) (lf 1433773))) (node (node (lf 13221798021) (lf 33538661785629) (lf 202317387923504) (lf 13221798021)) (node (lf 46732801155093) (lf 1794255) (lf 3416479) (lf 46732801155093)) (node (lf 8117414157133615939732) (lf 1761367) (lf 3375457) (lf 8117414157133615939732)) (node (lf 7449468967) (lf 141302345490653) (lf 2031736) (lf 7449468967))) (node (node (lf 22541666164743) (lf 13758963909) (lf 1126035161941164210) (lf 22541666164743)) (node (lf 117110136316053) (lf 7449862223) (lf 3211559) (lf 117110136316053)) (node (lf 12148088997) (lf 14967087323) (lf 3441009) (lf 12148088997)) (node (lf 3288670225) (lf 129757943185604) (lf 3288670225) (lf 3288670225))) (node (node (lf 110511187370117) (lf 118211393167559) (lf 140754200477928) (lf 110511187370117)) (node (lf 188423) (lf 53331750363153) (lf 3473719) (lf 188423)) (node (lf 95668787273862) (lf 121510733455517) (lf 3441023) (lf 95668787273862)) (node (lf 1387137825643986964) (lf 9076870068535266394278) (lf 1387137825643986964) (lf 1387137825643986964)))) (node (node (node (lf 4630585349) (lf 4094124083) (lf 8523735143) (lf 4630585349)) (node (lf 12013756563) (lf 110514274869385) (lf 9445881518900173848766) (lf 12013756563)) (node (lf 828750302635278484) (lf 14698569875) (lf 3244363) (lf 828750302635278484)) (node (lf 3288703013) (lf 140202833862875) (lf 123159530176596) (lf 3288703013))) (node (node (lf 4764803079) (lf 12819316910) (lf 811091) (lf 4764803079)) (node (lf 83417800140907063963435012) (lf 7315628109) (lf 3383707) (lf 83417800140907063963435012)) (node (lf 88521223381137) (lf 1540282755446358038) (lf 3490145) (lf 88521223381137)) (node (lf 11745419407) (lf 141302345474257) (lf 11745419407) (lf 11745419407))) (node (node (lf 40134925950981) (lf 14295867589) (lf 17114783975) (lf 40134925950981)) (node (lf 117110136283269) (lf 14966972615) (lf 3506473) (lf 117110136283269)) (node (lf 810742502202318980) (lf 1810525) (lf 3252619) (lf 810742502202318980)) (node (lf 434227) (lf 129757942939812) (lf 434227) (lf 434227))) (node (node (lf 7379454313395251101828) (lf 118210990497927) (lf 140754200363192) (lf 7379454313395251101828)) (node (lf 118207768879239) (lf 114912858284177) (lf 3375425) (lf 118207768879239)) (node (lf 1333088032240467976) (lf 121510330736797) (lf 123154966773776) (lf 1333088032240467976)) (node (lf 846777897163571364) (lf 9076870067985174806694) (lf 846777897163571364) (lf 846777897163571364)))) (node (node (node (lf 9463472261) (lf 16845856923) (lf 13503584176538181550126) (lf 9463472261)) (node (lf 15944596496403) (lf 1044945627757707400) (lf 17249009888) (lf 15944596496403)) (node (lf 1269787) (lf 1531274456545771540) (lf 3391829) (lf 1269787)) (node (lf 12685025453) (lf 140202699612375) (lf 123159664394326) (lf 12685025453))) (node (node (lf 10134560903) (lf 21475328048) (lf 2023651) (lf 10134560903)) (node (lf 117108257235091) (lf 14027432077) (lf 3424537) (lf 117108257235091)) (node (lf 123156108116112) (lf 1108007568553951430) (lf 3424615) (lf 123156108116112)) (node (lf 1450033) (lf 1153045214564942032) (lf 1450033) (lf 1450033))) (node (node (lf 40134926082057) (lf 1630279) (lf 3080313) (lf 40134926082057)) (node (lf 47830433718291) (lf 1712209) (lf 3260715) (lf 47830433718291)) (node (lf 2751782919) (lf 53332555767885) (lf 3449251) (lf 2751782919)) (node (lf 417811) (lf 1612349146651181094) (lf 417811) (lf 417811))) (node (node (lf 112710479093893) (lf 127008023044231) (lf 139654822838458) (lf 112710479093893)) (node (lf 153933305790484) (lf 1008921229322191048) (lf 3506497) (lf 153933305790484)) (node (lf 101716168335497) (lf 6510338139) (lf 1245208) (lf 101716168335497)) (node (lf 846777897163456660) (lf 136904835915977) (lf 846777897163456660) (lf 846777897163456660))))) (node (node (node (node (lf 1106053) (lf 170427658059798) (lf 15638012073) (lf 1106053)) (node (lf 7674638247921714299016) (lf 40136939708425) (lf 210015244632158) (lf 7674638247921714299016)) (node (lf 88520954929289) (lf 5704933395) (lf 3342663) (lf 88520954929289)) (node (lf 8560118009301034107016) (lf 8523620447) (lf 136350717116456) (lf 8560118009301034107016))) (node (node (lf 13221601413) (lf 4094074925) (lf 202317522370608) (lf 13221601413)) (node (lf 46731190542357) (lf 181425459019852) (lf 3293443) (lf 46731190542357)) (node (lf 121508719763613) (lf 120960574963860) (lf 3539287) (lf 121508719763613)) (node (lf 15906349229) (lf 193520556818512) (lf 139653010145376) (lf 15906349229))) (node (node (lf 13355901063) (lf 46734143692805) (lf 1859795) (lf 13355901063)) (node (lf 117108525703317) (lf 5436465223) (lf 3178789) (lf 117108525703317)) (node (lf 1315079681447600132) (lf 9076798001593970114710) (lf 3285391) (lf 1315079681447600132)) (node (lf 401453) (lf 1859683) (lf 401453) (lf 401453))) (node (node (lf 110512261111943) (lf 12027664488512367419398) (lf 141303956300009) (lf 110512261111943)) (node (lf 5838675991) (lf 5436448841) (lf 3359031) (lf 5838675991)) (node (lf 127005338443943) (lf 12839352759550854397980) (lf 3416479) (lf 127005338443943)) (node (lf 33538661720085) (lf 127008828350631) (lf 33538661720085) (lf 33538661720085)))) (node (node (node (lf 1089541) (lf 136901614182553) (lf 15906480301) (lf 1089541)) (node (lf 1543675923) (lf 1477224663142154248) (lf 9445881521099734106334) (lf 1543675923)) (node (lf 101715094446217) (lf 14295916691) (lf 3490121) (lf 101715094446217)) (node (lf 1532077) (lf 8523604055) (lf 126457259802696) (lf 1532077))) (node (node (lf 7231862348606289805445) (lf 11658617006051033448476) (lf 1007715) (lf 7231862348606289805445)) (node (lf 46731190509573) (lf 14631420108) (lf 3449251) (lf 46731190509573)) (node (lf 8117414157133615890572) (lf 52232641470535) (lf 3408225) (lf 8117414157133615890572)) (node (lf 11879702695) (lf 141302345490641) (lf 2080894) (lf 11879702695))) (node (node (lf 40133852209159) (lf 14295834821) (lf 17114800375) (lf 40133852209159)) (node (lf 99516339626117) (lf 14027448519) (lf 3375401) (lf 99516339626117)) (node (lf 11342749829) (lf 16846135515) (lf 3457393) (lf 11342749829)) (node (lf 401425) (lf 129757943185572) (lf 401425) (lf 401425))) (node (node (lf 92919001391241) (lf 127007486189767) (lf 1153058410315186360) (lf 92919001391241)) (node (lf 712727) (lf 5436416017) (lf 3506487) (lf 712727)) (node (lf 1384489) (lf 123709890928845) (lf 3539327) (lf 1384489)) (node (lf 1387141674136010772) (lf 8781695141208057757862) (lf 1387141674136010772) (lf 1387141674136010772)))) (node (node (node (lf 2483200005) (lf 12685107355) (lf 7449927759) (lf 2483200005)) (node (lf 14161240211) (lf 128107132035271) (lf 9408965512754617893054) (lf 14161240211)) (node (lf 828746454143238280) (lf 981902380739747986) (lf 3260747) (lf 828746454143238280)) (node (lf 4094042157) (lf 123710025162959) (lf 126458065109076) (lf 4094042157))) (node (node (lf 1543626759) (lf 21475328048) (lf 811059) (lf 1543626759)) (node (lf 83418980732527781374738436) (lf 14027432133) (lf 3178773) (lf 83418980732527781374738436)) (node (lf 123705863938201) (lf 1540278906820018198) (lf 3514795) (lf 123705863938201)) (node (lf 16040452263) (lf 123709890896033) (lf 16040452263) (lf 16040452263))) (node (node (lf 22541666230281) (lf 13758931077) (lf 17114783959) (lf 22541666230281)) (node (lf 1237015) (lf 16040714439) (lf 3522857) (lf 1237015)) (node (lf 1368103) (lf 53332555817045) (lf 3375481) (lf 1368103)) (node (lf 3959857203) (lf 1892455) (lf 3959857203) (lf 3959857203))) (node (node (lf 7379454317793297612932) (lf 127007083520135) (lf 8523833435) (lf 7379454317793297612932)) (node (lf 83573018345606) (lf 123709085573265) (lf 3408193) (lf 83573018345606)) (node (lf 1333091880732508168) (lf 1008927827197264028) (lf 136349106503696) (lf 1333091880732508168)) (node (lf 846777897163571348) (lf 16712016103) (lf 846777897163571348) (lf 846777897163571348)))) (node (node (node (lf 10000343173) (lf 1548349) (lf 140203773452495) (lf 10000343173)) (node (lf 46730922074131) (lf 1044949476249747592) (lf 3162371) (lf 46730922074131)) (node (lf 119859250946194) (lf 1531270608053633044) (lf 3359063) (lf 119859250946194)) (node (lf 15906250925) (lf 140202699579599) (lf 1753174) (lf 15906250925))) (node (node (lf 11208302727) (lf 2621488) (lf 2023635) (lf 11208302727)) (node (lf 117108525670547) (lf 14832738501) (lf 3473689) (lf 117108525670547)) (node (lf 1351717) (lf 999917328870719638) (lf 3457383) (lf 1351717)) (node (lf 3288719401) (lf 1013431976714698912) (lf 3288719401) (lf 3288719401))) (node (node (lf 84122371432583) (lf 47834058006599) (lf 3080313) (lf 84122371432583)) (node (lf 204823) (lf 53331750412361) (lf 3309867) (lf 204823)) (node (lf 6912548903) (lf 53332555767837) (lf 3473785) (lf 6912548903)) (node (lf 12550840499) (lf 1612345298024710182) (lf 12550840499) (lf 12550840499))) (node (node (lf 1171471) (lf 963883583378350214) (lf 2089087) (lf 1171471)) (node (lf 1261021641035644936) (lf 1008921229322190992) (lf 3522881) (lf 1261021641035644936)) (node (lf 101716705222821) (lf 53332690001999) (lf 123155772080156) (lf 101716705222821)) (node (lf 20804157478) (lf 136904835915945) (lf 20804157478) (lf 20804157478))))) (node (node (node (node (lf 1204357) (lf 101716973658265) (lf 136904835670185) (lf 1204357)) (node (lf 7674638256168252850312) (lf 44535120437257) (lf 141304358985967) (lf 7674638256168252850312)) (node (lf 101715631349911) (lf 6107619411) (lf 3375433) (lf 101715631349911)) (node (lf 483373) (lf 6376087639) (lf 1376296) (lf 483373))) (node (node (lf 11074183301) (lf 4094074909) (lf 1657385143260282928) (lf 11074183301)) (node (lf 29138736029701) (lf 1695949) (lf 3326211) (lf 29138736029701)) (node (lf 6936696433977169445004) (lf 117112082825364) (lf 3277149) (lf 6936696433977169445004)) (node (lf 15906218125) (lf 193520556802128) (lf 136354877866086) (lf 15906218125))) (node (node (lf 13356032135) (lf 1459208065542299652) (lf 1859763) (lf 13356032135)) (node (lf 99516071190661) (lf 7449747535) (lf 3227941) (lf 99516071190661)) (node (lf 11611218085) (lf 6376104027) (lf 3342703) (lf 11611218085)) (node (lf 3288670225) (lf 1892579) (lf 3288670225) (lf 3288670225))) (node (node (lf 84122371432581) (lf 12027736546106405347334) (lf 141303956299961) (lf 84122371432581)) (node (lf 188435) (lf 6510223437) (lf 3408183) (lf 188435)) (node (lf 127004935774343) (lf 123709890978005) (lf 3359103) (lf 127004935774343)) (node (lf 1387141674136125476) (lf 131407143297191) (lf 1387141674136125476) (lf 1387141674136125476)))) (node (node (node (lf 1409359877) (lf 101716906541208) (lf 15906472108) (lf 1409359877)) (node (lf 10134659219) (lf 1477224663142137864) (lf 9445881521099733975230) (lf 10134659219)) (node (lf 6789122479188201341064) (lf 14698602707) (lf 3539273) (lf 6789122479188201341064)) (node (lf 1532079) (lf 8523604047) (lf 1638472) (lf 1532079))) (node (node (lf 1105927) (lf 103916332548268) (lf 1007699) (lf 1105927)) (node (lf 46732801187861) (lf 6241787981) (lf 3514795) (lf 46732801187861)) (node (lf 157236471218198) (lf 52232641372183) (lf 3440993) (lf 157236471218198)) (node (lf 11879702671) (lf 123710025113761) (lf 11879702671) (lf 11879702671))) (node (node (lf 22541666164741) (lf 117111478853765) (lf 16712130791) (lf 22541666164741)) (node (lf 117108525670533) (lf 14966989007) (lf 3424553) (lf 117108525670533)) (node (lf 11611185285) (lf 14698569883) (lf 3482023) (lf 11611185285)) (node (lf 97318457409704) (lf 127558517031076) (lf 97318457409704) (lf 97318457409704))) (node (node (lf 110511187435657) (lf 113812943986823) (lf 140754200477880) (lf 110511187435657)) (node (lf 5838659591) (lf 6510223377) (lf 3522871) (lf 5838659591)) (node (lf 10920688686960707141640) (lf 123709890928797) (lf 85771570872336) (lf 10920688686960707141640)) (node (lf 101716973740197) (lf 9076843046387410583718) (lf 101716973740197) (lf 101716973740197)))) (node (node (node (lf 4630683653) (lf 12819325083) (lf 7449927727) (lf 4630683653)) (node (lf 7748434236364146507923) (lf 1044949476249747652) (lf 141304358969569) (lf 7748434236364146507923)) (node (lf 828750302635278472) (lf 1744981) (lf 3293515) (lf 828750302635278472)) (node (lf 4094009381) (lf 140202833862871) (lf 136353669906516) (lf 4094009381))) (node (node (lf 2617434119) (lf 21475328048) (lf 679987) (lf 2617434119)) (node (lf 86321931657363) (lf 14832771277) (lf 3375385) (lf 86321931657363)) (node (lf 123705863938193) (lf 1540282755446259734) (lf 3539297) (lf 123705863938193)) (node (lf 16040583343) (lf 141302345474209) (lf 16040583343) (lf 16040583343))) (node (node (lf 40133852274697) (lf 14295801989) (lf 16577781975) (lf 40133852274697)) (node (lf 1677910035) (lf 16040845519) (lf 3195179) (lf 1677910035)) (node (lf 3154452519) (lf 53332555816989) (lf 3408249) (lf 3154452519)) (node (lf 3557187603) (lf 61029808136231) (lf 3557187603) (lf 3557187603))) (node (node (lf 86321394720901) (lf 127008023109831) (lf 17114816731) (lf 86321394720901)) (node (lf 117657878806662) (lf 123709085556937) (lf 3440961) (lf 117657878806662)) (node (lf 1333091880732491784) (lf 995415378645057692) (lf 1179664) (lf 1333091880732491784)) (node (lf 828761849185206420) (lf 15638257865) (lf 828761849185206420) (lf 828761849185206420)))) (node (node (node (lf 11074084997) (lf 4094124085) (lf 131407076245678) (lf 11074084997)) (node (lf 46731190509587) (lf 1044949476249731208) (lf 3187075) (lf 46731190509587)) (node (lf 1286173) (lf 1531274456545656852) (lf 3424599) (lf 1286173)) (node (lf 12684992677) (lf 1843297) (lf 126458870415456) (lf 12684992677))) (node (node (lf 13355786375) (lf 21475328048) (lf 2023603) (lf 13355786375)) (node (lf 117110136283283) (lf 15906480325) (lf 3490073) (lf 117110136283283)) (node (lf 29140078370853) (lf 1108007568553951382) (lf 3539303) (lf 29140078370853)) (node (lf 3288719401) (lf 1153045214564941984) (lf 3288719401) (lf 3288719401))) (node (node (lf 110510650499207) (lf 56630687899719) (lf 3080313) (lf 110510650499207)) (node (lf 5838675991) (lf 5436465225) (lf 3326251) (lf 5838675991)) (node (lf 6912598055) (lf 53332555702301) (lf 3506553) (lf 6912598055)) (node (lf 12148170899) (lf 1612349146650951718) (lf 12148170899) (lf 12148170899))) (node (node (lf 113261375774854) (lf 1035941177416278150) (lf 1720444884832075870) (lf 113261375774854)) (node (lf 153933305790472) (lf 1728595) (lf 3547567) (lf 153933305790472)) (node (lf 101716168319113) (lf 69825498701911) (lf 1277980) (lf 101716168319113)) (node (lf 20804157462) (lf 128108608430249) (lf 20804157462) (lf 20804157462))))) (node (node (node (node (lf 1204359) (lf 136901614280873) (lf 1941613) (lf 1204359)) (node (lf 7674638256168252833928) (lf 1477224663142154308) (lf 141304358953199) (lf 7674638256168252833928)) (node (lf 88520954912905) (lf 14430150867) (lf 3424585) (lf 88520954912905)) (node (lf 163831125229612) (lf 8523604059) (lf 1474612) (lf 163831125229612))) (node (node (lf 13221666949) (lf 4094009373) (lf 202317522141232) (lf 13221666949)) (node (lf 46730922074117) (lf 1794253) (lf 3350935) (lf 46730922074117)) (node (lf 8117288054694580748428) (lf 120960574849172) (lf 3318163) (lf 8117288054694580748428)) (node (lf 3288719399) (lf 123710025212113) (lf 1884262) (lf 3288719399))) (node (node (lf 1122313) (lf 117111747322053) (lf 1728691) (lf 1122313)) (node (lf 117108257235077) (lf 6375989319) (lf 3309861) (lf 117108257235077)) (node (lf 99517145063557) (lf 6376087635) (lf 3375473) (lf 99517145063557)) (node (lf 401449) (lf 15637979301) (lf 401449) (lf 401449))) (node (node (lf 92919001325701) (lf 12027736550504854511622) (lf 141303956185273) (lf 92919001325701)) (node (lf 5838659603) (lf 6510223433) (lf 3424567) (lf 5838659603)) (node (lf 127005338427527) (lf 123709890977949) (lf 3383707) (lf 127005338427527)) (node (lf 1387141674136125460) (lf 9076870068535266394310) (lf 1387141674136125460) (lf 1387141674136125460)))) (node (node (node (lf 2483101701) (lf 136351858458792) (lf 1957999) (lf 2483101701)) (node (lf 12013723795) (lf 128106595147973) (lf 9445881521099197104318) (lf 12013723795)) (node (lf 720660063086346376) (lf 14430134419) (lf 3162443) (lf 720660063086346376)) (node (lf 12483674284) (lf 123710025195735) (lf 117661971955796) (lf 12483674284))) (node (node (lf 2617319431) (lf 103916332482716) (lf 1007667) (lf 2617319431)) (node (lf 46732801122309) (lf 6241755205) (lf 3547567) (lf 46732801122309)) (node (lf 157236471218190) (lf 1540282755446358086) (lf 3473761) (lf 157236471218190)) (node (lf 12819226791) (lf 141302345490593) (lf 12819226791) (lf 12819226791))) (node (node (lf 40133852209157) (lf 13490495621) (lf 16712130775) (lf 40133852209157)) (node (lf 117110136348821) (lf 16040730831) (lf 3457321) (lf 117110136348821)) (node (lf 12148056197) (lf 9224371956933029675162) (lf 3539313) (lf 12148056197)) (node (lf 1466419) (lf 129757540286628) (lf 1466419) (lf 1466419))) (node (node (lf 110512261243017) (lf 127008023060679) (lf 136905708339384) (lf 110512261243017)) (node (lf 118207768879251) (lf 123709085573321) (lf 3277117) (lf 118207768879251)) (node (lf 1333091880732508196) (lf 123709890863261) (lf 109960827043856) (lf 1333091880732508196)) (node (lf 101716973625493) (lf 9076870068535266164902) (lf 101716973625493) (lf 101716973625493)))) (node (node (node (lf 4630814725) (lf 12550824091) (lf 69826438291503) (lf 4630814725)) (node (lf 1220629) (lf 936859236700815496) (lf 17249059040) (lf 1220629)) (node (lf 828750302635262088) (lf 1531274456545771588) (lf 3342667) (lf 828750302635262088)) (node (lf 7315365933) (lf 140202833862863) (lf 1736788) (lf 7315365933))) (node (node (lf 4765048839) (lf 2621500) (lf 2056439) (lf 4765048839)) (node (lf 99516071190675) (lf 15906513101) (lf 3408153) (lf 99516071190675)) (node (lf 123705863905425) (lf 12617996332616565440534) (lf 3359079) (lf 123705863905425)) (node (lf 16040452239) (lf 141302345375905) (lf 16040452239) (lf 16040452239))) (node (node (lf 40134926016521) (lf 954875284611965060) (lf 2039929) (lf 40134926016521)) (node (lf 1677910035) (lf 16040714383) (lf 3244331) (lf 1677910035)) (node (lf 56628003282983) (lf 51133398294557) (lf 3424633) (lf 56628003282983)) (node (lf 483379) (lf 1612349146651181126) (lf 483379) (lf 483379))) (node (node (lf 112710479126669) (lf 118211393151111) (lf 17114816699) (lf 112710479126669)) (node (lf 1253401) (lf 123709085556881) (lf 3473729) (lf 1253401)) (node (lf 101716705222823) (lf 1826911) (lf 123155503644696) (lf 101716705222823)) (node (lf 846776247694688404) (lf 15638257833) (lf 846776247694688404) (lf 846776247694688404)))) (node (node (node (lf 13221568645) (lf 4094124061) (lf 139654017433774) (lf 13221568645)) (node (lf 15944596496389) (lf 647245) (lf 3227907) (lf 15944596496389)) (node (lf 121506840682645) (lf 121510330785941) (lf 3473751) (lf 121506840682645)) (node (lf 11611185293) (lf 53332690051153) (lf 136354475212896) (lf 11611185293))) (node (node (lf 11208351879) (lf 1613893) (lf 2056403) (lf 11208351879)) (node (lf 86321931657349) (lf 15906611405) (lf 3522841) (lf 86321931657349)) (node (lf 29139809902597) (lf 1108003719927611542) (lf 3309933) (lf 29139809902597)) (node (lf 401455) (lf 1153045214564843680) (lf 401455) (lf 401455))) (node (node (lf 92919001325703) (lf 47833655336967) (lf 3080313) (lf 92919001325703)) (node (lf 1677910023) (lf 6510223439) (lf 3391797) (lf 1677910023)) (node (lf 6912532487) (lf 51132995575837) (lf 3539321) (lf 6912532487)) (node (lf 102266662445202) (lf 131407277777095) (lf 102266662445202) (lf 102266662445202))) (node (node (lf 6493974569610265067656) (lf 1035945575865442438) (lf 210015244730478) (lf 6493974569610265067656)) (node (lf 153933305774088) (lf 5839167571) (lf 3178821) (lf 153933305774088)) (node (lf 6789194545579406164104) (lf 6510338135) (lf 117659019165736) (lf 6789194545579406164104)) (node (lf 170427658059798) (lf 16712016073) (lf 170427658059798) (lf 170427658059798))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcba2d6c25d065d 0x14b2130c26106f6 0x16be25c837b8ab2 0x32e065814703f1) (w 0x12022d8c2ff0661 0x1a400445b3885a 0x146c19a45b580c2 0xdfc07e84b50962)) (q (w 0x74405481e68b6f 0x114c1cd83388b73 0x16f62b3851a8b77 0x97414483350a0a) (w 0xf6c21981fe8a0b 0x17062b384e28b7f 0x3e40fe85c3896a 0x3e22e2c0a903a2))) (q (q (w 0x10fc24545c781c6 0x84c08d45c98876 0x7f22e5c1270256 0x13ac2e6c481085e) (w 0x148425584ad0ad2 0x10d419845cf8a3a 0x174e05d80088ba3 0x17561908323004e)) (q (w 0x3ac2ebc1d103f9 0x176e229833c8bb3 0xcc22eec5670ac9 0xbfc075838b0b9e) (w 0xcec21d83408bbf 0xd061c982690677 0x1786068824d0649 0x10d411280a103cd)))) (q (q (q (w 0x1796103846e8bc7 0x11742b285670aa5 0x17a606483228bcf 0x13ca2f5c40508e1) (w 0x159c29445ed8ac6 0x14ec2a6851e8bdf 0x17ce2b185188be3 0x100c1e445f58a56)) (q (w 0x17be2f7851a8bef 0x14c22fcc26f07d9 0x17f627c85fb8a66 0x137a2ffc2390746) (w 0x9bc19f46018bda 0x181612383208c07 0x181e1ca82710675 0x13c2304c56709e1))) (q (q (w 0x10f40f9460b8b82 0x183e12383268c1b 0x151a308c1d103d1 0x8ea2a3c5370ace) (w 0x3242c346138c16 0x145230bc5970c2b 0x61c15184db0a4e 0x186e227846c8c33)) (q (w 0x187605e81dd03e5 0x11ba30fc0bd0011 0x129c26e4621880a 0x158c2aa44dd830e) (w 0x184422e862389be 0x189e18383228c4b 0xda61b483710555 0x18a614c82b30535))))) (q (q (q (q (w 0xe92315c56309bd 0x18242b245f58bea 0x18b62fa831c8c13 0x18be27a85590aad) (w 0x18ce11d863188b6 0x14da31ac5f30aa9 0x136c0c345378ace 0x18de225846c89b7)) (q (w 0x18e61a482bb0555 0x8da31dc5b30661 0xda42ea463d8c16 0x346068861e8bab) (w 0x7da30fc2510555 0xad4117829d003a 0xaac0048247064e 0x18fe22383090616))) (q (q (w 0xaac0ee834b0891 0xc8c12682470012 0x18fe068863f064a 0xdc412380cd064d) (w 0xc2418582ab0012 0xdc430746418baa 0x1754307c3090556 0xad419346438186)) (q (w 0xaac2da8247053a 0xc92322c3090616 0x191632286478496 0x192606380b90011) (w 0x18040f346458c8a 0x1936036810e8c97 0xf2a327c1c70479 0x18e41914651880e)))) (q (q (q (w 0xcf43248639864a 0x10fc2494653860e 0x195615b83c88927 0xc8232bc2f90566) (w 0x18f40fd465984a2 0x13342ac84f48cb7 0x103232fc23d0cbb 0x9ac3224661857a)) (q (w 0xf32322c3e1008a 0x33c30746638496 0x6240c6863f0baa 0x183e237820702d2) (w 0x175231fc43503cd 0x1996022827b060e 0xcbc2b485590a39 0x14762ac8506865f))) (q (q (w 0xe8c14586678a5a 0x15a42ac84e68cd3 0x19ae2a8849e89cf 0x1032336c00109ae) (w 0x19be1e483cd0342 0x1442338c5590999 0x19ae15180010cd6 0x7ea339c2550cdd)) (q (w 0x6c403e467583a2 0x129625384a48cef 0x198204ac1dd0129 0xf2c0c183cd0336) (w 0x14820c1c2070292 0x19e627584a78a66 0x91624e84ff0489 0xc6227fc2a30a1e)))))) (q (q (q (q (q (w 0x11a2287c35b015a 0x19f61f0867b889a 0x18060f38601046d 0x19fe25884e30ce9) (w 0xcd2340c2e70749 0x71c11d46838cf2 0x6ac0bb81688d0b 0x19e633c81fe82ef)) (q (w 0x1a1e07181d1066a 0x3742db468986fa 0x142e299850a8b6f 0x13460b9828b09a2) (w 0x1a1a345c1c705ce 0x12bc25f468786fe 0x2346c0ff097f 0x3e224fc4a1093e))) (q (q (w 0xdec26644a181a6 0x12bc269437b874a 0x134e25784ec899b 0x77400444ed83f6) (w 0x1a46173828a8d1f 0x2a4308469380b2 0x12be25784e08d2b 0x1a3a270c66d030d)) (q (w 0x19b60fc81f3029e 0x7c347c2bd04ad 0x5240c183cb079a 0x5b61bd816c8d2f) (w 0x5b21bdc0590d15 0x15bc0e3805305da 0xb9c143416d86f6 0x135e26b81868adf)))) (q (q (q (w 0xa8a34cc43303f5 0x15342a545118a22 0x10a434dc52f0a97 0x199c143469d874a) (w 0x1ce00e80728ccf 0x7a234fc19d03e5 0x36c2e246a18152 0x127426181408b8b)) (q (w 0x1422351c0010936 0x77a284c4bb0a9a 0x142407f40918122 0x1a9e21784808d4b) (w 0x138c2b286a983f6 0x1d409545658962 0x1ab627a823a8d57 0x1a9602c86a50d21))) (q (q (w 0x1abe07f85af0749 0x170e10085c301f9 0xc5a358c5f3096d 0x126c00046b386b2) (w 0xc5434b449d893a 0x1ad62e285868d2f 0xf8413783e30d2e 0x1a5c1bd85848d2f)) (q (w 0x9bc2c6815304b2 0xd6c18c46978af2 0x13ac10046b78afa 0x38c1998521095a) (w 0x15e417f815304b2 0x133a290c6970b36 0x91424d46978a9a 0xd6c1d042458002))))) (q (q (q (q (w 0x19e633c83328937 0x17961f0844d0bc9 0x12e235cc0df01f9 0x17b428c46bb8ab2) (w 0x1466112850f047a 0xe9404b83510645 0x17b625a852901f2 0x15fe2bf837b0b11)) (q (w 0x35c06f81c30d45 0x3e407f823d001e 0x137c25c84f903d6 0x14c425484ab095a) (w 0xdec1d1852b0a5a 0xdee050822505ce 0x114226826b0c1d 0x7fa254c3e307c2))) (q (q (w 0x1612255c333086a 0x9541e644ad8bca 0x774298c0090973 0x138c28d84aa8c1f) (w 0x12c4278864e8957 0x9642bf80e30956 0x12b42f2857902a6 0x8ba28dc4a90436)) (q (w 0x146c13a83070baa 0x146e0c68189008a 0xd2c22481dd01e5 0xc9419e82bb0556) (w 0x9d418386390646 0x11406883e3089a 0xd2e014800881e7 0xc9c223830b03ee)))) (q (q (q (w 0x146c02280d10646 0x7b60f6860e8aff 0x5b404281210105 0x7b40fb813b00e6) (w 0x15fc1a883730cda 0xf8c1f0815304b2 0xe742f280d10af2 0x146c0d581b1095a)) (q (w 0x9ec16582a9054a 0x5a402284a901e6 0x14842cb80450bca 0x3ce278823a80e7) (w 0x15f2090c5210b2d 0x74432d82250baa 0x9d4183804502a6 0x1a242cd416d8242))) (q (q (w 0x9640a9857902da 0x114320827a82db 0x7b61bf83a28357 0x6ae0d5826f0cc9) (w 0x176a1f1c67f09e1 0xe8c06984a986ee 0x12b618385290bda 0x138c19e80d303fd)) (q (w 0x12b41bd84b106ee 0x16340d582e70afa 0x9641378275060e 0x7440908153089a) (w 0x1a1c2cd41218af2 0x54c12c85ab0242 0xe8a090c16d0af2 0x3f20b6c3350bde))))))) (q (q (q (q (q (q (w 0x92c19041ab8a12 0xdee3468534866b 0x1ce03981210b0d 0x11bc090c2090b0d) (w 0x12b603983e1089a 0x1fc042807705f1 0x17f41d244b18262 0x5b2284c23b09c7)) (q (w 0x15c345416d85ce 0x1fc15c82f88a37 0x7142ba407f810a 0xe7423d84968573) (w 0x72c1f1823a8a43 0x15d21f1c1310aea 0x1a2c02380570962 0x5dc0b485850362))) (q (q (w 0x9d42c6846f0416 0x11412c815304de 0x11341f08073073a 0xbfc07586788aff) (w 0x54c13586430b2e 0x15d22eac04504b2 0x146c1658047010a 0x17542c6827b0d16)) (q (w 0x5dc0b485850362 0x9640a9846f0416 0xf8403981d1008a 0x15fc2cd84ad089a) (w 0x1cc256815307c6 0xd6c2fa850e87c7 0x6bc249450f85fe 0x82c08481690646)))) (q (q (q (w 0xdcc287859708de 0xb9c15282a905a2 0xe74022858d04f6 0x14620d7c59b0afa) (w 0x71c322859705fe 0x6bc237820b0b0a 0x15f42d583e50b36 0x1cc256852107c6)) (q (w 0x192a0d7c44d07c2 0x71c2cb823d015a 0x82c08285850ca6 0x1140d7827508de) (w 0xf8c2be822503a2 0x11341f08073095a 0x11c03f8574835f 0x16140d8868b0a36))) (q (q (w 0x11bc105817702d2 0x54c13782750b1a 0x1cc1ce804504b2 0x1160d7844d07c2) (w 0x13c42b380eb0955 0x54c2c281c7047a 0x11ba03fc59b04b2 0x894022807f0416)) (q (w 0xf8422683e30afa 0x113423484ad00e6 0xc1c19e404587c2 0x158c272867480e7) (w 0x5de109822c80ff 0x8e20d7c06f022d 0x71411e41b18396 0x8e6104846e845b))))) (q (q (q (q (w 0x8021f0c14f03e9 0x137a1f1c23b0c16 0x1142d0407f80fe 0xf9633e85ab092a) (w 0x133c2a684bb01f9 0x12ae27982348927 0x5ca256c3070649 0x104423e44cf80b2)) (q (w 0x137e2ac856888fb 0x11341f983c507d9 0x14661c983388a1f 0x146e186838f0671) (w 0x11ae22683f308d5 0x11ba290c43107b5 0x15642a4456387f2 0xf6429c84230acf))) (q (q (w 0x45c00e81f48aff 0x10d419b45d5818a 0xe2c274851f0406 0xf1c0fa420381d6) (w 0x137e26f85388bcb 0xef229dc54d0a75 0xc922a6c38f06ce 0xe2c2d545ed878e)) (q (w 0x6c08845ef8b36 0xfcc23745f5822a 0x159c28345fd889a 0x183e2de85528a0f) (w 0x18e617f84590662 0x190600d801d03f1 0x18d622c86350631 0x1162321c03d07d9)))) (q (q (q (w 0x324192460f8c1e 0x192e22281f08c8b 0x7d2329c45107d9 0xc1c322465b888a) (w 0x129625280008ccb 0xa32336c3950675 0x634117467d80ae 0x19fe3048482831b)) (q (w 0x104421385070515 0x1a7c0fa450785d6 0x109c2b385568d0f 0xe542ed455788b2) (w 0x1400180f48acf 0x1a261da811681eb 0x120a27dc4fd09f5 0x156429c44df89be))) (q (q (w 0x156600f83248a73 0x1242260c4fd0981 0x19da247c48f086e 0x113c234403f807e) (w 0x24610b80908923 0x158a10bc44f08dd 0x3ac10044fd889a 0x625180008ac7)) (q (w 0x61a251c4d5030d 0x144c151418789b2 0x136628a82a289ab 0x12f2151c5170545) (w 0x158425144bd8a66 0x13162a884c48947 0x61a280c5510a01 0x150c26a41878a86)))))) (q (q (q (q (q (w 0x6293800089ab 0x60a26cc52709b1 0x182c11941838802 0x8942be45138bb2) (w 0x7540e984e08a2b 0x145e07581fc83ab 0x149e2b584d303f9 0x74422d862303cd)) (q (w 0x5240ee81f48a67 0x117431782368a87 0x15860e586328aa3 0x144a311c30b0011) (w 0x173c2d84513844a 0xc0c180866a8c5f 0x1a2e358831c8cef 0x1a3616f82e50545))) (q (q (w 0x102234fc3790741 0x7f229fc4d90a7e 0x1af606b86b183b2 0x1a7a35fc353062d) (w 0x35407c469f86a6 0x10d40fe40d58136 0x12d42f985c10632 0x1b0606d80f9096e)) (q (w 0x61e115818709dd 0x16ea115c0cf0645 0x26400044ef84d2 0x1b0e17283a48133) (w 0x7f2024c0490d71 0x17742e646b981b6 0x1b1604b83228b9b 0x802363c43307b5)))) (q (q (q (w 0x29c07f46c9834e 0x12fc2af404d809a 0x9bc1f346cb88c2 0x1b3e10d82368d9b) (w 0xdca115c3070455 0x136a368c3250576 0x5ca369c1bb0382 0x191a32ec23b0cba)) (q (w 0x19fc11d46d5817a 0x17362e085cc8cff 0x16aa131c50304c5 0x13424f43838706) (w 0xa22024c04901aa 0x134c29e404d847e 0x14f618086be8a07 0xbe235fc4fb0475))) (q (q (w 0x28c36042f98596 0x1b5e2d783a28d83 0x7f2134c2690555 0x178236cc4f10b82) (w 0x6cc0b445e1860e 0x1ab20b4c3ed07ce 0x7c14a41b38d76 0x173407946ad8536)) (q (w 0x1b6e0ad83e281e7 0x197236ec0bd0649 0x1b7400446df82b6 0x17841838271051e) (w 0x10760da841c851f 0x107a370c30f0011 0xb1c1d146e3859e 0xce2143c2db050e))))) (q (q (q (q (w 0xce2147c307051e 0x5740fd46e584b2 0x1ba61c083a28dcf 0xfa2375c3990671) (w 0x112c23d83e707ca 0xf7c169827c87cb 0x11ee2fd855c87bf 0x18da03dc07b0109)) (q (w 0xbfc31a4085892a 0x1a406281168c6b 0x141e12e85068c6f 0x1912321c03b0c85) (w 0x11ec1d145e58bca 0x1bbe17386ed88b2 0x11ba378c065022d 0xb4413e46f387fe))) (q (q (w 0x113c187833f067a 0x1bde20884828deb 0x1a6e213869b0749 0x1be60888039022d) (w 0xf7237dc65b0799 0x2fc00443dd8a8e 0x1141f44547816a 0xf141e4404587ce)) (q (w 0xc1c19f46fd87e6 0x1c0612583268dff 0x11341f983c50089 0x1c0e2f883d6808b) (w 0xc822f8c5f107b5 0xd1c18c4705860e 0x38c1994347868a 0x154a307c60f0e0f)))) (q (q (q (w 0x1c2e22e87098b82 0x1c3e0e8870d83fa 0x79a388c3c50891 0x9c191471383a2) (w 0x1a2c07c47158642 0x7cc0ee834a8d17 0x38c2eb434b83f2 0x1afe35f85228e2f)) (q (w 0x11a238cc37d0b9d 0x714289471b87fe 0x33412683268e3b 0x106c13583e68e3f) (w 0x5240fc472188a2 0x1e42e54723840a 0x1c960e2863280f3 0xcfa393c0ad03cd))) (q (q (w 0x6840a8472988aa 0x1cb603781128e57 0x1ae2301c4550c05 0x74422e855f09a6) (w 0x1cc626985168e5f 0xcfa399c40108e1 0xcf2168c33d05a2 0x74435c4735889e)) (q (w 0x1cde1fc867a8d73 0x1ce619182bb0649 0x8da368c6d10645 0x71411d473b8db2) (w 0x1cfe0ad86748e7b 0x85610c82150919 0xc9a10cc3f30cf5 0x112c234467b86d6)))))))) (q (q (q (q (q (q (q (w 0x10c19e4741892a 0x9dc19d47438672 0x113c183874284ef 0x59c16a841e8e8b) (w 0xaaa0b3c3ed07ce 0xcfc19d82cd061a 0x104227829b0c52 0x59c19d403b8076)) (q (w 0x9e41f680410cda 0x10742464167889e 0x11ba16ac44b0916 0x8940f3441d8802) (w 0x1c36217870c883f 0x9cc1e281650ca5 0x10dc21f874282cb 0x1d1e38585d88ca7))) (q (q (w 0x1cc622e87310abd 0xc8a3a4c0c90e01 0x3c413b474b8616 0x1d360d2840c84ef) (w 0xf323a7c30b0c8d 0x11d41a74751878a 0x68c20647538722 0x1d5e18687428eab)) (q (w 0x11ba388c44d0e21 0x71c213475987f6 0x143c01d81688eb7 0x1d7618786028077) (w 0xfe4137844f0075 0x7f23afc3c50077 0xc1c323476181a6 0x1d961bf83a08ec7)))) (q (q (q (w 0x189a3b3c3070669 0xc3419e47698192 0xf3439583c88ed7 0x2e43a7472b8886) (w 0x1d3e06481f48173 0x1db60a480b703e9 0x171a0cfc19f02a1 0x9e437045c78152)) (q (w 0x1b8622a833b067a 0x1dbe1b78077024d 0xaaa3b8c45107cd 0xbbe177877385ea) (w 0x38c3bac5d103f9 0x79a3bbc5bd0b82 0xc3437541d583aa 0xba41d146eb88a6))) (q (q (w 0x18161b586048ef3 0x1dee27584a70b61 0x158a3bec5d901d6 0x1b2c07c477f8c26) (w 0x16412e85b68d97 0x1d3c1e386448b6f 0x1c2e38581fa8f03 0x1b323c1c44703e9)) (q (w 0x137c1ec46cd878a 0x1b5618586d489bf 0xa72169c2d304f5 0xd643614785856e) (w 0x1e1e037810e8d87 0xd8a3c4c2cd0781 0x3bc3ae4363855a 0xb06160874c8ebb))))) (q (q (q (q (w 0x1dba39ac3070e69 0x8143b6474d826a 0x1bd600386f48edb 0xfae1f5843907dd) (w 0x2621f7c1dd0ed9 0x10f43c04099813e 0x27e104846d0876 0x7ea2a1c0bd0a85)) (q (w 0x1a641ec476d8422 0x1dbe12e83d68d33 0x3c43c0c0ef0011 0x116423d83a48f17) (w 0x1e3612e833288f7 0x2c20d4c1a90831 0x50a058c49d0966 0x31437844198322))) (q (q (w 0x3bc05b81108de3 0x121c24284488f1f 0x3ac1c5863a890f 0x1e263c483bc8f23) (w 0x1e4e0e886d90469 0x1e5601c803d0675 0x146e22a826f0a35 0xcc606e83850661)) (q (w 0x3f2386c70d08fd 0x1354292479781ba 0xcc097436386c6 0xfd43664033825a) (w 0x16341748574825b 0x1e6617384268d9b 0x1e6e0d281a30255 0x1e760788795021d)))) (q (q (q (w 0x7940f380130d45 0x22e04580b08d47 0x1e7e15f82b70775 0x19aa393c2250e4d) (w 0x31c19347a18482 0x54c1f847a3849a 0xd2c22386448f4b 0x191606486f903e6)) (q (w 0x996288850104c9 0x155a31cc0eb0c71 0x56c0b945578822 0x129420982628f4f) (w 0x1bca131c3d907b6 0x10cc3b74413889e 0x16f42ee87908f53 0x1c1a3c8c45d0aa6))) (q (q (w 0x43a3d5c1ff086a 0x1aa23d6c1310a8e 0x157c2a984d30bba 0x87411184dc8d53) (w 0x1ec6036829a8f5f 0x56c363c6c703f5 0x154c29b855f09a6 0x7c621e81f08f67)) (q (w 0x8f23dac05902e9 0x149c24141e383c6 0xdf407187190ba2 0x4ec0ba437d8822) (w 0xcbe197847c8a4f 0x15a421885390edd 0x974208847d065e 0x1260248510865f)))))) (q (q (q (q (q (w 0x11f626b8159093d 0x1292096c4550259 0x8d206cc0d901c2 0x6fc26d40e18386) (w 0x1dbe1ac83a48e33 0x38c018802f0f55 0x1ede01b84a48f57 0x5860b084a30991)) (q (w 0xf82251c4990915 0x7c08b44c9839e 0xdfc07587748f73 0x1eee10d87228eeb) (w 0x134c3bac5bd0ee9 0x1ef6230855f0aa6 0x1d823dfc0c70225 0x65c214476183a2))) (q (q (w 0x10a606e86ca832f 0xd82365c1c70c65 0x5c21b0c4d50a4a 0x10660ad87a70832) (w 0x91600882830489 0xb1c008828309fd 0x16c41a3833301f6 0xbfc18c831b055e)) (q (w 0x90c12d866a8023 0x4f411181ea84b7 0x90412f825a8507 0x86010819e84b7) (w 0x67e09e822903d5 0xcca114c0e70d61 0x36407e84a50062 0x1bea018c2ff0136)))) (q (q (q (w 0x3662c681490806 0x134c07e87ab0489 0x1c1c071855f097e 0x91622c85530b7a) (w 0x158c11487b70665 0xe241c282a301d6 0x16f42af84d304bf 0x17cc18b80150aa6)) (q (w 0x18d417f84590aaa 0x8fc04b80d8870b 0xbfc2f983170482 0x155436583850b0a) (w 0x1d4206cc63508b2 0x91418b438587ee 0x18d404d85550be6 0x1b2c2c282050af2))) (q (q (w 0x36617f845901b2 0xf3422286cf03ed 0x9042c681490806 0xc5c11f858501b2) (w 0x155404b84fb0be6 0xbfc22c86350abe 0x64411a40d98d96 0x136a0c8c1e50d46)) (q (w 0x161a122c21d0446 0x11642af84d30bb2 0x15842b640d981b2 0x135617f860e888b) (w 0x10842a283d50351 0xc6c05385630062 0x12fc2f985bd0a96 0xac415682af09a6))))) (q (q (q (q (w 0x157c2aa85530ab6 0x1354163845f06c2 0x3641a282ff0af2 0x15e405184288063) (w 0x15c2018c37f0062 0x1682051c1310ac2 0x1b2c2c241a986fe 0x186411385508563)) (q (w 0xc6c12d826502ba 0xccc01b81d70156 0x158c28b822904be 0x154c26985f30b7a) (w 0xd7c22f855f0aaa 0x4cc09b844504b7 0xe2406c834505fe 0xa342c6425f81d6))) (q (q (w 0x2c404b800d035e 0x8a418d8333006e 0x17cc2de850b0ac6 0x15542a9855d09a6) (w 0xab4157845f0abe 0x3ac07b82ff06c2 0xac412f825b040a 0xc41c481a901d6)) (q (w 0xdfc06c834505fe 0xc631c87470b0e 0x1e8201bc415084d 0x29c25240d98486) (w 0x1e4401841a98136 0x6560ca81408063 0x1c1a0d7c2af06c1 0x129c00842298be2)))) (q (q (q (w 0x139427585f3097a 0xc601885a88023 0x17e033805f0011 0xf341e581a30cc1) (w 0x8e421c818280cf 0x60e1f7805f0802 0x1d6212dc4fb0a9d 0x19c0fc425f889a)) (q (w 0x19e0a484010cb6 0xf341e580270d1d 0x10e421e81f5004f 0xc54200814908de) (w 0x10bc23f42658062 0xf2c1248754855f 0x188421c81f1079a 0xc41328149080a))) (q (q (w 0xd9c1b782aa83e3 0x7c60f8858684cb 0xc20d9c1b301f9 0x7c62c381f1040e) (w 0x134c29d87a903f9 0xb1e3c685230a3e 0x3ea199c26d0555 0xb2c13f43458096)) (q (w 0x6421c4c299053a 0x17f20c8c4fb095e 0x2a400843d58416 0x10a62ef85aa8843) (w 0x1df2222c031092a 0x7c422285a106fe 0x16b42158702888b 0x1c9a252c32f04ba))))))) (q (q (q (q (q (q (w 0x82c39944d58c56 0x111601884450af2 0x2a407180110e2d 0x1392008c1f1088a) (w 0x1dec28b41f189aa 0x8ea26ac37f088b 0x3ac26a44e58396 0x596201816489ab)) (q (w 0x6be18d81af0631 0x1292171c2e306c1 0xffc3a043618822 0x13fe02b8690894b) (w 0x1112169c2d302d1 0x11160e880eb0716 0x93e127814b0709 0x65634a81950b71))) (q (q (w 0x5421c2c6090d4d 0x6b40e645178006 0x13b20e6c0870102 0x120c26f856b0866) (w 0x13b609983c089bf 0x1c9a292c2430001 0x6fc122454583a2 0x15b605f86aa8ac7)) (q (w 0xc4a1c2c3850c01 0x8d2049c093069a 0x16c0044313870a 0xc161828330869b) (w 0x137a033c20700cd 0xe2c37b43318822 0xf6a26fc5d909ce 0xe1411b43db8a06)))) (q (q (q (w 0x8a42198678870b 0x1afc2e8422981c6 0x71c26a837f01d6 0xfcc20d83e489ab) (w 0x14ec36345ad878a 0x147e291851f09a6 0x148e0c2821d0d45 0x3e2026c2590099)) (q (w 0x9419345af8b5e 0x16c612a84b9004b 0x8ea1bdc05906f5 0x198a2b1c2370ac6) (w 0x8ea2e8c3c507ea 0x17c610f82270e32 0x136e10f822709b5 0x1c3a304c0010ac5))) (q (q (w 0x78c0ba460f81c6 0x12f434b84f903c7 0x12ee0e380fd0976 0xc8c139824d0c45) (w 0x18d61fc829b053a 0x110c18586430011 0x18d41918327003e 0x18ea31ac44d07f2)) (q (w 0x16425d44e789ce 0x13ec26681e28977 0x1a4c19683a283c7 0x12ec0f1850d0a6a) (w 0x78e02c82e7038e 0x2ca196c6d701f9 0x1862059c49d0966 0x89439d44b386ba))))) (q (q (q (q (w 0xb3c15544bb83a2 0x1d1c2cf450d8566 0x82404f84708c73 0x3ac34185d8813f) (w 0x190e2e087748c77 0x8c232dc3090891 0xa2a330c1890316 0x10c41ed41ab8356)) (q (w 0x10d40ffc67903fe 0x56c114c0e30452 0x56c12e822887b7 0x1ddc25a87968453) (w 0x12ae0e284aa8cd7 0x19aa33cc1c70a25 0xe5c1df46838716 0x1a4e26d82368d1f))) (q (q (w 0x8ea1aec35d0749 0x136434ac6930376 0x190c29487648d47 0xcbc21683608a53) (w 0xb96172835c865f 0x89e11381c10479 0xa7211ec333052d 0x30c193433387ea)) (q (w 0x13642f8823686bb 0x1bc201829c86c3 0xb941b0406f8496 0x10c419583d685cb) (w 0xd8620186628657 0xa52201c0c70e55 0x1a4a218c29d007a 0x148a04cc0f90132)))) (q (q (q (w 0x9541e7452383a6 0x78c35245f1829e 0xcac28181fc83c7 0xe5419c432b886a) (w 0x198e24a82188a07 0xce2349c0690f7d 0xfcc1f346a5860e 0x18fe31f831887cf)) (q (w 0x16142be86790b35 0x5560aa847c8cf3 0xfa41bb840f0cfd 0x19d406981530e6a) (w 0x12542cb85ab0bae 0x169c2cd83c50e4e 0x119c232857d0b42 0x1764279862b03a2))) (q (q (w 0x145411a84f10b82 0x8d427885c10e7e 0x16140908515038e 0x100c19044658416) (w 0x1e642c64403864e 0x169c022875f081e 0x13dc2e0854b0e7e 0x19e40e3823709e2)) (q (w 0x82c09085150b0a 0xf0c1e5412188ca 0x14ec0b783d90276 0x10e433743c38d2e) (w 0x8ec12d842488fb 0x7c60f885d684b7 0x140a212c44307e1 0x9d43b8450388a6)))))) (q (q (q (q (q (w 0x3407c46798836 0xf141f3400d81fa 0x1c2436443e7889a 0x138233fc63308ba) (w 0x3407e81d7005e 0x12fc33f81fd0402 0x11742af84d30d7a 0x10f42238338801b)) (q (w 0x13742a08408805f 0x10f61f983cc8813 0x71402b865f02e9 0xf761ee879889bb) (w 0x1e320b6c25d02d9 0x12d431585bd0bc6 0x138605080f9096e 0x10322a0c44f0839))) (q (q (w 0x145430045e384a2 0x4443c3820e8cbf 0x1a9e18183188d2f 0x9f2355c3770dc9) (w 0xdb419346b18596 0x1ce1ca80728d7b 0xce2115c36d0455 0x179c37b46bf889e)) (q (w 0x1b1e36c823a8bcf 0x8ec0e180db0019 0x26c05380008387 0x29e1ca86be8137) (w 0x19ba364c3f902d1 0x113436446cf87fe 0x1b5e103825e8d93 0x1d0a36cc4010cdd)))) (q (q (q (w 0x11d432d46e58726 0x195632a866e8cb7 0x31c19246fb852a 0x79c05781408e07) (w 0x74e10e81d303ca 0x79605b80c50011 0x1e241e083910ee5 0x7e2383c495077a)) (q (w 0x111c23787098bda 0x5d624981748e1f 0x12d2196c0590659 0x1c3c0f944938c86) (w 0xfcc37a44b58c1a 0x9601480248deb 0x1c3e323824b0e55 0x8b20b7c1c702dd))) (q (q (w 0x7fa174c2e909c6 0x92271c15b04ba 0x96063801d0d12 0x14620b6c37f02d9) (w 0x1cb228cc45504ea 0xc2c36e4689840a 0x49c0bb812a8dbb 0x5de16e82e2824f)) (q (w 0x10f216ec38f0ed5 0x93438142e3878a 0x1af606186bc887b 0x1c0e18580bd0645) (w 0xc034833304fd 0x1c6604285a08667 0x148419b472b8b56 0x56c101851f0a76))))) (q (q (q (q (w 0x974075838b0b0a 0x161c30b80668407 0x147e2fe85a680cf 0x1c5419283b50f71) (w 0x17f439f85a68a43 0x180229dc4f10b82 0x185c28a809703a2 0x8d2300c0c3062a)) (q (w 0x166a29dc1c70a76 0x1cac200821709be 0x137e12f85a7073a 0x45c191801f0c45) (w 0x4cc1b686bd0df2 0x161428a853a8c47 0x137e30084df0c46 0x19a29dc4fd0b4d))) (q (q (w 0x13da033c31509be 0x56c20882350786 0x1ce42d3821b0eaa 0x10ec226860d08c6) (w 0x71c18a86170e56 0xe7426f8587013e 0x1792033c0670b0a 0x44437c8009011e)) (q (w 0xc9a231c323076a 0x1d3c37c83c7076a 0x118c223830b0012 0x943c18520878f) (w 0x27c033846f078e 0xc5426f85870c2e 0x14540568312804b 0xb9c28440678afa)))) (q (q (q (w 0xc4e077833e813f 0xc5615282a906e5 0x19ea1e3c08d0ec5 0x56c34c446384a2) (w 0x92c36744df8822 0x10e621d84390c0a 0x1e6153836f00f1 0x1f2153c0bf021d)) (q (w 0x101423441b7836e 0x1486200820c8a13 0x1a62198c15b0661 0xefa29cc4d30a72) (w 0xe4c37286bf0d62 0xdec34045e5889e 0x15ac29c856886f7 0x16bc1d2453988fe))) (q (q (w 0x1bac3ab827c8ad3 0x6de16b81b68b5f 0xb5e027804b093d 0xb3c16585c90b75) (w 0x180610c82d48b93 0x1b3a302c44f0d49 0x1836323824b0886 0x1122127c24f0011)) (q (w 0x9641eb44498122 0x90c009831a87af 0x90435940138286 0x185e13c87288287) (w 0x19a2063c0c70ab1 0xcfc19e825906ee 0x1cd404680088ab3 0x64c11d408d8e8a))))))))) (q (q (q (q (q (q (q (q (w 0x13ec00686238aa2 0x189a006c4610abe 0x2361838715011a 0x15fa33dc2db0dd1) (w 0x15fe20885390856 0x1a662c2820b0af1 0x5f41f6829105c5 0x11341e283ff02f2)) (q (w 0x5cc20787a482f3 0x166a358c1c70eb6 0x53c00446b38a26 0x94c1e745318a62) (w 0x196c15546cf829e 0xdac155441b8836 0xccc0a8465b86ca 0x1ce22980728667))) (q (q (w 0x8e2372c38f077d 0x4c42b64729889e 0xc4e18783128adb 0x1e22e4c39b0b91) (w 0xab41b14079800a 0x2040d6807c855b 0x5941274081810e 0x49c0ce812a810f)) (q (w 0x1e6c09340218042 0x11142c341278582 0x6360c4818c82cb 0x3fc07e80df0351) (w 0xb843b740fd85ae 0x1ca420986f4833b 0x8440fe41a98412 0xf141fa85f8835b)))) (q (q (q (w 0xafc337421188aa 0x1d0a127c3c5064e 0x1d2a160c453072a 0x9f435f40bb8176) (w 0xbd413e42d78ca6 0xa941dc86530672 0x1bb213ec43f086e 0x1e4a176c2ed06fe)) (q (w 0x11b20e5c2250396 0x169a112c5870412 0x181435942f58dfa 0x15f417982cb0572) (w 0xad41b2836d0556 0xc1c3594327874e 0xae435e83210afa 0x1cea19cc2f70566))) (q (q (w 0x30c07583638a2a 0xc241c783230b36 0x7441de87890556 0x10de01282090b0e) (w 0x1cd42ba871d0b35 0x41409b83ad0afa 0xc9c19c84370266 0x8242c380f70d32)) (q (w 0xddc2734327804a 0x1ae407184eb094e 0x196219cc5790b0e 0x165a1d6c30706d6) (w 0xaac1d684378b8a 0x2121c7c38f0726 0x3dc0f087410a42 0x41419383be875b))))) (q (q (q (q (w 0xe5424a87350c36 0xaac23a8600888b 0xef41df82b50b92 0x6c2273c395092a) (w 0x1454393862b09e6 0x4cc09b857d0aea 0x11142cb84e70363 0x8ba222c1d10af2)) (q (w 0x110423b81f70cc2 0x344245848f0bda 0x1d14147822b07be 0x125422783070c0a) (w 0xa3e3a08587072a 0x864300843f05ad 0x1c6c16bc395092a 0xdd21efc495089e))) (q (q (w 0xa3c1ef82a50552 0x6d4330818e8883 0x1d4c245848d042a 0x113c155830d08ea) (w 0x12541ca83b90b92 0xe5410c827c836b 0x10fc3004215892a 0x29e1ca8495014e)) (q (w 0x89213ec2a505ad 0x12542278579088a 0x9f413782d485af 0xa940538395092a) (w 0xb5c1d68440814f 0xa94053821504ca 0x169c2238518814f 0x170c09d815b03ee)))) (q (q (q (w 0x1c6c2c6417582ea 0x14c0e28174842b 0x161c04282070b0a 0xaac16b80db075a) (w 0x4d408f81230aea 0xd9c15585c9077e 0xa3a029c395092a 0x14c16b8375075a)) (q (w 0x14c15483de80a7 0x169a029c0a7036a 0x2b432f40a78432 0x1b042bc822503a2) (w 0x6c208fc57d089e 0x14541c2417583a2 0x6d6075859a8363 0x166c2cb80110b09))) (q (q (w 0xcbc19582c684fb 0x1c642d584110b36 0x1882147c25f0b4e 0x9f4147858d0872) (w 0x15040da8585073a 0xdb41b141b58b0a 0x74439a808d01a6 0x1a641038587071e)) (q (w 0x161c21b8585036a 0x16140da8699040e 0xc2436280f884fb 0xeec17b82f30556) (w 0x14542cb836d026a 0x161c0e8873b0b8e 0x166c34c80e3040e 0x15d42c281b504fa)))))) (q (q (q (q (q (w 0x12f42e084f109ca 0xce42c3871709d6 0x9f42cd820b040e 0xa3e2c281b50d32) (w 0x6d434c82070d69 0x1542ba42c78b0a 0x12f41de8797026a 0x1ae431d84eb06ee)) (q (w 0x974270857d06da 0x11a42c683fb0b4e 0x125416385970a12 0x161c14785ab0896) (w 0x166c34c80e3040e 0x1562c281b504fa 0x144a09ac0590cd5 0xf042be81370572))) (q (q (w 0x165c193836b09da 0x4d42bc82250efa 0x12541cb83910556 0x6d61bb80550896) (w 0x103c19b825907cd 0x134c2b584830b66 0x8242c385d90b9e 0x177c2cb427d804a)) (q (w 0x3ac10185a704fa 0x16ac1bb805502d6 0x4d42bc41b5836a 0x4d602a8377036a) (w 0x6d602a80590d05 0x15e213ec2bf0df9 0x198c2d541b5836a 0x15e411485a7036a)))) (q (q (q (w 0x141c28f428f80aa 0x165c0428428857f 0xa3c163c209004a 0x71402b82be851f) (w 0x8a428f42bf80aa 0x86410185a685ab 0x1540b5839d08ca 0x119c09383ca8407)) (q (w 0xc8c01083bd0886 0x80c09980c306da 0x4d402a816b0412 0x161a09ac597036a) (w 0x108438b41b5851e 0x5920dac0e3036a 0x5960da8579058e 0x15e20dac2590511))) (q (q (w 0x165c09a802505aa 0x83209ac05502ca 0x169c2358165851e 0x1540b580f70452) (w 0x80e09a85ab092a 0x7442d380eb09c5 0x80c2bc82250432 0x16ac24a844b00aa)) (q (w 0x166c2258215026a 0x3ac317420380a6 0x16ac2cd85ef042b 0x186c01285970406) (w 0x1cdc37b85a6844b 0x17642c684d30ad6 0x16ac2cd85ef026a 0x89410485870406))))) (q (q (q (q (w 0x189c08483c0851f 0x179408282d08213 0xd941b582ab0a32 0x124419383ff0212) (w 0xa3c2278225060e 0xa3c099811e8213 0x47e1a881090b2e 0xdbc2be80ad0361)) (q (w 0x1b941bb83930556 0x80c2d5811f077e 0x161c0848597051e 0x12aa056c2250412) (w 0x4dc39385750c56 0x13b41e0857d0a2a 0x161c0e88055015a 0x4242cb82250412))) (q (q (w 0xddc19880a6815b 0x161c02a8175077a 0x80c2d582250412 0x15f208fc1090b2e) (w 0x1dac2a680d303e2 0x34c36341b183a2 0xbcc16582b90676 0xad41d981b10556)) (q (w 0x165c056811f074e 0x744147844f0212 0x15411282090b0e 0x1cf430585d6815b) (w 0xb2c2ba833b01a6 0x1cf42ba410985e6 0x14542b684f1023f 0x1e4c00485c10436)))) (q (q (q (w 0x34c07880ef0bae 0x15c36f82f48363 0x1e7c17b82b30aea 0xb7417782ab0b1a) (w 0xedc1d881c70362 0x2b41d58109089e 0x8542d5405780aa 0xe2c2cd80ad092a)) (q (w 0x166c05684950b56 0xafc2ba405780ae 0x18402d859b0b1a 0x17d405b80090f2a) (w 0x12542d581150222 0x4262c38209015a 0x4d4198853b0b19 0x15407885ef0b36))) (q (q (w 0x7c605684950b56 0x169c07785ef0661 0x15431b84fd0012 0x7c405684950b56) (w 0x86c39d42038412 0x175408b81cf0c82 0x166c3c78009018a 0x16ac101858d026a)) (q (w 0x7c406980ad092a 0x161c08481f18412 0x2b41d583b700ae 0x4260f8858680af) (w 0x86c09d84dd0b19 0x169c0f981f509fa 0x8240fe84df039e 0x1cf427885370b82))))))) (q (q (q (q (q (q (w 0x15405684950b56 0x42409b81010aea 0x15d2080c0d30b0e 0x4cc09b857d0396) (w 0x1ec2084c10101a6 0x1cf419b857504b2 0x16341ff859b0bde 0x15c2cd82ff026a)) (q (w 0x13c427584a700aa 0x16ac08085d70b82 0x72e05680d3092a 0x734092818b0235) (w 0x15d41b3806500ea 0x2439e81b1017e 0x13c40e580f101de 0x1e4c2e0821b0a2a))) (q (q (w 0x34c08081090bae 0x15c02a81c702d6 0x24423c87108203 0x1dc3a6812b0426) (w 0x169c05a860300e2 0xddc1d4833100ce 0xc3c168833d0556 0x1540e3816b0012)) (q (w 0x12542d5817503c2 0x113c08082dd015a 0x19c42a586b080cf 0xcc427a84f70b4e) (w 0xddc39e82eb0886 0x1e542ba833f0b1a 0x11c02d803d00c2 0xcec13a85a680ef)))) (q (q (q (w 0x172c15583a90dbe 0x6c00c846500f2 0x1dc03380050bea 0x5d402a81c7008e) (w 0xe7405684950b56 0x16227810105ba 0x660b384430c2d 0x71c2bf84070785)) (q (w 0x13a4033c41102b6 0x1e62d3873f00ef 0x2d405f80090032 0x454087846508ce) (w 0x16ac0ba810100aa 0x141ce80ad092a 0x6603482a6800b 0xa6c05a82730011))) (q (q (w 0x8200cc019021e 0xa4413582e304ca 0x64030810b0d92 0x113437983c508ca) (w 0x40402b805502d6 0x16341ff817503c2 0x16ac002859b026a 0x1e41ce80ad092a)) (q (w 0x166c09a858d07fe 0x12542d58055000a 0x137c28f4005815a 0x8ec27885c10a6e) (w 0x161c1048055038e 0x2b424a85ab000a 0x8422183ca800b 0x30c1b68323024e))))) (q (q (q (q (w 0x82423284670266 0x2b40028597004a 0x1602a816b073a 0x18d4191830905dd) (w 0x7f420782ae8033 0x54c2e085dd07d6 0x9ac11d83e309e2 0x71c1b2836b0556)) (q (w 0x142bc80e300aa 0x8609a858d07f2 0x8400c81ef0ba1 0x1402a816b041a) (w 0x19a00cc1350b1a 0x56c10084e907fe 0x38c2c680190b4e 0x142bc8055026a))) (q (q (w 0xddc06987348033 0x862e085650402 0x9600280db0af1 0x17341bb865b0119) (w 0x137c2d38519004a 0x8ec27885c10a6e 0x71c00c859b060e 0x5ac0b2401980aa)) (q (w 0x16ac029859b00aa 0xaaa02bc0050032 0xd941b582ef0d1e 0x125402b858d0e0e) (w 0x1bca02bc0190b56 0x8426540678872 0x56c28f4021899e 0x166c0e3802100f3)))) (q (q (q (w 0x16ac033858d026a 0x15e402a8057010a 0xed40464021800a 0x642364057875e) (w 0x4d42cd844f00ae 0x8a405340218042 0x16ac24a80530b36 0x142bc80550042)) (q (w 0x14e25285aa8043 0x842c680670032 0x941bb80f28033 0xec13784430d7e) (w 0x7ea010c05502d6 0x14e421783ff00ee 0x166a01dc15b0822 0xec2d380210bbe))) (q (q (w 0x1540e380190b2e 0x940d9401980a6 0x642c68059038e 0x1602a80050af2) (w 0x154c26985370b7d 0xd9419a40198abe 0x76c1f040218612 0x7e40bf8199045e)) (q (w 0x802012c0c5028e 0x7e40a9821b0c7a 0x960628147004a 0x13c42e084c903f9) (w 0x53c0fc821b0466 0x34c0128585038a 0x45c09981370aea 0x140184025818a)))))) (q (q (q (q (q (w 0xee13d81688063 0xc42d084d50b09 0x25c06086b68063 0x1561a8856c80a7) (w 0x125a008c0110061 0xc631085eb0896 0x17c08980d302d9 0x169c018858d0a86)) (q (w 0x165c00285a104be 0x8da018c2050022 0x16a402bc6310f76 0x6340c740318062) (w 0x25430e86870426 0x1752033c30b03ba 0x2203bc0c7088e 0x21636a86370df2))) (q (q (w 0x16a2048c0650699 0x8dc10d84b508c2 0x8042e084f10aa6 0x16a2053c0110b2e) (w 0x169c2fe80ad8562 0x161406980a702b6 0x29e3c5859b0062 0xc405382090159)) (q (w 0x17a2053c78b0b36 0x118a05ac30906ca 0x81415840bf8192 0x31e2d080050b52) (w 0x2b62d080050159 0x14079c5510b51 0xe4c13b834b0436 0x2b4018859b0cca)))) (q (q (q (w 0x2d405f82ab018e 0x17a018c0c90b42 0x32410281170a86 0x169c2fe80f2815b) (w 0x1b741bf823f0a0a 0x86c3c580090b36 0x34c02380770b1a 0x1be408b80850c8a)) (q (w 0x1de01880c90222 0x18642ed80d30359 0xb841bb83790706 0x8fc1d283a1050e) (w 0x1da4332830706a2 0x8ec2cd81c10376 0x134c27d85510f7a 0x15742fd850b0abe))) (q (q (w 0xc4056858508be 0x163403b82090b52 0x1c943268574810b 0x1ef42cd85e10f16) (w 0x1dc10485a9010a 0xc406480ad0b0a 0xddc2ed838280ef 0xc1c2fd83510742)) (q (w 0x117c2cd855d0ed2 0xc410485a90f7a 0x13ec048811e810b 0x118410d855f0c3a) (w 0x242056c5850aa2 0x8dc2ba821b0c3a 0x48c03340b58e7a 0x1c22033c7030c3a))))) (q (q (q (q (w 0x1da410b83070246 0x24409c86430b36 0x16a405a84f100ce 0x1dc018839d015a) (w 0x32404281130b0a 0x150c02f811280cf 0x19e03380c9040a 0x66401782f90105)) (q (w 0x1b44117807d0692 0x76c09c818d062a 0x8c1a581f50246 0x1e2c12682bb0052) (w 0x1da4332830701e2 0x414018839d0192 0x8e03b80670206 0x32401180f5014d))) (q (q (w 0x1e2c344402380ce 0x442cd80c10196 0xb92014c0230b2e 0xa42be849b0702) (w 0x13ec2a8869f0436 0x11742ae85fb0abe 0xac42c680230b2e 0xc741c080d88053)) (q (w 0xc0c1ad849b005a 0x314029857d0012 0xfbc39180970182 0x13ec34f82370436) (w 0x17ec2aa85f30abe 0x8c2cb845d0aba 0x4a2014c0290562 0xd4436680c10262)))) (q (q (q (w 0x126c1d083a30afa 0x61a017c0230b2e 0x134c11b81ad0326 0x18cc33f855f09f6) (w 0x78408e803188ba 0x7640aa406781a6 0x87c269820103fa 0x18c42a8855f044e)) (q (w 0x168203bc58508b6 0x1dc10280250052 0x2c03480670afa 0x442cd80d30f16) (w 0xa2012c0230b2e 0x60c2d44029840a 0xa42d4405780ae 0x136c2a840298306))) (q (q (w 0xe342d384d9082e 0xbf42d9847f0c2e 0x15842ba4067885a 0x16a401485a1026e) (w 0x3143c581150306 0x15c05b805f040a 0x8c2cb80110b36 0xc0418180d88053)) (q (w 0x99a02bc31d0632 0x19f414582430832 0x17e28884c50a02 0x1492034c7b30b4d) (w 0x173418d869501ca 0x3042be838d00ce 0x3c4016810f012e 0x15542f9855f09f6)))))))) (q (q (q (q (q (q (q (w 0x24422d85530bba 0xa42c287250aea 0x8c2cb80110b36 0x1634150829f000e) (w 0xd7c1ab86a280cf 0x25c06080570afa 0x15d40488067021e 0x1c2c2858d0e4a)) (q (w 0x442cd80f1005a 0x15542f9855f09f6 0x165c2d5802908b6 0x115421240578046) (w 0x56c20785a70c06 0xddc354848302a6 0x177402b82710676 0x166c078845b0aa6))) (q (q (w 0x8c2cb85850022 0x109202bc5ab0052 0x169c301845504de 0x120c0a9815b081e) (w 0x19e2a985dd0d52 0xcec12c826f00d1 0x166c012806706ee 0xa42c2845b0022)) (q (w 0x15d2033c0230b2e 0x194145806985d6 0x1b84062810f008e 0xcec12c87b30b4e) (w 0xa42c280110b36 0x8c2cb855d0a16 0x224048806880fb 0xa2c14482c501b2)))) (q (q (q (w 0x110c19f4069808e 0x43c034825907e2 0x56c20785a708aa 0x120c239803502a6) (w 0xddc24085cd0d52 0x794008859b00fa 0x142c2a985dd00ae 0xa42c2845b0aba)) (q (w 0x19c2c680230b2e 0x2c40d740578b56 0x7640ac838700ee 0x2c1648383086a) (w 0x1c342e681fd0402 0x78402b80d30f16 0x134c008859b01ee 0x17742aa85f30abe))) (q (q (w 0x16142d5845b0aa6 0x15e01185970052 0x126a00ec01d0011 0x14c2be82fd0952) (w 0x17cc008859b0182 0x11642ae85fb0aaa 0x5c2029c0230b2e 0x274055828502aa)) (q (w 0xc041a3853d0026 0x6ec26b84d9098a 0x89c34a821f05b6 0x8dc1d2819d0476) (w 0x133427d849b06b6 0x17ec2aa85f30abe 0x22a009c4590aba 0x61c0d6876d006a))))) (q (q (q (q (w 0xc640dd81c10486 0xe7c2a8823b062e 0x17cc2af84d309f6 0xa32033c4590aaa) (w 0x144406c849f00a2 0xde41c080e501d2 0x142c07b80670062 0x7842c280130aba)) (q (w 0x11642aa85f30286 0x19e01185970052 0x46416c807b025d 0x8ec01783a30372) (w 0x17ec26085510436 0x161439e85750aba 0xa422c855f09f6 0x1440da8342805f))) (q (q (w 0xe0433b82fd01b2 0x394074837700ce 0xc434f802f033a 0xa04008859b08a6) (w 0x11642ae85fb0a16 0xa42c280570026 0x4e0f080230b2e 0x1a7c16d803301b1)) (q (w 0x9641bb828b0512 0x25418985db0232 0x11c0488089061e 0x1cf42ba80530026) (w 0x1614008859b08a6 0x142c2af84c109f6 0x15c22c855d0bf6 0x4e01185970052)))) (q (q (q (w 0x1de42ba8065005d 0x1e2c2ae85fb0502 0x116400980110b36 0x1442017c0230b2e) (w 0x50c01783790702 0x56421a81d9093e 0x1e2c10081fd0016 0x442cd801301a6)) (q (w 0x17cc2af84d30b0a 0x165c01484590aaa 0x169a009c5a10046 0x16d40e2875d0f4e) (w 0x19340878575008e 0x157c266802500a6 0x1684009858d08b2 0x165c2c280110b36))) (q (q (w 0x4e02b80290046 0xbe077830f0acd 0x16d430381e5021d 0x166c02b8013005e) (w 0x9401185970022 0x86c02a8318804b 0x8d42be80b10aea 0x161407b80770e7a)) (q (w 0x75c00086d30016 0x7f40ac843503b2 0x17cc00585850402 0x157c2aa84fb09a6) (w 0x784069878b08be 0x165c008859b0052 0x13343d3400b8046 0x117c02381c70abe)))))) (q (q (q (q (q (w 0x9d40f285a7021e 0xe54014858504ee 0x15c009800b0cda 0x8c2cb80110b36) (w 0x24436780708063 0xbc014810f0f3a 0x1e7c2b38443004a 0x2c16e80310556)) (q (w 0x166c02b839508a6 0x4c01185970022 0x4540f783ce804b 0x79418d803d047e) (w 0x15542f98025012e 0x159c22182fd0cda 0xb7401882ab0f3e 0x15c1ca84530016))) (q (q (w 0x8c2cb80110b36 0x1e9a005c4610026 0x17f426685a70572 0x1b341bb83a30a6a) (w 0x11c02d85b50f2a 0x1614088811503ca 0x1e3c00285a10052 0x166c00585a90412)) (q (w 0x4e01185970022 0x1474338838100bd 0x17fc1a9835902b2 0x8b4174865d09ea) (w 0x11c320821b038a 0x45c2c685750d9a 0x1e2c0f286370de2 0x8242d0801301e2)))) (q (q (q (w 0x78400585a9000a 0x8c2cb80110b36 0x1e0a005c0290b0a 0xcf43ca830f003a) (w 0x1e0c15c85268027 0x14d412c84cd067e 0x161436683a30cd2 0x163400285a10052)) (q (w 0x41c0098377008e 0x824227800b0206 0x8c2cb80110b36 0x4c0d480908027) (w 0x165c008859b0206 0x4e2d4800b0046 0xc7410f82410811 0x13ec2f9864f044e))) (q (q (w 0xe9420a85350a56 0x71c173869d0d36 0xd6c2c685fd0b4e 0x3042be80050b42) (w 0xa42c28113012e 0x7601185970412 0x15d40e2807907c5 0x71c04f40258b52)) (q (w 0x4c42be835b005f 0x4c00e80d3004a 0x2c01485850b1a 0x16a400285a10412) (w 0x82420980230b2e 0x165c008859b0b52 0xa4158400b8046 0x36c006400b8016))))) (q (q (q (q (w 0x10540ab83d8801b 0x143c02682e28027 0x5cc3da81530276 0x7602c851d0ce2) (w 0xa540be82b707a1 0x1eb2012c2490c52 0x34c19d827100da 0x68415b83328053)) (q (w 0xb8c37e866f0df6 0xce04984488063 0x103c3ad801d0a91 0x760e382e7008a) (w 0x35415180fd0a21 0x13634f819d0cf6 0x1232029c0df0689 0x165a02ac45108ea))) (q (q (w 0x174a02bc59b0022 0xe643b5405b819a 0x2c2bc405f88a6 0x6e00d800880cb) (w 0xf1417185e30795 0x1bf2033c15107e6 0x174412581ef049e 0x9f2034c5fd07e6)) (q (w 0xf142d8867304aa 0x742c6406d87e6 0x94c155401d8b0a 0x1de00285a080e3) (w 0x2203cc4bf0941 0x6aa03dc71f0176 0x1564069832d0d56 0x1f6173805980b2)))) (q (q (q (w 0x96a041c4970431 0x17ec026408585ce 0x3dc10685fc809b 0xc1416182ac8113) (w 0x14a41bf863b03da 0x1c5c27584a70bf6 0x3e2045c0a10152 0x22e04580e30926)) (q (w 0x24604586d70b0d 0xa641f5850d0535 0x2561ea85788127 0x27637080f10011) (w 0x11341fc82390061 0xc62d6824b078a 0x145a04fc18b03bd 0x19bc01d82390816))) (q (q (w 0xfcc2d686fd05c6 0x1b8201dc44d078a 0x106a04ec09d01de 0xb4c1f2409f813e) (w 0x4c404040a1889a 0x11c2ba857d00ea 0x147434884ff0e4e 0x153c2a48259095e)) (q (w 0x1b421381690b2e 0xb9c0e381d10006 0x195c34c8587013a 0x1ca420784890b1a) (w 0x1d7c2d685fd0432 0x11341e283f3008a 0x11e03b839d012a 0x19c1288007013d))))))) (q (q (q (q (q (q (w 0xc4036803b0142 0x254226823900ae 0x1dc02283f3078a 0xe740418579008e) (w 0x1b5c3af400780ee 0xee17786ac8063 0xc62c3803100ad 0xa6415a805d05f5)) (q (w 0x1a40184047852a 0x10404940318b0e 0x7400340418072 0x161c01886d700ee) (w 0xc610e8160803b 0xb3c37186eb0555 0x940bc81630536 0x9bc3af812d0422))) (q (q (w 0x1a2a012c5fd07f2 0x22c2c7405d8152 0xd4406d805d0b22 0x92c1888033069e) (w 0x113436c82ab047e 0x12242428721004a 0x21c1fc83c507ca 0x740f08219041a)) (q (w 0x9600380f70bfa 0x9412487850df9 0x1c07b820d02f2 0x17f41fc801d03c2) (w 0x960028219092e 0x1d1439a808f0011 0x11410c84870912 0x125c18383c500da)))) (q (q (q (w 0x212019c39d0432 0x87430c853f037e 0x36c003405d8446 0xd4c33d805c80cf) (w 0x14d42dc86810d86 0x3e425b84bf0c56 0x2a4022840f00ce 0x742c680330b2e)) (q (w 0x166c03b8025000e 0x7840448006804b 0x161200ec16b003a 0x1c012801d0122) (w 0x81c2c3400780ee 0x960ad816e803b 0x8e41c480030e1d 0x1c192843b0b6a))) (q (q (w 0xe05c824b07fe 0x100a019c0c30c8d 0x8ac2c340458496 0x19e067858680bb) (w 0x1a615483990b5d 0x161a036c2e70ccd 0x7dc2c3407583ea 0x20e0fc85868103)) (q (w 0x161a042c0bd0b0d 0x5242c34087840a 0x22e0f0820e8113 0x161a047c1e102a1) (w 0x1d242c340918c96 0x2562f085868127 0x161a04fc0d10b0d 0x78434b40a18be2))))) (q (q (q (q (w 0x2ae36e8586814f 0x161a056c5310b0d 0x8c2c3400b8016 0x19603285868047) (w 0x164a022c1e10089 0x1b6a058c595000e 0x191a05ac1c701b6 0xf404f80ad0886)) (q (w 0xf60558295053a 0xd02055c30709dd 0xdac1b282ab078e 0x1e5400d40ad8ece) (w 0xc1c1258647052e 0xaac17782690726 0x2b43b3836b06ca 0x18ac2f9863e8037))) (q (q (w 0x6441118160815b 0x1a4a05bc4af0a46 0x22c08940bb81ea 0xf3c0d2802a817b) (w 0x22c05d402b829a 0xa741ff826d0012 0x16d4037824b052e 0x282045c3070172)) (q (w 0x24015808b081a 0x110c152826d0c92 0x92c05c85b5052e 0xffc18f80bc8057) (w 0xfd4183827f0086 0x16d41258297053a 0x1bc05c802b0046 0x145429985a88057)))) (q (q (q (w 0xac380835d012e 0x92c14e83ff0046 0xdca011c0b90b6a 0xffc2d4402b856a) (w 0xbbc01580450087 0x1032037c3090046 0xd842fb8145056e 0x22e01184430496)) (q (w 0x1bc06180030b51 0x1682037c08b060e 0xbc42cd857505da 0xbbc18382b50556) (w 0x28603783090046 0x4fc219801303a9 0x4e0f581e7027a 0x12ca01bc1bd006d))) (q (q (w 0xdc110847b06aa 0x152c0cf82610026 0x156c25785bd0a6e 0x168422e855f0aa6) (w 0x166c2c285a70afa 0x2404b83f5005a 0x1e8c380804506ba 0xc1c17e824b0142)) (q (w 0xc2401182ef05b2 0x4e045806f0172 0x16942cd815b0efd 0xb62c185730392) (w 0x16742d181c70aad 0xd4416c847b0b02 0xa641fa802d0946 0xb3c17882cb059a)))))) (q (w 0x185415a80030556 0xbbc04580130126 0xc2418385b50046 0x2e4125843b087e) (w 0xdac177823c8007 0x18419a824b0042 0xc21e80b90012 0x27))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,222652312633348),(1,117112149975193),(2,2040033),(3,2040039),(5,1253428),(6,991257),(8,712789),(9,123709353959577),(12,1697913689065439254),(13,123709488275657),(14,136901614182452),(18,162734633459748),(19,8560307180278673342613),(20,67103315993873461336481815),(21,1008927827197304988),(23,53332488560681),(24,252558206088528760762347610118),(25,959382182841000089),(29,8560302679977648242821),(30,8560248631284561641524),(31,13825794191),(32,70126220915305778919956615),(33,15638012024),(35,574471886228703599404045074567),(36,84628128169806164329308185),(38,15828567476470477824025),(41,1261048029516038151),(42,9445881510652762874046),(43,1753300),(44,609131486839280785675740586009),(45,117108525670534),(46,1013428127953821748),(47,140202431144086),(50,426008),(51,117108525670452),(52,9408947489558740263112),(54,1589823999675252804),(56,119860593467525),(57,1148541614467752086),(58,828760198978109492),(59,2039904),(60,238054401056788),(61,990909029500035206),(62,74356870952060642312658969),(63,20737073190),(64,846774597487591476),(65,846777896022474804),(66,117107988783156),(67,101716168220724),(68,11342749748),(70,1121518367771648213),(71,774711505958502453),(72,1022420481855488052),(74,968391031362986036),(76,96724395953033138780946438),(77,1824004580007124998),(78,1040453574142926980),(79,117107988676660),(81,8264866510883817201760),(83,74960817127884703157878837),(85,1148536116775346377),(86,15384998935372755279892),(88,116556286443604),(89,25388475337673277540712452),(90,6912548889),(91,8782535914169299502634022457196550),(92,117111478493331),(112,21475328045),(144,1157562005848293529),(182,463924093772177430),(187,3542193746401039032348),(202,93098061391700600899706884),(203,1657368647431487533),(219,16040190086),(225,21475827737),(233,93098061391703900307161128),(234,762589200042650530362150666244),(241,29319661187924842210730009),(255,3800421130838011592726),(290,222105442885678),(305,7261357683377246544928903102775300),(321,1387137825308483604),(352,1148541614467727495),(394,123160135065756),(410,120960574963913),(413,122060220711062),(436,121510330744989),(445,3579082721600297181204),(446,572013784035155993),(491,1612398075388420194),(493,463918595072925721),(494,33249260505570787199418406),(521,136903627710648),(526,136905707946153),(527,1387137825643929620),(536,1044949476249731207),(539,14227513369),(542,959382182840967301),(573,66526963794000),(574,135805256958148),(590,213856219611140),(591,218254266122244),(598,118211795779732),(599,3547445),(600,4543769842966944693432111093366920),(604,1044959372659425413),(605,3557007382),(606,3514649),(607,3547417),(616,24181209932205710035435528),(617,3547447),(619,217707194990636),(620,222657145061452),(637,3547457),(641,1148541614467727558),(645,3514697),(650,10469482549),(653,1040455223679312073),(654,3449161),(667,3383655),(674,169330495365149),(675,86321931657350),(677,3481969),(680,991292),(688,991249),(689,27114602549),(692,3579082725447514112020),(695,1477234008990990404),(731,3800466176181677662233),(733,1148536116574019782),(736,3383607),(738,5704687641),(747,20804182038),(750,3383679),(755,69827109380190),(761,3416405),(765,3514721),(772,1441181019024703492),(774,1121513418895466644),(775,66526292385817),(776,169328347742228),(777,2547760),(778,117108257234996),(780,3320765255823988736044),(783,119861063303365),(785,21475827757),(786,66524010545172),(787,120960709206164),(790,3579082728199984545812),(796,1117015859333357621),(797,51682885550133),(808,127558516768877),(810,127558517137604),(814,26391030841352),(822,1148541614467629206),(824,3449129),(826,20804182054),(828,9408884439714182652111),(832,193520556802121),(834,2621481),(838,224306882363473),(844,136901613125656),(847,193520556793941),(848,11363577184513824161817),(850,1108007568553976006),(851,1531274456545263635),(855,3579082725447514095624),(860,20804182041),(861,3449113),(865,193520556744781),(869,991273),(877,56628070391830),(883,170431214927919),(884,193520556703823),(887,66526963810377),(889,136905708085432),(895,1108003720128938134),(898,120960709206212),(901,8120582182),(905,169328817643540),(906,120960574963845),(909,140754200477897),(911,990909029500035205),(915,1387155418031472669),(919,8120606745),(920,8120885298),(925,4026941462),(927,170431214952489),(929,1108007568553951367),(931,8120885301),(944,20804984885),(945,118211795820692),(946,193520556802135),(947,120960709206217),(960,968358042658717828),(983,224854221955118)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2595842,get4 s2595842 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2595842 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x17ec2cd87650b41 0x861a8845b0aba 0xcec14b83490055 0x8403080f104e2) (w 0x10f405c80090026 0x92c0018033066a 0x8e38d85a88043 0xae01181210b51)) (q (w 0xac37984990045 0xcc009829308fa 0xcd415a80210496 0x10c14c40138006) (w 0x2401080610026 0x92c001843d0172 0x4c021829c8027 0x2e400480610042))) (q (q (w 0xe001843d0496 0x1d8c04a80850011 0x8607584ba8027 0x8e33a80350bad) (w 0x157c2ae84bf0099 0xb617381768057 0x7f406b80df0939 0x134c25781950986)) (q (w 0x140a019c45d0abe 0x744019403584de 0xde04485848067 0x1342021c41d0b09) (w 0x10042c2404582b6 0xe641cd82aa80c3 0x186434686e880df 0x1162042c2230f5e)))) (q (q (q (w 0x114c034402b8056 0x2260c281d280d3 0x11c4045c20b0b09 0x25620285848127) (w 0x1612050c3f70b09 0x1ac2c240b987fa 0x18e031858480d7 0x161205dc14b0b09)) (q (w 0x21c2c240bd82f6 0x7600e8584810f 0x23a05fc1810b09 0xdc1e6408f82d6) (w 0xf340d0808e8183 0x22c237408f8792 0x3c0f4408b889e 0x2052c0a501f6))) (q (q (w 0x1cfa04dc09b0d4e 0xcea061c1c70c26 0x34c1bb842b07ae 0x134c2eb85e708fe) (w 0x154c2ee85370abe 0x382062c41108b6 0x18404540c78446 0x1fe0ad807e8117)) (q (w 0x2841e280bb0971 0x9c401c86fe8193 0x151c20f857a8073 0x125c38d40cb812e) (w 0x23e221808e819b 0x33e30a80110b21 0x5600b80150c21 0x1cc200bc0770c71))))) (q (q (q (q (w 0xdc0438075039e 0x5c06780770b3e 0x5e03b859f0d96 0xc8203ac09508dd) (w 0x21e1ff824b011e 0x163a047c4d90ac5 0x1662015c5890056 0x8740424017802e)) (q (w 0x33e0c98196810b 0x3c180802d0519 0x54312831d0636 0x17cc2af84af015e) (w 0x117c2ae850b0aaa 0x130c04484d6802b 0x31c072849d093e 0x13ec33a815f0bae))) (q (q (w 0x1c9c00a84d30dce 0x74422f855f095e 0x15e200ac58d0b4e 0x54005802d801a) (w 0x70c03240158b2e 0x1b0c04282368113 0x17ec2af84fb0d3e 0x744373845d0aba)) (q (w 0x169c22e855f09a6 0xb7c37440858b42 0x13ec361808f015f 0x15742fd869f0abe) (w 0x15d2063c461011f 0x14542b085d70052 0x29a014c3950e26 0x115c2be81330ec2)))) (q (q (q (w 0x15142698029012e 0x214230855f095e 0x1ae42bc4015802a 0xa6230855f09a6) (w 0x22402b8597002a 0x5622c855f09f6 0xfa41f68279036d 0x188c018403f807e)) (q (w 0x8ec2a881a70046 0x157c26984fb0cea 0x2f4328403188ba 0x32c0df810d0846) (w 0x103c13c80b70962 0xfb406980e500d6 0x175c011857107d2 0xfc33a856102a6))) (q (q (w 0x12bc26981d107a6 0xf1433c83c50146 0x12bc2a2857b08a2 0x156c2a580c70aee) (w 0x54050845d0abe 0x74406d80a48047 0x11742af84af097e 0x15da011c0230066)) (q (w 0x8c0638017802e 0x183c01585988067 0xf32011c0230066 0x2ec3b0805f00e2) (w 0x157c2698579013a 0x19e4011839508c2 0x171400a83c50142 0x23c2d0402380ae)))))) (q (q (q (q (q (w 0x104004402b88ba 0xd4336803b061e 0x15c004c51b04de 0x5401180b90056) (w 0x2605c80088047 0x62c1cc823100a9 0xaf420682ab0312 0xdc1e580c10cf2)) (q (w 0x8c00a83c50142 0xae02b84570932 0x2fc0e781530e15 0x68c12b801f0102) (w 0x9c15e840d0336 0x28401b83cb079a 0x540048015078a 0x165c02b802b0046))) (q (q (w 0x1a7c02440098d96 0x562fd86c3015e 0x1e0200fc091004d 0xddc19e87430e2a) (w 0x114c23d86ef06a2 0x16841738009060e 0x15e400480030b1a 0x9140ea4023801a)) (q (w 0x243b08072804f 0x194230855f09a6 0xce397802b8046 0x15f400c815d0131) (w 0x157c25f84fb0b4e 0x17406982890096 0x157428584ad047e 0xcc04f858d08c2)))) (q (q (q (w 0x1cc16086a504b2 0x2418384530046 0x6c01140198056 0x27200cc0190012) (w 0xa400480190192 0x26365800d00ca 0x2600483950045 0x13d427c86bb0099)) (q (w 0xb9c03683a2801b 0x14d403c86fe8033 0xb9c00c83a304b2 0x74406d873a8033) (w 0x91c03784968037 0x8e227809508d2 0x64014c08b0af1 0x8fc04b80230b1a))) (q (q (w 0x234382862706ee 0x66227839d06a2 0x642cb85c50051 0x169a00cc0c30b52) (w 0x642d48023800e 0x182200cc5a900ee 0x3fc02980d7009e 0x12fc27d82e70ad2)) (q (w 0x1a82014c6810a6a 0x33c21a84c70282 0x2b42a583190136 0x14bc02584af0be6) (w 0x1abc12185350a56 0xae173862d0d02 0xce24b806108d1 0xca015c0a90055))))) (q (q (q (q (w 0xce1ce85a9089e 0x187c2b782590b75 0xa404b8325047e 0xc1c340852d0a3a) (w 0xa401585968053 0x1c01980690032 0x162014c5790b52 0xae18382e7089e)) (q (w 0xac1bd80a90b2d 0x16a400c80290af2 0x1dc2d440298b1a 0x16a2014c0290057) (w 0x1672014c0290116 0x1400380c3005e 0x6601485a90032 0x6400380c30b15))) (q (q (w 0x33200cc5a90052 0x142d48019089e 0x145400d40298b52 0x15e4055876706d2) (w 0x640148579086e 0x22c06185a68033 0x662d48019000e 0x9740e8815b03fd)) (q (w 0xa612e80448037 0x8601080190b35 0xbe225869900e9 0x24a001c0030af1) (w 0x842be4033812a 0x166c0b680228043 0x16a403b858d0032 0xd600c859b01ba)))) (q (q (q (w 0xa7419084430ca9 0x25403d80630496 0x15a416c84308077 0x92c306809700b6) (w 0xec1a88371007f 0xd404a807701c6 0x16a401080190b36 0xcc0178496806b)) (q (w 0x97431d402f8af2 0x5c1bf802f0b1a 0x16a42cd8023006a 0x9740f140238032) (w 0x163438f8086805f 0xce00385a7005e 0xd441b883ff007d 0xbc2c680210066))) (q (q (w 0x642cd80070b4e 0x642cd80dd0b52 0x9a015c02b0046 0x105405980010506) (w 0x39c03f83dd00a2 0x71c0ad80ed0052 0x169a000c2e704ba 0x47400080070036)) (q (w 0x600385a70022 0x5c00080030b19 0x166c01080230056 0x442cb80190b52) (w 0x16a400280190b36 0x2001c7470003 0xc2cd40118062 0xc00485aa8007))))))) (q (q (q (q (w 0x31400040098002 0x1a1400480030022 0x422d855f09f6 0xb4001c00b0003) (w 0x400e80428013 0xffc01c82988017 0x113c125801304e2 0xc1c03e40118002)) (q (w 0x163403b80030af2 0x16a4227800b0022 0x242d440118012 0x16ac225800a8013) (w 0x1dc00385a706fa 0xc2bc80110b36 0xc54023400b8012 0xc8412c8067013e))) (q (q (w 0x195422183db064a 0x163412583ff007a 0x166c0018579000a 0x2400385a70022) (w 0x166c2db80010016 0x1dc00185790022 0x2c00480070b4e 0x1600080648007)) (q (w 0x94219800f04c5 0x170429b867103f6 0x13c427a80e901ca 0x71c11d86db0cba) (w 0xc2cb400b82b6 0x4625e8014801f 0x4001801f0105 0x401b801d00c2)))) (q (q (w 0xc00580b08027 0x74194828108ae 0x1a12005c0010826 0x74005801109f2) (w 0x15a000c0010826 0x2400280010006 0x163400682368003 0x400280130436)) (q (w 0x1405a800f0012 0x1dc00480070b4e 0x12 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h16 h27 h28 h32 h44 h52 h56 h58 h59 h62 h64 h91 h108 h114 h120 h122 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u32 (R u27 (R u15 Z1559 15) 27) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4013 u62 62) u126 126)
  have u81 := (R (R Z4014 u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u53 := (R (R Z4158 u62 62) u126 126)
  have u117 := (R (R Z4159 u62 62) u126 126)
  have good : Claims4 f s2595842 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R u114 Z2688 114),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z401,Z1818,(R (R (R Z3234 u31 31) u59 59) u64 64),Z401⟩,⟨Z592,(R u57 Z2070 57),Z3645,Z592⟩,⟨Z1038,(R u15 Z2391 15),Z4025,Z1038⟩⟩,⟨⟨(R u65 Z67 65),Z1506,(R (R u56 (R Z2880 u52 52) 56) u64 64),(R u65 Z67 65)⟩,⟨Z471,(R u37 Z1879 37),Z3322,Z471⟩,⟨Z712,(R (R Z2164 u108 108) u122 122),Z3722,Z712⟩,⟨(R u85 Z1109 85),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z4139 u62 62) u126 126),(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1723,(R u121 Z2941 121),(R u65 Z128 65)⟩,⟨Z497,(R u101 Z1941 101),Z3467,Z497⟩,⟨(R (R Z906 u17 17) u50 50),(R Z2221 u108 108),Z3817,(R (R Z906 u17 17) u50 50)⟩,⟨(R u32 Z1193 32),(R Z2487 u108 108),(R u32 Z1193 32),(R u32 Z1193 32)⟩⟩,⟨⟨Z176,Z1782,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z176⟩,⟨Z521,Z2022,Z3570,Z521⟩,⟨(R Z959 u17 17),(R Z2353 u62 62),Z3868,(R Z959 u17 17)⟩,⟨Z1288,Z2630,Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1436,(R (R (R Z2778 u50 50) u53 53) u62 62),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z406,(R (R Z1842 u44 44) u52 52),Z3245,Z406⟩,⟨Z603,(R u121 Z2096 121),Z3656,Z603⟩,⟨(R u85 Z1060 85),(R u15 Z2400 15),Z4104,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1517,(R (R u56 (R Z2885 u52 52) 56) u64 64),(R u65 Z71 65)⟩,⟨Z475,(R u101 Z1895 101),Z3331,Z475⟩,⟨Z720,Z2170,Z3758,Z720⟩,⟨(R u21 Z1142 21),Z2464,(R (R Z4165 u62 62) u126 126),(R u21 Z1142 21)⟩⟩,⟨⟨Z149,(R u114 Z1750 114),(R (R u121 Z2945 121) u122 122),Z149⟩,⟨Z501,(R u37 Z1972 37),Z3500,Z501⟩,⟨(R u114 Z924 114),(R u101 Z2304 101),Z3828,(R u114 Z924 114)⟩,⟨(R u56 Z1201 56),(R (R u114 Z2588 114) u122 122),(R u56 Z1201 56),(R u56 Z1201 56)⟩⟩,⟨⟨Z182,Z1796,(R (R Z3099 u108 108) u122 122),Z182⟩,⟨(R u27 (R u15 Z529 15) 27),Z2029,Z3577,(R u27 (R u15 Z529 15) 27)⟩,⟨(R (R Z983 u81 81) u91 91),Z2362,Z3883,(R (R Z983 u81 81) u91 91)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2642,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1452 21),(R u56 Z2811 56),(R u1 Z39 1)⟩,⟨(R u65 Z449 65),Z1848,Z3262,(R u65 Z449 65)⟩,⟨(R Z614 u108 108),(R u121 Z2109 121),Z3665,(R Z614 u108 108)⟩,⟨(R u21 Z1077 21),Z2411,Z4115,(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1600 u79 79) u91 91) u96 96),(R u57 Z2926 57),(R u1 Z92 1)⟩,⟨Z480,(R u37 Z1913 37),Z3341,Z480⟩,⟨Z814,(R (R Z2193 u44 44) u59 59),Z3762,Z814⟩,⟨(R u85 Z1167 85),Z2475,(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩,⟨⟨Z157,(R u114 Z1755 114),(R u121 Z3036 121),Z157⟩,⟨Z505,(R u101 Z1995 101),Z3514,Z505⟩,⟨(R Z930 u81 81),Z2329,Z3854,(R Z930 u81 81)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R u114 Z2593 114) u122 122),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z190,Z1800,(R (R Z3104 u108 108) u122 122),Z190⟩,⟨Z547,Z2044,Z3614,Z547⟩,⟨(R (R Z1013 u28 28) u52 52),Z2373,Z3909,(R (R Z1013 u28 28) u52 52)⟩,⟨(R Z1336 u122 122),Z2646,(R Z1336 u122 122),(R Z1336 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1493 85),(R Z2832 u53 53),(R u65 Z62 65)⟩,⟨Z460,(R Z1868 u108 108),(R (R (R Z3316 u96 96) u120 120) u126 126),Z460⟩,⟨Z618,(R (R Z2140 u44 44) u58 58),Z3708,Z618⟩,⟨(R u85 Z1104 85),Z2420,Z4124,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z116 65),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R u121 Z2936 121),(R u65 Z116 65)⟩,⟨Z489,(R u101 Z1935 101),Z3434,Z489⟩,⟨(R (R Z827 u79 79) u96 96),(R Z2217 u108 108),Z3787,(R (R Z827 u79 79) u96 96)⟩,⟨Z1182,(R Z2482 u108 108),Z1182,Z1182⟩⟩,⟨⟨Z161,Z1765,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z161⟩,⟨Z516,Z2011,Z3522,Z516⟩,⟨(R u27 Z944 27),Z2340,Z3861,(R u27 Z944 27)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R (R Z2616 u52 52) u59 59),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨Z291,Z1811,(R (R Z3155 u117 117) u126 126),Z291⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R Z2058 u120 120),Z3618,(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨Z1023,(R u15 Z2386 15),(R (R Z3938 u62 62) u126 126),Z1023⟩,⟨(R Z1340 u122 122),Z2681,(R Z1340 u122 122),(R Z1340 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R u27 Z1367 27) u31 31) u59 59),(R u114 Z2689 114),(R u65 Z19 65)⟩,⟨Z402,Z1822,(R (R (R Z3236 u31 31) u59 59) u64 64),Z402⟩,⟨Z596,(R u57 Z2074 57),Z3651,Z596⟩,⟨Z1041,(R u15 Z2392 15),Z4031,Z1041⟩⟩,⟨⟨(R u65 Z68 65),(R u32 Z1511 32),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R u65 Z68 65)⟩,⟨Z472,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3325,Z472⟩,⟨Z713,(R (R Z2166 u108 108) u122 122),Z3724,Z713⟩,⟨(R u85 Z1111 85),(R (R (R Z2460 u16 16) u44 44) u64 64),Z4140,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1727,(R u121 Z2942 121),(R u65 Z129 65)⟩,⟨Z498,(R u37 Z1959 37),Z3488,Z498⟩,⟨(R (R Z908 u17 17) u50 50),Z2222,Z3823,(R (R Z908 u17 17) u50 50)⟩,⟨(R u56 (R u32 Z1197 32) 56),Z2488,(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨Z177,(R Z1787 u33 33),Z3083,Z177⟩,⟨(R u27 Z522 27),(R u56 Z2023 56),Z3572,(R u27 Z522 27)⟩,⟨Z969,(R Z2354 u62 62),Z3875,Z969⟩,⟨Z1305,Z2636,Z1305,Z1305⟩⟩⟩,⟨⟨⟨Z35,Z1440,(R u114 Z2798 114),Z35⟩,⟨(R u1 Z408 1),(R (R Z1843 u44 44) u52 52),Z3258,(R u1 Z408 1)⟩,⟨Z605,(R u121 Z2100 121),Z3658,Z605⟩,⟨(R u85 Z1062 85),(R u15 Z2401 15),Z4107,(R u85 Z1062 85)⟩⟩,⟨⟨Z87,(R Z1525 u62 62),(R u57 Z2923 57),Z87⟩,⟨Z477,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3333,Z477⟩,⟨Z723,Z2181,Z3759,Z723⟩,⟨(R u85 Z1156 85),Z2469,(R (R Z4167 u62 62) u126 126),(R u85 Z1156 85)⟩⟩,⟨⟨Z150,(R u114 Z1752 114),(R u121 Z3026 121),Z150⟩,⟨Z502,(R u101 Z1985 101),Z3508,Z502⟩,⟨(R u114 Z925 114),(R u101 Z2310 101),Z3829,(R u114 Z925 114)⟩,⟨(R u56 (R u32 Z1202 32) 56),(R (R u114 Z2589 114) u122 122),(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨Z184,Z1797,(R Z3100 u122 122),Z184⟩,⟨(R u27 (R u15 Z531 15) 27),(R u56 Z2030 56),Z3578,(R u27 (R u15 Z531 15) 27)⟩,⟨Z989,Z2366,Z3886,Z989⟩,⟨(R (R Z1314 u28 28) u58 58),Z2643,(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1481 85),(R u56 Z2812 56),(R u1 Z43 1)⟩,⟨(R u65 Z450 65),Z1850,Z3263,(R u65 Z450 65)⟩,⟨(R Z615 u108 108),(R Z2112 u97 97),Z3666,(R Z615 u108 108)⟩,⟨(R u21 Z1078 21),Z2413,Z4117,(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z99 1),(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),(R u57 Z2927 57),(R u1 Z99 1)⟩,⟨Z481,(R u101 Z1932 101),Z3412,Z481⟩,⟨Z816,(R (R Z2194 u44 44) u59 59),Z3763,Z816⟩,⟨(R u85 Z1168 85),Z2476,(R u85 Z1168 85),(R u85 Z1168 85)⟩⟩,⟨⟨Z158,(R u114 Z1757 114),(R u121 Z3037 121),Z158⟩,⟨Z512,(R u101 Z1996 101),Z3515,Z512⟩,⟨Z936,Z2330,Z3858,Z936⟩,⟨(R u57 Z1242 57),Z2594,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨Z191,Z1801,(R u57 Z3117 57),Z191⟩,⟨(R (R Z559 u79 79) u91 91),Z2046,Z3615,(R (R Z559 u79 79) u91 91)⟩,⟨(R (R Z1014 u28 28) u52 52),(R Z2379 u126 126),Z3915,(R (R Z1014 u28 28) u52 52)⟩,⟨(R Z1337 u122 122),(R u114 Z2675 114),(R Z1337 u122 122),(R Z1337 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1500,Z2849,(R u65 Z63 65)⟩,⟨Z463,(R Z1869 u108 108),Z3317,Z463⟩,⟨(R (R Z670 u69 69) u79 79),(R (R Z2141 u44 44) u58 58),Z3716,(R (R Z670 u69 69) u79 79)⟩,⟨(R u85 Z1106 85),Z2425,(R (R Z4131 u62 62) u126 126),(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z117 65),(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),(R u121 Z2937 121),(R u65 Z117 65)⟩,⟨Z492,(R u101 Z1936 101),Z3436,Z492⟩,⟨Z883,(R Z2218 u108 108),Z3789,Z883⟩,⟨(R u32 Z1187 32),(R Z2483 u108 108),(R u32 Z1187 32),(R u32 Z1187 32)⟩⟩,⟨⟨Z172,Z1770,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z172⟩,⟨(R u27 (R u15 Z518 15) 27),Z2016,Z3524,(R u27 (R u15 Z518 15) 27)⟩,⟨(R u27 Z945 27),Z2342,Z3862,(R u27 Z945 27)⟩,⟨(R u121 Z1268 121),(R (R Z2618 u52 52) u59 59),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨Z300,(R Z1813 u97 97),Z3211,Z300⟩,⟨(R (R Z589 u28 28) u44 44),(R Z2061 u120 120),Z3619,(R (R Z589 u28 28) u44 44)⟩,⟨Z1026,Z2387,Z3952,Z1026⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z2682,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1434,Z2693,(R u65 Z21 65)⟩,⟨Z404,Z1831,Z3239,Z404⟩,⟨Z597,(R u57 Z2076 57),Z3652,Z597⟩,⟨(R u21 Z1046 21),(R u15 Z2395 15),(R (R Z4032 u62 62) u126 126),(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z69 65),(R u32 Z1512 32),(R (R u56 Z2883 56) u64 64),(R u65 Z69 65)⟩,⟨Z473,(R u101 Z1889 101),Z3327,Z473⟩,⟨Z718,(R (R Z2167 u108 108) u122 122),Z3746,Z718⟩,⟨(R u85 Z1112 85),(R (R (R Z2461 u16 16) u44 44) u64 64),Z4151,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1735 u33 33) u50 50),(R u121 Z2943 121),(R u65 Z130 65)⟩,⟨Z499,(R u37 Z1961 37),Z3491,Z499⟩,⟨(R u114 Z922 114),(R u37 Z2278 37),Z3825,(R u114 Z922 114)⟩,⟨(R u32 Z1199 32),(R u121 (R u114 Z2516 114) 121),(R u32 Z1199 32),(R u32 Z1199 32)⟩⟩,⟨⟨Z178,(R Z1788 u33 33),Z3085,Z178⟩,⟨(R u27 (R u15 Z524 15) 27),(R u56 Z2025 56),Z3574,(R u27 (R u15 Z524 15) 27)⟩,⟨Z972,Z2356,Z3880,Z972⟩,⟨(R (R Z1310 u28 28) u58 58),Z2639,(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1441 u91 91) u96 96),(R (R (R Z2803 u117 117) u120 120) u126 126),(R u1 Z37 1)⟩,⟨(R u65 Z434 65),(R (R Z1844 u44 44) u52 52),Z3260,(R u65 Z434 65)⟩,⟨Z612,(R u121 Z2102 121),Z3660,Z612⟩,⟨(R u85 Z1066 85),(R u15 Z2402 15),(R (R Z4112 u62 62) u126 126),(R u85 Z1066 85)⟩⟩,⟨⟨Z88,(R (R Z1548 u96 96) u126 126),(R u57 Z2924 57),Z88⟩,⟨Z478,(R u37 Z1907 37),Z3337,Z478⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),Z2188,Z3760,(R (R (R u15 Z747 15) u16 16) u31 31)⟩,⟨(R u85 Z1158 85),Z2470,(R u85 Z1158 85),(R u85 Z1158 85)⟩⟩,⟨⟨Z155,Z1753,(R u121 Z3027 121),Z155⟩,⟨Z503,(R u101 Z1986 101),Z3510,Z503⟩,⟨(R u114 Z928 114),(R u101 Z2320 101),Z3830,(R u114 Z928 114)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R u114 Z2591 114) u122 122),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨Z185,Z1798,(R (R Z3101 u108 108) u122 122),Z185⟩,⟨(R u27 Z532 27),(R u56 Z2031 56),Z3579,(R u27 Z532 27)⟩,⟨(R Z1010 u28 28),Z2368,Z3896,(R Z1010 u28 28)⟩,⟨Z1316,Z2644,Z1316,Z1316⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1487 85),(R u56 Z2813 56),(R u1 Z44 1)⟩,⟨Z455,(R Z1865 u108 108),Z3296,Z455⟩,⟨(R Z616 u108 108),Z2117,Z3668,(R Z616 u108 108)⟩,⟨(R u21 Z1081 21),Z2414,Z4121,(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z102 1),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R u57 Z2928 57),(R u1 Z102 1)⟩,⟨Z486,(R u101 Z1933 101),Z3432,Z486⟩,⟨Z818,(R (R Z2195 u44 44) u59 59),Z3764,Z818⟩,⟨(R u85 Z1170 85),Z2477,(R u85 Z1170 85),(R u85 Z1170 85)⟩⟩,⟨⟨Z159,(R u114 Z1758 114),(R u121 Z3039 121),Z159⟩,⟨(R u15 Z513 15),(R u101 Z1998 101),Z3519,(R u15 Z513 15)⟩,⟨(R u27 Z941 27),Z2333,Z3859,(R u27 Z941 27)⟩,⟨(R u57 Z1245 57),Z2613,(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨Z284,Z1808,(R u121 Z3143 121),Z284⟩,⟨(R (R Z564 u79 79) u91 91),Z2048,Z3616,(R (R Z564 u79 79) u91 91)⟩,⟨(R (R Z1015 u28 28) u52 52),(R Z2380 u126 126),(R (R Z3916 u62 62) u126 126),(R (R Z1015 u28 28) u52 52)⟩,⟨(R Z1338 u122 122),(R u114 Z2676 114),(R Z1338 u122 122),(R Z1338 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u32 Z1501 32),(R (R Z2855 u117 117) u120 120),(R u65 Z64 65)⟩,⟨Z466,(R Z1870 u108 108),Z3318,Z466⟩,⟨Z671,(R (R Z2143 u44 44) u58 58),Z3719,Z671⟩,⟨(R u85 Z1107 85),Z2435,Z4134,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z118 65),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u121 Z2938 121),(R u65 Z118 65)⟩,⟨Z495,(R u101 Z1937 101),Z3437,Z495⟩,⟨Z894,(R Z2219 u108 108),Z3792,Z894⟩,⟨(R u56 Z1189 56),(R Z2484 u108 108),(R u56 Z1189 56),(R u56 Z1189 56)⟩⟩,⟨⟨Z174,Z1773,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z174⟩,⟨(R u15 Z519 15),(R u56 Z2017 56),Z3525,(R u15 Z519 15)⟩,⟨(R u27 Z954 27),Z2344,Z3863,(R u27 Z954 27)⟩,⟨(R u121 Z1271 121),(R (R Z2619 u52 52) u59 59),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R Z1814 u97 97),(R (R Z3232 u59 59) u64 64),(R (R Z352 u69 69) u79 79)⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z2064,Z3620,(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨Z1029,Z2388,(R (R Z3959 u62 62) u126 126),Z1029⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),Z2683,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1435,Z2753,(R u65 Z25 65)⟩,⟨Z405,(R (R Z1839 u44 44) u52 52),Z3242,Z405⟩,⟨Z602,(R u121 Z2093 121),Z3654,Z602⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u15 Z2398 15),(R (R Z4048 u62 62) u126 126),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z70 65),(R u32 Z1514 32),(R (R u56 (R Z2884 u52 52) 56) u64 64),(R u65 Z70 65)⟩,⟨Z474,(R u101 Z1891 101),Z3328,Z474⟩,⟨Z719,(R (R Z2169 u108 108) u122 122),Z3756,Z719⟩,⟨(R u21 Z1130 21),Z2463,(R (R Z4152 u62 62) u126 126),(R u21 Z1130 21)⟩⟩,⟨⟨Z141,Z1749,(R u121 Z2944 121),Z141⟩,⟨Z500,(R u37 Z1969 37),Z3495,Z500⟩,⟨Z923,(R u37 Z2287 37),Z3826,Z923⟩,⟨(R u56 (R u32 Z1200 32) 56),(R u114 Z2583 114),(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨Z181,(R Z1791 u33 33),Z3096,Z181⟩,⟨(R u27 Z528 27),(R u56 Z2028 56),Z3575,(R u27 Z528 27)⟩,⟨Z981,Z2359,Z3881,Z981⟩,⟨(R (R Z1311 u28 28) u58 58),Z2641,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1442 u91 91) u96 96),Z2806,(R u1 Z38 1)⟩,⟨(R u65 Z446 65),Z1847,Z3261,(R u65 Z446 65)⟩,⟨(R Z613 u108 108),(R u121 Z2106 121),Z3661,(R Z613 u108 108)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2409,Z4114,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1550 u96 96) u126 126),(R u57 Z2925 57),(R u1 Z91 1)⟩,⟨Z479,(R u37 Z1910 37),Z3339,Z479⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),(R (R Z2191 u44 44) u59 59),Z3761,(R (R (R u15 Z748 15) u16 16) u31 31)⟩,⟨(R u85 Z1166 85),Z2471,(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨Z156,(R u114 Z1754 114),(R u121 Z3028 121),Z156⟩,⟨Z504,(R u101 Z1987 101),Z3512,Z504⟩,⟨(R u114 Z929 114),Z2325,Z3832,(R u114 Z929 114)⟩,⟨Z1235,(R (R u114 Z2592 114) u122 122),Z1235,Z1235⟩⟩,⟨⟨Z187,Z1799,(R (R Z3102 u108 108) u122 122),Z187⟩,⟨Z542,Z2042,Z3602,Z542⟩,⟨(R (R Z1011 u28 28) u52 52),Z2370,Z3906,(R (R Z1011 u28 28) u52 52)⟩,⟨Z1328,Z2645,Z1328,Z1328⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1490 85),Z2824,(R u1 Z45 1)⟩,⟨Z459,(R Z1866 u108 108),(R (R (R Z3314 u96 96) u120 120) u126 126),Z459⟩,⟨(R Z617 u108 108),(R (R Z2138 u44 44) u58 58),Z3670,(R Z617 u108 108)⟩,⟨(R u21 Z1085 21),Z2416,(R (R Z4122 u62 62) u126 126),(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z104 1),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),(R u121 Z2935 121),(R u1 Z104 1)⟩,⟨Z488,(R u101 Z1934 101),Z3433,Z488⟩,⟨Z821,(R Z2196 u59 59),Z3784,Z821⟩,⟨(R u85 Z1171 85),Z2481,(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩,⟨⟨Z160,(R Z1760 u97 97),Z3052,Z160⟩,⟨(R u27 Z515 27),(R u101 Z2000 101),Z3521,(R u27 Z515 27)⟩,⟨Z943,Z2336,Z3860,Z943⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z2615 u52 52) u59 59),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨Z288,Z1809,(R u121 Z3144 121),Z288⟩,⟨Z565,Z2052,Z3617,Z565⟩,⟨Z1020,Z2382,Z3931,Z1020⟩,⟨(R Z1339 u122 122),(R u114 Z2677 114),(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u32 Z1503 32),(R (R Z2856 u117 117) u120 120),(R u65 Z65 65)⟩,⟨Z470,(R u37 Z1873 37),Z3321,Z470⟩,⟨Z710,Z2150,Z3721,Z710⟩,⟨(R u85 Z1108 85),Z2437,Z4138,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1712,(R u121 Z2940 121),(R u65 Z126 65)⟩,⟨Z496,(R u101 Z1939 101),Z3439,Z496⟩,⟨Z897,(R Z2220 u108 108),Z3816,Z897⟩,⟨(R u56 (R u32 Z1191 32) 56),(R Z2486 u108 108),(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨Z175,Z1774,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z175⟩,⟨(R u27 Z520 27),(R u56 Z2019 56),Z3564,(R u27 Z520 27)⟩,⟨(R u27 Z956 27),Z2347,Z3864,(R u27 Z956 27)⟩,⟨(R (R Z1282 u81 81) u91 91),Z2626,(R (R Z1282 u81 81) u91 91),(R (R Z1282 u81 81) u91 91)⟩⟩,⟨⟨Z400,(R Z1817 u97 97),(R (R (R Z3233 u31 31) u59 59) u64 64),Z400⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u57 Z2067 57),Z3632,(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨Z1036,(R u15 Z2389 15),Z4024,Z1036⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),(R u114 Z2687 114),(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
