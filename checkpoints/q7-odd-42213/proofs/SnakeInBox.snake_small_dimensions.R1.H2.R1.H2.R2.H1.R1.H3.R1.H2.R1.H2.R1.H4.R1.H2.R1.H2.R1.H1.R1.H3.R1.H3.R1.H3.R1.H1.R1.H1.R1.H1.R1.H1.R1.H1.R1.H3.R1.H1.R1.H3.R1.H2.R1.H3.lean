import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2689477 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14227767331) (lf 57349) (lf 57349)) (lf 96218610196615) (lf 4765294601) (lf 7584161893)) (node (node (lf 9887797121270329483268) (lf 14362001475) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12819243183) (lf 7583965263) (lf 132507057660081)) (node (lf 954862087519248516) (lf 105015642841239) (lf 1794139) (lf 3293443)) (node (lf 6375612439) (lf 106115691405495) (lf 53332622934096) (lf 3219847))) (node (node (node (lf 873787397950718084) (lf 12080971828) (lf 873787397950718084) (lf 873787397950718084)) (lf 1044931881915957412) (lf 1695949) (lf 1007723)) (node (node (lf 7674638256168252833928) (lf 125358553464916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783081) (lf 132506252353681) (lf 2056439)) (node (lf 47832446984199) (lf 16845873339) (lf 53332555817045) (lf 3326247)) (node (lf 6510092321) (lf 869299194305052832) (lf 9445746397716005126304) (lf 9664552976))) (node (node (node (lf 13221666949) (lf 13087703092) (lf 13221666949) (lf 13221666949)) (lf 1925295) (lf 5167947789) (lf 15906676909)) (node (node (lf 7748434236364146507923) (lf 126459138850916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1466419) (lf 51132995510293) (lf 1007675)) (node (lf 10404369013426366930962) (lf 106115557187765) (lf 123709890928797) (lf 3162439)) (node (lf 1335331) (lf 5704884293) (lf 486445941139210276) (lf 15435874328))) (node (node (node (lf 13355835527) (lf 126456051843126) (lf 13355835527) (lf 13355835527)) (lf 11611185293) (lf 6375989319) (lf 131407143362735)) (node (lf 46732801187861) (lf 32988906012708) (lf 51682885648406) (lf 8188182622)) (node (lf 88521223397525) (lf 7084401006900703232156) (lf 6510338127) (lf 3195235)) (node (lf 95119098552453) (lf 1630279) (lf 131407277777095) (lf 126454307012636)))) (node (node (node (node (lf 548871) (lf 15033172003) (lf 548871) (lf 548871)) (lf 127004935774343) (lf 7047094281) (lf 132506789404901)) (node (node (lf 95118293049477) (lf 15301640259) (lf 95118293049477) (lf 95118293049477)) (lf 11745419407) (lf 62128917192781) (lf 9445818464107210014896)) (node (lf 47830433718291) (lf 1107989974220161190) (lf 6376087635) (lf 3244301)) (node (lf 6375858199) (lf 35738356260897) (lf 123710025212065) (lf 10939924496))) (node (node (node (lf 4630585349) (lf 1597608) (lf 4630585349) (lf 4630585349)) (lf 1044931881915941000) (lf 1695939) (lf 2056427)) (node (node (lf 5570207763) (lf 131955623329876) (lf 5570207763) (lf 5570207763)) (lf 132503030849681) (lf 1728595) (lf 2056419)) (node (lf 117657878806662) (lf 16845856923) (lf 53332555767837) (lf 3260715)) (node (lf 35736342732817) (lf 1153027620231053472) (lf 6913040483) (lf 286744))) (node (node (node (lf 1543577607) (lf 125356405981236) (lf 1543577607) (lf 1543577607)) (lf 1417261) (lf 14832771277) (lf 1957999)) (node (node (lf 46730922074131) (lf 15435915366) (lf 46730922074131) (lf 46730922074131)) (lf 3959873587) (lf 50583239688212) (lf 17249034461)) (node (lf 119859250954395) (lf 12685107381) (lf 121510330736797) (lf 3162443)) (node (lf 811043) (lf 6778560517) (lf 130307497435301) (lf 10469269532))) (node (node (node (lf 1122313) (lf 12885450816) (lf 1122313) (lf 1122313)) (lf 8707709976289488437388) (lf 7449731087) (lf 62129856946257)) (node (lf 83418980840616371454885892) (lf 32988905898004) (lf 119311441649815) (lf 67077592039486)) (node (lf 103914654638229) (lf 4362592315) (lf 778331) (lf 3195245)) (node (lf 125905424130181) (lf 6912925767) (lf 9076870068535266394278) (lf 1376291)))) (node (node (node (node (lf 1204357) (lf 15435874339) (lf 1204357) (lf 1204357)) (lf 127005875298439) (lf 57179973926920) (lf 131957033582820)) (node (node (lf 113261375774854) (lf 876611) (lf 113261375774854) (lf 113261375774854)) (lf 1450033) (lf 62128917192721) (lf 9445818463007429755056)) (node (lf 30238247673863) (lf 9076653868811560468630) (lf 14832853147) (lf 3293467)) (node (lf 2214830105) (lf 35738289045536) (lf 123709890961617) (lf 105562780467216))) (node (node (node (lf 9463472261) (lf 15302197348) (lf 9463472261) (lf 9463472261)) (lf 483375) (lf 1925339) (lf 13429734148749316948012)) (node (node (lf 10134659219) (lf 14362173526) (lf 10134659219) (lf 10134659219)) (lf 106114751766673) (lf 6107619411) (lf 1859763)) (node (lf 18143619751945) (lf 35738222026781) (lf 12839352759550854397980) (lf 3211569)) (node (lf 53328528744465) (lf 581699) (lf 1876069) (lf 12214255640))) (node (node (node (lf 4764917767) (lf 131953475846196) (lf 4764917767) (lf 4764917767)) (lf 4094009381) (lf 13758931085) (lf 7584211023)) (node (node (lf 15944596496389) (lf 16108052592) (lf 15944596496389) (lf 15944596496389)) (lf 12148170899) (lf 990910679573217476) (lf 17248788669)) (node (lf 33537319477275) (lf 12953559221) (lf 1826911) (lf 3293515)) (node (lf 1859747) (lf 97926681115943859833552900) (lf 1062975421309026468) (lf 100066027552796))) (node (node (node (lf 1677860873) (lf 123158187999296) (lf 1677860873) (lf 1677860873)) (lf 7449485359) (lf 16040730831) (lf 508967238281003088)) (node (lf 99516339626117) (lf 99517749035156) (lf 9076798002144061571222) (lf 141303419248833)) (node (lf 8117414157133615939732) (lf 4362592303) (lf 123710025195735) (lf 3342701)) (node (lf 8412490009117514285188) (lf 98531217821735768159698950) (lf 9076870067985174806694) (lf 12214255651)))) (node (node (node (node (lf 1335431) (lf 1335403) (lf 1335431) (lf 1335431)) (lf 97318121824421) (lf 745549) (lf 1925227)) (node (node (lf 6493974569610265067656) (lf 16107044931) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62126769446957) (lf 132505178595473) (lf 811091)) (node (lf 5838659603) (lf 8254890043) (lf 14698569883) (lf 3326245)) (node (lf 4362346521) (lf 141300197744817) (lf 141302345441489) (lf 117657408552976))) (node (node (node (lf 10000375941) (lf 16107503728) (lf 10000375941) (lf 10000375941)) (lf 1417379) (lf 6241787981) (lf 132507057823917)) (node (node (lf 10403111059) (lf 126458870415456) (lf 10403111059) (lf 10403111059)) (lf 132504104607913) (lf 14295916691) (lf 16577781943)) (node (lf 17593863946248) (lf 35738221912093) (lf 14832853205) (lf 3309885)) (node (lf 123708011454621) (lf 1630403) (lf 486445941139456068) (lf 14227767320))) (node (node (node (lf 11208302727) (lf 116560447045686) (lf 11208302727) (lf 11208302727)) (lf 11879686309) (lf 1695823) (lf 110620845065368920025317422)) (node (lf 46730922074117) (lf 1482805) (lf 990910679573102740) (lf 140754267373756)) (node (lf 51131384602653) (lf 103915996946589) (lf 53332690001999) (lf 3244381)) (node (lf 55528894275589) (lf 125908377182341) (lf 495453140528414790) (lf 116558702215196))) (node (node (node (lf 79174032212100) (lf 15772155968) (lf 79174032212100) (lf 79174032212100)) (lf 4228243471) (lf 13893165199) (lf 141303419363565)) (node (lf 810733704834072708) (lf 34088551858214) (lf 123709622509781) (lf 3195139)) (node (lf 2214813719) (lf 516155) (lf 1843297) (lf 3309935)) (node (lf 56628540137479) (lf 127008023044231) (lf 7047274597) (lf 548899))))) (node (node (node (node (node (lf 548869) (lf 14228414548) (lf 548869) (lf 548869)) (lf 127005338443943) (lf 7047094343) (lf 7584161893)) (node (node (lf 86321394720901) (lf 14362894422) (lf 86321394720901) (lf 86321394720901)) (lf 11879702671) (lf 62128917192783) (lf 141303419314353)) (node (lf 1237015) (lf 105015642742935) (lf 6376104027) (lf 3326211)) (node (lf 6375858209) (lf 106115691372719) (lf 53332622934048) (lf 9663873040))) (node (node (node (lf 1089541) (lf 12215189558) (lf 1089541) (lf 1089541)) (lf 8560081976655523119240) (lf 1679555) (lf 1941739)) (node (node (lf 1204243) (lf 126458065109076) (lf 1204243) (lf 1204243)) (lf 132503030849705) (lf 1080987069898670284) (lf 2023651)) (node (lf 118209782145171) (lf 12819325083) (lf 53332555816989) (lf 3162411)) (node (lf 18143888220177) (lf 1153027620231151792) (lf 9445746397715736690848) (lf 15771762704))) (node (node (node (lf 13221798021) (lf 116560312827956) (lf 13221798021) (lf 13221798021)) (lf 1532067) (lf 7315628109) (lf 130307497500845)) (node (node (lf 1220629) (lf 15301697636) (lf 1220629) (lf 1220629)) (lf 3691421747) (lf 50583239802948) (lf 2056411)) (node (lf 120409073868947) (lf 106115557187741) (lf 15101305037) (lf 3211591)) (node (lf 303139) (lf 6778626117) (lf 130307766132933) (lf 876568))) (node (node (node (lf 11208417415) (lf 12214689846) (lf 11208417415) (lf 11208417415)) (lf 15906218149) (lf 7449731143) (lf 1080995317913600174)) (node (lf 46732801122309) (lf 32988906012692) (lf 47834259308566) (lf 8188182590)) (node (lf 103914654638235) (lf 1564735) (lf 794719) (lf 3228003)) (node (lf 125905692598437) (lf 5839118407) (lf 128108608413863) (lf 10469859356)))) (node (node (node (node (lf 548883) (lf 15033720928) (lf 548883) (lf 548883)) (lf 100617059360903) (lf 57179973926980) (lf 128108608659625)) (node (node (lf 918828891648401540) (lf 15302418532) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040452263) (lf 7584096337) (lf 8892402629997261095088)) (node (lf 1677910023) (lf 1107989974220161174) (lf 4501428942933745877018) (lf 3211535)) (node (lf 279240770828025870) (lf 35738221944865) (lf 141302345490649) (lf 11275468816))) (node (node (node (lf 2483200005) (lf 14228455508) (lf 2483200005) (lf 2483200005)) (lf 385069) (lf 1794255) (lf 1941613)) (node (node (lf 1812127763) (lf 123159664394326) (lf 1812127763) (lf 1812127763)) (lf 106114751766697) (lf 5839167571) (lf 2056403)) (node (lf 18143619768341) (lf 9224227824150620029082) (lf 53332555702301) (lf 3309867)) (node (lf 53328528777233) (lf 1153027620096835744) (lf 106993846205060452603936802) (lf 1335320))) (node (node (node (lf 2617319431) (lf 126455917625396) (lf 2617319431) (lf 2617319431)) (lf 3288703013) (lf 15906513101) (lf 7584211047)) (node (node (lf 29139004465171) (lf 15772467302) (lf 29139004465171) (lf 29139004465171)) (lf 3691405331) (lf 117112149942421) (lf 17249034429)) (node (lf 981886983818403986) (lf 12685107357) (lf 14832803997) (lf 3195211)) (node (lf 1351843) (lf 55531042086981) (lf 1062977070778040516) (lf 10940022812))) (node (node (node (lf 1677795335) (lf 13087801408) (lf 1677795335) (lf 1677795335)) (lf 1433647) (lf 4058707078566841466894) (lf 62129856946225)) (node (lf 99516339626131) (lf 103915996881045) (lf 122609976533143) (lf 17248952545)) (node (lf 121506840682645) (lf 35738356211759) (lf 6376054863) (lf 3244397)) (node (lf 125906229502117) (lf 5839052807) (lf 8781695141208057757862) (lf 1376419)))) (node (node (node (node (lf 1335429) (lf 15436374118) (lf 1335429) (lf 1335429)) (lf 6715398561535624495238) (lf 57179973910536) (lf 128108541542568)) (node (node (lf 1187857) (lf 1925187) (lf 1187857) (lf 1187857)) (lf 35737416622097) (lf 101553901350691461298487312) (lf 1007715)) (node (lf 47830433718279) (lf 1531963) (lf 14967070931) (lf 3178789)) (node (lf 4362346525) (lf 35738154827808) (lf 141302345474265) (lf 9664225296))) (node (node (node (lf 10000343173) (lf 15436415078) (lf 10000343173) (lf 10000343173)) (lf 483363) (lf 1053962173398220994) (lf 13429720636300764741676)) (node (node (lf 10403094675) (lf 15772336214) (lf 10403094675) (lf 10403094675)) (lf 132504104607917) (lf 5839151123) (lf 1728691)) (node (lf 144128933447761928) (lf 33539064504349) (lf 123709890978005) (lf 3244337)) (node (lf 53330676293657) (lf 680003) (lf 59930162520101) (lf 12885426200))) (node (node (node (lf 4765048839) (lf 105565330604086) (lf 4765048839) (lf 4765048839)) (lf 3020201997) (lf 15906611405) (lf 7584210991)) (node (lf 29139004497941) (lf 12550856883) (lf 990910679573217428) (lf 15906611389)) (node (lf 33537319477269) (lf 106115557073053) (lf 53332690034775) (lf 3342667)) (node (lf 1351717) (lf 125908377247941) (lf 1062977070777794724) (lf 105563585773596))) (node (node (node (lf 9739988966106397196292) (lf 125357211287616) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 4228243495) (lf 14027448463) (lf 508967238281003056)) (node (lf 117108525670533) (lf 846776247694688404) (lf 9076770979996205891734) (lf 141303352131776)) (node (lf 8117414157133615939724) (lf 4362592303) (lf 123710025162959) (lf 3211631)) (node (lf 8412526040113556504708) (lf 127008023109831) (lf 1908841) (lf 12215148598)))) (node (node (node (node (lf 1597575) (lf 1925283) (lf 1597575) (lf 1597575)) (lf 128104984289447) (lf 647235) (lf 893035)) (node (node (lf 7674566190327676371080) (lf 16107724912) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62126769446929) (lf 132506252353741) (lf 811059)) (node (lf 47832446984211) (lf 4501284810151336230938) (lf 16846119067) (lf 3211559)) (node (lf 6509830169) (lf 141300197744801) (lf 9445746397716005191888) (lf 123154966773776))) (node (node (node (lf 11074117765) (lf 100067638165556) (lf 11074117765) (lf 11074117765)) (lf 1532077) (lf 7315529805) (lf 16175177933)) (node (node (lf 12013723795) (lf 15033262176) (lf 12013723795) (lf 12013723795)) (lf 132503030800529) (lf 14698602707) (lf 16577650871)) (node (lf 17593863929864) (lf 33538661785629) (lf 14832853149) (lf 3326269)) (node (lf 123708011454609) (lf 1728707) (lf 486445941139456036) (lf 14362001432))) (node (node (node (lf 13355786375) (lf 117659958689846) (lf 13355786375) (lf 13355786375)) (lf 12685025453) (lf 5436465223) (lf 132507192058063)) (node (lf 46732801155093) (lf 33538661834789) (lf 1761367) (lf 137454792966332)) (node (lf 51131384569877) (lf 12685058221) (lf 6510338135) (lf 3277149)) (node (lf 10773132750418740527108) (lf 954875284410613892) (lf 495453140528414758) (lf 117658213859356))) (node (node (node (lf 92368641532038) (lf 131954281152576) (lf 92368641532038) (lf 92368641532038)) (lf 7449600047) (lf 16040845519) (lf 132507192107217)) (node (lf 954848892909928580) (lf 34088551858198) (lf 14564376788) (lf 3227907)) (node (lf 4228128795) (lf 4228309039) (lf 53332690051153) (lf 3342703)) (node (lf 10846928735012479320070) (lf 963883583311200390) (lf 7584161895) (lf 1597475))))) (node (node (node (node (node (lf 155655) (lf 14362001443) (lf 155655) (lf 155655)) (lf 100616656707719) (lf 5436399625) (lf 860261)) (node (node (lf 95118293082253) (lf 15033172035) (lf 95118293082253) (lf 95118293082253)) (lf 16040468655) (lf 6510223437) (lf 132506789224625)) (node (lf 1677910035) (lf 135801968320663) (lf 6241869907) (lf 3350935)) (node (lf 4228079639) (lf 105565935583406) (lf 53332622835744) (lf 85771570872336))) (node (node (node (lf 1409359877) (lf 12886278208) (lf 1409359877) (lf 1409359877)) (lf 1044928033423917192) (lf 1794253) (lf 1958123)) (node (node (lf 1543675923) (lf 14227955796) (lf 1543675923) (lf 1543675923)) (lf 106114751783057) (lf 1008921229322190992) (lf 2023635)) (node (lf 118209782145159) (lf 16845889723) (lf 51133398294557) (lf 3195179)) (node (lf 35736342732825) (lf 1153027620231151776) (lf 9445746396616225063072) (lf 131951059927056))) (node (node (node (lf 7231862348606289805445) (lf 117659824472116) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1925307) (lf 3984911095072614285324) (lf 15906480301)) (node (node (lf 15944596496403) (lf 15772450916) (lf 15944596496403) (lf 15944596496403)) (lf 3959857203) (lf 50583239802900) (lf 2056379)) (node (lf 102265051635858) (lf 12953559227) (lf 15101304989) (lf 3293511)) (node (lf 319523) (lf 6778691653) (lf 130307766132901) (lf 1925144))) (node (node (node (lf 13355901063) (lf 15772074038) (lf 13355901063) (lf 13355901063)) (lf 15906349229) (lf 5302181903) (lf 1076488969238724782)) (node (lf 83417800140907063963435012) (lf 29140413874196) (lf 51682885550102) (lf 8188051518)) (node (lf 121506840682651) (lf 35738356244535) (lf 6376087639) (lf 3342691)) (node (lf 99517145063557) (lf 6912860231) (lf 131407143297191) (lf 15771861020)))) (node (node (node (node (lf 9518817198302440767492) (lf 15301640227) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875364007) (lf 43985163288584) (lf 132506789404841)) (node (node (lf 918828892453732493) (lf 15435874371) (lf 918828892453732493) (lf 918828892453732493)) (lf 16040583343) (lf 6510223377) (lf 9445818464107209818288)) (node (lf 3691192343) (lf 1107986125593821334) (lf 14967087323) (lf 3178773)) (node (lf 423372451980984342) (lf 35738289143856) (lf 123710025179297) (lf 98965710602256))) (node (node (node (lf 4630683653) (lf 14362673238) (lf 4630683653) (lf 4630683653)) (lf 368675) (lf 1925327) (lf 62129722662989)) (node (node (lf 5570224147) (lf 125358687682646) (lf 5570224147) (lf 5570224147)) (lf 97318390276241) (lf 6107603027) (lf 2056371)) (node (lf 13745439023113) (lf 1548349) (lf 51132995575837) (lf 3326251)) (node (lf 53330676293661) (lf 1597507) (lf 15504023779) (lf 1376280))) (node (node (node (lf 4764803079) (lf 12080472116) (lf 4764803079) (lf 4764803079)) (lf 4094042157) (lf 14832738501) (lf 62129856897103)) (node (node (lf 46731190509587) (lf 131956831289446) (lf 46731190509587) (lf 46731190509587)) (lf 12282405043) (lf 121510599237781) (lf 16846266589)) (node (lf 119859250946194) (lf 106115557138605) (lf 14832738461) (lf 3244363)) (node (lf 1368227) (lf 46734412128261) (lf 1062977070778040484) (lf 11275567132))) (node (node (node (lf 13745036271621) (lf 116561118134336) (lf 13745036271621) (lf 13745036271621)) (lf 3288719399) (lf 14027448519) (lf 62129856716849)) (node (lf 117108525670547) (lf 103366241173668) (lf 9076798002144061571270) (lf 17248952513)) (node (lf 121506572181645) (lf 4362592311) (lf 778327) (lf 3260781)) (node (lf 125906229436549) (lf 6912794631) (lf 9076843046387410583718) (lf 12080021539)))) (node (node (node (node (lf 1597573) (lf 876579) (lf 1597573) (lf 1597573)) (lf 8486285992611741450374) (lf 647245) (lf 131957033582760)) (node (node (lf 26939175854089) (lf 1597547) (lf 26939175854089) (lf 26939175854089)) (lf 62126769446959) (lf 132506252353743) (lf 1007699)) (node (lf 47832447000599) (lf 4228358203) (lf 16846151899) (lf 3227941)) (node (lf 6509830173) (lf 106115691421857) (lf 123709890961569) (lf 13087408144))) (node (node (node (lf 11074084997) (lf 1376363) (lf 11074084997) (lf 11074084997)) (lf 10994736881380318609442) (lf 1679437) (lf 16175177957)) (node (node (lf 12013707411) (lf 131955757547606) (lf 12013707411) (lf 12013707411)) (lf 132503030833297) (lf 14430150867) (lf 1126035161941164210)) (node (lf 17593863946260) (lf 35738221977645) (lf 15101305051) (lf 3178813)) (node (lf 106113677893777) (lf 811075) (lf 55531981545509) (lf 548888))) (node (node (node (lf 9597689991) (lf 12214362166) (lf 9597689991) (lf 9597689991)) (lf 7315234853) (lf 15906480269) (lf 7449927759)) (node (lf 46731190542357) (lf 12282388627) (lf 972894631594852500) (lf 140754267504860)) (node (lf 51129505521685) (lf 12953559213) (lf 6510338139) (lf 3178833)) (node (lf 29140078338053) (lf 117111747289221) (lf 1892455) (lf 10469531676))) (node (node (node (lf 92918464454791) (lf 126456722931776) (lf 92918464454791) (lf 92918464454791)) (lf 3154436111) (lf 14966972615) (lf 508967238012370992)) (node (lf 117110136348821) (lf 103366241058964) (lf 9076798002144061472918) (lf 3162371)) (node (lf 8117414155484147122316) (lf 532543) (lf 123160269373646) (lf 3244399)) (node (lf 1368103) (lf 118211393151111) (lf 62129454243941) (lf 12885426211)))) (node (node (node (node (lf 1335443) (lf 16107044899) (lf 1335443) (lf 1335443)) (lf 128104984289445) (lf 745539) (lf 909419)) (node (node (lf 7674638247921714299016) (lf 117661971955796) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11215908654132681342992) (lf 123709085556881) (lf 679987)) (node (lf 5838659591) (lf 12819341499) (lf 9224371956933029675162) (lf 3227943)) (node (lf 4362346513) (lf 106115557105825) (lf 8302034753247350751392) (lf 125353990062096))) (node (node (node (lf 13221601413) (lf 105565196386356) (lf 13221601413) (lf 13221601413)) (lf 1433763) (lf 6241755205) (lf 16175177901)) (node (node (lf 14161207443) (lf 15772418144) (lf 14161207443) (lf 14161207443)) (lf 132504104607889) (lf 14430134419) (lf 2056315)) (node (lf 1269787) (lf 11658630518499585654812) (lf 123709890928845) (lf 3350935)) (node (lf 105563922071696) (lf 1859779) (lf 468429893160960036) (lf 15033171992))) (node (node (node (lf 10134610055) (lf 123157516910646) (lf 10134610055) (lf 10134610055)) (lf 15906250925) (lf 6376005711) (lf 132507192058031)) (node (lf 29139004465157) (lf 29140480991253) (lf 52232641372183) (lf 140753327849660)) (node (lf 2213753419977885646860) (lf 12685058205) (lf 6510338135) (lf 3293533)) (node (lf 10773348923200854310916) (lf 1026932878448541828) (lf 468430992672604198) (lf 123155772080156))) (node (node (node (lf 92368641532036) (lf 14227767363) (lf 92368641532036) (lf 92368641532036)) (lf 4058562945784431820814) (lf 1712209) (lf 132507192107185)) (node (lf 954862087519248530) (lf 30239925518358) (lf 15034163414) (lf 3252619)) (node (lf 6375612443) (lf 516151) (lf 53332690051105) (lf 3252619)) (node (lf 10847144907794593103878) (lf 1035941177349128326) (lf 7584161895) (lf 1335363))))) (node (node (node (node (node (lf 286727) (lf 14362632278) (lf 286727) (lf 286727)) (lf 127005875314855) (lf 5436383241) (lf 925801)) (node (node (lf 112710479126669) (lf 15033983072) (lf 112710479126669) (lf 112710479126669)) (lf 12819226791) (lf 7583965261) (lf 9445818464107210014928)) (node (lf 30238247673875) (lf 855784546461073558) (lf 8255152219) (lf 3211529)) (node (lf 6375563287) (lf 1581121) (lf 53332488618016) (lf 9663963152))) (node (node (node (lf 2483101701) (lf 1376323) (lf 2483101701) (lf 2483101701)) (lf 1044931881915957384) (lf 1925325) (lf 1925347)) (node (node (lf 1812111379) (lf 15772319828) (lf 1812111379) (lf 1812111379)) (lf 132504104607919) (lf 1080978823360118928) (lf 2023603)) (node (lf 100065692762246) (lf 12550824091) (lf 53332555767885) (lf 3244331)) (node (lf 53328528777241) (lf 9445602264933595480224) (lf 1859683) (lf 10469212184))) (node (node (node (lf 1105927) (lf 123157382692916) (lf 1105927) (lf 1105927)) (lf 1053944579064430754) (lf 14027432133) (lf 8855504637150434525356)) (node (node (lf 29138736029715) (lf 131956697071716) (lf 29138736029715) (lf 29138736029715)) (lf 3557187603) (lf 46734747664404) (lf 16846119099)) (node (lf 119857237680274) (lf 103916399665309) (lf 14832804045) (lf 3342663)) (node (lf 417827) (lf 5704818693) (lf 128108474179749) (lf 16107044888))) (node (node (node (lf 13356032135) (lf 131953610063926) (lf 13356032135) (lf 13356032135)) (lf 15906218125) (lf 7449862223) (lf 1974385)) (node (lf 83418980732527781374738436) (lf 270245118056103956) (lf 423386199232135190) (lf 7382745150)) (node (lf 121506572230797) (lf 4362592315) (lf 6376087639) (lf 3178861)) (node (lf 125906229469349) (lf 5302181895) (lf 9076870068535266394310) (lf 131951865233436)))) (node (node (node (node (lf 1106053) (lf 15302156388) (lf 1106053) (lf 1106053)) (lf 127005338427527) (lf 57179302821896) (lf 132506789388457)) (node (node (lf 9961593105863934074886) (lf 15436636262) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 8781505959783715618958) (lf 7583965201) (lf 9445818464106941382832)) (node (lf 5838675991) (lf 1107989974220062870) (lf 16846135515) (lf 3277077)) (node (lf 1318945) (lf 35738289143840) (lf 141302345490593) (lf 100065222246416))) (node (node (node (lf 4630814725) (lf 15033761888) (lf 4630814725) (lf 4630814725)) (lf 483373) (lf 1794243) (lf 62129722662957)) (node (node (lf 3025491222364862709779) (lf 126458199326806) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 132503030833321) (lf 5704933395) (lf 1859795)) (node (lf 18143619768329) (lf 35738222026805) (lf 12839366271999406604316) (lf 3178801)) (node (lf 35736342700049) (lf 565315) (lf 8634112179769926238370) (lf 12080021528))) (node (node (node (lf 2617434119) (lf 15772057652) (lf 2617434119) (lf 2617434119)) (lf 7315267629) (lf 15906480325) (lf 62129856897071)) (node (node (lf 46732801122323) (lf 16107044971) (lf 46732801122323) (lf 46732801122323)) (lf 12550840499) (lf 121510330671253) (lf 16846266557)) (node (lf 1286173) (lf 106115557138589) (lf 8265136760400524181660) (lf 3260747)) (node (lf 1466531) (lf 55531042021381) (lf 1044961022799544484) (lf 98966515908636))) (node (node (node (lf 1677795333) (lf 117660629778496) (lf 1677795333) (lf 1677795333)) (lf 4228259887) (lf 14966989007) (lf 62129722499121)) (node (lf 117110136283283) (lf 103366241173652) (lf 8191327264458147414166) (lf 17248821441)) (node (lf 6936696433977169445004) (lf 4362592311) (lf 778319) (lf 3309933)) (node (lf 6641602578041397330052) (lf 56630687948871) (lf 9076870068535266164902) (lf 12080930868)))) (node (node (node (node (lf 1204359) (lf 1925155) (lf 1204359) (lf 1204359)) (lf 8486322024707295297670) (lf 630851) (lf 131957033566376)) (node (node (lf 44531361882121) (lf 1925315) (lf 44531361882121) (lf 44531361882121)) (lf 35737416605713) (lf 123709085573265) (lf 1007667)) (node (lf 3691175955) (lf 4094124083) (lf 14967070875) (lf 3309861)) (node (lf 2214797329) (lf 106115691323553) (lf 123709890896033) (lf 116557896908816))) (node (node (node (lf 13221568645) (lf 1925288) (lf 13221568645) (lf 13221568645)) (lf 1433773) (lf 5436448837) (lf 132507057823949)) (node (node (lf 14161191059) (lf 125359358771296) (lf 14161191059) (lf 14161191059)) (lf 106114751733905) (lf 14698586323) (lf 16577781975)) (node (lf 13745371906056) (lf 35738221977629) (lf 123709890977949) (lf 3277117)) (node (lf 123705863938193) (lf 1614019) (lf 59930162274341) (lf 1597464))) (node (node (node (lf 10134560903) (lf 13087719478) (lf 10134560903) (lf 10134560903)) (lf 7315365933) (lf 8707854109071898083468) (lf 7449927727)) (node (lf 29138736029701) (lf 6863008549520194945170) (lf 990909030104334484) (lf 140754267504828)) (node (lf 33537319477261) (lf 12953559197) (lf 6510338139) (lf 3178845)) (node (lf 55528894341157) (lf 125907840311429) (lf 61029808136231) (lf 13087506460))) (node (node (node (lf 92918464454789) (lf 12885778496) (lf 92918464454789) (lf 92918464454789)) (lf 7449468967) (lf 16040714439) (lf 508966138500743216)) (node (lf 117110136283269) (lf 1499191) (lf 9076798001593970114710) (lf 3187075)) (node (lf 8117414157133615890572) (lf 4228341815) (lf 122610177982670) (lf 3285391)) (node (lf 56628540203047) (lf 127007486173319) (lf 7047274597) (lf 12886237248)))) (node (node (node (node (lf 1597587) (lf 16107462768) (lf 1597587) (lf 1597587)) (lf 792726454291169416) (lf 12175328519692063703106) (lf 876643)) (node (node (lf 7674638256168252850316) (lf 123159530176596) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11216124826914795126800) (lf 132505178579089) (lf 67076786634802)) (node (lf 5838921751) (lf 12685107355) (lf 1810525) (lf 3309863)) (node (lf 6509830161) (lf 141300197728433) (lf 9445746397716005191840) (lf 126453501706256))) (node (node (node (lf 11074183301) (lf 12080144436) (lf 11074183301) (lf 11074183301)) (lf 1532079) (lf 7315497029) (lf 15906676941)) (node (node (lf 12013756563) (lf 131956428636256) (lf 12013756563) (lf 12013756563)) (lf 8855234388183685070992) (lf 1744981) (lf 1007707)) (node (lf 6107144219) (lf 11658617006051033448476) (lf 15101305045) (lf 3293509)) (node (lf 123156108116112) (lf 1613893) (lf 486444291670442020) (lf 15301640216))) (node (node (node (lf 11208351879) (lf 125356540198966) (lf 11208351879) (lf 11208351879)) (lf 12684992677) (lf 7449747535) (lf 132507191861423)) (node (lf 46731190509573) (lf 33538661720085) (lf 51682885648454) (lf 7449862207)) (node (lf 3394345040695296950284) (lf 12684992669) (lf 6510338127) (lf 3318163)) (node (lf 99517413531813) (lf 1026937276495052932) (lf 495453140528185382) (lf 125354795368476))) (node (node (node (lf 1155085) (lf 14228676692) (lf 1155085) (lf 1155085)) (lf 11879702695) (lf 6510223439) (lf 132507191877809)) (node (lf 954862087049461892) (lf 34088551759894) (lf 15034163412) (lf 3260675)) (node (lf 4228128791) (lf 516143) (lf 53332555735073) (lf 3187075)) (node (lf 100617059377319) (lf 5436399685) (lf 860263) (lf 1597603))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x64c469c36d071d 0x235e1f484de91ab 0xc1e18386a7061d 0x1382187c2cd0615) (w 0x1a5437248d98956 0x2376228808a91b7 0xb8a46fc55d09c9 0x238e16188e181b6)) (q (w 0x772472c0db0269 0x3437a86f70e26 0x1a9c35885e891cf 0x23ae08a813491d3) (w 0xf72476c64b0dc5 0x134426986350082 0x23be25b86c30daa 0x5860b080b30289))) (q (q (w 0x1b94478c69705f5 0x23d634e84e091e7 0x23de36a86ab09a5 0x47c47cc2c305f5) (w 0x23f608f84e291f7 0x12ac08f856d09c1 0x13bc35284f491ff 0x13d608788de89df)) (q (w 0x237e42886351091 0x1db2480c7810e95 0x19d23b6c75b0eee 0x1a642de49038bf6) (w 0x241e31a85ca920b 0x137c484c6950dc1 0x243625584c69217 0x77c0f388c5048d)))) (q (q (q (w 0xdbc372490f8396 0x244e2fb88b69223 0xb9248ac2ab048d 0x9d417c49178586) (w 0xae41d5427584f2 0x246631a86dc84f3 0x1d4248dc6ad0dad 0x8d420f872b0ebe)) (q (w 0x247e102830c923b 0x3bc490c2d105dd 0x1194234890a9247 0x11a615c83a288cb) (w 0x1b62492c3510db1 0x57428f8927865a 0x1c14396492982be 0x12d4269472d846a))) (q (q (w 0x24b646d84de9257 0x1b62497c69b0b79 0x1b14123493186ba 0x24d632586e69267) (w 0xbba49bc54b09a5 0x9641234939859a 0x24f631d86dc9277 0x18043df493f8a9a)) (q (w 0x156c2c249418f8e 0x81c35c85ee9287 0x251e1ae82ee928b 0x7fc183494981ea) (w 0x25362c786d89297 0x253e0e581cd0449 0xe424a8c62b0db9 0x1afc372495386de))))) (q (q (q (q (w 0x255e31a868692ab 0x256635286b30619 0x166a4adc6c30a39 0x1a74263495d8a86) (w 0x1cae395823492bf 0x13824b0c5451261 0x1aec186496391b6 0x7340e787f312cb)) (q (w 0x25a6166894692cf 0xbe24b5c36d0719 0x1b1c35a496d86de 0x25c634e82e292df) (w 0x1dca4b9c55d09bd 0x240632c841f1202 0x6844bac3750721 0x25e63be86fa92ef))) (q (q (w 0x91a4bdc00d0e4e 0x1d324bec34906b6 0x25e620f800d12f2 0xbc24bfc2c305c1) (w 0x158c2c24981859a 0x261631f85cc9307 0xbe24c3c32d05dd 0xb0c17c49898d36)) (q (w 0x2636043809a9317 0x263e1a5835f048d 0x1c0a4c8c5630dc9 0xb4406047038e0a) (w 0x264e34c85b88e0b 0xb4c35a49958986 0x12ec4ccc6c7132f 0x248607589209337)))) (q (q (q (w 0x91a4cec6bd0dc9 0x3c44b4499f85a6 0x268e1b7898a9343 0x13124d2c6c30d69) (w 0xb924d3c52901c2 0xe041d249a983a6 0x26b61e288729357 0x16124d7c48b0b0d)) (q (w 0xf1426149b18922 0x26d606a87ce9367 0x1bee37e86fb0019 0x1bf6143827f0745) (w 0x26de172869d0989 0x26e6143827f074d 0x21224b7c4bb12dd 0x18ac34549bb878a))) (q (q (w 0x26fe1e2885e937b 0xc2a4c3c0c3130d 0x267e0e6820d133e 0xbb24e0c0c30991) (w 0xc9435a49c3859a 0x271e1018246938b 0x2824e4c3630dc5 0x25ec11a49cb856e)) (q (w 0x27360f589c292f7 0x273e0e983bf0b9d 0x8d24e8c48b0815 0x1a4c2dc47278e4e) (w 0x1d363a6841e93a7 0x91a4eac341048d 0x102a1a3c359068e 0xbca1acc3c50c06)))))) (q (q (q (q (q (w 0x1a409d49d78d5a 0x276e086813493b3 0xbba4eec5290991 0x36c17249df84be) (w 0x278e08688e493c3 0xb5a4dac0db1369 0x1a5c48842d7817e 0x279e038878a93cb)) (q (w 0xbfa4f4c6410b99 0x69c3e949eb821a 0x1a5c37249ed8366 0x1bdc37a800c93df) (w 0x1bde1be89ea8deb 0x13924f5c5290b05 0x71c4f049f18206 0x81c41249f38386))) (q (q (w 0x27de203858493eb 0xd824fcc2d30655 0x1bc09d49fb84ca 0x27fe16182fc93fb) (w 0xfea500c3d90b9d 0x21404f43fb8772 0x28161ec84d89407 0x1ad2503c55b1059)) (q (w 0x214a504c4b905aa 0x12d427849f593ea 0xca419386b49417 0x283608184e28653) (w 0x2752507c1a10b05 0x158c2c149d5869a 0x284e34a84c69423 0xe3a50ac4b509a9)))) (q (q (q (w 0xdd43724a17831e 0x4a250dc56d1433 0x139250ec01d0032 0x1f4250fc3e90ada) (w 0x2c407d4a2181aa 0x1ab412c82ec9447 0x1b82512c25d0dae 0x8ec1c24a278c96)) (q (w 0x3c0944a29846e 0x15cc2764a2b8022 0x48c25e84f2945b 0x24142634a2f8d76) (w 0x16342794a31878a 0xd4c123458d89ee 0x26b426343438686 0xb3c0f882ec9467))) (q (q (w 0x19c1864a358476 0x11dc3314a3780ca 0x28ee13081769473 0x28f632a86571239) (w 0x17a251fc6990bb9 0xe0c1a14a418b5a 0x26aa521c3a90756 0xacc15382470686)) (q (w 0x6ec2d049ab9486 0x291634985d89487 0x168a523c62b0dad 0x167a524c4950ae6) (w 0x17c2525c5710a6e 0x293e3248a4d87c2 0xc2a528c1030619 0x1ab41774a538206))))) (q (q (q (q (w 0xe0c159824694ab 0x295e1d283ab0702 0x3ea52cc3e909c9 0x1bbc36c853f0a8a) (w 0x91a52dc00f002e 0x16542784a5d8702 0x282e27c8a0a94bf 0x2986019803505e9)) (q (w 0x1b5a531c6490bcd 0x1bbc4b04a658c6a 0x24ee140893a94cf 0x24ea534c05b0bd9) (w 0xeac17782f5059e 0x29b601b85ce94d7 0xbb2537c56d11b1 0x123c2094a718d62))) (q (q (w 0x29d622585a494e7 0x17b2381c7030019 0x29de2d686090d6e 0x275253cc25d0ba1) (w 0x8441864a7b854e 0xea41c189d494fb 0xc741c24a7f8756 0x2a0e0f682f09503)) (q (w 0xc32542c28b0611 0x2a1e166830f050e 0x91a544c4950d1d 0x2a2e35086c5150e) (w 0xc3a546c5a90bb5 0x2a1c5404a8f8d72 0x277c1784a81861e 0x7d41b1830693bf)))) (q (q (q (w 0x2a4e32586729523 0x177254ac3630611 0x2a661f48a978b52 0x2a061668a8105dd) (w 0x17e02c805f0131 0x2a6e00b800f01f5 0x134a54ec48f0f05 0xd141234a9f8a7e)) (q (w 0xf845314aa186aa 0x2a8e2d685e694c7 0x29ee53f8a7b14ad 0x1b5453fc6a90ba1) (w 0x1ab431186d6954b 0xd441d282ef14d6 0xec13081f094d7 0x237601e88dc954f))) (q (q (w 0x1992553c1cb154d 0xee41fe46658c4a 0x16be1de85ae87fb 0xf721edc3b707b5) (w 0xedc1ef43dd876e 0x84e0e6821287bf 0x85210bc1cd042d 0x18943314215839a)) (q (w 0x191e31186468cc7 0x7ba0f8c1cb03e1 0x72c0f941ef8396 0xb5e19382d683e7) (w 0x28e249dc1cb1275 0x186c3194a398c4a 0x18c630d86308c67 0x7f20fdc1c503f5))))))) (q (q (q (q (q (q (w 0xebc1e841fd838a 0xfc61d883f087a3 0x19620edc1c303b5 0x187c2d546598c3a) (w 0x7760e181dc8b57 0x287a54cc5f91531 0xd6c5124aa9821e 0x267e35c899e944b)) (q (w 0x23ba51ac2431469 0x15ac23248ef885e 0x28f630e8a3c88cb 0x32473c1c311cd) (w 0x1be400647018e02 0x3637f800c8df3 0x8d237fc7230469 0x1ca411a47238e4a))) (q (q (w 0x1c963a4841e846b 0x107a394c74b083d 0x1d4420f47498e9e 0x107e3a9841e8e97) (w 0x16aa3a7c7630b55 0x1d842d547518eca 0x1d063bf87408b57 0x1c9237fc77f0dfd)) (q (w 0x1e043b447258efe 0x1be63c086f88ea7 0x1ca2391c7810e45 0x1e042d547298f02) (w 0x1c563be87148b57 0x1d3a38ec77d0e39 0x1ddc006474f8efa 0x8d63bb8234801b)))) (q (q (q (w 0x1c423a4c7770e91 0x1d7c39f47118ebe 0x1d163af87448e7f 0x1c023aec75f0eb9) (w 0x1d7c3a547018ebe 0x1c6639e87188e97 0x1cea390c73d0e41 0x225c010473b8e7a)) (q (w 0x10a621480208e7b 0x821ddc3bb0041 0x1fec01043b7876e 0x1d8644a80208ebf) (w 0x821d6c3ad0041 0xef401043b98772 0x108e2118020877b 0x82217c42f0041))) (q (q (w 0x222c01047639052 0x1da643f80208ecb 0x823bbc86b0041 0x220c010477d9136) (w 0x1e0642b80208eff 0x823fdc88f0041 0x221c01047b78f6e 0x210642080209053)) (q (w 0x823cac7950041 0x7c21940218fae 0x1f5e3ff8432803f 0x10ca00ac0150865) (w 0x206c3eb401b8036 0x1cf640d873c8867 0xb5a2d7c1d10b5d 0x7043af42d7839e))))) (q (q (q (q (w 0x1d8640c87608ebf 0xef21d6c7fd0759 0x7243a843bd83a2 0x16ae0e485aa8ea3) (w 0x1d8a3a7c1c90e9d 0x203c3b247638fd6 0x1da640187688ecb 0x1df23bbc7f70eed)) (q (w 0x201c3bf477d903e 0x1e063f987808eff 0x1eda3ebc8130ff5 0x202c41447b78f56) (w 0x1ffe3f788408ff7 0x823c4c7890f29 0x267c18340218f96 0x206e21288ee8f2b))) (q (q (w 0x25ea414c92f05c1 0xbea420c2c7058a 0x17b242bc36d023e 0x21fe103886b8d72) (w 0x1a4436282af06c1 0x183c31a86dd0daa 0x191c13286d89107 0x222e22786ab110f)) (q (w 0x14fc47b84d309b2 0x22561be88fa911f 0xe3a44bc2c305c5 0xcdc1c9489b86ea) (w 0x23ee19b889a91df 0x139425983eb0df5 0x192c425497b89c2 0xb0c42b499f90a2)))) (q (q (q (w 0xe42555c85110ce 0x7941784aad8536 0x219a558c2cd155f 0x217a559c85f0c02) (w 0x18144504ab58c0a 0x256410283ba956f 0x221e44386d49573 0x212255dc4950b35)) (q (w 0x123c33b4abd8c0a 0x81c2f44abf8c0e 0x2b0e2a586dc9583 0xe9415282b114b9) (w 0xe0c1d44ac58756 0x2b1455082a5158f 0x2b2e1df84d69593 0x1aec092805f0619))) (q (q (w 0x2b3632486e280bf 0x2b3e35486bd0be2 0x26ba568c2c105f5 0xfc17649af8366) (w 0x28d651a82cf15a7 0xe945128281048e 0x25e2535ca6b0756 0x13224bcc4af095a)) (q (w 0x122c2094ad581aa 0xbd40e985bc95af 0x132426180c30d32 0x114c131864695b3) (w 0x1a9c36b86d905da 0x257c1714adb8d42 0x1b6412e893295bb 0xd44535425d8dba)))))) (q (q (q (q (q (w 0xfc13181f09267 0x1b6435682ed05de 0x28d41774a6b8dba 0xa941234a35859e) (w 0x1a40504adf8562 0x2b8e08386fa95c3 0x107a572c55512a9 0x13ca573c4830912)) (q (w 0x34409d4ae98d56 0x155e2ab858295d7 0x2bb61be810d11e5 0x2bbe30d861d0ce5) (w 0x18ca568cad105e5 0xbea578c74b0ede 0x2bd60838af38596 0x155a57bc5210985))) (q (q (w 0x41409a4af98a42 0x114c3234afb8192 0x1a7417d4afd8dae 0x2c0636286d895ff) (w 0xcfe19f82350e6d 0x155a006c00d0e1d 0xefc2e045578a46 0x2c0e2a886e48e1f)) (q (w 0x2c161be85630dcd 0x2c1e07780f70759 0x2c262a580f509a5 0x1762585c0c50e01) (w 0x2c3e2d48b0d8c96 0x5400d801f0eed 0x2c4e34b82f89623 0x1b9258ac51f0989)))) (q (q (q (w 0x16ec4064b1786f2 0x2b8a58cc1c30392 0x192c3384ae38222 0x2c7608682fa9637) (w 0xf7258fc0c309a5 0xb2434f4b21807a 0x9bc13886e29647 0xecc1d784c2964b)) (q (w 0x9bc13886e6964f 0x1c943b386309653 0x186c127843b1657 0x2cae30d8b2a965b) (w 0x9bc1368b131649 0x2cbe37f872e9627 0x18c23aac7250ea9 0x187c2dd4b31849e))) (q (q (w 0x9bc13682fe9667 0x3600680e8966b 0x2a32074c0510bb9 0x16ea59bc27104da) (w 0xf2c4bc4b398b52 0x2cee59384c50992 0x2cf623084670bb1 0x3a259fc3511271)) (q (w 0x1bec39940e9809e 0x2d062d485b88e67 0x270a5a1c47f0e99 0x1bb44334b4586a2) (w 0x110c5954b4790a6 0x10f422185c09693 0x32406285309697 0x1d343a486fb0eb6))))) (q (q (q (q (w 0x22643768868969b 0x2d4635686d8969f 0x2d561a88b5385e6 0x186c598872d0ee1) (w 0x188430e86e096af 0xda436086e496b3 0x2d7622185b896b7 0x135a5afc5a901d1)) (q (w 0x18ac36a4b61896a 0x161422f86e096c7 0x186c5994b658abe 0x2d9e02183b69667) (w 0xc425b4c48d0825 0x6c3b24b6b841a 0x135a5b6c015003e 0x1b925b7c4b501ea))) (q (q (w 0x72c5b34b7186c6 0x2dce2a884ee96cf 0x21e45884b758206 0x2dde0e985c09623) (w 0x2de621b843b1329 0x19625b9c3e116e5 0xdc41c847758eea 0x186c30f85b896f7)) (q (w 0x2dfe36086e296fb 0x2e0632e820d0bd1 0x7c00a801b0efd 0xe0c1d14b839166) (w 0x2e1e5ad891c970b 0x1b6a5c4c4ad0985 0x279417d4b8b8d8a 0x2e361e4840e93cb)))) (q (q (q (w 0x2e3e1a780f51271 0x4e25c8c6490dc1 0x11341ee4b93821a 0x3bc5cac4d309aa) (w 0x1b1436b4b978022 0x2e6e32e85ee9733 0x91c4be863d0dad 0x2e7e00d8b66973b)) (q (w 0x1d2a5d0c01507b9 0x1d325d1c55f0aaa 0x2bda5d2c55f0aaa 0xd745a94af7895a) (w 0x2ea628f8582974f 0xace15982a7048d 0x2eae0e781cb05d9 0xeaa0b5c16b01f5))) (q (q (w 0xf8427b4bad836a 0xee25d8c103175f 0xdbc4f24bb381de 0x16be31385ae93cb) (w 0xeea569cad305dd 0x133c1794bb5897a 0x2ee62388662976f 0x2da25ddc74707e1)) (q (w 0x11842c24b6980e2 0x4e25dec47f0816 0xa4c5bd4bbf80d6 0x2f0659b83908527) (w 0xbea5e1cb2710f9 0x2f1e0868bc586da 0x88a5e4c44f07b9 0x1ac1f84bcb83a6)))))))) (q (q (q (q (q (q (q (w 0x16125e6c4130816 0x2cbc14f4b3d967a 0x2f3e0348222965f 0xdac5e8c1f705f1) (w 0x2f560fc82fc97a7 0x2f5e22f845b0bb1 0x1dc3bb4b3d967a 0xf842054bd980ea)) (q (w 0xec41d7840a97b7 0x15862b0858497bb 0x76a5efc1ff0611 0x2e40a64be184aa) (w 0x2f96245858097c7 0x2f9e0d8848d0b09 0x27aa090c12103f9 0x1a5446b4be9835a))) (q (q (w 0x2fb6081830697d7 0x1b524a6c5891299 0x2fc631a8bef8dd6 0x2b1a5f9c6350da9) (w 0x295c1a28aa10566 0x29f635c8a7c94af 0x29a25fac3c5081d 0x18ac2dc405980b2)) (q (w 0x295e3768a5694d3 0xff25fbc48b0b09 0x17625fcc4f108ea 0x2362326c64d07ca) (w 0x17fc4194bfb823e 0x2ffe1ab87cc97fb 0x654600c56317ed 0x28fe51f88d69807)))) (q (q (q (w 0x301631c81eb0b99 0x250a603c6071071 0x16b42e64c098342 0x30365b384d69817) (w 0x13ca542c28d1509 0x3bc3b14c0f896a 0xf1456a4c1181ee 0x304e148867295ab)) (q (w 0x1b8260ac11509c1 0x44c3814c178ca2 0x1d3420f897b0212 0xf8c232846a9833) (w 0x1c543a644658ca2 0x306e27c892a88d7 0x24ea60ec07114e5 0x43c537493b8702))) (q (q (w 0x24ee49d89c294df 0x2b2260fc53f0db9 0x4946074ac98376 0x308e1e284c89843) (w 0x30962d485f50b75 0x142628185090989 0x309e0e281c705f1 0x1e4a614c11509c5)) (q (w 0x12842068c2b80e2 0x10361d783b108fa 0x63c0db8c2b0271 0x1cac38881409857) (w 0xe4404a82970316 0x6e409c879310d2 0x1f543fc818f036e 0xecc1d88c28812b))))) (q (q (q (q (w 0xecc06d84c68283 0x2e1452e4711875e 0x16fc4444a5d8746 0x1b740e9862b0c6a) (w 0xed41d786ed16a6 0x30c06a87d5069e 0x22645e184c70a3e 0x20fc1d783b3097e)) (q (w 0x1bbc2cf4c2d8e22 0x30c62d686b4985f 0x30ce268804109a5 0xbd417782d116cd) (w 0x30de0698134986b 0x21f261acc3509ad 0x15b42734c39898e 0x277606a89dc89cf))) (q (q (w 0x26c261dc55b17d1 0x6542c149b1833e 0x35453387d4987b 0x146c1d783b3098e) (w 0x31060a08880987f 0x2c1c2698c4389f2 0x144428c8c3f10fa 0x1f540868c36987f)) (q (w 0x310c617818f0372 0x30fc41f871110fa 0x1ed442a85110a2e 0xec430389d0987f) (w 0x34c3ea4c45875e 0x1b64196835705c6 0x632623c387169e 0x4341be8c498ac6)))) (q (q (q (w 0x22140cd8855027a 0x234a61fc7b5187e 0xcb44694c4b835a 0x16e2627c6db189b) (w 0x18ac31a88890c0a 0x313c628c3b5075e 0x311444c81a118a7 0x1b6262ac5110a36)) (q (w 0x144428d86eb189a 0xebc30085b898af 0x4343da4c59876a 0x1c8c385808f0316) (w 0x22443fc841b0626 0xbca047c13d0012 0x20fc05980bf03ce 0x62e0a78337028a))) (q (q (w 0xc4e1d983b111f9 0x106e23e860717b9 0x30c09681e715a1 0x131c303840f107e) (w 0x13e43da887d0e22 0x1c2e1d783b30762 0x16740db818b0fa9 0xc4c440841b0e16)) (q (w 0xa6c413808f0f26 0xe441c7824d052a 0x31644448c4d06de 0x145c28d8c4f0c56) (w 0x221462b88990a22 0x6643da408f98aa 0x1bac25085a08317 0x21540c5808e8837)))))) (q (q (q (q (q (w 0x23e2047cc3f10d2 0x314c44c418b86da 0x79c17a470b988a 0xecc18c8b2291fb) (w 0xec42734319876a 0x541d644e78766 0x7944134ad1803e 0x2c9e28f8b269647)) (q (w 0x14fc43e4c3f90fa 0x3841714b27964e 0xc4e1898854989b 0x7ba627c6b709e5) (w 0xd5c36e4c5384c6 0x31661ab86d898ab 0xbd262dc5c909ad 0x2c8c1d64c5d86a2))) (q (q (w 0x2c8c05f82ee9647 0x522591cc5d06a2 0x2c1c61c4c5d863e 0xebc1d98b230186) (w 0x151c62886469647 0x1c4443e86d90dae 0x2d3c622888498bf 0xe1c62f8c618dde)) (q (w 0x22140d3815e98bf 0x9a4377851f00fe 0x317c36b86db0556 0x225c196891703a6) (w 0xb0c34f86bd01a6 0x16e431588270766 0x1fe44483af076a 0x160a62fc54b0db5)))) (q (q (q (w 0x1af462f4c638336 0x22241d785b90c56 0xd5c1d983b50d3e 0x21f4302807f0faa) (w 0xb0c3da813d0e22 0x2224591883f10aa 0x3196614888080ff 0x1a7a62ecc5d0db1)) (q (w 0x319e1da83b30d7a 0x204384871503b9 0x24a42c3833b012e 0x69c48b813b05c6) (w 0x317428f853f110a 0x16c409e84170006 0x21f463387d501a6 0xe1c63082c30e22))) (q (q (w 0x2cc07983ac8103 0x311435e8c46812f 0x134c27c88850d3e 0xecc040854b012e) (w 0x21f425a82c3076a 0x1fc0a088810e22 0x1ed40478b23107e 0x34c171407f90aa)) (q (w 0x251a04bc2c30103 0x131a0a0c0bf0166 0xecc27c887d01aa 0x17ec5864709875e) (w 0x251e35b8929911a 0x2cc0a4831f05dd 0x5060478141017e 0x20fc591c2c3178d))))) (q (q (q (q (w 0x21a442a87b50282 0x13e4632414180fe 0x311e1d983b11866 0x14fc62384b51881) (w 0xb3c0a64c47875a 0x3543ea835d05de 0x1c4441f84c70186 0x1ed443e83af0766)) (q (w 0x21543da808f188e 0x93419f4c478282 0x2c4c630c31918bb 0xdbc633c391071e) (w 0x22443fc871113ba 0x1ed443481b3075e 0xb241618c5c98d3 0xe4434f838f1626))) (q (q (w 0x1f542a5870b0d7a 0xed444887f90766 0x2c1c177470b86de 0xb0c19b808098bb) (w 0xc9c18f8c5d107e 0x21a4047814f0296 0x2214634887d0f6a 0x215403f8141188e)) (q (w 0x6cc634887d0e16 0x1fc4348c47110a 0x168a03fc8550f6a 0x11d42794081892e) (w 0xb0c58e408f89e2 0x134c22684d48283 0x1c2e1be8140864f 0x13c2623c1b90b41)))) (q (q (q (w 0x51a634c4ed00ca 0x1732635c0170a8a 0xf6c2e74c6d8c6a 0x31c62a8859a98df) (w 0x18ec1ee4c7388fa 0x1c409c4c758c6a 0x31e619b82e298ef 0xe441c78b3518c1)) (q (w 0x3122630c8910ff2 0x215409e837d0336 0x146c0a54c498f6a 0x434624414b8d8a) (w 0x51a624c8550f6a 0x311444c4c7b8a2e 0x31fe62886dc98fb 0x1ad2640c2090bd1))) (q (q (w 0x146c0a64c838582 0x512642c0170d8a 0x30fc4984c87863e 0x30fe43e8711107e) (w 0x1bbc643cc870db1 0xebc1d984c69913 0xd5c64286d89917 0x3222646c6ef0a8a)) (q (w 0x31aa0a5c0170296 0x52e646814b0a22 0x2262635c017028d 0x31a462b86b71252) (w 0x31ec1da83b10e12 0x14643ea81a5002e 0x1ed40a5886918d6 0x14646428c3e8a33))))))) (q (q (q (q (q (q (w 0x221418988810f6a 0x24a642a807f1892 0x103c098812d18c1 0x24a437588990c0e) (w 0x21f438884c706de 0xebc1d983b109f2 0x53c0a588690f6a 0x1fc18988810a32)) (q (w 0x24a6624888510aa 0xdbc44887f918cd 0x315e3888199187f 0x21f425a894718d1) (w 0xec4375889918ae 0x53c4408885076a 0x1a843558c68928f 0x31860b186d898af))) (q (q (w 0x315c4a385450b3e 0x52c43487b51252 0x221418988810a32 0xc4e42a807f1892) (w 0x4340cc836d0319 0x52c43483130aa2 0x215403f813d0f6a 0x1b7203fcc49110a)) (q (w 0x6941c7414b94ea 0x2f743038898831b 0x29da189c47d081a 0x226444683f90412) (w 0x2f0a206c6070bfe 0x13ea28cc51f0a82 0xd3c0b847098e12 0x43461549298372)))) (q (q (q (w 0x29d60cc838e928f 0x5c41968c2b86da 0x251e42a807f128e 0x251c06180f51871) (w 0x1c4441f83af0766 0x146442a8c4310fa 0x1f5462187088a33 0x1f5228cc8550a32)) (q (w 0x30c06a883f1252 0x2f0c26387110a3e 0x1c2643e83af0766 0x1c22494c2b90d21) (w 0x21a442a807f1886 0xbc228cc7b50a32 0x79c636494783ce 0x1bac2d24bc3904e))) (q (q (w 0xc6404a43138626 0x434615829306da 0x3543ea81b70f26 0xecc38484c710d2) (w 0x10741d7800b1122 0x12fc0c7885500fe 0x14643da83130017 0x134c06189da812b)) (q (w 0xc4c0c7809510fa 0x21545e186af0f6a 0x183c41340958a32 0x18c204ac0950627) (w 0x105c18cc7190ee2 0x16f42dc825503b6 0xc04a88890c0a 0x199c16c83b5075e))))) (q (q (q (q (w 0x107600d8ad0812b 0x252384c6351731 0x224c20e4095964e 0x2b462d685ce883b) (w 0x5c24adc57112b5 0x2c3ea854506ba 0x2e03f8c8b01aa 0x21f454f84b518c9)) (q (w 0x14641d983b10016 0x2492005c7b510aa 0xec4207407f8dde 0x6944ed4519875e) (w 0x6ec15b83aa964f 0x2c9c43483510dde 0x209c20780710f26 0xec407a87b50faa))) (q (q (w 0x30e40618607075e 0x25444c800b0186 0x2e42a83af0766 0x1ed204ac7110f69) (w 0x20fc42a837d0282 0x31a41dc400b8016 0x2c9e35586d48283 0x2e66223844b09a2)) (q (w 0x30fa5e1c6671859 0x21541d781b313ba 0x30b6388800b110a 0x2f0e6168bc310d1) (w 0x1f54616c1a71421 0x2f0c43e851f0a96 0x30e663f800b110a 0x30fe34884710d11)))) (q (q (q (w 0xd5c41f80970fa9 0x2d3c61c832d06a2 0x25e434866710aa 0x224644887f9165d) (w 0xb0462e832d071d 0x6cc42a836d178e 0x21f40058885012e 0x18142de4b2f9786)) (q (w 0xed41d781e71112 0x76a5a7c82703a6 0x16e42de82550632 0xebc00188890c0a) (w 0xb643338417076a 0x8242ee888c8007 0x1e4c15d822303ea 0x103428c8b6900d2))) (q (q (w 0xebc1d880030626 0x2cbc0058885076a 0x21546208827169e 0xb0c5e380968007) (w 0x31f442a8003107e 0x174a001c00b110a 0x197c344400b83a6 0xe00187b4812f)) (q (w 0x13b218cc55d0b05 0x17dc2dc440d87fa 0xc4242ac3b5075e 0x12ec2784b2f86c6) (w 0x173c62985ca969f 0x25ca61cc6af1787 0x137a620c3b30762 0x310e1d983b10ada)))))) (q (q (q (q (q (w 0xc42624c6eb1231 0x2dc41834c538d76 0x31960fa85dc98bb 0x2ea2633c2dd0d3d) (w 0x14fc2684c6b831e 0x31f6103830c98f7 0x23ea63fc2c105c5 0x147c36d48fb8326)) (q (w 0xed41d88b0c990b 0x310e6218880961b 0x91c20e86c71411 0x172c0f183d316ce) (w 0xc44987fd0b9a 0x91c4cc841c8d8f 0x197436386390c6e 0x29dc2f483f307f2))) (q (q (w 0x1aec44987fd0b5a 0xc103860d096a 0x16f415d8bca883b 0x146403480710f26) (w 0x81c20e88890c0a 0xc1da83af0c1a 0x18c220ec7b5104e 0x21542de86c784aa)) (q (w 0x105e20b83b5075e 0x22241898c510d15 0x7ec38d8753082e 0xaec324827708fa) (w 0x1e4c2ec85dd17ba 0x22342ff851900e2 0x311444c8827083a 0x241d884f9110a)))) (q (q (q (w 0x1ed400182f7076a 0x79c4c040099886 0x105e1ae82f28627 0x1c4441f89690005) (w 0x131c06a87d50186 0x21f43da83b3075e 0x23d417e40098012 0x5400f8768883b)) (q (w 0x2ed2388c8a70036 0x1adc27784f107f2 0x215614286628ea7 0x26060f382cf05d9) (w 0x1a2248ac2a11229 0x1b744c7865d0546 0x80c15182269333 0x2f2e35c8308976b))) (q (q (w 0x107a5eec4ab09c5 0x265a621c4430a06 0xdec48e49978d72 0x10c0f74c5186ee) (w 0x322e2e5825f1913 0x7ea646c35d0fa5 0x323e2ec85dd04ee 0x1612648c5ad10fd)) (q (w 0x1932649c411025e 0x1bb436e464d8bfa 0x263c5c54c9586ae 0x38c3814b8b848e) (w 0x7c3db4c97819e 0x32663e280150036 0x1c1625c80ef0e09 0x256e29a84bb12b5))))) (q (q (q (q (w 0x326e2ff86071199 0x327608a88f505f5 0x87a64fc191186d 0x87a018c03b0062) (w 0xb8a01dc03f0066 0x67c2c248419082 0x190c2e84ca1891a 0x32463058c908c87)) (q (w 0x328e35483570dad 0x32962b6837512c5 0x7240e283e90bb9 0x32a632585da994f) (w 0x183c40e8cab9022 0x7240e287e90c16 0x3dc3af4cad8be6 0x1aec5cb84d51842))) (q (q (w 0x2abe07b8aae972f 0x16f248fc125123d 0x7240e18caf878a 0x3002659c5f31963) (w 0x25243e487a9034e 0x79c4068cb31002 0x297265ac2cd168a 0x87465a881d0dda)) (q (w 0x7041a88b4503be 0x6942ab4cb5902e 0x252459587c90f52 0x1774400843f07ca) (w 0x20446588b190b7a 0x199c307860d101a 0x8b40e481c3038a 0x1fd42f982cd0ff2)))) (q (q (q (w 0x300440e4cb7996a 0x25243e481ad196e 0x32d665a87f5059a 0x32cc406860b1955) (w 0x32dc40e8cb51002 0x1fa42f981c9038a 0x77c10e8a5c9957 0x1bbc1a888170382)) (q (w 0x1fa45a28cab1012 0x12d427c8b96843b 0xefc400880507c2 0x16f46588a990bba) (w 0x183c306880d1022 0x17cc0e481c3038a 0xe3a52eccab1012 0x1f240d28135130e))) (q (q (w 0xc244a4810306c6 0x1ae41038801061a 0x17cc16686111962 0x203410e87f514ba) (w 0x8763d487e9195a 0x27124a4c62b1631 0x77c0f382470b5e 0xbb24c3c8170382)) (q (w 0x276252ec2cd063a 0x96c3fa8229034a 0x297412382ed13aa 0x2dc07587c9130e) (w 0x1ea410e88170382 0x81c1878a870186 0x2b4a4c3c2cd061a 0x8a452e824704b6))))))))) (q (q (q (q (q (q (q (q (w 0x261c3af81e50066 0xc34543830f040a 0x87416688170382 0x7940198224930f) (w 0x24ec65287f494bb 0x2014112822705d6 0x29743af812500ae 0x40c10e88170606)) (q (w 0x69409a493b8162 0x2a645a287f49533 0x1d7c0f280f10f92 0x2c449d830900c6) (w 0x1ea416689870206 0x32a440e40638186 0x20343fa85f70572 0x89411381e7194a))) (q (q (w 0xc1452e875f00ae 0x7240e281030162 0x201435c8811043a 0x329a182c0630d76) (w 0x79c49dc80d0bee 0x1ae440886bb100a 0xe0c4a5498780c6 0x7044c382ed13aa)) (q (w 0xc1618282cd102e 0x32924c3c0690451 0xc143fa8a5d821e 0x1ea403186bb100a) (w 0xc1652e87a880c7 0xa043af81e50441 0x7fc54383090246 0xb3435d891f043a)))) (q (q (q (w 0x4d406a87c8843b 0x79440082f5068e 0x48c3af8199155e 0x1ea440b81c10206) (w 0x87416686bb123e 0xd1e0318305100a 0x91a58cc0631561 0x12f4060832313be)) (q (w 0xd1c1878b190ebe 0x201435d891f043a 0xb3440b81c1060a 0x2754177430f80c6) (w 0x18c16688170382 0x2042191c30f0fea 0x8745e588051276 0x1fd4191838303fe))) (q (q (w 0xb340318313061e 0x8761068a4080c7 0x1382031c0630fd1 0x191c36b430f9212) (w 0x7c3af43238a86 0x27a21a3c0150036 0xdf43f8475f83d6 0x18c3f88c2700c6)) (q (w 0x242619686da80c7 0x289a49dc44f07b5 0x71465449d58aa2 0x80c5cd49df8392) (w 0xd061a089809483 0x1a7a4c0c1a30275 0x11dc1fd4b19895a 0x2e6e43f8b978bd2))))) (q (q (q (q (w 0x161218cc19b0631 0xb4c1844c278336 0x18c4f987ec994f 0x32ae19689509953) (w 0x32c622a82670c8d 0x70c0e3892705c1 0xb92493c0630fda 0x18c3f681c3038e)) (q (w 0x32d665487a89967 0x32de245855d0b01 0x1b6265cc6ab09ad 0x11bc2d24cbb8a96) (w 0x32f635f869e88df 0x32fe0e481c70962 0x135a660c4390a61 0x24fc0bb86ab1642))) (q (q (w 0xcb43e486d91232 0xb9417080c301a6 0x18c3f681c3038e 0x200429f86ef0f52) (w 0x32b42f34b21996a 0x1aa422a86471022 0xf84324864b0d42 0xc3c36c86dd04ce)) (q (w 0x1f241ab817709ca 0x207465980c301a6 0x1bbc03187ed1642 0x15b465a88010a7e) (w 0x1f22590c7a9021e 0x43c59081b9193e 0x2c863d480630fda 0x1fd459083191011)))) (q (q (q (w 0x309a656c7a9060a 0xcf439c875d1982 0x156c65a8233045a 0x330e03187ed01a6) (w 0x2d9422d869512e5 0x10e43ab872516cb 0x330c0d985851982 0x32cc0698cbf05c2)) (q (w 0x1fe40e181c70ab6 0x18c3f68cb5102a 0x8723fcccad0f52 0xc143fa421d8d72) (w 0xc163fc88091642 0xc3a3fcc47d0b09 0x40c35884e5149e 0x156c35c83070612))) (q (q (w 0xd1e40b8346902b 0xf6a4efc5fb13bd 0x27cc4004a4f8086 0x2c8603187ed0a96) (w 0x1a4432f8447068d 0x10c0f782a30d12 0xd7c4c785cd0b96 0x2fcc48c86a90d86)) (q (w 0x18c40b81c10c6a 0x71c19682e0995b 0x32d603187ed0386 0xd1c1f986610bcd) (w 0x1b74320863f048e 0x1b0c4ef8811196a 0x70435086a90d8a 0x20741828805102e)))))) (q (q (q (q (q (w 0x249c3d48b21195a 0x16fa0e0c7a91642 0x200425a84d7077e 0x70c65980c301b6) (w 0x1fb418288050392 0x32d436e862b00c6 0x1ea459081c1101a 0x18ec24d86908383)) (q (w 0x1f240698cb28b7f 0x18c3f687a90382 0x16f4305880c8383 0x152c5b083bf0fd2) (w 0x34c06d87c91002 0x70c65980c30f52 0x1fb418288050392 0x205e0e085f300c6))) (q (q (w 0x207440b89df1021 0x52e2a1814a902f 0x249e25a84f9153d 0x152c36e89191291) (w 0x34c19688010f92 0x71c17282e113e6 0x205c0e085f30386 0x70603187ed0f52)) (q (w 0xf7240bc357127d 0xfcc648494988a2 0x1b0c1e987f1068e 0x1fd436d8b6112da) (w 0x7143768b210c6a 0x7041828805038e 0x2074408880d0fe3 0xcb430385ff0c0a)))) (q (q (q (w 0x27cc40080c305c2 0x1fa417280d30f92 0x18c3f681c3038e 0xd1c24c868a8feb) (w 0x317c2ed86c30c92 0x18d41e982bb1022 0x20343c3860f0fe2 0x2d841df85bd16d2)) (q (w 0xcb40e481c51642 0x34c3e480c305c2 0x20240e181c705ca 0x1fa44f9880109f2) (w 0xc1440280630fda 0x2ef41f841c58fea 0x102c20987410262 0x2d8419e83bf0e6a))) (q (q (w 0x1bcc4ef854b070e 0x1fd40e2881d0916 0x34c27c87c91012 0xb8417288010186) (w 0x70c00381c713e6 0xc144028233045a 0x1ea40e080630fda 0x70625a8936800f)) (q (w 0x32a406988010f92 0xc1440280c30f52 0x32cc03187ed000e 0x18e1da874e800f) (w 0x16aa0e1c3b50ea1 0x1bb440b41c5876a 0x7262fb8a96838f 0x2d7a116c5f71519))))) (q (q (q (q (w 0x11245cc42338bee 0xd1e35d8c20860b 0x2ed2224c6bb123d 0x186c62145ab8c1a) (w 0x1d063068a408e6b 0x2c3a3a7c5391035 0x17dc59c47518bea 0x19be3378b2c8f0f)) (q (w 0x2bc2149c19d0525 0x1bbc56447a98c36 0x1fa63508ace8f93 0x27aa232c56b08c9) (w 0x18344cc47ed834e 0x1ec007807c8fe3 0x3f4008810080f7 0x17ac35185ee80fb))) (q (q (w 0x40621c8b7881fb 0x2d12232c48108c9 0x149c20f45eb83be 0x34458545ef8a42) (w 0x1aac62d47f5800e 0x200636c86dd16a6 0x24c2402c01f173d 0x152c07a835d14aa)) (q (w 0x203665881769013 0x76417248118dba 0x5d4008814c902f 0x1f4a0bacaa703e2) (w 0x14ec498481b8a8a 0x16bc35a481d8d86 0x266622786dc923f 0x167a4efc44d149d)))) (q (q (q (w 0x224439949f389f6 0xbe2399c007053e 0x176a448c315062e 0x2626138826f1312) (w 0x17622e3c5c707b9 0x2a5e2d48a4187d2 0x137c20584a91595 0x2b3e08a81369593)) (q (w 0x2db2578c2851771 0xd6c36e4b0b918a 0x1a642624b0f8c7a 0xf0c31685b89643) (w 0x3dc5d94b2d8d32 0x46c16582fc9673 0x1bd438680e496bf 0x181446340e5800e))) (q (q (w 0x12343d24b6d8c0e 0xdf44b14b798916 0x21745ccc11f0ada 0x6540cf8784973f) (w 0x16f436385b89767 0x7c3c446c78d32 0x2ed63d1801b002a 0x1b6a237c46f0b3d)) (q (w 0x9dc33a4bb98a8a 0x1a5460b4bbd84da 0x308627c8c7a982f 0x16ec21f862f1239) (w 0x1b82621c0070b7a 0xc3a654c6bf0aca 0x1382656c10f0ada 0x1b8a2b3c10f0ace))))))) (q (q (q (q (q (q (w 0x15ac48e4cb191e2 0x102a659c0070aca 0xb144704cb58c0a 0x127424b801491c3) (w 0x161421c8582997f 0x28f60038a3c9987 0x1be237ac0070de9 0x1c4bc46f9800e)) (q (w 0x1c0e003870292f3 0x1c0237dc0070df5 0x1c3954701800e 0x1cb6003872c8e57) (w 0x1bfa393c0070e4d 0x1c39146ff800e 0x8d600382348e47 0x2cea4bdc00712f5))) (q (q (w 0x1c5c34b3b800e 0x2476003891c970f 0x2d3219fc007067d 0x1c0064b4d800e) (w 0x2d5e0038b56801b 0x3062571c00715c5 0x1c6284c19800e 0x2106003884098a3)) (q (w 0x29d2003c007192d 0x3b43b14a7586ea 0x194432a88cc992f 0x1c0438f81fc998b) (w 0x217c2fb8860998f 0x332e3a4875a9993 0x6841c74cc19982 0x1c043954ccd86ea)))) (q (q (q (w 0x334638981dc999f 0x17a2669c8e90619 0x33562d682070c16 0xc3266bc007083d) (w 0x2e2c35086ad03fe 0x7fc1234cd98db6 0x1a8435686c5061a 0x1c9c38e81fa99b7)) (q (w 0x337e245867499bb 0x7c00a801b0ff5 0x1c0c20f4ce1917a 0x33960da83a699c7) (w 0x12f435d812309e1 0x2666226899899cf 0x33a611380350441 0x1f1a675c6ad0da9))) (q (q (w 0x34c3ec4a9d953a 0x5da677c0db19db 0x271a133c26704ca 0x33c607e89c7839a) (w 0x33ce3a983fd09dd 0xb84171802b11cd 0x15ac1f184de99eb 0xfac00381c28ad7)) (q (w 0x8fc1b04cf787d2 0xfe42f64cf9846e 0x33f635b820919f7 0x1d32072c0a501c9) (w 0x31322a9c5590aa6 0xf046714559866e 0x31f635c8c7c989b 0x33fe161811505f5))))) (q (q (q (q (w 0x20da680c2070be1 0x34164688d038572 0x1b5a683c2b7106d 0x1732684c6230c52) (w 0x188c21385cb149e 0x7d42f44d0b8c4e 0x34163038d049a1b 0x2342687c6b919a9)) (q (w 0xfea688c7a3057a 0x1ae45604d1380b6 0x17a403385e69583 0x345e10d88369a2b) (w 0x2dc39e4d198be2 0x18a456982ef0d6a 0x30c09a4d1b8c4e 0x347e68387a29a3b))) (q (q (w 0x3422690c0db026d 0x34c3f24d2386a2 0x123c4814d2585c6 0x10b415b8bb50522) (w 0x234432584270862 0x1ad2693c8370572 0x189c31484b50d76 0x34ae0dd85a49a53)) (q (w 0x1072696c3e101f9 0x1adc459855b022a 0x189407e85e703ea 0xadc3d14d2f8c4e) (w 0x3414208883700e2 0x1ae437b88649a0b 0x189c07e85e703ea 0x32643128d271196)))) (q (q (q (w 0x34c6213842d0862 0x347a699c11509c9 0x1a1c69ac8d1091e 0x18943118d0508fa) (w 0x10c464c8d3107c2 0x1bda698c427085a 0x34e64328d3783ea 0x331a69dc6a705e1)) (q (w 0x33fc06380d706f6 0x1c45674cff9126 0x8c2e34cff99fe 0x213c00684d71a76) (w 0x68c3f28cff0a82 0x1c456781390186 0x1a946938893084e 0x1384259841d00a6))) (q (q (w 0x45427288d9114e 0x34e42f8856d1a3e 0x349c46588650c4e 0x10c464c8d310c4a) (w 0x34622e3c427085a 0x189c2e38b830d6e 0x34c43128d271196 0x171e213842d0862)) (q (w 0x345c2f886b709f9 0x349c46586270b8e 0x34422e3cd310c4a 0x34d267fc48b091a) (w 0x171c1f08d051a06 0x109c21684311932 0x326469a8d048b8f 0x340c213842d0862)))))) (q (q (q (q (q (w 0x34dc2f84d0387c2 0x344631386250d6e 0x136c218842d0aed 0x4e40388bb48aef) (w 0x10b4213818f0376 0x15dc2d14d198862 0x129a2bbc1151a32 0x109c2bb86851a0e)) (q (w 0x2e0a2bbc865085a 0x219468185771a22 0x32646988d271196 0x171c213842d0862) (w 0xf8467f8d048aef 0x189c31286b70be2 0x1b522d1cd271196 0x33fc2c085c78a3e))) (q (q (w 0x22cc314855b0c46 0x15dc6708d170b46 0x109c21684311932 0xf844f845779a62) (w 0x1ae42f885a38622 0x27c62478d048d0b 0xadc15c8bb511a2 0x345c2f883e1106e)) (q (w 0x10b42188c991a62 0x1ae43138625084e 0x15de69388cb0aee 0x109c15b89f11769) (w 0x1f924f8c431085a 0x1041ed4cff98be 0x33842ad8be69a07 0x17c435b86ef1166)))) (q (q (q (w 0x86c4f88bb507c2 0x1a0c4688837056e 0x32642bb86270c4a 0x232c213842d0862) (w 0x4544ff421b9a4e 0x219417688b3109e 0x7d410c86a70d6e 0xf8407e85e710fe)) (q (w 0x2ed4468848f1a0a 0x189c31282b70572 0x232c2bb821b073e 0x10b42188c991a4e) (w 0x30a210cc837084e 0x1b5210dc2fd0d3a 0x172a1cfc6230c52 0x25d2218c5cd1912))) (q (q (w 0x6644ba45778326 0x231448785cc8d07 0x189c31182450482 0x189c3128ac08483) (w 0x243e4f782f8848b 0x27c608a8aff1851 0x213c19b8bb90fc9 0x2b0625a8c2093ff)) (q (w 0x102c4538aff877e 0x12d46194c2186b2 0x6641c84c298a7e 0xa4434187c49a0b) (w 0x13c210cc21910f2 0x1ae4680495992b2 0x4d2683c6270c4a 0xcdc67f4d118206))))) (q (q (q (q (w 0x33fe3118629065a 0xc2268bc2df0991 0x34143e24d19859a 0x347e01581da9a0b) (w 0x349e12882570b75 0xc42698c8db11ad 0x28fa69ac3630206 0x6cc1c84a3f87d2)) (q (w 0x34e638a87269a6f 0x43c46c4d3b83b6 0x34fe35382ec9a7b 0x2fb26a0c60f106d) (w 0x19c1fe4bed86c6 0x17f464984e49a87 0xba26a2c48b07d2 0x36c56e4d4783a6))) (q (q (w 0x352e1ba86e69a93 0x3536317862d1239 0x3492030c06107f9 0x131a692c32d06ae) (w 0x183441b4d4f878a 0x188c46886250d12 0x69c4c14d518432 0x22f468483570fca)) (q (w 0x188c312868d08fa 0x260e46888790432 0xefc1e28ac1114d 0x2312684c3e91166) (w 0x10442098d091a82 0x232c23e86890be6 0x1a3425087a300e2 0x350610c86230c4a)))) (q (q (q (w 0x260a0f7c03f03dd 0x1f144688d511a82 0x34ce2ad8d329307 0x21e26a0c1070269) (w 0x16e26a8c8d10dda 0x338a5f0c5bd17c2 0x19543704d53818e 0x35444c14d558abe)) (q (w 0x36c1e28adc9307 0x355e38b81da9aa3 0x1e8a249c7550925 0x6cc0d788bd0942) (w 0xf2401585bc8eab 0x4ec11980a50df6 0x35662d488930272 0x25e41e280c9098d))) (q (q (w 0x2eba6adc8930c32 0x2b8c4328c8f0d76 0x2ebe38e88930206 0x213c3f2835d18bd) (w 0x2ebc09a80c7018a 0x1bec6ad88a7096a 0x2e946ac806f00d6 0x224c31186190c52)) (q (w 0x156c45985510b52 0xf0c5ae8586975f 0x34a44594d5b890a 0x229c46b88650582) (w 0x2be428289110d3e 0x4d26aec5830a0e 0x10145a68c8f15c6 0x1c7c6ac806f00d6)))))))) (q (q (q (q (q (q (q (w 0x160c6ae874b0e9a 0x2cf46ad8baf0b0a 0x6cc44986190b52 0xb046948864975f) (w 0xe3c17088b306de 0x74c2c28cff0ab6 0x342c2e6847d109e 0x2314307868b0482)) (q (w 0x86431386230c4a 0x1ac37c87308483 0x104467fc29f00de 0x2bd41f08b13049a) (w 0x34bc0498391071e 0x219423e84a506de 0x232c30682450d16 0x109c3128241175e))) (q (q (w 0x8644498623085a 0x234437588bd0366 0x109c3028240884f 0x234437588bd0366) (w 0x104c68484108483 0x11f425087a300e2 0x22f42e38586884f 0x1d5446588c5084e)) (q (w 0x17cc306860f08fa 0x20dc12086890d1a 0x189431488d11306 0x9063e282190c46) (w 0x137a213c36916fd 0x2ee2216c45b182e 0x1296311862906ba 0x171e22e86510ce9)))) (q (q (q (w 0x1d563f284a5109d 0x21e43f2835718bd 0x188c31481b3034e 0x42408987028f47) (w 0x102c2db82e091a3 0x1a141f088c50582 0x9141038d070c16 0x19dc33a864b1196)) (q (w 0x20dc12086270c4a 0x232c1f08d068b6f 0x12c4513898389be 0x2ebe41b82410d7e) (w 0x306406b81d505d1 0x121c4498619123a 0x129442785b7085a 0x9040d283890fca))) (q (q (w 0xda41b98363117a 0xdbc43287c5175e 0x1ae466a88c483ab 0x194448e88cb0c5a) (w 0x19dc33a82570c96 0x90444986190c4a 0xce43aa45b7906e 0x121c48e4d09866a)) (q (w 0xe4c2db842d1a12 0x224c30c8baf03aa 0xda41b988bd0482 0x232a0eac36f10ca) (w 0x9162f985fb048a 0x9041b7886503aa 0x192c4c141d5906e 0x327437388db10ca))))) (q (q (q (q (w 0x7543e288370482 0x10b629f839e83ab 0x1bbc2168d3d114d 0x1f140ea8d0b90f2) (w 0xf8461041d5917a 0x106446586331a0e 0x19dc33a85b70c96 0x1cb43b888370482)) (q (w 0x91412044198c32 0x294c09a4245906e 0xea4692818f0582 0x1f1410c86bb0746) (w 0x294e1be88648b6f 0x229c06d85b78b6e 0x1bbc691842d109e 0x1f141b1837510f2))) (q (q (w 0x34a619686dc9843 0x27bc26282e30a3e 0x213c45380db11b6 0x21e43778d23085a) (w 0x7544598c211a0a 0x75645e87c50c46 0x1a4c0898cdd0bb5 0x34163258a27061e)) (q (w 0x137c2328b2d1239 0x341c66a83e1118a 0x2ebc68288cb0d72 0x224c30c862506d2) (w 0xbdc3e288370482 0x2ebe1b78865048a 0x2d6c46d8d051305 0x219412282410c32)))) (q (q (q (w 0x2ebc3e28837193a 0x342c1208299052a 0xf0c2dc49838f8a 0x232c48e8cd5118a) (w 0x1afc32586510cd6 0x1b943738b5b0d26 0x20dc44986190c4a 0x91412082950532)) (q (w 0x23c402781fc975f 0x1adc5d78865121e 0x192c39188cb0e36 0x186437286e716b6) (w 0xdd412082950532 0x36c1b185b6975f 0x1f14377842d114e 0x10f4126891c8b6f))) (q (q (w 0x1afc36082e30ca2 0x27bc37384c7098a 0x2ca42db88db0dca 0x10b442788a701b6) (w 0x2ebc43c86ef1a46 0x18640ea89831166 0x22f412087c51126 0x16de03283fa83ab)) (q (w 0xe324c1cc7d07f9 0x122c6494baf8532 0x341c1f084e51927 0x7543e28245106e) (w 0x192c6564d058482 0x9043e28d051196 0xd643d188a69a17 0xf84462848b17ee)))))) (q (q (q (q (q (w 0x20dc3128d0719aa 0x231612081d50f8a 0x341e33a824f0ce1 0x33740fd872115ce) (w 0x176c2ec827300a6 0x192c34986bf0d82 0x1aec46288cb144e 0x224c30c8d0b1166)) (q (w 0x9040ea824505ee 0x9161df890c83f7 0x12c424180251699 0x161466181350272) (w 0x139427080530b06 0x2364453841d0f46 0x75412088930c32 0x902241c7c5022a))) (q (q (w 0x149c48e47a38c0e 0x7ee0fd8a5295cf 0x219468289351195 0x9040fd88b30906) (w 0x24d446288ca8907 0x120c35d81fb0482 0x17c41f08c92918b 0x23c40fa88cb0d6e)) (q (w 0x1894372890f126a 0x9040ea87c50c4e 0x7ec24188c510ca 0x3543aa41d58f46) (w 0x15b40ea41fb81b6 0x189622186708907 0x3522313c3c30815 0x110c21e86770716)))) (q (q (q (w 0xa5439547558872 0x19442e38b7f0532 0x14bc3ab875d0e4a 0x90444986190eaa) (w 0x213c0fd81d50a12 0x1f140d287e5094a 0x10dc48e4755917a 0xcbc32986510832)) (q (w 0xb8c3718d090716 0x1314264869d0d2a 0x1f94252884f0eaa 0x9044498619034a) (w 0x30840fd81d50a12 0x1f921c5c8bd0f8a 0x1bbc1d583570322 0x8640c7838b10f2))) (q (q (w 0x346a10cc8bd0f8a 0x27fc35d82cd0892 0x18a4610838f065a 0xe7a1c5c8370c46) (w 0x11044bc439f8dde 0x26dc3f2802f02be 0x147c2a284c50992 0x213c2b78187073e)) (q (w 0xe2c43c86ef1a46 0x86409a813b0092 0x7ec0ea88930c32 0x1f1445e84831166) (w 0x194459d88e682bf 0x1b8c027802f1a12 0xbe417d89e105c6 0x129434e8695109e))))) (q (q (q (q (w 0x1d543f284c50992 0x18641b781a515ea 0x22f40fd82411126 0x61e0af88650f8a) (w 0x213c1618d250dad 0x61c43c86ef1a46 0x1f1445e86230c52 0x21944ed815f10ca)) (q (w 0x22f43e281fb02be 0x61e0cc87c482bf 0x1aec6738c690e79 0x7ec469886483f7) (w 0x30a41968879030e 0x13e425a86db0dde 0x57c453853f085a 0x188c31484831166))) (q (q (w 0x57e45e81d50aa2 0x7520c3c5270b0d 0x86a0afc15f0ac6 0x75608a804d0096) (w 0x57e120860702bd 0x1c6a0fdc10f0269 0x10e433b42198e46 0x9061b1838e8437)) (q (w 0xe2e22e84610815 0x1caa10cc21903f9 0x23b21cfc37306d2 0x47c4f24419948a) (w 0x3152220c56d085b 0x2812241c6ef0a8a 0x7d417f44a581e6 0x188e250868c8c33)))) (q (q (q (w 0x289c314c6930bb5 0x117c48e473d8c96 0x10b62ae842c8eab 0x1e8e139827b0bb5) (w 0x2b623e2c2570ced 0xf1448247e5878a 0x213e48482e2906f 0x2ab2432c0e30df5)) (q (w 0x6640fd4879835e 0x229e128872a9127 0x130a459c6eb12c1 0x2e9a1e5c3cb16ba) (w 0x14ba45ec6eb0a8a 0x32323a4c7490eb6 0xfc07d475b86a2 0x29aa462cb3f168a))) (q (q (w 0x27ca465c3510dde 0x24160dc86ef0a8a 0x242636d86bd0dc1 0x1b8a4f2c671119d) (w 0x100409b49f386de 0x27fe25584c709c6 0x1cda502c1ed0ec5 0xba211ac33d046a)) (q (w 0xc4239bc33503ae 0xe9c350825d1372 0x294e0af86ef0db2 0x2ab61e383e319c5) (w 0x2cee1a886ef0755 0x2d7639e8a911269 0x17b2545c15f1515 0x2dc41854ba78422))))))) (q (q (q (q (q (q (w 0x91a610c6a10d7a 0xc341c08383039a 0x2dda646c15f0616 0x2dde36e8b530c56) (w 0x37c292852d19c5 0x124e249841281bf 0x107a58bc6c1162d 0x1b9c37284630d7e)) (q (w 0x1afc23187489927 0x17c2671c6e50dce 0x33dc65e4d058cba 0x12ac1e283c1155a) (w 0x2d445294cbd819e 0x2d4632986e694a7 0x1ec267bc19513d5 0x1612684c7af167e))) (q (q (w 0x5fe649845b02fe 0x342e36083150dc9 0x2d64293817f0bdd 0x1d5c1f1872482ff) (w 0x214a3abc43d0a5e 0x18ca68dc7d106ae 0x15143ef4d238886 0x206c4384d25916e)) (q (w 0xd9c1b887269037 0xdc61ab83a686cf 0xcb4697cd471549 0x1f8a6a3c6351232) (w 0x2ab26acc8bb0a8a 0x21c2556c3c107d6 0x1daa6aec6eb0dda 0x110c10d4d5f8df6)))) (q (q (q (w 0x86e2e385030e92 0x2142609c62b1825 0x172a6b0c8470dd6 0x1bac4334d638d52) (w 0x33406f4d6590ba 0x37e30485ca819b 0x104a579c11b15e5 0x5541c74d67804a)) (q (w 0x16b406f4d6982b6 0x91e0af824681bf 0x263a3cac15f0f29 0x57c1a1498f82be) (w 0x29ee0af8a7a8687 0x25f2550c15f1541 0x57c00a497d82be 0x24ce0af8932802b))) (q (q (w 0x972562c15f1589 0x57c56f425d82be 0x6e0af801a95bf 0x2e7200fc15f003d) (w 0x57c5d04b9d82be 0xace0af82b29743 0x26aa52bc15f14ad 0x57c3e449ab82be)) (q (w 0x24560af89148f93 0x2e2a3f8c15f0fe1 0x57c65f4b8b82be 0x20160af8804997f) (w 0x33c266cc15f19b1 0x57c4e34cf182be 0x57e0af8cda938f 0x1caa66dc0150ffd))))) (q (q (q (q (w 0x3342634d6b86d6 0x7c00d87d6819b 0x29bc3d64d6d802a 0x35c606d84c49adf) (w 0x336e00f801b19b5 0x183c0f186390b99 0x5400f87628c73 0xd0436283229ae7)) (q (w 0xa84512891504ba 0xc8e1a88b3b04f2 0xeac1d283811229 0x2a8448a8ac6944b) (w 0x1ec2563ca25068a 0x323a59dc83b01b6 0x182c5684c8f81d2 0x33d4125838c95a3))) (q (q (w 0xcd43954d7585c2 0x36c4234d77865e 0x18d42e94d798f7a 0x16a42de4d7b8c1e) (w 0x1e9c07087ae9afb 0x64409a4d7f936a 0x360e0f38ad09b03 0xc325eec10317b9)) (q (w 0x1e0a50ec1cd143a 0xabc1234d85833a 0x4544ff4d878546 0x36260878d8093ff) (w 0x270a6c5cc9110e9 0xd5c5124d8d83ce 0x14ec5884a258372 0x7c00d80209b1f)))) (q (q (q (w 0x97c36e4d91802a 0x288651087b09b27 0x1eba6cac10f0f61 0x25f436c4d97821e) (w 0x36566ca88d89b33 0x1e9c07580f10f6d 0xf8c55680cc9b37 0x22da066c5250956)) (q (w 0x31f21f1c8b91922 0xa5c1b34d9d85aa 0x35dc0ce8393071e 0x46406642938526) (w 0xa5e00d8d72819b 0x31f26b9c381048d 0xa541c84d9f859a 0x1ac443f4da186d6))) (q (q (w 0x9cc0fe4da398fa 0x1eca5afcb5f15e6 0x116c20f4da59a12 0x161457c8cc311a2) (w 0xec42ad812b01b2 0x23445fd8da491a3 0x25cc2ad88d90186 0x18ac2dd48d18956)) (q (w 0x33642d481d31b4f 0x1f043df8b450bd6 0x36346cf87ab0f4e 0x30643d987b106a2) (w 0x2364081856b078e 0x10f44b983b10ab6 0x14a4290851f098e 0x35bc25588d1098a)))))) (q (q (q (q (q (w 0x2fec2ad88d91b2e 0x81c5e548d18ab6 0xc8e377832297f7 0x369266cc1cb1689) (w 0x29544924d979a7a 0x16a46d34da586a2 0x367c0af87c10dae 0x36340e980b10f7e)) (q (w 0x28945a285eb118a 0x1eac3d883510dde 0x365c69e84bf0f7a 0x23fc2b688d11ade) (w 0x57c69e87b282bf 0x1bbc512415f8ada 0x57c53787ae91a3 0x29be1c18d7282bf))) (q (q (w 0x7ca191cbab0645 0x34f610f82270c1e 0x212446f860f0d11 0x25f44e14d7390a2) (w 0x31361e38c4c9b2f 0x359a6d3c72103f9 0xf3432c84c7090e 0x1c8439486f90ef6)) (q (w 0x175c13b81fd0e36 0x1b9c48786bf08c6 0x1441b789110236 0x46e46c84ab09be) (w 0x1c0a08cc1191559 0xe4a1e6c0c901b2 0x194c371477b8496 0x25f4140821e955b)))) (q (q (q (w 0x36a621c84129acf 0x29743d88d9f0f81 0x137c46c810307d2 0x57c2b68d6f0956) (w 0x36b62d483ca9b57 0x137c1d8811b1b55 0x46e0af84ab0ada 0x1ae46488a3919a9)) (q (w 0x1924687899e99ab 0x46c52e87ae9b57 0x19ec07e411b82be 0xb646bc84c682bf) (w 0x36c659d84c69b5f 0x36ce37584950b41 0x35ea4d5c6f11355 0x194c3394db58396))) (q (q (w 0x324c0398da89b6f 0x21d2039c3750526 0x81c0e687e111a2 0x368e3068da28527) (w 0x234438380730f65 0x1be438086fb0e06 0x38c6bf80510f56 0x131c26f80db019e)) (q (w 0xb64255809511b2 0x5fa039c56d0236 0x33c07180510e06 0x25446c84c709be) (w 0x5fe2b6811b0956 0x5fc6d780731b61 0x1ce08d82d90956 0xebc47d837519c5))))) (q (q (q (q (w 0x12ac26f8579087a 0xa4c35f8c5c82ff 0x3342bc83af0eae 0x14408183af07d2) (w 0x12ac46c84df02fe 0x336039856d0236 0x2fcc30786351ac5 0xa4e6da881e82ff)) (q (w 0x1be63d588d10f4d 0x1c1e67481f30441 0xfa41f185210231 0x33403983af078a) (w 0x236425584df07c2 0x28f437340738ada 0x15b40398d94819b 0x21ec6d1887480e7))) (q (q (w 0x1a5c0c2850a8233 0x15ac65e8c4d1926 0x1c06784c30782 0x12ac26284df00a2) (w 0x35c43da856d11b2 0x35bc08d80730956 0x1cc44a811a80e7 0x23241b18bfa80e7)) (q (w 0x18743108a410dc6 0x360c461411b8c3e 0x187452088c9078a 0xefc03988350c3e) (w 0x230c0618946830b 0xb040c28b7d098e 0x20d430f86210d3e 0x616039884d0956)))) (q (q (q (w 0xb0c43182c10235 0x187c25586210d3e 0x1ce0398835030a 0x17a208dcb970bd9) (w 0x28dc2f641859472 0x1f7406a87bc8a43 0x1d5e21e87488ad7 0xbb24a3c2eb1acd)) (q (w 0x344c1134a3783be 0x2e5e0f189e89483 0x16925fdc65d0bd1 0x1a3262ec6eb0942) (w 0x1b4c1518c938cbe 0x156c46c4cbd92fa 0x359e6d385ee99c7 0x1732522c64b1489))) (q (q (w 0x91a6b8c6350c1e 0x6d41d04d958c82 0x36a649d85cc9b4f 0x1b8c6d7c6490bd1) (w 0x1bc3298cc69b63 0x10449d4db58dc6 0x1b8a49dc5cf0b9a 0x4546714db98d2e)) (q (w 0x193c0fb85da99c7 0x36ee00781f28c9f 0x20f2621c6931885 0x1b8a6dec7cf06ae) (w 0x2ef46634dbf84ee 0x370e0f483da9b83 0x1fda65ec4951979 0x16b46b84dc599b2)))))))))) (q (q (q (q (q (w 0x23f4538893a9b8f 0x372e0f38d3e9b93 0x4e46e6c0710f19 0x336a6e7c18f036e) (w 0x29026e8c5350a86 0xb4c47484771b0e 0x374e1038c7d1b46 0x4da6dbc2951b6d)) (q (w 0x192407e4dd580d6 0x376638b81dc9baf 0x1772507c55d141d 0x131a6edc40f0096) (w 0x12442c34ddd8b6a 0xe6465344918362 0x1bec1b34ca7922a 0x6bc14d839286cf))) (q (q (w 0x378624a8d129bbf 0x24726f1c49b0b49 0x7341104de583ae 0x33a40f94de78396) (w 0x37ae1e587489bd3 0x107a6ebc3e11bad 0xcd40ee4ded890e 0x13126f7c2e305ca)) (q (w 0x35aa3abc4c70eae 0x1aa46b8436586ca 0xdd449a4d6b97e2 0x263c6c380969be3) (w 0x361c61f4df38696 0x183c31a8df30e12 0x125424d8804987f 0x35ac441817f0d86)))) (q (q (q (w 0x94411a480597e2 0xe8a6fac3151be7 0x37de15c863d14de 0x2b461e28ad10f7d) (w 0x363a6fcc4870e91 0x35c440f4d8f8a9a 0xa0412e4dfb8396 0x13840818b5c9bfb)) (q (w 0x24cc2ca8a6a9bff 0x2bf412e4e0186a2 0x2b7c15282b10d8a 0x2c418642b1874e) (w 0x2bf61d78c4c95bf 0x1b624ebcaa713ad 0x2a544f74aa78d86 0x196c3474a958582))) (q (q (w 0xf6c1aa8998989b 0x172c2e680431912 0x32262d686350c12 0x1b9432986511885) (w 0xf6a621cb170dce 0x38160f68e039332 0x29bc703c2a10745 0x23fc42e4e0999aa)) (q (w 0x253c48a82269c17 0x371e0f38dc6929f 0x2e5c48a89c70441 0x38362d6834103ce) (w 0x17342e583511c09 0x20c42d686351912 0x32262f98bfd1072 0x18d40f48e030b95))))) (q (q (w 0x1efc701c5ad1ae2 0x219a702c5f3097e 0x16b45cb88ff1c12 0x17cc7028b6d103e) (w 0x181c3028c890f82 0x18d43df4e05897e 0x379c550865d0d12 0x38143e087c70572)) (q (w 0x12fc30386051912 0x269a702c0730be6 0x181c3e34e098956 0x1cc70286ed1c1f) (w 0x38142ff80729c0b 0x1c0b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(3,15089819494550180372486),(4,1777731),(5,1062977070777794597),(6,207993875794555023565875363844),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(24,792726454290980997),(29,792726454291046533),(44,9076843046387410083975),(47,532369531816794499237045960839),(48,126457663250575),(49,218259904036963),(57,6980034645),(61,11275468937),(62,116560313417877),(63,1126023616666280117),(64,77379554490087314904318097),(71,9076770979996205965462),(74,5704802357),(75,77380144848956864486310063),(102,255044061170305523542269575212),(111,1085497268072390852),(114,163423802254450953630540414980),(116,468430992672219143),(126,1071984270166769830),(128,468429892288651341),(140,490282290748621612846049706048),(141,74357498236005668575559814),(144,88859811269309688327757847),(160,4990022473165680938140083596443780),(165,9445746394416463446176),(175,72846525433434467273851046),(176,102265387180181),(181,8154415732221310812292),(186,37887460549781589250162963966414004372),(191,9445818459158333653161),(194,609139043437913678974176051366),(195,436895898468458528),(197,35737819324438),(198,292768064666312729),(224,972895731307487380),(225,224307217989731),(226,216060880781411),(227,132504910045341),(228,56631627399206),(234,391843405828792327),(237,1315079681447600132),(238,1315106069726666756),(247,810742502202318997),(248,1026915284316102788),(249,1026919682631049348),(253,47830903496724),(254,1324114368627269638),(265,819750800968704134),(266,1035923583082487942),(267,1035927981531652230),(268,32040297616812779986280454),(269,2292174759936580771259925106393116),(270,8781695141208258961583),(278,60480052568102),(281,56631627014151),(282,32038895677780574146494492),(288,105007723020320),(290,108307734503444),(291,102266259734690),(302,9445723861023284641954),(307,8744747577974843482260),(314,30239925592079),(316,9445818439364976648352),(329,1031432078150099056),(331,119860593524904),(344,5192891138669577628096056920375441),(345,1085473625552068770),(363,100067639189659),(386,1153040266158547149),(387,104465886920854),(391,60479448473622),(393,1031424932129874068),(396,53332488675353),(401,8301904131263621832864),(403,972894631594926228),(404,1108009767241474203),(415,32038784983802034472189980),(416,1031430430090764457),(417,869298643609600157),(419,7969961830873688367239),(428,508962288934977606),(434,14905446628856175190060),(435,262463238002884740209226858500),(440,9445602264932790042781),(453,57180980633668),(463,1819512527936544812),(470,80273342496835),(475,887298196832829572),(476,896305396087570564),(477,950348591616016516),(478,124804368744580),(485,3837377684775725842509),(486,15089819494548301324294),(488,11953940565911115702276),(493,116561924366468),(494,125358017388676),(495,125358554259588),(497,67707151633324070153257056),(504,12027736550504854511622),(509,117661570228358),(510,126457663250566),(518,609136020754362200886062203014),(523,815249400096071828),(524,4169459613798886850622),(525,8892344075504718184593),(526,423386197419933718),(527,15053020595190753755202),(529,923326993851793540),(531,7382507579),(532,932334193106534532),(534,53332152950839),(535,986377388634980484),(536,71335183677961894102401192),(537,119860593524899),(544,5839003703),(548,968374537145360519),(562,7584014415),(564,9445818439365111021737),(565,10810269458237556883522),(567,9445746396616225054880),(577,129757473153181),(584,508960090381033489),(585,152464114761132892237933292391890264653832),(594,8449599696438547423365),(627,5839020054),(631,999917878962077846),(634,53332152991769),(644,52232909922324),(652,6979870728),(656,609136625549358419929361334407),(681,119687567288493311217205314),(683,53332421115933),(684,382841706011574301),(688,53331683303456),(691,50033618206745),(693,1008892084881104917),(699,4362469405),(710,74357239909522245437104278),(721,609126650398519927660924878935),(725,1085494515534733448),(727,15436906723),(731,117661570228375),(735,9445818460807936712880),(739,508963938873499696),(757,869295345544569001),(759,123314344747336099095494722),(780,91813382119446),(785,77380144857966263972266129),(786,4169459613798215843917),(787,468429891953074246),(788,554003234286264358),(792,1639371844329504812),(793,1639370194458083372),(796,1085493419445690537),(801,8449626711987856973988),(803,1080994217999302828),(806,62129319985231),(807,4169432591651031146543),(812,13503521126143398363182),(817,131957436039342),(818,131407076245678),(823,4021795576570601553969),(833,4362469401),(834,4827785482278566801817606686490711),(867,110016382124033657992216644),(890,1751936540138848260),(891,3691298841),(892,8301904128514036301848),(893,1787965337157812228),(894,1153027620096827559),(895,1751958533056086060),(896,1823994134176776196),(897,1842008532686258180),(898,959366236768223379),(899,70126110063690805182537894),(900,1153054011127464123),(901,3691421721),(903,887268507200036900),(904,981901280825409620),(906,3252517),(908,3350821),(910,3252519),(912,3350823),(913,1769972931565568044),(914,14352044320389790793794),(915,1783483730447679532),(916,14499618272979467206722),(917,1819512527466643500),(918,1842030525603495980),(921,2271773491464582780496249394085892),(922,15053034108739421585474),(923,454899300049461268),(925,3350845),(926,508963939410493478),(927,3318085),(928,9076883578782177681577),(930,3318087),(932,262472305979671133941301526556),(933,14942340130748496445506),(934,14610298737421724516418),(935,1153054010456604885),(936,62129320009798),(937,69823657410009289765077124),(938,2251609936497483573855380341899308),(939,2150173129678587115110931150110740),(941,103915996053532),(942,3318109),(943,1044961022799421613),(944,80273342496875),(945,92368775725188),(946,1026900988382969956),(948,954843394345042004),(950,2990429),(954,14610325770565971460142),(955,864771401797632064),(957,292766964148117536),(958,1080944183911415920),(959,963850593599782998),(960,819735405523927094),(963,59380540940324),(964,657604719426961424),(970,1040435979809554582),(977,468430992672546863),(980,32946918338680239438708780),(987,80273342496792),(994,4169432579004164341805),(996,1013416031312691345),(1003,1035908187637710950),(1010,6936790980428728860757),(1012,1130530513351917630),(1014,436900846605934617),(1016,633898146602650137418580377757),(1018,14942159953224739758086),(1020,114905475432480),(1021,1008886589873487968),(1023,810728206269186100),(1024,77379702055031054783651988),(1026,5192893614853068380491170476007580),(1028,140751784026269),(1030,594282856124500891624589729940),(1032,633897844075997771393242734740),(1034,8523251546599468048471),(1035,454892702778163205),(1037,995401077208121372),(1038,140752186679453),(1044,3837377668281373466660),(1051,468429892288667684),(1056,2150098844208105591415719610859524),(1063,9224435007316671479828),(1066,131957436039345),(1067,47833118335026),(1074,119989023840511190087385094),(1077,8560329705973257527462),(1084,508942496181723153),(1087,8560329705973257527465),(1089,5192893614852883859007237852045468),(1091,9445858997602831007948),(1093,77380107959970118544023749),(1095,77380107919436072361828500),(1096,33539064520742),(1097,47833118089236),(1098,5838921781),(1099,32989040254996),(1101,4362567712),(1107,14905446626656816316453),(1113,1126032413094748317),(1118,8892344052960971694228),(1122,7822288782598394314898),(1125,8412728728486946447528),(1128,8301904128514037399709),(1129,35738154885152),(1130,35738154885149),(1131,56631157776466),(1132,51682885672982),(1133,6308913214),(1134,108313439240333),(1135,1067452075250319412),(1136,382838957635182617),(1137,382838957366747161),(1138,382835107532316694),(1139,30225580658762184805892100),(1140,1071984270166614182),(1141,391843406298685460),(1142,67077793439806),(1143,292763116058705949),(1144,67624126308374),(1145,51681207705622),(1146,51682885394454),(1147,9445795936212126179476),(1148,34088551882774),(1149,4362510365),(1150,1031427680908943508),(1151,5839167543),(1152,2271904730338006202848682145497134),(1153,508967237945262128),(1154,8302034749948547309725),(1155,1085495068914892996),(1156,1062970470955860062),(1157,60479448473670),(1158,47834460618772),(1159,51681207705638),(1160,67076518060087),(1161,1026943867390058592),(1162,869296994543542434),(1163,30240126828564),(1164,1153054011127726268),(1165,140753327587507),(1166,262470492037476332793191841836),(1167,9224480048822248685746),(1168,103366241001619),(1169,117110606307475),(1170,1153058958325850293),(1171,123709488275604),(1172,77380144848956864553558185),(1173,990910679707459732),(1174,51682885550142),(1175,468429891147554852),(1176,1153058958325751965),(1177,77379665039928123897168032),(1178,62129319952446),(1179,972894631594533012),(1180,103366375415956),(1181,8560320698774942154901),(1182,1153054010523623612),(1183,1153054009516851357),(1184,131956697014296),(1185,53332153073696),(1186,8781695141206178586793),(1187,472950223430474610530191581320),(1188,125357547167876),(1189,855784546259771542),(1190,1126023616867565729),(1191,8560158547195238596744),(1192,140752253845613),(1193,35737819283488),(1194,6308978750),(1195,9445818464106941554896),(1196,74357129233564150579642518),(1197,123709756727450),(1198,9445746397715736690893),(1199,46733808001044),(1200,1153058958661296285),(1201,51682885484566),(1202,968374537145335958),(1203,118208439959606),(1204,100617461932180),(1205,35738154885168),(1206,35737819299878),(1207,9076816018191838306482),(1208,45633759518740),(1209,53332153090118),(1210,4362469408),(1211,6510092336),(1212,262468981064678267941168398340),(1213,14647138180723541983236),(1214,103915996954786),(1215,32989040255012),(1216,130618134431408136),(1217,62267022338551338585211014),(1218,1044961022799618212),(1219,1044931881915940873),(1220,3837386668333064380454),(1221,34088551882790),(1222,62871706505693199774892168),(1223,103915527094429),(1224,8188076094),(1225,486445941139333188),(1226,3984965149814021595204),(1227,9224412492627606724791),(1228,140751247286460),(1229,9076816018191838306487),(1230,16845094974),(1231,1080990366486618164),(1232,100617461932165),(1233,35737819324454),(1234,1108009767845642418),(1235,436895898602479645),(1236,90713266470932),(1237,72846082535909921343668381),(1238,1026926273861558336),(1239,508960090381361177),(1240,62128917299217),(1241,55531511914578),(1242,810733700538114069),(1243,414377898519330836),(1244,9445602263833211363488),(1245,1026919676791791668),(1246,8892402627796626964589),(1247,1026920776303419446),(1248,81919790981188),(1249,103366375415972),(1250,9076816013242425368754),(1251,1040433780048076967),(1252,12818792558),(1253,62871263824369476659413128),(1254,1031427681043259565),(1255,1044961022798503973),(1256,508963939007643716),(1257,554002134774620228),(1258,122603734704231),(1259,75868507742891839291818125),(1260,75318694191124),(1261,30238717452308),(1262,436895897662758937),(1263,121510263562405),(1264,382835108740366361),(1265,382836208453287961),(1266,8854932610720404930640),(1267,92368640614409),(1268,1044961022799356068),(1269,436900846605959197),(1270,864776896871931929),(1271,6308741171),(1272,391851654649405465),(1273,67077591801911),(1274,1040437078246555702),(1275,436900845532217353),(1276,9224227824150620070042),(1277,8744621485983115149468),(1278,17593863929861),(1279,391859900516605972),(1280,8560320698775009263749),(1281,62870636653085369849487502),(1282,8449424029661579591814),(1283,117659019255903),(1284,9224480046622218576019),(1285,9076811516241478590614),(1286,83018967040070),(1287,53332488675393),(1288,6510313504),(1289,67625669918740),(1290,972895731307806868),(1291,88515048620092),(1292,8188051521),(1293,8187994177),(1294,1108003168359694499),(1295,6912925718),(1296,819740899793092629),(1297,954848893044170884),(1298,77379554359464781218594973),(1299,67077793439838),(1300,12886466733),(1301,14362534021),(1302,74357239914028594649227462),(1303,972895730301067411),(1304,468429892288282644),(1305,8412580035474758303764),(1306,1026924081684324520),(1307,846776247694762153),(1308,131957435981998),(1309,66497856833789775383339156),(1310,33551491928950896100589612),(1311,468430992404308006),(1312,70125593671962976278880422),(1313,77379554490089513994952849),(1314,554004883553706054),(1315,140754267111533),(1316,77380144799408473029337248),(1317,77379554476576516559077533),(1318,9076870067985174544455),(1319,116561924366501),(1320,1107986125593821207),(1321,42539859952030084525740466229566767254),(1322,138001327235220),(1323,1085473625350619296),(1324,56631157776406),(1325,9224385452886423937159),(1326,5839003673),(1327,609134509597110200597730304150),(1328,103366240837765),(1329,9076843046387409870919),(1330,1153058959735431356),(1331,1126023614854242461),(1332,1067410293070250052),(1333,9445759907413227905192),(1334,8560320698771720708229),(1335,869299743725289634),(1336,124807187701924),(1337,508963937061052424),(1338,4362567705),(1339,8892371100950437871782),(1340,8449626707038779580580),(1341,77380144655275140729553056),(1342,1040432131183132807),(1343,1130533264211607716),(1344,9076662876011016405140),(1345,1031423832416747653),(1346,1108016912255041711),(1347,1107986125795221654),(1348,77380144857964064949264560),(1349,9261089783251350077590),(1350,495453140528439334),(1351,1040435979809628310),(1352,100615380787239),(1353,508966138500931632),(1354,1107986124787925043),(1355,495453140528439383),(1356,292749920375586836),(1357,116558702747783),(1358,131951059673112),(1359,1013428677710069908),(1360,106115557081250),(1361,9076870068535266418886),(1362,9445795941160196800676),(1363,140752254099644),(1364,6912925721),(1365,8855256909476329611329),(1366,67077793103919),(1367,959366238378991749),(1368,824258248953725061),(1369,1080989267109158966),(1370,125356540239926),(1371,125358553505876),(1372,63777589254200074196631684),(1373,77380144799411771899838671),(1374,125356406022196),(1375,62129655119889),(1376,123709488275652),(1377,1153051261274652829),(1378,77378373745326065200660625),(1379,9445602261084029599904),(1380,544757998046166471821327204422),(1381,990909030103941189),(1382,16040017982),(1383,391843405828882440),(1384,69822697967620231667425304),(1385,103366241173637),(1386,454914145603788825),(1387,508963939007627272),(1388,56826191711672146827321412),(1389,9445845486803948634293),(1390,382843355748802580),(1391,9076622340864584360083),(1392,7674638256168252833801),(1393,14647012062339038109700),(1394,6510305342),(1395,17614238568165740802326436309092384812),(1396,9261373529272213880982),(1397,144131132672245765),(1398,6308683801),(1399,62129588469808),(1400,131957436063921),(1401,47832917008403),(1402,34088551653395),(1403,53332421550148),(1404,53332421550112),(1405,46731391868947),(1406,32039855016569794759639046),(1407,123709488275525),(1408,140752253845691),(1409,14966276158),(1410,7382769719),(1411,959366236432547907),(1412,972894631594729629),(1413,1026940575633997924),(1414,62129387135043),(1415,1153054010523426989),(1416,981897982156210240),(1417,3691388975),(1418,121501739794452),(1419,770107),(1420,549493036716564530),(1421,508966138500931664),(1422,34088551858201),(1423,990910679573217301),(1424,54432000286740),(1425,35737819324441),(1426,8187682863),(1427,140753327849683),(1428,6308634671),(1429,33853944744784538091667500),(1430,508963939276185677),(1431,9076622340864584368191),(1432,1639371844329504817),(1433,58830852235300),(1434,30239858483222),(1435,468430992873758767),(1436,7859209291242790887558),(1437,819754093932625941),(1438,3837386691975785865248),(1439,106115154485396),(1440,486445941273698372),(1441,119687567288490562035482690),(1442,106115154485412),(1443,1157525167309062198),(1444,33853944758301934177763372),(1445,468429892825489444),(1446,17614157431096058850378155918396276740),(1447,9076798003793396162710),(1448,62128715710511),(1449,9445723861023552995476),(1450,9445723863772332064916),(1451,33853944681723146380099628),(1452,876638),(1453,6308765755),(1454,6752183933051188600926),(1455,10847144930335655092230),(1456,990910129817288852),(1457,140754267373677),(1458,436896998047211552),(1459,108312969494662),(1460,468427692124086289),(1461,74357461157846294518423702),(1462,16107995241),(1463,8117535783463230546077),(1464,12818792542),(1465,972895727079120967),(1466,972895730300346391),(1467,633891797970984509971146514500),(1468,131951059804241),(1469,35737349513248),(1470,58830852235332),(1471,7382483003),(1472,74357830281905344559374511),(1473,981902380337037398),(1474,9445602263833748308143),(1475,2150168177918171692144604718940204),(1476,50583642480708),(1477,8707854090377985540253),(1478,468429891281420293),(1479,959372835784401053),(1480,16040018014),(1481,30238717452296),(1482,8412688192243149996164),(1483,1044961022799356073),(1484,712759),(1485,4990047236500344315675665480597638),(1486,77380476912842898882805922),(1487,123157516910679),(1488,1026940575633998021),(1489,14942340134597927993410),(1490,14610298741271156064322),(1491,74357498236005667501957255),(1492,121502545199136),(1493,12617949347),(1494,9445602263833278390417),(1495,508942496182009901),(1496,9076798001593969074199),(1497,85771571437601),(1498,981897982155816976),(1499,66801010733996155004666020),(1500,1126029664315736221),(1501,15053002578593220976646),(1502,508963937866604583),(1503,17593863946247),(1504,31435871794158843363450912),(1505,70126147164355531113824388),(1506,35737819299862),(1507,35737819299865),(1508,130307430326404),(1509,1040435979809603750),(1510,807168341448901064183173906457),(1511,8560081976655523119113),(1512,463904850171019311),(1513,463906499438460975),(1514,463901001544548359),(1515,468430992672694351),(1516,7084310912915574169664),(1517,109408386940996),(1518,83018967064646),(1519,9076653868811560542377),(1520,88255422209552704338296836),(1521,119859250946199),(1522,62128917299292),(1523,53332622385169),(1524,436900846606229533),(1525,67626878091351),(1526,100616454529047),(1527,1126032413833306332),(1528,1126032413363544284),(1529,1153058959735431388),(1530,468429892288561160),(1531,62128917299232),(1532,609136020532996765652402487430),(1533,74357830281905344559308966),(1534,15436415081),(1535,106115557031964),(1536,7584096288),(1537,7584096285),(1538,8892375604550803300525),(1539,16107503721),(1540,53332153073729),(1541,1062977070912282788),(1542,66498779337626646268231814),(1543,9076770979996407218326),(1544,959366237707739270),(1545,1067450426050068584),(1546,423386199232012313),(1547,62128715882575),(1548,2150168177918503742550628370685956),(1549,1013430876867567764),(1550,508963937061117969),(1551,1153051262080164028),(1552,1130504123730542686),(1553,55531511914516),(1554,508966138433806372),(1555,53332622835737),(1556,1013428677844312197),(1557,35738154885145),(1558,53332488200217),(1559,8302034753247350628512),(1560,9224480049372071608498),(1561,990910679573217413),(1562,66498779337639292866560134),(1563,238708374383042582),(1564,70126147096801536703266948),(1565,436896998315532317),(1566,53332622934045),(1567,77380144817417920649117853),(1568,6510272579),(1569,2292174759936765234195413307211812),(1570,7584096323),(1571,77379554490089513994952861),(1572,1085493419378966716),(1573,436884902009823261),(1574,77380144830941916288377008),(1575,8523368657784919343254),(1576,262470492037476332793527459884),(1577,7932955736241568268438),(1578,1153051261744455837),(1579,1130525566757953671),(1580,1153058958325850269),(1581,71637304411861567680061588),(1582,8892344074404938121361),(1583,1126029663510429853),(1584,9445858986603217920155),(1585,53332622934041),(1586,752158319288533062),(1587,4501446951832146714645),(1588,9076798002144061571207),(1589,121506840191070),(1590,1085495068914892964),(1591,70126147164364328817426564),(1592,9445746396616225063007),(1593,9445746396616224137297),(1594,132507057561732),(1595,17593863946257),(1596,292763116192899092),(1597,1013428677710069956),(1598,1040432131183288470),(1599,98410317651988),(1600,74357719601440902301950087),(1601,1126035161941164083),(1602,137454792704093),(1603,9445858986602882359442),(1604,77379074744110614607372388),(1605,584377824689863841435209760933),(1606,9076667379610442629270),(1607,88859885128367218314625047),(1608,1040457421293019305),(1609,77380144848943670346776751),(1610,1085497267333898397),(1611,7859069666459330330756),(1612,119860593524760),(1613,16108011625),(1614,423386197889835033),(1615,29139004497942),(1616,6510329873),(1617,1153051262214217885),(1618,5839003670),(1619,636375536251859229494211821730),(1620,7382720599),(1621,140752253198397),(1622,7382687769),(1623,468429893161099300),(1624,60477300727830),(1625,262472003526792244406432153644),(1626,55530706485316),(1627,62128917282903),(1628,1130524467044843668),(1629,1153058957856047261),(1630,5192893613643994928375507268739234),(1631,1013429776952729733),(1632,2150165702038314504837535380291612),(1633,53332622811168),(1634,131956831281231),(1635,30830043577577798159613956),(1636,1035953270835454006),(1637,12876304794493026664514),(1638,6510092348),(1639,262463237744553761983627837444),(1640,1747451633954234372),(1641,74357719601440899416244374),(1642,8855477612800871088297),(1643,2150158272886700134584118252052486),(1644,106115154485411),(1645,981897982156111924),(1646,32038674285319895036256262),(1647,508967238012510256),(1648,1008926177124515936),(1649,436896998315450393),(1650,77378373754336014173970577),(1651,999917878961954963),(1652,1044931881915957381),(1653,140753327849651),(1654,7822122094977765023765),(1655,954848886466486293),(1656,71939646596761015184359593),(1657,549710667369995814319500083332),(1658,247607957346947703477347958790),(1659,53332622876701),(1660,864795044384989340),(1661,74357498236005668642668679),(1662,8560329705974398263431),(1663,2271793298505211346584496205070345),(1664,74357719596934552016576681),(1665,116561924366485),(1666,74357830277398994273820838),(1667,508967238012370989),(1668,869276095567265816),(1669,6308732987),(1670,9076870068535266394151),(1671,1071983720276615337),(1672,83015275585556),(1673,117661570228361),(1674,9076870068535266394247),(1675,3394583752918373408805),(1676,1107989974220185766),(1677,851280389426561052),(1678,81915763957782),(1679,1315079681447600149),(1680,382835107062530056),(1681,1639370194458222636),(1682,1026942217787015196),(1683,468429893160902701),(1684,140753327849533),(1685,77379554481080115716956305),(1686,1071984270166507591),(1687,633896635187071649302821904404),(1688,56631157776446),(1689,436896997308817433),(1690,9076622340864583655447),(1691,436884902143983641),(1692,1319612968828518444),(1693,32038674276312695781498884),(1694,596741507091464576815783280772),(1695,135802303979684),(1696,247715573369307155),(1697,126457663250599),(1698,4169428084752600719385),(1699,77380144817425069285744660),(1700,382843355748802585),(1701,7382745153),(1702,2292182188181463838263381710028846),(1703,55531042127892),(1704,454910295635566617),(1705,17614096554156082120614521895129235460),(1706,67077122302031),(1707,1819482839713095684),(1708,121503216304156),(1709,3837377684776531107872),(1710,141303418191936),(1711,1643850149081956356),(1712,1157524067797696564),(1713,1130533264413204676),(1714,1157525167309324342),(1715,17614339990118186069326309215617474566),(1716,418870503634346005),(1717,8892362091552495181988),(1718,1035947774888738918),(1719,11275001941),(1720,1085493419445657764),(1721,633897237842002364170351968308),(1722,2028404388097684947838993942331398),(1723,14905446628856040955950),(1724,1008905279020638229),(1725,1085493417432391844),(1726,468430992873914404),(1727,98966516178965),(1728,15944596504596),(1729,1040457421158785193),(1730,79169199546392),(1731,1085469776657326242),(1732,47830702170132),(1733,69218308948382454345678912),(1734,1031427681043259561),(1735,995408780232728640),(1736,981897982155915292),(1737,1153051261744292005),(1738,1067479018251862178),(1739,824258249289400482),(1740,9445858986604560236706),(1741,815233455163146264),(1742,1040432130579153043),(1743,1040432131384615062),(1744,508942495712141344),(1745,8892371083905859920022),(1746,1153042463839395988),(1747,7121298999746992775313),(1748,70126147164364328347664516),(1749,72543998609921208654618676),(1750,3837386693624248025165),(1751,9076843046387410321519),(1752,74357498236005665353973822),(1753,8892344075504718569632),(1754,20273019100564897278354100440029798406),(1755,508966138500620335),(1756,7382482995),(1757,1026919682631049351),(1758,851279289914916892),(1759,67074370428967),(1760,2292169807571370293487072987627524),(1761,8449563661043385049253),(1762,100617461981248),(1763,1085494519158710441),(1764,70126147101300738351243428),(1765,1112515014659842217),(1766,810727101253754889),(1767,68008718906355281675100182),(1768,1013431426019131444),(1769,596757225156450573984237633686),(1770,13745371906055),(1771,1044962118283944007),(1772,1819509227992162308),(1773,3837386691973973835783),(1774,3726688205987186515988),(1775,508942496047505425),(1776,8892344071105933795465),(1777,77380144799410672119685280),(1778,17614319690372888063741565640496234533),(1779,127555161366691),(1780,574473093641755076055350427813),(1781,1182081069770253497540512980295002972259631132),(1782,123314603042283878139674690),(1783,88255274473445787856699396),(1784,62129319952449),(1785,32038895677780574146437148),(1786,32038895686789422668619804),(1787,633898146639372471188912939170),(1788,2292174757518618429041630098505756),(1789,1031448570824515696),(1790,9445723862673290305698),(1791,55312525679960935505780818),(1792,633894217187844955014767640738),(1793,633898146455076189779592183977),(1794,106108711247896),(1795,9445602264933595472041),(1796,436896998315434013),(1797,1008906378532282453),(1798,70126220964840975633817762),(1799,16106987544)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2689477,get4 s2689477 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2689477 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8724fcc6c513f1 0x6142f64e11850a 0x17ac5378bca830b 0x29ba709c2cd040e) (w 0x63c6884e158bd6 0x1e270bcac71296 0x26744924e1980ae 0x9e40c785830a3e)) (q (w 0x386e15c83a306c6 0x379a46cc11511b1 0x34946d24e1d8572 0x349606180d511fa) (w 0x1c1a70fc0db13fd 0x2c540bf470783fe 0x2c56255890d077e 0x35e270bca6f1c2d))) (q (q (w 0x23664ff88d90ab6 0x2a824ffc51f1a8d 0x380c710c6890cba 0x212c46f82b91c07) (w 0x17cc3f78abd10a2 0x218431a8e029c47 0x2302701c2b910be 0x4d40818dd3162a)) (q (w 0x12fc7018ac7031e 0x2c5603985f309b6 0x7444078da90525 0x385a149c0130396) (w 0x219c2d68cd5172e 0x17fc58a8c9b16da 0x18142f98c890526 0x387c25f80730c0e)))) (q (q (q (w 0x17fc6448e2301b6 0x12fc03986070c0a 0x19845204b159c0a 0x335468782071c22) (w 0x20e42d68b4710fe 0x326c5b688d90be6 0x1bb437780730c0e 0x236670284db162a)) (q (w 0x3722520c7090565 0x156c70d4b1583ce 0x34944754da986a2 0x384c0c7885f1b52) (w 0x2c5446388c104f2 0xd4425f8c890526 0x17fc2f986050c0e 0x2c5441c427980e6))) (q (q (w 0x17cc13c86ed16da 0x23641a880730c0e 0x2c4213cce05097e 0x1fc444142938a86) (w 0x7a41ed8447089a 0x18d42d68d710b96 0x17fc43d887310ea 0x17cc3fb86070c0a)) (q (w 0x9e403984bf104a 0x236631d86909107 0x21d2644c60500e5 0x17342d68d258bfe) (w 0x21cc31a882503ce 0x9e403985f31912 0x19842f448839106 0x1b145888247138e))))) (q (q (q (q (w 0x36a63fb86a10d86 0x21ea6e4c51f0985 0x1cc4418e038c0e 0xa8c345488384f2) (w 0x11342238b8b0cba 0x35c42e581e907b6 0x21d43e985ad172e 0x18d441285ff1c12)) (q (w 0x17cc3fb84bf1aba 0x21cc41e888300e6 0x1cc70182791912 0x371c43a488384f2) (w 0x1cc30285ff10e6 0x380c13c88251106 0x91a13cc27900e6 0x2e0436e88838c7a))) (q (q (w 0x371e36c86a90d8a 0x1a1a669c6b919a5 0x6943ee46878cbe 0x1b0c29d86da9c0b) (w 0x38260fa8dd68a77 0x1aa43628b81048d 0x386e36182969c2f 0x3652605c6091815)) (q (w 0x153436a4d958d8a 0x1aa42184e1f8c7e 0x365436e4e238daa 0xd826cac98f0db2) (w 0xf6c5e14e25863a 0x19046c989e89787 0x364e161855893d3 0x102a713c6df0ce9)))) (q (q (q (w 0xa546bb4e29890e 0x38b62a28d949c57 0x30a2557c2cd155d 0x180c5964c2989f2) (w 0x16fe37585be965b 0x2e026fdc1d11bf5 0xecc4bc4b818d72 0x2d5e1278b5692f3)) (q (w 0x2a4a2b3c4b10acd 0x1aec4ac4a938bf6 0x3963da80e492b3 0x26aa50ec1cf1439) (w 0x158c4d849ab8372 0x353630d8d4c9363 0x38326fbc6ed1bed 0x7dc4c44e0d8c16))) (q (q (w 0x30863568c209313 0x2d7a6c4c0d31b11 0x1bbc7004005800a 0x374e3068dd296bf) (w 0x36a265ec6eb1979 0x2bbc10d4da98d52 0x24861ae89208437 0x172461a800f1791)) (q (w 0x1ab436d86b309ae 0x3d417a854b05de 0x17e454b4aef86ba 0xc8e1a88322952f) (w 0x30d61ae854514d5 0x179a700c5c50db9 0x5642644e2f88da 0x38ce57e84c69c63)))))) (q (q (q (q (q (w 0x220a71ac497052d 0x220e36c86dd0d8a 0x79c6b84e37931e 0x38ee038813a9c73) (w 0x1ab41884e3d835e 0x11dc2db4e3f8d42 0x16de6878c911ba6 0x147c1df8d630db5)) (q (w 0x390612b86729ac7 0x1b9a453c701114d 0x3543e64a6394c6 0x6b40d987a69c87) (w 0x1eac06a87ca9c8b 0x1b1413181749c8f 0x5d640e86dd16a6 0x24c25a9ce430f59))) (q (q (w 0x5d61ae854502ea 0x20340bb89d71771 0x5d4375835d0a8a 0x275e6a685b882eb) (w 0x1f843ef85f900e5 0x1312721c55b17d2 0x17cc255890d1ac6 0x18144184d6380e6)) (q (w 0x243c70486e69c93 0x1b6a725c55b12e6 0xf6a6e4c6351b92 0xdbc7254e4d888e) (w 0x39461b788229c9f 0x322e2d68c8b1815 0xa341f08bdd0f29 0x1ae4106821d0bda)))) (q (q (q (w 0x2f762d680730be6 0xdd42b68a6309bd 0x22e2729c6b914c7 0x17fc46049139226) (w 0x1b9a72bcc891cab 0x1ac4324831106c6 0xf8408185ed01fa 0x156c35c897309c2)) (q (w 0x22dc727885e9cb3 0x1cc2f984ab1912 0x1ac40818c7c9c9f 0x12ac2b68a6309c2) (w 0x393c03986b90be6 0x374a531c2791ade 0x15b442f84e10206 0x136c644880f11fe))) (q (q (w 0x1cc72b8d6f0956 0x25cc2018c089913 0x17cc2558e531c16 0x32242d6827900e6) (w 0x18d42a287f09813 0x374e37586671bf6 0x374c402854307b5 0x172c0f48c090dd6)) (q (w 0x17cc25f85ad1816 0x35bc13c838700e6 0x35ea402cc890c6a 0xcb41df82e903a6) (w 0x35bc2558d63098e 0x17fc3e04c098c6a 0x382e2ff88609ac7 0x1cc60480db1ac5))))) (q (q (q (q (w 0x212a604c8051912 0x20146048e4f8bfe 0x17dc3e0480580e6 0x10044b94c098f7e) (w 0x12ac0d9890d0276 0x1cc48982791812 0x30c4b48e429813 0x244c40282791812)) (q (w 0x3322604c07314c6 0x1cc5318c0911fe 0x3ec0588a8691ff 0xc4c1ae897d0082) (w 0x30ec3d34a639b1a 0x2434510856b19c6 0xefc5318dc906ba 0x35c46bd86a30d52))) (q (q (w 0x12fc47f81e71bf6 0x199c6b782790956 0x2c0412344ab900a 0x181472a48ff92fa) (w 0x298e30287be921b 0x1a3a407c605101d 0x19742d58cf11bc2 0x16ae47f823f0546)) (q (w 0x6c00f80150779 0x1aa45328cbd1603 0x35ac6b885350a86 0x1bac64481e71bf6) (w 0x35bc33388050956 0x201635486d88957 0x30262558b6d00e5 0x212a61dc28d19a9)))) (q (q (q (w 0x3352644c8510bf6 0x17cc2d68b9717ba 0x35bc60484ab00e6 0x2f7625580731936) (w 0x33d265ec60710cd 0x2142117c22f065e 0x12ac5554cc98c0e 0x1cc303827917ba)) (q (w 0x2f76081818a9557 0x302455582451b05 0xc4c65e42459ade 0xb045e24ce38186) (w 0x3543f3835d05e6 0x9e40f387c7022a 0x30245558ce30186 0x181c0398d6f0956))) (q (q (w 0x1cc64d8073048a 0x9e641582458956 0x1cdc17481d91081 0x14e42a382968957) (w 0x3b425c89369557 0x1e0c1ab8ac49813 0x63c0ca819f0f4e 0x152c62a4ce38f56)) (q (w 0x33d632e868e98ab 0x9726b5c03f09b1 0x25ca12ec3a7054a 0x101460c82a58962) (w 0xe9a6b7c06f08fe 0x35c61ab8e37054e 0x16126bdc19b03f5 0xb041884dc996ca))))))) (q (q (q (q (q (q (w 0xc5401388a69bc3 0x32ee65d87a6914f 0xb8c537820d1bc1 0x1ae419683551542) (w 0x390e10682469bc3 0xe426bdcd7b0f59 0xe7c715c38f1c56 0x20c07981769ca7)) (q (w 0x395644988248107 0x395e29a85430e21 0x396e31f83d30ba1 0x19da6bdcd7b105d) (w 0x97272ec2550496 0x13841ab88db06c6 0x6442b6878b0f9a 0x1fac0878135032e))) (q (q (w 0x7ea72fc6ef0a7e 0x35ec72f8e61831e 0xeaa13cce5504f2 0x1eb21d2c3a51bfa) (w 0x98c0f9427984f2 0x88a6bdc22119d2 0xa041234dfd90aa 0x3956324830e8503)) (q (w 0x2e6e10386b91735 0x19c272fc32d14e9 0x98c1104e63890e 0x1ab41cb8a6f0dae) (w 0x2b1c1038c7d060e 0xd543838aa09ccb 0x1ae46e382b90b6e 0x3642383c6ef0a7e)))) (q (q (q (w 0x371e2a585390a8e 0x69454c8d35071d 0x4ec1488bce9a6b 0xa641cf4bcf8726) (w 0xc6628f83189ccf 0x31fe19b8c7f1a69 0x34d62d681e91401 0x192407e88e90b45)) (q (w 0x1a5446d86e106c6 0x168e35c855b1cb2 0x396629f85450fb1 0x21fc0e984771bf9) (w 0xb0435888e905ca 0x19fc5784dfd840e 0xf8411185a101fa 0x23d427180690aa2))) (q (q (w 0x32ca33fc69d026e 0x2ab42de85bb087e 0x1a5c34d82db13de 0x37f402c8b9a85b7) (w 0x21fa578c6b90d62 0x343a6fec3bd0772 0xb1416d4c3b9876 0x139216dc2e905ca)) (q (w 0x32b42b686491a5a 0x39a613c8207021e 0x39ae19883390e55 0x399e1c78e670725) (w 0x1bc736cb2d1831 0x159c2b6813709c2 0x21dc4348465021e 0x182c439860d10f6))))) (q (q (q (q (w 0xf0c24384449cdf 0x1afc28544458c5a 0x398a2b2c5650962 0x398e654841f0c5a) (w 0x39c6199833b0e55 0x76440b83c9125d 0x12cc16380ae925f 0x11142b2841f0e06)) (q (w 0x2be0ac815702a2 0x1c0c42086531cc5 0xb8c17482c703ae 0x12c4596874c82a3) (w 0x11942b2c4e112f6 0x111c1ee4e738ab6 0x39a44498e6e9ceb 0x39845634e6984f2))) (q (q (w 0xb6c45f4e618dde 0x158c12483e31176 0x138c1b18a6f07c2 0xcb434e88f50742) (w 0x87c0e982e905ca 0x63c0348ac7194e 0x43c09a813709ce 0x398410386b90baa)) (q (w 0xf8e0cd8bf685b7 0xb6c423855d10a2 0xb6e2f9860d1cc2 0x4d40818de11cc9) (w 0x4da271cac7031e 0x89c0348af114a2 0x1ae427186ed194e 0x168c42344e3840e)))) (q (q (q (w 0x398410384db09c6 0x1ae47348a1d05b6 0x1b9216dc27909b6 0x1b641b186bd0ada) (w 0x54419683a7874e 0x1c4035878f056e 0xc09a8137031e 0x183443385f310c6)) (q (w 0x14fc377860b10be 0x43c429824510b2 0x138e306886708ca 0x43c43180031ce5) (w 0x24bc44984e310ba 0x1834305886710be 0x8ac6bb44e38be6 0x214a273ce531cce))) (q (q (w 0x1e02449c2db1126 0x1b8c07686491902 0x1a8435e880d01e6 0x1b6436e87d106c6) (w 0xcb405782b1100a 0x218c001885f02a2 0x91442c853f0dde 0x2be433818f0fe6)) (q (w 0xba44e381d30cfd 0x1bbc196834505c6 0x2e5c1d38135031e 0x1e3c15b80af0b5a) (w 0x181c232807100de 0x14fc37784e300d6 0x63c09b824510b2 0x1a3a057c867026a)))))) (q (q (q (q (q (w 0x106c25085511caa 0x1c4057878f0572 0x138c09a8137031e 0x91442c853f0dde) (w 0x9ec45340af821e 0x236c02682e305ca 0x139447a830f0966 0xc09b855b09c2)) (q (w 0x2bc42e810f10c6 0x9e416d883b1126 0x17c43588bca815f 0x236c1f0864906c6) (w 0x1ae427084e5061e 0x81c158c56d02a3 0x192452684de85b7 0x15b41d3c6e711b6))) (q (q (w 0xc1c18683630d62 0x81c35c82db0206 0x2be13c80af0f62 0xbfc5798db5159d) (w 0xbdc00189f107d6 0x27c213cc11511e2 0x45465886491a5a 0x331a16dc1150c32)) (q (w 0x382418744e38966 0x1ffa30ccd33083a 0x2e64057467f81da 0x224e24b8710815f) (w 0x1074270837b09c5 0x45417b8003193a 0xcd43bd82e889c7 0x156c08a86188ef7)))) (q (q (q (w 0x156c46d8e4a8c33 0x23d602984e4914f 0x294619683371975 0x81c1018e370fa1) (w 0x1af46d84acf839a 0x3f2578c6a10d52 0x1a0433d82231a26 0x19ee30685a11b66)) (q (w 0x2e8400c8d870b7d 0x17b426b865b07f6 0x1aac36286c30bd2 0x183429f86a10d52) (w 0x19ec6dd83fa95e7 0x18342d0815f1b66 0x19ee00d83fa82bf 0x32063e88cf919a9))) (q (q (w 0x19ea64ec6070ce1 0xf4c2f685e908ee 0x1b1436184d7138e 0x182c2d686a10d56) (w 0x136444588f68cf7 0x1a12445c54b126e 0x1aa435686bd1722 0x23de52e87d28d0b)) (q (w 0x1a1635e8b710d09 0x19241f089f50be1 0x1aa465684e5194a 0x13825b8c10f0d42) (w 0x113c26b8b918952 0x14fc5b886d5110e 0x2dc606185b1021e 0x1b62653ca5d10e5))))) (q (q (q (q (w 0x16b44f48c810cf6 0x242a640c60b0a7e 0x324468783e10c92 0x32ee29f867a9217) (w 0x6c11184b718b5 0x2e6c23b828500b2 0x1ae46488d0f19aa 0x214a62dc60b0b5a)) (q (w 0x271c62d8cd594ba 0x1b6436a8e1f0696 0x182c4f48c811976 0x136c5b88ca70b5a) (w 0x14fc05780d30186 0x19241f08cf093d3 0xd2c0878cad09ca 0x14fc57986d906be))) (q (q (w 0x23dc6e984db0c1a 0x30c29f89e9159e 0x222a1a5c0af01a6 0x21c2445c4db09fa) (w 0xd2e2b6834b14ba 0x22a47bc0d30f99 0x19042d081771c6a 0x106a4f4c53f183e)) (q (w 0x1944736441b836e 0x32b4270887b10e6 0x2d640878a5d0ace 0x30c44780d70012) (w 0x6c00f83b6911f 0x2dc61ec83d30866 0x1fdc0a8820d1c59 0x223c0878a5d10a6)))) (q (q (q (w 0x83471b488f91ee 0x214c3fb815118b7 0x14fc640c10f14ba 0x34c2b6888f0f9a) (w 0xd2e1a5882f015e 0xd2c447ca5d10d9 0x2fdc3f3434b848a 0x222a653c55b13da)) (q (w 0x15e410385a30c16 0x219c0d98bf69117 0x156c653888b10a6 0x168e10385a29117) (w 0x2b3c31a82a31af5 0x1f442a587f11c6e 0x18342d1860d0fe6 0x2bc06980c31116))) (q (q (w 0xf8c43d47f18696 0x316a445c55b14ba 0x6cc1c74c5b839a 0x1f342a58c80994f) (w 0x34c3f8888b0ab6 0x168a1a5c34b015e 0xd2c44747f18c1a 0x1ac380434b848a)) (q (w 0xec41d984de9117 0x25ec2318774911f 0x21ca3bac4e5061e 0x43c232890b0aca) (w 0x35c4478a5d10f6 0x2bc66a856d16b2 0x320652e88248acb 0x29746ae45658aca)))))))) (q (q (q (q (q (q (q (w 0x24da2b2c34b0aca 0x1fc466a4cad89fa 0x159464085790de6 0x43c158434b8696) (w 0x32ea640c2070acb 0x6e436c88110c82 0x217468d854b0906 0xe1c26d8c810fa2)) (q (w 0x11d423d85e69977 0x2dc41ec85c313d2 0x266427e81b91022 0x1aac36184d7126e) (w 0x152c62a86d9100a 0x32ec26d87cd06ae 0x6e41d249e98d72 0x217468d854b1977))) (q (q (w 0x27a466ac7f30fa2 0xe1c05780d30186 0x2b3c57949e98696 0x346c2a58dd30db2) (w 0x136c64087d110ba 0x15b43424acf870e 0xd5c2a58c5b0db2 0xd2c4f48acf0f9a)) (q (w 0x335405780c301a6 0xd2c1c380af01a6 0x81c087815093d3 0x32b2579c55b159f) (w 0x316e2a586d90d56 0x136c57987d11a36 0x316a656c579070e 0x30c26d88f706ae)))) (q (q (q (w 0xd2c4f48cad0af2 0x23de05780c301a6 0x115438884fb08dd 0x24140b881770a2e) (w 0xd5c72c81b90906 0x2b3c41545178fb2 0x145c44f89058ab6 0x91426d88f710b2)) (q (w 0xd2c05780d30186 0x2374537825c8a2f 0x23de1ab817704ce 0x1bbc42e8c81105d) (w 0x1f324f4c34b0a2e 0x2b3e06987d115e6 0x317c537839b04cd 0x81c3428a1d102a))) (q (q (w 0x152c1ab855b09b6 0x4c42094a1d8d72 0x13645fb848b077e 0x20e406184fd180e) (w 0x28742a5855b09b6 0x4c637686ef0186 0x2fdc49b812b1721 0x219c06184db09fa)) (q (w 0x1bb43778acf0262 0x241442c41318ab6 0x2bc12289e90262 0x2a42098c34b0a2e) (w 0x44c5df434b8206 0x20ec64088208a2f 0x23dc65c41318262 0x1bbc0dc84830db2))))) (q (q (q (q (w 0x236a47bc54b06ae 0x1dd418784e104f6 0xd5c3778cba861f 0x107447a84e28eeb) (w 0x2e64098441d822a 0xd5c0da8ac48263 0x23d60d78c7689c7 0x1ed437a870d01cd)) (q (w 0x1efc64887ac81cf 0xf84073802b1886 0x1afc052811d09be 0x23ec1ba8ca50d2a) (w 0x15b43e187b51436 0x1c363d788950f62 0x241637d811d12f5 0x81c4858685110d))) (q (q (w 0x1ed43a684350f5a 0x1a163e384650f86 0xd8c39382490f29 0x138437286530206) (w 0x1a1425886bf1952 0x1e9c06e80cb120a 0x1c343d986ef11ee 0x181c44a8b170f62)) (q (w 0x1eac3da80af0186 0x1ee429f87af0f86 0x4c43e3856d048a 0x39c01582e08d0b) (w 0x1af4052811d14a2 0xdd450d8ca513de 0x1ebc12287b911f6 0x14fc3ba411d8ada)))) (q (q (q (w 0x1eb430687068e1b 0x9143dc87ab09b6 0x1a14375811d0f66 0xc3a383c131015e) (w 0x175438387b1023e 0x1a14333856d0f6a 0x1ebc05787a701ba 0x4743d9870d0262)) (q (w 0x2bc3de86850dd6 0x4c412287b90f56 0x29401280e6823b 0x12a41df84e115ae) (w 0x2b2426984d907d6 0x13f465b851f02aa 0x136c303848b17ee 0x156c2bc87b90186))) (q (q (w 0x914057811d0f8e 0x22543d840af8262 0x16142ab8b42861f 0x1fc43d643eb9986) (w 0x2bc18786858262 0x2be09887af023a 0x1b9c0fa8dd712e5 0xdbc2ad896d11b6)) (q (w 0xac608182b0823b 0x1b6436a82d313f5 0xe42187ce3f0622 0x2e6442947078326) (w 0x23de47d87cc8e1b 0x241606580dd0e01 0x39c2485c3dd18f5 0x36243f04905920a)))))) (q (q (q (q (q (w 0x27a6302887292f7 0x27ee31a86091915 0x1e7a50ec10f186d 0x12143134a51891a) (w 0x23fc3508d048c4f 0xd444928b0f100a 0x2b265db85d09523 0x6c1dd80f909ad)) (q (w 0x2dc4219801f002a 0x1aa45324acf8c7e 0x2d0e2a58c5895e7 0x2dc25c8c0710f1d) (w 0x2ede5f9817f0d86 0x1a325dfc6ab09a1 0x12546d98c5b88f6 0x17440f784d69903))) (q (q (w 0x2a841598c9283df 0x2b4c0f84c8b868a 0x7c61a882cd168a 0x1aac1a88acb16ed) (w 0x14fc4654acb924a 0x220e550888296ef 0x329629c854719c1 0x2e5c6c38097048d)) (q (w 0x183c31a86a90d8a 0x32a654b87c0812f 0x34f2656c1a318ed 0x7fc4a58a2b1c32) (w 0x8dc15c87c914de 0x73c1a882ec9457 0x1ae43a04cb78396 0x1f4c43a83e11c6e)))) (q (q (q (w 0x43c6c48aa909ca 0x21d23a0c7f70aa2 0x7fc0b1815f1552 0x147418f824706c2) (w 0x18f444a88530e82 0x1b0c25b8bef0db2 0x20f43fb853f09b6 0x192454b887482bf)) (q (w 0x1d062df868d0c1a 0x126c5f786c51b0e 0x1ecc0af8b110c76 0x57e43987f70a7e) (w 0x16c02b8a1f0231 0x3bc1758777043e 0x2abc0ff83dd09ae 0x1b640878b9910a6))) (q (q (w 0x199c21286c3096e 0x2c3c3fb88ff0546 0x126c3a041198a7e 0x1ecc08c8b110c76) (w 0x1fdc47f82a310e6 0x46629f815f161e 0x57e29f8c331215 0x372a3a0c097176d)) (q (w 0xfdc2f8490b86a2 0xbb2107c661041e 0xd4449281e70d5a 0x287e05880f887ef) (w 0xd4451b8647183d 0x221e29f88870d5a 0x31ea54bc6ab02bd 0x2743c54cbb8d56))))) (q (q (q (q (w 0x3356332868c813b 0x307c36c85c31975 0x2c9c63d45c38a7e 0x2b3e29f8b71159e) (w 0x6c593c4330775 0x302425286ab1c3e 0x14fc5b88acf18f6 0x2b3e58788fe894b)) (q (w 0x1eb263dc4951915 0x1a144114cbb9552 0x20bc65d82d91066 0xc643d64685912a) (w 0x208c41281f1161e 0x20bc3428b991042 0xc66295858683e3 0x1a644b94cf1890a))) (q (q (w 0x92c2e085bb07fe 0x2474735839316ae 0x1d2c58788ff04d6 0x16142c1847f0a3e) (w 0x2d6c0d6855719e2 0x1fac41a8a070f9a 0x181433384db104e 0x1a140f888211012)) (q (w 0x1a1652e87bc83e3 0x7c641881f1105d 0x1f2e3d581a70f95 0x47e1be811f12c5) (w 0x102a4b1c62b0f0d 0x17cc64583e908fa 0x388c41983bf16e2 0xd541a889fb03de)))) (q (q (q (w 0x246435486ab0d86 0x7be3f5863517e6 0x156c0f7851f1879 0x18d44128c550f9a) (w 0xd4421841ef83e2 0x2fcc48c86a906aa 0x7d471f44318c6a 0x28fc1b188230206)) (q (w 0x20cc372891114b2 0x2ff435e84db140e 0x24645f982d913f6 0x2a9417584d692e7) (w 0xa443fc868c85d7 0x2dc40d6865f0726 0x202456782eb0f9a 0x1aac31a87eb1042))) (q (q (w 0x24641968bf30d86 0x283a175c9730ab6 0x7c40f782eb0a3e 0x7c6154824683df) (w 0x20e20f7c1ef105d 0x1d6c6de42a997ee 0x6542ad8bf685d7 0x20e441283570f9a)) (q (w 0x1fe635e8b628eb7 0x25ce51386951bfd 0x1d6a507cbeb144d 0x156c154475b83de) (w 0x2f2a0f7c1ef0553 0x152c5d94aa58422 0x2b160c783a5158a 0x208a5abcbbf0db1))))))) (q (q (q (q (q (q (w 0x156c3f58ac5023e 0x1fba3adc1ef0eb6 0x1d6c4124ac59756 0x1d6c0d081ee8eb7) (w 0x3044107829683df 0x200447f86a10d86 0x83e2d687eb0db2 0x1d6e51387f91525)) (q (w 0xd920f7c1ef105d 0xd961c9838f0532 0x30623fcc32d1135 0x16145b28d6f15d6) (w 0xc62400c5571986 0x159c66043198912 0x14c666585308913 0x2bae2a5880d18bd))) (q (q (w 0xaa25b1c55b1b91 0x15e40f788250dda 0x2d96324868a8553 0x1966370827b0cb1) (w 0x1d2c3bc869511b6 0x2efe2548c149767 0x7bc60ac6ed1071 0x2efc41141ef8af2)) (q (w 0x20cc0578b8f1612 0x281c0d38d450f9a 0xaa40f784db0f5a 0x20942bc84db09fa) (w 0xaa660a882483df 0xfa434c8c8f09c9 0x29743d64a0791ae 0x220a0f7c1ef1613)))) (q (q (q (w 0x11f428f868f0cba 0x2efe37685850b06 0x5560ac8155112d 0x1b9a497c0dd125d) (w 0x6543e84c1586fe 0x2ece2588bb29833 0x12c438e8d550e99 0x2d6446b8a070d2a)) (q (w 0xd946d08e6a8963 0x1bb449443658e96 0x235e6c588528e3b 0x24a630d861d13c9) (w 0xe3a18cc31906c9 0x10142724365866e 0x1bec67885530b0a 0x47a2a9c025018a))) (q (q (w 0x25cc3e349e58ab6 0x322e66184b0940f 0x323e16c80af0f82 0x332e4f2855b0f6a) (w 0x814183810314b1 0x2abc07787c10f6e 0x1ebc6848e131c2a 0x7bc3d9855b0f56)) (q (w 0x281a557c9e50f62 0x2bc0c787c114ae 0x156c55782d91996 0x27943d887ab0f66) (w 0x1ed44f28c8e940f 0x12c42958582955f 0x279457787a70f6a 0x1f02258caaf0f5e))))) (q (q (q (q (w 0x7bc3e384b10fe2 0x542258c9e50f62 0x1f046cf82070206 0x2abc3d784b1141e) (w 0x15744f287b103de 0x3302258ca070342 0x36242b384f507de 0x2d642c285831986)) (q (w 0xfbe2588245111e 0xfbc41f89e51915 0x37246c4848887df 0x22342c285831986) (w 0x9141f788c91096 0x321f7c0af0962 0x9402685530966 0x4e409a84e109ca))) (q (q (w 0x1226087800d911e 0x11a21f7c55d07dd 0x12ce1a88e150dda 0x1574258810f14b1) (w 0x13d60f38b4489c3 0x91416c88630911 0x157425889e507de 0x367c40087e08a57)) (q (w 0x9145ac800d0206 0x2bbc27084b105b2 0x15740f783ef0a56 0x22345068d9e801b) (w 0x341d880030766 0x66c0f783ef09c2 0xece2ff800d8962 0x21821f7c0af0f81)))) (q (q (q (w 0x379c2b18bbf023e 0x7bc00685f30572 0x12c408f88668963 0x158c00686070766) (w 0x12c44f288528963 0x138664d800c8963 0x3465e842d0961 0x112c22385ca8a57)) (q (w 0x1614201892c8aa7 0x159e430855b06de 0x342f982c30239 0x100c5d984de823b) (w 0x156c5b185851986 0x342b3811d10c6 0x199c1d984b10006 0x212c1b788a6823b))) (q (q (w 0x342f9811d1076 0x47629583b30962 0x38e43d9835114e1 0x32258c7bf03ce) (w 0x2e643d844df921a 0x12c630284b08a57 0x218415c855b177d 0x7bc4f287f310a6)) (q (w 0xece1d9800d0be6 0x12222b3c7b1085a 0x218c16c82450aba 0x4741d98567085a) (w 0xece5b6800c823b 0x181c43d881f1c19 0x17ec3e3442d9936 0x186470744898f82)))))) (q (q (q (q (q (w 0x32f400685f309c2 0x382a08ec00d023a 0x2ba2aec00d13ca 0x157400681ef0962) (w 0x4740d0811d0336 0x159e30287de8963 0x12c42ad811f1565 0x181c3f3411f801a)) (q (w 0x47c21680ae8c33 0x12c400681ef0aba 0x172a08ec11d0342 0x2dc400a801b077a) (w 0x1d3c1828471003e 0xae4376871d0d12 0x17cc27e8d250c6a 0x7bc2bc84db09be))) (q (q (w 0xa8c67a411f801a 0x12cc4f4442d959e 0x47c00680af1b8a 0x16da258c1ef023a) (w 0x136c08f84b11bf6 0x47e333811d03de 0x3302258c0d318fd 0x16146618403054a)) (q (w 0x31042ad8b630b06 0x358a152c55b16b2 0x393c47d82a50366 0x47e08f800d048a) (w 0x25f46c381ff0441 0x47c0f38d8d0692 0x17cc0f784df1bf6 0x47e333811d001a)))) (q (q (q (w 0x47c00685f30b45 0x3e2006c1ef023a 0x34270411f8166 0x3600683b2854b) (w 0xfec0328d9f015d 0x346878c9108ee 0x136c0f7811d054a 0x2faa08ec82f001b)) (q (w 0x20ca0f7ca1b0ada 0x1fd473542a59976 0x1d6c63986748767 0xe545ef44038c96) (w 0x137e35986a51542 0x14aa270c00d0f79 0x1eac44184db1456 0x12cc295455d8a7e))) (q (q (w 0x1eac0068d5d0aba 0x157627082a50f66 0x1efc3e3864b1951 0x32dc3f7455d8aba) (w 0x1576554855c8b47 0x1eda2dbc56d141d 0xa6454946a581ee 0x15760f7855c8eb7)) (q (w 0x2e321b2c1a506c9 0x2c3444c47f180de 0x14fc3a08bf09003 0x1d0637586671bf6) (w 0x1f1a447c6ef07ed 0x13843a088a78b6e 0x1576554855d054a 0x1f02117c2c5045d))))) (q (q (q (q (w 0x23444bd492d8aba 0x2256409889510c2 0x91c4758b8510c1 0x1b140618a37122a) (w 0x1fc565818f0d5a 0x2254425832306a2 0x14fc40982a50dde 0x1574460800d1172)) (q (w 0x297443a48d1925a 0x24b42ae88d111d7 0x223c44a884a91a3 0x22e4468892d0a7e) (w 0x23ac152800d0aba 0x243244ac55d125a 0x22e41528c9b0e82 0xa9644a855d001a))) (q (q (w 0x13840988e13173d 0x202c1528871023a 0xcc41c7411d801a 0x2bc15244e186d2) (w 0x25b409082fa8abb 0x34342811c8243 0x4761b782da801b 0x15744128b770019)) (q (w 0x191c4cc84d685b7 0x1fc36e82630d56 0x14fc377835116aa 0x1fd44fe87008d0b) (w 0xb6e58482da912b 0x1eac3d98e130a55 0x14ae16d855d054a 0x8fe121823f159d)))) (q (q (q (w 0x1fdc08c84950859 0xb6c306855d0a7e 0x46600686eb054a 0x6ec674805b00f1) (w 0xc8c15c894f1522 0x8fc4e381190b46 0xa9430686eb161e 0x157416c800d0a7e)) (q (w 0x14381411985b6 0x107436f8e630e42 0x9e409b81d500de 0x1592002c11508ca) (w 0x1a145cc885313ea 0x14ac2ae800d054a 0x123c20841d58232 0x27c4433878f00e2))) (q (q (w 0xd8c14685f107c2 0x271c48a88ff0746 0x2b6c0dd86c50c8a 0x1fc44386dd100a) (w 0x168c70983510646 0x3429f82a50dde 0x8fe16d855d05b2 0x14104856510a5)) (q (w 0x21dc439887b0eee 0x3bc07b823f10d2 0x14ac08c81d50186 0xb6c2ae82a50baa) (w 0x46665b87f6800b 0x2c3c30687ab0b55 0x16aa0eac6eb0a7e 0x8fe3758b0f0c1a))))))))) (q (q (q (q (q (q (q (q (w 0x640e88b9b0fe5 0x10b61968a16883b 0x12090c36f0241 0xac46cf44658882) (w 0x157415287b1040e 0x3462158c46505b6 0x42444a42db8d72 0xac452e800488cb)) (q (w 0xac610382da800b 0xb6e54c84651cd5 0xc43188950e55 0x42419c82951b3e) (w 0xe3c1c881030226 0x4260d28a9909c2 0xa9426d81d50ab9 0x147248b6d001a))) (q (q (w 0x4c4407823e8227 0x136c5b68e490226 0x14006853f054a 0x1b6c2e482f2800b) (w 0x18fc320820e8227 0x209437783510dba 0x14006855d0a7e 0xf642e84131854a)) (q (w 0x4c6584813083ab 0x88a0eac1ed03a9 0x91c02c88e9050a 0xb3c3bb820f938e) (w 0x1c3211fc6a705a2 0x9e2232c88f0626 0x1ad435c885306fa 0x8fc23280c30996)))) (q (q (q (w 0x46443d8da90f66 0x2e5c69a87410baa 0x396c29f888f1b06 0x157430585ad03ce) (w 0xa94002800d0262 0x399c28b87f4847f 0x218c43381a5179e 0x271c22087b10fa2)) (q (w 0x2e5c196834906ba 0xc0f385ad0c16 0xb3c10783b684f3 0x44a107c6a705a2) (w 0x136c189867b04f2 0x343a0823f0a7e 0x15740f38d83041e 0x4c43058d35172e))) (q (q (w 0x44e15280050b5a 0x1b3c13c86b90d69 0x79c6c1820f0b9a 0x83e2d6860b172e) (w 0xa443c180750445 0x6a61c7838d0352 0xbfc26e8e291965 0x1c6c09081fd13de)) (q (w 0x6a419c83310e46 0x1f1c3d3836f1b6e 0x11c0f387c31c1e 0xefc30585d5023a) (w 0x2f3a090c2091b06 0x694084837305b6 0x1ec43e8886310ce 0x83c6c680030242))))) (q (q (q (q (w 0x132c1db80470412 0x44c06180ef01ea 0x18ac6c18d350e82 0x182c2d681e70b9a) (w 0x1400681310aba 0x1072006c23f054a 0x8fc00687ab023a 0x14098860b09b6)) (q (w 0x1bfc3974005854a 0x2554621400d853e 0x44e4cc86468213 0x47636083770dc9) (w 0x222a090c1b70b41 0x24a2098c139018e 0x2a0a0d4c8cf0916 0x7c3b0420f81ee))) (q (q (w 0x13b211fc01b002a 0x2df213cc4b509f2 0x2a1434642a5878a 0x220c1828ceb054e) (w 0x2b0429f815f1792 0x229425a84f91852 0x1aec40c85b1054a 0x170c63d8b7085b7)) (q (w 0x18d427c8ac10e9e 0x107606a813a860b 0xb6c4618305114a 0x1f8c52b818f0be6) (w 0x1f243d080711356 0x1d0421843059032 0x107620e88a50a7e 0x1074461860505b5)))) (q (q (q (w 0x63c3f18071060a 0x1f2452b89ab0f42 0x13e449b42db9032 0x34c45287e3096a) (w 0x1b8a182c0c301b6 0x10c643b841d86ea 0x218c30e862105b6 0xb6e45887c30dd6)) (q (w 0xfcc27b8103026d 0xffc20385d91192 0x13242628c9d0952 0x187c30e861b0c0e) (w 0x14fc45280d50d76 0x11062bc851f1ab2 0x11042d0847d1939 0x10c2220c61d0c36))) (q (q (w 0x187431084410dde 0x1874310841c8863 0x1e842478c9c883b 0x10c420e88770376) (w 0x187430d82db119e 0xb6e43188b10f86 0x311a20ec65b1545 0x62409a44318de2)) (q (w 0xff427b41838306 0x1aec09184bd1b3e 0xc220c4c2cd0892 0x25f401981ff128e) (w 0x6243b08ad31562 0xb3435d88190892 0x14d42a1823e8313 0x6260c48834847f)))))) (q (q (q (q (q (w 0x187431081830dc5 0x624426830516b2 0x218c45887c305b6 0x6242a88b588313) (w 0xb6e2b18b588313 0x22ea182c4a909ed 0x131216dc18905b6 0x19c109444192e2)) (q (w 0x512033c5e90bce 0x58e05c831f02c6 0x1d3c25344658db2 0x512265c4250856) (w 0x39c442044dd8486 0x145e4ed885a89c3 0xff2295c94b1059 0x58c0a284ef002e))) (q (q (w 0x1b622aec6d9063e 0x36c09d45658ff2 0x1e643dd884500e2 0x167c630895a8b57) (w 0x16aa2e4c5350d86 0x6f449885c9048a 0x1284361859f031e 0x1eb22d5c5350b36)) (q (w 0x58c09386dd1bee 0x1adc5a78c690172 0x1eec25d895b0aba 0x1b0c122842b0f56) (w 0x14d42cf85ab0372 0xe0434083a28c3f 0x58c09381450dba 0x1adc5a78c690172)))) (q (q (q (w 0x10ac25d895b0aba 0x167c0dc859b0d86 0xf1420941638a6a 0x1e6445680710c0a) (w 0x12842d5861f02c6 0x166c23e86c317e2 0x1b620b1c2450a6a 0x91443787bb1cbe)) (q (w 0x1adc2328b4e8b57 0x16ac4ad84658aba 0x58c25381bb036e 0x166c36184250856) (w 0x11920b1c5350b3e 0x14d42cf86c30856 0x31da232c5c912b6 0x1ee43cb889d021e))) (q (q (w 0x1443744cb8996 0xd240b0455d90da 0x12dc54f88450a3a 0x58629a86c3000a) (w 0x1ee42d5ca5d1139 0x157436186d902c2 0x166c0c784cb0376 0x58c23285350b3e)) (q (w 0x227450e87d882c3 0x47c28e45c98f72 0x172425b8a9f1866 0x132c0db816105b2) (w 0x167c0c7859b0d86 0x47e23281630a6a 0x58609c8bb10821 0x107c082810b0e05))))) (q (q (q (q (w 0xd5c53a886c82c7 0x14d43dc86d9065a 0x397c2ae44658d86 0x13e45a187bb0db2) (w 0x14d43618465000a 0xe0c2954465823e 0x5140c880b90a2e 0x1b5413282470fb6)) (q (w 0xd8436c831f100e 0x1b5428e831f04ca 0x211425b80d30db2 0x1b0c44e87db0f76) (w 0x1f620a2c4650a6a 0x1ee4421831f9b12 0x5162328145000a 0x15740028a5d0f71))) (q (q (w 0x1b0c29a814500fe 0x132e0d2889a86c3 0xcb41b087db0f76 0x51403f855d0db2) (w 0x51623285350d86 0x2104174825302b9 0x30dc09d804900de 0xcb4550826b01a6)) (q (w 0x21b449288430db2 0x21f440188a50aca 0x4f43dc87d90322 0x11940a2895b09f2) (w 0x4f608f85350d86 0x5160e781d10d69 0x1f043e3864b1939 0x6640cb879082bb)))) (q (q (q (w 0xd8600e84dc84a7 0x91a232c6c3190d 0x4ea26eca6f16d6 0xd5436c451d93ce) (w 0x2fc27b83fd09ba 0x119400b80b90286 0x14d421581b906c2 0x12ec36186bb12b6)) (q (w 0x1b721b0c6ef0ae2 0x1374295c63d06aa 0x50c05f84f707fa 0x129c23280170172) (w 0x12ec35d84250856 0x14d42d0895b0f92 0x1b0c62c86ef0ae2 0x1b0c0a285350dde))) (q (q (w 0x2e61b084bb0d76 0x2fe42182451089 0x50e12280051055 0x1e643dd80d31c75) (w 0x14d449288450fb6 0x63c37786c30172 0x1c43cb43618376 0x2fc18f87b888cb)) (q (w 0x24941b08245000a 0x1bbc36180b90a6a 0x141228768863f 0x4c00c880706c3) (w 0x2b1c41644a7803a 0x2e437784dd900e 0x2b1c4154565863e 0x200c56381428b93))))))) (q (q (q (q (q (q (w 0xc7c2b28245000a 0x91426e431f8dde 0x1bbc05c831f0372 0x2e440185c88173) (w 0x1b0c18f81b91686 0x2b1c49940b98dde 0x13760028842863f 0x159600286ef0b91)) (q (w 0x220a2e4c0051005 0x14fc37784b31456 0x191648a83a28c3f 0x12cc2f58adb1919) (w 0x2c441582cd06a2 0x6e43778b3f118a 0x191e00285c90aca 0x63c3238c3709b9))) (q (q (w 0x159408781b90fb2 0x191e00287b90b92 0x1ee427a8d8909b9 0x15940dc80050fb2) (w 0x1441586470b92 0x2c452d877e89bb 0xc2418386a10d76 0xe8c52082bf0dfa)) (q (w 0xd4437781eb14de 0x2cfc5a2803f059a 0x231215fccd90f92 0x14fc2c4889d19ce) (w 0xc7c61a88cb16be 0x13743778cd9057e 0x2b045e48c1e863f 0x48c64683551056)))) (q (q (q (w 0xb5400886ef0d76 0x2a7a2b2c4dd105a 0x12d427c8c2901f2 0x14fc3ba882d0b93) (w 0xc7c26e85651056 0x266423784328acb 0x172429f83570372 0x201c40184f91582)) (q (w 0x36ca323c6ef003a 0x191c2b2467b8ae6 0x159605c84dd063e 0x63c0dc8ced0275) (w 0x9e467381408d03 0x13e461484a50ae6 0x20b40a0c6bb096a 0x159441586ef0172))) (q (q (w 0x137405c831f0c8e 0x15960818c36863f 0x1a161ca8aa11296 0x2b1c0c78a250fb6) (w 0x1b7e27a88450dde 0x19043628a6f0c89 0x1eec36f8c1f0db2 0x1bbc27a86470282)) (q (w 0x14fc18f84dd0172 0x22bc2b28c7c8283 0xe8c1b186e30c96 0x1ab435e86c5122a) (w 0x28943ed853f0db2 0x22d43778ac7031e 0x1eec18f88070c3e 0x1eec422868509ba))))) (q (q (q (q (w 0x2b1c0c78a250fb6 0x137418f88070dde 0x385470388fe89eb 0x201c27a83510bd6) (w 0x14fc18f84dd0dde 0x12cc4cc888689eb 0x15963778cd906a2 0x15cc1ca8999003d)) (q (w 0xb540918ce70616 0x191c5128ac70b92 0x1aec27c8ac10aca 0x2e4377814109ea) (w 0x1a020a0c31f09ba 0x1f243778ac708ca 0x323227ac8431006 0xb342f588c50246))) (q (q (w 0x1aec51284f50acb 0x50444e88030f72 0x50637784dd063e 0x52218fc6bb0ac9) (w 0x48c18580c10702 0x137635d82d5097a 0x184409d8263130d 0x165436e86411bee)) (q (w 0x16346a1857309e2 0x26d4563818f0d76 0x8a227ac6ef144a 0x19046fb861113b2) (w 0x1aac55c86d703c2 0xc341ca839709ea 0x1aec63e830b191a 0x13744da8ac7031e)))) (q (q (q (w 0x8a605c86ef144a 0x13d61ca894b1541 0x13d44a68a5f0db1 0x1aec11486ad0d66) (w 0x1912114c6ef158e 0x2452180c2d30602 0x4ca195c3a30656 0x98e131821f00d2)) (q (w 0xcac53783970606 0x51c563818f0dae 0xc0408180b9144a 0xc413443018dde) (w 0x1b3427683b903c2 0xcae35585890b2a 0x1b722b2c3c514e5 0x29bc181832b04c6))) (q (q (w 0xc0436289150746 0x26d4563818f0d76 0x49408186ef144a 0x2e43778a2509ba) (w 0x11dc14742638452 0x13b41dc801508f2 0xa3e2a185890b2a 0x4cc03882e30f19)) (q (w 0x2d02099c9b5031e 0xb040994301878a 0xe5455081ff0612 0x8a40818263065a) (w 0x2b1c3e4831f00fa 0x50425f86ef144a 0x1a409b41338d76 0x8a60e681cb043e)))))) (q (q (q (q (q (w 0xadc3c481970269 0x259c06d81030452 0x4c00c8dc50fde 0xbdc1c38133003a) (w 0xe744fc41338282 0x1efa114c397122a 0x9a403486410aca 0x33a4018821f0be6)) (q (w 0x18a4371426383c2 0x1f04244832b8c96 0x29bc13181f5040e 0x1f1c3d583a306c6) (w 0x1b642ca89588913 0x81427a86ad129a 0x1bbc56381250892 0x37dc13187c689eb))) (q (q (w 0x7843d5803104d2 0x159623b868c84c7 0x16542cb8c9909de 0x37dc36e85430b12) (w 0x1f426e81470452 0x53c0a084bf063e 0x1bbc56380b90df2 0xc0c24481330f56)) (q (w 0x1e0c1d18a6f04c6 0x2b1c0a382290f92 0x1eac27a87b70dde 0x12fc18f807d09ba) (w 0x4cc37c814f0282 0x2b440ae42638172 0x1a401b8a9d14e6 0x1f1c17381d3043e)))) (q (q (q (w 0x122667485f30f06 0x18343df83010f81 0x17cc31584890c1e 0xc246748ceb0582) (w 0x2a8426f81ff051e 0x1aec131832d072a 0x8a43d787c91afe 0x1edc3778ac7028e)) (q (w 0x1f426e87ab09ea 0x53c0a084bf063e 0x4ce05c81330df2 0x1e64563818f1c75) (w 0x28943ed80d50f92 0x91440387bb0dde 0x20b2099c1330282 0x4cc0a08147848a))) (q (q (w 0x1f3456a88308453 0x147c09981410f5a 0x18ac4c942638a8a 0x352419686dd098e) (w 0x208441883c5051f 0x35fc18fc7ad1c92 0x98c46581410dde 0x1bbc18f44898266)) (q (w 0x4cc13188cb0282 0x326406d8cda863f 0x5dc40884550cf6 0x120c0dc831f0186) (w 0x98c465848906ae 0x4cc0a080b90dde 0x2f8c0b842638452 0x5453780ff14a6))))) (q (q (q (q (w 0x12fc05c8433003e 0x5041228133057e 0x120c320863f0372 0x1bbc1ab86d90d8a) (w 0x5c401c808a81ff 0x11b427b8be302e6 0x3fc2b985a1092e 0x18fc32086ab0d8a)) (q (w 0xd5c24181b90db2 0x8a435d80b90dde 0x65c64f87848073 0xe92045c15d026a) (w 0x40c04585f1039a 0x1b6431586ab09ee 0x3fe35d86dd100a 0x16b42f881cd1c85))) (q (q (w 0x13dc081808a82bb 0xefc0e980451872 0x388c3158add05d2 0xd54046815d0c2a) (w 0x1ec07f832d068a 0x11f424b847108da 0x1aec377867b0b42 0xe46bf84bf00fa)) (q (w 0x9140998263057e 0x8a42b984210282 0x1ee28e87ac808b 0x35fc02281bb031e) (w 0x4cc13182bf0072 0x34ba022c141048a 0x1b741968d49077e 0x2ed40d1807a8117)))) (q (q (q (w 0x1eb4045863f1b22 0x320c171407b9afe 0xef412e832d0d9e 0x7c00a8a6f0776) (w 0x18fc32084330036 0x1ec0dd87ad0116 0x1aec05c86ef008a 0xafc01c8d7f0452)) (q (w 0x504122813304c6 0x4cc13182bf1042 0x208201cc141048a 0x9140998263057e) (w 0xdfc55640458282 0x1c5419d81dc80f7 0x1a74256874d05c6 0x132426283c70782))) (q (q (w 0x1f344138459136e 0xbdc0c480b9052e 0x35fc2a1851f0b62 0x98c15f80390a8a) (w 0x1140a082450266 0x1160a3882a8073 0x22e236801b07f9 0x7c21983b71581)) (q (w 0x127465f87110036 0x2062b98080811b 0x225a05cc571023d 0x1a8457440ff81c2) (w 0x49a099c6d5023f 0x144c2ba4141801e 0x1b9a0b8c4ef09e6 0xeda0c4c55f0ca2)))))))) (q (q (q (q (q (q (w 0x4d20d1c1250246 0x1b72114c139004a 0xdc11142638de6 0x134201bc1e90b9e) (w 0x13c215fcb710a7a 0x1a8435586bd1606 0x1240148978863f 0x4d409d84c9098a)) (q (w 0x12c02685dc8053 0x306a1aac2330272 0x48c06040f581ea 0xe42060c4bd05aa) (w 0x12c66743c7966a 0xbfc11481390592 0x12e57a83c705f6 0x115635386b309d9))) (q (q (w 0x12261dc83bb09d9 0x137642d824510b1 0x137e2ae807310dd 0x13d639687710c65) (w 0x4a2289c55b141d 0x1444f41298162 0xd04308458d848a 0x87c11282b9122a)) (q (w 0x165e34c8d4e8683 0x17ae0e681d10bd9 0x2fe4228005017d 0x51230ac6351815) (w 0x6408d4145896a 0x1d8a08dc1d1039a 0xdbc658461f8c16 0x7440e585cc8c67)))) (q (q (q (w 0x4c00e83608c8b 0xf94205467b8032 0x18fc2e8468197ae 0x72c31a85d08d0b) (w 0x33c43246a783a2 0x1be61f686fa8dbf 0x177e0fc83ed0bbd 0x2612386c46d07f9)) (q (w 0x12a388c1d10396 0x66c3d5474f821a 0xa723d0c56317ee 0x1fda3e4c7230e62) (w 0xddc5bf47f38b46 0x204609384f69007 0x36c72384170fdd 0x105e0e581cf0186))) (q (q (w 0x47c31f85430da9 0x15cc09383fd0866 0xff605c8019003a 0x14fc60f811316ad) (w 0x13e429f84028227 0xe4c19682f301f6 0x1e8440581cb039e 0x1eac0d283610efe)) (q (w 0x7400985fb0042 0x125c2cd44038032 0x44c05c8b7107fa 0x3ec27c853f1582) (w 0x7411c82f31386 0xff60e58013039e 0xff236ac0fb05e1 0x100c14d87890ff2))))) (q (q (q (q (w 0x1e8440586670baa 0x1eac0d283610efe 0x4c00e80190042 0x8426587aa87fb) (w 0x100e00c801d0026 0x170c5b883f30bd9 0x13e456081130172 0x100c19682f301f6)) (q (w 0x199c1fe88130d6e 0x7340e581cf0472 0x1dfc3d0880b03a2 0x6400e801306c2) (w 0x234c3c041138232 0xd843bf81450d76 0xcb400c801d0026 0x6945d586cb0daa))) (q (q (w 0x44c37787770f56 0x1e8440581cb039e 0x4c00e80190042 0x15c4299859e8227) (w 0xb641ae8ac48233 0x150407a41138226 0x147c4a885b881eb 0xcb4264869903a3)) (q (w 0x1c2c3d542399a9e 0x7400981130ffe 0x40c4b343fd8032 0xe43c04403826a) (w 0x1e8440583fd0997 0xff600c801d0026 0x40c09a82290261 0x6643c084e718a6)))) (q (q (q (w 0x7340e783850e16 0x20643fe8243047a 0x1ffc33d877f0eee 0x4c1fe87ab0226) (w 0x3262089c019003a 0x108c214842f0332 0x1adc3eb41318226 0xff62a888108487)) (q (w 0x192c49a8b751961 0xe4414c874e8b87 0x4c41d6876106de 0x1f5c3248d008cf7) (w 0xee41de89350dce 0x3642365c7630226 0x36c06a87ff12d2 0x13e43b481350186))) (q (q (w 0x1224081856319c2 0xee4217855109ee 0x44c1dd84230852 0x19ec3c086bb0262) (w 0x4c41ba86ca8263 0x4c633d87810d76 0x326233dc56319c1 0x10bc21484230262)) (q (w 0xdf43c041318226 0x1c0236ac6bb0d97 0x1cd2064c0c901b2 0xa745f384910abe) (w 0x93c391872d0e62 0x192c2458cdf0ce2 0x179c1458662853b 0x81c3b144918bda)))))) (q (q (q (q (q (w 0x1bbc670474f8d96 0x4e40c7819b0752 0x252c10f810300d2 0x10bc0988b110ec6) (w 0x21543db83630846 0x124430f82d903e6 0x1d3c2f88663046e 0x10a41de86d50772)) (q (w 0x7ce36586670226 0x7cc3ff82b10d95 0x124430f861706c6 0x10a41dc83bd0cce) (w 0x1b2a0f9c6d50226 0x10a40988b110072 0x187e0898423085e 0x10bc21184290cf6))) (q (q (w 0x8a45a646cb8226 0x4d42c18cc3167a 0x1afc2ec80530336 0x1b2c39e8a270d26) (w 0xeb43b084f70206 0x192c36a83bb0772 0x7cc3eb85fb0f6e 0x108c214861f19c2)) (q (w 0x187c2ba8113085e 0x7ce0898429085e 0x1b9230fc06b15f9 0xee435086bd07fa) (w 0xff60f981130776 0x354262869d1639 0x1fc533851f0042 0x1e043db876907fa)))) (q (q (q (w 0x2c441db80391582 0x108c21784290262 0x26421fec1f30226 0x108c1fe8ce103e6) (w 0x1b2e089842f0852 0x10a421183fd0cf5 0x1e021fec113085e 0x1ad40fa82cd121e)) (q (w 0x1f5c32486b70be2 0x1af41fe89350dce 0xeec1dc83bd0d96 0x1f5a1fec11303e6) (w 0x199c2f985fb0922 0x44c21483b9077a 0x1eda121c5fb0486 0x1d8427c8ce1053a))) (q (q (w 0x193c5bf8131075a 0xbec08184ef0d26 0x1aec3c086e30d2e 0x192c49a85510772) (w 0x10bc21484230486 0x7cc35b87d70226 0x12461288ae6853b 0x1edc57a80db1c65)) (q (w 0x7e4230829d0ed2 0x1a5435f898b0bb2 0x24d437187ff0d26 0x1e043eb864b07fa) (w 0x7cc3b086bb0d6e 0x2c743db42438486 0x4c458884cb0586 0x44c211842f0852))))) (q (q (w 0x4c61fe87ff03e6 0x40c14ec19b11c9 0x90c1dd83b909ee 0x4c467083fd0ffe) (w 0x44c21784230852 0x278424882e288c3 0x27bc36084c50ca6 0x154437288db0dce)) (q (w 0xeb43b080db08c2 0x2b940c483fd0ffe 0x108c214813119c2 0x32640f98113085e) (w 0x44c2118429085e 0x263 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1491011),(2,1744983),(3,15089819494550180372486),(4,1777731),(5,1062977070777794597),(6,33853833920188962826453008),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(20,262471096758649569834780794900),(24,792726454290980997),(27,70126147164344535259332741),(28,15101075639),(29,792726454291046533),(34,14363033768),(37,2150098845719594947859730302967830),(44,9076843046387410083975),(47,532369531816794499237045960839),(48,126457663250575),(49,218259904036963),(51,609138438975003871658447847592),(57,6980034645),(61,8188207151),(62,116560313417877),(63,1126023616666280117),(64,77379554463065167384281233),(65,66498779238544706290983045),(69,1035947775090065607),(70,68010121102127861117100116),(71,9076770979996205965462),(74,5704802357),(75,77380513806354687546695842),(78,62870636630557474967060496),(87,15503622231),(92,1153045214363582679),(95,14362771508),(96,968374535534575763),(100,14942245541958624911366),(102,255044061170305523542269575212),(111,1085497268072390852),(114,15717068780757343856017412),(115,25388475337673277540712452),(116,468430992672219143),(122,1013428127954018461),(126,1071984270166769830),(127,382838957366747165),(128,468429892288651341),(132,279806489250093412375759142948),(137,1335409),(140,77379554476576516559511712),(141,1108013067185864867),(142,6308716599),(143,1130522268155822230),(144,77379554490089513994657937),(148,117657878831238),(152,7932757550916841644117),(153,77379960309449737796894870),(158,1153045214564933716),(160,100065692762245),(161,1376343),(162,1126035161202991267),(163,14362673237),(165,9445746394416463446176),(168,8523220012051395698710),(170,418865005472260125),(174,609138438938101360918879723692),(175,8412728726289265606860),(176,4990022472863264538348699038982152),(177,262470492037476332790977060868),(181,8154415732221310812292),(184,74357203020540446961614998),(186,68917073568110934525976724),(191,9445818459158333653161),(193,52231030382612),(194,74357793388417197140197542),(195,436895898468458528),(196,62128917176382),(197,35737819324438),(198,292768064666312729),(209,7932987261437885997188),(212,131948576833633),(224,972895731307487380),(225,224307217989731),(226,216060880781411),(227,132504910045341),(228,56631627399206),(232,77378188899537875133767748),(234,8707894651364685815941),(237,1315079681447600132),(238,1315106069726666756),(247,6912925761),(248,8892168410377017901201),(253,47830903496724),(254,1324114368627269638),(263,1031441424804364421),(265,819750800968704134),(266,1035923583082487942),(267,1035927981531652230),(268,32040297616812779986280454),(269,279805884492008677734298812444),(270,8781695141208258961583),(276,17593863946245),(278,60480052568102),(279,30225580753349873957486598),(281,56631627014151),(282,32038895677780574146494492),(284,77375089833013894940434452),(287,123709890871403),(288,105007723020320),(289,9113659926605745651825),(290,712789),(291,102266259734690),(297,105562780213273),(302,633891798155492505099013718161),(305,8855500128052712046780),(307,8744747577974843482260),(314,30239925592079),(316,9076811516241478590662),(320,860289795288826018),(327,5192841583587911130978055094476820),(329,8302030248547540533312),(331,119860593524904),(334,436895896656093206),(338,58830852235349),(340,141298519375936),(344,1040435979809628329),(345,1085473625552068770),(351,567044548113810799563835556045),(363,100067639189659),(365,7181353014),(373,103908144218140),(384,486445941273698389),(386,9076798001593164415059),(387,104465886920854),(391,42540285882631458979341945817414205590),(393,1031424932129874068),(396,18777495616067495112125664433872830493),(399,1130522268155428926),(401,1013416031178530976),(403,972894631594926228),(404,1108009767241474203),(405,508963939410231334),(415,32038784983802034472189980),(416,569510755420553886601632301192),(417,869298643609600157),(419,7969961830873688367239),(421,100609542119447),(426,31435871794176983291863047),(428,508962288934977606),(432,80273342496855),(434,292768064196550681),(435,262463238002884740209226858500),(440,9445602264932790042781),(453,57180980633668),(463,1819512527936544812),(466,9445723863772801810592),(467,74357461319966529617059902),(470,80273342496835),(473,2150098845719558013830939430526982),(475,887298196832829572),(476,896305396087570564),(477,950348591616016516),(478,124804368744580),(483,2398355982998862823446),(485,3837377684775725842509),(486,15089819494548301324294),(488,11953940565911115702276),(493,116561924366468),(494,125358017388676),(495,125358554259588),(497,62128917299225),(501,119687567288492760051744797),(503,98962892316696),(504,12027736550504854511622),(507,9445764411013190820009),(509,117661570228358),(513,7932834068123330224148),(518,609136020754362200886062203014),(523,89615902122005),(524,4169459613798886850622),(525,8892344075504718160017),(526,74357830281905344760897734),(527,15053020595190753755202),(529,923326993851793540),(531,7382507579),(532,932334193106534532),(534,103914653884478),(535,986377388634980484),(536,72846082666534654589804701),(537,119860593524899),(544,414377898989232148),(546,508962289404715020),(548,968374537145360519),(554,999917878962077875),(562,954842291477094409),(564,9445818439365111021737),(565,10810269458237556883522),(567,9445746396616225054880),(577,129757473153181),(580,609133602681357510002217107588),(585,152464114761132892237933292391890264653832),(594,633894519419304374918220202164),(595,1753251),(597,2150185501824687082370019671310342),(600,74355690162263947768733721),(601,8892199938873548415138),(622,117661972742198),(623,117660629925952),(624,67128163885980343808785914185186852868),(625,9445602261083559796881),(627,14905478176593689354272),(631,999917878962077846),(634,32947139744644019507281964),(644,52232909922324),(649,62129319977047),(651,7896026165961017204756),(652,6979870728),(654,756683904383131668),(656,609136625549358419929361334407),(661,1153054010523525293),(664,262471399174598936929398964252),(669,129757070459037),(681,1044961022799651021),(683,53332421115933),(684,382841706011574301),(686,117660629762112),(688,53331683303456),(690,77380144848943670346965168),(691,125354795409436),(693,1008892084881104917),(699,4362469405),(710,15033172055),(715,55531981676564),(721,12953346100),(725,963886874127507481),(727,15436906723),(731,7584145495),(735,1085495068646285488),(737,65289927250916526080376887),(739,508963938873499696),(740,8302003224199252115602),(751,495453140528062471),(757,1108013067185733795),(759,123314344747336099095494722),(778,132506655170724),(780,131951865176092),(783,262470492295739758671432925193),(785,77380144857966263972266129),(786,4169459613798215843917),(787,468429893093924934),(788,554003234286264358),(792,1639371844329504812),(793,60477502054422),(796,1085493419445690537),(801,8449626711987856973988),(802,129757943210147),(803,68010121003032723510181972),(806,62129319985231),(812,110621214004751794283593791),(817,131957436039342),(818,131407076245678),(823,4021795576570601553969),(831,64381941429492603098791988),(832,468430992672677956),(833,4362469401),(834,1031448573240705188),(835,77380144848956864553672879),(850,7859128208856238309400),(851,132506520682659),(867,110016382124033657992216644),(879,14647097636781151133702),(890,1751936540138848260),(891,3691298841),(892,14647178704324095262724),(893,1787965337157812228),(894,1153027620096827559),(895,1751958533056086060),(896,1823994134176776196),(897,1842008532686258180),(898,959366236768223379),(899,35738289045533),(900,1153054011127464123),(901,3691421721),(902,126457864577158),(903,887268507200036900),(904,127558718431395),(906,3252517),(908,3350821),(910,8892393620597372362921),(912,3350823),(913,1769972931565568044),(914,14352044320389790793794),(915,1783483730447679532),(916,14499618272979467206722),(917,1819512527466643500),(918,1842030525603495980),(921,2271773491464582780496249394085892),(922,15053034108739421585474),(923,454899300049461268),(925,3350845),(927,3318085),(928,1085493419378909353),(930,3318087),(932,262472305979671133941301526556),(933,14942340130748496445506),(934,14610298737421724516418),(936,62129320009798),(937,69823657410009289765077124),(938,2251609936497483573855380341899308),(939,2150173129678587115110931150110740),(941,508966138433511469),(942,3318109),(943,1044961022799421613),(944,80273342496875),(945,92368775725188),(946,1026900988382969956),(948,954843394345042004),(950,2990429),(954,1013430875390754973),(955,864771401797632064),(957,292763115857379348),(958,1080944183911415920),(959,963850593599782998),(960,819735405523927094),(963,59380540940324),(964,657604719426961424),(970,1040435979809554582),(977,468430992672546863),(980,32946918338680239438708780),(987,80273342496792),(994,4169432579004164341805),(996,32038895664264827462058000),(997,89620667441185),(1003,1035908187637710950),(1010,6936790980428728860757),(1012,1130530513351917630),(1014,436900846605934617),(1016,468429891281559557),(1017,10939269172),(1018,14942159953224739758086),(1020,12684107808),(1021,1008886589873487968),(1023,810728206269186100),(1024,131948375498819),(1025,7382458423),(1026,140752723869884),(1028,140751784026269),(1030,594282856124500891624589729940),(1031,15302156393),(1034,8523251546599468048471),(1035,454892702778163205),(1037,995401077208121372),(1038,140752186679453),(1044,3837377668281373466660),(1051,468429892288667684),(1056,2150098844208105591415719610859524),(1063,9224435007316671479828),(1066,131957436039345),(1067,47833118335026),(1077,8560329705973257527462),(1084,508942496181723153),(1087,8560329705973257527465),(1089,9445818454208719208610),(1096,33539064520742),(1097,68010121088617062100770900),(1098,122406174350330066272141318),(1099,32989040254996),(1101,4362567712),(1107,131948308258840),(1113,1126032413094748317),(1118,8892344052960971694228),(1129,35738154885152),(1130,35738154885149),(1131,69218308948374753267679286),(1132,9445818460806795862192),(1133,6308913214),(1134,108313439240333),(1135,1067452075250319412),(1136,382838957635182617),(1137,382838957366747161),(1139,30225580658762184805892100),(1140,1071984270166614182),(1142,67077793439806),(1143,292763116058705949),(1144,67624126308374),(1145,51681207705622),(1146,35735805804561),(1147,92369446248501),(1148,34088551882774),(1149,4362510365),(1150,1031427680908943508),(1151,9445723857174792601762),(1152,2271904730338006202848682145497134),(1153,508967237945262128),(1154,262463237855265752723526688774),(1155,1085495068914892996),(1156,1062970470955860062),(1157,1112515014995386537),(1158,15436906601),(1159,51681207705638),(1160,67076518060087),(1161,1035953273654026336),(1162,869296994543542434),(1163,30240126828564),(1164,1153054011127726268),(1165,140753327587507),(1166,262470492037476332793191841836),(1167,9224480048822248685746),(1168,12147990675),(1169,117110606307475),(1170,1153058958325850293),(1171,123709488275604),(1173,990910679707459732),(1175,468429890140741637),(1178,62129319952446),(1179,972894631594533012),(1180,103366375415956),(1181,8560320698774942154901),(1182,1153054010523623612),(1183,1153054009516851357),(1184,131956697014296),(1185,53332153073696),(1186,8781695141206178586793),(1187,472950223430474610530191581320),(1188,125357547167876),(1189,855784546259771542),(1192,140752253845613),(1193,35737819283488),(1195,9445818464106941554896),(1196,8191327264456335212694),(1197,123709756727450),(1198,9445746397715736690893),(1199,46733808001044),(1200,1153058958661296285),(1201,130299040931876),(1202,968374537145335958),(1204,100617461932180),(1205,35738154885168),(1206,35737819299878),(1207,9076816018191838306482),(1209,6752017294917106384983),(1210,4362469408),(1211,6510092336),(1212,32039670540121858879045636),(1214,103915996954786),(1215,32989040255012),(1216,130618134431408136),(1217,62267022338551338585211014),(1218,1044961022799618212),(1220,468430989786751023),(1221,34088551882790),(1222,62871706505693199774892168),(1223,103915527094429),(1225,486445941139333188),(1226,3984965149814021595204),(1227,9224412492627606724791),(1228,140751247286460),(1229,9076816018191838306487),(1230,16845094974),(1231,1080990366486618164),(1232,100617461932165),(1233,35737819324454),(1234,1108009767845642418),(1235,436895898602479645),(1236,90713266470932),(1238,1026926273861558336),(1239,508960090381361177),(1240,7584096273),(1241,55531511914578),(1242,810733700538114069),(1243,414377898519330836),(1244,9445602263833211363488),(1245,1026919676791791668),(1246,8892402627796626964589),(1247,1026920776303419446),(1248,81919790981188),(1249,103366375415972),(1250,9076816013242425368754),(1252,12818792558),(1253,62871263824369476659413128),(1254,1031427681043259565),(1255,1044961022798503973),(1256,508963939007643716),(1257,554002134774620228),(1258,122603734704231),(1259,18777455061154226417482990611476201518),(1260,75318694191124),(1261,30238717452308),(1262,436895897662758937),(1263,121510263562405),(1264,382835108740366361),(1265,382836208453287961),(1267,92368640614409),(1268,125357211328576),(1269,436900846605959197),(1270,864776896871931929),(1271,6308741171),(1273,67077591801911),(1274,1040437078246555702),(1275,436900845532217353),(1277,8892371100948692893864),(1279,77380144817411868233998356),(1280,8560320698775009263749),(1281,62870636653085369849487502),(1282,8449424029661579591814),(1284,9224480046622218576019),(1285,9076811516241478590614),(1288,6510313504),(1289,67625669918740),(1290,972895731307806868),(1292,8188051521),(1295,810733704968315012),(1296,819740899793092629),(1297,954848893044170884),(1299,67077793439838),(1300,12886466733),(1302,74357239914028594649227462),(1303,972895730301067411),(1304,468429892288282644),(1305,8412580035474758303764),(1306,1026924081684324520),(1307,846776247694762153),(1308,131957435981998),(1309,66497856833789775383339156),(1310,33551491928950896100589612),(1311,468430992404308006),(1312,77380144817410225342914722),(1313,77379554490089513994952849),(1314,554004883553706054),(1315,140754267111533),(1316,77380144799408473029337248),(1317,77379554476576516559077533),(1318,9076870067985174544455),(1319,116561924366501),(1320,1035907085978312785),(1322,138001327235220),(1323,1085473625350619296),(1326,5839003673),(1328,103366240837765),(1329,15301681176),(1330,1153058959735431356),(1331,1126023614854242461),(1332,1067410293070250052),(1333,9445759907413227905192),(1334,8560320698771720708229),(1335,869299743725289634),(1336,124807187701924),(1338,4362567705),(1339,8892371100950437871782),(1340,8449626707038779580580),(1341,77380144655275140729553056),(1342,1040432131183132807),(1343,1130533264211607716),(1344,9076662876011016405140),(1345,1031423832416747653),(1346,1108016912255041711),(1347,1107986125795221654),(1348,77380144857964064949264560),(1349,9261089783251350077590),(1350,495453140528439334),(1351,1040435979809628310),(1353,62129655570480),(1354,1107986124787925043),(1355,9261292469426790768844),(1356,292749920375586836),(1357,116558702747783),(1359,1013428677710069908),(1360,106115557081250),(1362,1040435979809603719),(1363,140752254099644),(1364,6912925721),(1365,121510330745000),(1366,67077793103919),(1368,824258248953725061),(1370,125356540239926),(1371,125358553505876),(1372,63777589254200074196631684),(1373,77380144799411771899838671),(1374,125356406022196),(1375,62129655119889),(1376,123709488275652),(1377,1153051261274652829),(1378,12617801780),(1380,4787215711312250152694669966196900),(1382,16040017982),(1383,9445818454207913902242),(1385,103366241173637),(1386,454914145603788825),(1387,508963939007627272),(1388,56826191711672146827321412),(1390,382843355748802580),(1391,9076622340864584360083),(1392,7674638256168252833801),(1393,14647012062339038109700),(1394,6510305342),(1397,619042563604541682897061650580),(1398,6308683801),(1399,14295670941),(1400,1130531065322324030),(1401,1153054011127783612),(1402,34088551653395),(1403,53332421550148),(1404,53332421550112),(1405,46731391868947),(1406,32039855016569794759639046),(1407,123709488275525),(1408,124809201172684),(1410,7382769719),(1411,959366236432547907),(1413,1026940575633997924),(1416,981897982156210240),(1417,3691388975),(1418,8560320691076750287017),(1419,770107),(1420,549493036716564530),(1421,508966138500931664),(1422,34088551858201),(1423,990910679573217301),(1424,54432000286740),(1425,35737819324441),(1426,8187682863),(1427,65894242622850078675615876),(1428,6308634671),(1429,33853944744784538091667500),(1430,62129185644621),(1431,9076622340864584368191),(1432,1639371844329504817),(1433,58830852235300),(1435,468430992873758767),(1436,7859209291242790887558),(1437,819754093932625941),(1438,3837386691975785865248),(1439,106115154485396),(1440,486445941273698372),(1441,1153058957856088221),(1442,106115154485412),(1443,1157525167309062198),(1444,33853944758301934177763372),(1445,468429892825489444),(1446,17614157431096058850378155918396276740),(1447,9076798003793396162710),(1448,62128715710511),(1449,92369446412309),(1451,9445723876418863530172),(1452,876638),(1453,6308765755),(1454,6752183933051188600926),(1456,990910129817288852),(1458,8892393620597372223599),(1459,108312969494662),(1460,468427692124086289),(1462,16107995241),(1463,8117535783463230546077),(1464,1031444175731146949),(1465,972895727079120967),(1468,131951059804241),(1469,35737349513248),(1471,7382483003),(1472,8892375605650314944687),(1473,981902380337037398),(1474,9445602263833748308143),(1475,2150168177918171692144604718940204),(1476,50583642480708),(1477,8707854090377985540253),(1479,959372835784401053),(1480,819734300642713609),(1481,30238717452296),(1482,8412688192243149996164),(1483,1044961022799356073),(1484,712759),(1486,77380476912842898882805922),(1488,1026940575633998021),(1489,14942340134597927993410),(1490,14610298741271156064322),(1491,74357498236005667501957255),(1492,121502545199136),(1494,9445602263833278390417),(1495,508942496182009901),(1499,77380144817425070427848873),(1500,1126029664315736221),(1501,15053002578593220976646),(1502,508963937866604583),(1504,31435871794158843363450912),(1505,574473397570472581673432449156),(1506,35737819299862),(1507,35737819299865),(1508,130307430326404),(1509,1040435979809603750),(1510,807168341448901064183173906457),(1512,463904850171019311),(1513,463906499438460975),(1514,463901001544548359),(1516,7084310912915574169664),(1517,109408386940996),(1518,83017490423861),(1520,88255422209552704338296836),(1522,62128917299292),(1523,53332622385169),(1524,436900846606229533),(1526,100616454529047),(1527,1126032413833306332),(1528,1126032413363544284),(1529,1153058959735431388),(1530,468429892288561160),(1531,62128917299232),(1532,609136020532996765652402487430),(1533,74357830281905344559308966),(1534,15436415081),(1535,106115557031964),(1536,7584096288),(1537,7584096285),(1538,8892375604550803300525),(1539,16107503721),(1540,118761551274131),(1542,66498779337626646268231814),(1543,9076770979996407218326),(1544,959366237707739270),(1545,1067450426050068584),(1546,7382745135),(1547,62128715882575),(1548,819740900598399009),(1550,508963937061117969),(1551,1153051262080164028),(1552,138000991436894),(1553,55531511914516),(1554,508966138433806372),(1555,53332622835737),(1556,123709488275589),(1557,35738154885145),(1558,53332488200217),(1559,8302034753247350628512),(1560,9224480049372071608498),(1561,990910679573217413),(1563,238708374383042582),(1565,8855477612801408032937),(1566,53332622934045),(1567,77380144817417920649117853),(1570,7584096323),(1572,1085493419378966716),(1573,436884902009823261),(1574,77380144830941916288377008),(1575,8523368657784919343254),(1576,262470492037476332793527459884),(1577,7932955736241568268438),(1578,1153051261274693789),(1579,1130525566757953671),(1580,1153058958325850269),(1581,77380144848951916751347888),(1582,8892344074404938121361),(1583,1126029663510429853),(1585,53332622934041),(1586,752158319288533062),(1587,4501446951832146714645),(1588,9076798002144061571207),(1589,121506840191070),(1590,1085495068914892964),(1591,70126147164364328817426564),(1592,9445746396616225063007),(1594,132507057561732),(1596,292763116192899092),(1600,633898146602623115823366406304),(1602,137454792704093),(1604,1080990366486569012),(1606,9076667379610442629270),(1608,1040457421293019305),(1609,77380144848943670346776751),(1610,1085497267333898397),(1611,7859069666459330330756),(1612,119860593524760),(1613,16108011625),(1615,29139004497942),(1616,6510329873),(1617,1153051262214217885),(1618,1008927826861736032),(1619,436884902144081945),(1621,140752253198397),(1622,15944596504593),(1623,468429893161099300),(1624,60477300727830),(1626,55530706485316),(1627,12953493667),(1628,1130524467044843668),(1630,131953610006582),(1632,2150165702038314504837535380291612),(1633,53332622811168),(1634,131956831281231),(1635,30830043577577798159613956),(1636,131953475788852),(1638,6510092348),(1639,262463237744553761983627837444),(1640,1747451633954234372),(1641,8781695141205171814550),(1642,633898146602645627224366383278),(1643,2150158272886700134584118252052486),(1645,981897982156111924),(1646,32038674285319895036256262),(1647,508967238012510256),(1648,1008926177124515936),(1649,9445602261079196704792),(1650,77378373754336014173970577),(1651,999917878961954963),(1652,1044931881915957381),(1655,954848886466486293),(1656,53331481591837),(1657,549710667369995814319500083332),(1659,53332622876701),(1661,74357498236005668642668679),(1662,8560329705974398263431),(1663,2271793298505211346584496205070345),(1665,116561924366485),(1667,508967238012370989),(1669,6308732987),(1670,9076870068535266394151),(1671,1071983720276615337),(1672,83015275585556),(1674,9076870068535266394247),(1675,3394583752918373408805),(1677,851280389426561052),(1678,81915763957782),(1679,1315079681447600149),(1680,382835107062530056),(1681,1639370194458222636),(1682,126456722956352),(1683,468429893160902701),(1684,140753327849533),(1685,77379554481080115716956305),(1688,56631157776446),(1690,8560329707623531487365),(1691,436884902143983641),(1692,1319612968828518444),(1693,32038674276312695781498884),(1694,596741507091464576815783280772),(1695,135802303979684),(1696,247715573369307155),(1697,126457663250599),(1699,77380144817425069285744660),(1700,382843355748802585),(1701,7382745153),(1702,279807395833728110513388732462),(1703,55531042127892),(1704,454910295635566617),(1705,17614096554156082120614521895129235460),(1707,1819482839713095684),(1709,3837377684776531107872),(1710,141303418191936),(1711,1643850149081956356),(1712,1157524067797696564),(1713,15435898904),(1714,1157525167309324342),(1715,17614339990118186069326309215617474566),(1716,418870503634346005),(1717,8117540287062857785477),(1718,1035947774888738918),(1720,633898146012183173780890452125),(1721,633897237842002364170351968308),(1722,2028404388097684947838993942331398),(1723,14905446628856040955950),(1724,1008905279020638229),(1726,468430992873914404),(1727,98966516178965),(1728,15944596504596),(1730,79169199546392),(1734,1031427681043259561),(1735,995408780232728640),(1737,382841706145816605),(1738,9445764411011915595933),(1739,824258249289400482),(1740,9445858986604560236706),(1741,815233455163146264),(1742,1040432130579153043),(1743,1040432131384615062),(1744,508942495712141344),(1745,8892371083905859920022),(1746,1153042463839395988),(1747,7121298999746992775313),(1749,72543998609921208654618676),(1750,3837386693624248025165),(1751,9076843046387410321519),(1753,8892344075504718569632),(1755,508966138500620335),(1756,7382482995),(1759,67074370428967),(1760,2292169807571370293487072987627524),(1761,8449563661043385049253),(1763,121510330744860),(1766,810727101253754889),(1767,68008718906355281675100182),(1768,1013431426019131444),(1770,13745371906055),(1772,1819509227992162308),(1773,3837386691973973835783),(1774,3726688205987186515988),(1775,508942496047505425),(1777,77380144799410672119685280),(1778,17614319690372888063741565640496234533),(1780,574473093641755076055350427813),(1781,1182081069770253497540512980295002972259631132),(1782,123314603042283878139674690),(1783,88255274473445787856699396),(1784,62129319952449),(1785,32038895677780574146437148),(1786,32038895686789422668619804),(1788,2292174757518618429041630098505756),(1789,125905424113776),(1790,574474000446768720772995268740),(1792,9445782430361314623653),(1793,131954281095232),(1794,8264843959344669401113),(1799,16106987544),(1800,8560329707621518287023),(1803,621520257551542803341033963682),(1805,138002535383208),(1806,1085495066498506915),(1808,5192893616968946868773949726392482),(1810,7084410015749225414812),(1811,4169432587251776741424),(1813,122105677222655503794348064),(1814,9445764413760694665373),(1815,74357719601440902302277839),(1816,3136252770842604445716),(1819,9445818454207444041885),(1820,1085493419445756073),(1821,17593863929873),(1822,35735805788177),(1824,4169459613796068098093),(1826,85768417058849),(1828,15302197353),(1830,116562259910788),(1831,126455917649972),(1832,100066832949311),(1835,1013431426421997652),(1836,123709889871900),(1838,508963937866588197),(1839,12684107801),(1843,14905478176593689411616),(1845,14905446628856040898589),(1848,14905446626656480772125),(1850,125358352932996)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2689477 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10a41db8ac10ae9 0x44c0988769085e 0xf8e2b183e283e7 0x1edc0f9827919c2) (w 0x10bc12181310ed2 0x44c21184290772 0x174412f8a3a8263 0x96453c41f384ce)) (q (w 0x4c41b08b828487 0x44c21784290846 0x97e2b98c6884b3 0x7a13cc57118d1) (w 0x16b41f986b50a36 0x1c1425c832887fb 0xe7c5a8872a8653 0x124635d8a9488c3))) (q (q (w 0x132e37884a11a55 0x193e2ac80e112bd 0x19ee2d487a31781 0x1072365c8370985) (w 0x10c6b5441d87e6 0x28423980988dab 0x1cf631b85ca88e7 0x2dc23a7c0d3122d)) (q (w 0x1d4c279850d08ea 0x13ba286c6b7096a 0x28b23a9c47708f6 0x13c23d0c6b707e6) (w 0x1e8e21084250aea 0xe4a3fec53d1bc5 0x4e2405c257049e 0x21aa408c06b0222)))) (q (q (q (w 0x14440a648138b5a 0x206634d8bc68a23 0x37a1e8c43707a1 0x37e241bc6151b86) (w 0xefc4ff48658902 0x2d3a443c4c7098a 0x3bc269488b8ae2 0x92c174488f8972)) (q (w 0x183c34848c5849a 0x125c66d48cb8c6e 0x5fc4dd48d1893a 0x127c46c417f877e) (w 0x236600780f8893f 0x353a472ca1f1729 0x126c66d48eb8d8e 0x136c05f4929892a))) (q (q (w 0x24c61f6840e925b 0x18bc549824b1849 0x25361fc83469267 0xa9e1538aa11481) (w 0x336a4a7c19d12e9 0x2c426942bf857e 0x1ffc15f85331116 0x1e844108cfd1a6a)) (q (w 0x393c55e86b70b5a 0x25562f984b509f2 0x2d427885150d69 0x2ec35a40b58162) (w 0x134c26a850f0a1a 0x16b435b84b5016a 0x2ee35b841c816b 0x10765b8863701bd))))) (q (q (q (q (w 0x1ffc05a80bb19b6 0x20844288cfd1a6a 0x1fbc72786070b5a 0x2c1205acabd0be6) (w 0x48c2f3883b0c92 0x16b435b85f309d2 0x2e4c6ce883a89ab 0x16b467e8d350ffe)) (q (w 0x10242c2450d8f5e 0x34d43ff84d50a1a 0x16b441085f319fa 0x66c05a8abd1c9e) (w 0x211a05ac7af0ac6 0x23ca05ac0b512aa 0x1356086837d0ac6 0x1bea286cb291239))) (q (q (w 0x210a28ac06f00d6 0x16024aac84500e6 0x20dc41049678ac6 0x25c67278abd0c6a) (w 0x13224bdc19b0f5d 0x192c20c49878782 0x35fc0d280288833 0x26463e7884d0f5e)) (q (w 0x1b62074c0e917a9 0x352a33cc6db0cf2 0x1bb415349ab8ac6 0x271e2b18c3c854f) (w 0x63c08689b50269 0x27962b18c26936b 0x1a6427683e10bb1 0x14c66e49f18952)))) (q (q (q (w 0x259e080896693f3 0x33924e9c9d30dc9 0x2d6c06649fd857a 0x2ee30480ba819b) (w 0x102a32cc6590dc9 0x157c23f86e108c6 0x104c02683f088c7 0x11fc2c049ff8816)) (q (w 0x182c67e4a078abe 0xdf441d4a0d8b5a 0x285e1fc8c4e941f 0x2082469c1b311a5) (w 0x286e7278abd141a 0x143250ec6fb07d5 0x329c1268b1715ca 0x158c0cd83750722))) (q (q (w 0x101c5a6813a8a1b 0x18ac46f85b90792 0x1a4c32486ed0d1a 0x213441f86e50dce) (w 0x33021e4c85108fa 0xf34052870301a2 0x34620f813b0272 0x1a441082051a79)) (q (w 0x247441d824901a2 0x20fc1e4837f06fa 0x11c0078851109a 0x1bb46b84047962e) (w 0x2b943e78363036a 0x66c3f780470a46 0x20f415e851f0ac6 0x20fc426847f0a1a)))))) (q (q (q (q (q (w 0x160c50d848b10a2 0x32843c6819b1986 0xc32023c9e50ac6 0x34635d82d50246) (w 0x1f3c2948b611085 0x87c0508b67036a 0x1ffc03b803b0062 0x220a018c51f01a2)) (q (w 0x147c3f7803b8dda 0xaf437886228793 0x220e29f86d88c47 0x170233fc0f30cfd) (w 0x135441d48df84a2 0x152c61687ce9437 0x24ac3d788470a3e 0x28962b18c629257))) (q (q (w 0x2a7c4954a2b8a3e 0x13543d7492b896a 0x20ec35d87a2945b 0x1e8e42384b5145a) (w 0x2cc24e5c1bb1395 0x226c4e98e6b052a 0x213441e868306ea 0x1dbe3b781911092)) (q (w 0x1dbc03889cb0f19 0x1ac03788210e02 0x15440c8813b00d2 0x3e400b80a319e6) (w 0xefc020844708a2 0x108406187ef107e 0x2b043d7814f086a 0x1e8c15f892b016a)))) (q (q (q (w 0xafe21284b50842 0x226c196831f1771 0x120c41e83750332 0x1e8c3d78ac1089e) (w 0x1ff215fc2bf0f9e 0x23444c644478de2 0x4d40c781970f1a 0x1ebc33f805700ba)) (q (w 0x172408184250186 0x17649582bf0162 0x174423897b0269 0x30c3d782bf0206) (w 0x11c33f405d9256 0x236215fc7af1256 0x28b441d4425802e 0x40c25a84f10d76))) (q (q (w 0x69c49580c3026a 0x17263d782bf0f9e 0x1544082806f1439 0x4d409d80490b92) (w 0x20fc15f87cf034e 0x24ac06187af109a 0x15c42b98cda857f 0x282c35d883a8b93)) (q (w 0x4d43d78103021a 0x30c3d781910edf 0xafc42385c91256 0x63c3b747a380ba) (w 0x1dbe2a087af0b3a 0x4d40818bdb09dd 0x21441be85c291a3 0x1c41f0878d0942))))) (q (q (q (q (w 0x1dbc23e84130816 0x1344425883b077e 0x19fc63486b70d76 0x17243d187cf0a82) (w 0x30c02e82bf108e 0x1ebc25a80b51256 0xc40ff83c880bb 0x208441e8a1b0576)) (q (w 0x11fc428850d0f1a 0x2fdc6618be708fa 0x66c02389e5144a 0xc6426883f0ac6) (w 0x234c023c24d0721 0x2d60d9836f0096 0x211c018c0310f5d 0xfaa02ec05d09f2))) (q (q (w 0x43441d42bf974a 0xd0e1a183a08793 0x12a1d0c3d916c1 0x6dc2ce450d849a) (w 0x158623f85608b87 0x41408586fb0e9a 0x1dbe28a874c8cff 0x333a331c28d0cc5)) (q (w 0x1e8e2d48b3706aa 0x23662d6860b172d 0x24ae01e845107b5 0x96e18e825b0501) (w 0x4da140c1f51b5d 0x34c3ed497b93ce 0x32b43c6498d8f76 0x41408583669397)))) (q (q (q (w 0x41408586fa86cf 0xa3614683109437 0x287635c820d043a 0x2a3a18ec31d1271) (w 0x2f605b831d017a 0xc9449c80b1151d 0x1ae405e86b50642 0x270a05ec2cd0b5a)) (q (w 0x91c0f585cd04ca 0x2f400e85ad041a 0xc741668ade863b 0x9941794a2d8d72) (w 0x91a132c1eb0b9a 0x17a45168265150a 0x1ae400e80bd063a 0x2a0a05ec2cd0b5a))) (q (q (w 0x207a18ec1ed1276 0x28b60e581130c2a 0x16b40f5893b04c9 0x8442904265859a) (w 0x148616685ad0d72 0x2f42908dfd0ec5 0x28b416685ad063a 0x2dc439e801a863b)) (q (w 0xc4419286b5096e 0xb342f283fb00ca 0x16b45c08c05048e 0x196c35c831d0236) (w 0x173c50083b68a43 0x7b464887628bcb 0x14842f682110bca 0xc7408d85ad017a))))))) (q (q (q (q (q (q (w 0x7b42f245218d72 0x17a42f382110772 0xc7408d80bd0b5a 0x9643be473d8d72) (w 0x28ee2f281ed145b 0x21ac0328a1d1471 0xb342d68a3b0422 0x1ae418e811b017a)) (q (w 0x46e39e85210e7a 0x2f42f281e71409 0x8843b1431d8b5a 0x207c32285e90cfa) (w 0x4c0e581cd0226 0x1ae42d680bd063a 0x1ae41fc8ba6839b 0x2d9c1a482f2863b))) (q (q (w 0x173a020c3b70082 0x9941238041140a 0x17b464885eb041a 0x73405e82cd0d72) (w 0x1062d6811b063a 0x5425d86cf0d69 0x173449d83d705e6 0x1ae41dc81ed0b9e)) (q (w 0xc740e680bd059a 0x46c02083f30b5a 0x72c3888c6e8083 0xc740e680410026) (w 0x207a020c5ad0236 0x182c41c40bd8226 0x269208dc0410c12 0xf5c34241cd8976)))) (q (q (q (w 0x4c2132c1ed002a 0x1ae40e6826501a2 0x1042f182cd0b5a 0x46e08d83f307f2) (w 0xd26020860b1055 0x182c2f980731059 0x46e1a4811b0082 0x104305882d000a)) (q (w 0x143c22980148693 0x5221ebc3a103aa 0x114e1e984d70a92 0x1c1419483fd0a36) (w 0x1ad41eb83b90246 0xfe41f984b51672 0x16b435c811b0692 0x10430480bd059a))) (q (q (w 0x146c25a84528237 0x2cfc2a582628693 0x5740a4835f0c82 0x13e41a4801f08f6) (w 0xca451784f70a36 0x10430481230e0a 0xb3425a86b50236 0x1df20a4c6b90b5a)) (q (w 0x1b340ea41318262 0x11ec33141d58742 0x84427b85f118a6 0x752131c6b9024a) (w 0x3bc0a441d581ee 0x1ad413181d50262 0xb342d686b9096a 0x4c608d80410c12))))) (q (q (q (q (w 0x91c0ae820d0519 0x182405e82cd0d72 0x1b6a0a4c11b0082 0x14416415d8a8e) (w 0x4c609880410c16 0x27320eac1eb0c85 0x2a94131ca6f06a2 0x10430480bd059a)) (q (w 0x2f41318a8e851b 0x2b4a194c0410c12 0xca40588a2d06a2 0x18241668b3f051a) (w 0x49453e428d8082 0x3ac0788a2c8653 0xd261068d9681e3 0x17c4330897d05d9))) (q (q (w 0x28b40f682650692 0x16b435c81cd024a 0x10430480bd059a 0x9143dd43498236) (w 0xd2402243d78f72 0xd2609880410c16 0x182c1a481230089 0x7521a4c1310082)) (q (w 0x52400f835b1332 0x13fc362858b0ae6 0x12f451786b509ee 0x4c41a48045039a) (w 0xb34020860b0236 0xc420a4c6b90b5a 0x28b410885f10cc6 0xd2402281cd04ca)))) (q (q (q (w 0x1824305811b0262 0x1ae42d682cd0082 0x164c36d41d58292 0x101c09d43fd8dae) (w 0x1eb426386710332 0x30c4158839104a 0xff431585c505e6 0xb34324866112fa)) (q (w 0x13dc25486ab017a 0x7542b984ef0d72 0x4c41468349008a 0x182c2f9811b0c12) (w 0x2b4c51644538082 0x17c4106821112fa 0x182408d80bd08a6 0x1ae42d682cd0082))) (q (q (w 0x3c417944538292 0x3664516854f03da 0x17c4106821112fa 0x1bcc27f811f0ea6) (w 0x2f40ea842108a6 0xa341a48045039a 0x1824305811b0262 0x1ae42d682cd0082)) (q (w 0x2dc42e540418292 0x20b4039882a8237 0x5261e289948263 0x756299853d052d) (w 0x2020f6c0ef0d49 0x34c4c040818376 0x37c4ef8614841b 0x128409042118c6a)))))) (q (q (q (q (q (w 0x3242578d4e8243 0x1bc38987170dea 0x260c517428d80d6 0x1eba1a4c4490246) (w 0xa5469d44538d06 0x353c317802b08a6 0x1a5436085b9195e 0x210c1e2884d0d26)) (q (w 0x169c526447b80ba 0x20842dc8359040e 0x19241e2866b0cda 0x11ec371899f08a6) (w 0x181c02e88430cce 0x11ee1ba80bf0d76 0x105424084f50ce1 0x121c31284c28a1f))) (q (q (w 0x36ac287891d0782 0x114c14c82951042 0x213434a86c10d7e 0x1744218667107e) (w 0x44c6fd44539092 0x143e35380bc8227 0x329228dc53f1cad 0x182c69a45218a7e)) (q (w 0xd361a68a368a93 0x12ca20dc5450835 0x12ec13c44b3996e 0x12ee0898c3e84f3) (w 0x1dd204bc113012d 0x18145fa41138a8a 0x23624b808c8b17 0x385a27ac61b09e9)))) (q (q (q (w 0x1bac64045938d42 0x179631a88368b8b 0x33022f5c3c50d95 0xdac1e344398872) (w 0xd562fb835486d7 0x422147c0db051d 0x6b418c41099666 0x186e2fb87a2878f)) (q (w 0x28404d82830121 0x17a413f80668123 0x14dc21840678d16 0xa0e2ff8d6c8137) (w 0x28b229bc5ff0fc1 0xae47244625802a 0x914450464396da 0xf32335c8ad0c8b))) (q (q (w 0x19f609d81390222 0x35020c3c485030d 0x1bc0358703079a 0xa64025467d8cfa) (w 0x5da025c36f12a6 0xc22342c54506ba 0x91443746a594de 0xc5417d46a790da)) (q (w 0x29fc53246cb862e 0xdc2366c6ed0c6a 0x1bac60f43718dde 0x1c1624e8d6c8d9f) (w 0x1c4612280051145 0x15142d28a4b0119 0x2b8409d473d836e 0x21c34181990522))))) (q (q (q (q (w 0x30c0db8d6d011a 0x1f042a284b509a6 0x1cf437788751146 0x23423bac711115e) (w 0x167423e81991936 0x1bbc43a87750ae2 0xefc06187c10e7a 0x228c25a8ac109a6)) (q (w 0x6dc62e8711115e 0x1aec430473d8a8a 0x1c1624b87048eeb 0x23041df863f08ad) (w 0x33143a489b30986 0x1b9437388db0d7e 0xdd421a88c9111a 0x19c222bc087029e))) (q (q (w 0xa5414c842709ea 0x12042e38cc5078a 0x1a1442545c78716 0xa2342c0c301b6) (w 0x171c28487490332 0x22344668c9b08ae 0x15140a785791192 0x6dc0438685086a)) (q (w 0x397c49f40298f82 0xa63e080290dd6 0x21842d0855115d9 0xa443a80390dde) (w 0xa63e081b70a8a 0xcbc09d85150e4d 0x1124078445781b6 0x2f1c43082cd1272)))) (q (q (q (w 0x115c425833f062e 0xa5414c832d1066 0x6643418a7515f6 0x22bc0a788c9111a) (w 0x21d4078c8cd048a 0x15cc20d85a10dde 0x151438280291ada 0x91445787c1036e)) (q (w 0x2184385884a8053 0x3c443a803914ce 0xa42b886c30836 0xa612288af0f82) (w 0xc5e24b85730b39 0x6dc2a284f90e7a 0x22ba22bc0291146 0xa44518457000a))) (q (q (w 0x115e38888ae8053 0x21d43e0829b0d05 0x24fc0dc8497919a 0x52e014879f0296) (w 0x1a842108c570819 0x67444d440d8d56 0x52c196835710ea 0x125a0a5c0290f3e)) (q (w 0x11bc2cd81b9092a 0x2e40a58d6d0ae6 0x115c014879f0a8a 0x233414d894e8297) (w 0x52c37788750dd6 0x377a0a5c0290f3e 0x126c36e88cd065a 0xa43cf85450896)))))))) (q (q (q (q (q (q (q (w 0x125e0a587c10b32 0xe4c09d80db067d 0x1666405836906e6 0x233414d8abf0722) (w 0x6bc24b8d6d1b66 0x228c2a2814f1192 0x52c3e0807109f2 0x125e014879f08ae)) (q (w 0x21e40d78599157d 0x1bbc46688750536 0x166603888c90dd6 0x212c2e3c0db1c79) (w 0x16642d08497103a 0x115c27c88a30f82 0x53c014879f0296 0x2e4c43044978a8a))) (q (q (w 0x125c342c8750072 0x1e7c3e08071032e 0x29544b044978052 0x30c06d884b06ba) (w 0x1f042cc818f1c76 0xa43cf84f91146 0x1c1622b814b029e 0x226c078832d127d)) (q (w 0x15c46b681970d0a 0x166438284970ae6 0x13e445187c100e2 0xa43cf84570296) (w 0x18e41234029829e 0x52e0928c5281e3 0x3c635882d301e1 0xa0a169c98f18bd)))) (q (q (q (w 0x11c45db85470a72 0x18d438e86ed0d12 0x2ff415c890d0be6 0xf4420742839936) (w 0x145449843d18822 0x12bc340874d12f2 0x69c61b4497895a 0x25fc48289168b33)) (q (w 0x28fc1a584e48d0b 0xd2e1f4855b1a62 0x131425684af15f9 0xb344b243e98992) (w 0x1c161be88f289cb 0x1b414f8189078d 0x1c043fa872f0276 0x2b945898e6b0dfe))) (q (q (w 0xce4088810712a6 0x6cc46980b50662 0x1b617b800306de 0x2d0205ac54b16dd) (w 0xdf458e41078bee 0x353c2218978878f 0x2eea388c3c50992 0xf5426c471d879a)) (q (w 0x7c615a81f089b3 0x28bc67384750691 0x1eba15ac4490ffe 0x109c48e43498792) (w 0xe423d883c8793 0x1b8a23ac3e3108e 0x20f223dc37508a6 0x192423d872f8072))))) (q (q (q (q (w 0x211c23a88491a1e 0x2114664885107c6 0x26f42dc4475815e 0x1a0c65a829108fa) (w 0x33a427482b488f7 0x11ec41e82b919a6 0x169c1f08abd1376 0x1ae42f4894511d2)) (q (w 0x1834103805d1086 0xfe46d142b58b62 0x34467487ff024a 0x11ee30682070572) (w 0x1a4c2dc8dd112a1 0x26ec19688471ac2 0x29d44d586e3157a 0x192432d85b106ea))) (q (q (w 0x199c02e8843056a 0xc4215ac47b107a 0x12f409182d5138a 0x7a40f187ff048e) (w 0x28345fd86150fde 0x183415a88490b5a 0x211435c820708ea 0x167215ac821015e)) (q (w 0xad43d744758942 0x1d1c22d83f0856b 0x4b41e6840f0826 0xa3434c8be0825b) (w 0x11ee09d8d4f00de 0x11646bf89871321 0x13a628f8dd10a8a 0x212431589bb020d)))) (q (q (q (w 0x35842748c490dba 0xcb42cec5790cce 0xad442587af14ea 0x4e408583cc8e7b) (w 0x107c3a685150276 0x11fc2c243cd95f6 0x333412680cc8efb 0x2be441f837512ee)) (q (w 0xad442581a1030e 0x211c2b1873d108e 0x15841e640cd8e7a 0x26ca1e6caf9030e) (w 0x247419f84530a5a 0x2dfc2b4856f0d2a 0xa6414a893511da 0x1ebc0cc86831136))) (q (q (w 0x2144425883f109a 0xdd425f8c8912aa 0x33615a80cd133e 0x334421805d017d) (w 0xad60cd83cc819b 0xc649680311089 0xc442380cd0e5d 0xc60188846819b)) (q (w 0xc121e6c0cd141d 0xc161ac8d4f07c2 0x24621accb991089 0x69423d445393f6) (w 0x12846e684128e5f 0x18ac346873d88fa 0xc442489bb0602 0x1e7c2d88d728f3f)))))) (q (q (q (q (q (w 0x210c42588210cce 0x1e323cfce4f0f5e 0xa4415d8953035e 0x20843d780cd1076) (w 0x1bac3cf41af907a 0x1e7e02e81af0062 0x1a541c7812b098d 0x167431986e3065a)) (q (w 0x192437584e902fe 0x2fc02e879f1086 0xc441d884b06de 0x20843d780cd107a) (w 0x4440968a128b3b 0x4b61b786330dc6 0x4b4324873d0d1d 0x5fc0d785bf12e2))) (q (q (w 0x1bac02e884309d2 0x20ec41f8b99017e 0x17543d780cd0062 0x20f4410859d0c1a) (w 0x10c44da85a0825b 0x20ec018812d0de2 0x272c3e7417f819a 0x18ec0e386490c46)) (q (w 0x43458e86970dd2 0x5fc2a885c906fa 0x4b4018805d1086 0x5fe05f80cd1076) (w 0x6be0188571017d 0x4f43618bf11375 0x4f6018812d0de2 0x104a1acc05d06b1)))) (q (q (q (w 0x1e3403881af027a 0x5fc23e84a11252 0x126c465413d8062 0x2fc02e85e482ff) (w 0x2af441082b902fe 0xc409686f11c9e 0x7e4480412d827a 0x15a426183c115fa)) (q (w 0x1b8c13b869d0ade 0x1bdc57a8b1d0dca 0x2134086837d11e2 0x33441d8667107e) (w 0x4b6421812d0a3e 0xfa409ec1111ba9 0x20ec1ac812c835f 0x4e2096c7af019a))) (q (q (w 0x170a0fcc071032e 0x3341a443598a82 0x19d412787c88693 0x35fc6c044e98ce2) (w 0x210c0a783490f5e 0xdc22cec0bf00ba 0x20f41b184831826 0x214401886331962)) (q (w 0x4b466480cd1076 0x21244dd85b886e3 0x26e417e8e2d0d36 0x201431585f103ea) (w 0x20f417586ef0906 0x1adc32485450fde 0x1ebc6e78371133e 0xc466480cd1076))))) (q (q (q (q (w 0x16743e7805d1086 0x12a1b8c0bf025a 0x1ebc1b8859d8332 0x20ec428883f109a) (w 0xd261a4812d019a 0x102a1b8c12d1991 0x168423e84110c3e 0x1e342a885690376)) (q (w 0x32c40fc89ef0ca2 0x2134377810d163a 0xd241f98dd107c2 0x210c1e68af50062) (w 0x21441b880bf00ba 0xc6066883b025a 0x20f402ec10d0b39 0x20ec09688510062))) (q (q (w 0xc6426883f019a 0x1eba05fc979098d 0xdf437140318062 0x33441d85d90d26) (w 0x267c425834907c2 0xc609680311912 0x33da030c47900c1 0x117c62840cd8ac6)) (q (w 0x225c46d86e10676 0x132434a84ad086e 0x14a42c080e1134e 0x22ac67b87da825b) (w 0xa9c51a82b28693 0x29aa159c2b906a2 0x1bac4ab43719232 0x16141268754879b)))) (q (q (q (w 0x2ca45728b171986 0x6841c8889b1356 0xd44018443786ea 0x14d43618bf088bf) (w 0x167630288ac88f3 0xcb41ab898d112d 0x2d0a2e1c03910b6 0xc8c41645c99972)) (q (w 0x150c5c1461f8062 0x170c22f46238a6a 0x9e412f801a8b87 0x16b43048c0484bf) (w 0x46627c81188dd3 0x1b0416483770635 0x1cf6375895c86ef 0x198a322c0050c89))) (q (q (w 0x48c5048c530b26 0x15745068dfd05aa 0x16b435c87f711b2 0x21b42a48d0f0c16) (w 0xb5409183108a93 0x182c35c8a0d1bfa 0x343c23b85488cc7 0x152620e8b1088ef)) (q (w 0x28b223bc4bf08ed 0x29145134755942e 0x136629e84d88f1b 0x1e7e4478c330eed) (w 0xeaa3d1c2451151 0x28b23d7c3510566 0x85a076c0f301da 0x262413e4217850e))))))) (q (q (q (q (q (q (w 0xdec13a865703ee 0x9f6589827c850f 0x1e8a32bc37b17a1 0x15042cf47a3800a) (w 0x9cc6f945418372 0x9ce17e82fb0d96 0x28b22cfc7a31169 0xc23e4c1250246)) (q (w 0x36c4db47cf94c2 0x2e1df800a8fdf 0x1fd63ed82450fb1 0x228a3ffca7b0061) (w 0xc240ec8af048a 0x2e74018481f971e 0x12cc1a883709043 0x163445543718dda))) (q (q (w 0x20de32288ac8967 0x238241dc0d71aa5 0x2e8c273483d865e 0x2cec4df84c6907f) (w 0x210e42f89bf1326 0x5ba3aac7c90ea9 0xfcc07e45118a22 0x80c5fd40fd8cb6)) (q (w 0xb4407782f2908b 0x2be16c80ae908f 0x212610182a10441 0x1f92425c1151531) (w 0x440a047e58c06 0x213656c80308283 0x20aa177c2ef0061 0x545934851878a)))) (q (q (q (w 0x7c00d862490d7 0x21e657780308c4b 0x862435c01b10d5 0xcbc4a983351626) (w 0x6cc1b7896d071e 0x1b0c61848cb8586 0x146c2d248d1896e 0x2360dd8081011a)) (q (w 0x612232c4650271 0x17540fa821904d6 0x234e00182b48a37 0x212246cc103142d) (w 0x8dc10182a11bd2 0x23a60cc88249093 0x104a1a7c34f0061 0x2dc426848f193ce))) (q (q (w 0x1b72482c1d511e7 0x24a628f852917fe 0x20b2496cad30061 0x37744f049318286) (w 0x24e606d869b0d32 0x24fe3298b290ce9 0xe4411870b0f59 0x20bc1f187ac928b)) (q (w 0x2ec7244945928a 0x16c386494f97fa 0x1840428a030132 0x26650d8c9e80c3) (w 0x15ec39487730cb1 0x158c21b457b88fe 0x1c360798c96886f 0x1cf207ac0f50061))))) (q (q (q (q (w 0x225c018473d8936 0x2d4c36e832d06a2 0x208c0e385430c76 0x63c33e43518072) (w 0x14b42928db3083e 0x2d4c09e83e90a3e 0x1eb441a88270f9a 0x1514218467d88b2)) (q (w 0x208c2b984950cfa 0xb44018467d8072 0x23dc01c882485a3 0x194c59286748ee7) (w 0x23de71383908ceb 0x14aa4a8c0051149 0x954549452b8dda 0x694069877a92ab))) (q (q (w 0x224e24e889292af 0x4d24aec60b1629 0x77c018496593da 0xbb6176803083bf) (w 0xc2178c2f10061 0xbd401842f385e6 0x3e616c80f885eb 0xc2075c0eb0061)) (q (w 0x3dc01840ef81de 0x7960f2803081ef 0xc2166c2cd0061 0x79c01842cf859e) (w 0x7ae0f5803083cf 0xc21aec35d0061 0x25a4018435b86b6 0x25c64e1803092d3)))) (q (q (q (w 0xb5a4bcc9a10061 0x25f401842d785b2 0x2606543803092fb 0xc24c1ca710061) (w 0x2cfc01849879562 0x264e5a280309323 0xc24cfcc110061 0x29ac018496192c2)) (q (w 0x23f647e80309343 0xc2492c9250061 0x2c1c018407f80fe 0xc4e1898030934b) (w 0xc2404c8090061 0xb6403e49ab9672 0x26d669f803080fb 0xc24dcca8b0061))) (q (q (w 0x22f401848b39166 0x26ee16c8d78917b 0xc24dec2d91afd 0x367c01849c39b36) (w 0x251e4a38030938b 0xc24e5c2d91a79 0xc8c01849cd9b1a 0x277e6d280308647)) (q (w 0xc20bac1750061 0x2c54018475f8ebe 0x2486490803093db 0xc2501ce390061) (w 0xfdc018490b9216 0x2816564803087ef 0xc3a4fdc2d913f5 0x23fc018430f85b2)))))) (q (q (q (q (q (w 0x283616c8e2491ff 0xc21a6c34d0061 0xb641f742b18562 0x129616c84a487df) (w 0xc2507cacf0061 0xb6432343418682 0x284e16c8a1e8c8f 0xc2447c88f0061)) (q (w 0xb6447249239246 0x98e131803091cb 0xc250eca810061 0x7b4018426584ca) (w 0x109616c842483db 0xc2107c20f0061 0xb6422940418082 0x1396272803088a7))) (q (q (w 0xc205ac0b50061 0x1e7c01847af8f5e 0x211e42380308f3f 0x2f0a159c2b30061) (w 0xdc40184a1f85b2 0x1ba6374803086e3 0xc2421c2d91085 0xb6442447e58fca)) (q (w 0xc64ae803085b3 0x254c5898e6b0319 0x205a424c1a506de 0x27824aec3cf12be) (w 0x22724afc4c70d3a 0x35428b49e19732 0x3540d745178322 0xf043a58dd8835f)))) (q (q (q (w 0xbc44088b1078a 0x94426284ad0992 0x187c07089b701fe 0x151431187f508b2) (w 0xe444e84dd0a3e 0x4241e58de48c3f 0x1b9434988db0c02 0xf2e37386530ca2)) (q (w 0x26de377845f0749 0x187c37788070749 0xd5c07f87f4874b 0x187c4db83a5065a) (w 0xe426e889d100e 0xf5c28b87f4874b 0x227401c83a50372 0x145e06a8d80874b))) (q (q (w 0x32b2106c0710419 0x6e43cc87db021a 0x187e01c885b0376 0x1bc430f85c30755) (w 0x20b43dd88b50572 0x13e425a88f28b87 0x23ce37880808c3f 0xbca4dbc45f05dd)) (q (w 0x1b3422686ad1a06 0x117c376891914ca 0x30a463a8ac0889b 0x1ab442746cd8d9e) (w 0x222c5b846cf8582 0x12d427c8ac1011e 0x28d63858852909f 0x28d46738c290eed))))) (q (q (q (q (w 0x1adc27c84b518d2 0x6dc5068c1e946b 0xc440488a290b1e 0x1a403882d50f22) (w 0x39d4228840f0772 0x2b041df83d51792 0x81c23b88730c0a 0x285c42983e1104a)) (q (w 0x1fdc081810d09e6 0x1e842b88b110d6e 0x2f621eac4b509f2 0x6dc04380911812) (w 0x327c42987d3129a 0x7e43c8849d0e16 0x13e43d085711622 0x21ea043c3d5096a))) (q (q (w 0x181430388730a92 0x21e04388248123 0x1f4c08180c31b01 0x1e7c07a8a1709a6) (w 0x15c4588853d010e 0x21e25a84f90f42 0xf5629e85331621 0x31a41ea8a350f3d)) (q (w 0x12d427c87a1010e 0xc945f840878d6e 0x13ac0788311070a 0x1fdc2d68a77108a) (w 0x27d4429860d0d6e 0x94c15d85be81e3 0x181436342538c1a 0x286c3b589ad1466)))) (q (q (q (w 0x10d4434813512ba 0x36c2b985711622 0x3c4439808710da 0x2c4412989e30cce) (w 0x21c43685730ae2 0x15cc2b88b110a86 0x15cc2b8829281e3 0xdf4158885284a7)) (q (w 0xa8c507429386c6 0x94c3fb86eb0b7e 0x15c4588860d01e2 0x305c6a640f18ae6) (w 0x26b451985b9095a 0x21cc49c887310d2 0x7a44c2425381b6 0x94c2d6860b0cc6))) (q (q (w 0xdf4149885313ea 0x2c5c3fb836306fe 0x2c44078887b1c06 0x21b42a885730ae2) (w 0x26b44eb4253810e 0xa4e4348d0f10e6 0x19441498aed10a5 0x1a4c35f86490ca6)) (q (w 0x2c5c12986e50dce 0x21b4078887b1c06 0x3c64128551010e 0x30ec42a80370cc5) (w 0x81c2d6860b1a1e 0x14543ac852e806f 0x21a40818d210a2e 0xc4433489c884a7))))))))) (q (q (q (q (q (q (q (q (w 0x18ac3678253060a 0x12bc2568b2d0a3e 0x28cc26485b90d2a 0x181c35b80db1272) (w 0x24b2129c9ad10e6 0x2f640f2821f04b6 0xac44e281230f92 0x30743c88253059a)) (q (w 0x20941038037135a 0x181c07885790fee 0xde43d808710da 0x2f644c389471259) (w 0xb343fb82070562 0xeea149c011104a 0x185c35784bd063a 0xa4c3e489c509ee))) (q (q (w 0x1044d68c1d0f22 0x181c07886b70fee 0xfcc43d808710da 0x235c1294293806e) (w 0xfcc149882513ea 0x21b42bc85d5006e 0x21ec17b80f1010e 0xd4c2888176806f)) (q (w 0x5ec17d40f18476 0xae40bf417982f2 0xcf439d877082f7 0xcd410c417f8c62) (w 0xcfa117c22f1aea 0xdbc1c7818b0d96 0x9dc13d898a8477 0x2c0431a811a84a7)))) (q (q (q (w 0x9ee29f84b284ef 0x43e087810d10b5 0x21aa13bc53904ed 0x25f2149c4b9096e) (w 0xa5a158c6d10d0e 0x2ff4724894f083a 0x134c05884888623 0x222c13c85711866)) (q (w 0x253c18886b703aa 0x12d43f58bfd180e 0x63c23a427989f2 0x2c7c188c13512f6) (w 0x3dc0798772864b 0x494091876309b2 0x15cc14b87051046 0xd4e08184f90aa2))) (q (q (w 0x1f344798a991049 0xc44250835903aa 0x2a7a1acc4f912f6 0xe1627c84b50186) (w 0xd4c3d6810306b2 0x14cc2b8832486a7 0x13e425a810306a6 0x43418843258f5a)) (q (w 0x208c29f84d30186 0x13e425a84f10d76 0x1cca188c3250f5a 0x4d4594824d020a) (w 0x2094474868314ea 0x1c44f3806b0996 0x2c5c33387f1081e 0xf8408f8bee86a7))))) (q (q (q (q (w 0x20c45e483bf06a6 0x30c4828c3309a2 0x15cc2b881d5124e 0x12d419283110aa2) (w 0xc463d6827909f2 0x40c0798c9f0f99 0x28bc607899f0ec6 0xda192c6bb068e)) (q (w 0x1c343e688fb0072 0x1e3441983f91356 0x2bb4411832507c2 0x1eb413c84f90fd6) (w 0x208a192c3111072 0x40c0868a0b0d76 0x63c61788e8868f 0xc942a88347026a))) (q (q (w 0x75406187ad09f2 0x75627c84b5153e 0xc5c0c783470269 0x14fc1df8c1d0f16) (w 0x15cc49380c31582 0x9e4188883903aa 0x75649884f90f5a 0x9e60ea83e3105d)) (q (w 0x2c5a188c04d0e05 0x6d404143178ac6 0x2092041c54b06ae 0x1e2c0418325886e) (w 0x135c72483bf16d2 0x209c41a80f30742 0x152c0ea882f096a 0x3ce0a1882d0f5a)))) (q (q (q (w 0xd1e4138835086d 0xd660ea8353905e 0x52a1d0c2790f59 0x208c38683630416) (w 0x13542b185c90dca 0x2d0c5e486ad0d7a 0xaa401d8c951232 0x20941ab83a11072)) (q (w 0x152c3d680f306b2 0x20b40ea882f0fd6 0x24bc50d40f38286 0x147c3a683710b32) (w 0x28942b088231072 0x209c41a84d51806 0x39240d3855719e2 0x20bc07987cd1062))) (q (q (w 0x324c123414b83aa 0x2aac2c381eb08fa 0x1aa4356851f140a 0xa9c53287091232) (w 0x1fac41c82a90c6a 0x117c1c381d5105e 0x33c42ab867e83d7 0x4ec09a820b80de)) (q (w 0x52c13c81eb01a6 0x1f340d38827106a 0xc940ea882f01e6 0x7544178827106a) (w 0xcb447140f38f5a 0x1fc3d686d91046 0x3cc41586ef0072 0x192c24586708297)))))) (q (q (q (q (q (w 0x269c3e641d58bf6 0x18ac36d845f06ae 0x1a540a5882f03aa 0x3cc4158a270d7a) (w 0xb8412a867283ab 0xe320f5c3350532 0x9e614c867304ae 0x7560ea8df11049)) (q (w 0x3122192c18f1135 0x1eb41a3882f1cbe 0x386a1a3c1d51072 0x20ac5f883510cfa) (w 0x14721acc6f101e6 0x16845a9818f0376 0x20ac2b984950862 0x1eb437880f30262))) (q (q (w 0x2ff41ac81308743 0x3cc0ea88390baa 0x1f32098c347104a 0xaa464a8929138e) (w 0x20ac41288390c6a 0xd1c098882f01e6 0x18fc14b413183aa 0xe2428a813a83ab)) (q (w 0x1afc34f86e5058e 0x1312163c0db095a 0xb1c48e852f182e 0xcdc06d872700c6) (w 0x2d6c19a84610eba 0xb1e1b98b5080c7 0x10541e084871799 0xcd4230874500c6)))) (q (q (q (w 0x29d41638b5b00e6 0x20d40208039104a 0x20ac3d685b1104e 0x18e2bc883301e6) (w 0x208a1a3c6bd0295 0x301c3d6806315da 0x20ba031c1311072 0x20d40318389856a)) (q (w 0x1eb4079882b104e 0xf5637585a080c7 0xf342298285141d 0x18242a986eb0b7e) (w 0x10c1ed83890b5a 0x20d431a861501be 0x3cc41588270fd6 0x4c441980630f5a))) (q (q (w 0x4c6125897e80c7 0x2092142c56300c5 0x1b0c160814b12da 0x16b431f8297039a) (w 0x7d441788230d6e 0x91c4cd82968713 0x16b43f586410c7e 0xe2410e83cd8d6e)) (q (w 0x179c1f985e9050a 0x27210ec6b70b5a 0x102c207848f00d2 0x9fc1448839180e) (w 0x17a468a821300ce 0x257a033c5e707c2 0x19c02087ad01b6 0x24ac0e980431c9a))))) (q (q (q (q (w 0x8742e585cd077e 0x1adc2d680f31056 0x19e4fd8c488087 0x8c3928cd10fdd) (w 0x11742438865118a 0x18fc3388673143e 0x16c441388350c56 0x3cc41580db0a12)) (q (w 0xefc0e9895e813b 0x84e06d85cb0b9a 0x121c01180990e99 0x2743388a1f08ba) (w 0x1424109862b0c7e 0x20ac413883501b6 0x20e460387ad01e6 0x20bc2d6806300ce))) (q (q (w 0x19e0218649050a 0x146c41c8c0704f1 0x1af4088896d17e2 0x39444f986330d2e) (w 0x208c40185ad106a 0x1b0c33081d48133 0x1bbc0a588ff0dba 0x1eb404c882508be)) (q (w 0x1adc2d687eb0ebe 0x10c3248285105e 0x2562021c0670082 0xf32033c4ef0bc6) (w 0x1c4c1fe86ff04d6 0x37bc1968335065e 0xb04356802305c6 0x178c068830d0ec6)))) (q (q (q (w 0x16c441a83f907e6 0x1d2204cc0410d6e 0xd8c1e083650ade 0x12a418584c7098a) (w 0x19c04c84f70d66 0x15e435b8827106a 0x15443d680db0a12 0x20ac02180630082)) (q (w 0x23a409a406781e6 0x1eb406d80670206 0x209402080f31056 0x19e2b1882e8083) (w 0x19a020c0630082 0x10603180410072 0x1bbc0e681d50db9 0x7d42f883f308be))) (q (q (w 0xbec17f86490582 0xdf441788f91962 0x1adc2d680630ac6 0x19e08180411046) (w 0x19c412805d0f59 0x182441c8827106a 0x19e02088230086 0x12c0d289210f99)) (q (w 0x20944118827106a 0xfcc13287630f5a 0x7d40e685f107f2 0xbec17f86490582) (w 0x1adc2d686330316 0x208c02186091072 0x12e02088251ca2 0x2660d288951091))))))) (q (q (q (q (q (q (w 0x104411810d0f59 0x2c64394404b8096 0x13c0fe871b038a 0x380204ec2f905f6) (w 0x30c41782f30dde 0x3cc41585090aaa 0x1eb2088c45f00c6 0x30c2638afd027a)) (q (w 0x1b8c2338111136e 0xb0434b869d0596 0x20ac0218063106a 0x12c020882301e6) (w 0x2ef46b383e88223 0xa5a0e2c48b0abe 0x1b743f4863f07e6 0x71441786ef0296))) (q (q (w 0x20d40e689b70186 0x16b42ea8063104e 0x117c30488390d6e 0xbec02781f50096) (w 0x104411811105f2 0x3cc41580430be6 0x1fc27f84f08223 0x3cc08886ad0d66)) (q (w 0x19c35b80630aa2 0x10d404e40678096 0x2ab41f98467052e 0xd1c36187e90dc6) (w 0x7d42b1882f0296 0x20d403382c31316 0x175403185b1104e 0x20ac02186091072)))) (q (q (q (w 0x12c020882301e6 0x106020882306fa 0x290a021c74313fd 0x29d4025c8250dde) (w 0x11f4247878b0f5a 0x192c12b824f1206 0x9425786f880cf 0x132426184130816)) (q (w 0x13d439a83c1090e 0x20d403387270e5a 0x20ac2fe8551104e 0x1d6c025406781e6) (w 0x121c247891d0f16 0x20d4033867108fa 0x192c2fe8551104e 0x18c2b18569105e))) (q (q (w 0x15bc02088330b62 0x192c5bf404b80c6 0x18a2033c3791066 0x2763258675177a) (w 0x36dc37183471049 0x17f441384870f52 0x20bc11588330c96 0xdfc2b785690ac6)) (q (w 0x18c02080670096 0x19c025809d0b62 0x10602088330bfa 0x12e1e084850815) (w 0x221a023c047071d 0x18e07085590d3a 0x13b42cd840d0115 0x29d43d640678d56))))) (q (q (q (q (w 0x31241ac832d104a 0x10441c8285105e 0x15a42b7841e8083 0x2c9413686288117) (w 0x3cc02080448223 0x4ec02483e88083 0x1eb45a981a5026a 0x1eb40d78822808b)) (q (w 0x3cc41588350072 0x20ac41a80448297 0x11640a5882501e6 0x147c2a18535052e) (w 0x13da022c7cd0082 0x52e35d84bd0246 0x77425683c108d5 0x1fbc26284c9005e))) (q (q (w 0x13c47c41af81b6 0x151402241c59316 0x1b7c1f440418082 0x20d415a87ac808b) (w 0x20ac020882f104e 0x2704179404181e6 0x1a544ea89f083ab 0x192c582421d8c96)) (q (w 0xe4c13784aa8457 0x353a127c1b3194e 0x42446d833f05be 0x23a41ba889b008e) (w 0x2d6c1c38827106a 0x180c079882b058e 0x9960a780411062 0x20ac06180db02e9)))) (q (q (q (w 0x353a0bac04101e6 0x1a6449c81db0056 0x99213fc5b90b82 0x20c44288b890a06) (w 0xa16079882b0082 0x3534144c2950d05 0x36dc69c827e85f7 0x162a17dc60305f6)) (q (w 0x169c14685e707c2 0x10a13fc5b904fe 0x18b433480438e52 0x192441986b704fe) (w 0x1b04213836911da 0x136c413883505f6 0x20c430180f31056 0x122c432427f8082))) (q (q (w 0x18bc14c81490cee 0xe2c13242fb8c06 0x53c14282fb04fe 0x180c333861710a2) (w 0x3cc41580411062 0x9963d68835104e 0x30c0e9834f05e9 0x9fc06d87ac84ff)) (q (w 0x16e42e086991a9e 0x180c079882b10a2 0x99441280411062 0x353c38e87ac84ff) (w 0x35f4349869908c6 0x214426d88270b7a 0x3cc41580411062 0xbee14687ac850b)))))) (q (q (q (q (q (w 0xa142d9802717c2 0x2b5c205804d128a 0x18ac241882f0916 0x209c132882504fe) (w 0x180c079882b10a2 0x2572132c0411062 0x13437a427f81c6 0x40402587130826)) (q (w 0xac2578b2b03b6 0x17ac4d982570097 0xa1657b8995140e 0x2cac38c8d1f0b81) (w 0x1b6a17fc5270bde 0xd1e35e869314d2 0x23aa1a7c25711bd 0x118c39282ff0ece))) (q (q (w 0x2bdc28f8527068e 0x132217fc34f065a 0x17aa142c2ff050a 0x1a4c23142ff9a2e) (w 0xd662e085bd1656 0x1a642318b2b0b71 0xd6416f84c70d2a 0xd3c14282ff0a4e)) (q (w 0x15ec4ff428595ee 0xc042dc87430d26 0xd662938b2b0e52 0xf9c31886df0ed5) (w 0x11fc349840b0b72 0xd96293835908c6 0x265450389671655 0x2b7441481d706ca)))) (q (q (q (w 0x2bdc26d8827106a 0x3cc41580411062 0x132402589b286cb 0x12e57b8995140e) (w 0x147c1ac834708c5 0x10a1accaf70096 0x149c021c4630af6 0xc042dc81490d26)) (q (w 0x9541ac414995ee 0x2d2c349804286b3 0xd642de8d7d0bd6 0xa141b2835d0292) (w 0x209c41a8e4915ee 0x104418885109b6 0x10e079882b04ca 0x110c17f8d490f59))) (q (q (w 0x20c407988511056 0x1c6a742ff8082 0x1344ff86990e8e 0x102c20983010b72) (w 0x20ac41382ff0202 0x20c4079885109b6 0x268217fc4150082 0x104375854506ba)) (q (w 0x10c41782651072 0x10472442ff85fe 0x355a17fc2ff06b3 0x8cc064c0d90192) (w 0x124a06cc8f51c7a 0x11ec263812f095a 0x1a046be82330192 0x9c24b40c98b52))))) (q (q (q (q (w 0x3240ba84c7026e 0x20d406c878b036e 0x10c4178265104e 0x35f412a85a905fe) (w 0x2144083882b06b2 0x326020883101e6 0x36c13f8497098d 0x20ac41388350192)) (q (w 0x16a417f80f310a2 0x3261ac80411062 0x131c06cc4ad1655 0x1a7c2838b2a825f) (w 0x4bc16e80d90986 0x3243d640d984aa 0x9c1f8858a8193 0x1c643a18be10002))) (q (q (w 0x32bc256841f0e52 0x116c2c5412f8d32 0xbec0ed41758826 0x9540978175004e) (w 0x20d434c8caf0b72 0x214426d882b104e 0xbfc020883101e6 0x22f2064c3590192)) (q (w 0x20bc132883903a6 0x3246a780c30086 0x3cc41580411062 0x1bac1ae86dc825f) (w 0x4bc2e0862b02eb 0x20ac06484c30a3e 0x10441880f310a2 0x10c41782651072)))) (q (q (q (w 0xa3c3d640c986b2 0x20ac06486eb0a8a 0x10441880f310a2 0x10c41782651072) (w 0xd4441540c986b2 0x99441c86f101e6 0x10c41780c9104a 0x48423e88f0825f)) (q (w 0xe8414b85710136 0x10441880f310a2 0xd6413288390de2 0x20bc06488250f5a) (w 0x20bc2a2812f0086 0x3cc41581470086 0x1fc40b8d5e8087 0x14b434e84af0d8e))) (q (q (w 0x4f46a785350d86 0x19f4411829715aa 0xe41a887ad16a6 0x199c0a1882d104e) (w 0x10c3e6835910a2 0x3cc41580411062 0x32606a872e8137 0x2094090c64f0f5a)) (q (w 0x209c42883590136 0x3cc41580411062 0x12a04dc0430f9a 0x17ac611825501c2) (w 0x14a442883590292 0x209c41a809b105e 0x10441880f31056 0x199c0a180430f9a)))))))) (q (q (q (q (q (q (w 0x12c33382a88097 0xd4c375804a8137 0x2144090404b8136 0x20ac0208831104e) (w 0x301c02187cd01e6 0xe2c60b404b8096 0xe41e388228137 0x2774263882f0d3a)) (q (w 0x3cc41587ad16a6 0x10c3e6804b104a 0x3cc020883110a2 0xfa422c86248083) (w 0x10e28f85430a6a 0x9ca025c5431279 0x245c4ed82e30322 0xe92079c2c3021a))) (q (q (w 0x4d2090c4bf048a 0xbdc087812f831e 0x5261508040828f 0x15cc0dbc10f0269) (w 0x14fc237818f05ee 0x284c27741db8dde 0x11b40a38c290467 0x11bc0dc81db0b36)) (q (w 0x51e06186ef0a7e 0x4bc0edc0051319 0x51c26984b5021e 0x14fc17b846f0372) (w 0x76c09a412f8dde 0xbdc0c781b9021e 0x3ca0a3c12f09f2 0x13e41c380051162)))) (q (q (q (w 0xd8c47c4265825e 0x18d405e810f04ba 0x5dc46e803d07ba 0x172462a835704ce) (w 0x51c13280c303b6 0x108417b812f09f2 0x8ca087c6ef0a7e 0x15042cd84d308da)) (q (w 0x15cc61484b509f2 0x14fc08780050f76 0x2e641d2410f8dde 0x1c4424189bc825f) (w 0x9fc18080e90c56 0x2472074c2c30b52 0x41f485250a5a 0xcec37f871303ba))) (q (q (w 0x26f407f89170666 0x1f0c17b80030f4e 0x1f1c23e8b1a8003 0x120c25d85a10c56) (w 0x1efc00085450372 0xb0c377828701d2 0xf5c2b987c308b2 0x3a608787b90082)) (q (w 0x38b417c837f0001 0x179c2f6866103ea 0xb0c3df85ad0c16 0x3fa000c7ab08b2) (w 0xf143d389bd0472 0x16e40618596828f 0xd5c6d9862b101a 0x51c2a281b90906))))) (q (q (q (q (w 0xfcc00085b1078a 0x10407487c10d6e 0xf5c2b987b90dde 0x2ec3e34001821e) (w 0x17fc30387bf0f82 0x43c1eb80010c0a 0x196c54440018e16 0x17cc4868b6d0c86)) (q (w 0x2db432185be81d3 0x256c16b81cc821f 0x74c3a7861883b7 0x189431f89850906) (w 0x326c2d686b703b6 0x17cc00082f716da 0x203c16c803a8467 0x16fc3028b0b0a6a))) (q (q (w 0x42f980410572 0x10415c85bf0bca 0x35b211cc2330be6 0x16fc11c890d08f2) (w 0x17cc00082330572 0x1792119c0410bfe 0x1f043df87c702f6 0x18142ff82330dde)) (q (w 0x4be09780410c0e 0x1441b87411169 0x12940878ba082f7 0x5ec56084f90172) (w 0x18143038041025e 0x43e2f980010dde 0x2a8400e8019024d 0x184c2f0865d0266)))) (q (q (q (w 0x16941ce85bf0d1a 0x1bbc31d86dd0936 0x26f43dc412f8a86 0xcb444b813399de) (w 0x150c31d81c70dba 0x1c2c3dc417b8dde 0x3cc15288c2838f 0xcb406d83871892)) (q (w 0x3ca119c10f11c6 0x41c38233047e 0x31640a340f381b6 0x14d43618bf30f7e) (w 0x437780f31932 0x3ce0bd81c7021e 0x111c1ab801f01f1 0x13e43668119153e))) (q (q (w 0x5ee3778c29096a 0x1e4346828b1395 0x4bc73a8bc9048e 0xe74212864702be) (w 0x1294265834506ae 0x1b340bd8a9f0172 0x2b0461484b509f2 0x14fc002852b0b86)) (q (w 0xbdc33380f3097e 0x225a079c0010dde 0x30c3128999065a 0x12d427c8a9f0172) (w 0x3cc00086ef1582 0x4bc38587ba825f 0x3fc3d3412f800a 0x353a07fc32d06ae)))))) (q (q (q (q (q (w 0x1a640dc880d0186 0x1efc1e281470b72 0x150c36e862b0c7e 0x1ee407f80f30dde) (w 0x2a9a087c10f025e 0x3fc08786250a6a 0x3cc00086ef0f72 0x1192000c70b025e)) (q (w 0x104191818f0376 0x10207fc0010f72 0x43407f410f8646 0x11c471740ff8f72) (w 0x1b3400285c2825f 0x3fc000845f0cce 0x140db87ba828f 0xc8c0c789df0186))) (q (q (w 0x1bbc000853f05ee 0xeda0bdc04101fe 0x13e44cc888f04be 0x2f40bd8ac11852) (w 0x249435086ab028e 0x117c37780ff0a7e 0x1e8403340bd8002 0x19e35586a10ae6)) (q (w 0x166c2a8837d0dc9 0x249435e86250896 0x422f86ef0dba 0xee4093811e81ff) (w 0x97c00a801f0866 0x1aac03380ff0c76 0xbdc49286dd0d42 0x1bbc05c800108be)))) (q (q (q (w 0x42c4810e80cf 0x49c67940ff80ce 0x6c00a801f0866 0x73c0e582f2821f) (w 0x26da08fc42901f6 0x308c3df412785a2 0x13c43508a6513b6 0x12f409380c30162)) (q (w 0x147c05e800108be 0x3fc0878a49031e 0xbdc05c80670a86 0x115417740b18dde) (w 0x2c407d811f07ea 0x2f425f800108be 0x150c07f810f0a8a 0xbdc37780b900ce))) (q (q (w 0x1f3c10b83408163 0x18d4309846903ca 0xfcc159868f0d1a 0x3c0a084ef0ea6) (w 0x43c24a80b10026 0x422f82f701fe 0x19c2a186ef0172 0x2c61e287be801f)) (q (w 0x35408681f90f09 0x27b407440fb93b6 0x87426240e98be6 0x23f448587c10186) (w 0x1f1c3f287bf0062 0xc8c0c780e901f6 0x3c31280810082 0x19c28f85450a86))))) (q (q (w 0x12fc22f86ef0172 0x1702007c0bd0002 0x17cc4ed87bf078a 0x1e40e986fd044e) (w 0x24b4176891511fe 0x1ab4362862b069a 0x1b741fb80c31536 0x6ec2ca89df124a)) (w 0x1fcc191818f0372 0x12fc22f86ef070e 0x10400780bd0002 0xc0bd0242))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15101075511),(1,1491011),(2,1744983),(3,15089819494550180372486),(4,1777731),(5,1062977070776754213),(6,33853833920188962826453008),(7,1013428677844148279),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(20,126458937974886),(27,594281042625068489440999505945),(28,15101075639),(29,1085488469428781218),(32,168),(33,72543851207064717250166790),(34,982956431121395484359301439494),(35,35738289020960),(37,1153054010859167932),(44,9076843046387410083975),(46,4169441578507106181145),(47,532369531816794499237045960839),(48,69520577224711166858862737),(49,77380144817350843459608605),(54,3911146628528099008537),(57,6980034645),(61,8188207151),(62,116558702747701),(63,1126023616666279988),(65,959372834039275653),(67,69823768085969034895949849),(69,1837526928459399234),(70,633893310235221335506758541396),(71,9076770979996205965462),(72,69823509822540955417124928),(74,5704802357),(75,9445863501752281194665),(76,262463238002848703166340546566),(77,508963938068193348),(78,508963939410378799),(87,15502860341),(88,125350030385176),(90,968391031027638324),(92,1153045214363582679),(93,1085494519158989007),(95,262468980880201815603684622340),(96,968374535534575763),(100,2109620688359892092184251242618905),(102,6510256157),(104,118209782268051),(108,18611402966297560504365240302701027365),(111,1085497268072390852),(114,15717068780757343856017412),(115,25388475337673277540712452),(117,86321663205428),(118,1080981019094589574),(119,117107988783156),(120,58337054090517623159799948),(121,1085491218206875701),(122,1013428127953821748),(123,117107988668468),(124,702643465285042229),(126,8892375605649576943782),(128,468429892288651341),(131,59380540940356),(132,34155991781795849612804132),(136,495453140528013359),(137,123708011462813),(140,9445746396066402181280),(141,71335183677961896652873934),(142,6308716599),(148,117657878831238),(150,262472608247997001149398294557),(151,9076843046387410673871),(152,270246217769164845),(153,116558701961237),(158,30238247649287),(161,1376343),(162,1126035161202991267),(164,12953460911),(165,999917328065290387),(168,8523220012051395698710),(170,418865005472260125),(174,1126029663510569148),(175,8412728726289265606860),(176,4990022472863264538348699038982152),(177,262470492037476332790977060868),(181,8154415732221310812292),(184,74357203020540446961614998),(186,8892393616749886677044),(188,30239925477403),(191,277331514832703043341415448604),(193,52231030382612),(194,74357793388417197140197542),(195,53332018831392),(196,62128917176382),(197,35737819324438),(198,292768064666312729),(209,7932987261437885997188),(212,131948576833633),(215,2150183033803364289939448478924825),(224,972895731307487380),(225,224307217989731),(226,34088551882759),(228,56631627399206),(230,1108009767845683378),(232,77378188899537875133767748),(234,56826081301418733940015156),(237,74357276848051338073260085),(238,1315106069726666756),(239,95119098552372),(242,92919806599220),(243,125905424130100),(245,34156213156219589218418733),(246,959348643239198744),(247,6912925761),(248,1085469776657268881),(249,567044850418962585529831628948),(252,1677901841),(253,47830903496724),(254,1324114368627269638),(261,262472607214740621898434142217),(262,29139004497937),(263,1031441424602669108),(264,1085494519159038164),(265,71335183677961887726084121),(266,1035923583082487942),(268,32040297616812779986280454),(269,279805884492008677734298812444),(276,17593863946245),(277,62129319977015),(278,60480052568102),(279,1182078347344515516690720959719303668396343302),(282,32038895677780574146494492),(285,262462935402418393885016555542),(288,105007723020320),(289,1031448572636569773),(290,712789),(291,102266259734690),(295,17614319707700421430422651631527165958),(297,61026586763311),(300,80273342496881),(301,105016045478050),(303,74357239914028594649202823),(305,8449478085502699847732),(314,30239925592079),(315,72846340952477434006585548),(316,4169459613796336648237),(317,121510397911136),(318,4058562949632722518030),(319,55531041890309),(320,9076843046387409870887),(321,126458132963433),(322,2271892350333113577279516293218365),(324,62126769430553),(326,10810246937489835237385),(327,633891794871571182980719616025),(329,117112150016204),(334,436895896656093206),(339,1085493417231130786),(344,4888645092304447207052646332776500),(346,477434892520013849),(351,119687567288482864447094813),(355,62128715735087),(358,12282388532),(359,12550823988),(361,9224435003476501872797),(365,7181353014),(373,103908144218140),(374,103366039732276),(375,103366039601204),(376,97867541938228),(377,846774597487591476),(378,103365100077108),(384,486445941273698389),(386,4990022472861050969603798968434708),(387,104465886920854),(391,42540285882631458979341938120161673269),(392,15089756444153048276996),(393,1031424931324395572),(395,794683),(396,18777495616067495112125664433872830493),(398,8560329705974398378119),(399,1130522268155428926),(402,10805059644),(403,972894631594926228),(404,1040449723704950919),(405,508963939410231334),(415,32038784983802034472189980),(417,58337681351883070110957725),(419,8117414136789093621828),(420,8265105201110352314453),(421,824215913326452823),(423,468429891147636781),(426,3800484196624749502471),(429,12684992564),(430,12684861492),(432,80273342496855),(435,262463238002884740209696759812),(437,292764215503224854),(440,1085488469428854836),(443,32989308706842),(450,123709488275477),(453,57180980633668),(463,1819512527936544812),(466,1013427578131193942),(467,74357461319966529617059902),(470,80273342496835),(473,2150098845719558013830939430526982),(475,887298196832829572),(476,896305396087570564),(477,950348591616016516),(478,124804368744580),(483,3691397145),(484,2231327526893721222966991303065644),(485,18777495625972224795035747974415597621),(488,97926828761958441661038596),(490,8892344075504718577824),(491,14363033624),(493,116561924366468),(494,125358017388676),(495,125358554259588),(497,7584096281),(501,119687567288492760051744797),(503,56080931921944),(509,117661570228358),(513,7932834068123330224148),(523,89615902122005),(524,508963939410296894),(525,1085491220153868433),(527,15053020595190753755202),(529,923326993851793540),(530,85771907293237),(531,7382507579),(532,932334193106534532),(534,103914653884478),(535,986377388634980484),(539,58280626372673),(540,262471399174598938578800623644),(544,414377898989232148),(546,508962289404715020),(548,968374537145360519),(550,8892362084403857621044),(555,15436791910),(559,12953559092),(561,549496335654051908),(569,7637744768020833730696),(577,129757473153181),(580,609133602681357510002217107588),(584,968374536339439667),(591,9445818460806594298001),(595,1753251),(597,2150185501824687082370019671310342),(600,74355690162263947768733721),(601,15034138720),(613,8892344074404938391697),(618,6510010393),(622,117661972742198),(623,117660629925952),(624,67128163885980343808785914185186852868),(625,9445602261083559796881),(626,968374536339898420),(627,14905478176593689354272),(628,2292184664061653044444680373518352),(631,999917878962077846),(646,17613609744134922034277388468646780950),(647,15369535651),(649,62129319977047),(650,1787965337627672585),(651,46731190542358),(652,6979870728),(653,40878629223165041525598741597971079174),(656,121510330744928),(661,132505916678317),(664,262471399174598936929398964252),(667,126454307037212),(669,129757070459037),(681,1044961022799651021),(683,53332421115933),(684,382841706011574301),(686,117660629762112),(688,6510207008),(690,77380144848943670346965168),(691,125354795409436),(693,1008892084881104917),(699,4362469405),(710,15033172055),(713,75868987556423628141985954),(716,436878302859436054),(718,125358687723606),(719,16107880560),(721,12953346100),(725,963886874127507481),(727,15436906723),(731,7584145495),(735,1085495068646285488),(737,1013427576855461974),(738,72846488508415075014803616),(739,382841706011369489),(740,77379369982103185106641044),(751,495453140528062471),(757,468429892758446116),(759,123314344747336099095494722),(778,132506655170724),(780,131951865176092),(781,144296839433610434885571216589253932892164),(783,69219305198682468769243342),(785,1013431426556215382),(787,468429893093924934),(788,554003234286264358),(792,1639371844329504812),(793,60477502054422),(796,1085493419445690537),(802,15301640279),(806,62129319985231),(807,382843356084346909),(811,56628540227631),(812,13503566162689428013134),(818,131407076245678),(821,125358688600164),(823,4021795576570601553969),(828,1126032414034591932),(829,3837386693622905561120),(832,468430992672677956),(833,4362469401),(834,262463237633904823839481896966),(850,74356059173768746019111074),(851,117661972824128),(869,33539064520726),(870,1085491219684565180),(874,990910679572848773),(884,1085494519158644788),(891,3691298841),(893,1787965337157812228),(895,1751958533056086060),(896,1823994134176776196),(897,1842008532686258180),(898,6308683798),(899,35738289045533),(901,3691421721),(903,887268507200036900),(906,3252517),(908,3350821),(912,3350823),(913,1769972931565568044),(915,1783483730447679532),(917,1819512527466643500),(918,1842030525603495980),(923,454899300049461268),(925,3350845),(926,1085491220154351821),(927,3318085),(928,1085493419378909353),(930,3318087),(932,262472305979671133941301526556),(933,14942340130748496445506),(934,14610298737421724516418),(936,62129320009798),(938,594281042293027106009832898692),(939,2150173129678587115110931150110740),(944,80273342496875),(946,1026900988382969956),(948,954843394345042004),(950,2990429),(951,262470492037476332790977019913),(954,1112515566226948150),(955,864771401797632064),(957,292763115857379348),(958,53332622827552),(959,963850593599782998),(960,819735405523927094),(963,59380540940324),(964,657604719426961424),(966,508963939410493510),(970,1040435979809554582),(977,16107044951),(983,9445818439363231744052),(987,80273342496792),(994,4169432579004164341805),(996,1080982120351064196),(997,89620667441185),(999,103363288014900),(1003,1035908187637710950),(1014,436900846605934617),(1017,10939269172),(1018,117661972529180),(1020,12684107808),(1021,1008886589873487968),(1022,77380144799408472895103136),(1023,77380144655275139454468148),(1024,131948375498819),(1025,7382458423),(1026,140752723869884),(1028,140751783829556),(1029,59927746158624),(1031,15302156393),(1032,30238717452295),(1033,8560329707622524969126),(1034,8523251546599468048471),(1036,54430188101657),(1037,995401077208121372),(1038,126458200227942),(1039,959372835784204340),(1040,77380476912842898412945460),(1051,15302574180),(1053,2150158270771006118239077379776518),(1054,382841706414252057),(1055,2292174757820923607862940237471776),(1056,2150098844208105591415719610859524),(1057,68915486819322633300394037),(1059,959370085729984564),(1061,3210026233039757189140),(1062,56823350899569048402034740),(1063,9076829532289255514262),(1067,47833118335026),(1084,14295474228),(1087,8560329705973257527465),(1089,1153058958661558460),(1096,33539064520742),(1097,8302016734450324480084),(1098,122406174350330066272141318),(1099,32989040254996),(1101,4362567712),(1107,131948308258840),(1113,1126032413094551604),(1122,29140346839060),(1125,262474119515861905838128177158),(1128,9076838541687801946290),(1129,819713412807958553),(1130,35738154885149),(1132,8523368657784918827031),(1133,6308913214),(1136,382838957635182617),(1138,564565947767651412423493058613),(1139,30225580658762184805892100),(1142,67077793439806),(1143,292763116058705949),(1146,35735805804561),(1147,34155991754766555199963168),(1149,4362510365),(1152,2271904730338006202848682145497134),(1155,1085495068914892996),(1156,1062970470955860062),(1158,15436906601),(1159,51681207705638),(1160,67076518060087),(1161,1035953273654026336),(1163,30240126828564),(1164,1153054011127726268),(1165,140753327587507),(1166,262470492037476332793191841836),(1167,9224480048822248685746),(1168,10537295924),(1169,117110606028852),(1170,1153058958325850164),(1171,123709488275604),(1173,14228693133),(1174,103366039478324),(1177,62129320009773),(1178,62129319952446),(1179,972894631594533012),(1180,454917993894682649),(1181,8560320698774942154901),(1183,508963938806399023),(1184,131956697014296),(1185,53332153073696),(1188,125357547167876),(1189,855784546259771542),(1190,8523368657785120546951),(1192,7181361236),(1193,35737819283488),(1194,508963385963290661),(1195,292763115857354777),(1200,1153058958661099572),(1201,130299040931876),(1202,7084252339174329466900),(1204,100615851245620),(1205,35738154885168),(1206,35737819299878),(1207,9076816018191838306482),(1208,103366375276596),(1209,6752017294917106384983),(1210,4362469408),(1211,6510092336),(1212,100615851122740),(1214,103915527094324),(1215,32989040255012),(1216,1107986125392363572),(1217,124807187562548),(1218,1044961022799618212),(1220,468430989786751023),(1221,34088551882790),(1222,963856087936049173),(1223,103915527094429),(1224,106115154214964),(1225,106115154346036),(1227,9224412492627606724791),(1228,140751247286460),(1230,16845094974),(1233,35737819324454),(1234,959348643239321652),(1236,90713266470932),(1238,1026926273861558336),(1239,508960090381361177),(1240,7584096273),(1241,55531511914578),(1242,135802303840308),(1243,106114818670644),(1244,9261089778302876565556),(1245,1008859098793811989),(1247,1026920776303419446),(1249,671110015247155224),(1250,1040432130579152948),(1251,6510313501),(1254,1031427681043161140),(1255,1044961022798503973),(1256,508963939007643716),(1257,3984965149814155673662),(1259,18777455061154226417482990611476201518),(1260,75318694191124),(1261,30238717452308),(1264,117661971939383),(1266,6510215193),(1268,125357211328576),(1269,436900846605959197),(1271,6308741171),(1273,67077591801911),(1275,436900845532217353),(1276,32039153918684608174850087),(1278,77380144655278989489971345),(1279,98531291680774055686422596),(1280,8560320698775009263749),(1281,1085493419445657652),(1283,6510313551),(1284,9224480046622218576019),(1286,7084410015748688412725),(1287,9445818454207444041780),(1288,6510313504),(1289,702644564997996597),(1290,972895731307806868),(1292,8188051521),(1293,1787965337627713540),(1294,9076662876008936013876),(1296,819740899793092629),(1297,954848893044170884),(1298,6510313497),(1300,12886466733),(1301,14831853593),(1302,131951194325124),(1304,468429892288282644),(1305,8412580035474758303764),(1310,33551491928950896100589612),(1315,140754267111533),(1316,77380144799408473029337248),(1319,116561924366501),(1320,1035907085978312785),(1323,1085473625350619296),(1326,5839003673),(1329,15301681176),(1330,1153058959735431356),(1332,1067410293070250052),(1334,8560320698771720708229),(1335,869299743725289634),(1338,4362567705),(1343,1130533264211607716),(1350,495453140528439334),(1353,62129655570480),(1354,1107986124787925043),(1355,9261292469426790768844),(1356,292749920375586836),(1357,116558702747783),(1360,106115557081250),(1364,6912925721),(1366,67077793103919),(1370,125356540239926),(1371,125358553505876),(1372,63777589254200074196631684),(1373,77380144799411771899838671),(1376,123709488275652),(1377,1153051261274652829),(1378,12617801780),(1382,16040017982),(1386,454914145603788825),(1387,508963939007627272),(1390,382843355748802580),(1393,14647012062339038109700),(1394,6510305342),(1397,619042563604541682897061650580),(1398,6308683801),(1400,1130531065322324030),(1401,1153054011127783612),(1402,34088551653395),(1404,53332421550112),(1405,46731391868947),(1406,32039855016569794759639046),(1407,123709488275525),(1410,7382769719),(1417,3691388975),(1419,770107),(1422,34088551858201),(1424,54432000286740),(1425,35737819324441),(1426,8187682863),(1428,6308634671),(1429,33853944744784538091667500),(1430,62129185644621),(1431,9076622340864584368191),(1438,3837386691975785865248),(1440,486445941273698372),(1441,1153058957856088221),(1443,1157525167309062198),(1444,33853944758301934177763372),(1451,9445723876418863530172),(1452,876638),(1453,6308765755),(1454,6752183933051188600926),(1456,990910129817288852),(1458,8892393620597372223599),(1459,108312969494662),(1460,468427692124086289),(1462,16107995241),(1464,1031444175731146949),(1465,972895727079120967),(1468,131951059804241),(1469,35737349513248),(1471,7382483003),(1472,8892375605650314944687),(1473,981902380337037398),(1474,9445602263833748308143),(1475,2150168177918171692144604718940204),(1477,8707854090377985540253),(1480,819734300642713609),(1484,712759),(1489,14942340134597927993410),(1490,14610298741271156064322),(1492,121502545199136),(1494,9445602263833278390417),(1495,508942496182009901),(1499,77380144817425070427848873),(1502,508963937866604583),(1506,35737819299862),(1508,130307430326404),(1509,1040435979809603750),(1513,463906499438460975),(1518,83017490423861),(1520,88255422209552704338296836),(1522,62128917299292),(1523,53332622385169),(1524,436900846606229533),(1526,100616454529047),(1527,1126032413833306332),(1529,1153058959735431388),(1531,62128917299232),(1532,609136020532996765652402487430),(1533,74357830281905344559308966),(1536,7584096288),(1537,7584096285),(1540,118761551274131),(1542,66498779337626646268231814),(1543,9076770979996407218326),(1546,7382745135),(1548,819740900598399009),(1550,508963937061117969),(1552,138000991436894),(1553,55531511914516),(1556,123709488275589),(1557,35738154885145),(1570,7584096323),(1572,1085493419378966716),(1573,436884902009823261),(1574,77380144830941916288377008),(1578,1153051261274693789),(1581,77380144848951916751347888),(1583,1126029663510429853),(1586,752158319288533062),(1587,4501446951832146714645),(1588,9076798002144061571207),(1589,121506840191070),(1590,1085495068914892964),(1592,9445746396616225063007),(1596,292763116192899092),(1602,137454792704093),(1606,9076667379610442629270),(1610,1085497267333898397),(1612,119860593524760),(1613,16108011625),(1615,29139004497942),(1616,6510329873),(1617,1153051262214217885),(1621,140752253198397),(1623,468429893161099300),(1628,1130524467044843668),(1630,131953610006582),(1633,53332622811168),(1635,30830043577577798159613956),(1642,633898146602645627224366383278),(1643,2150158272886700134584118252052486),(1646,32038674285319895036256262),(1647,508967238012510256),(1649,9445602261079196704792),(1655,954848886466486293),(1656,53331481591837),(1659,53332622876701),(1661,74357498236005668642668679),(1663,2271793298505211346584496205070345),(1667,508967238012370989),(1669,6308732987),(1670,9076870068535266394151),(1672,83015275585556),(1677,851280389426561052),(1678,81915763957782),(1681,1639370194458222636),(1682,126456722956352),(1683,468429893160902701),(1684,140753327849533),(1691,436884902143983641),(1697,126457663250599),(1699,77380144817425069285744660),(1700,382843355748802585),(1702,279807395833728110513388732462),(1703,55531042127892),(1704,454910295635566617),(1709,3837377684776531107872),(1710,141303418191936),(1713,15435898904),(1714,1157525167309324342),(1716,418870503634346005),(1718,1035947774888738918),(1723,14905446628856040955950),(1726,468430992873914404),(1730,79169199546392),(1735,995408780232728640),(1737,382841706145816605),(1738,9445764411011915595933),(1744,508942495712141344),(1747,7121298999746992775313),(1750,3837386693624248025165),(1755,508966138500620335),(1756,7382482995),(1759,67074370428967),(1760,2292169807571370293487072987627524),(1763,121510330744860),(1773,3837386691973973835783),(1781,1182081069770253497540512980295002972259631132),(1782,123314603042283878139674690),(1783,88255274473445787856699396),(1784,62129319952449),(1785,32038895677780574146437148),(1786,32038895686789422668619804),(1794,8264843959344669401113),(1799,16106987544),(1800,8560329707621518287023),(1806,1085495066498506915),(1808,5192893616968946868773949726392482),(1813,122105677222655503794348064),(1816,3136252770842604445716),(1819,9445818454207444041885),(1821,17593863929873),(1822,35735805788177),(1824,4169459613796068098093),(1826,85768417058849),(1836,123709889871900),(1838,508963937866588197),(1839,12684107801),(1843,14905478176593689411616),(1845,14905446628856040898589),(1848,14905446626656480772125),(1850,125358352932996)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2689477 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc61eb80050f75 0x6944088af50131 0x22c443787db06de 0x40018809000a) (w 0x16e2033c03105ee 0x151436e862b1032 0x22741e280c90fea 0x435386050006)) (q (w 0x224c638407985ee 0x1b6435e86c31222 0xdac1d98c2a8103 0x39640d2884b1022) (w 0x45447a87970102 0x13ec03c824512a2 0xc403386a70cd6 0xc600082f70006))) (q (q (w 0x21bc45a805d0f75 0xbdc00080031162 0xc601886eb1732 0x142ae88d50fe9) (w 0x9141ae832d0002 0x23543ed405d8062 0xcb4000805d10de 0x137a018c03106ba)) (q (w 0x17630280011646 0x1eea033c6ab126d 0x17641b803100ba 0x17203cc1c50431) (w 0x20dc30284df10ae 0xc600080310586 0x2d5c36c8999152d 0x36fc4c5405d8a7e)))) (q (q (q (w 0xc4c020408186f6 0x136c00283d68133 0x2e8c3be841e817b 0x1cac396855719e2) (w 0x3ee60187c681d3 0x6545d487ab0076 0x3fe01c87bd0ac6 0x1aa40f9892b02ed)) (q (w 0x190436e86db0736 0x78c2d68214821f 0x12f406882690d6a 0x5340b3801705aa) (w 0x67c2c140178d76 0x5c0b780850f06 0x158c36483990736 0x190429d80390f7a))) (q (q (w 0x2a841eb810f0a3e 0x1eac1c08a6f0706 0x2241ed8a7e802f 0x78c020408984c2) (w 0x3c41cb8269022b 0x43c2a680c10112 0x190400b86d707ae 0xe0c3d58aa114de)) (q (w 0xeac1ed82428113 0x2240a681650022 0x43c2a680171946 0xe0c55083810a76) (w 0x463d58a6f0c82 0x1ee40088cf70f4d 0x4601c87bd0ac6 0x2fdc00bc19f0f05))))) (q (q (q (q (w 0xe6c3e38177010a 0x1e9c2a58c550076 0xe0c550801101fe 0x190401c87bd0ac6) (w 0x1eb2008c7ab14de 0x1b6c0b6826903c6 0x2a841b18399133a 0xe43de85630706)) (q (w 0x443d58a6f0c82 0x30667185828113 0x365428f80390f7a 0x1ef42b183830112) (w 0x1eea044c7ab0072 0xfc5098143011e 0x133464c85d103c6 0x1aac3618547099e))) (q (q (w 0x1b5c36e86a10d52 0x3ea01fc07d0c82 0x2243d3803f0dda 0x2a8453782630022) (w 0xe43de83830f56 0x152c60187a68023 0xf0c1a3403f8f8e 0x62437285810a62)) (q (w 0xfc2458c0315ca 0x158c3e187b5097e 0x74c4c9403f8f8e 0xc5c57281090796) (w 0x250401f87b900fb 0x1f0c3da86ed0f8e 0xe0c3d58aa106c6 0x1efc01c87bd0ac6)))) (q (q (q (w 0x250403e40898022 0x158c3e187b50f8e 0x1f601c87bd0f7e 0x1f4295851f0181) (w 0x1ee401c87bd0ac6 0xfc5d4852a80fb 0xe43de85630c0a 0xe43de8ce30f7e)) (q (w 0x2a84008808900fa 0x1eac537838306c6 0x16b431c80408023 0x1f63078040807f) (w 0x102044c9cd0081 0x17e4180408f840e 0x102c01283108183 0x35a407240f18826))) (q (q (w 0x25b426384c3009e 0x18cc4f986970d2a 0x2b8c15f40e586de 0x4ec09a8cf100de) (w 0x2fcc04b8bb681f7 0x1084215854e81ff 0x401c885a8213 0x47e0c987da821f)) (q (w 0x102090c03110b5 0x1bac29f812101fe 0x2fcc35e8a1881ff 0x486087886f0dd6) (w 0x48408fc545023d 0x49e2a8810f10de 0x1a34031865f12f9 0x1f6c24a83930522)))))) (q (q (q (q (q (w 0x21bc40385450c46 0xcb43758635021e 0x171414889748283 0x50e31a810f10de) (w 0x126c1ea85510241 0x2fcc36181431706 0x486375889d0282 0x48609087410081)) (q (w 0x48424d812707a9 0x7c40ce8798824f 0x1b140938b830b8a 0x1bac4038bf30d86) (w 0x48431a810f10de 0x43c4378121023e 0x43c44d886e823f 0x47e08f818f065a))) (q (q (w 0x102090cacd0d19 0x31245328623012e 0x10204bc6eb023e 0x300c45a411f8c1a) (w 0x50622f82f4824f 0x1020a1c1e50081 0x824020414783be 0x5961e28d7c829b)) (q (w 0x1eba0b3c1e70081 0x1020b6c5a30dda 0x80c020416f843e 0x676112804082f7) (w 0x349a0cfc31516fd 0x37cc11a82e50d36 0x22d404b88ac836f 0x21020dcc6070c0a)))) (q (q (q (w 0x1241c7895704de 0xcdc09d81350726 0x6643d341c781a6 0x6643de41cb8326) (w 0x38143de41cf8342 0x112402041e39c8a 0x1eec4b489c303cb 0x53c1668199017a)) (q (w 0x79616681e483cf 0x25c20f8c2050081 0x79c0e541f3828e 0x1ad405b8ab883cf) (w 0x2b144e289b90b5e 0x273416682ef125a 0x30c688897103be 0xb3435d81e705de))) (q (q (w 0xcb40f3889a816f 0x9044a540b7816e 0xf3c6be420383ce 0xcc419c89750c36) (w 0x115c3ed889d0bee 0x80c05180eb1246 0x79c094877f138a 0x74c16682ef125a)) (q (w 0x397c4e6883712e2 0x2dc44082f705b6 0x1b6413d8a9a8147 0x40c37589b912c2) (w 0x79c21b81350966 0xb3417780c3094e 0x28c44082f705b6 0x2dc72f897103be))))) (q (q (q (q (w 0x1b5c4b184568147 0x12cc08186eb138a 0x91c3628437026a 0x74c25381e70146) (w 0xbbc061897103be 0x397c4e68837059a 0x2dc44082f705b6 0x397c17780c303f6)) (q (w 0x28e02081e7059a 0x1372025c6eb0095 0x234a05bc85b000a 0x241a075c85910c6) (w 0x2d9c63641298c1e 0x1e020efca2d077a 0x77a0fdc0390002 0x1fda0efca2d00fa))) (q (q (w 0x7ec3fe832d064a 0xf7427c86eb00ba 0xedc51681df07be 0x81611180408407) (w 0x80e10183610efd 0x71c1968ac30041 0xae43fb81b30726 0xeb43b08a2d0522)) (q (w 0x81e1db82030ff6 0xf7473a842119a9 0xf7c11e8a2d040e 0x35f40ec81070c56) (w 0x1d941df83b70fae 0x15545ad86fe83b3 0x81e3188b2b0ece 0x81c21d84430b0d)))) (q (q (q (w 0x8260d9867b167a 0x28b40ec86ed0fee 0x16a41d6876104b2 0x1f5c0838d7d04aa) (w 0x1fec3b283b7077e 0x8243f941d98406 0x35f412a804103b2 0x9643eb85a9020e)) (q (w 0x1d941df83ad0ec2 0x7661db82030ff6 0x1bb415e811f093d 0x2b9459289008413) (w 0x1fdc1ba8d370dc6 0x118c21a87890412 0x5141ee86bd16d2 0x28b40ec85d50d6e))) (q (q (w 0xefc1d6876104b2 0x80c3fd877f07be 0x1eac1db880f076e 0x141ef4145876e) (w 0x1aec5974145828a 0x5160ef814483b3 0x128415d862b0241 0x1a5434c87890b72)) (q (w 0x105c1e28d4f1c7a 0x2b0437583750ed2 0x143c3b2880f145a 0x202c1034121828a) (w 0x48421b87fa83bf 0xeb43fb80410ec2 0x3ea090c4a70f56 0x1d8401087cb01a6))))))) (q (q (q (q (q (q (w 0x38745164203875a 0x161c2aa8530840f 0x12345f38d5b167a 0x8262d481b1041a) (w 0xae437683571759 0x34c3e58402842b 0x1e2410a80210406 0x81c30687d70412)) (q (w 0x1eac3f984a7101e 0x1d941d68761145a 0x1fec1c381450a1e 0x1722101c12103f6) (w 0x80c02042078a96 0xf141428d508407 0x80c3db87f3101e 0x1d941d6876104b2))) (q (q (w 0x1fec1c381450a1e 0x135a090c12103f6 0xeec0a280f91456 0xdc4266848881f3) (w 0x13543c086bb1322 0x10a451680f90aea 0x7ec3fd8121085e 0x13da07cc0050efe)) (q (w 0x1a84061819b1a22 0x3e45a182070aea 0xee40a280050efe 0x48421784290776) (w 0x7ec3fd8a2d0dda 0x108c21784291932 0x1b43c040f98242 0xee43b084f70d76)))) (q (q (q (w 0x27146b6406d8776 0x2b8c5f087810b52 0x101c20f874d0e32 0x160c2c2852308fe) (w 0x1bc678806d0aa2 0x18144b2813b0206 0x1d840208a030eca 0x10bc21483ad077a)) (q (w 0x4843db81b30846 0x1ddc56087fb145a 0x51405a802101f2 0x2e92101c0050efe) (w 0x1b408181390a2a 0x161c24285830aa2 0x1fec0d983ad0ec2 0x31407c87771582))) (q (q (w 0x1dfc05a80210f6e 0x30c26b851f000a 0x51409083bb0406 0x28b4094804080db) (w 0x135a05ac145077a 0x31606180d31b8e 0x35dc0838ba313ed 0x19ec59e8d5b03be)) (q (w 0x1e02083c6050b52 0x35b4465860d10fe 0x104024824f020e 0x2d43b2813b026a) (w 0xeb41de876104b2 0x6cc211842f0772 0x1dfc56087fb145a 0x31407c8777000a))))) (q (q (q (q (w 0xeec21487b700da 0xad2024c1450242 0x1243b48761075a 0x104094876480db) (w 0x5141de8a2d0c0a 0x10bc0368c98816b 0x1b609084290846 0x1d9407cc3c5051d)) (q (w 0x23ec01085451a8e 0x28b4375814501b6 0x1b43fd81fb0eee 0x326405a80490ed2) (w 0x4842148423085e 0x840518a2c8043 0x28e122895080db 0x5d200ec01d0241))) (q (q (w 0xb3435240b58a8a 0x23605c808c820f 0x5fa088c2710221 0x1b4c158412184ae) (w 0x5162fd89728253 0x1020bac5a906a9 0xab4020417f8556 0x7ee157804083bf)) (q (w 0x1020f0c1e10081 0xae40204203856e 0x85630580408413 0x10210bc2bb0081) (w 0x1dc020421d8546 0x1d603a804080ef 0x1020ffc1ff0081 0x7a402042018402)))) (q (q (q (w 0x87e110804083d3 0x1eda020c2270081 0x143453a422189aa 0x4340cc82238d06) (w 0x43bb822586de 0xeb43b082210ff6 0x1b43db42218f6e 0xdc2036c2210f02)) (q (w 0x1bb44c887ff02d6 0x8843c0806d0eee 0x740108049145a 0x1260b385ce8043) (w 0x17b2036c2090081 0x29bc1a1416b811e 0x89e03e80488443 0xc1a0b5c6b902d5))) (q (q (w 0x8241d44233811e 0x36592800c8473 0x8f6047811f0409 0x344010423f842e) (w 0x15bc3ab4035806a 0x1a5435f86e70487 0x4ec01382e8849f 0x71e0698337038e)) (q (w 0x1f43454255834a 0x7ec10e824684b3 0x18dc1e985d283f7 0xfec032879484bb) (w 0x27a032c16b14de 0x88202ac0a100aa 0x5bc05081ff010a 0x214537409f8406)))))) (q (q (q (q (q (w 0x88600287b882d7 0x136c05780051039 0xd8c35883a6815f 0x5440818307061a) (w 0x15b40a8c6b9011e 0x98e2db80ae84c3 0x4960f88125060d 0x331a0f8c335175d)) (q (w 0xe43d8426581c6 0x21e043887484cf 0x1460268051026d 0x280209bcbf9181d) (w 0x9be10a85ad03d2 0x9c61be8db91639 0x9ce49a8b730831 0x303a09bc4b5026d))) (q (q (w 0x10202bc05700b6 0x245a02dc08f023e 0xe3a016c02f005a 0x854409402f8302) (w 0x96c10f427b811e 0x11b42b242858612 0x126462d84f6850f 0x14ac31e8521050e)) (q (w 0x4c00c801c850f 0x388410889188027 0x6615386090c6a 0x804266805702dd) (w 0xb3c01086d91042 0xbd417680f70d5a 0x82422f8847136a 0x47c0bd8bfa803b)))) (q (q (q (w 0x6c00f802080af 0x150c29a8015802a 0x31b42df8a4e8037 0xc8435481fb0b96) (w 0x18d4009891917e6 0x15cc55d401f80fa 0x169c53486888403 0x47c32e8057043a)) (q (w 0x21d401c88608517 0x401c8858851f 0xefc6a4429790da 0x36c48c8d47065a) (w 0x1a041a78b488543 0x354406084c9095a 0x21cc4d68a330b52 0x21a433380db0542))) (q (q (w 0x34a46a842a38bfe 0xa84421885f0c56 0x2b540d742a18f62 0x3540d7c4410676) (w 0xa9e5798c6c854b 0x4c03e81670252 0xaae0d787d08553 0xab603e81670ba5)) (q (w 0x52157c0270825 0x292400a42b18ffa 0x292408c82b08567 0x77c134411989f2) (w 0x17320efc115010a 0x1ec2158c641022a 0xade42e80eb81d6 0xae61b387011c55))))) (q (q (q (q (w 0xaee44082b51139 0x3c20f9c35b03e5 0x1f1215ec0cf0982 0x43411142bf849a) (w 0x88e17b800306da 0xb460d981e70f61 0x88a16bc0290fc1 0xb6646482238332)) (q (w 0x217a16ec1a90569 0x40c28b42fb9846 0x9c012891685ff 0x1f62012c02d15ae) (w 0x19040ef4027832a 0x77e11187c6805b 0x17341df86b103a9 0x96c0b741d58ba6))) (q (q (w 0x80c6d3425b8606 0xa76086829c8603 0x11cc134844b0945 0x1eca050c0850142) (w 0x122c6e04037806e 0x9a617b8003004a 0x502181c22310b9 0x16b410a81671276)) (q (w 0xc4611187be8283 0x2e172800b0991 0xb5a189c19311dd 0xdc42943219b26) (w 0xc8e167896e806f 0xb2e16580a505f9 0x113c44b832d02b9 0x151c19384d10186)))) (q (q (q (w 0xbf60388cfe82bb 0x1d603a80771459 0x219a192c9891cd5 0x35dc420432783be) (w 0x42c082806f0e02 0xcce3bd81350276 0x1dec09a81050571 0x4d409d810b00de)) (q (w 0x1f440e388528573 0x22ec18141c78006 0x1f440d281c68607 0xd06034816e838f) (w 0x358a1a1c14d19f5 0x21ea1a2c5f3063a 0x1f4a0efc8cf03be 0x2fda1a6c1a1032a))) (q (q (w 0x30043e343519746 0x2fa1aac3e306a7 0x161423f80bf880e 0x22a444c82dc86b3) (w 0xe4216ec35306aa 0x1d2c5c3839f1652 0x19641f68dda86a7 0x92c17086970d36)) (q (w 0x1dec1c980070982 0x107c2c18353066a 0x161423f874b0ef2 0x225a003c18715f2) (w 0x274a125c9171be6 0x18ac3df8363078a 0xd5c64a891913fa 0x1c3d987830dda)))))))) (q (q (q (q (q (q (q (w 0x16142c1848d0a3e 0xb74333856316b2 0x2946f740078f6a 0x229421b43538df6) (w 0x1e00387b886ab 0x1ac2b18b5906b1 0x61e0c3813b00de 0x21f41aa435981b6)) (q (w 0x1c2c52b885886ab 0xd5c4fe435b8026 0x6d41ad43618dda 0x2f9c3cb835510da) (w 0xb7400383590ac6 0x158c4f587a6800f 0x33bc0c342dd800e 0x4ea0c3c00705ba))) (q (q (w 0x1ee467785990416 0x61c452887d0fb2 0x27cc16d4007800e 0x1a0c3c6210c3a) (w 0x94419e41a18342 0x1cec15e8897122e 0xdec12986e68417 0x45c132824a857b)) (q (w 0x94c32a890f038a 0x474582837d0e0a 0x82e08e820b0bde 0x92c57281c519ad) (w 0xaf4132c48506fa 0xb762b18581023a 0x1ec40088301002d 0xd5c10580178f66)))) (q (q (q (w 0x1ed40a7857f0afa 0x5a1acc7b30f86 0xd64503835705ba 0x1c0d087c30f66) (w 0x238200bc7b5029e 0x66c00b42dd9a16 0x7c410c4017800e 0x23b4055826886b3)) (q (w 0xdbc360832f06ee 0xb0c5e289a3009e 0x70c2da89fe809f 0x1c8434f82e50e8a) (w 0x7f405680a50e3e 0x1b04401864b04d2 0x1ee2052cbbd0586 0x5e003819b002e))) (q (q (w 0x1e9a055c1ff1541 0x295c3e340ad8a52 0x122c009818f069a 0x158c60c80ad0b02) (w 0x1c0cd8007002e 0x15f43f1820a815b 0xbdc00181550afe 0x1c00b80ad0342)) (q (w 0x160423f826482ab 0x2d64096811d057a 0x55417b80030ac6 0x5c01380ad0342) (w 0xb6c21b4007800e 0x9e3da84db002f 0x16c056c035043d 0x358c0928209011e))))) (q (q (q (q (w 0x1ecc3d880111c1e 0x9e00385f3004e 0x18d402dc2b11715 0x9c04a82b4823b) (w 0x10da013c4db05b6 0xc26d812d830e 0x4720aac02705ee 0x2ec08ec0131b1e)) (q (w 0x16b435b887b00ae 0x17cc4f48d250c0e 0x243a0aac00702aa 0x2c141be86491a1a) (w 0x70e2d681a18ac6 0x17cc64d8b6d0d6e 0x298c376801883fb 0x5540fe8d630026))) (q (q (w 0x9c14e8027000e 0x13244e7891682ab 0x18642d6852901c2 0x7f62f98c9b16da) (w 0x14a407086350015 0x2e2f9890d0a6e 0x17cc0e180cd0acd 0x1adc16181fd0016)) (q (w 0xb0c0aa81fd0016 0x1b2005c007004e 0xd544368209015a 0x9e2d6808f063a) (w 0x16b401381a110b1 0x17fc45488a30d6e 0x17cc0058ab70c0e 0x67c11a4007800e)))) (q (q (q (w 0xb040ec89ee8017 0x28f460a891c804f 0xb8c6fa82e4815b 0x18d42d6805a819b) (w 0x5202dc013023e 0x1a24354865f0aa6 0x18d412c41558d22 0x284c2128136833f)) (q (w 0x182431a8212826f 0xa445c41a18b5a 0xdbc5ee827283b3 0xb61af802c83fb) (w 0x1b3437581690231 0x29b41024169924e 0x6140108e1103d2 0x1aec10a85ad063a))) (q (q (w 0x28a4506420b811e 0x2e4100801484b3 0x552100c6eb0e7a 0x5da0aacbf30c6a) (w 0x21403a81730166 0xc0453781150142 0x28600981b50406 0x2ce1f283ed1075)) (q (w 0x34208ac1491709 0x5520a4c20b011e 0x15cc30f41558d86 0x5ac02a41738ae2) (w 0x1560098203024a 0xdec13a8bbd04f9 0xc1c05583a282d7 0x4c12340ab8026)))))) (q (q (q (q (q (w 0x91e009898e8417 0x25f2132c0131541 0x4c52b42698026 0x9f600989b884eb) (w 0x164a14ec01314dd 0x4c71b42b58026 0xee009803a860f 0x283a089c0130225)) (q (w 0x4c0d1434d8026 0xd5600984e28347 0xb4a083c013020d 0x4c09442d38026) (w 0x19600980648253 0x96a04fc013013d 0x4c0fd425b8026 0x66009801883f7))) (q (q (w 0xa1200ec0130039 0x5cc10040138026 0x7a100c4f90a7e 0xa162a281690dd6) (w 0x27e21adc2df0bd5 0x1984032435f884e 0x23c0c285e9046e 0x1962d682150d72)) (q (w 0x16b404782150bd1 0x152c08a8306846f 0x32e4575436586ae 0xf60bb826f007a) (w 0x250a137c00110f5 0x31b21b3c48b0366 0x2fca1b4cbf30d52 0x8540e1415582aa)))) (q (q (q (w 0x1f043de87bf0d6e 0x19c5a141c38e16 0x19e061886f131a 0xdae3dd84d51155) (w 0x25240bb41c38386 0x152c25a803d09ae 0x12fc11081c2807b 0x8620e1c70b02ef)) (q (w 0x39c16580a706ee 0x27441a3804d0102 0x152c26b83bf15ae 0x12d460187a706ae) (w 0x70c0eb82210f76 0x1f1c3e187bd0f66 0xac061870b1c1e 0x12fc161897f05c6))) (q (q (w 0x1360d380fa8057 0x12ca040c2f70006 0x54c2c3403d807a 0x33c41a840a782b6) (w 0x2f942228ba281cf 0x39e073815902ae 0x3ee161825302d5 0xbdc00180e71ce1)) (q (w 0x6240e280a481cf 0x8d418a86cb1122 0x5dc07d80e70442 0x1f0c3de848b057e) (w 0xac3858e0f0f8e 0x1c3dd402b897e 0x383c3de87b900e6 0xd62015c02b0e16))))) (q (q (q (q (w 0x13c4d180fb038a 0x1f0c3de848b06de 0xac5918e0f0f8e 0xc069804c8057) (w 0x262466f404d85ee 0x3902027c5ff04a6 0xd5c48440a5849a 0x18b43d38ba30a96)) (q (w 0x25fc17181dd0196 0x1f0c17b80030586 0x39c0db40fb8c56 0x9416182e503ba) (w 0x8d2073c7270e2a 0x1ecc07d80e7014e 0x1c543958671004a 0x200c2458d070e4e))) (q (q (w 0x35341a940a78f86 0xdbc5e28ae50312 0x1c9c38a86fb014e 0x19c42ef8803000e) (w 0x192c02787bb1a0e 0x1ef4289848b004a 0x17fc38587c70f86 0xbdc16180030056)) (q (w 0x1ac0288410804b 0x13e2b18a948057 0x11f40da8075013d 0x158c65089e50f4a) (w 0xb8c0e980d30fce 0x22d4068804f05c2 0x233404786b9015e 0x4ea028c87b10ce)))) (q (q (q (w 0x27e17281d30682 0xb7c090870f16c1 0x80c04f815b0186 0xc5c6618b790a3e) (w 0x66c2b189e5144a 0x1c02788c700a2 0x23c05788b50292 0x233443d88670d72)) (q (w 0x192027c02507c6 0x32f443d80518292 0x13c3038c9b16da 0x10f44ff404f804a) (w 0x139c41f855f0e8a 0x122c4d7836717ee 0x582032c1b3188a 0x10da053cbe70aa2))) (q (q (w 0x1960d480651132 0x181c44c88cf086d 0x1dba027c04f00ca 0x16642ab813b020a) (w 0x2822032c0d3034e 0x1f242d785631842 0x20c05080550042 0x1aec2a58357036a)) (q (w 0x15403287e680ab 0x11f4242847f16f2 0xd2c45a800713ca 0x17541f1887b10ce) (w 0x10dc2ff88010352 0x13c2ff81a91002 0xb0404f404f804a 0x1e6c0818203061a))))))) (q (q (q (q (q (q (w 0x8340c88c9f00ab 0x27e04786b901a6 0x1ae409a8e3b00a9 0x30743cd4055811e) (w 0xf45b081b5077e 0x30c06d889f0a96 0xd5c25988bf0c0e 0x84160805e807b)) (q (w 0x74c0f0808505ca 0x1d4180816f053a 0x63c0cb879b0406 0x1f741ab803d00aa) (w 0x23c25980d1013e 0x286c09c403d80a2 0x35c06387270a2a 0xae40f8832f052a))) (q (q (w 0x1461ba889b12ea 0xf443888851176 0x13c012885d117e 0x22e401e8871039e) (w 0xf6027802510ba 0x10fc059856916b9 0x38ec33884110206 0x123c0388c1d03f2)) (q (w 0x13a202ac64b0c0e 0x1d345bf8487013a 0x14542b4856f0306 0x4ec081810516ba) (w 0x192c30380d3193e 0x1d4020405f80aa 0x18a4308814b03ea 0x1b8c01680610aa2)))) (q (q (q (w 0xc041b1829d126a 0x1f741ab81b5005b 0x1543cd820300be 0x181c44288bb0966) (w 0x21c445f864b0baa 0xd5c101802c8083 0x6440cb87dd0f36 0x21c42598041031e)) (q (w 0x22fc32585d50c0e 0x22ec4428051005b 0xf401681cf117e 0xb6012804f10ba) (w 0x300c3c180830f4d 0x1eec00387c91362 0x1ecc0088233102a 0x1ec404787bd0f8e))) (q (q (w 0x1f0421b8025005a 0xb43de87c30f6a 0x26c418b84e8804b 0x27421b864b0f86) (w 0x1f0c3de848b004a 0xb43da8e0f0f8e 0x34c7188d48804b 0x27fc0788746805b)) (q (w 0x3e27c800e807b 0x4d2020c6b70ee9 0x13e46078103070a 0xf8457f840a809f) (w 0x181c0078041009e 0xe4046878e809f 0x15627c84bf0dde 0x13e027848f001e))))) (q (q (q (q (w 0x21c49380c30571 0x3c043404f809e 0x1541df8c1c801f 0x21c00780559582) (w 0x13c01281990c0e 0x3974174400f804a 0x24fc393404f857e 0x13e06d804f05ba)) (q (w 0x15bc2b48afd13fd 0x286c3818747009e 0x1ac303813515f6 0x13e06d813b00de) (w 0x2fa02fc03710e9 0x1bc0278481090e 0xa5c06d813b00d6 0x13e028800f004a))) (q (q (w 0x76c2a9812f0029 0x1f42030c5ad042a 0x210c016862b0906 0xaaa016c039137e) (w 0x15cc2d0851f0a8a 0x76c31f801508b2 0x16b410a80610426 0xe406d8861005a)) (q (w 0x63c30382970dde 0x94385805f0082 0x3e007804f0332 0x12c44a680ed0fa9) (w 0x21f44938055006e 0x25417b86bb011e 0x3c001888d0012 0x142007c607004a)))) (q (q (q (w 0x664087886f1102 0x94007810f10de 0x27cc0008876801f 0xb6310861d05b6) (w 0x3a01bc10f10dd 0x21f2007c025005a 0x1c2c16d404f812a 0x1d6028829680c3)) (q (w 0x42c037889509c1 0x34c64f813b020a 0x1ac03788408107 0x2c1c280858276) (w 0x236028864b0106 0x27e462895505d1 0x192c30380a5070a 0x1014059813a8143))) (q (q (w 0x121c34986bf0bb2 0x192c303809d00f6 0x2c06d80848167 0x192c046808300ea) (w 0x1d2041c0b300a2 0x294050809f01b6 0x1d632586070106 0x1d4087805110dd)) (q (w 0x3c3038801004a 0x17644fc85da80a3 0xb8c34d82c500eb 0x1ce419e400b8016) (w 0x1a5c35f82e30e96 0x27403d8481090e 0x192c303800b0462 0x29404f400b8e16)))))) (q (q (q (q (q (w 0x192c303800b0107 0x21649382968017 0xdc00580c301b6 0x200402881990322) (w 0x2e0078607004a 0xda007c64b0105 0x1840054051810a 0x8343c7400b84c6)) (q (w 0x71c42940838fa2 0x401c8866810b 0xcd4197851a811b 0xb0c4b68897027a) (w 0xcca04fc2150b5a 0x23c0c2826b0332 0x16b410a809f10ce 0x21ec44c88cf0d6e))) (q (q (w 0x2c0ef40a1811a 0x30a46048754814b 0x18c2059c4f9096a 0x16e4221852f0eda) (w 0xf1449c84ad0992 0x219c05988a91a9e 0x2844638737014a 0x9543f388cd0af2)) (q (w 0x233c012808d10f6 0x22a2050c00b1132 0x29606180db124e 0x4ec05fcafb05f9) (w 0x9ac0cc86830ef6 0x23c05981851152 0x2db42d6809f10ce 0x1f9c05280a10be6)))) (q (q (q (w 0x94046887b04aa 0x233435b88cf1132 0x27e005859f0016 0x66434181110665) (w 0x21ec2ff80a50143 0x27c01288b5011a 0x1e8c0058899119e 0x4133400b8016)) (q (w 0x2960058025013f 0x39e6d081810579 0xcbc1bb8179071d 0x7c40e280e70432) (w 0xb0c4b6836f178a 0x614330801481cf 0x85411b81cd130a 0x3b604786b70b5a))) (q (q (w 0x2ce05988fb0f4d 0xba416081d301d9 0x1afc12140ed85c6 0x93c37140f18d2a) (w 0x1924076833706ea 0x1f0c3da8579046e 0x1ecc05987b90d6e 0x2c01287c1014a)) (q (w 0x132404d874881db 0xf1459684ad0c9e 0x15e407687bf1a9e 0x1f1c3e18e0f0f6a) (w 0x2943d980b30f72 0x26e00580250f82 0x247424383c10815 0x1b8c37386bf0ade))))) (q (q (q (q (w 0x9ac213837503e2 0x9ec0c2864907c2 0x1ed42d68215046e 0x1adc3e387c31c1e) (w 0x1ecc05987b9011e 0x2c01287c1014a 0x121c33683c881db 0xa542b4856f007a)) (q (w 0x1b9435f83ca81f7 0xd6a085c375162e 0x42c07d838d0436 0x1efc1e2837503e2) (w 0x26c06780e101da 0x39c3d880b30f72 0x383c3da80250af2 0x2943d987c10f86))) (q (q (w 0xfbc00587bb0f8e 0x38c3ab409b8016 0x15bc3dc835311f6 0x13e434a86bf0e2a) (w 0x27cc0f58727126a 0xdbc5e281fd0bbe 0x1ed42bc82c317a6 0x27c3d984270f86)) (q (w 0x1eec3258e0f004a 0x29604d800b0f8e 0x2b0461481a3109d 0x1ec03a40b38d76) (w 0x38632586970d36 0xdd46f880f111d9 0x15e400780e118f2 0x1ecc21387c30f6a)))) (q (q (q (w 0x1f1c3258e0f013e 0x1c0c6f6809c801f 0x15a42b7805313f2 0x37c40f8832b0832) (w 0x3c06780e306ea 0x2943d880b30f72 0x109c3e187b50f7e 0x192c012809f0f66)) (q (w 0x1f1c707809b0f76 0x36b43dc400f8016 0x13e434a86bf0e96 0x2f4c0fe89f30e56) (w 0x109c3e187b50586 0x1ee2052c9330c96 0x18ac0e584c305a6 0xc4c10d86bd0d2a))) (q (q (w 0x36dc163867b07fe 0x9ac04e811100f6 0x1d4432680a500ea 0x109c00789330b52) (w 0x942bc809f0f66 0x192c70787c30f6a 0x26c00587c70f76 0x3c453809a801f)) (q (w 0x1234053400b8016 0x21bc25a86b70362 0x22ba007c07110e2 0x2272012c8b9000e) (w 0x1e6204dc89f000e 0x4ea052c79b000e 0xea053c0710362 0x11f428f868f0cba))))))))) (q (q (q (q (q (q (q (q (w 0x47c37689e5144a 0x10dc42940cf842e 0x33e3c780cf01c3 0x33a053c003014e) (w 0x152c5b083bf16d2 0x29c06180d30fa2 0x217442d8861000e 0x33e001800b0e16)) (q (w 0x228c079832110e9 0x132449c81d081c7 0x39e14b89ad10e6 0x14fc04184cb0109) (w 0xbea041c4f902d2 0x36c150851f0422 0x21846b2808310b2 0x33c2bc870b10b6))) (q (q (w 0x1f82042c00b0cce 0x1214528835500ca 0x1bb40c789e50ac2 0x21d2067c88d04ea) (w 0x223406780ed886e 0x1ac419440cf9172 0x1b410f8035063a 0xd6047811f0412)) (q (w 0x40c11e80271351 0x23c09d813500d2 0x1b8431d8b6481e7 0x10e428086bf002a) (w 0x11f410b80f301a6 0x15842b18a250f22 0x21c4007819b13ca 0x47c04780fd097e)))) (q (q (q (w 0x276411e400f806a 0x169c2dd81d305be 0x8dc2f4862b116e 0xa44578867918be) (w 0xdd46e387dd065a 0x10dc0cc8a750d06 0xbdc020800f04aa 0x33c08f808f01fa)) (q (w 0x1b546048020801f 0x1e4c11f87d51b8e 0x2da44a680690962 0x2428c888510d2) (w 0xbdc020800f075e 0xd408f808f01fa 0x3e042800b019e 0x1dec07980f10019))) (q (q (w 0x29410b81cf0d06 0x21c471e88fb107a 0x26c003803501b6 0x199c007804f004a) (w 0x4ea006c0850016 0x1bb4034818f00ce 0x10dc437806d04ea 0x23c005811f1102)) (q (w 0x13f445584570576 0x21d2006c085001a 0x3e16b803911f6 0x30a44728259061d) (w 0x2cc0b486cd0a7e 0x12d427c800b0dd6 0xbdc020808f009f 0x19e005800f006a))))) (q (q (q (q (w 0x36c6a4832d01cd 0x1b62034c297135a 0x29d41ba832d15e2 0x1bac00d801f00d2) (w 0x47c04780fd006a 0x3400780670016 0xac2554067810a 0x11f424a832d018a)) (q (w 0x1a3c3578805077e 0x87432e80570516 0x3e444e830704d6 0x1bac45687db0a8a) (w 0x220401b80970962 0x47c04780670d72 0x214005800d001e 0x187413882da801b))) (q (q (w 0x9b4117400d801a 0x268c4a98af5038a 0x3b2007c2c306de 0x223445c80250506) (w 0x38c12a828e804b 0x22bc012820105ae 0x2172012c90d111a 0x19e385802b814e)) (q (w 0x346c3e886351585 0x19c069870b156a 0x472033c0250dda 0x2ec2d687d300ae) (w 0x214c43889e9009a 0x9435b85f300ce 0x22dc2a5805a809b 0x8bc0d981e304d6)))) (q (q (q (w 0x268c007813d15ea 0xac00582c306de 0x3a015c0030016 0x16a007c18b0256) (w 0x1f442d6854b00ae 0x954015800f156a 0x9435b8605009a 0x3e001800b001a)) (q (w 0xb5418e8b6701bd 0x23442d686350c2a 0x1adc2f9809113d2 0x4ec20489e48057) (w 0x2e0402d404d8366 0x16e45b87dd0b5a 0x30c2698009086d 0x12c46e3805b009a))) (q (q (w 0x23c01a80fd0056 0x17cc35b84b5001e 0x2c00680250c0a 0x82c1498996801f) (w 0x8dc5c082b50cb6 0xf4c385885b0d72 0x16b431a803f01be 0x18142f9800f115a)) (q (w 0x3e005800d004a 0x22b2015c1a1116d 0x26c01580070342 0x340128605001e) (w 0x1b140fd400f8016 0x2f2473a8bef0d22 0x2b0429f8c290402 0xae2f981b90dd6)))))) (q (q (q (q (q (w 0x7e3758211003d 0x106c24f85710029 0x171c3ef879d042e 0xd407e89e90962) (w 0x2adc3858ab5011e 0x6e437586b7003e 0x3c01586050be6 0x184006800b004a)) (q (w 0x170c437400d815e 0x960058667001f 0x11c46e381550cc9 0x1f431a86890d22) (w 0xfe03e82a68057 0x2aa026c51507d5 0x1343e8405b853a 0x40c082805b0006))) (q (q (w 0x158c0cd81350276 0x1a7c248898c809b 0x1f7c35f85050b52 0x1f54015853103fe) (w 0x175402680d30fa2 0x330c2b0870b05b6 0x1bb4104819b0ac6 0x147c01d84bf0a56)) (q (w 0x136005800d144a 0x1e3c372836306c1 0xd5c5a181150d7a 0x2f9c385803b009a) (w 0x1bb4512851f0ac6 0x1c15d404d8016 0x1c2c16d804d00c3 0x1c2c16d8064809b)))) (q (q (q (w 0x66c2b18cc30ac2 0x1a6c632802680cb 0x4ec0668103080a 0x35f2013c5ff026a) (w 0x67c43985a918ce 0x9c0618b61077e 0x1414370837f0c92 0x19421c86bf15ca)) (q (w 0x21a44298791042e 0x18425f804d10de 0x15845f3851f08fa 0x66c2b18a2513ca) (w 0x1c2c16d85ff0016 0xa1c02d4027801a 0x53c64f81bf0206 0x12d413a86bb0412))) (q (q (w 0x1341b287dc809b 0xc346a18170809b 0x14ac1aa891b0212 0x16c3cd83950c7a) (w 0x4ec08180710156 0x13fc04d80db026a 0x1aec13a818f009a 0x3574438885d0412)) (q (w 0x2c38580271156 0x6ba013c00d0baa 0x151400d87d108b2 0xa5c06d82a10a3e) (w 0x17fc01c80030106 0x1c2c00586eb001a 0x1360138025005a 0x6c40d84590549))))) (q (q (q (q (w 0x21a42bc82a30a3e 0x5a4614813680c3 0xa5c028806589f2 0x1c2c42986bb00c2) (w 0xb401286eb009a 0x342ea800b004e 0x4441b98d36804b 0x33742a88b5a804f)) (q (w 0x1aec2ee84b509e2 0x2404a888110fa 0x4b41d88003076a 0x1dec081806b004e) (w 0x17fc0d981350276 0x282013c70b030e 0x3401281870bfe 0x1aec0fa804e809b))) (q (q (w 0x254440887d0bba 0xec400183b5110a 0x342ff8027009a 0xf42013c025070e) (w 0x1c0428a83ed02ea 0x1f52026c7270e7e 0x4b400488810382 0x36c06185790136)) (q (w 0x134395405181a6 0x4445bd404d8bfe 0x29d419785ff009a 0x35c06d81870332) (w 0xcd453a404d818e 0x340128027009a 0x21f40b487d4809b 0x14402688851102)))) (q (q (q (w 0x2c01380db01a6 0x1414b4025804a 0x345548024804f 0x2e8c3be874a801b) (w 0x654012ccf10aae 0x1ed4125804d8e56 0x52028c00d0f86 0x151c29c81f501fa)) (q (w 0x9ac1bd803b05f2 0x5418b8050802b 0xd43d882c3023e 0x1eec005800d0f66) (w 0x1ef2028c00d0f82 0x1ecc0288061813e 0x1c0304051801a 0x343dd87b300a2))) (q (q (w 0x1860e9861480a3 0x1ec43e0800b122e 0x94448b4067801a 0xd43d88051112e) (w 0x1eec3e0800b0f66 0x36141c84051801a 0x86410f8b13042e 0x71419781f503a6)) (q (w 0xdbc44b89a3122e 0x2c3e0811f0f86 0x6b40124069801a 0x1b63da843680d7) (w 0x20e00680718f86 0x1a6456e8cab0b71 0x7c3df8d4f078a 0x1bac00d804f0f72))))))) (q (q (q (q (q (q (w 0x23c07e800d0d6e 0x1ef2027c00b023e 0x341c3804f0106 0x343e080690f62) (w 0x8425e8996809f 0xac40f482b50416 0x47c03383450c2a 0x13c53185ad00ae)) (q (w 0x1eec35b800b00a2 0x1efa027c00d0f82 0x2c39b82e900c2 0x1440278335001a) (w 0xea027c00d0f82 0x18d402b811b0a72 0x1adc08f80bb0b5a 0xdf403c82f88077))) (q (q (w 0xc5c161800d0f86 0x27c3de8007002a 0xd43d882c3023e 0x1ecc005800d0f82) (w 0x6200ac00d0f76 0x81a00cc6ed0076 0xcec1a787a7077e 0x1efc00381d712fe)) (q (w 0x27c37680190f7a 0x2c01a800d0f62 0xd400c8a62806b 0x1f0400587b3002a) (w 0x13c061800d0f76 0x6621b87bc802b 0x1eec3e187b5124e 0x5402780c3001a)))) (q (q (q (w 0x62c0178910802b 0xa2c183402f86de 0x1bac2a287bf078a 0x1c09989bb003e) (w 0x1adc00580150f72 0x343dd804f0f82 0xcd4098896a806b 0x1c00f89ba8077)) (q (w 0x1f0400580150f72 0xd4531804f0f76 0x5600683ef001a 0x225c18b804d0469) (w 0x195c3de87c30f6a 0x343d9809f002a 0x239c342401f8586 0x37434486490bbe))) (q (q (w 0x1f401586350196 0x1f0c3da800b0f7e 0x3400a85ff0baa 0x175c31380ac806b) (w 0x158c4c58ae50caa 0xd418b837d160a 0x1ed41618657003e 0x2c37682090f86)) (q (w 0x542ff87bd000e 0x343dd87b3013e 0x1e9c13580e8803f 0xe8c1ab8265062e) (w 0x7c3d8801119c6 0x1ed404f86ed0f7a 0x343d982090f86 0x34038801f8016))))) (q (q (q (q (w 0x57c18f815c806b 0x12d41b7820109f2 0x13401a87bc809b 0x1eec0c581030016) (w 0x36b201ac01f001a 0x364196802f0d2a 0x32bc31586810dba 0x1efc2d480c1078a)) (q (w 0x1e9c3758545050a 0x1ee400385590f7a 0x2c33382c3006a 0x7c00687bb0f6a) (w 0x62017c0150bfe 0xd600687c30f6a 0xd4026c065124d 0x1aec00a85d50016))) (q (q (w 0x193c03180b0806b 0xe3a027c00d0016 0xe7c5ad831b02fa 0xfb402287010e4e) (w 0x1a7434a80a90816 0x4042218add04d6 0x36419682471b5a 0x32bc31586810dba)) (q (w 0x16a4060827f078a 0x1e9c14285450f7e 0x1c3de86eb009e 0xbc3d880350f72) (w 0x1f0c3da800b0cce 0x17fc00f800d0f76 0x197c13b401f802a 0x9741b4868904ca)))) (q (q (q (w 0x1efc03e8635007e 0x82400681d303ae 0x1efa017c00b0dda 0xcec12b802b0f0e) (w 0x542ea800b12fe 0x3032015c01f001a 0x147c173816f0186 0x7fc2c18a9500ee)) (q (w 0xd5c1328563037e 0xe8c0918021065a 0x16c11c812519c6 0xac3d880110d76) (w 0x1ef400384b5005e 0x9243dd809f0dda 0x343d98209003e 0xb5464640118016))) (q (q (w 0x62015c6bb0246 0x1f0c3da800b009a 0xec3d886bb0baa 0x1eec0088015003e) (w 0x75c0b24019801a 0x13c3d382850f7e 0x1ee400387bd0dd6 0x343dd800b0032)) (q (w 0x542ff8011003e 0x1c0398220800f 0x1e00680150bfe 0x1f82005c039116d) (w 0xde45bf400d83b2 0x5601b88aa8023 0xb6a00cc297113d 0x28c458401f8146)))))) (q (q (q (q (q (w 0xb601688ba805f 0x54013c245004d 0x3c45540158966 0xd61d2886e801f) (w 0x317a012c1ab0049 0xc8a01dc00706ba 0x89c5b8820b000e 0x16b437480bb00ae)) (q (w 0x9c2022c0070d6e 0xc941c8404d8c96 0xdbc0f1806b1896 0x1ecc376801c809f) (w 0x1aa401d87a7009e 0x31b43de8d630f82 0x80431a807d008a 0x1eec3e187b502ce))) (q (q (w 0x9ca00ec007000a 0x192c1b786330206 0x1e9c0f18318808b 0x1bcc0c48ae51012) (w 0x1f1c3e187b50f7a 0x13e00387b306de 0x11463486b70f81 0x14fc27c81ed02e6)) (q (w 0x12d43d9804f124e 0x1c3e380050f76 0x1cac01284e8808b 0x192c04e88031a0e) (w 0x8541a140258916 0x7b43d380250f82 0xbd443c8983136a 0xe1c04f845f0f7a)))) (q (q (q (w 0x743e38e0f008a 0x1eec3e187b502ce 0x26200ec007000a 0x743d881e503da) (w 0x7600380050f76 0x1c36d84cf05e5 0xdbc0f1838e804b 0x11426a8870808b)) (q (w 0x117c196803b0402 0x31b435486b1004a 0x59c31a82ad00fa 0x20243ee403b800e) (w 0x88a022c0070de6 0x74002804f830e 0x16e02688b880a3 0x1640ce4061917e))) (q (q (w 0x840308215029a 0x260c4da82f501ee 0x59c438845f108e 0x13443d4059800e) (w 0x135402c8001010e 0xee028801d0076 0x14600381a31301 0x14400180e110b9)) (q (w 0xf64012845f04d2 0xab435186a90d62 0x80431a807d18da 0x82012c00702ce) (w 0x79404c820f01de 0x399a02cc007059a 0x1f4414a806b1cd6 0x1bcc2c2880911ee))))) (q (q (q (q (w 0xc2bc848b05a2 0x186003838710ce 0xe2c243850102c5 0xfd43c6840b16e2) (w 0x13bc020806f07c2 0x694081825f0276 0xefc1e98a990042 0x30c07781730fa2)) (q (w 0x14fc07a84f91582 0x18442e89271852 0x1c4338003096a 0x1541f1885c80c3) (w 0x219c65e806110a6 0xec00f802500b2 0x30c040401f803a 0x117c43c82f50fb6))) (q (q (w 0x12fc111855d002a 0xbc00e8167000a 0x4d200ac007003e 0x79c0ff838f17da) (w 0x157419682690186 0x2dc4c980890132 0x59c00e801f002a 0x11200ac007097e)) (q (w 0x76003814f01ea 0x59c375807d06d1 0x1f0c21b401f800e 0xbe043886e804b) (w 0xee0038c8503a9 0x1eca022c0030049 0x1c0b38015089a 0x50411587c080ab)))) (q (q (q (w 0x1ecc02a87c70f62 0x1160038015008a 0x31b41ae86a90075 0x1c03e81670c6a) (w 0x1354431843680ab 0x135402240598006 0xd72022c01501d6 0x543dc4061800e)) (q (w 0x6c24a82a880c7 0x1143de86eb003e 0x1c1764065800e 0x1a600382f080cf) (w 0xbca035c00705dd 0x1c17a4071800e 0x1e600380ee80e7 0xb32040c00701ed))) (q (q (w 0x1c1674083800e 0x21e003845e810b 0x25e2048c00712e1 0x1c3e74095800e) (w 0x26e0038268812f 0x213204ec0071301 0x1c4c840a1800e 0x29600389928147)) (q (w 0x24b2053c007067d 0x1c49240a9800e 0x1fe003807e8157 0x9f2056c0071349) (w 0x1c45940af800e 0x2ce00382ea8163 0xd3205dc0071241 0x1c07a40c5800e)))))))) (q (q (q (q (q (q (w 0x32e0038878818f 0x2872066c0071245 0x1c5f040cf800e 0x35e00381ec81a7) (w 0x139206cc007020d 0x1c0b640db800e 0x37e003837081bb 0x1132070c007103d)) (q (w 0x1c09440e3800e 0x126003804881cf 0x26da074c00702cd 0x1c05a40eb800e) (w 0x39600380e4816b 0x79a076c0070285 0x1c0a340ef800e 0x32600380c881e3))) (q (q (w 0x262044c0070111 0x1c0f94099800e 0x3d600381e481e7 0x1f1a003c0070281) (w 0xcb401d406580ca 0x31b43ee86a9031a 0x227c074807d00aa 0x11400a836f0c6a)) (q (w 0x21c407480e28077 0x22fc00a80450076 0x39a01dc04500ca 0x7c01f801b092a) (w 0x7e03e80e90dd6 0xe1c0ef803f8076 0xee01f803b04de 0x11442e801f10cd)))) (q (q (q (w 0x1143de401f8076 0xfe02283030077 0xfc438800700b5 0xec0228015003e) (w 0x19c469184c28077 0x1bfc24383c10ece 0x1afc1f281f7123a 0x23b420c832b0d2a)) (q (w 0x192c401836f04f2 0x400185b10f66 0x199c64d802d0076 0x136c0228063003e) (w 0xb04038403f8f82 0x7d40bd896d0136 0x8c07286490bd2 0x26141df83db0f66))) (q (q (w 0x1adc10a80491276 0x3a400a803f0b5a 0x8e031803b0002 0xfe011804d003d) (w 0x13601f82d90045 0xfc026800110e9 0xa0437b403f8076 0x85435b802304e2)) (q (w 0x142a011c03f0b5a 0x15a429284ad027e 0x544f0403f8d7e 0xd411287ba809b) (w 0x5402682451162 0x8e011803b0006 0x1ec201ac36d0e0d 0xd7c195403b8046))))) (q (q (q (q (w 0x82a026c64b0832 0x1dc102817b0562 0x113c03883db010a 0x85402485cd1276) (w 0x1e3c02688610b5a 0xa6c14c8295065a 0x1a0c1ba8a750522 0x199c65e80e910c6)) (q (w 0x1260118015003e 0x214c022811310b9 0xfb42ec404d8046 0x1fc28f80431642) (w 0x288404380670d5a 0x1c430864b009a 0x2174431804910a6 0x199c65e80e9008a))) (q (q (w 0x8c00a8859003e 0x1f43e340078076 0x9143dd86bb0026 0x20c04d81ff00c6) (w 0x7e003808901d2 0x1a8c009c1ff0025 0x22a403e8c6d0136 0x2240748083002a)) (q (w 0x4c04d4023800e 0x904185401380fa 0xcb404181350206 0x3bc04c80c30112) (w 0x1c35d803b800e 0x1a8c01d4043803e 0x10c45a807d18da 0x3a400f8023048a)))) (q (q (q (w 0x21c009887a803f 0x1c04480e90106 0x2944374013803e 0x1c12280130d76) (w 0x4e011801f01d2 0x1c07787f90111 0x1f24019825a803f 0x20c0ff809d0612)) (q (w 0x264074809b0d76 0x4c33380070112 0x5405286a68027 0x4c00f80e9000e) (w 0xc5c5f480a6800f 0x943d940138ac6 0x214a00ac7bd0006 0x135442c401f89aa))) (q (q (w 0x5402c801e8047 0x941818870804b 0x2a40104015802a 0xbdc00b4025819a) (w 0x147c05684d2802f 0x5c0048a1101ea 0x10da004c0ef096a 0xbdc16d800910fa)) (q (w 0x1e404080208013 0x2040768068802f 0x2600480148067 0xb6c0048881086d) (w 0x33a004c01505ee 0xcc01080790246 0xee35d808301ea 0x54004889f1156)))))) (q (q (q (q (w 0x21b401d886e8013 0x22aa004c0150012 0xc0964015886e 0x2442022c7bd0087) (w 0x10c18140498116 0x7c3d98043808a 0x4a00fc04310e2 0x25dc53a8b29049a)) (q (w 0xbdc16d806d0ac6 0x82009c01f0012 0x3d4021c0bb012a 0x72420080c8808b) (w 0x7d404789131172 0x4d409d810301b6 0x3bc02287dd0ad6 0x1ef40038885116e))) (q (q (w 0x4e004801f0026 0x1143e985630fd9 0x2400988710f66 0x22c400a4009803e) (w 0x26004886f1102 0x4e0bf80f102dd 0x271c35e851f0155 0x2fdc3e386ed0dca)) (q (w 0x1e9c2b1837d032a 0xe8a00ac7b10196 0x7e04382090dda 0x35c01080ed00e5) (w 0x3d400a4045819a 0x9200ac087008a 0x9604180f5010e 0x2aa00ac0150f71)))) (q (w 0xd8c28f86e50d7a 0x219c5a3801f144a 0x13543e885631806 0x5401283870196) (w 0x458012 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15101075511),(1,1491011),(2,1744983),(3,229),(4,15033958486),(5,1026926830194294880),(6,126450683084828),(7,963831899351597120),(8,901179),(9,106114483273864),(10,968380029266984984),(11,14295408774),(12,116554675683392),(13,15101305038),(14,8855405546411343978592),(15,16174817470),(16,9798992004),(17,954863183070920729),(18,118211795755191),(19,15100207168),(20,126458937974886),(21,968380035039068307),(22,7181434966),(23,68009936531045500666249241),(24,125359426814007),(25,14295646341),(26,35737819283485),(27,123709420126272),(28,15101075639),(29,118211795746999),(30,2109623164542644893751073099128850),(31,6107602973),(32,135804115271734),(33,12282208390),(34,8265109736046262403156),(35,35738289020960),(36,123314935083669507323469879),(37,132506252320956),(39,47283362521113),(40,9076766466499161743492),(43,1108018014988288175),(46,9445759910163886284988),(47,72543851180090399627149366),(48,1548445),(53,12617924756),(58,2231327531125884027896671909560364),(61,8188207151),(65,1499315),(67,1581245),(69,1837526928459399234),(70,131956496408688),(71,15503646887),(72,12617965732),(75,12617588869),(77,1548462),(78,135252212572310),(79,15101075480),(80,6936444201607549853764),(81,12953510036),(82,12953510052),(84,12617924741),(87,138000991617174),(88,137455128551581),(89,12684099612),(90,132506990682269),(91,14362787894),(92,1153045214363582679),(94,712728),(95,2271840345364749613879204176404489),(96,59380540940373),(98,140753663393966),(99,123709488275613),(100,257522056684557140159210168345),(101,1745053),(104,118209782268051),(105,10773366968939539103748),(108,1107991623487553702),(109,118209782268054),(110,16174817440),(111,132505916678327),(112,117110941868189),(117,12953469076),(118,1351813),(119,12281454625),(120,1417381),(121,1499309),(122,14429905031),(127,8892344071106202091606),(136,57181517258799),(137,15101075613),(140,9445818456958974992544),(143,16175145191),(147,1080981564823355421),(162,824220861128753239),(168,127005874700375),(247,6912925761),(273,58278478798873),(276,17593863946245),(278,60480052568102),(285,262462935402418393885016555542),(290,712789),(304,15503646807),(312,7382425625),(314,132504104657056),(324,62126769430553),(325,633899657944392071698770075716),(326,10810246937489835237385),(331,123709285892160),(334,106115691372716),(343,468418346275348485),(345,633898146196763218805878522016),(347,123159530881078),(383,83018832388121),(384,869299194304897169),(386,4990022472861050969603798968434708),(392,1026878995868164151),(403,1080963973644107841),(419,8117414136789093621828),(420,8265105201110352314453),(437,123159664312375),(483,3691397145),(494,125358017388676),(531,7382507579),(534,103914653884478),(555,15436791910),(618,6510010393),(651,46731190542358),(699,4362469405),(710,15033172055),(718,125358687723606),(725,963886874127507481),(802,15301640279),(823,4021795576570601553969),(829,3837386693622905561120),(832,468430992672677956),(870,1085491219684565180),(896,1823994134176776196),(906,3252517),(913,1769972931565568044),(915,1783483730447679532),(918,1842030525603495980),(936,62129320009798),(939,2150173129678587115110931150110740),(977,16107044951),(996,1080982120351064196),(1020,12684107808),(1026,140752723869884),(1032,30238717452295),(1089,1153058958661558460),(1101,4362567712),(1130,35738154885149),(1132,8523368657784918827031),(1133,6308913214),(1142,67077793439806),(1158,15436906601),(1160,67076518060087),(1167,9224480048822248685746),(1171,123709488275604),(1177,62129320009773),(1210,4362469408),(1240,7584096273),(1241,55531511914578),(1247,1026920776303419446),(1259,18777455061154226417482990611476201518),(1261,30238717452308),(1273,67077591801911),(1290,972895731307806868),(1296,819740899793092629),(1297,954848893044170884),(1304,468429892288282644),(1315,140754267111533),(1326,5839003673),(1329,15301681176),(1338,4362567705),(1350,495453140528439334),(1353,62129655570480),(1356,292749920375586836),(1366,67077793103919),(1376,123709488275652),(1398,6308683801),(1402,34088551653395),(1405,46731391868947),(1417,3691388975),(1422,34088551858201),(1430,62129185644621),(1440,486445941273698372),(1480,819734300642713609),(1484,712759),(1506,35737819299862),(1509,1040435979809603750),(1556,123709488275589),(1574,77380144830941916288377008),(1589,121506840191070),(1606,9076667379610442629270),(1646,32038674285319895036256262),(1672,83015275585556),(1678,81915763957782),(1703,55531042127892),(1726,468430992873914404),(1781,1182081069770253497540512980295002972259631132),(1839,12684107801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2689477 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x2a464680431445 0x1aec07a80a301e6 0x8c026c0870106 0x560048015008a) (w 0x3c4076802b0041 0x30c075402381ea 0xf1c09a82c10057 0x32c3ee810d0322)) (q (w 0x227c3de802510ba 0xd1a00ac009002a 0x21c37280a10a3e 0x158c1be8a63078a) (w 0x2400a80070f7e 0x8c052402589aa 0x13425f82b68047 0x2400a8025097e))) (q (q (w 0x15a40158756804b 0x145c160869d0ade 0x4341be8b1d15da 0x543de88bb110a) (w 0x217200ac009004a 0x2401280150046 0x49a011c36b002b 0x1f6c079829d003e)) (q (w 0x26c43cc402581c2 0x7c45a80870602 0xd2200fc0f3053a 0x9444e801f0ac6) (w 0x54455802310b6 0x1c32240098012 0x7e0028008802b 0x21b2011c0bd0011)))) (q (q (q (w 0x91426d80050b56 0x37a002c0090046 0x2e6442c827518d6 0x142ad82450f46) (w 0x115a002c01f0012 0x2dc26d814502a2 0x2426d855b1732 0x16340044005800a)) (q (w 0x230c1884005800a 0x1c002800110e6 0x1c01d885e8013 0x11c08880be803f) (w 0x40c18583630722 0x1f7c06a81350276 0x243444480f50086 0x7c45080830d76))) (q (q (w 0x21cc07788ad0f7e 0x15e4004885f0016 0x8e00385d5000a 0x10c08185170fbd) (w 0x217c04780f501b6 0x228401188c1000e 0x142bc800b003e 0x22b4004885f0f7e)) (q (w 0x462004c015000e 0x1bac07f86cd085a 0x1417b836f0f8e 0x1ec435d8050802b) (w 0x3143dd8c291582 0x5429f87c70dd6 0x3040144015800a 0x2014350862b00ae))))) (q (q (q (q (w 0x18405880b5018a 0xaca00fc6eb0a8a 0xaba011c6eb0172 0x1a046be80d30cde) (w 0x3132012c5a91682 0xa2c062801b0b22 0x943e086b7023e 0x24c0de8023078a)) (q (w 0x1c8c38a8731053e 0xce4198804b0e4e 0x23541488b13065a 0xe1c3da803f006a) (w 0x1f1c00f87a70dd6 0xb43dc80050012 0x298c00a80050af2 0x28c200dc7bb000e))) (q (q (w 0x24403581d30186 0x3bc3fc80830f72 0x1c00487b114c6 0x1eca00ac0150036) (w 0x5400dc005013e 0x247a00fc04f002b 0x48c06880af011e 0x3cc0548021097a)) (q (w 0x1c04186bb01ea 0xa2c06088608043 0x2d406286a10c56 0x3243e885450162) (w 0x840018859137e 0x29d419686eb0d9a 0x7c0038009000a 0x7e0048605002a)))) (q (q (q (w 0x285438b83bf01a5 0x2bd434d80c30e02 0xdf41e389db0452 0x13e417b8003021a) (w 0x4640c78811000a 0x1437585790032 0x15a46f589b28047 0x145c34d869d0ade)) (q (w 0x15e408683c715da 0x9617b8003000a 0x142bc802d0046 0x8e004801f002a) (w 0x8a014c02f10d9 0x214a011c0090c0a 0x21c366402b8076 0x142bc80190056))) (q (q (w 0x272015c023003e 0x8404d80b305fe 0x4ea017c8530d76 0x28840c781bb1722) (w 0xbc01c811301ba 0xac011801f000a 0x88c00a401f802a 0x7c437801f1162)) (q (w 0x3e1c3800e8047 0x7c00285790046 0x227405788828047 0x30c09a8a310206) (w 0x20c048806b03a6 0x216c0778e5f01e6 0x8c2ce80050dd6 0x1c004801f002a)))))) (q (q (q (q (q (w 0x7c007801f10de 0x82004c0050af2 0xc9a007c0ef0ff2 0x22d40078009119e) (w 0x23400240158012 0x26004801510f6 0x29740044015817a 0x540048005004e)) (q (w 0x45c01e83048013 0x11c11d866d0206 0xf14300837512ea 0x3435b80090ca2) (w 0x275a006c0050af2 0x6045e2869b0592 0x19442a88569001a 0x2ab44f9891111da))) (q (q (w 0x15143dc83c5068e 0x1e9c30080c700c2 0x1eec3df87c30f62 0xdd43da8009000a) (w 0x1c018400d800e 0xd1c21a8048802b 0x30a456083bf07ba 0x7e00380050a7e)) (q (w 0x8e261815b098d 0x8c596808b11b5 0x1cb400f87b9078a 0xcb419c8331052a) (w 0x1f0c300889b0aee 0x2400280150f7e 0x1c0c983750f6a 0x1eea006c00d0f62)))) (q (q (q (w 0x88a006c00d001e 0x1c42f80071186 0xb4111800c801f 0x1d200ac0050af2) (w 0x16a449984270512 0x1804016800d0c96 0x7e00480050af2 0x30c00b88d91531)) (q (w 0x249c25a84f90fa2 0x199c0028579003a 0xc1200bc3870012 0x154457d803d1a22) (w 0x6644ba86510cda 0xd1c02086e30dca 0x3243e8854500c2 0x1804002800d0006))) (q (q (w 0x21644df83750012 0x5400f8861002e 0x3e003800d001e 0x1d200bce5f0041) (w 0x16a433d8933084e 0x3200ec0090c96 0x216a007c00f002e 0x1aa00ac00f002a)) (q (w 0x40c1c7832d1a3a 0x23c5e5830d06c6 0x180400e88af0d72 0x22c4456800d0012) (w 0x3bc04182f7001e 0x217a006c007002a 0x15e4439800b0002 0x9c400d400b800e))))) (q (q (q (q (w 0x3e004864b001a 0x9b435e8a471525 0x1bbc0088cdd00f6 0x14c0078853010e) (w 0x24cc3a88a8d005a 0x2c2fa864b0af2 0x3e0048005001a 0x180400d80250051)) (q (w 0xb4006800b0012 0x12008c0050af2 0x600780110002 0x15e400c84f900b9) (w 0x214c3778087006e 0x1a64069400f800e 0x26fc6a7806f051a 0x6440078a210276))) (q (q (w 0x442981130fa2 0x24300801b0006 0x1c002800d0016 0x36404b80128003) (w 0xcc14b802f010e 0x199c00280db0f92 0x20c17b801b0012 0x192c11640038d76)) (q (w 0xe402f40078012 0xbdc00181f5000e 0x2c00486670002 0x60068005006e) (w 0x4002802703de 0x165cc80008007 0x115c0028261016d 0x84db0006)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  intro h15 h20 h28 h36 h44 h58 h59 h60 h62 h63 h64 h76 h79 h92 h100 h122 h126 h127
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2689477 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3995,(R u1 Z3 1),(R u1 Z3 1)⟩,Z968,(R u36 Z1822 36),(R u60 Z2658 60)⟩,⟨⟨(R Z270 u5 5),Z4083,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1157 85),(R u36 Z2017 36),Z2901⟩,⟨(R Z511 u76 76),Z1379,Z2276,Z3325⟩,⟨(R u15 Z731 15),Z1580,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3868⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4017 u20 20),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1037 u92 92),(R u101 Z1889 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z405,Z4116,Z405,Z405⟩,Z1213,Z2057,(R u121 Z2935 121)⟩,⟨Z532,(R u85 Z1482 85),Z2330,Z3506⟩,⟨(R u15 Z787 15),(R Z1653 u92 92),Z2485,Z3912⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4037,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1068 85),(R u37 Z1912 37),(R u126 Z2797 126)⟩,⟨⟨Z455,Z4141,Z455,Z455⟩,Z1235,Z2135,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R Z643 u5 5),Z1527,Z2368,Z3642⟩,⟨Z830,(R u36 Z1723 36),(R (R Z2567 u58 58) u178 178),(R Z3933 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4058,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1108 85),(R u37 Z1969 37),Z2851⟩,⟨Z478,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨Z698,Z1547,(R u15 Z2391 15),Z3767⟩,⟨Z921,Z1765,Z2626,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3999,(R u1 Z11 1),(R u1 Z11 1)⟩,Z972,(R u36 Z1837 36),Z2674⟩,⟨⟨Z290,Z4087,Z290,Z290⟩,(R u85 Z1167 85),Z2025,Z2907⟩,⟨Z516,(R Z1389 u92 92),(R u37 Z2287 37),Z3375⟩,⟨(R u15 Z743 15),Z1609,Z2465,Z3899⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4021 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1041 u92 92),(R u101 Z1894 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u1 Z415 1),Z4120,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1218,Z2064,(R u121 Z2939 121)⟩,⟨(R (R Z560 u76 76) u79 79),(R u85 Z1493 85),Z2342,Z3522⟩,⟨Z791,(R Z1657 u92 92),(R u57 Z2490 57),(R Z3920 u76 76)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4042,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1076,(R u101 Z1933 101),Z2806⟩,⟨⟨Z463,Z4148,Z463,Z463⟩,(R u57 Z1248 57),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u126 Z3187 126)⟩,⟨(R (R Z668 u69 69) u79 79),(R u126 Z1533 126),Z2373,Z3661⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1728 36),Z2586,Z3941⟩⟩,⟨⟨⟨Z141,Z4065,Z141,Z141⟩,Z1128,(R u37 Z1974 37),Z2862⟩,⟨Z484,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2205,(R (R u63 (R Z3237 u59 59) 63) u191 191)⟩,⟨Z709,(R u63 Z1557 63),(R u63 (R u15 Z2398 15) 63),Z3811⟩,⟨Z925,(R u36 Z1773 36),Z2642,(R Z3981 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4003,(R u65 Z21 65),(R u65 Z21 65)⟩,Z982,(R (R (R u36 Z1843 36) u44 44) u164 164),(R (R Z2694 u100 100) u124 124)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4091,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1182,Z2031,Z2911⟩,⟨Z520,Z1393,(R u101 Z2311 101),Z3447⟩,⟨(R u15 Z778 15),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2472,Z3903⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4026 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1050 21),(R u101 Z1901 101),(R Z2777 u62 62)⟩,⟨⟨(R u65 Z434 65),Z4127,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1222,(R u57 Z2076 57),(R u121 Z2943 121)⟩,⟨Z576,Z1503,(R Z2354 u62 62),Z3546⟩,⟨Z795,(R u37 (R u1 Z1672 1) 37),Z2541,(R Z3924 u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4046,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1081 21),(R u101 Z1938 101),(R u63 Z2814 63)⟩,⟨⟨Z470,Z4155,Z470,Z470⟩,(R u121 Z1271 121),(R Z2164 u122 122),(R u126 Z3200 126)⟩,⟨Z674,(R u126 Z1539 126),Z2382,Z3668⟩,⟨(R u85 (R u65 Z875 65) 85),Z1737,(R Z2592 u122 122),Z3945⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4070,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1133 21),(R u101 Z1987 101),(R (R Z2880 u64 64) u184 184)⟩,⟨Z502,(R (R Z1338 u92 92) u122 122),Z2219,Z3310⟩,⟨Z720,(R u15 Z1561 15),Z2409,Z3817⟩,⟨Z932,Z1791,Z2646,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4007,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1016,(R u37 Z1875 37),Z2700⟩,⟨⟨Z400,Z4095,Z400,Z400⟩,Z1197,Z2047,(R u57 Z2926 57)⟩,⟨(R u15 Z525 15),(R u21 Z1456 21),(R u101 Z2320 101),Z3496⟩,⟨(R u15 Z783 15),Z1641,Z2478,Z3908⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4030 u20 20),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1061 85),(R u37 Z1907 37),Z2792⟩,⟨⟨(R u65 Z443 65),Z4134,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1226,(R u121 Z2100 121),(R u121 Z3040 121)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1514,(R u126 Z2361 126),Z3603⟩,⟨Z819,(R u101 (R u65 Z1698 65) 101),(R (R Z2562 u58 58) u178 178),(R Z3929 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4054,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1103 85),Z1958,Z2829⟩,⟨Z474,Z1288,(R Z2169 u122 122),(R u126 (R Z3207 u122 122) 126)⟩,⟨Z687,Z1543,Z2387,Z3745⟩,⟨Z903,Z1758,(R (R Z2615 u59 59) u179 179),Z3950⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4074,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R u21 Z1143 21),(R u101 Z1997 101),Z2887⟩,⟨(R Z506 u76 76),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2250,Z3319⟩,⟨(R u15 Z725 15),(R u63 (R u15 Z1569 15) 63),Z2435,Z3824⟩,⟨Z956,Z1811,(R u36 Z2650 36),Z3989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3996,(R u1 Z7 1),(R u1 Z7 1)⟩,Z969,(R u36 Z1824 36),(R u36 Z2659 36)⟩,⟨⟨Z284,Z4084,Z284,Z284⟩,(R u85 Z1158 85),Z2019,Z2903⟩,⟨Z512,Z1384,(R u37 Z2278 37),Z3327⟩,⟨(R u15 Z734 15),Z1584,(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3895 u76 76)⟩⟩,⟨⟨⟨Z35,(R Z4018 u20 20),Z35,Z35⟩,Z1038,(R u101 Z1890 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z406,Z4117,Z406,Z406⟩,Z1215,(R Z2058 u100 100),(R u121 Z2936 121)⟩,⟨Z554,(R u85 Z1487 85),Z2333,Z3517⟩,⟨Z788,(R Z1654 u92 92),Z2486,Z3913⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4039,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1069 85),(R u37 Z1913 37),Z2798⟩,⟨⟨Z459,Z4142,Z459,Z459⟩,(R u57 Z1239 57),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u126 (R u121 Z3137 121) 126)⟩,⟨Z663,Z1529,(R u126 Z2369 126),Z3644⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1724 36),Z2579,(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4059,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1109 85),(R u37 Z1970 37),(R Z2856 u127 127)⟩,⟨Z479,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z700,Z1553,(R u63 (R u15 Z2392 15) 63),Z3769⟩,⟨Z922,(R u36 Z1770 36),Z2630,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4000,(R u1 Z16 1),(R u1 Z16 1)⟩,Z979,(R (R (R u36 Z1839 36) u44 44) u164 164),Z2677⟩,⟨⟨(R Z296 u69 69),Z4088,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1168 85),(R u36 Z2028 36),Z2908⟩,⟨(R u15 Z517 15),(R Z1390 u92 92),(R Z2299 u173 173),Z3384⟩,⟨(R (R u15 Z745 15) u143 143),Z1620,Z2467,(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4023 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1044 21),(R u101 Z1895 101),Z2753⟩,⟨⟨(R u1 Z417 1),Z4124,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1219,(R u57 Z2067 57),(R u121 Z2940 121)⟩,⟨Z566,Z1496,Z2344,Z3524⟩,⟨Z792,(R Z1658 u92 92),Z2511,(R Z3921 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4043,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1077 21),(R u101 Z1934 101),(R u63 Z2811 63)⟩,⟨⟨Z465,Z4149,Z465,Z465⟩,(R u57 Z1251 57),Z2152,(R u126 Z3188 126)⟩,⟨(R Z669 u69 69),(R u126 Z1536 126),(R u126 Z2374 126),Z3663⟩,⟨(R u85 (R u65 Z862 65) 85),Z1729,(R Z2588 u122 122),Z3942⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4066,(R u36 Z150 36),(R u36 Z150 36)⟩,Z1129,(R Z1983 u167 167),Z2863⟩,⟨Z491,Z1331,Z2214,(R u126 Z3304 126)⟩,⟨Z710,Z1558,(R u63 Z2399 63),Z3813⟩,⟨Z927,(R u36 Z1774 36),Z2643,(R Z3982 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4004,(R u65 Z22 65),(R u65 Z22 65)⟩,Z983,(R (R (R u36 Z1844 36) u44 44) u164 164),(R (R Z2697 u100 100) u124 124)⟩,⟨⟨Z353,Z4092,Z353,Z353⟩,Z1190,Z2035,(R u57 Z2923 57)⟩,⟨Z521,Z1447,(R u101 Z2313 101),Z3488⟩,⟨(R u15 Z780 15),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2473,Z3904⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4027 u20 20),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1053 21),(R u101 (R Z1904 u69 69) 101),(R Z2778 u62 62)⟩,⟨⟨(R u65 Z437 65),Z4128,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1223,(R u57 Z2080 57),(R u121 Z2944 121)⟩,⟨(R (R Z587 u44 44) u140 140),Z1506,Z2356,Z3547⟩,⟨Z796,(R u37 (R u1 Z1677 1) 37),Z2548,(R Z3925 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4050,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1082 21),(R u101 Z1939 101),(R u63 Z2815 63)⟩,⟨Z471,(R u121 Z1274 121),(R Z2166 u122 122),(R u126 Z3204 126)⟩,⟨Z683,Z1540,Z2383,Z3670⟩,⟨Z883,Z1755,(R Z2593 u122 122),Z3946⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4071,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u21 Z1140 21),(R u101 Z1988 101),(R (R Z2881 u64 64) u184 184)⟩,⟨Z503,(R Z1339 u122 122),Z2220,(R (R Z3315 u124 124) u127 127)⟩,⟨Z721,(R u63 Z1562 63),Z2413,Z3820⟩,⟨Z934,Z1808,Z2647,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4008,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1022,(R u37 Z1878 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z401,Z4096,Z401,Z401⟩,Z1202,Z2051,(R u57 Z2927 57)⟩,⟨Z528,(R Z1470 u157 157),(R u101 Z2322 101),Z3500⟩,⟨(R u15 Z784 15),Z1642,Z2482,Z3909⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4034,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1062 85),(R u37 Z1908 37),(R u126 Z2793 126)⟩,⟨⟨(R u65 Z446 65),Z4135,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1227,(R u121 Z2102 121),(R u121 Z3041 121)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1517,(R u126 Z2365 126),Z3604⟩,⟨Z823,(R u101 (R u65 Z1703 65) 101),(R (R Z2563 u58 58) u178 178),(R Z3930 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4055,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1104 85),(R u37 Z1959 37),Z2838⟩,⟨Z475,Z1293,Z2170,(R u126 (R Z3209 u122 122) 126)⟩,⟨Z690,(R u126 Z1544 126),(R u63 Z2388 63),Z3746⟩,⟨(R Z904 u20 20),(R Z1760 u100 100),(R (R Z2616 u59 59) u179 179),Z3951⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4075,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,(R u21 Z1144 21),(R u101 Z1998 101),Z2888⟩,⟨(R Z507 u76 76),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2273 u76 76) u100 100) u124 124),Z3321⟩,⟨(R u15 Z727 15),(R u63 Z1571 63),Z2437,Z3825⟩,⟨(R Z957 u20 20),(R Z1813 u100 100),(R u60 Z2652 60),Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3997,(R u1 Z9 1),(R u1 Z9 1)⟩,Z970,(R u36 Z1825 36),(R u60 (R u36 Z2661 36) 60)⟩,⟨⟨Z287,Z4085,Z287,Z287⟩,(R u85 Z1159 85),(R u36 Z2022 36),Z2904⟩,⟨(R u15 Z513 15),Z1387,(R u37 Z2281 37),Z3328⟩,⟨(R u15 Z736 15),(R (R Z1603 u79 79) u127 127),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3896⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4019 u20 20),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1039 u92 92),(R u101 Z1891 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u1 Z408 1),Z4118,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1216,(R Z2059 u100 100),(R u121 Z2937 121)⟩,⟨Z558,(R u85 Z1488 85),Z2336,Z3519⟩,⟨Z789,(R Z1655 u92 92),Z2487,Z3914⟩⟩,⟨⟨⟨Z87,Z4040,Z87,Z87⟩,(R u85 Z1073 85),(R Z1931 u166 166),(R u126 Z2799 126)⟩,⟨⟨Z460,Z4143,Z460,Z460⟩,(R u57 Z1242 57),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u126 (R u121 Z3138 121) 126)⟩,⟨(R (R Z665 u69 69) u79 79),(R u126 Z1530 126),(R u126 Z2371 126),Z3649⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1726 36),Z2580,(R Z3935 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4060,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1111 85),(R u37 Z1971 37),(R Z2858 u127 127)⟩,⟨Z480,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨Z701,Z1554,(R u63 Z2394 63),Z3774⟩,⟨Z923,(R u36 Z1771 36),Z2639,Z3956⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4001,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z980,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2680⟩,⟨⟨(R Z297 u69 69),Z4089,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1170 85),(R u36 Z2029 36),Z2909⟩,⟨(R u15 Z518 15),(R Z1391 u92 92),(R u101 Z2304 101),Z3412⟩,⟨(R (R u15 Z747 15) u143 143),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2468,Z3901⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4024 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1045 21),(R u101 Z1896 101),Z2765⟩,⟨⟨(R u1 Z421 1),Z4125,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1220,(R u57 Z2070 57),(R u121 Z2941 121)⟩,⟨Z567,Z1500,Z2347,Z3525⟩,⟨Z793,Z1659,(R u121 Z2516 121),(R (R Z3922 u20 20) u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4044,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1078 21),(R u101 Z1936 101),Z2812⟩,⟨⟨Z466,Z4150,Z466,Z466⟩,(R u121 Z1265 121),Z2156,(R u126 Z3192 126)⟩,⟨(R (R Z670 u69 69) u79 79),Z1537,(R u126 Z2375 126),Z3665⟩,⟨(R u85 (R u65 Z868 65) 85),Z1730,(R Z2589 u122 122),(R Z3943 u20 20)⟩⟩,⟨⟨⟨Z152,Z4068,Z152,Z152⟩,(R u21 Z1130 21),(R u101 Z1985 101),Z2869⟩,⟨Z492,(R (R Z1336 u92 92) u122 122),Z2217,(R u126 Z3305 126)⟩,⟨Z715,(R u15 Z1559 15),(R u63 (R u15 Z2401 15) 63),Z3814⟩,⟨Z929,(R u36 Z1775 36),Z2644,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4005,(R u65 Z23 65),(R u65 Z23 65)⟩,Z985,(R u37 Z1873 37),(R (R Z2698 u100 100) u124 124)⟩,⟨⟨Z359,Z4093,Z359,Z359⟩,Z1191,Z2045,(R u57 Z2924 57)⟩,⟨Z522,(R u21 Z1449 21),(R u101 Z2316 101),Z3491⟩,⟨(R u15 Z781 15),Z1635,Z2474,Z3905⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4028 u20 20),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1905,(R u126 Z2790 126)⟩,⟨⟨(R u65 Z440 65),Z4129,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1224,(R u121 Z2093 121),(R (R u121 Z2945 121) u122 122)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1511,(R u126 Z2358 126),Z3598⟩,⟨Z817,(R u37 (R u1 Z1678 1) 37),Z2551,(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4051,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1083 21),(R u101 Z1941 101),(R u63 Z2823 63)⟩,⟨Z472,(R u121 Z1277 121),(R Z2167 u122 122),(R u126 (R Z3205 u122 122) 126)⟩,⟨Z684,(R u126 Z1541 126),(R u63 Z2385 63),Z3689⟩,⟨Z900,Z1756,Z2594,Z3947⟩⟩,⟨⟨⟨Z173,Z4072,Z173,Z173⟩,(R u21 Z1141 21),(R u101 Z1995 101),(R (R Z2884 u64 64) u184 184)⟩,⟨Z504,(R (R Z1340 u92 92) u122 122),Z2221,Z3317⟩,⟨Z722,(R u63 (R u15 Z1563 15) 63),(R (R Z2432 u79 79) u127 127),Z3821⟩,⟨Z936,Z1809,Z2648,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4009,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1028,(R u37 Z1882 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z402,Z4114,Z402,Z402⟩,(R Z1203 u20 20),Z2052,(R u57 Z2928 57)⟩,⟨(R u15 Z530 15),(R u85 Z1475 85),Z2325,Z3501⟩,⟨(R u15 Z785 15),Z1646,Z2483,Z3910⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4035,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1065 85),(R u37 Z1910 37),(R u126 Z2794 126)⟩,⟨⟨(R u65 Z447 65),Z4136,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1228,(R u121 Z2106 121),Z3105⟩,⟨Z618,(R Z1524 u62 62),Z2366,Z3613⟩,⟨(R (R Z824 u76 76) u79 79),(R u101 (R u65 Z1704 65) 101),(R (R Z2565 u58 58) u178 178),(R Z3931 u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4056,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1106 85),(R u37 Z1960 37),Z2839⟩,⟨Z476,Z1296,Z2188,(R u126 (R Z3210 u122 122) 126)⟩,⟨(R Z692 u142 142),(R u126 Z1545 126),(R u15 Z2389 15),Z3747⟩,⟨(R Z906 u20 20),(R Z1761 u100 100),(R (R Z2618 u59 59) u179 179),Z3952⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4081,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,(R Z1154 u151 151),Z2011,Z2889⟩,⟨(R Z508 u76 76),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2274 u76 76) u100 100) u124 124),Z3322⟩,⟨(R u15 Z728 15),(R u63 (R u15 Z1572 15) 63),Z2439,Z3854⟩,⟨(R Z959 u20 20),(R Z1814 u100 100),(R u36 Z2653 36),Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3998,(R u1 Z10 1),(R u1 Z10 1)⟩,Z971,(R u36 Z1831 36),(R u60 (R u36 Z2664 36) 60)⟩,⟨⟨Z288,Z4086,Z288,Z288⟩,(R u85 Z1166 85),(R u36 Z2023 36),Z2906⟩,⟨Z515,(R Z1388 u92 92),(R u37 Z2284 37),Z3352⟩,⟨(R u15 Z737 15),Z1606,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3898⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4020 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1040 u92 92),(R u101 Z1892 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u1 Z411 1),Z4119,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1217,(R Z2060 u100 100),(R u121 Z2938 121)⟩,⟨(R (R Z559 u76 76) u79 79),(R u85 Z1490 85),Z2340,Z3521⟩,⟨Z790,Z1656,Z2488,(R Z3918 u76 76)⟩⟩,⟨⟨⟨Z88,Z4041,Z88,Z88⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1932 101),Z2802⟩,⟨⟨Z462,Z4144,Z462,Z462⟩,(R u57 Z1245 57),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3150 121)⟩,⟨(R (R Z666 u69 69) u79 79),Z1532,(R u126 Z2372 126),Z3651⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1727 36),Z2583,(R Z3936 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4061,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1112 85),(R u37 Z1972 37),Z2859⟩,⟨Z481,(R (R Z1313 u58 58) u154 154),(R (R Z2196 u59 59) u171 171),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z706,(R u15 Z1556 15),(R u15 Z2395 15),Z3810⟩,⟨Z924,(R u36 Z1772 36),Z2641,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4002,(R u65 Z19 65),(R u65 Z19 65)⟩,Z981,(R (R (R u36 Z1842 36) u44 44) u164 164),Z2686⟩,⟨⟨(R Z323 u5 5),Z4090,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1180,(R u36 Z2030 36),Z2910⟩,⟨(R u15 Z519 15),(R Z1392 u92 92),(R u101 Z2310 101),Z3417⟩,⟨Z777,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2471,Z3902⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4025 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1046 21),(R u101 Z1898 101),Z2766⟩,⟨⟨(R Z429 u137 137),Z4126,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1221,(R u57 Z2074 57),(R u121 Z2942 121)⟩,⟨Z570,Z1501,(R Z2353 u62 62),Z3545⟩,⟨Z794,(R u37 (R u1 Z1666 1) 37),Z2537,(R Z3923 u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4045,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1080 21),(R u101 Z1937 101),Z2813⟩,⟨⟨Z469,Z4154,Z469,Z469⟩,(R u121 Z1268 121),Z2161,(R u126 Z3193 126)⟩,⟨Z671,Z1538,Z2377,Z3666⟩,⟨(R u85 (R u65 Z873 65) 85),Z1732,(R Z2591 u122 122),Z3944⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4069,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u21 Z1131 21),(R u101 Z1986 101),Z2875⟩,⟨Z495,(R (R Z1337 u92 92) u122 122),Z2218,(R u126 Z3306 126)⟩,⟨Z718,(R u63 Z1560 63),(R u63 (R u15 Z2402 15) 63),Z3816⟩,⟨Z930,Z1782,Z2645,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4006,(R u65 Z25 65),(R u65 Z25 65)⟩,Z988,(R u37 Z1874 37),(R (R Z2699 u100 100) u124 124)⟩,⟨⟨Z366,Z4094,Z366,Z366⟩,Z1196,Z2046,(R u57 Z2925 57)⟩,⟨(R u15 Z524 15),(R u21 Z1452 21),(R u101 Z2317 101),Z3495⟩,⟨(R u15 Z782 15),Z1640,Z2476,Z3907⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4029 u20 20),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1060 85),(R u37 Z1906 37),Z2791⟩,⟨⟨(R u65 Z441 65),Z4133,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1225,(R u121 Z2096 121),(R u121 Z3039 121)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1512,Z2359,Z3602⟩,⟨Z818,(R u101 (R u65 Z1692 65) 101),Z2560,(R Z3927 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4052,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1085 21),Z1957,(R u63 Z2824 63)⟩,⟨Z473,Z1282,(R Z2168 u122 122),(R u126 (R Z3206 u122 122) 126)⟩,⟨Z685,(R u126 Z1542 126),(R u15 Z2386 15),Z3742⟩,⟨Z901,Z1757,Z2613,Z3948⟩⟩,⟨⟨⟨Z179,Z4073,Z179,Z179⟩,(R u21 Z1142 21),(R u101 Z1996 101),(R (R Z2885 u64 64) u184 184)⟩,⟨Z505,Z1341,Z2222,Z3318⟩,⟨Z723,(R u63 Z1566 63),(R (R Z2434 u79 79) u127 127),Z3823⟩,⟨Z954,Z1810,(R u60 Z2649 60),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4010,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1036 u92 92),(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z403,Z4115,Z403,Z403⟩,(R Z1205 u20 20),Z2053,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u15 Z531 15),(R u85 Z1481 85),Z2329,Z3505⟩,⟨(R u15 Z786 15),Z1647,Z2484,Z3911⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4036,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1066 85),(R u37 Z1911 37),(R u126 Z2796 126)⟩,⟨⟨(R u65 Z449 65),Z4137,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1231,Z2117,(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u15 Z622 15),(R Z1525 u62 62),(R u126 Z2367 126),Z3639⟩,⟨(R (R Z825 u76 76) u79 79),Z1712,(R (R Z2566 u58 58) u178 178),(R Z3932 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4057,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1107 85),(R u37 Z1961 37),Z2842⟩,⟨Z477,Z1305,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u63 Z3231 63)⟩,⟨(R Z693 u142 142),(R u126 Z1546 126),(R u63 Z2390 63),Z3756⟩,⟨Z920,(R Z1762 u100 100),(R (R Z2619 u59 59) u179 179),Z3953⟩⟩,⟨⟨⟨Z247,Z4082,Z247,Z247⟩,(R u85 Z1156 85),(R u36 Z2016 36),Z2895⟩,⟨(R Z509 u76 76),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2275 u76 76) u100 100) u124 124),Z3323⟩,⟨(R u15 Z730 15),(R u63 (R u15 Z1573 15) 63),Z2450,Z3866⟩,⟨Z967,(R u36 Z1819 36),(R u60 (R u36 Z2655 36) 60),Z3992⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
