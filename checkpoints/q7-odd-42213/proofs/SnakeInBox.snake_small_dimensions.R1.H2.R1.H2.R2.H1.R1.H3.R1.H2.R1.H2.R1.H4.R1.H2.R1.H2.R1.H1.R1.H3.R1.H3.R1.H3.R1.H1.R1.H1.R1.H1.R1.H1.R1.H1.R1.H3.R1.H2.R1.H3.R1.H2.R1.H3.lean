import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s2720462 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15301640227) (lf 57349) (lf 57349)) (lf 1044931881915957412) (lf 14564335815) (lf 876643)) (node (node (lf 9887797121271134789636) (lf 15033172035) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11216124835161333678124) (lf 62128917192781) (lf 9445818464107210014928)) (node (lf 954862087519248530) (lf 8254906427) (lf 123709622509781) (lf 141304359002305)) (node (lf 6509830173) (lf 1144019871287689390) (lf 6510329936) (lf 3293511))) (node (node (node (lf 2483134469) (lf 1376363) (lf 2483134469) (lf 2483134469)) (lf 1925307) (lf 876623) (lf 139104396091565)) (node (node (lf 44533509398537) (lf 117661971955796) (lf 44533509398537) (lf 44533509398537)) (lf 7084346957107568115856) (lf 132505178579089) (lf 2023603)) (node (lf 118209782145171) (lf 11658630518499585654812) (lf 16980386011) (lf 3260675)) (node (lf 319523) (lf 141300197728433) (lf 55531981545509) (lf 3309933))) (node (node (node (lf 1543577607) (lf 131953475846196) (lf 1543577607) (lf 1543577607)) (lf 15906218125) (lf 7315497029) (lf 140203907735783)) (node (node (lf 10134659219) (lf 139652339056726) (lf 10134659219) (lf 10134659219)) (lf 1482805) (lf 14430134419) (lf 8523833403)) (node (lf 119859250946194) (lf 139100905971869) (lf 1135030266031145116) (lf 3260709)) (node (lf 125906229436549) (lf 1613893) (lf 495453140528414790) (lf 123154966773776))) (node (node (node (lf 13356032135) (lf 12885450816) (lf 13356032135) (lf 13356032135)) (lf 12819226791) (lf 5302181903) (lf 62129856946225)) (node (node (lf 3556941829) (lf 131956831289446) (lf 3556941829) (lf 3556941829)) (lf 30239925518358) (lf 52232641372183) (lf 69826438225983)) (node (lf 6375858199) (lf 8523358271) (lf 8523604059) (lf 3309873)) (node (lf 127004935774343) (lf 56630687948871) (lf 7584161895) (lf 123155772080156)))) (node (node (node (node (lf 9518817198302440767492) (lf 2064419) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1044931881915941000) (lf 15637995657) (lf 1925347)) (node (node (lf 112710479126669) (lf 15435874371) (lf 112710479126669) (lf 112710479126669)) (lf 132503030849705) (lf 12396644407632502292496) (lf 9445818464106941382832)) (node (lf 3691175955) (lf 12819325083) (lf 123159866687700) (lf 141304224686305)) (node (lf 4362346513) (lf 35738356260897) (lf 6510215200) (lf 3244363))) (node (node (node (lf 9463472261) (lf 17047027838) (lf 9463472261) (lf 9463472261)) (lf 4094042157) (lf 1794253) (lf 8855504637150434525356)) (node (node (lf 2951695242168969052168) (lf 14227955796) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 3691421747) (lf 132506252353681) (lf 1859795)) (node (lf 2214780949) (lf 139101174472891) (lf 16980336797) (lf 3178761)) (node (lf 55528894341157) (lf 9445602264933595480224) (lf 486445941139456036) (lf 3252619))) (node (node (node (lf 2617434119) (lf 12214362166) (lf 2617434119) (lf 2617434119)) (lf 4228259887) (lf 1712333) (lf 140203907735727)) (node (node (lf 12013723795) (lf 15772418144) (lf 12013723795) (lf 12013723795)) (lf 32988906012692) (lf 46734814781461) (lf 17114816731)) (node (lf 270233571774595084) (lf 9298023808194401632412) (lf 1826911) (lf 3227943)) (node (lf 1026919682631049348) (lf 11953868503918561476612) (lf 495452590436827174) (lf 15771762704))) (node (node (node (lf 1140924421) (lf 123158187999296) (lf 1140924421) (lf 1140924421)) (lf 16040583343) (lf 16040730831) (lf 508967238012370992)) (node (node (lf 46732801187861) (lf 16108052592) (lf 46732801187861) (lf 46732801187861)) (lf 105015642742935) (lf 51682885550102) (lf 69826371108926)) (node (lf 1318945) (lf 4228309039) (lf 8523604047) (lf 3277117)) (node (lf 819750800968704134) (lf 12027736546106338197510) (lf 128108608659625) (lf 15771861020)))) (node (node (node (node (lf 1204359) (lf 12886278208) (lf 1204359) (lf 1204359)) (lf 876591) (lf 972891882010476680) (lf 62129722662957)) (node (node (lf 918828892453707908) (lf 1597547) (lf 918828892453707908) (lf 918828892453707908)) (lf 97318390276241) (lf 16174948559) (lf 1007667)) (node (lf 712727) (lf 1548349) (lf 6376087579) (lf 1157564759124345024)) (node (lf 106113677893777) (lf 292768064666468384) (lf 9445746397715736690848) (lf 3178833))) (node (node (node (lf 10000375941) (lf 13087703092) (lf 10000375941) (lf 10000375941)) (lf 7315365933) (lf 1925327) (lf 69826572574823)) (node (node (lf 7674638247921714299016) (lf 139652204838996) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3691405331) (lf 5704933395) (lf 17114783975)) (node (lf 2147663892) (lf 106115557138605) (lf 16980385997) (lf 3326217)) (node (lf 99517413531813) (lf 565315) (lf 1062977070778040484) (lf 9663963152))) (node (node (node (lf 9597689991) (lf 123157516910646) (lf 9597689991) (lf 9597689991)) (lf 7449468967) (lf 1941709) (lf 140203773255855)) (node (node (lf 1220629) (lf 126459138850916) (lf 1220629) (lf 1220629)) (lf 103366241173668) (lf 5704810516) (lf 16980599021)) (node (lf 10805813389) (lf 35738356244535) (lf 53332690001999) (lf 3162411)) (node (lf 10846928735012479320070) (lf 13758931077) (lf 9076870068535266394278) (lf 11275567132))) (node (node (node (lf 11342520455) (lf 15772155968) (lf 11342520455) (lf 11342520455)) (lf 35737416622097) (lf 16040845519) (lf 132507192107185)) (node (node (lf 117108525670547) (lf 17047576702) (lf 117108525670547) (lf 117108525670547)) (lf 1107989974220161174) (lf 122609976631447) (lf 9445881521099734106334)) (node (lf 270353) (lf 106115691405495) (lf 140202833862871) (lf 3195205)) (node (lf 92919941079177) (lf 15503909063) (lf 16175145189) (lf 1376291)))) (node (node (node (node (lf 1089541) (lf 14362673238) (lf 1089541) (lf 1089541)) (lf 1532077) (lf 1044953874766004360) (lf 139104396091621)) (node (node (lf 113261375783055) (lf 2064451) (lf 113261375783055) (lf 113261375783055)) (lf 132503030833297) (lf 15101206733) (lf 67076786634802)) (node (lf 3691175955) (lf 35738221977645) (lf 2056411) (lf 3187075)) (node (lf 105563922071696) (lf 106115691421857) (lf 15504023779) (lf 3342675))) (node (node (node (lf 13221798021) (lf 125356405981236) (lf 13221798021) (lf 13221798021)) (lf 12684992677) (lf 1679437) (lf 69826572574767)) (node (node (lf 1204243) (lf 14362173526) (lf 1204243) (lf 1204243)) (lf 12148170899) (lf 14430150867) (lf 16577781943)) (node (lf 10404369013426366930962) (lf 139101174472877) (lf 14295867549) (lf 3293467)) (node (lf 125906229469349) (lf 1614019) (lf 1892455) (lf 105562780467216))) (node (node (node (lf 10134610055) (lf 15772074038) (lf 10134610055) (lf 10134610055)) (lf 11879702695) (lf 6376005711) (lf 9372026984762365821102)) (node (node (lf 46732801122323) (lf 16913301604) (lf 46732801122323) (lf 46732801122323)) (lf 103366241058964) (lf 14564368533) (lf 16980484285)) (node (lf 4228128783) (lf 4362592311) (lf 6510338127) (lf 3309867)) (node (lf 96218610196615) (lf 125908377247941) (lf 9076870067985174806694) (lf 10469531676))) (node (node (node (lf 11342585993) (lf 14227767363) (lf 11342585993) (lf 11342585993)) (lf 62126769446957) (lf 1712209) (lf 132507057660081)) (node (lf 117110136348821) (lf 1531963) (lf 9076798002144061571222) (lf 9445881518900173848766)) (node (lf 6509830161) (lf 140200686117039) (lf 1008928926708973774) (lf 3162439)) (node (lf 97318121808009) (lf 127008023044231) (lf 1080992019110461608) (lf 1597475))))) (node (node (node (node (node (lf 155653) (lf 15435874339) (lf 155653) (lf 155653)) (lf 8560081976655523119240) (lf 14027382921) (lf 1007723)) (node (node (lf 86321394720901) (lf 15033983072) (lf 86321394720901) (lf 86321394720901)) (lf 11216124826914795126800) (lf 53331750395921) (lf 9445818464107210014896)) (node (lf 954862087519248516) (lf 12819341499) (lf 14564384981) (lf 141304358904033)) (node (lf 35736342732817) (lf 1144019321196298414) (lf 53332622835744) (lf 3342663))) (node (node (node (lf 2483200005) (lf 1925288) (lf 2483200005) (lf 2483200005)) (lf 128655344124076) (lf 12175328519692063703106) (lf 132507057627309)) (node (node (lf 44533509529617) (lf 123159530176596) (lf 44533509529617) (lf 44533509529617)) (lf 8855301943827497320616) (lf 16175079633) (lf 2056419)) (node (lf 118209782145159) (lf 11658617006051033448476) (lf 15101288605) (lf 3293443)) (node (lf 417827) (lf 869299194305052832) (lf 57731139018789) (lf 3342701))) (node (node (node (lf 2617319431) (lf 16912908340) (lf 2617319431) (lf 2617319431)) (lf 8707709976289488437388) (lf 5167947789) (lf 132507192058063)) (node (node (lf 12013707411) (lf 125359358771296) (lf 12013707411) (lf 12013707411)) (lf 29140480991253) (lf 14698569875) (lf 17114833147)) (node (lf 1286173) (lf 139100905906333) (lf 1135030266031079580) (lf 3309861)) (node (lf 810742502202318980) (lf 55531042086981) (lf 495453140528414758) (lf 125353990062096))) (node (node (node (lf 7305658333200028598407) (lf 13087801408) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11745419407) (lf 7449862223) (lf 62129856716849)) (node (node (lf 5704425477) (lf 16913317990) (lf 5704425477) (lf 5704425477)) (lf 34088551759894) (lf 51682885648454) (lf 69827176546398)) (node (lf 279240770828025870) (lf 4228341815) (lf 69825364418639) (lf 3326257)) (node (lf 100617059360903) (lf 56630687883271) (lf 7584161893) (lf 125354795368476)))) (node (node (node (node (lf 1106053) (lf 17046683683) (lf 1106053) (lf 1106053)) (lf 385069) (lf 14027366537) (lf 2056427)) (node (node (lf 95118293049477) (lf 15436636262) (lf 95118293049477) (lf 95118293049477)) (lf 106114751783057) (lf 12396716465226540220432) (lf 9445818463007429755056)) (node (lf 5838659603) (lf 16845889723) (lf 1794139) (lf 141304224686273)) (node (lf 6509830161) (lf 292768064666468384) (lf 15101321377) (lf 3260747))) (node (node (node (lf 10000343173) (lf 100067638165556) (lf 10000343173) (lf 10000343173)) (lf 7315267629) (lf 1925325) (lf 9298240007368015970476)) (node (node (lf 97317584773257) (lf 15772319828) (lf 97317584773257) (lf 97317584773257)) (lf 3959857203) (lf 1728595) (lf 1859763)) (node (lf 2214764553) (lf 103916399665309) (lf 15101239501) (lf 3211529)) (node (lf 55528894275589) (lf 1153027620231053472) (lf 468429893160960036) (lf 3187075))) (node (node (node (lf 4764917767) (lf 13087719478) (lf 4764917767) (lf 4764917767)) (lf 7449485359) (lf 15906513101) (lf 132507191861423)) (node (node (lf 14161207443) (lf 131956428636256) (lf 14161207443) (lf 14161207443)) (lf 29140413874196) (lf 5704925252) (lf 17114816699)) (node (lf 88521223397525) (lf 9298010295745849426076) (lf 53332690034775) (lf 3260711)) (node (lf 1368103) (lf 11953940561512599404548) (lf 131407143297191) (lf 16912613392))) (node (node (node (lf 1188959098322862084) (lf 125357211287616) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 16040452239) (lf 14966972615) (lf 508966138500743216)) (node (node (lf 46732801122309) (lf 2064491) (lf 46732801122309) (lf 46732801122309)) (lf 135801968320663) (lf 119311441748119) (lf 141304358887615)) (node (lf 270365) (lf 69823216672815) (lf 123710025195735) (lf 3309885)) (node (lf 1035923583082487942) (lf 14430101703) (lf 16175145191) (lf 131951865233436)))) (node (node (node (node (lf 1597575) (lf 1376323) (lf 1597575) (lf 1597575)) (lf 876603) (lf 1044949476048404616) (lf 13429734148749317144620)) (node (node (lf 113809185431687) (lf 1925315) (lf 113809185431687) (lf 113809185431687)) (lf 132503030833321) (lf 14027448465) (lf 811091)) (node (lf 3691175943) (lf 35738222026805) (lf 6107586587) (lf 1157564758318907584)) (node (lf 123705863938193) (lf 35738289045536) (lf 1859683) (lf 3293521))) (node (node (node (lf 11074117765) (lf 116560312827956) (lf 11074117765) (lf 11074117765)) (lf 11879686309) (lf 1794243) (lf 62129856897103)) (node (node (lf 7674638256168252850316) (lf 123159664394326) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 92484965266054652776169490) (lf 6107619411) (lf 17114783959)) (node (lf 1476558856) (lf 106115557138589) (lf 15101173917) (lf 3244301)) (node (lf 95119098552453) (lf 581699) (lf 1044961022799544484) (lf 11275468816))) (node (node (node (lf 10134560903) (lf 125356540198966) (lf 10134560903) (lf 10134560903)) (lf 4228243471) (lf 15906480269) (lf 9372026984762366017742)) (node (node (lf 1946329107) (lf 15301697636) (lf 1946329107) (lf 1946329107)) (lf 103366241173652) (lf 119311307530389) (lf 17249050861)) (node (lf 6936696433977169445004) (lf 4362592315) (lf 69825498701911) (lf 3195179)) (node (lf 10847144912193109418018) (lf 15369674949) (lf 8781695141208057757862) (lf 98966515908636))) (node (node (node (lf 92918464454789) (lf 131954281152576) (lf 92918464454789) (lf 92918464454789)) (lf 62126769446959) (lf 14966972559) (lf 132507192074449)) (node (node (lf 117110136283283) (lf 16913399920) (lf 117110136283283) (lf 117110136283283)) (lf 1107986125593821334) (lf 118211661586583) (lf 9445881521099734106302)) (node (lf 532513) (lf 140200686117051) (lf 140202833862863) (lf 3227973)) (node (lf 128104447402149) (lf 14430036103) (lf 132506789388457) (lf 12080021539)))) (node (node (node (node (lf 1409359877) (lf 15033761888) (lf 1409359877) (lf 1409359877)) (lf 1925293) (lf 647245) (lf 132507057823949)) (node (node (lf 113261375774854) (lf 2064579) (lf 113261375774854) (lf 113261375774854)) (lf 106114751733905) (lf 16174948557) (lf 2056439)) (node (lf 47832446984211) (lf 35738221977629) (lf 14967070931) (lf 3195139)) (node (lf 123156108116112) (lf 106115691323553) (lf 1053968771944571074) (lf 3318163))) (node (node (node (lf 7231862348606289805445) (lf 126455917625396) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11611185293) (lf 5436448837) (lf 69826438291535)) (node (node (lf 1543675923) (lf 15772336214) (lf 1543675923) (lf 1543675923)) (lf 12550856883) (lf 14698586323) (lf 16577650871)) (node (lf 120407060603027) (lf 139101174472861) (lf 16980287645) (lf 3178789)) (node (lf 125905424130181) (lf 1630403) (lf 61029942616135) (lf 13087408144))) (node (node (node (lf 11208351879) (lf 131953610063926) (lf 11208351879) (lf 11208351879)) (lf 12819243183) (lf 7449747535) (lf 9372022478413690945710)) (node (node (lf 1946329093) (lf 139653278580836) (lf 1946329093) (lf 1946329093)) (lf 1499191) (lf 14295802005) (lf 1153060609606910140)) (node (lf 6375612431) (lf 69823350956087) (lf 8523620447) (lf 3326251)) (node (lf 127005338443943) (lf 125908377182341) (lf 1908841) (lf 13087506460))) (node (node (node (lf 756683911430455428) (lf 14228676692) (lf 756683911430455428) (lf 756683911430455428)) (lf 62125695672337) (lf 62128917192783) (lf 141303419314385)) (node (lf 117110136283269) (lf 4228358203) (lf 9076770979996205891734) (lf 9408965512754617893054)) (node (lf 6510092321) (lf 140200551866551) (lf 1144037465621479630) (lf 3211591)) (node (lf 128104984289445) (lf 8486466157489704943750) (lf 1925227) (lf 14227767331))))) (node (node (node (node (node (lf 155655) (lf 1925155) (lf 155655) (lf 155655)) (lf 1044928033423917192) (lf 15638143175) (lf 1941739)) (node (node (lf 95117487743109) (lf 15301640259) (lf 95117487743109) (lf 95117487743109)) (lf 106114751783081) (lf 62127843418129) (lf 8892402629997261095088)) (node (lf 1237015) (lf 12685107379) (lf 15101272279) (lf 141304358904001)) (node (lf 53328528777233) (lf 1581121) (lf 6510329888) (lf 3162443))) (node (node (node (lf 4630683653) (lf 16107503728) (lf 4630683653) (lf 4630683653)) (lf 1417261) (lf 1695949) (lf 139104127590605)) (node (node (lf 1771031555610981269512) (lf 125358553464916) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 8855301943827497320592) (lf 15101206673) (lf 2056403)) (node (lf 100065692762246) (lf 106115557187765) (lf 16980336853) (lf 3326211)) (node (lf 811043) (lf 1153027620231151792) (lf 59930162274341) (lf 3285391))) (node (node (node (lf 4764803079) (lf 139650057355316) (lf 4764803079) (lf 4764803079)) (lf 1433647) (lf 486432745389064204) (lf 132507192058031)) (node (node (lf 14161191059) (lf 126458870415456) (lf 14161191059) (lf 14161191059)) (lf 33538661720085) (lf 8043744303020015894674) (lf 16980599003)) (node (lf 144131132739452940) (lf 7084401006900703232156) (lf 1135026967093543068) (lf 3162407)) (node (lf 1026915284316102788) (lf 46734412128261) (lf 468430992672604198) (lf 126453501706256))) (node (node (node (lf 1122313) (lf 116561118134336) (lf 1122313) (lf 1122313)) (lf 16040452263) (lf 14027448519) (lf 508967238281003088)) (node (node (lf 5704687637) (lf 139653412798566) (lf 5704687637) (lf 5704687637)) (lf 105015642841239) (lf 51682885648406) (lf 69827176546366)) (node (lf 423355958903881742) (lf 69823216705591) (lf 6376054863) (lf 3277107)) (node (lf 127005875364007) (lf 12027736550504854511682) (lf 132506789404901) (lf 126454307012636)))) (node (node (node (node (lf 1204357) (lf 12080971828) (lf 1204357) (lf 1204357)) (lf 876589) (lf 14564237449) (lf 1941613)) (node (node (lf 112711552835717) (lf 876611) (lf 112711552835717) (lf 112711552835717)) (lf 132504104607919) (lf 12396716473473078771728) (lf 1007715)) (node (lf 188423) (lf 16845856923) (lf 6376087635) (lf 141304224555201)) (node (lf 6510092321) (lf 35738289143856) (lf 15101272225) (lf 3293515))) (node (node (node (lf 11074084997) (lf 105565196386356) (lf 11074084997) (lf 11074084997)) (lf 4094009381) (lf 1695939) (lf 9298226494919463764140)) (node (node (lf 6493974569610265067656) (lf 131955623329876) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3557187603) (lf 5839167571) (lf 1728691)) (node (lf 17593662603272) (lf 139100906021045) (lf 16980386005) (lf 3227913)) (node (lf 10773132750418740527108) (lf 1153027620096835744) (lf 130307766132933) (lf 3219847))) (node (node (node (lf 4765048839) (lf 116560447045686) (lf 4765048839) (lf 4765048839)) (lf 4228243495) (lf 1679557) (lf 140203773452495)) (node (node (lf 14161240211) (lf 16913268832) (lf 14161240211) (lf 14161240211)) (lf 32988905898004) (lf 5704925204) (lf 16846119099)) (node (lf 88521223397517) (lf 9298023808193998979228) (lf 69825498701915) (lf 3309863)) (node (lf 56628540203047) (lf 14295867589) (lf 135805189808295) (lf 139647641436176))) (node (node (node (lf 92918464454791) (lf 126456722931776) (lf 92918464454791) (lf 92918464454791)) (lf 8781505959783715618958) (lf 16040714439) (lf 132507192107241)) (node (node (lf 83418980840616371454885892) (lf 2064619) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 855784546461073558) (lf 122610110881991) (lf 141304358756543)) (node (lf 4362346525) (lf 8523341879) (lf 140202833862875) (lf 3350935)) (node (lf 1035927981531652230) (lf 15503843527) (lf 132506789404841) (lf 16912711708)))) (node (node (node (node (lf 1597587) (lf 1597608) (lf 1597587) (lf 1597587)) (lf 10994736881380318609442) (lf 1044953874094915720) (lf 13429734148749316948012)) (node (node (lf 113811198713999) (lf 16107044931) (lf 113811198713999) (lf 113811198713999)) (lf 106114751766673) (lf 132506252353743) (lf 811059)) (node (lf 5838659591) (lf 35738222026781) (lf 549490837693284378) (lf 1157563658807279808)) (node (lf 123708011454621) (lf 35738154827808) (lf 6913040483) (lf 3342673))) (node (node (node (lf 11074183301) (lf 117659824472116) (lf 11074183301) (lf 11074183301)) (lf 12685025453) (lf 1925339) (lf 62129856897071)) (node (node (lf 7674638256168252850312) (lf 125358687682646) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12282405043) (lf 5839151123) (lf 17114783927)) (node (lf 2147663880) (lf 139101174472885) (lf 16980385949) (lf 3293453)) (node (lf 125905692598437) (lf 680003) (lf 1062975421309026468) (lf 98965710602256))) (node (node (node (lf 11208302727) (lf 126456051843126) (lf 11208302727) (lf 11208302727)) (lf 7449600047) (lf 1695823) (lf 9372026984762366017710)) (node (node (lf 3556941843) (lf 15772450916) (lf 3556941843) (lf 3556941843)) (lf 99517749035156) (lf 14295916741) (lf 141304224653501)) (node (lf 4228128795) (lf 69823350956091) (lf 6510338135) (lf 3244331)) (node (lf 10847144907794593103878) (lf 14295801989) (lf 9076843046387410583718) (lf 100066027552796))) (node (node (node (lf 9731907717) (lf 16913006656) (lf 9731907717) (lf 9731907717)) (lf 62125695688721) (lf 16040714383) (lf 141303419363505)) (node (node (lf 99516339626117) (lf 139654083887216) (lf 99516339626117) (lf 99516339626117)) (lf 1107989974220062870) (lf 9076798002144061571270) (lf 9445881521099733975230)) (node (lf 794657) (lf 106115691372719) (lf 140202699612375) (lf 3293509)) (node (lf 97318121824393) (lf 15503777927) (lf 15638241449) (lf 12214255651)))) (node (node (node (node (lf 2483101701) (lf 15302197348) (lf 2483101701) (lf 2483101701)) (lf 1532079) (lf 745549) (lf 132507057823917)) (node (node (lf 1187857) (lf 17046683715) (lf 1187857) (lf 1187857)) (lf 132504104607913) (lf 14027432081) (lf 2023651)) (node (lf 5838921751) (lf 35738221912093) (lf 14698569883) (lf 3227907)) (node (lf 123158188531868) (lf 141300197744817) (lf 1876069) (lf 3342691))) (node (node (node (lf 1105927) (lf 12080472116) (lf 1105927) (lf 1105927)) (lf 15906218149) (lf 7315529805) (lf 69826438291503)) (node (node (lf 3422724115) (lf 131955757547606) (lf 3422724115) (lf 3422724115)) (lf 12282388627) (lf 14295916691) (lf 2056315)) (node (lf 119857237680274) (lf 103915996946589) (lf 16980222109) (lf 3195173)) (node (lf 99517413499013) (lf 1728707) (lf 61029808365607) (lf 116557896908816))) (node (node (node (lf 11208417415) (lf 16912924726) (lf 11208417415) (lf 11208417415)) (lf 11879702671) (lf 6375989319) (lf 1974385)) (node (node (lf 3557007381) (lf 15435915366) (lf 3557007381) (lf 3557007381)) (lf 34088551858214) (lf 972894631594852500) (lf 2089087)) (node (lf 6375858209) (lf 4362592303) (lf 69825364451415) (lf 3178801)) (node (lf 100616656707719) (lf 8412670172895966150788) (lf 62129454243941) (lf 116558702215196))) (node (node (node (lf 15944059559941) (lf 14362001475) (lf 15944059559941) (lf 15944059559941)) (lf 62126769446929) (lf 53331750412305) (lf 141303419314353)) (node (lf 810733704834072708) (lf 4094124083) (lf 9076798002144061472918) (lf 141304359002353)) (node (lf 2214830097) (lf 140200551833775) (lf 1843297) (lf 3227975)) (node (lf 128104984289417) (lf 15637995717) (lf 893035) (lf 14362001443))))) (node (node (node (node (node (lf 548883) (lf 16107044899) (lf 548883) (lf 548883)) (lf 1044931881915957384) (lf 14564253833) (lf 1958123)) (node (node (lf 95118293082253) (lf 15302418532) (lf 95118293082253) (lf 95118293082253)) (lf 97318524493969) (lf 62128917192721) (lf 9445818464107209818288)) (node (lf 188435) (lf 16845873339) (lf 15101272277) (lf 141304358772929)) (node (lf 53330676293661) (lf 35738356260913) (lf 53332622835744) (lf 3195211))) (node (node (node (lf 4630814725) (lf 2064552) (lf 4630814725) (lf 4630814725)) (lf 3288703013) (lf 1679555) (lf 139104127590573)) (node (node (lf 2951695233922430500872) (lf 126458065109076) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 1466419) (lf 16174948497) (lf 2056371)) (node (lf 117657878806662) (lf 106115557187741) (lf 14698586269) (lf 3350935)) (node (lf 1351717) (lf 1153027620231151776) (lf 486445941139456068) (lf 3342703))) (node (node (node (lf 1543626759) (lf 105565330604086) (lf 1543626759) (lf 1543626759)) (lf 3288719399) (lf 14027432133) (lf 140203907735759)) (node (node (lf 10403111059) (lf 15033262176) (lf 10403111059) (lf 10403111059)) (lf 32988906012708) (lf 1744981) (lf 16980598971)) (node (lf 270233571774644244) (lf 9298023808194401697948) (lf 1135030265628426396) (lf 3211559)) (node (lf 1026919682362613892) (lf 55531042021381) (lf 495453140528185382) (lf 9664552976))) (node (node (node (lf 1140924423) (lf 117660629778496) (lf 1140924423) (lf 1140924423)) (lf 12819226767) (lf 14966989007) (lf 508967238281003056)) (node (node (lf 46731190509573) (lf 16107044971) (lf 46731190509573) (lf 46731190509573)) (lf 100617327796375) (lf 47834259308566) (lf 69827176415294)) (node (lf 423372451980951566) (lf 8523341883) (lf 8523604055) (lf 3309875)) (node (lf 127005875298439) (lf 12027664488512300269574) (lf 15638257893) (lf 10469859356)))) (node (node (node (node (lf 1597573) (lf 12215189558) (lf 1597573) (lf 1597573)) (lf 483375) (lf 1044953874766020804) (lf 62129722662989)) (node (node (lf 918820095555379332) (lf 1925187) (lf 918820095555379332) (lf 918820095555379332)) (lf 106114751766697) (lf 15101206735) (lf 1007699)) (node (lf 450583) (lf 9224227824150620029082) (lf 8255168603) (lf 141303419248833)) (node (lf 53330676293649) (lf 35738289143840) (lf 17248821409) (lf 3342667))) (node (node (node (lf 13221568645) (lf 12080144436) (lf 13221568645) (lf 13221568645)) (lf 7315234853) (lf 1794255) (lf 1957999)) (node (node (lf 7674566190327676371080) (lf 16913170516) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3959873587) (lf 6107603027) (lf 1126035161941164210)) (node (lf 17593662603272) (lf 139100906021021) (lf 15101239453) (lf 3293449)) (node (lf 10773348923200854310916) (lf 1597507) (lf 1062977070778040516) (lf 85771570872336))) (node (node (node (lf 2582715319200744800263) (lf 117659958689846) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 3154436111) (lf 15906480325) (lf 140203773452463)) (node (node (lf 7748434236364146507923) (lf 139653010145376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103915996881045) (lf 46734747664404) (lf 9372081034554964132026)) (node (lf 10805813397) (lf 1564735) (lf 6510338139) (lf 3326247)) (node (lf 56628540137479) (lf 15369609413) (lf 9076870068535266394310) (lf 10469269532))) (node (node (node (lf 9731907719) (lf 12885778496) (lf 9731907719) (lf 9731907719)) (lf 1450033) (lf 13893165199) (lf 132507192107217)) (node (node (lf 99516339626131) (lf 17046683755) (lf 99516339626131) (lf 99516339626131)) (lf 1107989974220161190) (lf 122610110881943) (lf 140203773386943)) (node (lf 6509830173) (lf 8523341871) (lf 123710025162959) (lf 3178821)) (node (lf 97318121824421) (lf 13893165191) (lf 15638257833) (lf 139648446742556)))) (node (node (node (node (lf 106662426886276) (lf 14228455508) (lf 106662426886276) (lf 106662426886276)) (lf 1433773) (lf 1044953874766020744) (lf 13429720636300764741676)) (node (node (lf 95667176464518) (lf 16107724912) (lf 95667176464518) (lf 95667176464518)) (lf 132504104607917) (lf 123709085573265) (lf 679987)) (node (lf 5838921751) (lf 33539064504349) (lf 1827035) (lf 3162371)) (node (lf 123708011454609) (lf 106115691421873) (lf 106993846205060452603936802) (lf 3277139))) (node (node (node (lf 13221666949) (lf 123157382692916) (lf 13221666949) (lf 13221666949)) (lf 15906250925) (lf 1053962173398220994) (lf 69826572574799)) (node (node (lf 7674638256168252833928) (lf 126458199326806) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550840499) (lf 102157552558725185994768402) (lf 16577781975)) (node (lf 2147647496) (lf 106115557073053) (lf 16980287693) (lf 3277077)) (node (lf 99517145063557) (lf 811075) (lf 1062977070777794724) (lf 100065222246416))) (node (node (node (lf 13355786375) (lf 12214689846) (lf 13355786375) (lf 13355786375)) (lf 4058562945784431820814) (lf 5436465223) (lf 8855513644349823500462)) (node (node (lf 5704425491) (lf 131956697071716) (lf 5704425491) (lf 5704425491)) (lf 846776247694688404) (lf 117112149942421) (lf 17249050813)) (node (lf 6375612439) (lf 35738356211759) (lf 69825498701903) (lf 3260715)) (node (lf 100617059377319) (lf 15369543813) (lf 9076870068535266164902) (lf 105563585773596))) (node (node (node (lf 11342520453) (lf 139650862661696) (lf 11342520453) (lf 11342520453)) (lf 35737416605713) (lf 8781650092566125265038) (lf 141303419347121)) (node (node (lf 117108525670533) (lf 17047715966) (lf 117108525670533) (lf 117108525670533)) (lf 9076653868811560468630) (lf 8191327264458147414166) (lf 9445881521099197104318)) (node (lf 4362346513) (lf 140200686117047) (lf 140202699579599) (lf 3342661)) (node (lf 128104984289447) (lf 127008023109831) (lf 16175145129) (lf 12885426211)))) (node (node (node (node (lf 4630585349) (lf 15436415078) (lf 4630585349) (lf 4630585349)) (lf 1925295) (lf 876621) (lf 139104396091597)) (node (node (lf 26940249612297) (lf 17047249022) (lf 26940249612297) (lf 26940249612297)) (lf 132503030800529) (lf 132506252353741) (lf 2023635)) (node (lf 47832446984199) (lf 33538661785629) (lf 15101288661) (lf 3252619)) (node (lf 303139) (lf 106115557105825) (lf 59930162520101) (lf 3178861))) (node (node (node (lf 1006706695) (lf 15772057652) (lf 1006706695) (lf 1006706695)) (lf 15906349229) (lf 5436448781) (lf 110621361578709332567638062)) (node (node (lf 5570207763) (lf 16913186902) (lf 5570207763) (lf 5570207763)) (lf 12550824083) (lf 14698602707) (lf 8523833435)) (node (lf 119859250954395) (lf 139100905971885) (lf 1008926177527169180) (lf 3227941)) (node (lf 125906229502117) (lf 1859779) (lf 61029808136231) (lf 117657408552976))) (node (node (node (lf 13355901063) (lf 139650191573046) (lf 13355901063) (lf 13355901063)) (lf 16040468655) (lf 7449731143) (lf 62129856946257)) (node (node (lf 5704491029) (lf 15772467302) (lf 5704491029) (lf 5704491029)) (lf 34088551858198) (lf 1761367) (lf 69827243663423)) (node (lf 6375563287) (lf 69823350956079) (lf 6376087639) (lf 3211569)) (node (lf 127005875314855) (lf 1630279) (lf 7047274597) (lf 117658213859356))) (node (node (node (lf 42333143965709) (lf 14362894422) (lf 42333143965709) (lf 42333143965709)) (lf 11215908654132681342992) (lf 62127843434513) (lf 141303419117745)) (node (lf 954848892909928580) (lf 8254890043) (lf 9076798001593970114710) (lf 141304359002337)) (node (lf 4362346525) (lf 864796144299327662) (lf 53332689952801) (lf 3260743)) (node (lf 792726454291169416) (lf 13356277897) (lf 909419) (lf 15033172003))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23e60b68359071d 0x23ee42a85e110b5 0xbb617686a105e9 0x146c17b84f10af1) (w 0xad417842f58d5a 0x3d40db82d891fb 0x240625684e491ff 0x240e1b983790445)) (q (w 0x104a482c68f0dcd 0x39416449078bde 0x13d2485c2a91213 0x4c2486c6b30aee) (w 0x1cec0d7490f81ca 0x244600487170e32 0x244e35086ab0ba1 0x1b9248ac1170261))) (q (q (w 0x1a9437849178c62 0x1a4416f49198d3e 0x139248ec6e71237 0xaa416f491f8d2e) (w 0x13e2491c11d1243 0x47427349258d66 0x4742b384e4924f 0x1a7c27e4929895a)) (q (w 0x15bc1f584f789ee 0x24ae1ea84dc89fb 0x374164492d81f6 0x1d2e3d2874a925f) (w 0x210442186191071 0x24ce2ca85c09263 0x16ba49ac5e10cd1 0x17d42d749378c32)))) (q (q (q (w 0x1adc0ef85d49273 0x21b4423893b87e2 0x175249ec8671022 0x17bc436493f87e2) (w 0x13ea49ec811127a 0x1a3c371494187e2 0x251625684ce9287 0x1b9a4a3c6c30db5)) (q (w 0x177c461494986b6 0x25360d882229297 0x88a4a7c6a105a5 0xaa41654951851e) (w 0x94c12782dc92a7 0x94e14e83ac849f 0x1e324aac34f0725 0x85421187590f36))) (q (q (w 0x2566324822292af 0xb4a4adc1dd05e5 0x257e079895d8572 0x5a4b0c29d0749) (w 0x1c9c3ad496387e6 0x1ad4178475b842a 0x259e48284e292cb 0xcd40d889030749)) (q (w 0x25ae31886e892d3 0x105a4b6c2b505a5 0x88a4b7c415088e 0xaf400b49718466) (w 0x77c35c85d692e7 0x25de1a082d292eb 0x88a4bcc1d705d9 0xeec4b1497b86f6))))) (q (q (q (q (w 0x25f635f86e692c7 0x25fe34f86ad05e5 0x8524c0c697099d 0x78410347598eb2) (w 0x11b432d49838bde 0x261e3878688930b 0xbca4c4c44f0d01 0x77c35c83f512e6)) (q (w 0x262e31786e892e7 0x8224c6c6910595 0x1a2a4c7c28f0362 0x13924c8c6210526) (w 0x1aec1794993920a 0x25de15a8976932b 0x265e2fb829d040d 0x266623c80650831))) (q (q (w 0x16ca4cdc35b05b9 0x1b34357499d87a6 0x267e34b82c88d9b 0x5ec4d0c3610725) (w 0x269636186f09347 0x1d544d3c7a90e39 0x8f431549a98012 0x88a4d5c5af0b66)) (q (w 0x1e224d6c32d067e 0x269e2118009134e 0xb1a4a6c94d05a9 0x1ea43c449af8552) (w 0x26ce34685a89363 0x138a4dac2b505a9 0x63c2c449b78aa6 0x26ee03982089373)))) (q (q (q (w 0x16ba4dec55b0b0d 0xd6c1c949bf8c4a 0xafc36386ae9383 0x271634a82dc9387) (w 0x88a4e3c2a905b9 0x26a4e4c32f0686 0x156c37349cb84c6 0x1c963938724939b)) (q (w 0x1c9e26586930b4d 0x16ba4e7c2bb0d5d 0x25724e8c4cb0782 0xaec111495d81de) (w 0x275607a897693a7 0x1aba4ebc35b138d 0x3a426649d98d8a 0x27761b883a693b7))) (q (q (w 0x1a024efc18d0b09 0x18b44f0c689046e 0x1b2c11149e38d02 0x279e243858693cb) (w 0x16224f4c0df0fa5 0x1c7400449eb88f2 0x12b4266471d8e3e 0x98412c83a48e3f)) (q (w 0x27be34b84cc93db 0x112c31649f18596 0x1b324f9c6830d12 0x41409849f5897e) (w 0x7944e982f093ef 0x27ee06884d093f3 0x1aba4fec2b505a1 0x76c11149ff8616)))))) (q (q (q (q (q (w 0x280e07289529403 0x27f24d4c9a90429 0x1d5410a4a05837e 0x1e263c484228eab) (w 0x88a503c3250445 0x1f5c195c33d0656 0xc1c4a64a0990e2 0x4c24a6c60b0d4e)) (q (w 0x13044e14a0b821e 0x283e4c082ca941b 0xb4a508c0df0fd5 0x3941654a138472) (w 0x285e087890e942b 0x25224f4c0e513d1 0x266e4cd8a198d22 0x16c250dc175142d))) (q (q (w 0x6043eb4a1d8c4e 0x1a443734a1f831a 0x1c6438b80089443 0x1c6606882d28e2f) (w 0xe8a511c0cb0d5d 0x6042c24a258622 0x28a61bb86f2944f 0x2792515c10509d1)) (q (w 0x68c50a49e58c16 0x43c1704a2d833e 0x28c62a48584945f 0x2042519c1130269) (w 0x3440984a3583be 0x28e61ac82e2946f 0x1b8a51dc6c30de5 0xaa41704a3d8d22)))) (q (q (q (w 0x29062aa88c0947f 0x4da521c3db0b65 0x15542c34a4581c2 0x292606a8130948f) (w 0x292e25e82bd0d5d 0x1c7a51aca35108d 0xd644e34a4d81d2 0x294606884cc949f)) (q (w 0x1612503c331140d 0x32c2624a538ab6 0xd1c10c834c94ab 0xd3634784ce868f) (w 0x16a252bc4b909b9 0x112c3414a598d2a 0x2954357444b8d12 0x182c21a86091126))) (q (q (w 0x139c34985c094ab 0x297606f87d494b7 0x1b6c353823305a1 0x18c43714a5f846e) (w 0x85c10c838094c3 0x34005812694c7 0x299e327822294cb 0x13d2534c56f09e9)) (q (w 0x13ea535c4bf0ad6 0x1aec0908a6d8982 0xddc2b886f494df 0x23b45034a718d76) (w 0xcdc1114a73866a 0x1eb43b84a75864e 0xadc0e282d08ee3 0x1841794a778432))))) (q (q (q (q (w 0x11b432c4a7980be 0x29f634985c494f7 0x170a53fc5990ba1 0xa341d54a818396) (w 0xeb41ba8a749507 0x29d44ee4a858756 0x2a1414b828d0446 0x2a1e34685c093bb)) (q (w 0x1642544c60d0db5 0x1762545c4950ade 0x159c47b4a8d87be 0xbca548c8bf151f) (w 0x4141784a93820a 0xdd414b8222952b 0x2a5e1d383ad06e2 0x139a54cc1e505dd))) (q (q (w 0xdc41114a7d94fa 0x1ad41bb82ee9537 0xac01682d8953b 0x2a8631785ce953f) (w 0x7a2538c70714e1 0x2a8e13082e900ba 0x23b2552c6190db5 0x34416c4aa78db6)) (q (w 0x25c612d89709553 0x2402555c0570ba9 0x1aac1684aad8ace 0x2ac635885d4955f) (w 0x1a22559c6ab05a9 0x24255ac5f10946 0x1c94004409188a6 0x2ade2b884f68e4b)))) (q (q (q (w 0xbca55cc28d140d 0xdd45034abb83ce 0xe0255ec3ad0756 0xdf44bd4abf8606) (w 0x2b060e082d492f7 0x1bcc561c26505dd 0x2b1635a86c306fa 0xad447e826105e5)) (q (w 0x1a6c3638223158f 0x2b2e2ca85c29593 0x23f254cc6b91531 0x2b1c55f4acd8d72) (w 0xfd420b4abf91fa 0x284e50982d4959f 0xbb2568c5711249 0x199a569c1cb069e))) (q (q (w 0xd3c1774ad58c62 0x2b664bd88fc95af 0x171256dc4a9016d 0x2afc1694add8b2a) (w 0x1ad456c4abf856a 0xddc35a88fc95b3 0xad456289ac95bf 0x2b8e4f286f295c3)) (q (w 0xb5426e83d30389 0x15402d80ac95cb 0x4400580fe815b 0xce4194822295cf) (w 0x2a861ef8aa095d3 0x2bae10b821d0695 0x2bb6574825f1475 0x173a577c6a70de5))))))) (q (q (q (q (q (q (w 0x19244f24af18b32 0x1dca579c6f90dea 0x1dce1e584231362 0x26c655e8ab9152d) (w 0x2ae619882970759 0x1bde37b869b0df1 0x1b3a02dc05b1395 0x181c32d46cf8c16)) (q (w 0x194e30386528cb7 0x195a1fdc3bb07f5 0x181c32a46578c0e 0x166e1df859a8cab) (w 0xf72262c3bd0989 0x141427e43dd8772 0x1966303865889fb 0x18aa314c6050c51))) (q (q (w 0x1814316462b8c0a 0x1be630389848c5b 0x185a4c2c60714f5 0x17f430a46178bfa) (w 0x184e2fe86128c2b 0x74a0e8c1a103a1 0x6840ea41d38342 0xace0d182b283ab)) (q (w 0xf2a25bc3b5096d 0xecc1f343cb8762 0xf961d983e487cf 0x6b21f4c3b307d1) (w 0x17fc31f41ad833e 0xf261d883c88c7f 0x6ba2cbc6010b2d 0x1c44c141af833e)))) (q (q (q (w 0x272e08e8a389307 0xbd252fc33f14bd 0x1ae44fc42f58d3e 0x25ce1dd897293f3) (w 0x24421d0c3a115d9 0x1c8c0044911833e 0x1c6e38d80088e47 0x852004c7210011)) (q (w 0x1d4c10a47218ea2 0x8563ab82148ea3 0xaca3a9c7650565 0x1e1421142b38ece) (w 0x1d963c384228eaf 0x108a3b3c78b0845 0x1e3c21147858f1a 0x1e1e3cb84b68847))) (q (q (w 0x165a25bc799096d 0x1eac3a245978f3a 0x1de63d587788e8b 0x1d5a390c7ab0e41) (w 0x1eb439e47578f56 0x1c6e3d6871a8e7b 0x1d923a8c7ad0ea1 0x1ea439647658f5a)) (q (w 0x1cfe3d4873e8e5b 0x1df23a4c7a90e91 0x1e943a0477d8f52 0x1dfe3d2877e8e83) (w 0x852004c7a50011 0x1e943b342158f4a 0x1cbe3cd872e8ecf 0x1ce239ac79b0e69))))) (q (q (q (q (w 0x1e6c3ba47398f36 0x1e063cd87808eeb 0x1c8a3c5c79b0f25 0x1e6c3c247238f36) (w 0x1d3e3b6874e8f0b 0x1d8a398c76d0e61 0x224c00b47638eda 0x10b621680168edb)) (q (w 0x5a1dec3bd002d 0x1fe400b43b98772 0x1e3e44880168f1b 0x5a1d7c3af002d) (w 0xefc00b43bb8776 0x109e2138016877f 0x5a219c433002d 0x221c00b4793902a))) (q (q (w 0x1e6643d80168f2f 0x5a3cdc863002d 0x227c00b479d9136 0x1ea644b80168f4b) (w 0x5a3d5c87f002d 0x222c00b47ad9096 0x205644180168ff3 0x5a418c831002d)) (q (w 0x1f6c00b47bb8f76 0x5600a8436802f 0x10da007c00f086d 0x6942cb40138026) (w 0x165e4fc82ec886f 0xb2a1d0c3970741 0xd6449147db8d2a 0x218e18d87ec9097)))) (q (q (q (w 0x21ee15682ab1351 0x128c2f883d30831 0x128c1eb841890ff 0x47416f48838be2) (w 0x1ae42ea488786b2 0x4a448c1df1117 0xb4a449c56d0ae6 0x1a9c3658a130692)) (q (w 0x225e15482c88693 0x6e444dc2b905a9 0x26a64bd8964913f 0xe524fcc361071d) (w 0x17dc20b4a7b8636 0xc6c4fc4abd8946 0x8ac220895695db 0x2bd62d485ab0bfa))) (q (q (w 0x269437a826906fd 0x18c441d4af78d86 0xd6442f4af99082 0x9f41c94afb86c2) (w 0x2bfe0db82d495fb 0x178c41c4b01856a 0x178c47a4b039082 0x178c42d4b0591b6)) (q (w 0x178c4794b0790a6 0x178c4564b0991b2 0x178c4704b0b914a 0x7741de4b0d8bbe) (w 0xc6c47c4b0f92fe 0x2c4e0ef85d09623 0x2ba41d083790755 0xa2c14a8a9a8743)))))) (q (q (q (q (q (w 0xeaa14ac3ad074e 0x2ba41458b1586ea 0xe841d3428b852a 0x48c05682f2852b) (w 0xa9c16f40ad8d76 0x2c5e01a82d08743 0x269a53bca77056e 0x13424d3c4b1095e)) (q (w 0x69c2d54b1981be 0x132c068869305b2 0x8f43144b1b89a2 0x1b6c1688b1d88a2) (w 0xb2258fc69b0d42 0x1b0c37a4b219302 0xe8608783a09647 0x29de15b8a7705a5))) (q (q (w 0x1b92592c1090e39 0x15344be49b39366 0x11ec2408422964f 0x2cae2a785849653) (w 0x2cb631785490de1 0x24761b6810f1239 0x2cbe2fe85ff0ccd 0x185a598c0df0999)) (q (w 0xb7a3d0c7850f42 0x2cd60848b338562 0x161259bc16913ed 0x1acc5914b398a9a) (w 0x35c08381309677 0x2cfe2288628967b 0x199a5a0c69705bd 0x1da25a1c62f0c22)))) (q (q (q (w 0x1cda191c323042a 0x156c37440098012 0x3ec1d7473786da 0xfbc2084b4581e6) (w 0x2d261f5890c968f 0x17025a5c0d30e45 0x1e6a5a6c5950c62 0x2d3e0078013002a)) (q (w 0xb725a8c083016d 0x41427c4b538d22 0x3c00987a496ab 0x1d405b4b5791e2) (w 0x1c045914b598106 0x2d76240858896b7 0x20025afc3670dcd 0x2d860cf81a50b52))) (q (q (w 0x1e92592c1131649 0x43c16f4b638246 0xea61a783a896cb 0x1b925b3c6b30df5) (w 0x132a5b4c2490496 0x1ba25b5c3b50762 0x251a5b6c2490496 0x2d4c5b44b6f8e02)) (q (w 0x1e425a9c249048e 0x122e2458b718eae 0x2dce35b83f109e9 0x1dda30ac22b0c29) (w 0xec401283c90e4a 0x12e428184f896eb 0x2de637e89a496ef 0x26b25bdc6010b51))))) (q (q (q (q (w 0x2bca5bec60704ca 0x1c141bb83a50662 0x2e0634a85c496ff 0x2e0e09181210f39) (w 0x2e16124824705c5 0x1712004c00901d9 0x91c56540ed8096 0x16542d44b878496)) (q (w 0x13441e189a69713 0x17025c5cb6b099a 0x1fb25c6c45d08c6 0x25b25c7c3350666) (w 0x1240764b91866a 0x2e4e320868881db 0x251a5cac5950b4d 0xcd44fe4b97866a))) (q (q (w 0x2e6e1bb83a49733 0x2174423870b10b5 0x22543858860973b 0x1d6c3d14b9f9132) (w 0x1b8a30ac5fd0c2a 0x1b9a5d0c6030bfe 0x21ca5d1c3550d82 0x23d25d2c6fd0e02)) (q (w 0x2e9e5d288770e16 0x23cc43a870511ed 0x2e3c16c4ba7974e 0x2eae1f885ce9753) (w 0x16a25d6c59501d9 0xc441c74baf8b26 0x2dee2fe8b7a9763 0x7125d9c0390771)))) (q (q (q (w 0x4c3cb4bb58c42 0x132a5dbc00f002a 0x140c4a04bb98876 0x1aec47e4bbb8972) (w 0x2efe07d879c977b 0x2f0635986410bad 0x4145e1c54909ed 0x2d3e4388b4e978b)) (q (w 0x1c9e21d843d0e4d 0xe4a5e1c3df1785 0x18042d34bc786ba 0x1b043724bc98bfa) (w 0x2f3632389a49797 0xcfc5e7c621128d 0x2f4e00a83ba97a3 0x2f5637d8aa309fd))) (q (q (w 0x2f5e32281e50ba1 0x2bca5ecc6fd17a1 0x1ad41bb8b7f052e 0x4c3d54b7f8e0a) (w 0x2f6e45d8015001e 0x1bea5eec3750749 0x284c5724bdf8d46 0x2b9649682b901e6)) (q (w 0x1aec1f9812309f5 0x2f444bd86f497c3 0x5125f1c6c30dfa 0x286416f443f887e) (w 0x1c144818af29433 0xa344818ae297cb 0x25b2571c705052e 0x2dca5f3c33301f2)))))))) (q (q (q (q (q (q (q (w 0x13da5b9c5030972 0x19c436d4be987be 0x2fb61f8841697d7 0x1b1c36d4bef8bd6) (w 0x2fce22c858497e3 0x175a5fac55b11ed 0x188436d4bf78c8a 0x2eca5fcc223135a)) (q (w 0x15343c24bfb8026 0x15343c44bfd8aae 0xfb42eb4bff8aae 0x545ab4c018c86) (w 0xa341114b5791e2 0x2f444814c03852e 0x30160a780fe97a3 0x301e27f86a90ba9))) (q (q (w 0x2f4a604c33305b1 0x1ea25e9c3eb07e6 0x302e47480150026 0xeea606c43b0b4d) (w 0x12e44964c0f81e6 0x304e1e884189823 0x30564b783dd0829 0x7a250cc35b1431)) (q (w 0x7a62ea85cf04ca 0x103a2cdc6090b35 0x103a60bc417005e 0x3cc26e4c1987ba) (w 0x2c5e58b82d29837 0x269460ec2690cad 0x48c27b4c1f9676 0xf742084c2187e6)))) (q (q (q (w 0x309632389e29847 0xb4a613c6490de5 0x2f6a614c0f90656 0x2ed41684c2b88aa) (w 0x1a6c35086db162e 0x30b62348658976b 0x2f1a617c37f0df5 0x68c1704c3184e2)) (q (w 0xe4a619c10f0342 0x2dac43c4c35970e 0x8c39f81ac986f 0x30ee28686989873) (w 0x30f6087835905bd 0xf9a5c6cb8d0b0d 0x2fcc2c44c3f809a 0xd5c0e682dc97e7))) (q (q (w 0x310e0e782e09883 0x1d643aa8723164a 0x116c22b85c0988b 0xbba5c6cb8d188f) (w 0x30d2624c1d706fa 0x9dc1ca4c3586ba 0x312e2ac858684ef 0x2f02626c1d705dd)) (q (w 0x2f062fb83f103be 0x6b2627c57509e9 0x43c51c4c51845e 0xf1c07184d09473) (w 0x151c214854098a7 0x151e0c385848a83 0x164262ac10505d9 0x11ac1fd4c57891e))))) (q (q (q (q (w 0x316e35a8a3a98b3 0xa561bb86b50529 0xca45748c031629 0x1ae455d4c5d952e) (w 0x1ac43208ae29577 0x2aae02a8aaa95c7 0x209262fc61b0d15 0x2dba630c81d0bc6)) (q (w 0x192457483a50ce2 0x1c0414a46719476 0x318e3808a3a852b 0x13ea62ec70b18b9) (w 0x121c3354c6592fe 0x2ae448183a698cf 0x31ae08e890098d3 0x16ca5dacbb5163d))) (q (q (w 0x1dbc1e54ab39566 0x284c0e243cb8e2e 0x17844124c6d85aa 0x16c2638c81f18df) (w 0x291a639c61d037e 0x16642d84c7582f6 0x2b0e1348ac298ef 0x19c263cc4b909f5)) (q (w 0x2bbc54e4c7b97a2 0x7aa63ec1e50c9e 0x5d42c24c7f80ba 0x30402e87929903) (w 0xe92641c2f105de 0x2b0c4f24c85846e 0x321e4bd86f70dea 0x25c2644c55b1051)))) (q (q (q (w 0x4445564c8b86e2 0x323612c81ea955b 0x322c4fe4c8f85da 0x3246251868a9917) (w 0x2812145c1970515 0x1b94414433d867a 0x324e07a8ac0940b 0x32562ca85dd0b51)) (q (w 0x325e28284a30b21 0x249a286c50d0999 0x133a64cc3b50766 0x326e1d883b501ca) (w 0x2a6e1d28bdd1535 0x4c264ec5990d5d 0x32860878c9f82ea 0x604651c0dd0261))) (q (q (w 0x329e0c68130994b 0x279a654c3590725 0x326443e49e782f2 0x32b60878ca29957) (w 0xecc281892710f9 0xfb42e74caf876a 0x32ce358864d1963 0x1bc265ac1b905b1)) (q (w 0x2eaa65bc6b10c82 0x15cc37b4cb98d6e 0x3c1d74cbb8c8e 0x14b444c4cbd802a) (w 0xb2265fcb6b10f2 0x8f40e14cc181d2 0x250635b89409987 0x1372662ccb51025)))))) (q (q (q (q (q (w 0x14ec44c4cc787a6 0x306660b8c189993 0x324425185050c3e 0x333619c86da9997) (w 0xd3c16f4ccf8d86 0x189c6674cd1821e 0x334e2f085c0999f 0x30f2497c2a9125d)) (q (w 0x2d141694cd58552 0x125e24b8590968b 0x335e27c846b09f5 0x137266cc2a916c9) (w 0xc2437a4cdb889a 0xdb466c430d861a 0xc3425f814099bb 0x13d402f84f88283))) (q (q (w 0x337e0bd8392861b 0x18642d84ce186b2 0x1bc460e86f499c7 0x339614f8688983b) (w 0xfd42cc81e11561 0x1a6c352830c9563 0x33a60bf838e99cf 0x32d2675c571192d)) (q (w 0x5cc1c74ced8666 0x33c614e868a99df 0x2222679c1b905a9 0x4c65e4cf596e6) (w 0x2fc630c8bf0997b 0x1a1a65ec88f1979 0x17d44094cf784b6 0x33ee120862a99f3)))) (q (q (q (w 0x16ca67ec4bd198d 0xd6c1c64cff8b32 0x340e271887c9a03 0x341635b83f10bad) (w 0xaa4683c35b05bd 0x342e08282de9a13 0x12862508089016d 0x343636183411549)) (q (w 0x1bdc35985491a05 0x32f448186471476 0x251c29b85250c42 0x340e1da888f0766) (w 0x1f64687c18114a5 0x21e4681889d0a76 0x340e65f888116d6 0x1a0a688c4910d11))) (q (q (w 0x34563458d1388d2 0xcec417892f0fb1 0x2e7c6818311066a 0x218432e88491132) (w 0xa9c5d88b44973f 0x6344248359187a 0x21e465f8881173e 0x27ac20b4b4596d6)) (q (w 0xfcc2fb80711763 0x212465f8881195e 0x2e7c0c68b6b10f2 0x204c5a28cbf1102) (w 0x2e7a5a2c8491956 0x2d1441782a9187a 0x26642c44b459092 0x332461b4999826e))))) (q (q (q (q (w 0x32fc44081810fb2 0x1f641a08cc4973f 0x133c58c882f01a2 0xec41da88791936) (w 0x3444cc4cab9132 0x32bc1e984b909ba 0x33e443e8b9f1956 0x212465f88811932)) (q (w 0x32ae2a48586973f 0x16145a6854919e9 0x1f645a48181113a 0x12e4292853b197a) (w 0x21f461b8caf0a6e 0x22142f18c991132 0xecc5a28895173e 0x1f664248cbf1102))) (q (q (w 0x12442f883d3081d 0x69c2db484987d6 0x2d163258682910b 0x16125cfc187071d) (w 0x5ec1c74caf8aaa 0x32fe25f84f8997b 0x16ba662c6a90b5d 0x330e35485b31986)) (q (w 0xe3a664c4a30831 0x77c1024cf58636 0x340e306866a99f3 0xbb268bc34f0719) (w 0x77c1794d1986ee 0xd3c137838c9a37 0x347e15382c89a3b 0x251a576c16d15d9)))) (q (q (q (w 0x15c43784c85990a 0x2f362b98bcc9a43 0xecc1da811109cd 0x3496281887d1a47) (w 0x30da693c1b91369 0x1d42084c379a4a 0x305c22783dc9a4b 0x12546124d29881e)) (q (w 0xb82612c703084a 0x543cc4d2b923e 0x34b64558013001e 0xb42697c25f0cb1) (w 0x2542698c1b9056e 0xa241034951850a 0x1ae41774d3383b6 0x34de25684e69a6b))) (q (q (w 0x1064236805707f5 0x136c1ee4d39881e 0x1ac42e74d3b806e 0x2eee35b8bba9a7b) (w 0x175a4e7c6b9139d 0x255a69fc6410d62 0x70a6a0c36506d6 0x16bc11c8d438072)) (q (w 0x351e1a087d69a8b 0x17042e2825103a1 0x352e2cc88909a93 0x353606c80eb0e49) (w 0x353e24784990025 0xb7a62dc97b18b5 0x354e08b8d51923e 0x3943f5853b1159))))))) (q (q (q (q (q (q (w 0x3c6054d5581ba 0x5ac6514c0b91d2 0xcc01481fe9aaf 0xce43d82c88053) (w 0x21ee35984bf189d 0x313e256811109c9 0x1b6a6a5c5e91a95 0x195a6acc6a30676)) (q (w 0x139a6adc26b08ea 0x357608f82e1009a 0x264a22bc45707d1 0x288a6afc56706c2) (w 0xdd46264a238b36 0x358e31885c29ac3 0x17cc4038d659006 0x6940d087f10bd2))) (q (q (w 0x3ec57f4d678bb6 0x256e091895a95ff 0x284c0f9897b05dd 0x1ad415a880505aa) (w 0x30462818c109ad3 0x6940d085ef1ac9 0x2a744058d658bb6 0xad44048b9903e6)) (q (w 0x201c3858a9a9ad7 0x2e640d881fb1ad6 0x7ee4048805066a 0x259254dcd65100d) (w 0x170c082866112aa 0x17bc06888030262 0x2a6c5b0880b1ad2 0x6940d0818d0bea)))) (q (q (q (w 0x7ec3fb85db056a 0x7ee3f885f7100e 0xb4440586ff15c1 0xad440281b91ace) (w 0x2a6e0fd87ff1012 0x201437f8ae1128d 0x7ee0fd87ff1012 0x7ec2e186311015)) (q (w 0x16a430685ef1006 0x17dc4038a9b1002 0x176c0d2819f0342 0x166c4ff41fb8fe2) (w 0x20140d881b90446 0xad418182d093ff 0x5fc03281369537 0x281c11a87f70412))) (q (q (w 0x27fc54d822305a2 0x201406280ef0f9e 0x23f456380d103f6 0x27fe15a82f303be) (w 0x2a6c1118235162d 0x1e340db802b0412 0x2b1c47e81dd13fe 0x7ec15a880505e6)) (q (w 0x6dc015820493ff 0x1fdc6af880a9537 0xb3c0d88c8b12f6 0x14c3fe8205040e) (w 0xba454d878d0246 0x30408281fb100a 0x35960bf81309917 0x35943fb8b991011))))) (q (q (q (q (w 0x1e340db80f50f9e 0x30464582ef00ba 0x34415a89ff020a 0xa746b1880693ff) (w 0x357c40087f70bbe 0x14c10282070372 0x3041758a9b0f1a 0x7ec0d281a1020a)) (q (w 0x1ae440186b51016 0xbae4ff86bb0ffa 0x154c54dc18b0b0d 0x129c25187b10ffe) (w 0x201c14e868508f2 0x170c306862f0c62 0x177c0d281a116c2 0x7ec0dc81a19002))) (q (q (w 0x1aec3fe86b51016 0x6964ff86b91006 0x281c3d8c37512f1 0xad440281a505a2) (w 0x4446af41a585d6 0x1ff40d287f705d7 0x27fc35a86bb1016 0x77c5118126834b)) (q (w 0xd3c4b282ef00ba 0xad4188894d071e 0x5cc26f81a51a4e 0x1ffe175880b0d6a) (w 0xc3c0ee80c7024d 0x1ffc169480185de 0x1ad462481a5056a 0x1ffe15a82eb1016)))) (q (q (q (w 0x96c3c681b70401 0x75c56382ef0242 0xad435d895b03f6 0x4c406f87ce900f) (w 0x6dc3fd82d90656 0x4843c6817315fe 0x1aec4ad8805020a 0x1ffc3fe8807056a)) (q (w 0x694580494d834a 0xc24509822293ff 0x27fc3c684c1019e 0x256c403894d11fa) (w 0x20143ff87fd0d76 0xb4a3c6c1a5056a 0x69415a8805140e 0x202a3ffc78d0fee))) (q (q (w 0x2a743fe88030342 0xdd40eb88071a6a 0x349c3c687f70ffe 0x6860fd82b5034a) (w 0x1fc20d2c1e514fd 0x250c27241a18342 0x14c431486da83f7 0x1fc608b82e08f1b)) (q (w 0x331a3fbc1bf1439 0x28ea3fec4b90a06 0x1fd23ffc6410d62 0x26e20d0c1a11866) (w 0x16645d547f5890e 0x20160d882009007 0x13fa403c25f1225 0x2982405c6fb0d4a)))))) (q (q (q (q (q (w 0x1ac437a49438a92 0x27fe0ed8bf6929b 0x34c2511c4bd15c9 0x5f409b4a7f864a) (w 0x281c4818a8295cb 0x32ba503cc691572 0x191c6884a8382ea 0x7841fa85d49573)) (q (w 0x2eae0d9820896c3 0xbba5fbc1750b0d 0xa6c1034c338576 0x28b43f94c4983be) (w 0x19245744a2d8342 0x322e2a989de98d3 0x161a0d2c6b90349 0x1f3a657c54908f2))) (q (q (w 0x68c16580dd0a76 0x202451687fb033e 0x318a0cfc1a10fe6 0x18a20d0c6b506ee) (w 0x166449d41a3846e 0x1a2c234865a8f9f 0x127c34547f38d06 0x1de43b747fb8c3e)) (q (w 0xede1db84368edf 0x34ea21bc45319f5 0x1c046674779889a 0x1ffe37e87fe9013) (w 0x2b7243fc50710fd 0x177c565493b8bbe 0x2b762ef8bac945b 0x34324adc6bb12b5)))) (q (q (q (w 0x17b46994ccf8dfa 0x2126281884899f7 0x1f3a4ffc5ed13fd 0x17745a647cf8bd2) (w 0xd263618348969b 0x30c25c4c5df1711 0x10c46124c3182ee 0x25a63808968984b)) (q (w 0x2f8a3d0c5fd0f41 0x1acc60f4be38d6a 0x281e3828a06983f 0x5025e8c70517a1) (w 0x1ae463e41418d3e 0xa2e386828a98fb 0x321a5eac6b317a9 0x1c1463d4c878d6a))) (q (q (w 0x19c6380867098f7 0x40a665c7091995 0x175a080c101001a 0x502081c5d30d3a) (w 0xdf463e4141819a 0x105401b8c148ba7 0x29b60608a6c8baf 0x301260ac1b11731)) (q (w 0x2d2a63ec00b0022 0x2fea5a5c19f01b6 0x6ac1654bfb802a 0xf2e0cf83ca9a1b) (w 0x1a2a688c6ff1349 0x1aba14cc6210532 0x42c2734d338b36 0xbf416e4d3b896a))))) (q (q (q (q (w 0x27142e14d5f85f6 0x4ca4e2c24b0492 0x23545db4d63822e 0x1b0c35a86ae976f) (w 0x35a602181d09acf 0x169a6b5c10b09c9 0x3ec6074d6d8c1e 0x1acc25f84fe981f)) (q (w 0x46c15882e09adf 0x6160c285889ae3 0x23b2520c55b1481 0xdb44c94d738e16) (w 0x16aa4c9c11d0ace 0x29042c24d758b2a 0x5bc0bc87ae9aef 0x17643038a669af3))) (q (q (w 0x543dd4a678d62 0x35ee3e48013001e 0x35f612382510cd1 0x9da6bfc1df1539) (w 0x15c27b42778312 0x18444ab4d8180a6 0x67c2d585a90882 0x1adc1f88a6a9b07)) (q (w 0x34961ea8d249b0b 0x308e005806f1845 0x157635f855d0dc5 0x361e088856703f5) (w 0x3626088855f09c9 0xfa26c5c91b0dc9 0x38c3928d8d8f06 0x2cf409a8131008a)))) (q (q (q (w 0xf142674d8f833e 0x1dec3b2871b01c6 0xb8c59a804d07d2 0x157c4938d8f02ba) (w 0x67c08884ad1202 0x24261558908878b 0x4446c7c1730269 0x2bd60cf8af49b23)) (q (w 0x1c6a38bc19f0e2d 0x67c4d3471b833e 0x1c960cf8724934f 0x1c8a38ec19f0e39) (w 0x67c3ac4723833e 0x1d6e0cf875a8eb3 0x1c823aac19f0ea9 0x67c3a84721833e))) (q (q (w 0x8560cf82148ea3 0x255a5c5c19f1715 0x67c1914957833e 0x260cf80088647) (w 0x18525bac19f16e9 0x67c5924615833e 0x31160cf8c44964b 0xca6a0c19f1a81)) (q (w 0x67c6a64033833e 0x33be1b08cee833f 0x3536391874d03a9 0x364e42985df10a9) (w 0x200a6cac5170af5 0x1c8c3ac48038bce 0x1c8c3a681d09b2f 0x366e39d81ae9b33))))))))) (q (q (q (q (q (q (q (q (w 0x16640ef85e90ba1 0xbcc0eb82229b3b 0x367e34d86a70d8e 0x8ce11e82330d09) (w 0x165431885dd0b85 0x1ac38b87289b43 0x368e39187428e53 0x742488c01d1221)) (q (w 0x20526d2c7550e92 0x232400a800f0026 0x36a624d86809b4f 0x1c942114dab8c3e) (w 0xb8434a85c29b5b 0x1aec09084f89b5f 0x1b1429f4db18982 0x31a46314db38db6))) (q (q (w 0x36d6224841098d3 0x36de1e68cdb0056 0x36e6103802d0401 0x36ee07280dd0fb9) (w 0x1aac35085ef0ba1 0x36fe08881309b7b 0x8741a24dc182e6 0xfe42ea4dc3842e)) (q (w 0x1e226e2c6b703c2 0x274a6e3c5510a96 0x274e17689a903ae 0x33026e4c97b0df5) (w 0x1ae468d4cc18636 0x372e0ef85d89a37 0x3736474829d1045 0x181430384a30d01)))) (q (q (q (w 0x181430586da9b9f 0xe741cb88ed1ba3 0x375635c8d9c9ba7 0x1742589c6b91625) (w 0x7dc4114dd78bca 0x376e2f788229bb3 0xb4c35780c50ed9 0x3776304860b162e)) (q (w 0x4ca6e6c5e11b99 0xbbc42c4ddf81ca 0x10f45b884889bc3 0x19a42ae85530ac6) (w 0x17ec3188ad503f6 0x2fa42e3455d911e 0xbbc63f82f096e3 0x23b45398dd097d3))) (q (q (w 0x3944a24c7f843e 0x3743f44de39176 0xcec1548de58592 0x1ad436d88590622) (w 0x1814476870118c6 0x374e6e9860b0c0e 0x23b453987011ba1 0x374c41f8de7843e)) (q (w 0x37a62bc86fa9ba7 0x1fa406e8a3d0591 0xc44539833b107e 0x181410f860b0db6) (w 0x62c2c44a3d91da 0x369c6f6c4871bd7 0xa6c6bd8a3d0e1a 0x18c421584350862))))) (q (q (q (q (w 0x208c14e88e911da 0x24d251ecdd311e2 0x9bc3868da7090e 0x10d4218829b1af6) (w 0xa7447486310856 0x37be6e988f11046 0x17043c4804d0e39 0x1f4288847f0b86)) (q (w 0x24d434a82ad00fe 0x5f41648149028e 0xcec41f87e901ba 0x182c36d831114e6) (w 0x223c30285fb043e 0x9bc51e8def11da 0x10d4218829b1af6 0x373447686310856))) (q (q (w 0x23c4411829d11d2 0x1aec357407d9ba6 0x1fe304860b0972 0xf7c0814147856a) (w 0x11fe08b8d2a8293 0x237a288c7251b19 0x28aa49ac07d1bb6 0x1fa2515c2f707be)) (q (w 0x34ae4768a3d8a76 0x35ee1708697124d 0xf7c42c8d8d822e 0x17442e781cb03be) (w 0x181c3048cb91176 0x1ac44c988f09b9b 0x208c6e686b910b2 0x182449a8cb91176)))) (q (q (q (w 0x1f603e88df0c0e 0x24d62d88d430b5d 0x13926a1c1ef0b61 0x1ac46314dd38236) (w 0x17ac2f782a29bb7 0x37be03e821f0436 0x37c620b84a50549 0x37ce2a981171431)) (q (w 0x36b26fac1731341 0x5ec4384df788b2 0x18243038b129bf3 0x21641ad8cde9627) (w 0x9bc6f788f11626 0x208c03e88711192 0xb7651082dc9bf7 0x1ac437d834f19bd))) (q (q (w 0x181c30588c91bf6 0x37ee03e887104de 0x1ac46fecd1111d9 0xb8a6fdcdfb0c0e) (w 0xd6c16e839302ae 0x9bc0e58dfb11e2 0x249a6fdc07d10e2 0x22ea5a0c1171682)) (q (w 0x1ac435b88f11326 0x18243038dfb0ba2 0x14d43f44dfb9bde 0xc6c700c8ed1bff) (w 0xe4a702c83f1c07 0x25fc27c4e0782e6 0x21646f78b129c13 0x259a6fdc8231bf6)))))) (q (q (q (q (q (w 0x259e35888f106b6 0x360c3a3822d0ea1 0x18e434686bf03aa 0x1ba44a480490c6e) (w 0xb7450c8d011746 0x9bc44785fb06b6 0x176c6fd85490b72 0x17b447485e911aa)) (q (w 0x2866411807d10e2 0x182430386b91b95 0x299c50c88f09c17 0x884303821b0206) (w 0x208c70588590c12 0x34f44cd88f09433 0x216450c81cb03ee 0x21c430486071c16))) (q (q (w 0x37ec2a4882300fa 0x37bc2e68dcc9337 0x17422e6c8231336 0x22ec42c85cd12ce) (w 0xf7c6f783f11626 0x208c6fd85491336 0x1f443886090c0e 0x259e55e8df08b9b)) (q (w 0x1f2414f8713154d 0x181430588c9031e 0x266e36e807d10e2 0x8c46238c4112ad) (w 0x1a4434686bf087a 0x245c56a86691796 0x223c2fd85e10c62 0xd6c2e688df04de)))) (q (q (q (w 0x380250cc07d10e2 0xa7c3e481838306 0xc444cd8a1911d2 0xd6c680839314cf) (w 0x37be03e887104de 0x1a342e084e10ab9 0x178431889170dd2 0x9bc3e4829f11d2)) (q (w 0xe4a270c5cd11be 0x1f4438826f0306 0x37c62a985848307 0xc440c188c91336) (w 0x13841c686bb1176 0x22ec03e887104de 0x60e6f788590d76 0x237c2f0826f0ab9))) (q (q (w 0xd840c1455d8b9a 0x4c20c1c07d10e2 0xc441c481170e32 0x216238cc07d10e2) (w 0x37ee35a8def86b2 0x1f4438818311e2 0x5fc70088c88307 0x60c1c9818d1c17)) (q (w 0x60e03e887104de 0x3782695c31b1a55 0x69c16382a70552 0x18141c6834f0b62) (w 0x1f4438826f0c12 0xf0407284d09bc3 0x34ac4558e0d8b5e 0x60c30486051bc2))))) (q (q (q (q (w 0x22aa6f0c07d10e2 0x21c4707cd2b01ca 0x19ac4744e1180fa 0x19fe13784790cfe) (w 0x4c45c68add134d 0xf0c70884cd031a 0x177c44785fb078e 0x22ac2e688df0b2a)) (q (w 0x23b429a88c91a56 0x1f4438831b0fd2 0x16ac16284d09c23 0x23542ca85df1c22) (w 0x34ac45585cd11be 0x26e2708c07d10e2 0xa7c34087c908f2 0x1f443886050c0e))) (q (q (w 0x37866f08e109373 0x181c30585710df5 0x38561b088f09c27 0x5ec4648e179c26) (w 0x37841c68395069e 0x1f4438818304de 0x1f41b088709bc3 0x386e37f88ec9c33)) (q (w 0xd3c70c88f10de6 0xe3270ec6070c16 0x21c41378e1d1c06 0x9bc66f4e0380fa) (w 0x380c464807d10e2 0x38646f488f09c3b 0x37847018e1d069e 0x10d421886070c16)))) (q (q (q (w 0x6dc3b64de18306 0x1bec70d85789bd3 0x10c4303860b0de6 0x9bc68b8183086a) (w 0x21c2218c07d10e2 0xbba21ac07d1a3a 0x340442c8d17856a 0x9bc21888f1086a)) (q (w 0x20fc0c1807d10e2 0x135c20a44319bc2 0x7e452a8a7909a6 0x27f41798ddd0d5e) (w 0x182430582b512da 0x23246fe88f0886b 0x6240c6854909c2 0x181c38c83931aa6))) (q (q (w 0x134e03e887104de 0x216426982a7110d 0x22ec2188311086a 0x20fc0c1807d10e2) (w 0x8c42d444319bc2 0x384c4644435845a 0x87c478837f02f6 0xd641c982db0442)) (q (w 0x134e03e887104de 0x134a26bc1770f91 0x9bc1ac839314ce 0x812269c07d10e2) (w 0x1c6615a895b1bd2 0x9bc1ac84d30719 0x1c62269c07d10e2 0x216415a82f30242))))))) (q (q (q (q (q (q (w 0x378441f818309a6 0x4146c744318862 0x135a269c2b505e6 0x1b6077876d00da) (w 0xb64036817f0fd1 0xe341c98311153e 0x7e4269885906b2 0x378441f843100ca)) (q (w 0x1f4438826f0306 0xc444fe8dee80db 0x21c413783950726 0x1acc690418380fa) (w 0x1d6a218c6070c16 0xbba269c3130632 0x1c943c143818702 0xf7238cc3e709af))) (q (q (w 0x1824302842b0b62 0xd3c08282f68edb 0x12a4381868094ab 0x29f2254c6050c0e) (w 0x208a533c3e3023e 0x9bc1c9406d80da 0x4c253ec07d10e2 0x41441f83951c1e)) (q (w 0x1ad417782ed056a 0x29f41a7887104de 0x21c46f7807d1bf2 0x29f603e8df914fa) (w 0x34760d6873f0ea9 0x2322690c6b505dd 0x1bca53eca7d1c36 0x181c305834f1bf6)))) (q (q (q (w 0xe3418886da9bc3 0x378413786050c16 0x23b453e807d10e2 0x37a64bf84fe94fb) (w 0x208a6f7c6a105a1 0x5dc47487c9053e 0x9bc68083931432 0x21c453e88f106b6)) (q (w 0x6344644a1980fa 0xc445534df98a0a 0xad4702899a954f 0x29f4478807d10e2) (w 0xe4c1c683810622 0x88410f882306c2 0x23c403e887104de 0x286442c86bb14fa))) (q (q (w 0xe361b0838c8703 0x22ea4cdc34f18a9 0x274151838109c2 0x1f410d821f054a) (w 0xe52270ca7d11e2 0x21c41378a1982ee 0x208c14f87c900fa 0x1814305867d154e)) (q (w 0x315442c406d80da 0x2741a7835b0aba 0x1b447482a509c2 0x1f4438821f0436) (w 0xe0445d8a7d11e2 0x1540fa81ea80db 0x18140fb8d4283eb 0x208c1c0c06d0c12))))) (q (q (q (q (w 0x24ec1ef896689c3 0x72c03e821b0a0e 0x1b40fb821f03ea 0xe0446a85cd11be) (w 0xa9c3f8455d9046 0x20fc4fe82d110b2 0x6341ca83111a56 0x72c13785031176)) (q (w 0x208c03e887103de 0x87c0fa8bb100da 0x1574464893b07be 0x235403681cb03ee) (w 0x173446f88230702 0x21c42ae88c902f6 0x308c0f5455d80fa 0x24ec1ef8abd0542))) (q (q (w 0x1f4215821b0b3a 0x1b40fa81cb11be 0x128c2ae821f0b9a 0x7dc0f785b68cfb) (w 0xe061c088d48fe3 0x7bc3f883d70ed9 0x177c41188d50edb 0x173446f86050bb6)) (q (w 0x378a3f8c55d00da 0x259e45583c10a0a 0x21c41378a7b1c01 0x27dc47e4a7b80fa) (w 0xb6442c8def01a2 0xc441a7835b107e 0x9bc1ca839314f6 0xa7c3e4818903de)))) (q (q (q (w 0xe04565863111d2 0x21c43f8806d0396 0x208c2e688df00fa 0x12940fb84168703) (w 0x86c33e82a50546 0xf7c10f81f500fa 0x72c2e688df1276 0x18143b6467d80da)) (q (w 0xa8a3b6c55d00da 0x86c3b682a10952 0xe04478807d043e 0x7dc2f882a28543) (w 0x1b403e821f0436 0x376403644a98542 0x1f263818dce8edb 0xdc41f8b0103d9))) (q (q (w 0x104c1ee89670016 0x1f2415282a3094a 0x235449d83df0eda 0x72c215821b0952) (w 0x237c10f806d03ea 0xe04478855d0b9a 0x232201bc07d1192 0x232201bc0370cfa)) (q (w 0x376401b88d50542 0x26e4474403780da 0x177c137866b0cfe 0x173446f84e111aa) (w 0x255a10dc479006e 0x5ec1ca42a18c6a 0x21c401b826f0547 0xa962708e1100fa)))))) (q (q (q (q (q (w 0x1f4438817b006d 0x104c23c85890703 0x87c0fa85ab0782 0x177c49d83df0b2a) (w 0x237c27088d5006e 0x1b40fb81cb0b9a 0x169410d8412806f 0xf7c10f81f50782)) (q (w 0x237c27088d51276 0x1b40fb81cb0b9a 0x22ec6fc81828437 0x7d42eb821b128a) (w 0xf7c2ae88ab043e 0x235403e88711276 0x72c2e688df09c2 0xb64068803703ee))) (q (q (w 0x1b40f782a5107e 0xc441c08394806f 0x1f4438826f006e 0xd6c37440379046) (w 0x1f61b086e880db 0x60e308860f12ad 0x37920fac4ab0999 0x1a0a0fbc3110676)) (q (w 0x1814303821b8bee 0x28a2152c705006e 0xe06303860b0d6a 0x3112152c2a51045) (w 0x6044de442b81aa 0x23246e8833b0fd2 0xa94478847911da 0xdc30286070d0e)))) (q (q (q (w 0x1a1a152c8e910e2 0xdc30286070946 0x28b2152c8e9054a 0x35cc43844a98396) (w 0x31442d344e191d2 0x1384152455d8b56 0x138656e8722854b 0x181c2fb89eb0d09)) (q (w 0x23240c680370c0a 0x86c47488ed0e12 0x181c47482a51046 0x2c8210dc0370c0a) (w 0xd545e542a581ca 0x19f63ad8b288b9b 0x1c9233fc1811479 0x2c4a3b6c10b022a))) (q (q (w 0x18c446f87c98bde 0x178458988de8fe3 0x1bfc6f048d58bb6 0x14b462788aa91d3) (w 0x26e647688c912cf 0xd6442c86bb1c2d 0x235410d4a29869e 0x2a5409848d59046)) (q (w 0xeac0fb8169054e 0x29ee01b86bb074a 0x29ee53d836d10b1 0x23c441f88ab01ca) (w 0x1c342188c7f0a5a 0x23b41a78a2910e2 0x29f648284cc9453 0x23c441f88ab01ca))))) (q (q (q (q (w 0x1c342188c7f0a5a 0x22ec5148e0710e2 0x26e647688c91372 0x38524b3c96711d9) (w 0x1fc437448e991d2 0x10c23f8c21b1046 0x1240ea44318dfe 0x1fc442c82dd1236)) (q (w 0x2e8c31887510e8e 0x9e42fd86e70dd2 0x23c4474821b04e6 0xd3c53d47f18862) (w 0x22ac072843111e2 0x39453e870d0a5a 0x31fc296883f1156 0x23c43f888710e1a))) (q (q (w 0x26e44b388bb0862 0x37323f8c8ed1192 0x1f2441148e98bde 0x246e3188d868f93) (w 0x259e10d87c911be 0x19924dcc8e91045 0x1d3c59486690456 0x9340268da503a2)) (q (w 0x1afc36085c30b82 0x237c53086310d1a 0x259c45d86bb1372 0x235416d888f0bf6) (w 0x1fc23a7c21b0fe2 0x277c43848d593be 0x1d3c47886b518c6 0x23b41a787f10c0e)))) (q (q (q (w 0x22ac33f85848e9f 0x45c47687f11202 0x1acc38086f28fe3 0x23c24b3c6070c16) (w 0xd64438896706da 0x1d3c42c87f11176 0xe023a7c8ed069e 0x25ac47883818e02)) (q (w 0x1f2446f88d510e2 0x23b445d87f110b2 0x237a3e4c21b0e9e 0x1d3c10d896b1372) (w 0x23b435d838111e2 0x1fc646a88710f92 0x25ac46f86b711d1 0x20fa46fc21b1046))) (q (q (w 0x237c4788de719b2 0x235443887f110b2 0x37fa3a7c74f0f92 0x23b438f87c981be) (w 0x14b445547f19192 0x232447687f111ab 0xcec0b587e88fe3 0x382c438870d075a)) (q (w 0x2324476803702d2 0xad44ad8ddc806f 0xc6c6ff48df8d76 0xe3c18888df107e) (w 0x23a647688231452 0x9c0a28443134d 0x133426889f10fd2 0x20fc2b4815f0a6a)))))))) (q (q (q (q (q (q (q (w 0x23a4438870d18fe 0xdc09881370082 0x1f243a7888f0bf6 0x1fc445d843111e2) (w 0x1b6a01bc8c911da 0x31fc41f82a903ee 0x182c70588710e1a 0x216446488ed0c0a)) (q (w 0xdc42c8a0b006e 0xde46488ed0f92 0x23520a2c35b071d 0xde46488ed006e) (w 0xd042558b310fd1 0x182c15a88df0d5e 0x22ec35d88230c12 0x269a218c74f0aaa))) (q (q (w 0x13444f88481004e 0x17ec2ab8589099a 0x4dc020874f111e 0x10c441f80e50262) (w 0x255a221c21b031a 0x156418c831304e6 0x14341a7838f0726 0x23c435d80e50df6)) (q (w 0x10c422188bb107e 0x17ec303860b0aaa 0x2d743a78549111e 0x1c72218c21b031a) (w 0x4d406b80e3008a 0x371c08b8915124e 0x1d3c44785fb095a 0x1c4c3598c2e8887)))) (q (q (q (w 0x87c303860b0db6 0x152432e86050442 0xc441c2857d0e9e 0x86c42c8359071e) (w 0x216422188bb031a 0x86c0c68b5d0862 0x8862ad88f0843f 0x21c43a783818702)) (q (w 0x2c9416f4431843e 0x223c2fd8bff1a82 0xda221c74f0aae 0x379c110450d82ea) (w 0x20fa2fdc74f0443 0x216428685fb142e 0x23b410f88710862 0x10c6bd421f806e))) (q (q (w 0x1d3a218c117008a 0x2dda286c0370aaa 0x1acc35782a71a16 0xe3c1888dd10e26) (w 0x1824305838506b2 0x15f43a785490cba 0x17ee25c867f0436 0x21642fd822110e1)) (q (w 0x1d3c28688bb028e 0xdc476821f1156 0x1d3c2aa88ba828f 0xb2406e8a3c8443) (w 0xe04438450d9a56 0x1d3c03f82a70a1a 0xc7c00e844280ff 0x225c09b89530902))))) (q (q (q (q (w 0x23c406e854d0b12 0x7dc29d8b6f0fd2 0x21642fd82a910e2 0x51c41f822100fe) (w 0xdc10f88ab0cfe 0x23b43a7821b0c0a 0x1fe0268724806f 0xe3a0a3c7510e8d)) (q (w 0x51c0ea41f7869e 0xd7c1aa8758828f 0x87e54389168437 0x170a110c1cb05c5) (w 0x18c453083558d1a 0x47448f88868703 0x73c53344438aaa 0x93412a85c28a1b))) (q (q (w 0x181623c84108bf7 0x181e660869713b5 0x18261a781cb138d 0x118e23184590cd1) (w 0x115a305c18915f9 0x1bfc59144d789ae 0x1c941f184e68cff 0x14d447147138eda)) (q (w 0x1a623a7c8c50fca 0x1d4e30182130ea6 0x1d4a22bc45709c5 0xbac41447538c02) (w 0x1fa629a88268f93 0xcd46a347f19036 0x2e6401a80fe9047 0x155440d483f9722)))) (q (q (q (w 0x37c3e888270a6a 0x239a42cc9010e3e 0xd6c37248718cca 0x230c29a88d8910f) (w 0x7c1e5488f8fc6 0x22ee5dc85889157 0xd6c6c585bf05c5 0x235621d85889193)) (q (w 0x216245dc8bb0845 0x1ad447248598222 0x1da246fc2f30d72 0xaca10ac321042a) (w 0x6342c442b38e46 0xc640d482cc8ed3 0x23b607284cc91d3 0x245e40688f1895a))) (q (q (w 0x259e2f584a3081d 0x26e630c85f10d15 0xeb24c5c98b0205 0x25aa50bc3350e1a) (w 0x2b221c0c38115a6 0x79c2ea4a29806e 0xdc41ba8222947b 0x1f52533c03705e2)) (q (w 0x1a6253dc8510a6a 0x34fa543c6030c02 0x1b045af4a958bd6 0x1b0417d86e6954f) (w 0x2b4e01b8c5a9593 0x1f8a4bdc03712f5 0x16da589c8c30a6a 0x1d525afc6190be2)))))) (q (q (q (q (q (w 0x16d25d8c35306ba 0xc0c4ac45b58db2 0x8e434e8af3134a 0x18642f88b5f0b5e) (w 0x256601b86c3154a 0x2ee6384870b10d1 0x308e35a837716b5 0x233a617c85310d6)) (q (w 0x1bfc4344c518e1a 0x314443b4c558e02 0x19046eb4c5198aa 0x1bd262dc6b10b32) (w 0x210263fc6b506ee 0x31fa685c8370e12 0x2114415882d0d86 0x34ae422882d0e02))) (q (q (w 0x16ba681c4791a05 0x46c5994d418bca 0x350e01285109667 0x302a6a3c6270385) (w 0x1ac468886410c9a 0x35062cc8d409ae7 0x88a481c0371205 0xdc4b44223806e)) (q (w 0x165e01b859692d3 0x27224f9c03713e5 0xdc19549c9806e 0x26ae01b89aa8657) (w 0x278a53ac03714e9 0xdc54249e3806e 0x26c601b89b0950b 0x2a5a4b8c03712e1)))) (q (q (q (w 0xdc5744a97806e 0x26b601b89ac95d3 0x2b62570c03715c1 0xdc4d44ad9806e) (w 0x3e01b800e9353 0x52009c0370025 0xdc4494015806e 0x2f8e01b8be29127)) (q (w 0x2f925fcc03717f1 0xdc6144be5806e 0x31ee01b8c7a9853 0x300a338c0370ce1) (w 0xdc5034c03806e 0x2f4601b8bd0940f 0x3172571c03715c5 0xdc14a4c5d806e))) (q (q (w 0x277601b89dc852b 0x321a5e9c03717a5 0xdc1454c87806e 0x254601b89508517) (w 0x2fea6a7c0371a9d 0xdc6e44bfb806e 0x280601b8a009b93 0x274a634c03718d1)) (q (w 0xdc6cf49d3806e 0x367e0078830806f 0x1eb26e6c3570eb1 0x1e726e7c00f002a) (w 0x353c0078dd1802a 0x2d5a6ebc499091e 0x1fe26ecc499091e 0x377600780150026))))) (q (q (q (q (w 0x35ce29085311ae6 0x35c1e187130845 0x314c26684cb16d6 0xad46bf4de1895a) (w 0x378e03c84109aff 0x27f26f2c5ef081d 0xad464381b10662 0x35fc6f088c49bcf)) (q (w 0x379c42e4d7f90a2 0x35fe42c8d7f0e0e 0xf1664c8de10789 0x34406f8a0905b1) (w 0xf146bf88749413 0x157c2b285550a92 0x23b44164d7f91ee 0x379e47688449bc3))) (q (q (w 0xe9c6fcc28514e9 0x6541bb87070756 0x3944f4882b106e 0x15942af83c50e3e) (w 0x35fc6f08de70aaa 0x1c7a6bfc4ad10b2 0xcc44814de781a2 0xe9a6fdc3ab075a)) (q (w 0xa3c5398dfd9206 0x2e3a6fdcdfb050a 0x37fe46c8cb501be 0x37c4618ced0fc1) (w 0x3446ff4ced81a2 0x29ca6bfc8591afe 0x35fc38f4dff83ae 0x540098d9e9aff)))) (q (q (q (w 0xeb414789029b3f 0x3944214e01874e 0x35fe38f8d7f1c07 0x21d2702c5551199) (w 0x31fc53d4d7f9afe 0x381e06f87010d86 0x27a21e2c55f0789 0x383e41b8e0b8a6a)) (q (w 0x152470385650789 0x381e6bf85550e3e 0x384606f85350fdd 0x381c2aa88cf0e3e) (w 0x3947074e079afe 0xcd465a888e9c1f 0x133406880df1c1e 0x21646bf84ad0aaa))) (q (q (w 0xadc4a8488f9c0e 0xcd416c82d312d2 0x32d65e8896092d3 0x381e00780150f25) (w 0x384e48189510755 0x1c0470083390652 0xcd43808cb49c2b 0x29fc363878c996b)) (q (w 0x285c1298a5f12a2 0xdc44a84253866a 0x2c523c6c3ad074e 0x1e341948ae912a2) (w 0x2c6c1e18dc68653 0x6e44358d5d0e3a 0xb4c16c8847054e 0x35c3eb882312ee))))))) (q (q (q (q (q (q (w 0x218406880df01c6 0x1c7c2568de11022 0x14d459887d6942f 0x223c2568a1710d2) (w 0xadc57b488f9afe 0x3944154a178d42 0x88c15d880094bf 0x139a400c6b513a6)) (q (w 0x4d458ac725008a 0x12b40c680d70eda 0x6e42fa8ab29663 0x108a6aec8d91567) (w 0x2dac3b48b310876 0x1c7c25684cb004a 0x44458a8d909663 0x139a58ac4ad01ae))) (q (q (w 0x4744e58b3300fe 0x157c03fc42306b2 0x1f64447885d0aca 0x1c7c25684cb004a) (w 0xf040688d5c96d7 0x209c25684cb0786 0x16ca5b5c71f16d6 0x33fa6aec2d70d56)) (q (w 0x4c6e84d7f8bd2 0xc643ac4dc7801e 0x212c4214dd18626 0x2dae4478b6b10ba) (w 0x20da58acb150845 0x157c58a4de181ca 0x132c62983c30aca 0x226444784ad099a)))) (q (q (q (w 0x72c49d88e28acb 0x23646f38d26962b 0x15964138b6b0aca 0x12b42b288ed1085) (w 0x15442a58b308acb 0x249c22e83c491db 0x133406f856514f6 0xf1644788ed095a)) (q (w 0x2cc62f986190b6d 0x6e41a085f51ab9 0x357646187e116d7 0x16cc317869d1a21) (w 0x1fac2fa81b90cca 0x11046ae85350fc6 0x223c2a4807f0876 0xf04266802501a2))) (q (q (w 0x1fe2b284ad0996 0x1fc37e89591625 0x15942a48a7b0abe 0x133406f88ed0fb2) (w 0x12b444784cb0782 0x236c5b587ee80ff 0x1fc22e89268abf 0x37c1e0855f14f6)) (q (w 0x23b426684cb01a2 0x159444784ad078a 0x1bfc643407f90b2 0x25dc50987e10fde) (w 0x23b426680d101be 0x1524256807f056a 0x256203fc565111e 0x39442043c58dfa))))) (q (q (q (q (w 0x256607288388abf 0x1fc26688ed1c1d 0x1fe2b284ad111e 0x1c7a2b2c62f0ded) (w 0x17dc648488f9c1e 0x223e2aa888e91db 0x81a589c16b0261 0x35fa5b5c29f0bee)) (q (w 0x3446e04c878372 0x383e4bd8c4c9abb 0x380419383371c25 0xa4c11143278e0e) (w 0x17dc10183378512 0x384e0888d569c03 0x2c4a193c195064d 0x6e44fe4e178222))) (q (q (w 0x65419d878c9c33 0x21140728dc09c37 0xa1414788009c3b 0x1812400c377074a) (w 0x181609b858700ca 0x2c8c51d84710af1 0x274e4bd89d29c3f 0x24ca710c529169d)) (q (w 0x97c4d64e238c5e 0x126c6d586db0d16 0x19243434e258c3e 0x112419689ad066e) (w 0x389e361861f0db6 0x3c00a8013002d 0x2a5430487fe9c53 0x38ae0d385a88c13)))) (q (q (q (w 0x16c21c8cb870721 0x9bc4aa4e2d8d56 0x128c2fb868892ab 0x38c61ef84e29c5f) (w 0xb1a719c26f03fd 0x313a71ac3190352 0xa4c341407f80fe 0x381a71bc5ed0c82)) (q (w 0x4c6e74e078026 0x38e61b882229b9f 0x34406f89770fdd 0x38f615a8d1a9c77) (w 0xd5c71fc2730725 0x346c35588909c83 0x9340ea4e438bde 0x1fe2b3807e9c8b))) (q (q (w 0x154c723c1290b09 0x69c30685a89c93 0x1fe42f788909c97 0x393e0ef8d349c9b) (w 0x38ba129c70d04a5 0x394614e85f71a72 0x88a03fc07f189d 0x1c3470d4e53861e)) (q (w 0x17d44a882089c37 0x38e272ac1b914fe 0x17cc0e44e3986ea 0x1a0a72bc1ff040e) (w 0x210441c89310be6 0x35c07187249263 0x39361df8e4c9cb3 0x396e46c89770fc5)))))) (q (q (q (q (q (w 0x7fa72ec6390dc9 0x33fa72fc9ad04b6 0x26146ce4cff8372 0x1b9a6cec6b91a96) (w 0x1c3c4ee4e618d1a 0x1c3c384887493bb 0x399631c86669cc7 0x6ba4b9c9731c85)) (q (w 0x39a61648e67845a 0xf8c4698d4b11b9 0x39ae2738b7b07be 0x17fc30185670dc5) (w 0x170c46e4e6d80fe 0x18042ff81cb03be 0x7442e183e89cdf 0x1c7a1f4c74b0efe))) (q (q (w 0x139c1f48753017a 0x1a6473782f3020a 0x8442108603095a 0x1ad441086010bfe) (w 0x215c15a8e6d11de 0x39aa1f4c07f107a 0x1d0417981ad020a 0x1400087531cde)) (q (w 0x208410684ad07d2 0xad473688ef0d6a 0xfa603f883d10ae 0x24040828e6f05e5) (w 0x33ca3a0c07f1042 0x2f2426788d301a2 0xb5471583ca8e97 0x17f46e080d1004a)))) (q (q (q (w 0xfa4158888d083e 0x180c34c82a70e96 0x20f425688210c02 0x1344e5474b80fe) (w 0xfa43a5811f09ce 0x29444b4411f895a 0x47c43788eb07d3 0x23bc41e8821095a)) (q (w 0x39408fc07f1cda 0x386c70b87e68e97 0x15544638dc110de 0x215c41088eb0e96) (w 0x180430186990552 0x1d2e03f84ad023e 0x1b8c3a086b511dd 0x215c15385ff0e96))) (q (q (w 0x12b430186990552 0x1fe03f811f0c02 0x47e3c68df91509 0x17523a0c9850ba1) (w 0xf04209474b94f2 0x10de21b803a8ea7 0x1f823bfc0df0fdd 0x454391478d81be)) (q (w 0xbb4134898494a3 0x77c7218d1b1b7a 0x36f6724890099e7 0xad45098a67157d) (w 0x386e6b08a729bf3 0xb42167c2cf1cbd 0xad470d4e438362 0x39261fd84129c37))))) (q (q (q (q (w 0x2daa72fc1b51439 0x19142e84b6b80f2 0x39b62aa89de9cd7 0x1b64144864b0d0d) (w 0x154c4804e71935a 0x18642f985b09ce7 0x39de50e82229ceb 0x175e2f783f50bad)) (q (w 0x26b46988aaf1ced 0x34c6102820904b2 0x34c273bc1910745 0x39642114d318372) (w 0x39ee02685109cf3 0x1b9273ec2270ccd 0x101c4ff4e7f8d22 0x6c4111440799f6))) (q (q (w 0x33ee16982d9056e 0x170a739c1171ce5 0x3a0e31a8e81839a 0x3a1629185330029) (w 0x20b26c1c68d1b05 0x1ca2743c7d30676 0x116c3334e898086 0x10c6a6445b8cd6)) (q (w 0x47e0ca811e9d17 0x3442746c4951ce1 0x2ad2747c64d0d62 0x16da748c6490512) (w 0x32da749c61b079e 0x145c29f4e958a92 0x37be0dc8dee9d2f 0x272419b86491261)))) (q (q (q (w 0x367a197c65d065e 0x16aa498c5210a62 0xf5c2db42c38586 0xf5c21b85f50376) (w 0x9c59044378376 0x3a6e34e85b29d33 0x2404170845d1cf5 0xeea73dc4ad09ce)) (q (w 0x9640f64a7994f2 0x16862d084ce9d3b 0xe764a8839d1865 0x160274fc71d1761) (w 0x126c345445788ae 0x3a8e6948c909d43 0x36b61f183e11b59 0xbb2752c1cf1b2d))) (q (q (w 0x77c6ea8d9d04d2 0x3aa60c78afc9d4f 0x6ba558c5f51561 0x3aae16482cb0632) (w 0xa1e14882870445 0x33e239ec73d0e55 0x9f46334cf98bde 0x37361a88dcc98cf)) (q (w 0xb32756c36112d5 0xaa46604eaf803a 0x3ace11682149d63 0x38e41d24eb585f6) (w 0x200275bc29d0c42 0x14f471048018d86 0x139408283809c43 0x202640489029d73)))))))))) (q (q (q (q (q (q (w 0x11c45914ebb8dea 0x327a591c6c30de6 0x3041794ebd8222 0x3b062908e069d7f) (w 0x3b0e17789ed17d1 0x40a762c2650cad 0xf742094ec78c86 0x3b2e31089029d93)) (q (w 0x25ea766c62f0e6d 0x1332767c7ff0c42 0x190c3444ed193d2 0x3b5632186809da7) (w 0x1b9c31c86371b05 0x16ca6c1caa70dd2 0x1a0a6a3c5af1a8e 0x2b8c32087ff1d96))) (q (q (w 0xf5c0e085b29d97 0x115c0cf87829daf 0x2fea0cfc4ad099a 0x1b1460183cf1a2a) (w 0x203a22bc5b10b5e 0xaec69a49299252 0x3b664a882069a2b 0x2a945f886a308ad)) (q (w 0x3b2c41444578c32 0x193c6ed4edb8bb6 0x232c2f188c29bb7 0x3b7e32785d09dbb) (w 0x80222fc45f1a85 0x6e472f89511402 0x135a6a1c59914fe 0x160405d80e70096)))) (q (q (q (w 0x12b426689b71202 0x6ec6bf40e78aa6 0x97c32b44d787ae 0x209422b881c84bf) (w 0x2a9435189d09203 0x1d042ea4ee18c32 0x3b8e1f681028e83 0x77c60a8e391a69)) (q (w 0x240c6ed4ee5856a 0x115a6edcae90672 0x305471c44578be2 0x26e625189b89dcf) (w 0x9a47358e2f1189 0x1aac15b822313da 0x253c16c82d30362 0x3ba614e83a501a2))) (q (q (w 0x3b5c3fb8e391905 0x166435c8b91056a 0x176c40e881f101e 0x23ec6a18b069907) (w 0x177c40f4eeb8bb6 0x176c4808edb1ddb 0x3bbe22b88da9db7 0x242a1d4c1690751)) (q (w 0x2392733ca031cce 0x350e2ed8b051a86 0x1fc4a985a31289 0x223e4478c4e8b47) (w 0x178c2ce8edb18c1 0x155477484cc9db7 0xfa447a4ee9895a 0x1fc2ed84ad1dd2))))) (q (q (q (q (w 0x1fc2ef85e31db6 0x20244a6881e9db7 0x240440e86c30bc2 0x3bba480c5db1052) (w 0x17846a1494d996a 0x25341f48d4391ea 0x1fc2568edb1202 0x313c556888f0a92)) (q (w 0x24064f4871e87d3 0xfa61f483350676 0x178c465855f1d79 0x154c6f0494d80fe) (w 0xbba556c71f18d6 0xdd41fa83bb057a 0x36746a586b903be 0x297c2f0883b09ae))) (q (q (w 0x1c7c072855f12b2 0x2534556891700fe 0xfa4380870d0e16 0x154c6358b9c922f) (w 0x2c3463088cb1dca 0x1c2c03f859d0bc6 0x253648b83e90e1a 0x154c40d8ced0e3d)) (q (w 0x17846414aad98d6 0x17844684b9d904a 0x386477288d191ae 0x25345568b9d1dd6) (w 0x1c34385807f122e 0x23c4422494d87d2 0x1c2c03f88291a86 0x25321f4c3e90e02)))) (q (q (q (w 0xfa61f48917066a 0x168a48bcbf11805 0xfb476345a381ca 0xfa4478882c929b) (w 0x2e763108e36955b 0x1ac41118a011dbd 0x26fe1e789be97e3 0x1a240ed81ef1411)) (q (w 0x2d3c2488643129a 0x37c3eb85290a7a 0x320e2488ed29413 0x177c4368a090e3d) (w 0x1fc55685db1022 0x102c7004a0987d2 0xa24341868b16fa 0x1a8c55289ad065a))) (q (q (w 0x20440dc8b310b62 0x176c504886b0c32 0x102e55683e900fe 0x33fc504c3c10995) (w 0x1784408886b10da 0x2ab420588730bc6 0xfa403f85db095a 0x1a8c72f80368817)) (q (w 0x1e6c03885d6806f 0x25b471e8b170182 0x31ac2848847056a 0x21b440884df098e) (w 0x142603f886b0bbe 0x177c28480e71045 0x2ab403f886110d6 0x2e9c5dc85530e12)))))) (q (q (w 0x39e1f4840b0cba 0x27f41a08a1f0b09 0x39c0dc8c6b108e 0x154c1f48811155a) (w 0x102c32e8ba71772 0xb5c1538e7a81cf 0x251406880d701c6 0x1b5470c8847022e)) (q (w 0x166467f85b10782 0x1784435886d0372 0x204407388730bc6 0x1fc2ed840b155a) (w 0x32c2073c3e910c2 0x192456943e98c86 0x1a021a1c9c90686 0x40b8c96)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,207993875794555023565875363844),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(20,792726454290980997),(25,2150098844208105591415719610859524),(27,76473819401111317408718998),(45,13825794191),(54,572017632124346423),(62,69826371108929),(63,6980034645),(72,1067447680156934276),(86,532369531816794499237045960839),(115,139094060081216),(118,468430992672219143),(128,116560313417877),(129,1071984270166769830),(143,9445746381770603176093),(160,9445881505704490721435),(162,571992890830938144),(163,32040297616812779986280454),(164,1071984270166507591),(193,2292182188181463838263381710028846),(194,53331682893841),(207,252569087933722976595558703110),(208,1148557009173881015),(209,1080994217999302833),(210,8781695141208258961583),(214,1315079681447600132),(215,1315106069726666756),(232,1324087980348203014),(233,1324114369164197927),(234,1324114368627269638),(244,609136625549358428175966994566),(250,14160666644),(251,105007723020320),(253,572017632124526614),(266,32038895677780574146494492),(269,14905541226988472623148),(271,38387564232378275183771710),(272,91813382119446),(273,12483674284),(281,8892402627796626940069),(295,30239925592079),(297,9335065917328211648672),(303,1080995317645164721),(315,35738154803217),(323,102266461036689),(325,1139534413736370321),(330,1148557006153900192),(332,77380587593332631719485585),(336,18777597050402363529304283675741339692),(337,53330676514864),(338,46733808074805),(345,163425616602537183589726994436),(353,31435797993673398306627605),(359,626455393059973521956687487112),(366,572008833883758630),(373,8523538497),(374,104465886920854),(378,67708074096648892068585638),(390,9076798002144061571207),(401,32038784983802034472189980),(403,1148541612990996637),(404,9445872482560169549984),(405,103915996954781),(407,42540468506036743741594133699188523060),(411,132503634845865),(414,1031424932129906845),(417,77380661434357068613476509),(419,1135012671898681500),(420,9408969986663605567636),(422,67625669918740),(426,554003234286264358),(448,55313890842610679671480414),(454,69823350931504),(456,257522661737749244834262409248),(462,77682560577619534850367654),(464,12012994615),(468,9445602263833277620257),(471,80273342496835),(475,224307217989731),(476,108311694327940),(477,109411205955716),(478,116008275722372),(479,124804368744580),(482,9408979020804116955332),(484,1459212463857246212),(485,30225949706249592599789572),(494,1026937276964839556),(498,1468229559387799623),(499,1468220762757849094),(500,9076883579334148505807),(509,1035945575865442438),(515,9076883578783452749993),(517,77380144848956864553672879),(529,15053020595190753755202),(531,112709740839044),(533,144296838723706290810587421937615167987716),(534,113809252466820),(536,47832446869511),(537,120406322233476),(538,468429893160902701),(539,76171182104294251924881541),(543,2988719334706387304468),(545,53332152950839),(549,9445818464106941358256),(555,9445872508951535820988),(557,508966138500735024),(559,274853518949503037197898629126),(561,508963938873499696),(575,51682885427238),(581,277330608654923736974124138512),(587,77379554490087314904318097),(592,72845344589573134576918664),(596,91816603738213),(603,15052948535398095282194),(610,981902380739747986),(617,15089914069593136472110),(619,127008962322565),(624,122407539720160235898421252),(635,999917878962077846),(638,123709488226454),(646,468430991934283783),(648,30830486412040401280090116),(672,138553499222172),(675,53332622712861),(686,88255422209552704338296836),(687,1080962874132307989),(690,1153061707239112815),(715,1040435979809554582),(717,15436906723),(720,3726688205987186515988),(721,454911396824932405),(730,9335083949869669785764),(742,69826370871355),(745,9445881510650816422063),(765,468430992672546863),(770,65289300052602024003633172),(771,46733606690845),(772,77078356138428423997939765),(773,62126769553425),(777,1639371844329701420),(778,33853944681723146380099628),(779,1639370194458083372),(788,1080994217999302828),(789,1135039063399170220),(790,1135037413527748780),(799,13503584177088541343790),(809,1144046262788341966),(810,1144046262788341934),(811,1080995317645164718),(812,1144046262788145326),(813,1144045712428351662),(824,9408979023553701093566),(830,2292174757820739162940200808988716),(831,9408979023552627589310),(870,9076816018191502762162),(871,1144052860663316666),(891,1153061708313116862),(892,1144045712428294318),(905,123616465476733269268643844),(907,1751936540138848260),(908,25994783133581884581265412),(909,1769950938648330244),(910,1787965337157812228),(911,5839167508),(912,1751958533056086060),(913,1823994134176776196),(914,1842008532686258180),(915,468429892288651341),(916,2435051291319650533380),(918,3252489),(919,3318025),(920,3350793),(922,3318029),(923,69826371133495),(924,3318043),(926,2400521),(927,3252517),(928,628947897750361596845895303334),(930,3186983),(932,3252519),(933,609136625549358419929361334407),(935,126450683084828),(936,1769972931565568044),(937,1044949476047913029),(938,1783483730447679532),(939,14352044320389790793794),(940,1819512527466643500),(941,1842030525603495980),(945,3350833),(946,14499618272979467206722),(947,14794766178158820032578),(948,6510215233),(950,1842020080779714564),(951,2679109),(952,3219781),(953,262473514794756239832709087236),(954,3318085),(956,15302434965),(958,3252551),(959,1144000075715485717),(960,3318087),(962,14942340130748496445506),(963,14757800630218742456338),(964,14610298737421724516418),(965,3318097),(966,1008892084881104917),(967,80273342496875),(969,92368775725188),(971,1026900988382969956),(972,954843394345042004),(973,864771401797632064),(974,138548264091780),(976,32946918338680239438708780),(978,1143994578694602878),(980,1080944183911415920),(981,963850593599782998),(982,819735405523927094),(984,869295345141883030),(989,657604719426961424),(996,139649251729473),(999,1040457422433869993),(1004,1491011),(1005,54429382639636),(1012,15100870813),(1016,11275575392),(1017,633902075796053850299794063534),(1018,62128917061649),(1019,9335097462319832539309),(1020,1035908187637710950),(1021,77380587593332632860598448),(1022,125908511531156),(1023,1148557009375518910),(1024,633902378470131511091019571369),(1025,1108016365720871127),(1026,8560104498502420471974),(1027,8560329680133324923046),(1028,1148557008569901247),(1029,631423777755100336306609701014),(1034,1008886589873487968),(1041,1139514621720789020),(1048,810728206269186100),(1055,76472380379407893694480530),(1060,1085493418707820751),(1061,47833118335029),(1068,11275001941),(1073,1134992872366907445),(1080,8854932610720404930640),(1085,1148538315999994054),(1087,1085493419378909320),(1089,8892362091552226476165),(1090,1062977070777794597),(1091,572024230267854903),(1093,8560329705973257527462),(1095,139100301221973),(1096,8560329705973257527465),(1097,1148541615004549255),(1099,32989040254996),(1101,99516809379987),(1103,1031423831812767891),(1109,30225949706249592599814150),(1117,8275485590897981956027835883208736),(1124,4685936904520870584342),(1128,1080990369707794532),(1130,53331481894944),(1135,6752310062980900307046),(1140,454899300049461268),(1142,9445818463006959730857),(1144,5839167541),(1148,35738154885149),(1149,1080990366620786742),(1150,1107989974220185750),(1151,846776247090651269),(1152,98966516195413),(1153,140200686117036),(1154,69825297276990),(1155,8523332619641111781512),(1156,46733271195701),(1157,46733271162933),(1158,9408812373322977894598),(1159,46732801212438),(1160,30225580658762184805916678),(1161,1071984270166614182),(1162,47832447057940),(1163,77380587593330981445533873),(1164,1153061708313116883),(1165,69826572509271),(1166,8523595831),(1167,51682885394454),(1168,34088551882774),(1169,47832917008437),(1170,9408839395470833500310),(1171,47834259308599),(1172,819747499681701973),(1173,972894631594459269),(1174,972894631594729605),(1175,32989040255005),(1176,1139534414608760884),(1177,495453140528439366),(1178,71335183677961894102401192),(1179,9335137996365948010692),(1180,1062975421309026473),(1181,56631627399206),(1182,8338793068526037368886),(1183,9076843046387410722982),(1184,1040450275608510614),(1185,1004372544080191591),(1186,47834460618772),(1187,1153061709319864508),(1188,572024229194113079),(1189,1026943867390058592),(1190,1085495069048955046),(1191,135802303979668),(1192,106115355779241),(1193,30240126828564),(1194,105015239254048),(1195,262470492037476332793191841836),(1196,1026919677798555669),(1197,968374537145360519),(1198,103366241001619),(1199,117110606307475),(1200,9445818439365111021737),(1201,118210855846020),(1202,1148522370866495638),(1203,8892371098751481725124),(1204,9408978994412616229012),(1205,572019281996005438),(1206,103366375415956),(1207,1044953874564694152),(1208,105015844151461),(1209,1040432130579153028),(1210,8781695141206178586793),(1211,1139511323186667668),(1212,855784546259771542),(1213,140200551833772),(1214,69825297342526),(1215,116010759012502),(1216,46733808001044),(1217,127005405552775),(1218,1144046262788087982),(1219,72846562326919316090921136),(1220,77380144857964063808397509),(1221,70126220825214540153864254),(1222,67623522172948),(1223,8560158544446727987336),(1224,77380587593332631719485609),(1225,8523538487),(1226,968374537145335958),(1227,1085473624411127944),(1228,8560262135479393320980),(1229,100616454529047),(1230,1044961022799683748),(1231,45633759518740),(1232,69823350833184),(1233,69825498456112),(1234,9445881522749001547998),(1235,262468981064678267941168398340),(1236,1148518522240204950),(1237,76171182117838041390874820),(1238,139100905971886),(1239,32989040255012),(1240,9445818439364641202336),(1241,38387453542906633537437732),(1242,100617461989524),(1243,572010484829143110),(1244,9445872508951536083120),(1245,8560081976655388745861),(1246,69825498578976),(1247,1139538264443338957),(1248,571992890495336480),(1249,9335160511064274591891),(1250,3837386668333064380454),(1251,34088551882790),(1252,139100905914525),(1253,47833118335014),(1254,69827176439870),(1255,9224412492627606724791),(1256,8707908163813706997842),(1257,1148518521837527190),(1258,1139511323186667653),(1259,571992890495377446),(1260,9335160511064878760114),(1261,46734747541533),(1262,8892344059559316553885),(1263,6510329921),(1264,9445818464106941382829),(1265,633901471333153050184327495884),(1266,140204578291884),(1267,62128917299217),(1268,98966516178965),(1269,14026547232),(1270,1153027620096827559),(1271,5704671252),(1272,46732801245204),(1273,633901471333153050184327233708),(1274,9076816018191838306482),(1275,10133700628),(1276,69823350931488),(1277,9999917124),(1278,103366375415972),(1279,9076883578782177681577),(1280,1040433780048076967),(1281,46732935602212),(1282,1144006672517021758),(1283,1148550409084117152),(1284,13221142610),(1285,3691249684),(1286,9335160511064610136211),(1287,382843355278901268),(1288,1080949679992774677),(1289,99517749108884),(1290,46732801359908),(1291,633902378470167539337880051891),(1292,35738154827793),(1293,53332018651189),(1294,9335097462319832473764),(1295,105563586043937),(1296,69825297104947),(1297,972894629648466067),(1298,869299193499615293),(1299,6510329885),(1300,9335183005420965167254),(1301,609126650398519927660924878935),(1302,60480052568102),(1303,3691397158),(1304,14966071328),(1305,30238717313031),(1306,1040437078246555702),(1307,9999482902),(1308,4362526758),(1309,9445881522749001547966),(1310,74357498236005667501957255),(1311,30240126844950),(1312,139652338819167),(1313,8560320698775009263749),(1314,29139205685253),(1315,53332153073696),(1316,29139205799955),(1317,9224480046622218576019),(1318,47834460495901),(1319,35737819324454),(1320,14942254549157745410052),(1321,8523620384),(1322,9076622340864583655447),(1323,972895731307806868),(1324,486445941139071012),(1325,4058752127208035762198),(1326,819740899793092629),(1327,819754093932625941),(1328,572024230469492830),(1329,139650863194285),(1330,14362534021),(1331,9076667379610442629270),(1332,74357239914028594649227462),(1333,9076811514592278274246),(1334,9076770979995400183955),(1335,972895730301067411),(1336,9408965501208202059959),(1337,106115557138606),(1338,106115557081245),(1339,1026924081684324520),(1340,9076694401208206639236),(1341,1139510767725756444),(1342,572008835427319828),(1343,1031430430090764457),(1344,752161617890566242),(1345,794711),(1346,9445602261084499345565),(1347,7181320242),(1348,1153060609606516845),(1349,77380144799408473029337248),(1350,9076870067985174544455),(1351,139654888939607),(1352,139654889914463),(1353,1107986125593821207),(1354,1148550411634393254),(1355,9445818439364976763040),(1356,1040435979809603759),(1357,53332622835729),(1358,1148524020133937318),(1359,103366240837765),(1360,9076843046387409870919),(1361,105014636109975),(1362,9445872513900143747260),(1363,8523595835),(1364,103366241058837),(1365,9076843046387410083975),(1367,124807187701924),(1368,1148544913941799047),(1369,1031432078955454612),(1370,9445818464106740195504),(1371,9408852906269715513494),(1372,9445881516150992003248),(1373,1040432131183132807),(1374,8892344072204706979976),(1375,76775866208404963610247316),(1376,1031423832416747653),(1377,1108016912255041711),(1378,9445881522744773197999),(1379,1107986125795221654),(1380,69825297096763),(1381,495453140528439334),(1382,1040435979809628310),(1383,8560329700476370092167),(1384,9408852906269715611798),(1385,9445881522748464226476),(1386,4685981960860727042096),(1387,1107986125593821247),(1388,1148518522441531542),(1389,72846082459336082153635976),(1390,56631627014151),(1391,1148524020133961878),(1392,9445881522745175892149),(1393,1148550411634352305),(1394,15944260919304),(1395,116558702747783),(1396,139101174472878),(1397,1135011022027219100),(1398,69823350874141),(1399,9445881518900173586611),(1400,9076870068535266418886),(1401,77380661402831873436532908),(1402,17282012711237326575327518455906025508),(1403,633902378470275642222282490038),(1404,8855473082259450224692),(1405,139650191073343),(1406,508942496181780497),(1407,959366238378991749),(1408,824258248953725061),(1409,1080989266974941236),(1410,1144046262049292393),(1411,1080989267109158966),(1412,138554573095017),(1413,1080989269122424916),(1414,131956831232101),(1415,7785350250756039655556),(1416,35737819324445),(1417,1946337300),(1418,1135033561142566982),(1419,103366241173637),(1420,5704810525),(1421,6936790980428728803396),(1422,131957302001829),(1423,77380587620358628872519861),(1424,382843355748802580),(1425,9445881522749001294014),(1426,1787965339640979460),(1427,69825498669118),(1428,123314603042287727034376258),(1429,6510305312),(1430,9445881521099733065823),(1431,62129588469808),(1432,9335137994714465509540),(1433,47832917008403),(1434,4161200147),(1435,10805764116),(1436,69825498669088),(1437,9445881522747390746814),(1438,5704515603),(1439,131957302001836),(1440,47833453936695),(1441,8818052631172441571373),(1442,77380144848956864486310063),(1443,7969930302377627287687),(1444,1148536666665402575),(1445,1823994134915096582),(1446,572019281996062790),(1447,981897982156210240),(1448,62870636594536924620849285),(1449,69822679752751),(1450,9076798002144061571095),(1451,1144034165945630846),(1452,7674638256169058181253),(1453,9408979023552426025150),(1454,62128917159968),(1455,1139543212245418148),(1456,9076843046387410346119),(1457,76774722469722402436710526),(1458,4161200178),(1459,9408965508355497582782),(1460,69827176046639),(1461,132502493905041),(1462,69825296998447),(1463,1148557009039663292),(1464,549710667369743584149977751590),(1465,127008492937429),(1466,3099395315889445421062),(1467,1108007568553975958),(1468,9408979023553701462238),(1469,58830852235300),(1471,9408924967160811806901),(1472,468430990793400358),(1473,1135025315879510148),(1474,30239858483222),(1475,468430992873758767),(1476,59380540940324),(1477,32040260844939413081341956),(1478,3837386691975785865248),(1479,106115557138460),(1480,1139516820879220884),(1481,77380661380308928101482672),(1482,486445941273698372),(1483,9445881522748330090677),(1484,1139516820879220900),(1485,9445881489759759950000),(1486,77380661434357071431966889),(1487,436884902144081949),(1488,8523702366),(1489,69825297129531),(1490,1157565308946219072),(1491,141295700803648),(1492,869294244891885596),(1493,8560081978854747472005),(1494,468430992873545735),(1495,1022376496021151780),(1496,1783483730917580844),(1497,108312969494662),(1498,77380587620352029118341288),(1499,1026940575633997924),(1500,1157564208629153856),(1501,127008023158934),(1502,968378385771700374),(1503,9298118379386046660742),(1504,9408924972110090526889),(1505,972895727079120967),(1506,972895730300346391),(1507,35737349513248),(1508,58830852235332),(1509,69826370846779),(1510,77380661434359820882550991),(1511,9445881522748665594029),(1512,9408979020801700782261),(1513,981902929958592644),(1514,5172633490890096238072543470485671),(1515,74357830281905344559374511),(1516,1148557009375109293),(1517,981902380337037398),(1518,9445602263833748308143),(1519,9408947493957323702462),(1520,972895731106373767),(1521,9408979020803646873781),(1522,9408947495606255362220),(1523,959372835784401053),(1524,74357424264358147099312296),(1525,77380587633869978248642737),(1526,8560329700476840444040),(1527,8892371093803612373128),(1528,77077581330138582339649705),(1529,6510207008),(1530,139654888955999),(1531,6510329936),(1532,77380587633869974691815598),(1533,981897982156251301),(1534,122408425186410819356295234),(1535,119688342092277903713206338),(1536,9076883579334148350118),(1537,132504104681649),(1538,954851641688998020),(1539,609136625549340423124380074134),(1540,869294244891959444),(1541,1080983771162443888),(1542,3984965149814424215629),(1543,959376134184804486),(1544,118211795656837),(1545,8560262142083711697029),(1546,9334921796642577686697),(1547,1044953874766020741),(1548,70126110225840185393381574),(1549,7969952822025031950483),(1550,633902378359595187678180262094),(1551,633902378470248625024578281678),(1552,999917878961954951),(1553,1148557008100139191),(1554,77078319244940828349309135),(1555,77380661420849022000152751),(1556,959366238379032733),(1557,981902380201853007),(1558,1144046262788169902),(1559,77078356079876674463203382),(1560,4362461201),(1561,1107989974488637606),(1562,3837386693622905561120),(1563,1777731),(1564,1787957642321502229),(1565,549493036985049138),(1566,4362526770),(1567,1468220762757849127),(1568,463906499438460975),(1569,463901001544548359),(1570,17614360195764928077450771906454241284),(1571,468430992672694351),(1572,70126220802705890684838024),(1573,53331683303456),(1574,9076653868811560542377),(1575,6308946005),(1576,1157564200911634496),(1577,6778691589),(1578,1157565308946088000),(1579,9445746397715736682656),(1580,1035950524204638342),(1581,1148550411634647206),(1582,1139543209829392544),(1583,77380144830940816776732848),(1584,131956697530473),(1585,9408979023553499766974),(1586,74356907868122320588816534),(1587,4169450606599229415441),(1588,77078356160951919358492861),(1589,51682885673015),(1590,8412530547011919970436),(1591,131952670482535),(1592,131956831748201),(1593,8892375604550803300525),(1594,53332153073729),(1595,1062977070912282788),(1596,9076770979996407218326),(1597,9408979023553701093557),(1598,116559038292103),(1599,9445881521098123124919),(1600,794718),(1601,9445818460808339382448),(1602,77380661434330680401559725),(1603,1040457421158785193),(1604,139649251811423),(1605,69825498636353),(1606,1035925232349929606),(1607,69520245214845237038596230),(1608,9445818463007429894320),(1609,1031423832416821381),(1610,508966138433806372),(1611,9445818456959444770976),(1612,5839020087),(1613,5704802357),(1614,9224480049372071608498),(1615,6509740052),(1616,6510010388),(1617,29139205857302),(1618,53329870954518),(1619,53330676203540),(1620,35737819283488),(1621,122602056712224),(1622,30240126795805),(1623,122609573044256),(1625,1148545463832297679),(1626,9408979020801700700329),(1627,9445881521099398504670),(1628,1071984270166999255),(1629,9445881516150522241214),(1630,53330676531260),(1631,9076798003793396162710),(1632,382841706011574301),(1633,70126147096801536703266948),(1634,1062977070777917636),(1635,1031443076219551892),(1636,8892375602351109079176),(1637,5132046386948918436925387528782000),(1638,9445872513899807908013),(1639,9408979020804116619421),(1640,12818243634),(1641,508967237945409606),(1642,4362526773),(1643,9076770979996205965462),(1644,4161200181),(1645,972894631594926228),(1646,8523276341),(1647,53330676531248),(1648,53330676473904),(1649,9335137996365948010660),(1650,77380144857964063808102545),(1651,1130525566757953671),(1652,35738289143837),(1653,9445881516150522306720),(1655,8523358268),(1656,77380144848956864553558185),(1657,9372026980360896454806),(1658,292768064196575261),(1659,77380144857966262831538351),(1660,1040432130579267720),(1661,846776247426293908),(1662,1031443076219043987),(1664,571992890830938160),(1665,1067468018236063792),(1666,1071984270166909094),(1667,571992890495352854),(1668,571992890495377430),(1669,9482765963555997745204),(1670,454892702778163205),(1671,8523620381),(1672,9408979023553500029150),(1673,77380144848956864620781744),(1674,1040435980078080166),(1675,1107989974220185766),(1676,1148524020133838998),(1677,1040432131183288470),(1678,32038674276312695781498884),(1679,98410317651988),(1680,1148522370866495654),(1681,712771),(1682,7969952820925654245509),(1683,1031424932129874068),(1684,71637415128356456358346950),(1685,76472749255711228795732020),(1686,981901280825409620),(1687,1144046262788145329),(1688,9335097462316812542088),(1689,9224480048822248685746),(1690,1040435979809603750),(1691,47834460635158),(1692,72241878047170970334658756),(1693,5839044627),(1694,9408911461862038323398),(1695,9408924972660920205478),(1696,1085497268072390852),(1698,584377824689863841435209760933),(1699,626467786025566774630070681732),(1700,88859885128367218314625030),(1701,1040457421293019305),(1702,30830043577577798159613956),(1703,123709689569415),(1704,423386197889835030),(1705,51682885484599),(1706,1139542654636695573),(1707,3557007382),(1708,9445872506202622533789),(1709,131957436235919),(1710,9999933505),(1711,33539064520742),(1712,9076667379610442653865),(1713,47832446959624),(1714,35736074240020),(1715,9408979012556504359090),(1716,1324087980348203017),(1717,51682885648403),(1718,4169432590551519699012),(1719,9408839397120100843670),(1720,47832447107091),(1721,77078356066365882695024742),(1722,468430992873914404),(1723,139652338819104),(1724,85771571437601),(1725,391851654179504150),(1726,508963937866604583),(1727,1040457421158686884),(1728,999917878961578119),(1729,21103786607845476247582132495257681956),(1730,1040455223679320279),(1731,8523726935),(1732,6107619410),(1733,572017629976780822),(1734,47833453879334),(1735,4362256392),(1736,5839003656),(1737,1035953270835454006),(1738,139653010940110),(1739,262463237744553761983627837444),(1740,19949268479188366558019588),(1741,1747451633954234372),(1742,76775645023141753464930473),(1743,981897982156111924),(1744,572019281996062758),(1745,1319590975911280644),(1746,32038674285319895036256262),(1747,1008926177124515936),(1748,9445818464107210014925),(1749,9445872508952140120269),(1750,2150190460839210870385628521054212),(1751,4058752127205888016406),(1752,999917878961954963),(1753,633901773380077451713015414940),(1754,972890232743035016),(1755,7969952822025636069509),(1756,1044931881915957381),(1757,116558701961237),(1758,4685909895568966721557),(1759,5838733332),(1760,5839003668),(1761,864795044384989340),(1762,8560329705974398263431),(1763,138553096519884),(1764,77078245480485829779841196),(1765,74357719596934552016576681),(1766,14905446628856175190060),(1767,981897982156128310),(1768,14905446628856040955950),(1769,423386199232012307),(1770,1071983720276615337),(1771,138553566380241),(1772,1144038015041675390),(1773,1148557008704118973),(1774,1035947774888738918),(1775,46732801130504),(1776,1008905279020638229),(1777,7969930297429825233041),(1778,8523368653935823323305),(1779,9999933525),(1780,74357129229051205103435926),(1781,6510215185),(1782,7584096273),(1783,1112515014659842217),(1784,69825498636320),(1785,572010484829003831),(1786,8523358256),(1787,2150170653798360943369593620054020),(1788,9372053975570247237780),(1789,9445881489759290073248),(1790,9445881489759759859872),(1791,7121294493398921978023),(1793,138550545391637),(1794,138553498263639),(1795,119860593524904),(1796,74357129233564150579642518),(1797,1139534412863152149),(1798,8707908163813706997813),(1799,77078097622773475076047017),(1800,9372085523853691494421),(1801,5838905373),(1802,1148557006153785504),(1803,5838708756),(1804,1031427681043259561),(1805,9076667382909313130665),(1806,9371756706652450627649),(1807,633902378470275643323539177662),(1808,1139523968308584512),(1809,1076417492459233350),(1810,77380587633869977779019957),(1811,77380661434357069687201961),(1812,981897982155915292),(1813,743153319124181090),(1814,1062977070777655460),(1815,9445818464106471358633),(1816,109407715909714),(1817,761199607497687089),(1818,454899300049502253),(1820,106115691372716),(1821,76776124422288495694487573),(1822,1040432131384615062),(1823,508942496181903392),(1824,508942495712141344),(1825,846776247694762153),(1826,1324114369768120326),(1827,53332622368789),(1828,574473699359187614263772512390),(1829,1067443828376248418),(1830,59848580340443732211957862),(1831,1040435979809603753),(1832,42540184495352216104079571086353113257),(1833,75564874335436931207626906),(1834,1031430429688012936),(1835,596741507091464576815783280772),(1836,1842018981268070406),(1837,8412539555859099582492),(1838,572024230469156911),(1839,9335097462319832473769),(1840,69825632911422),(1841,141303419248704),(1842,4685981960860726591535),(1843,10773348945742050795524),(1844,88255274419400942188396548),(1845,74357830281905344559308966),(1846,6510272577),(1847,824251651749404776),(1848,633901773564472832106287243433),(1849,572010484829167671),(1850,9335137994716478775460),(1851,7121298999746992775313),(1852,262470492295739762522475110406),(1853,2069021206831414924164520474722308),(1854,4169459615997977010213),(1855,69826370846771),(1856,4058752127208773836847),(1857,4169432591651031146543),(1858,123708883837075),(1859,9334903780586948034588),(1860,2435145868011806728196),(1861,30830043577577798159638532),(1862,633901773564549393299952541865),(1863,9408979015306290381007),(1864,77380661380307278431117481),(1865,1085495068914720932),(1866,9445881521099398504543),(1867,1008928926306238620),(1868,3136216737647807332357),(1869,1112516666678870180),(1870,1035927981732978822),(1871,262463238002884740209226858500),(1872,9445818463007429730480),(1873,42540184500304883287636205883685912752),(1874,17614360195764928077432756408097587204),(1875,76775645023141753464889494),(1876,508960088569397265),(1877,88255274473445787856699396),(1878,572019281996005441),(1879,270245116042616837),(1880,382841706145816605),(1881,32038895677780574146437148),(1882,32038895686789422668619804),(1883,633901773564603428798832500905),(1884,453124441942654536740139360338),(1885,633902378470293669817414828225),(1886,6510272532),(1887,9076622340864584360083),(1888,1139534414608957608),(1889,5192905994554511962466671706652840),(1890,1080995317645164711),(1892,574473094822490829554969542788),(1893,77380661434357071499550913),(1894,131400163139639),(1895,9408979020804653899959),(1896,98966516179026),(1898,77380144848956866097184975),(1899,1044961022799421573),(1900,8560158547195238596744),(1902,1080989269927731296),(1904,633901773564580930591904145490),(1905,1071984270166843558),(1906,9335092938926110187689),(1907,9334921801040758481065),(1910,126455112343653)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720462,get4 s2720462 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720462 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x88a284c5311d81 0x175e35186c717ae 0x31da36ac16903ed 0x9040a94aad8bca) (w 0x2df632b8a3a82a7 0x2df25ebc7231ba1 0xc0c1a24b7d9646 0x31de1398dd0868b)) (q (w 0xa820d2c64f0349 0x147426242a18c66 0xaec4e7830f019a 0x13162828d84819b) (w 0x2bfa28ec5751add 0x1adc4014aff856a 0x32c62f88e929007 0x2f324a6c5eb1299))) (q (q (w 0x1c243fd4bcd8dfe 0x26e638489b88ff7 0x269a1f4c5eb07d1 0x8ac30a43b5876a) (w 0x269e2598d888c2b 0xf2a56ac5e115a9 0x1ad46e443cb8762 0x301e35b8c0699db)) (q (w 0x144267fc6bb1c11 0xecc45545118766 0x27760ca89dc9157 0x10da6a1c6fd1c4d) (w 0x1c0c748443780ee 0x36163828eca9adf 0xd0a6c4c55b13cd 0xec43b943438dfa)))) (q (q (q (w 0x1dce15a8a168763 0x36b20c1c5fd0305 0x1c2c75b4a178766 0xa862ff82a09b5b) (w 0x2712665c9b91995 0x1c0440049c5839a 0xcbe37e832e9003 0x39ea6e4c7091d19)) (q (w 0xd044ae4c999932 0x22ae02288aa9c03 0x1a22197c341065d 0x39d2704c4910c96) (w 0x159c7564e278372 0x1b6c0d183ac9c6f 0x1a6c35382f68347 0x24de2f889369cf7))) (q (q (w 0x3a118c2310ccd 0x251a746c499091e 0x2a843744e9188a2 0x25ce26b89729543) (w 0x692749c0df0fa1 0x166406682230bce 0x145c37b40cd92f6 0x3894341853f04b6)) (q (w 0x192466786190be2 0x1bf43618aa5135a 0x389607487d4999f 0xdfa75bc0e90fc5) (w 0x370e6e18b7d0606 0x249c171804d0a21 0x2ccc25680e3022e 0x38ee71d885e9667))))) (q (q (q (q (w 0x34442d89771421 0xf5c03883b89d83 0x227e559889f1a62 0x81a559c0df0fc9) (w 0xcb44d6833703ae 0x9cc3ad432d92da 0x26b467d4d3184f2 0x3b2e776881c9d8f)) (q (w 0x1b0c0d289ad0199 0x207c2cc87f71052 0x1fde2ed8c6118de 0x67a6dec5531b79) (w 0x67e25684e50096 0x1a02769c56d1c0d 0x2a9425189ad0c92 0x186436186fd199e))) (q (q (w 0x132c22f871e999f 0x21541ad811b0dd2 0x154c27289b70096 0x2fea08dc4ad01ce) (w 0x189c50e85af0a52 0x1b0c2cc89c9019a 0x29343e840cd834a 0x131c26f8cb3019a)) (q (w 0x31842ed8599137e 0x1fc4068c6f103e 0x15247188d3c819b 0x17540e589ca88bf) (w 0x1fc2ed8d3707be 0x20a435889cb823a 0x3184637881f0b32 0x274250ec80f01ce)))) (q (q (q (w 0x391c26646d38da6 0x32dc2a484ad09ca 0x1fc76586c30dfa 0x206c5e68ed2949b) (w 0x32dc3588dab149a 0x176c36186fd0c82 0x39c3e4807f1d96 0x166430c89d08f93)) (q (w 0x12c21d83ca949b 0x139427185810176 0x941e083c50a92 0x206c41484cd0996) (w 0x16063e4859d095a 0x1fc2ed8a4d0f91 0x67c41d4a4d895a 0x38c61d9807f0b76))) (q (q (w 0x391e34e86ab05e1 0x203a769c61913a2 0x1ba41a78ed306b6 0x26dc3e485db1c62) (w 0x206c2a984e5020a 0x39c2c0807f149a 0x379c6fc4ed3895a 0x18642ed85af0d3a)) (q (w 0x139408286dd0f92 0x160403f881b0aa6 0x12b45048ed3095a 0x16ec036880e9bf3) (w 0x26dc1d98df90236 0x1604526881b0aa6 0x1b6073807f095a 0x148429886471c0d)))))) (q (q (q (q (q (w 0x176c41484a30d02 0x1f2403f87090c32 0x3514556411b80da 0x9bc1c643b38b32) (w 0x46c77083111372 0x12b43e4806d0e12 0x1b603f80e70bb6 0x31842cc89cb01cd)) (q (w 0x1fc637881f0d62 0x1b4066880f00da 0x159c55084e2819b 0x46e25686b906c2) (w 0x166406688290bb6 0x39c6308c6f103e 0x20a4494806d00fe 0x1fdc50e40cd819a))) (q (q (w 0x1b426f84c7019a 0x166408d40cd80fe 0x1b46308c6f103e 0x39c066807f0bb6) (w 0x46e2b18b3280db 0x1b6066806d1251 0x2114520819f09c5 0x33625684df113a)) (q (w 0x1bf43ff8b9d12f5 0x33606688ce833f 0x1bf4320845f196d 0x176c25680cd0d86) (w 0x14421c6c5b900fe 0x15e405d802508aa 0x12c28b84cd0996 0x32dc2a484e509c6)))) (q (q (q (w 0xe3435180cd0dfa 0x2ee2dc84ad09be 0x39a066c3df1a6d 0x271c6e7438d9c3a) (w 0x72c0ef85311262 0x15b427183df1a7e 0x1ac45e6834f0a92 0xe3436187ff196e)) (q (w 0x176c25680bb0e12 0x23921c6c06d00fe 0x20ea22fc8db0bbe 0x23122b1c8390bbe) (w 0x160603f85df1cda 0x26444e9844310a5 0x31d42728479020a 0x12b42c088c30aaa))) (q (q (w 0x117c37e806d0bb6 0x1606073807f071a 0x21523e4c94b1189 0x168e03f85df0b46) (w 0x1524272810513a5 0x128c4c8897b15e6 0x1b42ed84ad0d6a 0x1fde03f845f0dfa)) (q (w 0x1fdc2d1884b10a5 0x39c03f838d0ac6 0xd3c374438d8b02 0x40c355862f05ee) (w 0x13941ef81050baa 0x16062a986b9136e 0xe361c682eb01cd 0x2ee07382eb0175))))) (q (q (q (q (w 0x14c45fd84a31da9 0x16bc05d87090a42 0x1fc2ed8599155a 0x1a2a05dc38d0c32) (w 0x168e1ca826f13d6 0xcbc18887d3030e 0x211441b86fd128e 0x1fc2ed80e711e2)) (q (w 0x1b41c686190b3a 0xd8471886e8865f 0x39c2568553136e 0x1ba42dd84e2871b) (w 0xe3446283610ace 0x2ec073807f095a 0x14d448040bb865e 0x38ec09840bb8176))) (q (q (w 0x233c5b587cd031e 0x38f40ef819f020a 0x146c6ee432f85b6 0x2f8c6a18ad308e2) (w 0x2eda1c6cbd90dfa 0x350c56984710a36 0x2f641c685df17c6 0x166c22f8d670dfa)) (q (w 0x1442197c2b5065e 0x249c09a85510862 0x38c0c68c6b022e 0x217c1c6c4ad01ae) (w 0x1b405d832f119e 0x1c7c2dc807f01ce 0x31ac54188508a37 0x1b0c37e8cb70a92)))) (q (q (q (w 0x1b405d832f0a36 0x364a28dc07f01ce 0xcbc28d87c90886 0x2ec03680e700fe) (w 0x176c2568580865f 0x146e03681df00fe 0x2dac3e081890261 0x77c073832f0a36)) (q (w 0x2ec0368e3d020a 0x3b1c06689fe8a37 0x1ae4082851b01a2 0x33605d806d1c7a) (w 0x46e1ad811b18d5 0x33438f8dbd10a2 0x336073832f0b72 0x39a28dc5df0fc5))) (q (q (w 0x159e03f87c91916 0x2acc06f85df1cb5 0x16ee068897701a2 0x3360668567065d) (w 0x12b40dc8a091661 0x33603680cd0176 0xf7c06889ff1d8d 0x1ae40828d370e3e)) (q (w 0xcbe03680bb1c7a 0x12b419785bb0999 0x34f2197c0bb00fe 0x5400783bf0776) (w 0x350c2b685731126 0x38443618641196e 0x29722b3c7090bb6 0x16e407385350236))))))) (q (q (q (q (q (q (w 0xcbc03f806d0ace 0x46e05d80cd0e3e 0x245228dc51b0e9d 0x15f429a851b02fe) (w 0xcbc6c980e7019a 0x146a197c07f0236 0xcbc06f857d0a6a 0x46e066807f0236)) (q (w 0x4c00a800f077d 0x1a8c5528dc9065f 0x6e473a85210a62 0x2ec06687090236) (w 0x178c72d40bb80da 0x2c1c58180cd9d82 0xe3406880e501be 0x1fc07385b91b82))) (q (q (w 0x2c34468411b8176 0x146e6e080e6871b 0x37c06882db0199 0x19fa066c0e51606) (w 0xd3c1ad8b050d62 0x249c2a4845d1666 0x146c0668b0718d6 0x39c256811b1dba)) (q (w 0x1fc05d838d0b72 0x3361348d9c8177 0x39e42085e11075 0x176c28d80d1113d) (w 0x2ec447806d00fe 0xca05dc81700db 0x46e47482cd0356 0x146e29285371c0d)))) (q (q (q (w 0x2a122b3c3771645 0xa9c17b45bb8322 0xb2471c81e50fef 0x1ae4188833915d2) (w 0x1c2437e88ce911f 0xe3c63b83929127 0x34b2468c21b113f 0x2672478c5210a62)) (q (w 0x206a480c5990bce 0x5a46df49299d7a 0x2ec29689289297 0x36e411e81c88177) (w 0x34bc10149298402 0x96e12d822292ef 0x38e436d823d0401 0x346c17686a70736))) (q (q (w 0x1a2a4c8c32903be 0x38a24dbc29d1b5a 0x272e29d85250a6e 0x5fc6b28a55071d) (w 0x86e13c821a9413 0x282618d8d1f1411 0x18bc08189131455 0x1a3c48286e3069e)) (q (w 0x160635c85530b02 0x28766e08ebd10d1 0x14b4515c5350fb9 0x69c2368976949b) (w 0x1aac48982cb1122 0xeea4bbc1df054e 0x25dc4488aab00ee 0x25de35c86ab057a))))) (q (q (q (q (w 0x22461df83bb1121 0x2192066c0cd1ba9 0x28740368dc10a5a 0x29561c4811a943b) (w 0xe24098810b14a1 0x1d62085c2c91a1a 0xe52528c315063a 0x1d6210dc38f0436)) (q (w 0xca542c317063e 0x2642550c2cd0352 0x5a40988105111e 0x252c194488f8652) (w 0x2a4c099494b8e1a 0xe74103806512ee 0x1ae4447870b0e02 0x376c400439d83be))) (q (q (w 0x20dc2c08844911f 0x223c4a581df073a 0x2ec26f8a1d0bde 0xe7600f85aa8177) (w 0x234410d820b1ba1 0x9c61388cde8437 0x1606036852d1099 0x4c40c0853b0fa9)) (q (w 0x2144088806d109a 0x27e205dc0bb0b02 0xaac16445818622 0x17643558d34911f) (w 0x24141ef862f069e 0x1ae427284e903f6 0x18bc54684e283f7 0x2d02271c6e9120a)))) (q (q (q (w 0x45c6c5862f0292 0x1d420a4c1170442 0x35343a384b5150e 0x10c411682fb03aa) (w 0x358c44b824d003a 0xaa44a9892305c2 0x75608b82db0fb2 0x14b441b81811b7d)) (q (w 0x754419853b0fa6 0x2ee05d85b900da 0xc6416682270729 0x234606e87d08443) (w 0xf6400980150771 0x14b440d43d987b6 0x10f621e866687b7 0x4d2482c0450a21))) (q (q (w 0x5d441b494b82ea 0x26460be87b492ef 0x287629d852d0fc1 0x9f46188dd10729) (w 0x2872546c7230e52 0x21a250ec0bb01ba 0x29344514a9399aa 0x2ec06e806d143a)) (q (w 0x287629e8d2c8177 0x2412546c0451519 0x139e27284e70aa2 0x15e205dca830175) (w 0x367a2bcc4250852 0x14b441949058a6e 0x20da556c0bb00da 0x2ab605d8aad1506)))))) (q (q (q (q (q (w 0x374a482c5251209 0x33cc4064ab3896a 0x111c2348012961b 0x165e71c8596888f) (w 0x331a2b3c6b50acd 0x18641e985f1198a 0x2e762928e1e9667 0x2e525dbc6b506ee)) (q (w 0x17941d94c6f8782 0x44465143b38c32 0x1a7c35682ee98eb 0x17dc24889b698ef) (w 0x66c03c8206998b 0x8641c14d1b83ae 0x240c6344383842e 0xaec6b34c698672))) (q (q (w 0x188411a86869a5f 0x1a8c5524d3788ce 0x1ad44bd8b9c9a87 0x2b4c69b89a4973b) (w 0x32da69bc6470d6a 0x15246a94d458ada 0x5a451b4d9d869e 0x372670987e09b7b)) (q (w 0x45c49183a90261 0x2e7469b8bce8753 0x37448a8850973b 0x5fc26f8837173a) (w 0x89c3ac4b9d90d2 0xe2c34a82af15ea 0x29441ac8c3d134e 0x5fc4638881048a)))) (q (q (q (w 0x10c45a58ec708aa 0x220409880d1026a 0x2b4c428811702fe 0x369a1c5c64717b2) (w 0x88a569c5250a6e 0x1b1c72f8337168a 0xcde2f986190d46 0x35407084310e45)) (q (w 0x2f660688dbe968b 0xd5c1a88b450eb1 0x248c71a8131026a 0x37ba5a2c2a9022e) (w 0xd3c2b24d37866a 0x159608b8b4114b6 0x1f826e9c0c101f9 0x196c3434def8a76))) (q (q (w 0x38462b98e8e9bf3 0x45c2b2854909d1 0x387622083c88acb 0x2e2270fc1810fc9) (w 0x17ac6414e318c1a 0x208e4118e869907 0xf6400a83bf0b69 0x14dc2928013001e)) (q (w 0x29843478eb88b6b 0xe3c13c8dcc9c77 0x4144b24e5b872a 0xf844994e75854e) (w 0x2e844774e878c66 0x21bc38088ee9d1f 0x3af61b786e89d73 0x1e1472d8e4114a1))))) (q (q (q (q (w 0x33c63858cf09d83 0x21c62fe85ff10e1 0x19aa72dca511cb5 0x2d747604ed38306) (w 0x3b5629d87e69d83 0x3b6e2fa83d30825 0xad419f8e0f1359 0x25ec69a4e0f8d6a)) (q (w 0x1c403b87a89dbf 0x29140d5839c9dc3 0x21bc6118856873b 0x3b9c38589609dd3) (w 0x17d44ce4eeb866a 0x6c44fb89a89ddb 0x383c4b689fd01a2 0x6e45cc4eef856a))) (q (q (w 0x3bce0d88ede9de3 0x186455283110b45 0x3bd637e85a38d86 0x2692645cc8b10bd) (w 0x1a74738864708ce 0x6e47138aa50b6a 0x3bb22dac6fd0d86 0x389e0dc8335155e)) (q (w 0x39c643685df10d5 0x3bde3f285e10fd5 0x282277cc00f0779 0x14ec3f74a0981ba) (w 0x175c33a8bea9df7 0x40c103832d059e 0x224402f805314c6 0x34d471e819f0d72)))) (q (q (q (w 0x137202fc1df056a 0x3b1c20389ff07fe 0x17c25e80f3065a 0x21b202fcaff0d72) (w 0x1c82196c8730bc2 0x6bc39d8717111a 0x92415582ad022a 0xb240988221059a)) (q (w 0xc6c06e8395071e 0xffe7578136822b 0x45618d80dd022a 0x101e76c83711a29) (w 0x175e43985e310d5 0x19d648081b91559 0xf6a531ca831035 0x2d2c52843db9506))) (q (q (w 0x106402b840e97d7 0x2ba41cc8c4c9a2b 0x233a626c6ad0d3e 0x3bac65a88511326) (w 0xea44db88509d5f 0x17dc248868b0db2 0x1f84757883701ba 0x21a414e853b15a6)) (q (w 0x14b45418bb907b6 0x2a0c29d8dc88753 0x3abe48d88ce9b93 0x36f64b48dbd1bf5) (w 0x45c6e488371d5e 0x2edc7574dfb9506 0xf6c26f8dfb10a2 0x2ede1d48a831196)))))))) (q (q (q (q (q (q (q (w 0x232c5db891b18a1 0xea629683a91506 0xea4541852d10d1 0x246e1138ad48753) (w 0x2b4c3f0838b1739 0xe1444988cf0a76 0x3a1c5ca831186 0x33d25cec4910936)) (q (w 0xbac1c54bb782fe 0x33d61ed83a90a5a 0x2a0c67a852d0f91 0x354070872299eb) (w 0xe2471a82c91b9a 0x2d162868b450552 0xe7427480d51519 0x5cc0888dc11b22))) (q (q (w 0x24cc1f18d98951b 0x12d46b54d999596 0xe740708a549ad7 0x231c2ca8a8c94ab) (w 0x3540854a8d9102 0x29546cc410b855a 0xf8c0e8874d0216 0x16542fd8acb1266)) (q (w 0x1bec2a48a8c8217 0x214435a810b0c5e 0x1b0c4638881168a 0x396a085c34f119e) (w 0x29560bf8d651696 0x2052546c1170a1a 0x2bfc52582ef03ba 0x2a3442886b5056a)))) (q (q (q (w 0x42c41b853b0fc2 0x22042ca834f0bf6 0x2a0c46786c3118e 0x3a0c5468dee8217) (w 0x2a0c46388810b2a 0x2a0c5db8dee951b 0x383c6ae82d295ff 0x214457f8837056a)) (q (w 0x232c467810b151a 0x33d41c6852d1506 0x42e1ed859b0752 0x2a0c085852d1185) (w 0x4560bf81148217 0x42e1d482eb0215 0xa746788d1315a5 0x21a42f986191772))) (q (q (w 0x372471388368753 0x37ba546ca8310d2 0x2a342ce8aff822a 0xbac4674b459506) (w 0x33d67078e18976f 0x164c7418a551bdd 0x214408b850d1dda 0x22042da88cb19ea)) (q (w 0x20dc0dc8a8d118e 0x2a345db8a83168a 0x2bfc41b45b59506 0xea41e98b310372) (w 0x2a0c2da85e11196 0xf6c085852d0b3a 0x42c29688c48217 0x5ac09a43a99506))))) (q (q (q (q (w 0x7a22dac11107b7 0x36f2546c6a10d56 0x264c43488cf18a2 0x2ab47728851022e) (w 0x2a0c1d4886914c6 0x2cc621a832295ff 0x29525a2caad0751 0x232c09a8e410862)) (q (w 0x22040bf838b022e 0x2a0c5318aff118e 0x383c77982d08717 0xe2c42881df056a) (w 0x298c54183a9119e 0x37bc57f82eb168a 0x367465b438b9506 0x233c44986c30ffe))) (q (q (w 0x2d141ad8148968b 0x2bfc1c2805f10a2 0x176c40d8edd155a 0x17e1d48a830716) (w 0x1aa434f85ef16c1 0x17e296805e8293 0xe2e0ef86b91a2d 0x17c1d4867514c5)) (q (w 0x25f46c1405f8a5a 0x172c23686568753 0x1a9473d84ff04ca 0x172e35a86f50dee) (w 0x23744738bc11171 0x19d6410885711de 0x25f62b8850509e9 0x298e35d8a710d4a)))) (q (q (q (w 0x1aec3208d1111d5 0x2bfe477857111ba 0x1f9c475853b1151 0x2d160988d5701ca) (w 0x17bc2ea4b6182e6 0x1bbc0814bb787e2 0x41464f46ef980e 0x1f3c4104bc181a2)) (q (w 0x215c45c88dd11a6 0xfc42828de48f9f 0x237457f887108f2 0x241a57fcbc90782) (w 0x121c3e383f100f2 0x67c473887108f2 0xf0457f88c711d6 0x22e447788211792))) (q (q (w 0x67e46e87cf10ae 0x67c3e785e30ce9 0x239c149897a833f 0x178417788211b72) (w 0x17242e081cb0bb6 0xb9433ac6010bfe 0x239a3e7c7030dea 0x18042ff87cf19a6)) (q (w 0xc343c784f507be 0x2b442b88db10d76 0x1f3c35386748f9f 0xc343c784f507be) (w 0x1f3e2b88db10d76 0x13cc67f81cb0b91 0x15c430085ff07be 0x39402282b289e7)))))) (q (q (q (q (q (w 0x1a6459e8131026a 0x48c3c780190cea 0x5cc2798ab7020a 0x12e453888a910de) (w 0x1f3c35286ad0956 0x180410986031b62 0x15c442b86bb111a 0xace275897e8427)) (q (w 0x23aa109c5050425 0x38ca279c4ef1dd2 0x25ec4108393037a 0x20f415a82ef069e) (w 0x17fc2e181cb16c2 0x48c3c786bb0c02 0x41409a80650242 0x84c463885702ea))) (q (q (w 0x22e4477819f09e6 0x234c77a88ea8b93 0x176c2f085df11ce 0x231c27981750b92) (w 0x22e4477819f0426 0x172607d8ac089e7 0x6fc4fe833f11d5 0x19c4762467595b2)) (q (w 0xddc631856705da 0x19c6477886f1d72 0x176c2f08ef511cd 0x189c4e486da8f9f) (w 0x25ec1be87e70dda 0xacc1768a0909fe 0x17042e183df0396 0x1b0c338818d0f9e)))) (q (q (q (w 0x17fc33a883d11d6 0x23bc2dc86bb0c02 0x2d84083871a8567 0x34640e8886f0e8e) (w 0x24cc5168e6f009a 0x17f45c481ab1042 0x215c44685ff0422 0x12a417946758bbe)) (q (w 0x234c33a883d056a 0x1aec2ff84f30566 0x67c10988c710ae 0x3192159c8b911de) (w 0x20844998e6f07be 0x12a635d85ff0bbe 0x170c1ef81cb18c9 0x19c40c687cf0b82))) (q (q (w 0x17fc25488d311d6 0x16e447786bb0c02 0x13ce0ba8b448953 0x20f44108cf511d5) (w 0x2082279c10509e6 0x48c3c78bc11602 0x2dd2338c8b90242 0x4d45e48933008a)) (q (w 0x20f409880e501aa 0x13cc46985df0ce2 0xacc254810502ea 0x17fc20f8213118e) (w 0x67c47788b910ae 0x12e428084f4833f 0xd3c2a486e88427 0x22a2159c2ed19fe))))) (q (q (q (q (w 0x12a607280dd1daa 0x4c2279c64315e1 0x36c20b0c15d02c2 0xb3c17746718a0a) (w 0x2c044d6802b03ae 0x256c338878f162e 0xb3e41082b50d76 0x180c338c1610dc9)) (q (w 0x20f42548e8f0bfe 0x67c36e88eb059e 0x2e82167c8571172 0xb3e0cf82cf0a92) (w 0x67c36e855b1d1d 0x13320cfc2cf118e 0x1bfc60f44a9933e 0x1bb618883948ceb))) (q (q (w 0x9d43918a850065 0x4dc335804100d2 0x282c42747cf9aae 0x219402f88668fcf) (w 0x41c0868724911b 0x5c43dc497f8846 0x1b441a499f82e6 0x17c40b4a859066)) (q (w 0x17c03687989583 0x2bc6194881695b3 0x2bc257fc05f1065 0xe92578c05f0e1a) (w 0x2c7c5334b4592a2 0xad419a8eeb182a 0x20fc0608817163f 0x2bc40ca870d1722)))) (q (q (q (w 0x328c57f4b6180be 0x6543ee816916c2 0x2d8602f8af10222 0x1f747788e1315fd) (w 0x2d84578819500be 0x13d2578c05f102e 0x14b440b4aff87d6 0x1b6c3068b9496c3)) (q (w 0x33e427a88a70d4a 0x1dc1f580391616 0xf742b78cc50a0a 0x1c341e0844d1a5a) (w 0x2c2e45286bb0a42 0x104461080770859 0x15bc6d8848f07d6 0x2c2c28288f11783))) (q (q (w 0x30846d887989617 0x15bc2828bc107ae 0xbba585cb0b11e2 0xe6457481d71a3e) (w 0x20cc06e8b0b0622 0xca408f87dd0d76 0x4845334b0b8e1a 0x2f0615a8c15107e)) (q (w 0x228435d811f1616 0x1c345788b610a5a 0x2c2e35d8bc095e3 0xbc40678371027d) (w 0x1aec15e84c10242 0x14142c584f896c3 0x13e638683290d76 0x2c3c29884fd001d))))))) (q (q (q (q (q (q (w 0x1c3408f8b6109f2 0x25e457444f98a42 0xb945a24bc18732 0xc3c4a84b458576) (w 0x1940974c15874a 0xe6c174823d03fe 0x5a436d8c151c72 0x148408f813d0652)) (q (w 0x4be3868b45020a 0xeec0d980290485 0x162c2c686d109ea 0xe9471c82e90d4a) (w 0x1aec09786c712a2 0x1c3408f89e90652 0x1c3408f8b610246 0x9b2097c4f90a42))) (q (q (w 0xeec007846f08da 0x14c42c5858d09ea 0xe7c5748c4d03ae 0x13e4091812f0732) (w 0xca4585810116c2 0x131c290870d023e 0x1b92097c6bb15e2 0x2c7a09ec63106aa)) (q (w 0x2e44778883f0182 0x16362988bda89f3 0x1f3c45b80a115a9 0x18346d688bd19e6) (w 0x328c083810510fa 0x30ac5c546d19182 0x4dc03480670a62 0x5a416d82cf0a42)))) (q (q (q (w 0x37c14587bf0652 0x1b4386811f0fbe 0x1b4413d86668f9f 0x1b6c2f086310c1a) (w 0x4144b98037116e 0x115c45e8d57026e 0x23043e788b50bea 0x5a416d82cf1002)) (q (w 0x37c14587bf0652 0x47c27c88350fbe 0x2bc4036870d098e 0x27dc5e04037825e) (w 0x1f7c0b480df006e 0x1c34097811f0652 0x206201bcaf100da 0xdc578812f80da))) (q (q (w 0x15bc2828afe84f7 0x36c460b83bc8517 0x123c1f5828b1842 0xb3e2b786bb0a0a) (w 0x4c40b88d570f5d 0x1b461b78e5c89f3 0x14c470381f50515 0x3445c889e88f9f)) (q (w 0xdc29081950f9e 0x1f3e578827b0d76 0x2006282856f18ad 0x1c343e785311c0e) (w 0xde13d80370a42 0x37741dc8bd312cd 0x4c00a800f1816 0x4bc40b427b8a0a))))) (q (q (q (q (w 0x2f6c0368d2c825f 0x13d435485d88f9f 0x1aa427a483f8d6e 0x2bc63598d1092e7) (w 0x25f224bc56f092d 0x33743d6497d8d66 0x492585c03715ff 0x162c1294b1f806e)) (q (w 0x13da5a2c5211c0e 0x2c2c4188b45163e 0x2f4c3d2842d0a0a 0x24bc5264b0b8a42) (w 0x4c2497c52d1066 0x14d44978b1f93d2 0x2134152882a925f 0xc442968037125e))) (q (q (w 0xf742d686db066a 0x41420884170782 0x14b40b48ce71b02 0x4c400856f09fa) (w 0x14845e98b0b1a9e 0xa96298870d0a0a 0x13f2497c015001e 0x492585c801166e)) (q (w 0x18dc3744b378016 0x145c5e94b458aae 0x34f25b0ca6d16ee 0xee25e0c64d07ee) (w 0x4c260ac1230242 0x363200dc1350036 0x262610c1cf07c6 0x2cbc473409988e6)))) (q (q (q (w 0x1acc2b8867e88e7 0x4dc0208b8a8cff 0xed2597cc530262 0x13442668041003e) (w 0x1712615c131026e 0x2b7409a8043008a 0xaf409080ce989b 0x2e141c94c518982)) (q (w 0xabc0218d96970b 0xb7c171801b026a 0x13d25c2cb35170a 0x13d262bc6a10d5a) (w 0x2132631c3bb077a 0x219a632c84f00da 0x1e8c30b4cc580fe 0xaec60146178eb6))) (q (q (w 0x334e5f483ab0f47 0x2cb652d8b2d09d1 0x228a093c0c1024d 0x33ea679c06d00be) (w 0x15d46cf4cf594e6 0x17c5424cf98aee 0x15c45784cff906a 0x34461ad8d8a95e3)) (q (w 0x2a92689c5f70f25 0x202a68bc6c30dfa 0x202e359846f08ea 0x2e1268cc4b10999) (w 0x1d7c13f4d3d821e 0xd945e54d5d8ea2 0x362e22c8c2a9b07 0x30fe2e18c3f0b81)))))) (q (q (q (q (q (w 0x36360d58a591a19 0x4ca50cc27d1431 0xeec4be4d998086 0x32bc2084d9d877a) (w 0x3bbc3d64caf89ea 0x1e3c4878b851062 0x28c427f4dad875e 0xef41dd8dad020a)) (q (w 0xe4c3c982790d66 0x10b46ce8da702e6 0x378a6d6c433084e 0xee42c484790a06) (w 0x36746d381730776 0x1e642198427085a 0x1e4c75487bb1b5a 0x109c2168d9d1b4e))) (q (q (w 0x140c27d4dad8866 0x1e726dcc3bd0776 0x36f61ac8dad9b5a 0x1eb43ce82b51acd) (w 0x359e1de83bf1b7a 0x36f6359850318c5 0x5cc6de890f0f31 0x1e626decd671062)) (q (w 0x4c406880e509ba 0xee40828dbd09de 0x359c4188173077a 0x161c595867c9b7b) (w 0x36e43cc80e50442 0x369c0b983af0f1e 0x10cc213842d1b3a 0xd4c2a48d671062)))) (q (q (q (w 0xeec6de84ff06ba 0x19f66d686b3077a 0x34f26b3c4a51bc5 0xd6c1c98d3d84f2) (w 0x1e940b983af0f1e 0x18bc6e54d9d8cfa 0xefc4b586e90ff2 0x369a6d6c7930776)) (q (w 0x1524631855b0a0a 0x1e94213842d0866 0x36743d686bb0cfa 0x36e41b08dac9b73) (w 0x1eb435d867d0f4a 0x156c6d3467d9b3a 0x36b61b687ac9b3b 0x36e606b80e30e45))) (q (q (w 0x1e246dec77d187d 0x2d3c01b8dac9b93 0x109c219842d0cfa 0x10b46ce8dad8f3a) (w 0x369c6408433084e 0x10cc213842d1b5a 0xe9c4b883ac9b5b 0x19f41528b4e874f)) (q (w 0x1b742138433085a 0x36b44e649718f3a 0x10b421389711b4e 0x25c46ce49cd8866) (w 0x3676219842d084e 0x72c15a82dd0f59 0x18bc35b85d90d5e 0x36744b586e90ff2))))) (q (q (q (q (w 0xeec1df89cd0d7a 0x1eb24e6cdad077a 0x1fe431886bb0e6e 0xa946d347378d6e) (w 0x19f45a7879d0e6e 0x1b742138433085a 0x1fe60ba890e8e6f 0xef41dd84ff020a)) (q (w 0x369c4e688310e6e 0x10cc213842d12e2 0x25c42a48a7c92e3 0x36b44e6883101ca) (w 0x15ec296879c92e3 0x1e6436e8433085a 0x140c27a457b92e2 0x1cdc4b887990af6))) (q (q (w 0x32ba2bdc3bd0776 0x13ec082813500ca 0x15c46408da68e6f 0x109c219842d0a92) (w 0x4924b8c57b0f4a 0x19f45a7879d1846 0x13fc2138433085a 0x1acc1de83bb12e2)) (q (w 0x1e722bdc57b0f4a 0x10cc2bd8bdb15b2 0xc322bdc427085a 0x15ac18649718ade) (w 0x2b7c02e8a9c939b 0x17ec1c84a7d856a 0x89c68e43918b2a 0xe541c7830115ea)))) (q (q (q (w 0x165400180070722 0x10d461a8322800f 0x2a1c287800705fe 0x4c406a80bd0d32) (w 0x1cf403540078b2a 0x2f60028003035a 0xe46605800f0af5 0x143e24c8d4f002a)) (q (w 0x33ea2fdc06d11ed 0x13ca39ec2d3100e 0xf4c66144f387ee 0xaec1114807998e) (w 0x14c0924ad994ce 0xa2c20880c10d76 0x2f4c5ab8dd909fa 0x140c25c852b0a3e))) (q (q (w 0x18145e28130995f 0x14dc47b46058302 0x2f843d280c116c2 0x12e44a9885f0d76) (w 0x18125b0c0d10a06 0x3cc3f787a507e6 0x233c5b0884501f2 0xf4c28181a7195e)) (q (w 0x22c43fe803501a2 0x2d8e0908b6296c3 0x2f1629c8527001d 0x29a635b83f714d1) (w 0x32be472845f1ae9 0x33ee46d851716e6 0x32ba6cec62d11d9 0x40a657c8db034e))))))))) (q (q (q (q (q (q (q (q (w 0x119c238841703e2 0x2fec6578b730bde 0x69c1e68cfb17a6 0x20a428180390782) (w 0x13725b0c8b116c2 0x1fba5fdc4b9006a 0x233c5e9853b0c0a 0x23dc29685250a6e)) (q (w 0x12e45fd84dd01a2 0x1622302c8b116c2 0x140c3024b6182de 0x166444546059162) (w 0x306e25e8c1a97f7 0x3322657c15d09d1 0x1a5461e4cfb8a0e 0x230402f88f69b5b))) (q (q (w 0x32fa302c8b10c0a 0xa741004dcb8ad6 0x37761f889669bb3 0x378e11482270599) (w 0x379601a80c30775 0x3a826fdc7031725 0x10bc2a14e278c46 0xfac0074e33884a)) (q (w 0x28345004bd397a6 0x1adc72f8bb71062 0x39c2cc84d71b8a 0x20c62ed8b03101a) (w 0x39a500c65d150a 0x367a506c65d16e6 0x119e28b84670892 0x26a542c51f1b3d)))) (q (q (q (w 0x9a41114bb784d6 0x2ffc35f8a609b8b 0x2ffe3bd877d0eca 0x37265ae8b8d1b91) (w 0xc8a6decdbd0ea9 0xe3c6af827904e6 0x2c07e4d5f99be 0x39be54589309cb7)) (q (w 0x24c43e984971321 0x37124c8c1690a6a 0xc0c3458689047e 0x13fc35489d09b8b) (w 0x2b541138c9493a3 0xa6c4dd4e7b8c22 0xfc45a6883a9377 0x97c1d24e8f87be))) (q (q (w 0x1e8c1d2425f8de6 0x3a860c587b48f47 0x317a757c3df0a39 0x2ba448b4c5f8936) (w 0xf346cf4917851a 0x12e45348ddd098a 0x21242958a849d73 0x2a162808eb90ac6)) (q (w 0x13ca75cc52b1b3d 0x186c6a044f38d6e 0xfc4233840e9a83 0x6143e9446796e6) (w 0x126c3da8d9f0a4e 0x3b164248479094e 0x1e43da818b026d 0x344762841900ca))))) (q (q (q (q (w 0x39c40683d30ffa 0x119e2ed83d308ce 0x1e43da818b0269 0x25040828bef00ca) (w 0x2a6c3da4bef8972 0x15245f78479094e 0x2c0c2b1880d16e6 0x3ae2233c50308ce)) (q (w 0x39c5068a690ad6 0x20dc2808a851082 0x2492233c4b908ce 0x11d45db450199f2) (w 0x24962948d9e88eb 0x210c0588493093a 0x43409889e90106 0x1e4137882f0e52))) (q (q (w 0x2cf4406827d0f6a 0x283600c883302e6 0x2d742c385590845 0x12946cf88370a16) (w 0x2c423c8493093a 0x27a408680830e4a 0x11d45068137026a 0x20f4417800b0032)) (q (w 0x9f43da807904de 0x20cc0b98b3d101a 0x20dc6f587b488eb 0x161e23c848f0926) (w 0x14a43e9847916c1 0x24c441b84491b3e 0x1da441645878b0e 0x2a163828cb6941b)))) (q (q (q (w 0x210a48cc9191219 0x119448c45878b0e 0x18c410f446588d2 0x2c0e2fb880c843f) (w 0x20f44f4817f1855 0x3b46214b618fa6 0x103c1f58930976f 0x20c42ed84a30a0a)) (q (w 0x26f44224bef99fe 0x33e465b4c438dfa 0x1c2c57484569d73 0x19046d58eb89d8b) (w 0x20c42ed86c30dfa 0x11e44de4eb999fe 0x3b1e0c68a52937b 0x3b562b18eb9108a))) (q (q (w 0x2fbc772c44d1831 0x3b5441b84a30a0a 0xfc441884670bb6 0x20aa5f7ccff0ac6) (w 0x2ba44db86891d9a 0x20dc38586b713fe 0x2fbc416829d1996 0x119c41885db101a)) (q (w 0x3ae44228cff07e2 0x3a844de49ff8ac6 0x332c41b89ff094e 0x176c5f7882d053a) (w 0xfc440684671062 0x158c75c884519fe 0x161e2c3868a8ac7 0x18642ed870b122e)))))) (q (q (q (q (q (w 0x26f667f88310ac6 0x158c30c85db0b0d 0x310a4ffccff1062 0x11e425387b5031e) (w 0x26e441b89bd105a 0x27fc67f85631062 0x310e2ad807c97df 0x26f441689b9106e)) (q (w 0x18bc4ff86fd108a 0x158c30c8bef0d0a 0x27fe2ed8cff1062 0x39ba5f7cef51089) (w 0x342c28285350332 0x119c5008d0b906e 0x20c4406829f137a 0x2fba233c9ff19fe))) (q (q (w 0x119c0c78a019342 0x9bc406829f0f6a 0x158c4de882d13fe 0x63e67f85db1062) (w 0x2802233c70b122d 0x158e233882d04de 0x158c32e8d0b19fd 0x203414f87b50312)) (q (w 0x158e2f88467105a 0x1b4e34985930da5 0x158c4dc817b106d 0x245e2ad88369063) (w 0x26e441b88310b09 0x941d849bd8ac6 0x21142ad89bc93ff 0x26e441b88311dea)))) (q (q (q (w 0x161a418c5f10ac6 0x158c418882d0e16 0x2be22b1c6190be2 0x2c8a2c3c62f1006) (w 0x26e635988319012 0x3aea4dec55b1239 0x103a500c7010d66 0x140c29b83d317a6)) (q (w 0x194082894a97df 0x252e67f841709ee 0x1332685c55b1901 0x1f4a4ffc4cb13fe) (w 0x33e4737c53d144e 0x21143618a010a92 0x3a864168cff1a16 0x20cc0b4810f163d))) (q (q (w 0x24c438688011056 0x2c7e01b852d0a6a 0x20b467f8ea1106e 0x3ae62fa880c9d43) (w 0x27fa75dc7011371 0x27fe5ae8dc90d26 0x3a825fbc55b17ed 0x33fc28288371886)) (q (w 0x2a3426b857a9d9b 0x1abc02e80c905ce 0x26fc6cf84bf0a3a 0x16642f385d50c9a) (w 0x158c42083f11006 0x2a363618cff0d66 0x1acc369c6d31839 0x3b5667f8cf90d86))))) (q (q (q (q (w 0xb9e35682e709fd 0x7aa375c6eb12c9 0x11dc10b8e5f0126 0x2742676c6c319da) (w 0x1bac5be897b0c4e 0x1abc2758ced04ca 0xb9e36186b305ce 0x124c1738a391055)) (q (w 0x171c34983df1daa 0x140c41981cb0b86 0x141441b87f50f6a 0x158c4208ea1031e) (w 0x26fc67c8a8d1076 0xb9e766884519fe 0x35c4558a330795 0x2d7461584cb004a))) (q (q (w 0xf2c6d685c08797 0x13fc6cf84ab08aa 0x6342ce883d0a3a 0x20dc35985031066) (w 0x158c420818f0a0a 0x26fc67c8a8d1076 0x3a844158ecd108a 0x35c39443cb99fe)) (q (w 0x6c0988135039e 0x20ac1e581051b5e 0x6342818833105e 0x33fc28288370fea) (w 0x158c4208ea1031e 0x3b344228a8d1076 0x16bc23a8d028797 0xb941eb86fb0826)))) (q (q (q (w 0x4d4357857b00ca 0x41427581210246 0x141441b818d0a06 0x158c4208ea1031e) (w 0x26fc67c86c30d66 0x1acc1e58de919fe 0x211467f89bf19f2 0x1702172c2e71d9a)) (q (w 0xb941ef83eb0da6 0x140c41989bf19f2 0x33fc3598563031e 0x2114546883b0d86) (w 0x2cac6e442e59d9a 0x137c41e882f0b26 0x33fc2828837031a 0x158c4208ea1031e))) (q (q (w 0x3b344228a8d1076 0xb9c75c82e485cf 0x337c3318a0c85cb 0x14f467c86fb069e) (w 0x1acc361863316c2 0x161c40188451076 0x6345ae82e50c5e 0x141428188371066)) (q (w 0x2104750838519fe 0x28c437d42e58ac6 0x16243318393069e 0x2bc441b86c30d66) (w 0x33fc3178587108a 0x5ec2b188411d42 0x161c4228af1106e 0x158c7508cff0c5e))))))) (q (q (q (q (q (q (w 0x12e45a4890485cf 0x27fa1e5c2e519fe 0x1f4c0c3858908f6 0x20f4417850b0a52) (w 0xb9c2ce8cff09be 0x210475083cb1066 0x63c546883b0ac6 0x11ec59589fe89d7)) (q (w 0x14f43e981870b12 0x20f441784eb1b3e 0x20cc173859d09be 0x158c4208ea10796) (w 0x2d240c78a8d1076 0x252a275c2e519fe 0x367c5e984931d72 0x1fd43da82e519f2))) (q (q (w 0x12fc2b188411d42 0x20322c3ccff09d6 0x161c31283cf1272 0x1702275c4eb0d52) (w 0x1a4c27a858787be 0x14d476846638956 0x13ac41b85710cc6 0x33fc35982e705ca)) (q (w 0x2a3441d83cb1066 0x9942ea43cb831e 0x1adc1f885990bce 0x20da275c6530cb2) (w 0xf2c4228ea11d8e 0x20ec1b0821e8ca7 0xc8a369c3df07e2 0x2f2c13c827301be)))) (q (q (q (w 0x5cc6fa86eb8262 0x13dc082836119de 0x20cc03e85490da6 0xf2c42286530a5a) (w 0x210475082e505ce 0x63c67f883d0ac6 0x27e4375883285cb 0x12e41b081731bea)) (q (w 0x41441e86bb09ea 0x20aa173ccff09ee 0x13dc08282e71a22 0x141448b42e799fe) (w 0x3a3c2a48cff05ce 0x1f4172883919fe 0xb9e0268da480fb 0x40c1e5c5ef1019))) (q (q (w 0x18bc16e85638396 0x33fc03e8af907e2 0xb7632e882b06b6 0x63476081cb1abd) (w 0x1aa441b85d90a9a 0x20bc27b84ff0a0a 0x1adc31b862f107a 0x33fc03e8af907e2)) (q (w 0x152432e882b06b6 0x158c17142dd85ba 0x20ac1ad82dd020a 0x1f457c83f10c5e) (w 0x20fa16eccff0cba 0x20dc282880d03be 0x2be41f8862f0ab6 0xb7467f865d00fa))))) (q (q (q (q (w 0xf2c65c454d8a92 0x2be458682dc8797 0x158e32e86dd00fa 0xea400c82791a39) (w 0x48c2bd83611bea 0x15345d185630242 0x20bc03e863905ba 0x20e40c78cff107a)) (q (w 0x1934482407d85ca 0x77c726810308ea 0x1f442281210246 0x17bc67f83f10b72) (w 0x72c51c42dd901a 0x9bc16e882b040e 0x1ed440680790bde 0x2d0c19142dd84fa))) (q (q (w 0xd3c1a9835d0df6 0x4c406f8393072a 0x63c41e8b731066 0x33fc35982e51072) (w 0x5cc03e88450d86 0xe4c1ac882a88eb 0x20dc39b83d1182a 0x15c467c84ef09e2)) (q (w 0x1acc16e817308ea 0xfc4082807d108a 0x183c1e442dd99fe 0x1cac64a85ab0ee2) (w 0x1ca403580bd167a 0x165409a801b189a 0x20ec41c8105105e 0x9e4172818f05ba)))) (q (q (q (w 0xc8a05ec17304fa 0xbec21a87591696 0xe5461a8131189a 0x165405e81730726) (w 0x20bc08282dd1076 0xb9441c818f107a 0x18bc1e5883a817b 0x10d433385930b2a)) (q (w 0x118c5b042dd8c22 0x20f419181430b0a 0x20cc1ae83cb96ba 0x20dc16e82fb1776) (w 0xe541c9834f0cfe 0x20e403e8845017a 0x118e67f818f05ca 0x1614419854916ed))) (q (q (w 0x118c41d8c350796 0xbec33f883705ba 0x20e41c98395069e 0x211405e8cff0d66) (w 0xb760c782e500fa 0x12e428185370a01 0x38ac10143cb99fe 0x171449981cb0cc2)) (q (w 0xf7c1f8883b0b2a 0x33e428084ff080a 0x1acc1728839031e 0x2f467f807d108a) (w 0x1ed4406807904de 0x19845ca440584fa 0x12bc1da8dc9078e 0xc8c17f82fd0d32)))))) (q (q (q (q (q (w 0x2e346268b610286 0x137c41e882f0b2a 0xf2c419883919fe 0xb9403e8845017a) (w 0xb741398279031e 0xfc4226890688c7 0x13be2b8867488eb 0x20ec278c463106e)) (q (w 0x109421c849d08ea 0x1f44228cff080a 0x1ed440680790cba 0x13c223ac2dd04fa) (w 0x211432e8cff0b72 0x13c621c842500fa 0x52448383d10779 0x1274278883b07e2))) (q (q (w 0x9f43da880d00f2 0x33fc23a84c105ba 0x20ec2f78bc089e3 0x13f441b8b5d08c6) (w 0x1aa425f84f11b3e 0x211405e8cff08ea 0x394a231c80d00fa 0x2d44e48087029a)) (q (w 0x202c3288b610162 0x12fc6cf84550926 0x33e420286fb0d5a 0xf2c41986c30d66) (w 0x203403c826f017a 0x211467f827d0f6a 0x52404d414d80fa 0x2240588d5b04d6)))) (q (q (q (w 0x52624e842500f2 0x16c1ac82f51055 0x2240a480b10df6 0xd3c03c84ab1da2) (w 0x20ea02dc49d084a 0xf7c1f8862f1266 0x16c51884ff0df6 0x19fc41b8b5d029a)) (q (w 0x2034231838f069e 0xb74137827d0f6a 0x19741728839031e 0x20cc3618cff0d66) (w 0x1f442280bd0796 0x12ac768405b82e6 0x1f667f84b91066 0x2dbc0a081531205))) (q (q (w 0x156c422870116b6 0x16140c880d10a92 0x162424387b5099a 0x20b419d84ab0d3e) (w 0x20cc02d817500fa 0x211203eccff0972 0x382c09840bd8ab6 0x1c344158991021e)) (q (w 0x1f441b8505006e 0x20b467f84b91066 0x2c7c67f407d80b6 0x20da0a0c05b105a) (w 0x2d24422814114a6 0x52603e8cff1b3e 0x5260a4814112ed 0x20dc0b785290fa5))))) (q (q (q (q (w 0x21ec05e414d8282 0x54e60f8844817b 0x152405e83f11d1e 0x1974172883919fe) (w 0x2f62178141106e 0x52405e814d0b09 0x39ba05ec141106e 0x211460f81498a92)) (q (w 0xb9441c83f11d1e 0x20dc67f84250cba 0x156c0a9414d8282 0x19747378cff0a92) (w 0x50441b80bd084a 0x1adc0a484f482a7 0x20dc67f807d02a6 0x1f605e814d0282))) (q (q (w 0x1f43808d0b1089 0x50441b805b105a 0x1acc51889a480fb 0x18bc57c88450e02) (w 0x16540ba8b2b1b92 0x137c41e882f1076 0x19741728839031e 0x50441b805b105a)) (q (w 0x320441b40bd99fe 0x10c72c41498282 0xd3c09a813105c6 0x34ac5ad8423021e) (w 0x2cac0a485490ab2 0x20b441e882f16ba 0x1adc281883300b6 0x33fc03e8175017a)))) (q (q (q (w 0x1f64228141106e 0x20342f780791891 0x26f44158d890f6a 0x20dc02d882d00fa) (w 0x2de202dc0bd0282 0x24c441b407d8d66 0xfac2be8d94817b 0xfac05e86dd19fe)) (q (w 0x388c6d5414199fe 0xb9441c818f0bee 0x33fc1f8883b07be 0x1bf4406805b1082) (w 0x33e402d8841108a 0x50667f8141108a 0x18bc03e8a531089 0x16c420818f1266))) (q (q (w 0x20e41f8883b07be 0x50405e817905ca 0x2f63da8cff07d6 0x50640685f719e1) (w 0x52625385f719c9 0x1e43428e4b0405 0x72c40685f7053e 0x63c49985c50c5e)) (q (w 0xfc441d859507be 0x129c172883919fe 0x2f602d8841017a 0x30620a6c531106d) (w 0xb940a6852d1606 0x16c42084a3017a 0x2f667f88370a0a 0x24cc516804d0769)))))))) (q (q (q (q (q (q (w 0x1c9c7688c53171a 0x20f448288330b12 0x1f431780bd031e 0x32dc41d859519fe) (w 0x16c42086fd0d86 0x1f4c0b782e51072 0x24920a6c845017a 0x21020a6c14d0a7a)) (q (w 0x2f20a0c05b0282 0x504416817b0b0a 0x152467c849b0c3e 0x210467f8845029a) (w 0x2f20a0c0bd00b6 0x5d405e414d8ab6 0x5042ad80bd0b0a 0x191c03e4141817a))) (q (q (w 0x54c0a6884482a7 0x33fc02d88410282 0x320202dc0bd1902 0x16c05e81418a92) (w 0x191c2bb807c80b7 0x2f62f284f280fb 0x210a0a6c07316a1 0x1acc5f2405b80b6)) (q (w 0x54c6348bce82a7 0x5120c7c70b0d66 0x484179426b831a 0x3b6a16ec6bb057a) (w 0x396a172c07107de 0x8a41c942f58022 0xd6c5c2826b076b 0x1b2460e43cb831a)))) (q (q (q (w 0x118e1148b84880b 0x11d61ea8c151775 0x2a405284850101 0x2e1c6268d96814b) (w 0x17a472f44858b2a 0x8d412d44f18b32 0x13ce0ff825b8606 0x13d455b84c10249)) (q (w 0x254a280c6b30ae2 0x153652280e1003a 0x20d42b1c0dd0fbd 0x1c843cf86128bb3) (w 0x41c0868e9e8c27 0x41c086871c8ca3 0x1ae41fa8a3c8ca7 0x130e26186cc8cc3))) (q (q (w 0x2b32181c30312d9 0x32e06283030196 0xc2c4b680c11599 0x1ae406586af060e) (w 0x27f2065c2b50b32 0x88c0df85b1047e 0xc0e065859903ca 0x1ae418182b51d7d)) (q (w 0x16c411f82d6860f 0x2b0c111430b837e 0xc0c2e883070616 0xad42cc86b90196) (w 0xc0e17588748197 0x79c3a5430791ee 0x79e15a85990d72 0x32c0f388910f25))))) (q (q (q (q (w 0x1ea2065c5991dae 0xfe451e41e78af6 0x12fc4ec43f98d72 0x206402f88268ceb) (w 0x1b3602f88188d0b 0x2afa369c1231575 0x1bae15a8a131352 0x1c9e07780f503cd)) (q (w 0x21d2065c5e70195 0x1f02395c2c710c6 0x25ec619473782ee 0xf661ec85ae8e97) (w 0x12ec26e852705e9 0x261410e86ce8ee3 0x147c2958e068d9f 0x125e0cb84968f3f))) (q (q (w 0x2fc23d4c0dd15c9 0x15ea3dac6a30d96 0xb640e082d30572 0x1f4e094838e8af7) (w 0x202e16f8e4505c1 0x262406c173026d 0x1c042b3409984ce 0x159e29688f084cf)) (q (w 0x42a415c52d15a5 0xcc4721410b8b72 0x20be25f89cc905b 0x3772419c5f118bd) (w 0x15dc23248358a0a 0x115e385845688cb 0x371230bc5fd0c2d 0x15dc48c483784b6)))) (q (q (q (w 0x184e2fe86129073 0x26da41dc5f1199d 0x370c1a3483d8e16 0x21062ef8c4c868f) (w 0x3b021d4cb7b0751 0x177c2424845830e 0x2bc12e809a890b 0x177c46c409b816e)) (q (w 0x254440240af91c6 0x77c1c583711c72 0xe2e2518dfa84bb 0xc9c61687531289) (w 0x176c26380d101fe 0x1cf40f3807100fe 0x3b640818285064a 0xe341fa81e11306))) (q (q (w 0x176c0f380711caa 0x1b4584473d80fe 0x1784471475380fe 0x8040ed880591e6) (w 0x29fc41689510446 0x1cf415c87530372 0x1cf603f85db00da 0x1cf403b8e550ea5)) (q (w 0xb8c0ae81348e7b 0x1174288804d008a 0x35c08b8c6b124e 0x157c2f084ad01c6) (w 0x1cf438f8a5f00fe 0xeec0648d3482bb 0x3a9c0ef80cd0cc2 0x39a064c5991a96)))))) (q (q (q (q (q (w 0x256421b80c901ca 0x27a42af83270bc6 0x379c0ae871f0bb6 0x209c03f806d0e7a) (w 0xa9c64c40c980da 0x34407180d70616 0x217438f862b022e 0x321c06585b1079e)) (q (w 0x23cc2f085db0372 0x1b458488050b32 0x380c6e040cd80fe 0x21640368875019a) (w 0x35bc19540c98192 0x393a066c7ed11ee 0xf3c6a040e79c72 0x1c0c3648d4482bb))) (q (q (w 0xc9e4c9885c8617 0x1aac15b8c730445 0x380c06681b905ae 0x2bca066c0d101be) (w 0x349c701443792f6 0x209c25684cd01a2 0xc9e036832700da 0x23dc6b780cd0e3d)) (q (w 0x176c0368827064e 0xe4a066c0c900fe 0x10da0bbc34f02ee 0x33405743278d6a) (w 0x278a066c07f00da 0x2b8c6fd44379312 0x38bc3178d868a23 0x209c064870f053a)))) (q (q (q (w 0x1b4181473d80da 0x9642e8473d8e7a 0x96635886a313ca 0x96465b8549189d) (w 0x176c32087031bf6 0x33406484a300fe 0x1d4e39e806d11ee 0x27822fdc73d0bf5)) (q (w 0x1d4c2fd86410e06 0x176c06484a3019a 0xf3c13d40c980fe 0x16e441a80bd098a) (w 0x1b445240bd8cba 0x4d40898e58819b 0x89c2d4427b826e 0x1cf671c82ee8bf7))) (q (q (w 0x1d4e43280c910cd 0xf5e2f383d70b65 0x20d617e82fb05bd 0x1adc2cc85e7127d) (w 0x1b402f88a690c7 0x5e452348ab916e 0x42c3f64179890e 0x2b04413410b8fba)) (q (w 0x93412a85c691e3 0x241623285908b8f 0x1a62483cee5081d 0xabc05f8b350602) (w 0x157439d87210e2e 0x35d45ca8023045e 0x172442140bf8b2a 0x1fb41f780dd0f3a))))) (q (q (q (q (w 0x147c29786ad1b8e 0x3442958cfd198e 0x22fc06488af0a0e 0x15762fa88268603) (w 0x375c1e985070832 0x172606488af0a3e 0xc042e480651ac5 0xd6443a4301917e)) (q (w 0x1b8447b85650e0e 0x15965a08a5b09d2 0x16e41ef8301015e 0x1592180c8bf022e) (w 0x15962dc80af022e 0x17261a8827d1da5 0xd8c48bc1830cc9 0x226438386f70c5e))) (q (q (w 0xd9448b4919869e 0x21d448c88f70c62 0x245a1b2c8990b92 0xb7c17182af0b7e) (w 0x3a0c285889906ca 0x23da1b2c59511e6 0x15242b68d5306da 0x129425187cb06ca)) (q (w 0x236408b84791bae 0x15941f085b9015e 0x12962fb882686cb 0x142e064851f115d) (w 0x1c0c73188c911ed 0x232655e88268b93 0x16440b4813500ca 0x22bc28381170b92)))) (q (q (w 0x245e1b285650192 0x19420883c1017d 0x5ac09881351946 0x2264475852f0fda) (w 0x3244578507022e 0x23cc74183651842 0x2bc46c8595122e 0x183c63740bf8b72)) (w 0x6c0328a170822 0x8c6b14917826a 0x169c3078a17003a 0x48cc5950b56)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,141574580498314734954767695205386514776083),(4,207993875794555023565875363844),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(13,2147663877),(20,792726454290980997),(25,2150098844208105591415719610859524),(27,139103321989303),(45,1474612),(47,16980287575),(54,16979255381),(62,1148557009375387855),(63,6980034645),(72,1067447680156934276),(76,122608365469839),(77,62871743399174749788635270),(82,44531429889935437517165440723790659588),(86,532369531816794499237045960839),(87,138553902006377),(93,1139537711398051893),(94,1085494519159070935),(95,623990696873584433557255413815),(100,15100207189),(101,127008962437301),(102,1139536064278200407),(115,8523265057399156080809),(118,468430992672219143),(128,116560313417877),(129,1071984270166769830),(133,702618172557787164),(138,450407795855368221),(141,2150185501824687082370019671310342),(143,9445746381770603176093),(147,117657878831238),(151,139102583947432),(158,4685981958661636341798),(160,1826913),(162,571992890830938144),(163,32040297616812779986280454),(164,1153054011731288209),(166,62870636635070971340005509),(169,9408924967162288283820),(174,132506655170765),(176,6375858196),(187,105007722922001),(188,62128917241873),(193,279807395833728110513388732462),(194,53331682893841),(199,9408979020803647135937),(207,7181353014),(208,1148557009173881015),(209,5192923331761425220952177470046368),(210,9408884439714383716527),(214,1315079681447600132),(215,1315106069726666756),(232,1324087980348203014),(233,1324114369164197927),(234,459414994439020564),(243,131951194325124),(244,609136625549358428175966994566),(250,14160666644),(251,105007723020320),(253,69822218338743175975985174),(265,9076811516241478590662),(266,32038895677780574146494492),(269,122106193763037305243082784),(271,4685981958661636407358),(272,292763115857379348),(273,12483674284),(280,4169459613796068098093),(281,8892402627796626940069),(295,30239925592079),(297,9335065917328211648672),(300,77078282337941882249027756),(301,12819341489),(302,8560329687830309019817),(303,42540468498610616544949466179386720444),(307,1148557007093506231),(309,572010483352567863),(312,436884902143975441),(315,35738154803217),(317,15089819494550314680328),(323,102266461036689),(325,1108009217821393103),(330,1148557006153900192),(332,77380587593332631719485585),(336,279808000370424893023302664236),(337,53330676514864),(338,76776124611458376238514308),(345,65289927183391671882604654),(353,31435797993673398306627605),(359,1044958823038181559),(366,118209782268051),(370,8449568166842706763911),(371,32039153918684608174850087),(373,8523538497),(374,104465886920854),(378,98966516703367),(384,9298172440726872055863),(385,138551351042135),(387,139654889734231),(389,1148550411634614491),(390,9076798002144061571207),(401,32038784983802034472189980),(403,9445881516150320717996),(404,9445872482560169549984),(405,103915996954781),(406,1080990367291875392),(407,124809201172684),(411,77380587638373577205080233),(414,1031424932129906845),(417,9408979020801432281245),(418,7084410015749225414812),(419,42540468488705282472830974429813440668),(420,9408969986663605567636),(422,67625669918740),(426,554003234286264358),(434,76170739364444071598415927),(448,55313890842610679671480414),(449,139650796011693),(453,9408924972660920426672),(454,131956832239721),(456,8855419053362740609158),(462,3837377684773577949189),(464,12012994615),(467,9445602263833949544608),(468,314470925970268385673990357028),(471,80273342496835),(472,32040223973969267557703684),(473,76473450461726243993059496),(474,292768064733552672),(475,224307217989731),(476,108311694327940),(477,109411205955716),(478,116008275722372),(479,124804368744580),(482,9408979020804116955332),(484,1459212463857246212),(485,38387305919393554823045142),(491,1040457423171911813),(492,71335183677961896652873934),(493,1946337288),(494,1026937276964839556),(498,1468229559387799623),(499,1468220762757849094),(500,1108018014988288207),(508,8560329705974398378119),(509,1035945575865442438),(511,270245116848013317),(514,633902378211994207992644591822),(515,70126220802705890685010056),(517,77380144848956864553672879),(529,15053020595190753755202),(531,112709740839044),(533,144296838723706290810587421937615167987716),(534,113809252466820),(536,47832446869511),(537,120406322233476),(538,468429893160902701),(539,633901471333153050184327495877),(542,4169459613797410512944),(543,2988719334706387304468),(545,53332152950839),(547,1076480171736342663),(549,9445818464106941358256),(555,1139543212245393596),(557,508966138500735024),(559,1144040764491153513),(561,2150098845719594974887376522051606),(562,9445881502405955821775),(563,1139543212245393585),(569,131948576833584),(570,1040449725718372535),(575,51682885427238),(578,17614360282423148789742580150055354372),(581,277330608654923736974124138512),(587,77379554463065167384551569),(592,72845344589573134576918664),(594,16913408233),(596,46733271146516),(603,15052948535398095282194),(609,9076816018189959184531),(610,127008694296791),(617,15089914069593136472110),(619,127008962322565),(624,122407539720160235898421252),(625,609136323133165828765366542398),(627,252569087675446006927650267140),(629,9372026984762030350542),(631,77078356133924276428005582),(632,1139537714687090857),(633,7047507509406495703176),(635,999917878962077846),(636,702640710263947284),(638,123709488226454),(640,77077323008161509486805126),(644,139103322095784),(645,138553566388311),(646,468430991934283783),(647,1080987620258488526),(648,77077913376038260135559361),(653,139102516789416),(654,1148538315932745878),(672,138553499222172),(675,53332622712861),(678,30240126795781),(686,16913342693),(687,1080962874132307989),(689,963856087936049173),(690,76170739364385796408262711),(691,139103322095700),(700,123160269340877),(701,8449455562004655816817),(704,103912372183072),(707,896276805966422114),(710,9335065931074321891414),(715,1040437629076996246),(717,15436906723),(720,3726688205987186515988),(721,5192928284428313638700532328046624),(730,5838708744),(733,9445602261084499320977),(739,468430990793498671),(740,636377351411665193009932591126),(741,633902377990552206066352316566),(742,69826370871355),(745,9445881510650816422063),(747,1080989267780247616),(748,963869286773473301),(765,3984965149814423953453),(770,139649050722388),(771,46733606690845),(772,77078356138428423997939765),(773,62126769553425),(777,4132561619849797025836),(778,4132561606655657517102),(779,4021840609816753848364),(788,1080994217999302828),(789,1135039063399170220),(790,1135037413527748780),(799,13503584177088541343790),(808,32038969482774016138862596),(809,218257487486980),(810,1144046262788341934),(811,1080995317645164718),(812,1144046262788145326),(813,1144045712428351662),(816,1044962122311065735),(817,609133602681357481412095959123),(824,572024230268100628),(826,9335160511064878801074),(830,7932757550916841644097),(831,1148557008301646014),(834,14363041960),(870,139102583955624),(871,76776087835077566113988807),(872,69827176570927),(873,1040449723704950919),(874,105014165512252),(885,9076662876011016405140),(886,103908211294240),(887,631419546256445733528854118550),(891,1153061708313116862),(892,1144045712428294318),(905,123616465476733269268643844),(907,1751936540138848260),(908,25994783133581884581265412),(909,1769950938648330244),(910,1787965337157812228),(911,5839167508),(912,1751958533056086060),(913,1823994134176776196),(914,1842008532686258180),(915,1080963426908545158),(916,2435051291319650533380),(917,9298023790043533295652),(918,3252489),(919,3318025),(920,3350793),(922,3318029),(923,1008885487811174433),(924,3318043),(926,9076667379610442629286),(927,3252517),(928,628947897750361596845895303334),(930,3186983),(932,3252519),(933,9408947465916823994534),(935,126450683084828),(936,1769972931565568044),(937,1013427578131185728),(938,1783483730447679532),(939,14352044320389790793794),(940,1819512527466643500),(941,1842030525603495980),(945,3350833),(946,14499618272979467206722),(947,14794766178158820032578),(948,6510215233),(950,1842020080779714564),(951,2679109),(952,8080646798915438805127),(953,77380661434346623454322867),(954,3318085),(956,15302434965),(958,3252551),(959,1144000075715485717),(960,3318087),(962,14942340130748496445506),(963,14757800630218742456338),(964,14610298737421724516418),(965,3318097),(966,1008892084881104917),(967,80273342496875),(969,92368775725188),(971,1026900988382969956),(972,954843394345042004),(973,864771401797632064),(974,138548264091780),(975,123709354000552),(976,32946918338680239438708780),(977,77380144655278989490184371),(978,1143994578694602878),(980,29139004432392),(981,963850593599782998),(982,819735405523927094),(984,869295345141883030),(986,9408970008657193697449),(989,657604719426961424),(996,1035953273654026336),(999,9335034403677772824780),(1001,292768064666263573),(1004,1491011),(1005,54429382639636),(1011,963870381587038228),(1012,15100870813),(1016,11275575392),(1017,633902075796053850299794063534),(1018,62128917061649),(1019,9076653868810755031091),(1020,53332018634774),(1021,9335137996365679403184),(1022,125908511531156),(1023,1148557009375518910),(1024,1153045214095073440),(1025,130857387729111),(1026,138554573111401),(1027,574473397201542190603923783812),(1028,1148557008569901247),(1029,10847144912743133528070),(1030,4362240008),(1034,1008886589873487968),(1041,1139514613868953628),(1045,139102516789344),(1046,869294245831614633),(1047,9076811514592278274183),(1048,77380661434359820077097153),(1049,1153054011127603376),(1050,33539064520726),(1051,9445818460806795747517),(1052,77380661366789332052598982),(1053,9408979020804116873397),(1054,626470506219260305545947963561),(1055,71939609662750368669941926),(1056,463926293533294599),(1058,2292174757820739149429402396712989),(1060,1085493418707820751),(1061,47833118335029),(1068,11275001941),(1073,127008962699430),(1080,131948576833616),(1085,1148538315999994054),(1087,1085493419378909320),(1089,8892362091552226476165),(1090,1062977070777794597),(1091,572024230267854903),(1093,8560329705973257527462),(1094,1139528366354497600),(1095,32989308690452),(1096,70126220757662196286144644),(1097,1157564208629399648),(1099,32989040254996),(1101,99516809379987),(1103,122105677222655503794348064),(1109,139103657705574),(1117,8275485590897981956027835883208736),(1124,9298244504369365565576),(1128,92369446150165),(1130,53331481894944),(1135,6752310062980900307046),(1140,454899300049461268),(1142,9445818463006959730857),(1144,11275001940),(1148,35738154885149),(1149,1080990366620786742),(1150,1107989974220185750),(1151,846776247090651269),(1152,127008962683044),(1153,140200686117036),(1154,633902377437149884406499500192),(1155,8560316189677757006022),(1156,46733271195701),(1157,46733271162933),(1158,9408812373322977894598),(1159,46732801212438),(1160,30225580658762184805916678),(1161,1071984270166614182),(1162,47832447057940),(1163,161649390804912117166679085915197917942716916079706130),(1164,153825244228833980577325561484710487973906),(1165,4685981960860659458085),(1166,8523595831),(1167,51682885394454),(1168,34088551882774),(1169,47832917008437),(1172,71637415128336662732808358),(1173,972894631594459269),(1174,972894631594729605),(1175,628950012817080541043446350017),(1177,495453140528439366),(1178,71335183677961894102401192),(1179,1139543212245663940),(1180,1062975421309026473),(1181,56631627399206),(1182,8338793068526037368886),(1184,1040450275608510614),(1185,1004372544080191591),(1187,1153061709319864508),(1188,572024229194113079),(1190,132506654990502),(1191,135802303979668),(1192,106115355779241),(1193,30240126828564),(1194,105015239254048),(1195,262470492037476332793191841836),(1197,968374537145360519),(1198,103366241001619),(1199,117110606307475),(1200,9445818439365111021737),(1201,118210855846020),(1202,1148522370866495638),(1203,8892371098751481725124),(1204,9408978994412616229012),(1205,572019281996005438),(1207,1044953874564694152),(1208,74357239914028594649227399),(1209,9076820523440800456902),(1210,8781695141206178586793),(1212,855784546259771542),(1213,140200551833772),(1214,1148541614467727558),(1215,32039854985043497655132164),(1216,46733808001044),(1218,1144046262788087982),(1219,72846562326919316090921136),(1221,70126220825214540153864254),(1222,67623522172948),(1223,8560158544446727987336),(1225,8523538487),(1226,968374537145335958),(1227,1085473624411127944),(1228,8560262135479393320980),(1229,100616454529047),(1230,1044961022799683748),(1231,12886081569),(1232,69823350833184),(1233,69825498456112),(1234,9445881522749001547998),(1235,745559),(1236,1148518522240204950),(1237,76171182117838041390874820),(1238,139100905971886),(1239,32989040255012),(1240,9445818439364641202336),(1241,38387453542906633537437732),(1242,100617461989524),(1244,77380661434350473288736961),(1245,8560158537849054044293),(1246,8523620407),(1247,1139538264443338957),(1248,571992890495336480),(1249,9335160511064274591891),(1250,468430989786751023),(1251,34088551882790),(1253,139102516789276),(1255,9224412492627606724791),(1257,1148518521837527190),(1258,1139511323186667653),(1259,571992890495377446),(1261,46734747541533),(1262,1085491218207924381),(1263,6510329921),(1264,9445818464106941382829),(1266,140204578291884),(1267,62128917299217),(1268,98966516178965),(1269,14026547232),(1270,1153027620096827559),(1271,5704671252),(1272,46732801245204),(1273,633901471333153050184327233708),(1274,9076816018191838306482),(1275,10133700628),(1276,69823350931488),(1277,9999917124),(1278,103366375415972),(1280,77078356178959722744570049),(1281,46732935602212),(1282,1144006672517021758),(1283,1148550409084117152),(1284,9076622334260735811613),(1285,3691249684),(1287,382843355278901268),(1288,1080949679992774677),(1289,99517749108884),(1290,46732801359908),(1291,262474421489161483201370275844),(1292,62126769537041),(1293,53332018651189),(1294,9335034402577858142292),(1295,105563586043937),(1296,69825297104947),(1297,972894629648466067),(1298,869299193499615293),(1299,6510329885),(1300,9335183005420965167254),(1301,1139534415010627612),(1302,60480052568102),(1303,3691397158),(1304,14966071328),(1306,1040437078246555702),(1307,9999482902),(1308,4362526758),(1309,9445881522749001547966),(1311,30240126844950),(1312,139652338819167),(1313,8560320698775009263749),(1314,29139205685253),(1316,29139205799955),(1317,9224480046622218576019),(1318,139103321096220),(1319,35737819324454),(1320,14905446628856040898589),(1322,2292174748450641606618551853170694),(1323,972895731307806868),(1324,486445941139071012),(1326,819740899793092629),(1328,572024230469492830),(1329,9408852905718818807991),(1330,14362534021),(1331,9076667379610442629270),(1332,8523409190731657134287),(1333,9076811514592278274246),(1334,9076770979995400183955),(1335,972895730301067411),(1336,9408965501208202059959),(1337,106115557138606),(1338,106115557081245),(1339,1026924081684324520),(1340,9076694401208206639236),(1341,1139510767725756444),(1342,1148524020133961863),(1343,1031430430090764457),(1344,752161617890566242),(1345,794711),(1346,9408965510005369061569),(1347,7181320242),(1348,1153060609606516845),(1349,77380144799408473029337248),(1351,139654888939607),(1352,139654889914463),(1353,1008911876090159157),(1354,1148550411634393254),(1355,9445818439364976763040),(1356,1040435979809603759),(1357,53332622835729),(1358,1148524020133937318),(1359,103366240837765),(1360,2150185501824502583400235148558340),(1361,105014636109975),(1362,9445872513900143747260),(1363,8523595835),(1364,103366241058837),(1365,9076843046387410083975),(1366,139103724535895),(1367,124807187701924),(1368,1148544913941799047),(1369,51682885427219),(1370,9445818464106740195504),(1371,9408852906269715513494),(1372,9445881516150992003248),(1373,1040432131183132807),(1374,8892344072204706979976),(1377,1108016912255041711),(1378,9445881522744773197999),(1379,1107986125795221654),(1380,69825297096763),(1381,495453140528439334),(1383,8560329700476370092167),(1384,9408852906269715611798),(1386,572019282331623472),(1387,1107986125593821247),(1388,9076667379610174193814),(1389,72846082459336082153635976),(1390,56631627014151),(1391,1148524020133961878),(1392,9445881522745175892149),(1393,1148550411634352305),(1395,116558702747783),(1396,139101174472878),(1397,1135011022027219100),(1398,69823350874141),(1399,9445881518900173586611),(1400,1148557009174143191),(1401,77380661402831873436532908),(1402,17282012711237326575327518455906025508),(1403,633902378470275642222282490038),(1405,139650191073343),(1406,508942496181780497),(1407,6715272442052011352117),(1408,824258248953725061),(1410,1144046262049292393),(1411,1080989267109158966),(1412,138554573095017),(1413,1153045214095073300),(1415,7785350250756039655556),(1416,35737819324445),(1417,1946337300),(1418,1135033561142566982),(1419,103366241173637),(1420,5704810525),(1421,6936790980428728803396),(1422,131957302001829),(1424,382843355748802580),(1425,9445881522749001294014),(1426,1787965339640979460),(1427,69825498669118),(1428,123314603042287727034376258),(1429,6510305312),(1430,5192928283521803164900275335512086),(1431,3911164653923268296724),(1432,2150192940044241205894887984447516),(1433,9335137994715808047252),(1434,4161200147),(1435,100065692762245),(1436,69825498669088),(1437,9445881522747390746814),(1438,5704515603),(1439,131957302001836),(1440,47833453936695),(1442,572019281593229374),(1443,7969930302377627287687),(1444,1148536666665402575),(1445,1823994134915096582),(1446,572019281996062790),(1447,981897982156210240),(1449,69822679752751),(1450,9076798002144061571095),(1451,1144034165945630846),(1452,7674638256169058181253),(1453,9408979023552426025150),(1454,62128917159968),(1455,1139543212245418148),(1457,9371914363979785339006),(1458,4161200178),(1459,9408965508355497582782),(1460,69827176046639),(1461,132502493905041),(1462,69825296998447),(1463,1148557009039663292),(1464,549710667369743584149977751590),(1465,127008492937429),(1466,3099395315889445421062),(1467,1108007568553975958),(1470,633902378470275652120437309614),(1471,9408924967160811806901),(1472,468430990793400358),(1473,1135025315879510148),(1474,262463238002880242658658484246),(1476,59380540940324),(1477,32040260844939413081341956),(1478,3837386691975785865248),(1479,106115557138460),(1480,1139516820879220884),(1481,77380661380308928101482672),(1482,486445941273698372),(1483,9445881522748330090677),(1484,1139516820879220900),(1485,9445881489759759950000),(1486,132505782591621),(1487,436884902144081949),(1488,8523702366),(1490,1157565308946219072),(1491,141295700803648),(1492,869294244891885596),(1493,8560081978854747472005),(1494,468430992873545735),(1495,1022376496021151780),(1496,1783483730917580844),(1497,108312969494662),(1498,77380587620352029118341288),(1499,3837386691972967055367),(1500,1157564208629153856),(1501,127008023158934),(1502,968378385771700374),(1503,9298118379386046660742),(1504,9408884439714182652111),(1505,972895727079120967),(1506,117111814070405),(1507,35737349513248),(1508,58830852235332),(1509,69826370846779),(1510,9408979023553701355727),(1512,9408979020801700782261),(1513,119861197504711),(1514,5172633490890096238072543470485671),(1515,2150098845719558045365482201071620),(1516,9999933472),(1517,981902380337037398),(1518,9445602263833748308143),(1519,9408947493957323702462),(1520,972895731106373767),(1521,9408979020803646873781),(1522,9408947495606255362220),(1523,959372835784401053),(1524,74357424264358147099312296),(1525,262463238002875734110222065670),(1526,8560329700476840444040),(1527,76473118411319672397537488),(1528,77077581330138582339649705),(1529,6510207008),(1530,139654888955999),(1531,8523620432),(1532,77380587633869974691815598),(1533,8560329707622524969126),(1534,122408425186410819356295234),(1535,6632662411320140293001569326694466),(1536,9076883579334148350118),(1537,132504104681649),(1538,954851641688998020),(1539,70126220933327874010955926),(1540,869294244891959444),(1541,1080983771162443888),(1542,3984965149814424215629),(1543,959376134184804486),(1544,118211795656837),(1545,8560262142083711697029),(1546,968382234062151812),(1547,1044953874766020741),(1548,70126110225840185393381574),(1549,972894630655205523),(1550,633902378359595187678180262094),(1552,56630687752199),(1553,1148557008100139191),(1554,77078319244940828349309135),(1555,77380661420849022000152751),(1556,959366238379032733),(1557,3911092592480805453844),(1559,77078356079876674463203382),(1560,4362461201),(1562,3837386693622905561120),(1563,1777731),(1564,1787957642321502229),(1565,549493036985049138),(1566,4362526770),(1567,98531513050719486512644174),(1568,463906499438460975),(1569,69826371133505),(1570,17614360195764928077450771906454241284),(1571,468430992672694351),(1573,53331683303456),(1576,968374535534575763),(1578,1157565308946088000),(1579,999917878962077875),(1580,1035950524204638342),(1581,1148550411634647206),(1582,1139543209829392544),(1584,131956697530473),(1585,74357129233564148096352388),(1586,1139528367697477686),(1587,4169450606599229415441),(1588,9408979023553701093565),(1590,8412530547011919970436),(1592,131956831748201),(1593,8892375604550803300525),(1594,47832312840221),(1595,116011228913830),(1596,9076770979996407218326),(1597,9408979023553701093557),(1598,116559038292103),(1599,9445881521098123124919),(1600,794718),(1601,1153054011261837488),(1602,77380661434330680401559725),(1604,139649251811423),(1605,9371765697908786602038),(1606,1035925232349929606),(1607,69520245214845237038596230),(1608,9445818463007429894320),(1609,1031423832416821381),(1610,508966138433806372),(1611,9445818456959444770976),(1613,5704802357),(1614,9224480049372071608498),(1615,6509740052),(1616,6510010388),(1617,29139205857302),(1618,53329870954518),(1619,53330676203540),(1620,35737819283488),(1621,122602056712224),(1622,30240126795805),(1623,391851654716334102),(1624,132506520756388),(1625,1148545463832297679),(1626,9408979020801700700329),(1627,9445881521099398504670),(1628,1071984270166999255),(1629,9445881516150522241214),(1630,53330676531260),(1631,9076798003793396162710),(1632,382841706011574301),(1633,70126147096801536703266948),(1634,963875880353570880),(1635,1031443076219551892),(1636,8892375602351109079176),(1637,626470506219336878835851903152),(1638,9445872513899807908013),(1640,12818243634),(1641,42540285934636425535326247629790445728),(1642,4362526773),(1643,9076770979996205965462),(1644,4161200181),(1645,972894631594926228),(1646,8523276341),(1647,53330676531248),(1648,53330676473904),(1649,9335137996365948010660),(1651,1130525566757953671),(1652,35738289143837),(1653,9445881516150522306720),(1655,8523358268),(1656,76473450484245892672528553),(1657,139103254085719),(1658,869294245563146388),(1659,77380144857966262831538351),(1661,8892375602350907752584),(1662,1031443076219043987),(1664,571992890830938160),(1666,1071984270166909094),(1667,571992890495352854),(1668,571992890495377430),(1669,1040481),(1670,454892702778163205),(1671,8523620381),(1672,572017630178107414),(1673,1085495613099917444),(1674,1044953874766004359),(1675,1148557009375502524),(1676,5704417299),(1677,574471884826615927517700432028),(1679,98410317651988),(1680,1148522370866495654),(1681,712771),(1682,7969952820925654245509),(1683,1031424932129874068),(1684,71637415128356456358346950),(1686,981901280825409620),(1687,9408979012556504391863),(1688,15089945617330784911409),(1689,9224480048822248685746),(1690,1040435979809603750),(1691,9335165016312028504233),(1692,72241878047170970334658756),(1693,5839044627),(1694,279806487847978715594323533856),(1695,9408924972660920205478),(1697,9445872508951536099516),(1699,626467786025566774630070681732),(1700,88859885128367218314625030),(1702,30830043577577798159613956),(1703,123709689569415),(1704,423386197889835030),(1706,1139542654636695573),(1707,3557007382),(1708,9445872506202622533789),(1710,32038895664264827462058000),(1712,9076667379610442653865),(1714,35736074240020),(1715,8302007719553616126097),(1716,1324087980348203017),(1717,6308945939),(1718,4169432590551519699012),(1720,47832447107091),(1721,77078356066365882695024742),(1722,468430992873914404),(1723,139652338819104),(1724,85771571437601),(1725,391851654179504150),(1726,508963937866604583),(1727,1040457421158686884),(1728,999917878961578119),(1729,69826370822199),(1730,9408979020804318355649),(1732,69826572460049),(1733,32040039484012181592473620),(1734,3984965149811403816965),(1735,4362256392),(1736,5839003656),(1737,1035953270835454006),(1738,139653010940110),(1740,21441953300487),(1741,1747451633954234372),(1742,5192920853160820820690142976377001),(1744,572019281996062758),(1745,1319590975911280644),(1746,32038674285319895036256262),(1747,1008926177124515936),(1748,9445818464107210014925),(1749,9445872508952140120269),(1752,999917878961954963),(1753,633901773380077451713015414940),(1754,972890232743035016),(1755,7969952822025636069509),(1756,1824004582758588422),(1757,116558701961237),(1758,18279035134983241956655650267629731884),(1759,5838733332),(1760,5839003668),(1763,138553096519884),(1765,9076811514592278274198),(1766,14905446628856175190060),(1767,981897982156128310),(1768,14905446628856040955950),(1769,810733704968315012),(1770,1071983720276615337),(1771,138553566380241),(1772,8892375584755768672420),(1773,1148557008704118973),(1775,46732801130504),(1776,1008905279020638229),(1777,29140346839060),(1778,896314743211597958),(1781,6510215185),(1782,7584096273),(1783,1139533865322020892),(1784,69825498636320),(1785,572010484829003831),(1786,8523358256),(1787,2150170653798360943369593620054020),(1788,5192925804921273132636621099106478),(1789,77077913376038260135559344),(1790,9445881489759759859872),(1791,7121294493398921978023),(1792,139100368904339),(1794,138553498263639),(1795,119860593524904),(1796,9445818460806728515759),(1798,8707908163813706997813),(1799,9408978992213727289513),(1800,1148557008704381135),(1801,5838905373),(1802,1148557006153785504),(1803,5838708756),(1804,1031427681043259561),(1805,9076667382909313130665),(1806,1459226208289464324),(1807,1035913683048079393),(1808,1139523968308584512),(1810,6715317451105015078933),(1811,9445818460806594298029),(1812,981897982155915292),(1814,1062977070777655460),(1815,9445818464106471358633),(1816,130299040931876),(1817,138553499181212),(1818,454899300049502253),(1819,572019281995948097),(1820,106115691372716),(1821,55313042229327946379411543),(1822,1040432131384615062),(1823,508942496181903392),(1824,508942495712141344),(1827,124807321936022),(1828,574473699359187614263772512390),(1831,1040435979809603753),(1832,42540184495352216104079571086353113257),(1835,596741507091464576815783280772),(1836,1842018981268070406),(1838,572024230469156911),(1840,69825632911422),(1841,141303419248704),(1842,4685981960860726591535),(1843,10773348945742050795524),(1844,88255274419400942188396548),(1845,74357830281905344559308966),(1846,6510272577),(1848,1035953271506542656),(1849,572010484829167671),(1850,1148522370865455127),(1851,7121298999746992775313),(1852,262470492295739762522475110406),(1853,572019281996062765),(1854,4169459615997977010213),(1855,69826370846771),(1856,4058752127208773836847),(1857,4169432591651031146543),(1858,123708883837075),(1859,4169432591651232735311),(1860,2435145868011806728196),(1861,30830043577577798159638532),(1862,123709689569413),(1864,1153061709319610556),(1865,92369446412309),(1866,9445881521099398504543),(1867,1008928926306238620),(1868,3136216737647807332357),(1869,1112516666678870180),(1870,1035927981732978822),(1873,42540184500304883287636205883685912752),(1874,17614360195764928077432756408097587204),(1876,508960088569397265),(1877,88255274473445787856699396),(1878,572019281996005441),(1879,1148538315932352583),(1880,382841706145816605),(1881,32038895677780574146437148),(1882,32038895686789422668619804),(1883,8412417914134711410709),(1885,9408979014206107541697),(1886,69826371108911),(1889,5192905994554511962466671706652840),(1890,1139543212245393582),(1891,8523620417),(1892,574473094822490829554969542788),(1893,126459139391593),(1895,9408979020804653899959),(1899,1044961022799421573),(1900,8560158547195238596744),(1902,1080989269927731296),(1903,9408879909723054637222),(1904,1080956829100482672),(1905,1071984270166843558),(1907,9334921801040758481065),(1909,9335137974922383892649),(1915,1080990364875956252),(1916,8043730788922128744582),(1917,1144053407868239900)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720462 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5f4492c52f0fd9 0x24641e08d670f96 0x22bc28388eb122e 0x2acc1b285650192) (w 0x2bc08b84e50966 0x2fc2a488270b72 0x11c46e3491791b2 0x17dc20783cd086e)) (q (w 0x209c48b88f30b92 0x15941b2850b017e 0x3244578507022e 0x375c2ae840e817f) (w 0xc0405f83d30a3e 0x22fc06488af0a0e 0x29fc4a88200817f 0x62c3e543018372))) (q (q (w 0x19403c813506cb 0x285c24185828a17 0x5d409a801b0e52 0x2acc27284e90966) (w 0x45c44c88eb0aaa 0x142c4cb44b39842 0xbb4082870f119a 0x5a465187ec89cb)) (q (w 0x142e14d83ab0b76 0x15760c98b6b0e29 0x53405b80871cad 0x22ba0a6c2070cf6) (w 0xa9c50a85658a5e 0x1c4438a86b505de 0xb040ff81a7029a 0x16ee0328d8e829b)))) (q (q (q (w 0x21d42dd855d0299 0x1fb40bf8ca2829b 0x34820a6c875029a 0xa7c14387110576) (w 0x37d447b414d829a 0xa1c15d82ef0d6a 0x22fa143c87504de 0x1ad435d88f71c6e)) (q (w 0x157672782ef11c6 0x25413684690161 0x88c29385391b8e 0xa60ff81b30052) (w 0x1c743aa8bb11c7d 0xa43ce803d02e6 0x35407083130632 0xb2c163872b115e))) (q (q (w 0xa9c15e82bb142a 0x16ec0ff81a70aba 0x21d444c88eb11e6 0x19cc058426d850e) (w 0x395c47b823b0de6 0x164175820703fe 0x2e0c3ce88bf00a6 0xa4457405985da)) (q (w 0x7fc0d3872b142a 0x534136805900e6 0xad415e82bb1086 0x21d435082a70d4e) (w 0x16617588be8053 0xbbc35a86bb11ee 0xa614388750052 0x14c03980c10f39))))) (q (q (q (q (w 0x23ca0a6c1ff05aa 0x2bc5488e3b16d6 0xa6c176814d0372 0x2a7447b8e4f11c6) (w 0x53617786bb117e 0x23cc4028a911c75 0x534421850b09ca 0x238c35d88f7117e)) (q (w 0xa472782ef153a 0x2eaa014c2ed020a 0x1614466414d80ee 0x139c09a423b8192) (w 0x22ec256876d0e26 0x35c11d85510a96 0x2264475871f01c6 0x5d406488cd095a))) (q (q (w 0x82211dc0c9119a 0x2bac4f6426d8376 0x12b63828b92850f 0x14142628dd7182d) (w 0xd3c5cf44e7919a 0x152e15a89948a17 0x1a41418b451089 0x1c8c5a5875d026e)) (q (w 0x2c9c5a98a510e42 0xc7408981091382 0x63413583cb062a 0x9ae16d87d906b6) (w 0x36f21e5c3ef082d 0x177c5ca45518b9a 0x16ee1b68b648abb 0x101a2e4c3391909)))) (q (q (q (w 0x114c316440783be 0x2b0c5f444538482 0x19ee03b8c128ce7 0x1aa4661802d1339) (w 0x1c4e69d80088e23 0x1c7e32b89e50df5 0x1bba1afc35f0e41 0x27944e746ef87e2)) (q (w 0x1b0c38a472b8446 0x9b603b826c8ebb 0x2423b6c3570e41 0x25cc65c40918482) (w 0x210e02a81ec8483 0x3572202c42f0809 0x211633286690456 0x22ee4598a270fbd))) (q (q (w 0xcd42338a771805 0x281c02d4467853a 0x24661b1842a922f 0x225a493ca7300b5) (w 0x213c188833b0ac6 0x11742e04931806e 0x128c2f58510927f 0x25162518e508a23)) (q (w 0x252e361858b196d 0x1c8a2c6c5210b19 0xabc16f8bb70232 0x6b439d87430e42) (w 0x16a42d38227004e 0xcd402d41198b2a 0x225a157c931035b 0x29cc53a805b0bb2)))))) (q (q (q (q (q (w 0x257c5df49318622 0x1f2a4acca7319ea 0x19403c813502fa 0x23324b6c5ef1db2) (w 0x17c26f80bf0966 0x66c2958d9c8967 0xa7427283010756 0x38e40148be70bee)) (q (w 0x38ea014c2b5105a 0x2a4401488f3100a 0x217415a8a9d11ee 0x17c47184df0966) (w 0x12ce02f8a8e8053 0x13960f081db12b1 0x39e15a882d01cd 0x34407c8e170fd9))) (q (q (w 0x2e3a416c05f19ea 0x6c0b483a312da 0x2acc1a7804d1a9a 0x22646a884e908fe) (w 0x1ed2274c1170b72 0xde432786fb0bde 0x13a42a484b30d62 0x85c10e8245050a)) (q (w 0x1394073885d105a 0x2fc70240e780be 0x72c47184df08fe 0x2fe073802900be) (w 0x21740eb81dd12b1 0x17c0738029017e 0x2fe0798bbe8053 0x4a073c1091889)))) (q (q (q (w 0x31ca10ec82f12e2 0x97a23fc5990bca 0x1b0c4dc86b31012 0xfc428282408967) (w 0x17c06642418d6e 0x139623a8414819b 0x16a1b4c3691d15 0x1b411d43498692)) (q (w 0x22fc11d88ae89d3 0xcd423383ac8477 0x1ed627488bc8c9f 0x24aa416c5750809) (w 0x4bc11d40f781ee 0x256613081ec9257 0x95a4b6ccdd11e9 0x93c31e81cd138a))) (q (q (w 0x1534592424f86d6 0x20042988c0a84af 0x1b445649718a42 0x2c2c277497380be) (w 0x25dc64f88ca92ef 0x22f40878385174a 0x25b44798d5512e6 0x23cc6aa8ca092ef)) (q (w 0x22f42b88d729307 0x16e416080bb1c22 0x25dc4c188cb11e6 0x20d41268eb28177) (w 0x25b241ac2e105be 0x93475240bb8176 0xb86154892105c2 0x25b63598575197d))))) (q (q (q (q (w 0x22f44b9c97311e5 0x23cc386897092ef 0x103a4b8c973117a 0x14b447943ef87de) (w 0x22b4508813092e7 0x5a40ca810f12e6 0x44c6fb497192e2 0x12c4257801f0876)) (q (w 0x16140988589026e 0x60406f84cd1632 0x25ce22c8588895f 0x23ca4c1cbf3165d) (w 0x26f447a88251c2a 0x264619a88f29313 0x26264b889891195 0x23d4068896911e5))) (q (q (w 0x232c08789bd0262 0x25c405d805b02d2 0x2c7416c40bb9312 0x20924c4c33516de) (w 0x37fc18040bb8176 0xc064128e190bea 0xccc539839f1a35 0x22f403f88ac932b)) (q (w 0xc3a4dbc2dd12be 0x66c34d894f0296 0x263c1cd829b0e7a 0x26dc77082071db2) (w 0x66a0a5c995056a 0x253e0db88ff1376 0x48447e8ee711e5 0x22b403f88bd0d76)))) (q (q (q (w 0x7744a781e712be 0x9741c689950296 0x16142ad88f48297 0xb640608adf04bb) (w 0x7ce2ed89b703e6 0x16c0db8b9911e5 0x25da4a7c0bb10b6 0x263e02d82b512b6)) (q (w 0x216c4c7894f03cd 0x26440f9494f8176 0x16c180814b129e 0x2ec42d88cb02d2) (w 0xaf40f3414b904a 0x1aec5188b7683e7 0x3744fb80bb10b6 0x79a180c8cb02d2))) (q (q (w 0x4ec5e940f781ee 0x3c46288a6f0a72 0x2f8418087eb01ee 0x2ec42d85030972) (w 0x4ee1bb825c81ef 0x1aec15e812105e2 0xbb404c84fe8603 0x2c3c0ee83f300c6)) (q (w 0x4ea031c6bb03ce 0x2cac211409982d2 0x16541e18725171a 0x235c2ae8107021a) (w 0x176c2fa860d0262 0x22c0d9814d0486 0x77c4a8822311c2 0x26417882ed0576))))))) (q (q (q (q (q (q (w 0x1ec453a80630032 0x39435d889511ce 0x6440b483011dc2 0x18c082890e80c7) (w 0x74394406382d2 0x355c59e8137021a 0x1fac0cd809d13e2 0x3dc45680e500c6)) (q (w 0x52c4128169112a 0x25dc46580bb10b6 0x5d414a825c80c7 0x232c47980bb10b6) (w 0x4840f3406380c6 0xdc479408b8246 0x2762f784068133 0x2ec031809910b5))) (q (q (w 0x19ec0a6862c80c7 0xa742fb8c9104da 0x266251870f006e 0x2b6205dc571064d) (w 0x1aec5de82ed050e 0xc145f440f79c72 0x3b0a09dcaeb0696 0x1144316414b8f46)) (q (w 0x19cc15a813a84bb 0xe7c64886870bd6 0xa1e251870f006e 0xc062f583f1182d) (w 0x128c167865b0d11 0x15bc1098544860b 0x1be4212842f0427 0x15bc23b434b8cb6)))) (q (q (q (w 0x28dc01d46f987d6 0x29ac08283fd0812 0x8f437c800f1b96 0xd2c343862308a6) (w 0xddc1ba8097060a 0x5a40cb839b1c72 0x1aec0058a970296 0xc0401b89dd0e1e)) (q (w 0x25e28280990946 0xe5c11f834b0d0d 0x1c3c01b8e3906ea 0x334a1cbc6bb0946) (w 0xd2a1cfc28d073e 0xdc3438287042e 0x1c3c1d586bb0946 0xdc11f825c850f))) (q (q (w 0xe5c1cf828684bb 0xa1e4ee86bb0e1e 0x29c437b86a70ce5 0xd2e35d83770ae2) (w 0x704441802b1369 0xa1c11f825d0276 0x277435d80370296 0x26425183010696)) (q (w 0x25a09dc70f0a0a 0xe5c60183050be2 0xd2c09d837106ea 0xc0404c870f13ba) (w 0x84a04bc4a30a0a 0x4ee212842f07d6 0x205a0a5c2971c4d 0x39220e0c8190192))))) (q (q (q (q (w 0x2c2fb8077013a 0x128c0e083d1084a 0x3a04ec52b012e 0xfb44b342138a3e) (w 0xa1e1cd8c8e84bb 0x16c45f811109f1 0x8f401d80d101f6 0x2ad420484530c5a)) (q (w 0x299414386890d0e 0x31642368591032e 0x14bc00584a30e1e 0x84c12e8099006e) (w 0x1eba01dc50707aa 0x4442da813502e2 0x84e54f805a8133 0xdc45f80650131))) (q (q (w 0xf5401d8d250822 0xee25185070a5e 0x23b40a6826d0c59 0x1c3c01b829d0bee) (w 0x25c04e803b0382 0x3243ee403b80c6 0xdc11d40978fbe 0x2f6c0648d2c8133)) (q (w 0x104403285b4813b 0x5471483b90776 0x141c29784a30026 0x7064d8805a829b) (w 0xdc4b38945104d 0x10da12ec70f0a0e 0x11ac12e83d3094a 0x1c3c01b859108e2)))) (q (q (q (w 0x31b212ec5070946 0x234402d426d856a 0x17c46df80d104da 0xbb2143c1690bee) (w 0x21fc02ac05500a6 0x284c136842d1c72 0x9b628382b51446 0x2f641368c7500b5)) (q (w 0x9b629781690fa2 0xe9415e82e9019d 0x8fc2168929027e 0x18b40388cf50432) (w 0xf4c26a84170ef2 0x38246418d3908da 0x9b414e8e2f11da 0x128c3878037050e))) (q (q (w 0x9740a685070a5e 0x26428f8099029a 0x4fe01b88be8133 0x26601d80630132) (w 0x48460a83bb081d 0xee4207414d8246 0x372c5e98013002a 0x1aec28282cf029a)) (q (w 0x29bc6e58bd28433 0x97635d85050242 0x48c41784fd0025 0x344a136c6bb0a0a) (w 0x9b4251821904ba 0xec031809904db 0x300c3118df88133 0x10941b88e3906ea)))))) (q (q (q (q (q (w 0x52c0a680f6850f 0x1c3c01b85f7023e 0x196a08fc5050946 0x188c2f586870696) (w 0x3dc10b82971c4e 0x128c387803713ba 0x109a07bc11f084a 0x3dc091811f8242)) (q (w 0x85e5bf805a81ef 0x3dc01b852b0475 0xee031803b0132 0x16a04ccbe700b5) (w 0xa441340f797f2 0x2ea2014c8bf0476 0x2e0c0778ad90362 0x256c6b088ff0f3a))) (q (q (w 0x289c3f68b8f104e 0xad401486bb17ea 0xec46686dd00b6 0x25845718c8c8603) (w 0x1d408f4305874a 0x114c31680b10af2 0x129c34486870be2 0x281c5bf8adf0336)) (q (w 0x300c19883330e0a 0x99413181e3064a 0x29cc0eb882914e6 0x1d454e88f680eb) (w 0xc1454e4075856a 0x23dc1bb870514fa 0xec031830100ea 0xa1a03ac05b056a)))) (q (q (q (w 0xddc24d8e270bd6 0x1bc216865a8163 0x1a1c14c84110bd6 0x13640cd8a79094e) (w 0x18840588db312be 0x1de45da81c506ee 0x115c1d28bdd029e 0x2e443278467162e)) (q (w 0x1c2c77583351732 0x18c02d82b500ea 0x299417940758076 0x2c26e81eb0a06) (w 0xd60e380350072 0x4c201cc0850335 0xb7408280858bb2 0x1a6c0f5842d05e6))) (q (q (w 0x48c042411f8d4e 0x35dc4594085820a 0x11c408f808516ee 0x23c25386870cb6) (w 0x17ac01a82430072 0x300c71c80b106ea 0x1a9c352869b06e2 0x129c0cd403582d2)) (q (w 0x317401a868b0073 0xdc460183751d8a 0x188429d805f0db6 0x13fa01ac70b1c72) (w 0x18bc502408597a6 0x90c0e38b9d0d0e 0xd46d98c5d02a2 0xd3c36d86bd0d8a))))) (q (q (q (q (w 0x300c05883751d8a 0x1c2c71c862106e2 0x18c03a82c10076 0x222c6ac819a806b) (w 0x129c20381df0806 0x17dc194883d0fe6 0x38e46018621006a 0xdc4031870b0076)) (q (w 0xd61ba8ae906ea 0x206a058c02b0859 0x1c2c01a89611a16 0x258441480630076) (w 0x47e031870b006a 0xe920a8ccf31165 0xe7455041c5851a 0x16540c080dd1082))) (q (q (w 0x2084409881f0fa2 0xc44765881d1036 0x71e57482450676 0x2ab408183f11031) (w 0x71c2f5864503ca 0x22d20e3cae90582 0xec0e340cd819a 0x71e03a8063023e)) (q (w 0x1a0c34e86ab0ce5 0x17c430c83b3126a 0x1c2c03a82c1038e 0x2ba41468339006a) (w 0x66a01ac063023e 0xd419481d716d6 0xec08f833b15d2 0x2dd201ac0630e16)))) (q (q (q (w 0xd4413411f8882 0x78e1898908838f 0x1caa0f2c4c30029 0x1b43ef41eb834a) (w 0xddc2e442638fba 0x305c28b8b9c850f 0xa662948a1c851b 0xc0632183f70205)) (q (w 0x18b20a6c14d1281 0x3e4604423f847e 0x111c20b430580b6 0x301a192c4150206) (w 0x34244eb81050396 0xcd60068b368653 0x4c00a867d0f9d 0xce6298852d001e))) (q (q (w 0x24aa1a5cb1b00b5 0x2aac5674371898e 0xb4e169805a872f 0x305a1cfc53b0fbd) (w 0x123c5a743b39d1a 0x17419243fd8932 0x4c1c8405d80a6 0xe463088a58864b)) (q (w 0x14cc74285230649 0xc9600a83248807 0x219a203c10f1b1d 0x2692204c86500da) (w 0x3be221bc64d0aee 0x114e0f284478026 0xc92233c1811305 0x355a235c5290a7a)))))))) (q (q (q (q (q (q (q (w 0x14dc1924499821e 0x21ec19244a58a4a 0x79615f81e48987 0x4ca26ac43b0cd5) (w 0x72c69f44f9821e 0x307421285448af3 0x3cc44d45b5880a 0x176608289208b93)) (q (w 0xf2e1928d4f0795 0x1012311c3510ed9 0xdc40844058d66 0x18b60ba81731036) (w 0x100a199c33300b5 0xcc4168446588ca 0x11b44d241bf837e 0x190e3598577121a))) (q (q (w 0x17c40c84b90a36 0x1916413851b8e02 0xfc4416464f9052 0x3a5c29f818f10f6) (w 0x1acc2be8b9708a2 0x2d54490418f8e02 0x2d6c4ed834f0956 0x5bc35985850a92)) (q (w 0x2064413818f00b6 0x20a4327881710b2 0x3a4c505418f8286 0x196e0b781430c9f) (w 0x140c32d88f11031 0x63e0c7865b102e 0x18bc74181190ccd 0xd3c40e89a50b2a)))) (q (q (q (w 0x15dc40f8c71104a 0x10dc03e8b231372 0x14a4306853d1c0e 0x208440982c1172e) (w 0x14ec09786b30e02 0x2c8c1a78cd88233 0x1c0429e85291c0e 0x46402d812f0d66)) (q (w 0x63c3e888270a76 0x18b42c241199052 0x203c4138c230a92 0x63e58b805a825f) (w 0x4ba316c6a509b9 0x206208cc8290232 0x205c097c0c90a0a 0x20a438385910a5e))) (q (q (w 0x196e08c881b032a 0x20a432d85730805 0x196e08c881b0cba 0x19ce08c852f1035) (w 0x119408c812f1035 0x19cc40b80c91032 0x197441487070cb6 0x1e7a097c1191036)) (q (w 0x209a232c5910ae6 0x27dc2e5465b8a5a 0x5ac505880f06ee 0x4bc3e8865d0e0e) (w 0x20a408c881b0ae2 0x4bc0648e931032 0x205a097c1191036 0x141c414812f0c8a))))) (q (q (q (q (w 0x46440d812f102e 0x11962838464825f 0x205c0648ceb1031 0x203a232c4a308ca) (w 0x6540b4803b0c9e 0x1c1c097882508ca 0x172e08c881b1052 0x1916359813b0f3d)) (q (w 0x282c11e8aa900b5 0xe6c1cc86871246 0x32ec323834f1206 0x1e7c0b484a30e0e) (w 0x141c28d86451032 0x11940ca85cb102e 0x4bc412803b101e 0x20a408c881b0e0e))) (q (q (w 0x4644c988188233 0x4be32e803b101e 0x4c21cdc509104d 0x196c40b44659d26) (w 0x13f4082816908ca 0x1c3c1cd8a8b032a 0x203a097c12f0a0a 0x30aa0e3c9bd038e)) (q (w 0x1f447498b1911aa 0x13a4478439b9042 0x197436e81c688cb 0x4be08c812f1036) (w 0x4620e3c5eb1a09 0x196c40d851b9a16 0x21426087928b97 0x168450a40858116)))) (q (q (q (w 0x168607286950d26 0x19163088e7d0b51 0x30aa327c6531aad 0x17ac1c5467381ca) (w 0x36dc53687928717 0x36d233ec4b919b6 0x31e41e6867d00a6 0x140c5a486b31c0e)) (q (w 0x19f6281887b0972 0x1bca07cc0f900b5 0x16a362c64919ee 0x2da433442b98572) (w 0x17c45446f98c72 0x178471d476d91d6 0x1ec61178ad48f47 0x1fae0bf80dd0441))) (q (q (w 0x2b423f9ca1f0261 0x16a41ec0c50182 0x6c402d41bd837a 0xb46168805a8363) (w 0x16a16ac2d500b5 0xcc402d485991fa 0xb5e16b805a8663 0x3f216cc2d900b5)) (q (w 0x3d402d40fd8582 0x3be077805a81eb 0x16a079c0f300b5 0x6dc02d40fb81f6) (w 0xad615a805a836f 0x16a15bc2b700b5 0xb040e141b98372 0x72616081c88387)))))) (q (q (q (q (q (w 0x16a1a0c34100b5 0x27f402d433f867e 0x220e4ea805a90f7 0x16a195c32b00b5) (w 0x2b8402d488b935a 0x226e563805a912b 0x16a468caaf00b5 0x2ef402d48d59602)) (q (w 0x23f65c8805a91e3 0x16a47fcb9900b5 0x288c02d490997c6 0x24a6496805a921b) (w 0x16a495cc2900b5 0x2f4402d492d98f6 0xcf619e805a926b 0x330a4a7cc9300b5))) (q (q (w 0x304402d49518582 0x259e693805a92c3 0x4024bbcc0f00b5 0x28a402d41018582) (w 0x26461608de0931f 0x16a3b9c77300b5 0xb044f449959c36 0x26b671e805a934b)) (q (w 0x16a2afc2c10abd 0x94c02d49b19c32 0x25a64b4805a84a7 0x16a4daccb500b5) (w 0xb046a3495d92ba 0x26ee700805a936f 0xd1a4e2ced700b5 0x34dc02d43478582)))) (q (q (q (w 0x20ee41d805a9393 0x16a1a2c2c10689 0x33d402d49cd9c1e 0x27461608aac939f) (w 0x16a4eac2c11ba5 0x257c02d49d99836 0x1bae375805a92bf 0x16a3b8c2c10ee1)) (q (w 0xb0417a47278e4e 0x15ee2bd805a85eb 0x16a065c0cb00b5 0xb04388454b8a96) (w 0xa6014805a8e23 0x16a05fc0bf00b5 0xb0440349db972e 0x11fe23f805a8583))) (q (q (w 0x16a403c98900b5 0x6fc02d45c98b92 0xf1c4c08d0c80b7 0x7c00e8a0e837f) (w 0x5ac06f87e69303 0xf5e2cc83d68fcf 0x35fc2cc85e7136e 0x14d43f380969313)) (q (w 0x8ec45080370fcf 0x16543188c3e936f 0x3ac74c82cc93c7 0x27b606f8b1293d3) (w 0x38bc4cb8265139d 0x4c46ab806501a2 0x43c14e870f026a 0x22f40b481950fbe))))) (q (q (q (q (w 0x22fa09fc13f109e 0x1c3c09f83ad055e 0x4fe40c88bd053a 0xabe29385390649) (w 0x1ac437d875d0ded 0x1aa45ea81028ebb 0x2f0432689750d46 0x222a1fbc3f70aee)) (q (w 0x16b44dc8947068e 0x36041e5841107ba 0x14842b885010016 0x13bc236848f084a) (w 0x1bfc35985050a6a 0xd1e33f8af104d2 0xf2e36582b70d5d 0x195a280c48f0a1d))) (q (q (w 0x14145f6450f9586 0x140426284048d97 0x10162b88591192e 0x17bc41f8aa30df5) (w 0x1a9427b8cb30c9a 0xfc435b84f50d52 0x12e42818b48907f 0x26e6326875c92eb)) (q (w 0x278a4e7c0c10249 0x17f430787650ef6 0x1d962b485610aba 0x4946e58bd309f5) (w 0x23da10ec505043a 0x23b227dc85d19ba 0x398a476c70f053a 0x21da0a2c99f028a)))) (q (q (q (w 0x16440a287ef11f2 0xc4411f88ed0332 0x315c55e807905a6 0x25d4247856f09f6) (w 0x1ff4282852f17a6 0x147c00a84fd0182 0x2434296852b04ba 0x141412e897509f6)) (q (w 0x14b4295851f002a 0x14ac12e852d10ba 0xdb43b2896a828b 0x1f6411fc8d911e6) (w 0x21741c688f70782 0x1ff426e814511c6 0x25d427e8a690182 0x141426f825d002a))) (q (q (w 0x14ac28f852d0972 0x10446c080b0828b 0x12e41e98cc70163 0x2c626d80b089f7) (w 0x23da26dc06310e5 0x137c1c6885d047e 0xf0427d87d912ea 0x2c447184b909ba)) (q (w 0x15bc534828b0d76 0x1414192850117a6 0x14ac28f852d0972 0x14c46440b1828a) (w 0x2c40a2852d024a 0x1aec28283eb09fa 0x1e7a11fc4b90516 0xeec1dc840f0bee))))))) (q (q (q (q (q (q (w 0x128c11f8013001e 0x147c29581450162 0x14c45e940b18a0a 0x264c45041458a42) (w 0x13767088566847f 0x17ea27dc1ad05a5 0x2a0c45045fb8456 0x22c451b89688ecb)) (q (w 0x21340b481111326 0x2284451803704a6 0x1bc2129c8170eca 0x1bc635986c90aea) (w 0x87222bc1ad08ad 0x87635086ad0572 0x200429885210649 0x1d9627588028d43))) (q (q (w 0x19ec53780711121 0x17bc28283fd12de 0x15bc2b58b4f07e2 0xff448e884687fb) (w 0x20442b888770a92 0x13d4354893c87fb 0x16e426f83f10a0a 0x24122b5c3fd0d6e)) (q (w 0x15fc21f456f8ae2 0xa1e3808286887f 0xf3c30d85f10b5d 0xa743828b9a8aff) (w 0xc6c1cf88be8c37 0x17d40dc85b68cf7 0x71638281c48f3f 0x22462f88b9d0831)))) (q (q (q (w 0x32f44d786231b35 0x2ba445f462381d6 0x28ec12d86829193 0x94412a89c68d07) (w 0x9564da88be84a3 0x37641d281b11205 0x23b614e8705124e 0x254c6ba80d5023d)) (q (w 0x16542ef8a150b52 0x5f4040411f8552 0x311c23080a9014e 0x1e0c1408c3f0836) (w 0x1c7439287610e66 0x1efc3d580b90e46 0x19403b807900e2 0x69c0d481ab0406))) (q (q (w 0x73c2fb88ed023e 0x28b449981cb039a 0x213c43e85df0b2a 0x19243178867053a) (w 0x20645e8641116e 0x22f44988d17117d 0x192404088b5109e 0x22f2040c8bd10ce)) (q (w 0x11e454d40a784aa 0x17dc0a486890f7e 0xaa466886f70a92 0x20409f88b3014e) (w 0x22f44338705053a 0x3582040c819109e 0x186c464864915de 0x2041bb86b51032))))) (q (q (q (q (w 0x20645e88670e0a 0x150a053c67b10cd 0x121c0c240a98892 0x6162498b468293) (w 0x73640d8d790b11 0x150c197861907b1 0xa066f587ae84ab 0x233414087a90f95)) (q (w 0x129c251847900ca 0x128c24882550a4a 0xf4c20a840f0892 0x254c42e42818be2) (w 0x379464e86b9065f 0x12ec28c8cc701a2 0x24040ae81a70a86 0x137c02f8e3307f6))) (q (q (w 0x1fb21ecc57d0502 0x95220dc8491396 0x17c429b84618a4a 0x6044cc45199092) (w 0x1ff4068841b0c37 0x1f7a20dc5f107a6 0xf6420d85630c36 0x5421ecc5f107a6)) (q (w 0xf64466841b8a5a 0x19ee4cf81368c37 0x7e423686890e1e 0x3f40e1801500f2) (w 0x331c016823d01a2 0x1a7434f8e9b0b5e 0x147c25185f107a6 0x3f643f80650a56)))) (q (q (q (w 0x1ea0fcc70f1289 0x1c440cb8cc70056 0xf4c62c81f90b22 0x1c3c43f84a30be2) (w 0xb400a83ba832f 0x7e62cc890107d2 0x4dc3ea817f108d 0x70c0f882f312a6)) (q (w 0x70e03281a70466 0x7c603280790cf5 0x2ae2c880ab0d11 0x2ac33b858f0165) (w 0x16dc04881f100f6 0x30406180d10386 0x34e462c83bb19fa 0x65c1e985f10946))) (q (q (w 0x3f40fc83fb08de 0x186c43f851f0a56 0x1c4466340918502 0x2ae1e980770056) (w 0x17c430d887f0122 0x2c428c88cc8123 0x150a048c3d90122 0x1aa4038857f10fe)) (q (w 0x1dc46638b330582 0xf4c048800b05ea 0x124417240918be2 0x12f42238951077a) (w 0xfba061c5f107a6 0x266207ec0130922 0x103c25387bb0316 0x34407883bb102a)))))) (q (q (q (q (q (w 0x3f429780c3198e 0x17c404885390a4e 0x2ac44840c387a6 0xf4c04885270186) (w 0x271421640918be2 0x149c354844701fa 0x17c407c8539198e 0x2ae1e9809113b2)) (q (w 0x10b420784a304a9 0x27642f883bb084e 0x30e05583d30122 0x3c607e849b1a29) (w 0x3f64e286a91251 0x3f41e980f10185 0x732061c5f10122 0x43c42740f188f2))) (q (q (w 0x2ac07841978222 0x10cc68a84a70a3e 0x2444ec85f101fa 0x81a078c0c307a6) (w 0x184078879f0cf2 0x3f42198d1500ae 0x17c404880c313b2 0x35e43e0405787a6)) (q (w 0x19409b806182e2 0x147c0558057082a 0x129c25d8cc701a2 0x3f406184331a2a) (w 0xf4c2f8809113b2 0x5a41d68a1e80af 0x2ae29d84608123 0xd9402f818b0f7d)))) (q (q (q (w 0x129c078c9eb0187 0x111a07ec0570a06 0x23320e1c4bd0976 0x140c07e81cd82a2) (w 0x73207ec0570a0e 0x7c602b85070a06 0x7c20fcc2b90d5d 0x33c40534255937a)) (q (w 0x11c40554281917e 0x14dc1e286fd0d02 0x141c2f883d30c32 0x1a745ef40ab80ae) (w 0x230405588be8583 0x95407e80570a06 0xb32055c1f11506 0x14ec0d382810ac6))) (q (q (w 0xf4c30c8b5f00be 0x3f402b85030be2 0x3f454188be81fb 0x3f602b850303e2) (w 0x15c28186cd104e 0x17c42e40fd81fa 0x15c0558503109e 0x2ac4b386848157)) (q (w 0x3f402b84d90a06 0x2ae3828c2680af 0x3f636b840b1115 0x23c20c2c06f0309) (w 0x3cc0f341f18116 0x95602b87fd12c2 0x4d2140c7031975 0x156c55342e58ca6))))) (q (q (q (q (w 0xd962928bd285eb 0x206441385370cfa 0x3b1c40d43c588ca 0x20a42e588110cb6) (w 0xc4c44743c5878a 0xfa60b4813687b3 0x26ba1f7c12f1021 0xf3c12e43fb844e)) (q (w 0xe5c207879303d2 0x141405e85010766 0x1adc2f38599098a 0x193c3c441e987e2) (w 0x3aa41a7875c84bb 0x344169440b8afa 0x1be46be8354888f 0xed41c744618c62))) (q (q (w 0x11b64f78cc0876b 0x1d44346877b187d 0xd52237cbcb0dca 0xe6a1aacb69048e) (w 0xe6e1e2881712e6 0x10c24585e10b89 0x4d4349804500ce 0x39641d886530996)) (q (w 0x108c3c48c2b01c6 0x271c02489208763 0x134421d8c2a8093 0x3a4c23687d088e3) (w 0x30aa236c3c5102e 0x11b441d882516ba 0x20842c284591d26 0x150440b8ec71052)))) (q (q (q (w 0x1f440c383c50afa 0x11b63e881870b12 0x28e465480a11d11 0x11c406b80e3080e) (w 0x20840c6858508b2 0xf1440b880f1026 0x2d7433940d78ed2 0x14f4703807d104a)) (q (w 0x116441088270a52 0x11b40bd85890b0a 0xf1440b8ec71052 0x2d742a783b0880f) (w 0x204c410883b104a 0x16142c484590b3a 0x32c40f83c5102e 0x11b64fd82d68197))) (q (q (w 0x5ec20380cb104d 0x32e06b8ec71052 0x32e0658e6d1031 0x32e065851b1021) (w 0x18c434789430cc5 0x18c43388a6081af 0x1a3c0978119104a 0x20640f4881f099a)) (q (w 0x205c065881b08ca 0x13f470341e9878a 0x209c08285310a42 0x7a440884079aca) (w 0xf1440b87d11d26 0x32c40d84651032 0x32e065881b0fd2 0x30fa0f4c53d1c0d))))))))) (q (q (q (q (q (q (q (q (w 0x1f40f4448b8c7e 0x3b1c41488270a52 0x206a0f4c12f1022 0x7a641381e90a6a) (w 0x12ee5e986471071 0x2f4c41f85f9120d 0xf1429985230806 0x15c428281e90196)) (q (w 0x140429088268807 0x2042201c1e90806 0x206c36e81190ed2 0x3062265c4790806) (w 0x32c1e2883f0bf2 0x325228cc3eb084a 0x1e0c0d38c3f0cbe 0x19cc0688e5905b2))) (q (q (w 0x204c41085891856 0x205c2ca884116ba 0x634065881d078a 0x146e22a84df1022) (w 0x88c16c81bd0109 0x134c17c872706fe 0x9cc595842312ae 0x337c3d980950126)) (q (w 0x102c23b83b5071e 0x207c4dc864d069e 0x1acc40988210a36 0x32c6308b5d0996) (w 0x206c0c681e9104a 0x1b7408c88110806 0xfac22a842f084a 0x2143398340810b)))) (q (q (q (w 0x205c5ae882108aa 0x6340f48825078a 0x46440884031036 0x28c40f4846b0dba) (w 0x100c40d818d104e 0x322436e81191022 0x2163f881750b0a 0x6fa04ac0cb18c1)) (q (w 0x2141b840eb81d6 0x101a042c3c5102e 0x1f441e288171d26 0x20442328819010a) (w 0x14c42294119825e 0x2bdc2cd83cb13ea 0x2bc448487730c82 0x4be2b886b3179a))) (q (q (w 0x1f440c3839b0a8d 0x46440d8187810a 0x11742a8411987de 0x39ec61a8b4d0c62) (w 0x207441085951d5a 0x25441284650196 0x250440f40958232 0x133404a81050956)) (q (w 0x205c749817f1aca 0x141404287d1078a 0x119440c81871036 0x20642348518812b) (w 0x148419c811908ca 0x20a42b8882715e2 0x206c2828825012a 0x4642328819030e))))) (q (q (q (q (w 0x4662908338812b 0x206c3868b0b0a11 0x20444138e9308ce 0x1f442328819012a) (w 0x205c065881d010a 0xc92042c821078a 0x2bc41a385310c9a 0x14c45ab40958162)) (q (w 0x4c2065c5211002 0x32c0b481950efe 0x1c340c3c8b1021e 0x3c63141bd8162) (w 0x1f429880150026 0x14840de86b30ae2 0x2540c341bd8a0a 0xb6c0588521037a))) (q (q (w 0x1b44db40958e1a 0x14b44db4187898e 0x6fe6dd8896837b 0x29341298dbb1625) (w 0x61c02f81170a6a 0x13d204ac095037a 0x1b6c34d86a50b16 0x7a6290892e830f)) (q (w 0x7f431483830749 0x44208807b0bee 0x1b6424b82a507ba 0x123c1f58d290e1a) (w 0x7f6058850503d2 0x105a129ccdd1391 0x94c03d84110b5a 0x7f400884c10516)))) (q (q (q (w 0x13f424b8335054a 0x14c40f483eb091e 0x25436e870d05b6 0x6fc0d6407b8a0a) (w 0xfac40081870622 0x14d428280b10e1a 0x14c40f4407b80f6 0x1ee04a86dd00f6)) (q (w 0x1ec04a8993136d 0xa14042407b8a5a 0x61e0248146812b 0x1b6a0dfc0491a99) (w 0x13cc17741fd967e 0xa164b3808484a7 0x295a0dac1b50109 0x17cc04242a58056))) (q (q (w 0xdc64d880848673 0xdfe2f584a70465 0x1c5a0efc1df0109 0x202a1c1c1090226) (w 0xe0c51f8ddf0086 0xe6e733873b0e8a 0x23021e2cec711ed 0x213a1f7c8b100da)) (q (w 0x100e428884d0192 0xe6a203c3f112f9 0x5b43ef439b8552 0x102e6ea808482db) (w 0x222a0b6c53502d9 0x9bc34386070c96 0x16343ef8495072a 0x18640de88670a6a)))))) (q (q (q (q (q (w 0x14b445083110e12 0x5b60de886702da 0x2a942c683370109 0x2120b6c70902da) (w 0x17dc04243378bda 0x114e0db8084885f 0x21222ac92d100d 0x6c404242098412)) (q (w 0x7860f0808488bb 0x11960d6845116dd 0xb4a0dcc1b90109 0x7fc04244778d56) (w 0x76e0ed808483ff 0xb4a247c9390109 0x117448144978d4e 0x13ce2aa88a28997))) (q (q (w 0x1fa27ec9950109 0x81404245098bc2 0x14664cb8084840b 0x15dc5e086a31509) (w 0x3d607a82d68a37 0x17441ef81cb1af5 0x15e22a0c1170b9e 0xd3c5a082e307be)) (q (w 0x190408b85410582 0x255422542e38d62 0xbec5e545418de6 0xb2c34a843485f7) (w 0xd922a1ceb3042a 0x44c39443658a6e 0x154609881370212 0x33322aac2970485)))) (q (q (q (w 0x92401945798c42 0xe54020838f0fd6 0x37418d81370262 0x70c69782228aff) (w 0x1ffc30f86490b36 0x222c0eb82528387 0xad446a818f0056 0x359443a41b7836e)) (q (w 0x5ec39b42538fda 0xad44ad80848b17 0x7760ee80848b1f 0x2c3a2d6c45d10f5) (w 0x263c2cd86af018a 0xad4169818f135a 0x27dc43d81b11362 0x1aec0b982d301a2))) (q (q (w 0x27e45b140c5856a 0x1aec0b981b7139a 0x314445889b0622 0x7dc4bc40c58d76) (w 0x17c1f741b782e6 0x33bc46045af85d6 0x31418889cd0b5e 0x12141e38d748b5f)) (q (w 0x177c18a831d1342 0x257c45587df1142 0x26b40db80b901de 0x63c0b981270f56) (w 0x21ec0d382b505a6 0x67c2d789b1019a 0x3be062887d05b6 0x54429a841b15cd))))) (q (q (q (q (w 0x3bc15a82d31d8e 0x22aa077c0c50b5e 0x1c244d686db1c62 0x3b1c0988151020a) (w 0x5cc07782230d8e 0x34443d81b1034e 0x26c406682b505a6 0x274a077c0c50b5e)) (q (w 0x5cc07788c113ee 0xb4c068887b0362 0x36fc06285af056a 0xad42d782d301a2) (w 0x1eb2062c08502e6 0x26fc6598bf103ca 0x1ac42cc84f11562 0x176c47d8b07101e))) (q (q (w 0x23ec583880f09ae 0x255c317823081df 0x16142a4854f0df6 0x49e2c4847b0902) (w 0x6c6427805f18c9 0x6de2ba85770649 0x134c4ab8b291895 0x49a18ec17b0632)) (q (w 0xd4c1ae87d9070e 0x5ec35986c310ae 0x19fc42880ef10b6 0x2bec1ac834f0362) (w 0xd4c5958956878f 0x16241c7847b0902 0x135e13c827302f6 0x13c629e85291b9d)))) (q (q (q (w 0x1eb214cc53b0531 0x2122d7c03700f6 0x17c3ce42038406 0xf2c65687ac8b97) (w 0x345c4a382230386 0x1acc63480ab1476 0x240c0c0805f0f56 0x1b0c29d8579002e)) (q (w 0x1c2c21683bd077e 0x1e742d7881503ce 0x16bc6858814802f 0x5e3ce80170f4a) (w 0x1fcc0828a3109ed 0x6341dd8a5701a2 0x5c3cd852d102a 0x1eac3ce83b90a76))) (q (q (w 0x172c3d585030b96 0x70e0ba8982802f 0xee449b87970f1e 0x79c3cc80e5077e) (w 0x13de40a879d002e 0x5c3e781e704da 0x1e7421684270866 0x25f427b426d95fe)) (q (w 0x9b43d283bb077a 0x10b421384330f9e 0x79a136c0170f3a 0x13a43b640c5818a) (w 0x1406251850089ef 0x3a1a2bcc70113b5 0x13a408545af8bba 0x172e359882c8217))))))) (q (q (q (q (q (q (w 0x101221bc6b1086d 0xde40e244058a0a 0x2ae1bc80aa838b 0x28021bcc0571075) (w 0xad439e45eb8d86 0x2ee38180ba8bdb 0x332a2f8cc970d41 0x1bfc4a545f38162)) (q (w 0x92e12583548bef 0x3f21aac6fd0d05 0x1bfc09740fd8db2 0x38e0718980825f) (w 0x26a22fcc5951081 0xa3c042461b856a 0xa461488084851f 0x212149c2930109))) (q (q (w 0xa6c04241b38366 0xa7614e80848537 0x2122f4c5e90109 0x17bc04245f58bea) (w 0xa7e14f80848bdf 0x2120f7c1ef0109 0x1e404242898512 0x1ce039808480f3)) (q (w 0x212038c0710109 0x76404241d783ae 0x6ee0dd808483b3 0x21203bc0770109) (w 0x81c04242018402 0x81e06f8466810b 0x1e6a233c1091491 0x3dc15380ab187a)))) (q (q (q (w 0x1b0c37e83cb0d5e 0xefc4de87a50d66 0x1f3c1de826d03ce 0x109c00b842d0866) (w 0x118c67740ab8f3a 0xd6c08781731bea 0xe4c231838e81ef 0x1e6c07b87a48797)) (q (w 0x2ac40a807b025e 0x9b40f383af0f1e 0x109c21684330f9e 0x1e72055c0170f3a) (w 0x9b405587ad018a 0x23f460281c0818b 0x1eb4062879b0e16 0x5c3ce81e70156))) (q (q (w 0xee41df893704da 0x103a00bc79d03ce 0x16ca055c5050a02 0xa7404240c58372) (w 0x7060ef85d4825f 0x702136c2511d01 0xeec2e741c18d72 0x1e941df81e70c82)) (q (w 0xee60eb8a74875f 0x1ac40f38337075d 0x64c56d43af8f4a 0x2362041c083053e) (w 0x741654193945a 0x2fea1ddc0e10266 0x201458481df07ea 0x88c15d82f2877f))))) (q (q (q (q (w 0x1c404282890526 0x15c11d86bb0246 0x48c02c4427877e 0x21455d829d10ea) (w 0x1c435588f703be 0x77c1fa85d5152a 0x109c1df80af0d72 0xb7400b405983ba)) (q (w 0x48a1dfc02d0247 0x15c11d842780ee 0x12840418218885b 0x1fb4466829f094e) (w 0x624504818d0f96 0x1c5a041c1690d76 0x27bc755873b1a32 0x4dc09880e30082))) (q (q (w 0x4bc43a88990106 0x6e4102408381ca 0x22bc11d842d0106 0x1b3a041c59d00ae) (w 0x10a452584bd03d6 0x6ec0da89ab002e 0x174411d890107a6 0x1ae45fd859910c6)) (q (w 0x23da041c083100a 0x21d469a897b05d6 0x5c0e482bd00ea 0x15fc5e287ec83d7) (w 0x25344758899031a 0x233210cc8750032 0xf54097821919f6 0x2332016c02d08a6)))) (q (q (q (w 0xe2c1bf823301e2 0x30c09a40f18c82 0x23340328079020a 0xc1c01d812f05e6) (w 0xaf445f86b901e2 0xb400b81eb0526 0x23642f180af1612 0x804016c8bf0106)) (q (w 0x31c376830e8187 0xc1c4bd89e505ee 0x9bc45f86b90312 0xa7c3e5829d10ea) (w 0xa4c14482230576 0x1e7403b8204818f 0x2c2401680c3018e 0x2e0a016c083015e))) (q (q (w 0x140c5dd841500ee 0x2bc01683f108ea 0x128c365402d8106 0x30c76388cc8187) (w 0x190447b812f10ea 0x4da063c23b038e 0x109c06340f18b16 0x2c24057802d0476)) (q (w 0x48c11d402d8106 0x25ec0d982048107 0x1aac1e282ef00ee 0x8ec35d83f10baa) (w 0x34d40d98e38818f 0x31c2734123840a 0x20c03b812310ea 0x1aec1f885d50d56)))))) (q (q (q (q (q (w 0x10c6ef40838476 0x6344c140c795ba 0x86634784cc83d7 0x77c0ff42338da2) (w 0x69c6ef88e300ca 0xbec50a81570c62 0x8cc10a82ab1592 0x38e411288eb01ca)) (q (w 0x2774479837711ee 0xe8c0ba87ed119a 0x21d40b483110536 0x1fb40ba88cd0aca) (w 0x2b439382d882af 0x55c01482b508ba 0x21c0ba88cd13ba 0xc4414d83a31c72))) (q (q (w 0x2b643a81690fda 0x2b605681710f95 0x37418d83ff0afd 0xb602c802c82af) (w 0x5fc0ab405983be 0xc1e44c88eb0467 0xc3e6dc8d190e45 0xa2614982890445)) (q (w 0x2ca1bfc1df1539 0x22aa028c0b700a2 0x138a059c4df13a2 0xbb4179834f0d56) (w 0x1ae40ef81fb020a 0x7ee0d8885c816f 0x6ba1d1c8ab11c5 0x4146ab43c58046)))) (q (q (q (w 0xe5c60b801687ab 0x179c2cc84eb08d2 0xe5e1f886b71006 0x12e022804b0265) (w 0x126c24885171b4d 0x1ff445143ff881e 0x1052207c0d101ca 0x190c415441580e2)) (q (w 0x12e418d88cd18aa 0xfd40f08102884f 0x10a614f820887eb 0x17a42cc81bb1485) (w 0x10b44ea8940885b 0x178476e88c50ffa 0x1392219c65d0972 0x1c62231c5ef07e2))) (q (q (w 0x170c2e28633008a 0x22c0e5812d0032 0xab44b28a9d020a 0x231416482a70d2a) (w 0x21441bb816b08c6 0x3742138433112e 0x197426f87e11102 0x7c61bb81f0825b)) (q (w 0x109e1b68e7f16c9 0xacc2a481cb16e1 0x48a159c6310702 0x2540e482230576) (w 0x77c0428205051e 0xa7c2c541238bde 0x25ac5e1821e8703 0xbe01782a4843f))))) (q (q (q (q (w 0xa961048e9d0409 0xaec17681d70445 0x82215dc9a912f6 0x137c0e642ed8526) (w 0x77c19b80848867 0x9c012895288d3 0x9e5c082c6804b 0x2fea250c6b50e95)) (q (w 0x80225ec1df0bd2 0x10a2271c2ef04b6 0x15c465407380e6 0x10a646287c90bc2) (w 0x106620c84ed0825 0x14a434b878d0999 0x31fc1a7885116ca 0x54436185751676))) (q (q (w 0x13947488da689cb 0x13966ed8151086e 0x214411e83a105a1 0x2c8c133834f1206) (w 0x15e423281ad1b4e 0x1fda1d0c1510d66 0x3746ab82c9020a 0x3a44188833b0fc2)) (q (w 0xddc0d08b7d04ca 0x5442e583a10d66 0x139e3598c688743 0x13b61bb829d0749) (w 0x3a4444584490d89 0x369a28bc6c30c3e 0x1f43f085290a7a 0x20aa2b2c8cd02a2)))) (q (q (q (w 0x181c2b2457f80fa 0x23340a8857f1146 0x1924378456590d2 0x1acc28b888b169e) (w 0x13422bfc4e700fa 0x162e19c85b70782 0x21941a280e90472 0x18642ba85251676)) (q (w 0x139c03e8e210fae 0x211a11ccd170afe 0x7bc14489530942 0x162c34581a7036a) (w 0x112443280e90672 0x186411c8b4f0a6e 0x139c03e8e210fae 0x147211ccd170afe))) (q (q (w 0x287c06f89f70b0e 0x1bc4292862f10ca 0xbda1a2ce210fae 0x33c42383091502) (w 0x35e40808a0b13ee 0xa2414f862f057e 0x1304359868b0d02 0x3a443585950bbe)) (q (w 0x112421788650fae 0x2d3c29b861f0a2e 0x1acc2ef8595068a 0x1f4710823910d6) (w 0x1bc46d58b4e819f 0x21b43208101866e 0x33e00b807d019e 0xafe06784e71d21)))))))) (q (q (q (q (q (q (q (w 0xc264b684010a39 0x23c2aa819b074d 0x14a4217868b094e 0x54c1b982970c42) (w 0xafc00a85751676 0x1f400b80cf09ce 0x10bc03b8418811f 0xafe50d8864852f)) (q (w 0x3c5ce83d1052d 0x80a1a2c07d0aea 0x10bc0a9829d0366 0x69c152437380ee) (w 0xdcc435886d023e 0x256421780770092 0x8e41a28b3b069e 0x4147578932854b))) (q (q (w 0xd160ba80e50262 0x39c41a2852510c9 0x31fc617862f10da 0xb6c36185750de2) (w 0xdce18884a8868b 0x2340d982930486 0x1f5c074861f064e 0x23629b88650a7a)) (q (w 0x2e2c394847d0b05 0x329409b810d020e 0x3a40b7808d0a92 0x218443588650fae) (w 0x3c29e85370032 0x36a2046c07d068a 0x4c320861f066e 0x6ce03e86410de2)))) (q (q (q (w 0x14721a2ccd91099 0xaa416f810512c6 0xf465c68b8a874f 0x5bc2ca89f10356) (w 0x215471287d50803 0x441d3819f1b26 0x31fc0d9803d0016 0x2cec49a834f0d86)) (q (w 0x282a1d3c5750a52 0x30bc75b87e302de 0x1b0c63f8345074e 0x14a459d8935069e) (w 0x10021a2c5750a4a 0xf471087d701d2 0x6cc4368e7110de 0xf603e823910d6))) (q (q (w 0x54c029861d1d91 0x258c00985750a3a 0x19bc33680110016 0x10bc32083f48017) (w 0x112c55c8dc68023 0xa7432083370de2 0x117410040e98476 0x21745c18ad88367)) (q (w 0x113c0ba8a0b052e 0x389c24d81530d16 0x217214bc6b3053a 0x15d43648c7f1436) (w 0xa5a1d3c4c70476 0xe9c6e3844b0c92 0x2ae4263823b01ca 0x15c0574297853a))))) (q (q (q (q (w 0xe9426582d8874f 0xcdc0ed8e6a87eb 0x4c00a80168803 0x14c4290800f801e) (w 0x5601b88548027 0x219403d80371099 0x11266a18ce28833 0x126e19c81b901fa)) (q (w 0xce430e82930d15 0x37ec4f082588527 0x125400742598c82 0xcdc14e84ad0896) (w 0x7fa273c6410616 0x147c280405580aa 0x3a283c5070b22 0x14ac28385730ada))) (q (q (w 0xfc4353850e8a0f 0xddc5318a710dee 0x802287c6b30ae2 0x52c11e800b03da) (w 0x3244288857102a6 0xa7434486491572 0x90a005c42f0946 0x21e0da80870522)) (q (w 0x52e31381b50b61 0x7b611b823d0411 0x227a11ec45305a9 0x2192121c6510e46) (w 0xcfc2d642918ff2 0x14466628864867f 0x225419f837103f9 0x213403f884e83fb)))) (q (q (q (w 0x7f636181fc8a3f 0xf2a2aacd310845 0xb6c3ec8359021e 0x33841ac8d3c8ae7) (w 0x15fe0c682db0fb2 0x160e37e83390b45 0x39a2c3c517001d 0x15cc426458b8442)) (q (w 0xb8627082e08b23 0x282a183c3070fd9 0x5cc2b944e182e6 0x22404983248b47) (w 0xa12028c051016a 0x15ba044c58f0e4e 0x1bfc277867f0daa 0x2d647585a28127))) (q (q (w 0x2cb22b7c8dd0b45 0x16b635a86c30222 0x97a2e7c28f1bf9 0x1c0436182670676) (w 0xe84192433b86ee 0xe86466870104ce 0xeb22eac10513d9 0x1c1c0ca83330b9e)) (q (w 0x173e20c88ae875b 0x3a2f3c4e90101 0x1f430ec5290a7a 0x188623d8c4a8c3f) (w 0xd4c18e85550729 0x18843c2889f06ba 0xc765958c9b16ba 0x1c8c3948c310eb1)))))) (q (q (q (q (q (w 0x4dc110810d01c6 0x18fe0f1890f167a 0x5cc64d831d0abe 0x194a2afc4df033e) (w 0x2d7409b878901c6 0xa440ba8b2b0c42 0x21cc148c0e51936 0x157e26f819f0abe)) (q (w 0x104328860b0e51 0x4c41108b3d01c6 0x264464d8173026e 0x67c2af88691196) (w 0x30c43aa455f89be 0x2cf408686530e52 0x18fa321c0e30c17 0x326c26f819f01ca))) (q (q (w 0x234067463f82e6 0x21d45d38239007a 0x18fc423865d0dba 0x157c2b284df033e) (w 0x78c64d8642807b 0x4dc09880e50442 0x5cc067c0e5011b 0x16545db83d08473)) (q (w 0x23821e8c2a91d56 0x8843aa83d11c82 0x17f463388e687a3 0xe0c592873b07a2) (w 0x15340f181310aa2 0xb6c3ec818d01ca 0x17fc61f88dc87a3 0x16841c98dcd0842)))) (q (q (q (w 0x1c8c755826f0f06 0x42439d82090e4a 0xe0c0d380650082 0x280c09b81310442) (w 0x10bc0c680e50a9a 0x1f6415484df07a2 0x23746e643d185b6 0x3aac13785df0726)) (q (w 0x19439d87230412 0xe0c0d381130212 0x280c4878221026e 0x176c0c680e50a9a) (w 0xb6c3ec82a907a2 0x15346f685508707 0xf4607282db0fb2 0xafa2a8c1cb03fd))) (q (q (w 0x95c09842bf8706 0x2a4a12bc2db0fb2 0x7d201ec03d057e 0x13bc29a828b134a) (w 0x335431f41f58d66 0xe0e03e8012857f 0x21d20fac1f510e9 0xf415f81f50706)) (q (w 0x74086806a807b 0x7d609b82cd0262 0x6bc6b48045004d 0x1c8c3298485026a) (w 0x1d240fa80d501c2 0x2ec43ac872d0e7e 0x286413c824906a6 0x22b42f08cbd0546))))) (q (q (q (q (w 0x22a40c68879114e 0x1163ed8d48804f 0x1d243be801d07ce 0x7d60868bb10ca2) (w 0x741f387490089 0x9cc39487810eaa 0x7d466f8ea9113e 0x4dc0988107021a)) (q (w 0x63431083130632 0x153c09c40458bc2 0x4d401f816702c6 0x227c39c8723021a) (w 0xe1c1ae812682cf 0x59c0c685e1069e 0xc4c02280d501c2 0x1acc26f86c3004e))) (q (q (w 0x21e44538157115a 0x228c45788a9031a 0x10aa013c03d10ca 0xa8c44b835104f2) (w 0x153472082a9197a 0x35412b4045831a 0xc641898c450eaa 0xaa4720854d008a)) (q (w 0x22a4456818d004e 0x228c453886510f2 0x187c3ee4027807a 0x22a40c68157115e) (w 0x228c013886510f2 0x24c4574027807a 0xf443280270a0a 0xc6c52688ae808b)))) (q (q (q (w 0x9c01e8865008a 0x1141c188ae808b 0xc72013c03d004e 0xb84311403d82f6) (w 0xd4406c8c9b1b9a 0x22e401e4045997a 0x22cc45e807f0127 0x17841d140d980fe)) (q (w 0x36606c81278f6a 0x134c3c087a70915 0x165461a8b8d1ba2 0x55c61a811a82af) (w 0x8ec0208583116a 0x634072890f026e 0x1fc45988b71172 0x36432e8c9b0dba))) (q (q (w 0x8ec1a18d168237 0x55e45a87df109e 0x26bc11388b90089 0xe542748157112e) (w 0x1160bd860713d2 0x13a411d8d171169 0xe8c2ef80450622 0x9c06c811b039a)) (q (w 0x32445c8238808b 0x8ea022c027008a 0x9c02280d98812 0x21e3138086808b) (w 0x228208dc84b1099 0x55e43288a31cda 0x2ec20b3c027008a 0x30c46e8838f04ee))))))) (q (w 0x354394871d0e46 0x4446e08d910036 0x22a42d683e302e6 0x21320bdc6ff10f2) (w 0x22a40bd81f58b46 0x219445088a7115e 0x59e0b38027008a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,141574580498314734954767695205386514776083),(4,207993875794555023565875363844),(5,633902378027459205014130008246),(7,14631420108),(8,140203907670151),(9,16980385998),(10,9335088452919339302966),(11,9798992004),(13,2147663877),(18,37936842579973),(19,9408875423717895176245),(20,138552827977780),(22,1135034661728469097),(23,972895731307323525),(25,2150098844208105591415719610859524),(26,1144053406526529648),(27,139103321989303),(28,1085490669525672092),(29,123708011634800),(30,4169441595550878670901),(34,9408875422067284680757),(36,34088551882759),(37,4764893191),(40,4868318109604165922084120947654791),(42,7010587003509603074183),(43,16175112405),(44,1135034664949833833),(45,1031430429486719028),(46,70126220915314025257164935),(47,16980287575),(48,123155772473377),(49,16107708528),(54,16979255381),(56,1122439),(57,1085495064552153221),(58,106115153920052),(59,1122437),(60,1187977),(61,139103321989175),(62,1148557009375387855),(63,6980034645),(64,1148535560240545856),(65,76170886965419913675849862),(66,127555161342088),(67,9335083928977405091985),(68,8855468597905034813492),(69,1080982120351064196),(70,3911092585332436369428),(71,42540468506036745033023825602683871296),(72,9445579739236729102369),(73,64681700750439767765164085),(74,12953460911),(75,1013427578130890780),(76,959372835784204340),(77,62871743399174749788635270),(78,8302016735550037934284),(82,44531429889935437517165440723790659588),(83,7896165835827206135861),(84,1135030266031120540),(85,8560302679978587766980),(86,9297983207069888815132),(87,138553902006377),(88,15101255893),(89,139095066730549),(90,16911966263),(91,1040432127760121943),(93,9408924968811555643564),(94,1085494519159070935),(95,1135024214086041652),(97,8892375605650248097928),(98,1044961022799544372),(99,3800484189479333322759),(100,15100207189),(101,77380624540860126845993086),(102,139103523487844),(103,477428294107963424),(107,609131789255338256202973634643),(108,117661972824128),(113,46732801024005),(115,17614360195764928077450771906454282244),(116,77380661429853471804915905),(117,55531041890309),(118,468430992672219143),(119,9408979020251206066230),(120,1008885485730430984),(121,117107988783156),(122,6936777502618954014772),(123,572015431222042679),(124,117108525670452),(125,117107988668468),(126,76473450466218299956371508),(128,42540468506036745549604761795777003584),(129,1071984270166769830),(133,85768819892252),(138,450407795855368221),(140,1139534414608212033),(141,7822239190219424800821),(143,3800484172986658881542),(145,8523422688884007436341),(147,1080990368768270421),(150,347125237024772063365157971596676011130933),(151,1085495066498482312),(157,9298267022367435382940),(158,4685981958661636341798),(159,1013427576855461974),(160,1826913),(162,139103322169543),(163,32040297616812779986280454),(164,62128916766737),(165,1139538264443338925),(166,574474001664461021613124935812),(168,139103255052384),(169,9408924967162288283820),(171,1008923978503815252),(174,132506655170765),(176,6375858196),(179,9408875422067284836405),(182,9335137994716412035158),(187,105007722922001),(188,62128917241873),(193,279807395833728110513388732462),(194,972891332120027271),(195,2150187976495581556580910224474151),(199,103366039478324),(201,1135032457805750310),(203,14362787863),(207,7181353014),(208,1148557009173881015),(209,5192923331761425220952177470046368),(210,9408884439714383716527),(214,139101174472756),(215,1315106069726666756),(216,139102583701558),(217,1044931882184392756),(218,15369347237),(219,1148549861341847756),(220,15369281588),(221,15369281669),(222,1139534415145738326),(223,2068969206398035638029838209662980),(224,1044962122311188663),(225,477437092348731412),(226,1148550409084174511),(227,1085498367583903910),(228,1026915284114505781),(230,15034138720),(232,1324087980348203014),(233,1324114369164197927),(234,459414994439020564),(235,12282355879),(236,11745419399),(237,15503581351),(238,12282290311),(239,15503646887),(240,15503515783),(241,46733606740021),(242,9076816011044274528403),(243,131951194325124),(244,76776124611458377111404737),(245,3911164660520808095764),(246,130307698565256),(247,11879637157),(248,77077876405968025511034932),(249,1080964527896445060),(250,954863183674900545),(251,105007723020320),(252,9224480046622016954420),(253,14362787894),(254,9445881522748598444084),(255,96768164659336),(256,127555161342116),(257,1044931881714614408),(258,127554490237064),(259,477437092348731421),(260,127555161325704),(265,103363288014900),(266,32038895677780574146494492),(267,9408924967160811806772),(268,8255086612),(269,122106193763037305243082784),(270,8302003219251584196660),(271,534855082268683806469490794558),(272,292763115857379348),(273,12483674284),(280,4169459613796068098093),(281,477417848747499549),(285,16913187028),(286,97866468073524),(287,963886877013344311),(288,8781695141207990845655),(289,153825243458008317686769212919120090152964),(293,572014334193311791),(295,4685941425712012869679),(296,61026586763311),(297,1135012669682794516),(298,1031442526463115316),(299,1787959292192882708),(300,633902378396466153429483135184),(301,12819341489),(302,262470492037476332792856158212),(303,42540468498610616544949466179386720444),(305,1139528367697264668),(307,1148557007093506231),(309,4685950429613403856925),(310,3837386691972967079983),(312,436884902143975441),(317,15089819494550314680328),(320,1148550411231813822),(322,125906363514932),(323,1148557006153900205),(324,16174760113),(325,1108009217821393103),(326,8892375601251597467781),(327,12953460909),(328,524944609265784334308493230133),(329,1153054011127627949),(330,1148557006153900192),(331,5192928284126082183777083825233973),(332,139102046625876),(333,12953460881),(334,16174817457),(335,16174686353),(336,279808000370424893023302664236),(337,53330676514864),(338,2854842515467903116279153663451251319167705141),(343,131955691208861),(345,534855083486272505822936105063),(346,12282388532),(347,12550823988),(348,12013690932),(349,140200014872726),(352,1148548762098712766),(353,31435797993673398306627605),(359,1044958823038181559),(360,103366039732276),(361,103366039601204),(362,97867541938228),(363,846774597487591476),(364,103365100077108),(366,118209782268051),(369,77077913376038259933241399),(370,1787965338097352708),(371,32039153918684608174850087),(373,8523538497),(374,1085495065156288648),(378,8523620411),(381,69826370838587),(384,8892375605649576943782),(385,138551351042135),(386,959372834509135924),(387,138548934615093),(388,1148538315932835990),(389,1148550411634614491),(390,9076798002144061571207),(391,1824004582758465540),(401,32038784983802034472189980),(402,131956026753228),(403,9445881516150320717996),(404,4706091023448653364388929567383605),(405,103915527053364),(406,1080990367291875392),(407,1135007165212557332),(408,106115557072948),(409,106115556941876),(410,12215050373),(411,16175145191),(412,16175145189),(413,631425893670513640126312538269),(414,1031424931592904756),(415,139100503253044),(416,139100905775156),(418,2854842515467903111328603649880167193317654592),(419,631425893449107672498221777078),(420,9408969986661927780404),(421,6936444201607079952436),(422,67625669918740),(426,631425893670518148126872502461),(431,117572721907934708323794988),(434,139102651064519),(436,252559717614778690169397649412),(440,125906699345972),(441,103909553512468),(444,1148557009375502388),(447,1148544911525994674),(448,1085490667377401889),(453,1148550411634614448),(454,131956832239721),(456,4169432590548365320228),(459,76775645023141755679858834),(461,30831298131830041766961156),(462,3837377684773577949189),(463,1139528367763800092),(464,631421964071232018031681396832),(465,15436791910),(467,1135039612685295721),(468,314470925970268385673990357028),(470,1148541612990898228),(471,1040411787265081470),(472,17614360279954523262357821238347841568),(473,8560302679978654875781),(474,35738289020960),(475,224307217989731),(476,869298644213620893),(477,29140413759493),(478,116008275722372),(479,7932924201697455186054),(482,1315106069726666773),(483,9335133465267522756669),(484,1459212463857246212),(485,32038969482773467121319958),(488,4169401056555149205536),(490,10133872669),(491,127008962281605),(492,35738087759892),(493,1946337288),(494,1026937276964839556),(498,1468229559387799623),(499,1468220762757849094),(500,10804690952),(503,1144053407936053374),(506,77380661164111953040408628),(507,9408884439713444389047),(508,8560329705974398378119),(509,270246217769164845),(510,8523409194579947683904),(511,596757224898236707492838539360),(512,1108018014988288175),(513,963886880704430134),(514,1153061707440644256),(515,1148544913673740498),(516,1139528367697559616),(517,130857387729079),(519,8449617710279448502293),(522,1044953874094915719),(524,1139534415010627648),(525,139102583955552),(529,15053020595190753755202),(531,8523726903),(532,1035951073892573280),(534,127008962683013),(535,1974505),(536,47832446869511),(537,15033172055),(538,468429893160902701),(539,9445881522747994726607),(542,4169459613797410512944),(543,29319956371862665262481428),(545,53332152950839),(547,103366038814741),(548,77380587593332633128894628),(549,9445818464106941358256),(553,11074052148),(554,77078356160944772532568116),(555,1139543212245393460),(557,508966138500735024),(558,11611185204),(559,1144040764491153513),(560,4685981958661636489263),(561,8523368657785120546952),(562,1148557006959288372),(563,30240126795795),(564,1085494516071661704),(565,139104328728733),(566,6936777502614121644084),(567,21103725760616665366321801553984733228),(568,3911092594130207113236),(569,131948576833584),(570,1040449725718372535),(571,124807187431476),(575,1085494519158644788),(583,129757741859012),(587,138001326964788),(588,3691421725),(589,77380587593330982452322356),(592,1148520721599004838),(594,139104328786126),(596,46733271146516),(598,77077913376038258994585776),(599,3911146639523953696797),(601,5192928284428276736205193574097084),(603,15052948535398095282194),(605,633902378027427680366695669964),(606,127008962560183),(609,77077876410483721310404806),(610,127008694296791),(613,1148524020670701620),(617,15089914069593136472110),(618,4169450606597887270960),(619,34156065550742352711614513),(621,16107044928),(622,1148557008704381012),(624,4362526740),(625,74357498046830842310082724),(626,633902378470208089327449931861),(627,9445881516150925041857),(628,712789),(629,9372026984762030350542),(630,9445881516148374601911),(632,1139523967637495862),(633,1008922871139590228),(635,876631),(636,3691151368),(637,1139516820543406132),(638,1107991623890296884),(640,15101280465),(643,1153061707440627872),(644,62129319895125),(645,860240859504279581),(646,468430991934283783),(647,633902377990565716866308251831),(648,963886881375584320),(651,77380661434359820882386996),(652,132504104517768),(653,77077913376038259464462529),(654,1148538315932745878),(655,963886880704495670),(672,42540468498610616581878997418280230944),(673,17614380564832148089224198570364862484),(675,53332622712861),(677,968374536339898420),(678,30240126795781),(680,96768030212135),(682,2292174755704676234238833057022001),(686,59380540940356),(689,963856087936049173),(690,9408924968260255612981),(691,139103322095700),(693,8523409190180356620342),(695,126450682830903),(697,58278478798880),(700,1148557009039663156),(701,8449455543861774262324),(703,508965038519230519),(704,103912372183072),(707,633902378470275652669387948084),(709,9683596925540302181300654338264924093753283739652),(710,1139534415145844822),(711,118209782014004),(712,7822239200664785264672),(715,1040437629076996246),(717,15436906723),(720,55531981676597),(721,7114072119),(727,508963389520404559),(730,42540468503563585849316579985032118428),(733,8523276338),(739,468430990793498671),(740,117108995416116),(741,9445881515601102069975),(742,69826370871355),(743,123709285892160),(745,9445881510650816422063),(746,10134134813),(747,1080989267780247616),(748,83017289097269),(755,1148535560240537664),(756,15638257893),(757,9408979014206577369281),(758,9076667379610039926836),(759,1908967),(760,9445872500154973216928),(761,76473450466227646342152368),(762,1908965),(763,9408979020804251197601),(764,56631627087879),(765,468429893160804397),(770,139649050722388),(772,77078356138428423997939765),(773,17613995112394178078220901603489161220),(777,4132561619849797025836),(778,4132561606655657517102),(779,4021840609816753848364),(781,1148518521837371444),(782,16980230301),(784,62128917176352),(788,1080994217999302828),(789,1135039063399170220),(790,1130522268021588116),(802,4169459613798752862253),(807,1787965339506810884),(809,218257487486980),(810,1144046262788341934),(811,1080995317645164718),(812,1144046262788145326),(816,1044962122311065735),(826,9335160511064878801074),(869,8560329705424642769032),(872,69827176570927),(873,1040449723704950919),(885,9076662876008936013876),(887,77077581330132535361192086),(888,1153061708313092311),(891,1153061708313116862),(905,1764777630602932318445909328314372),(909,1769950938648330244),(910,1787965337157812228),(911,5172623587974540044265836049186988),(912,1751958533056086060),(913,1823994134176776196),(914,1842008532686258180),(915,1080950232232017972),(916,2435051291319650533380),(917,77077544414123640489361580),(919,3318025),(920,3350793),(922,3318029),(924,3318043),(926,9076667379610442629286),(927,3252517),(928,628947897750361596845895303334),(935,126450683084828),(936,1769972931565568044),(937,1013427578131185728),(938,1783483730447679532),(939,14352044320389790793794),(940,1819512527466643500),(941,1842030525603495980),(945,3350833),(946,9372026980363983839438),(947,14794766178158820032578),(948,6510215233),(951,2679109),(953,77380661434346623454306356),(954,3318085),(956,15302434965),(958,3252551),(960,3318087),(962,14942340130748496445506),(963,14757800630218742456338),(964,14610298737421724516418),(965,3318097),(966,1008892084881104917),(976,32946918338680239438708780),(977,6752080350259691896919),(984,4685981958108189401125),(986,131955757547605),(996,1035953273654026336),(1001,292768064666263573),(1004,1491011),(1005,54429382639636),(1011,76472860089345345302741077),(1013,35737685041181),(1018,62128917061649),(1021,9335137996365679403184),(1022,125908511531156),(1023,1148557009375518910),(1024,1153045214095073440),(1025,130857387729111),(1026,138554573111401),(1027,77078356133923174768345140),(1028,1148557008569901247),(1030,4362240008),(1041,1139514613868953628),(1047,9076811514592278274183),(1048,77380661434359820077097153),(1049,1153054011127603376),(1050,262462633392364954807754260502),(1051,9445818460806795747517),(1054,9408852906269715112083),(1057,1035927981531652233),(1058,2292184664061653044444680373518352),(1061,47833118335029),(1068,1107989974219931700),(1073,127008962699430),(1080,131948576833616),(1085,103366375276596),(1089,1139511321575858228),(1090,1062977070777794597),(1091,572024230267854903),(1093,139100905914420),(1094,1139528366354497600),(1097,1157564208629399648),(1099,32989040254996),(1101,1107986125392363572),(1109,139103657705574),(1117,1008923974744916054),(1128,124807187562548),(1135,6752310062980900307046),(1140,454899300049461268),(1149,1080990366620786742),(1151,1139516820879081524),(1152,127008962683044),(1153,140200686117036),(1155,8560316189677757006022),(1157,46733271162933),(1159,46732801212438),(1160,30225580658762184805916678),(1161,1071984270166614182),(1162,47832447057940),(1163,1148550409083945012),(1164,144296838723718670210980275740364159229956),(1165,4685981960860659458085),(1166,8523595831),(1167,51682885394454),(1168,34088551882774),(1169,47832917008437),(1170,138553566339100),(1171,106115557081140),(1173,959364588843016244),(1174,9408979023553701093428),(1177,495453140528439366),(1181,56631627399206),(1182,8338793068526037368886),(1183,4058752127208774164559),(1184,1040450275608510614),(1187,1153061709319864508),(1188,572024229194113079),(1190,132506654990502),(1191,1031422181739896884),(1193,30240126828564),(1195,262470492037476332793191841836),(1198,103364630306868),(1199,117110606028852),(1200,118211795263540),(1201,118210855846020),(1206,1148538315999994006),(1208,1080987618579972151),(1210,140202162692303),(1211,959376132037197876),(1213,140200551833772),(1214,1148541614467727558),(1215,32039854985043497655132164),(1217,3911164660520807825428),(1218,1144046262788087982),(1219,72846562326919316090921136),(1220,9335092958718191763509),(1221,70126220825214540153864254),(1222,67623522172948),(1223,9335183005420361007156),(1224,1008859098793811989),(1225,8523538487),(1229,100616454529047),(1230,1044961022799683748),(1233,69825498456112),(1234,85767611654165),(1235,745559),(1236,1148518522240204950),(1239,32989040255012),(1241,38387453542906633537437732),(1243,1013427578131193942),(1245,139098758209588),(1246,8523620407),(1247,1139538264443338957),(1248,571992890495336480),(1249,9335160511064274591891),(1250,1044961022799028276),(1251,34088551882790),(1255,100065692786822),(1256,139103723774005),(1259,571992890495377446),(1260,972894630654926900),(1263,6510329921),(1267,62128917299217),(1269,14026547232),(1270,5704491030),(1271,5704671252),(1273,633901471333153050184327233708),(1275,10133700628),(1284,9076622334260735811613),(1285,3691249684),(1288,1080949679992774677),(1290,46732801359908),(1293,53332018651189),(1296,69825297104947),(1298,869299193499615293),(1301,1139534415010627612),(1302,60480052568102),(1303,3691397158),(1304,14966071328),(1306,1040437078246555702),(1307,9999482902),(1311,30240126844950),(1312,139652338819167),(1314,29139205685253),(1317,9224480046622218576019),(1318,139103321096220),(1319,35737819324454),(1320,14905446628856040898589),(1322,2292174748450641606618551853170694),(1323,972895731307806868),(1326,819740899793092629),(1329,9408852905718818807991),(1331,9076667379610442629270),(1335,972895730301067411),(1341,1139510767725756444),(1345,794711),(1347,7181320242),(1348,1153060609606516845),(1352,139654889914463),(1356,1040435979809603759),(1360,2150185501824502583400235148558340),(1362,9445872513900143747260),(1363,8523595835),(1370,9445818464106740195504),(1371,9408852906269715513494),(1372,9445881516150992003248),(1378,9445881522744773197999),(1381,495453140528439334),(1384,9408852906269715611798),(1386,572019282331623472),(1387,1107986125593821247),(1398,69823350874141),(1401,77380661402831873436532908),(1402,17282012711237326575327518455906025508),(1406,508942496181780497),(1410,1144046262049292393),(1411,1080989267109158966),(1412,138554573095017),(1413,1153045214095073300),(1416,35737819324445),(1418,1135033561142566982),(1424,382843355748802580),(1427,69825498669118),(1428,123314603042287727034376258),(1429,6510305312),(1432,2150192940044241205894887984447516),(1434,4161200147),(1436,69825498669088),(1438,5704515603),(1442,572019281593229374),(1444,1148536666665402575),(1446,572019281996062790),(1449,69822679752751),(1452,7674638256169058181253),(1454,62128917159968),(1457,9371914363979785339006),(1458,4161200178),(1459,9408965508355497582782),(1462,69825296998447),(1465,127008492937429),(1467,1108007568553975958),(1470,633902378470275652120437309614),(1473,1135025315879510148),(1474,262463238002880242658658484246),(1476,59380540940324),(1478,3837386691975785865248),(1488,8523702366),(1491,141295700803648),(1494,468430992873545735),(1495,1022376496021151780),(1496,1783483730917580844),(1497,108312969494662),(1499,3837386691972967055367),(1500,1157564208629153856),(1501,127008023158934),(1504,9408884439714182652111),(1506,117111814070405),(1507,35737349513248),(1508,58830852235332),(1509,69826370846779),(1510,9408979023553701355727),(1513,119861197504711),(1515,2150098845719558045365482201071620),(1520,972895731106373767),(1522,9408947495606255362220),(1525,262463238002875734110222065670),(1527,76473118411319672397537488),(1531,8523620432),(1534,122408425186410819356295234),(1535,6632662411320140293001569326694466),(1536,9076883579334148350118),(1542,3984965149814424215629),(1550,633902378359595187678180262094),(1554,77078319244940828349309135),(1562,3837386693622905561120),(1563,1777731),(1564,1787957642321502229),(1565,549493036985049138),(1567,98531513050719486512644174),(1568,463906499438460975),(1569,69826371133505),(1570,17614360195764928077450771906454241284),(1571,468430992672694351),(1581,1148550411634647206),(1588,9408979023553701093565),(1595,116011228913830),(1598,116559038292103),(1600,794718),(1605,9371765697908786602038),(1608,9445818463007429894320),(1613,5704802357),(1616,6510010388),(1617,29139205857302),(1618,53329870954518),(1619,53330676203540),(1621,122602056712224),(1623,391851654716334102),(1624,132506520756388),(1625,1148545463832297679),(1627,9445881521099398504670),(1630,53330676531260),(1635,1031443076219551892),(1636,8892375602351109079176),(1642,4362526773),(1643,9076770979996205965462),(1644,4161200181),(1646,8523276341),(1647,53330676531248),(1649,9335137996365948010660),(1651,1130525566757953671),(1652,35738289143837),(1655,8523358268),(1664,571992890830938160),(1666,1071984270166909094),(1667,571992890495352854),(1668,571992890495377430),(1669,1040481),(1670,454892702778163205),(1671,8523620381),(1672,572017630178107414),(1676,5704417299),(1679,98410317651988),(1681,712771),(1689,9224480048822248685746),(1690,1040435979809603750),(1693,5839044627),(1700,88859885128367218314625030),(1702,30830043577577798159613956),(1707,3557007382),(1710,32038895664264827462058000),(1717,6308945939),(1718,4169432590551519699012),(1720,47832447107091),(1722,468430992873914404),(1729,69826370822199),(1730,9408979020804318355649),(1732,69826572460049),(1733,32040039484012181592473620),(1734,3984965149811403816965),(1738,139653010940110),(1740,21441953300487),(1744,572019281996062758),(1745,1319590975911280644),(1746,32038674285319895036256262),(1749,9445872508952140120269),(1752,999917878961954963),(1756,1824004582758588422),(1757,116558701961237),(1760,5839003668),(1766,14905446628856175190060),(1768,14905446628856040955950),(1773,1148557008704118973),(1775,46732801130504),(1777,29140346839060),(1782,7584096273),(1783,1139533865322020892),(1784,69825498636320),(1785,572010484829003831),(1786,8523358256),(1798,8707908163813706997813),(1800,1148557008704381135),(1801,5838905373),(1806,1459226208289464324),(1807,1035913683048079393),(1811,9445818460806594298029),(1814,1062977070777655460),(1817,138553499181212),(1818,454899300049502253),(1820,106115691372716),(1827,124807321936022),(1836,1842018981268070406),(1838,572024230469156911),(1840,69825632911422),(1841,141303419248704),(1842,4685981960860726591535),(1844,88255274419400942188396548),(1846,6510272577),(1849,572010484829167671),(1850,1148522370865455127),(1851,7121298999746992775313),(1852,262470492295739762522475110406),(1853,572019281996062765),(1857,4169432591651031146543),(1860,2435145868011806728196),(1861,30830043577577798159638532),(1864,1153061709319610556),(1866,9445881521099398504543),(1869,1112516666678870180),(1873,42540184500304883287636205883685912752),(1877,88255274473445787856699396),(1878,572019281996005441),(1880,382841706145816605),(1882,32038895686789422668619804),(1885,9408979014206107541697),(1886,69826371108911),(1891,8523620417),(1892,574473094822490829554969542788),(1895,9408979020804653899959),(1902,1080989269927731296),(1903,9408879909723054637222),(1905,1071984270166843558),(1915,1080990364875956252),(1917,1144053407868239900)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720462 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32c414481ef0941 0xa042b6809d1066 0x1c0c149897b064e 0x22940ab811b0946) (w 0x59c2f085df115a 0x11443288a71142 0x135c1ca4027804e 0x6dc5b340458fb2)) (q (w 0x21c111826104ca 0x17d40dc82030a7a 0x3522043c0790d86 0x46e2ca85f907ce) (w 0xbe43ea808710a6 0x9bc139855514a2 0x11418883c719be 0x1e143c4874d0efa))) (q (q (w 0x2d7459586210f6e 0x67c3ec88510fea 0x1160b9865d00fe 0xbbc0c781d71115) (w 0xcfc4d4897b0116 0x1da2043c6b3056a 0x1f5452e85471b16 0x55e0c6807f033e)) (q (w 0x197401380870089 0x46c1d88588808b 0x1e143c4874d0efa 0x6345ae8b2b0c42) (w 0x67c02288cd1132 0x21c471404580fe 0x1974013804510aa 0x23cc043885a808b)))) (q (q (q (w 0x15d43b9867482cf 0xde428b859b001e 0x5ee359807d0dfa 0xcf44a78b831351) (w 0x30e40f541ef856a 0xd4c2fd8af51762 0x30d4595838f072a 0xd2a0f5c595171a)) (q (w 0xbfc34c89830992 0x7ac1888b3105fa 0x7bc46c8595186a 0x7ae0b988990286) (w 0x15640af843f0761 0x81c2a389ed0b12 0x2cac0f587ed01be 0x233444c885d02e6))) (q (q (w 0x67c013816702f6 0xbb20afc04500fe 0x194082861b08ba 0x238a0f5c1370262) (w 0x9c0af88e102f6 0x21c43a4045808a 0x5ec43a415f8cba 0x211c0af81ef90e6)) (q (w 0x1382022c027008a 0x30fc0e787831cb2 0x10842ff86010b86 0x168c16d87d900fe) (w 0x57e022856f008a 0x28ba113c8e70b45 0x1c7416b81cf054e 0x2cf400d80d10f12))))) (q (q (q (q (w 0x43c6508b2b0c42 0x208c5ae82db0fb2 0x1f644378869095e 0x21a40ba81b905b6) (w 0x32845958e78839f 0x17e45c682db0fb2 0x21bc4348b5d0473 0x73e0e7886b0b2a)) (q (w 0x73a124c3c31ad9 0x21a4436887502ea 0x9c022815f03de 0x4c44458446808b) (w 0x26a4177810503ae 0xad435a833f12f6 0x144401381730476 0x22e42d1415f808a))) (q (q (w 0x57c28f807f039f 0xd1a022c0450a22 0x195c160415f810e 0x15c42fa89c5059e) (w 0xad435982ef03ae 0x7bc12d820883df 0x114c03b85f506e2 0x744319819283df)) (q (w 0x1c6c3c187470236 0x23642fc8c350e4a 0x5c59e801903de 0x22642c781731b62) (w 0x15c403f88e310ba 0x11b200cc65d0a0a 0x16dc2d883c10d56 0x57c05a80188327)))) (q (q (q (w 0x21d401380450cba 0x114013865d02be 0x9c0bd815e8033 0x148c25d800e83df) (w 0x98638185050a66 0x66422e8073002d 0x15c42c780bb1b62 0x4142558ad080e7)) (q (w 0x1fb406f8253099a 0x640f788f304c2 0x1f9a00cc0450a0a 0x197403f86ff03fa) (w 0x138c0eb832a8177 0xad42fa81b906e2 0x10340f6862a8333 0x17d406285b1079e))) (q (q (w 0x2ec11d42538372 0x9de29a823a8177 0x37c09881eb032d 0x10bc13b809702fe) (w 0x6428880bb117a 0x66013807f008a 0xcb4044856f11f5 0x1162f0865d071a)) (q (w 0x12bc47d80871009 0x237444480451dee 0x9c32e85e1118a 0x15cc47d40458032) (w 0xe340c688e70112 0x2ee22c84708113 0x3bdc50885470b12 0x232c473818d0112)))))) (q (q (q (q (q (w 0x6342b94089865a 0x65e46688eb10ba 0x5ec0cb8199015d 0x6402280890d66) (w 0x12bc3f64197804e 0x1f6446688eb10ba 0xa0625787e484ef 0xc44082850b10b1)) (q (w 0x2bc3f6837113da 0x19410442bf919a 0x3441ca813704de 0x6e41b882850622) (w 0x65c15f82768583 0x114044817b0d66 0x5ec43a80270032 0x6401380450112))) (q (q (w 0x25b44e782d6808b 0x8742a28837105e 0x6e41498cb115e6 0x98425185050d66) (w 0x1cc05785710e06 0x20143818261080a 0x141400c85db004e 0x662022c04503de)) (q (w 0x49c00c40738d6a 0x177c45a4089808a 0x8ec03688ab06f2 0x11400c80270112) (w 0x2194454857e8033 0x228c4268019115a 0x21c45740458032 0x6401380450113)))) (q (q (q (w 0x1140f788ae808b 0x5ec45740458032 0x11600c8027008a 0xb5a039c0731099) (w 0x199c188860d1c5a 0x16fc101826f072a 0x1946b88d3b0396 0x6c09a80d10012)) (q (w 0x143408b81b9122a 0x17d40b980730bc2 0x1ce0a188ad10f2 0x35aa057c8a90b45) (w 0x6c00484b5000e 0x1e2fc81111b82 0x1cc45285af02e6 0x21e443280270286))) (q (q (w 0x22b42f080451142 0x7f2004c019114e 0x96c0ff40738dfe 0x1cc457412785d2) (w 0x5ee736886480e7 0x295410583571709 0x5fc2f081170a1a 0x65c039884c832f)) (q (w 0x243ee817b1146 0x22a44328027115a 0x11445088a710f2 0x110c45040098032) (w 0x22a40fa886480e7 0x5cc21782c082f7 0x6c1f08712832f 0x21e40a18111000e))))) (q (q (q (q (w 0x229445085f90bbe 0xe3c2fd8bb0800f 0x36c5f5871d072a 0x30d400387dd01a6) (w 0x177c2ca81eb0bf2 0x5ec0b98197114a 0x229c0228009085e 0x6443288a910f2)) (q (w 0x15242f54007804e 0x21440b7885d0b0a 0x99404240098faa 0x20245be86f3012a) (w 0x13c200cc7010d86 0x2892013c85d1d76 0x69c0da89af1206 0xf4403140458412))) (q (q (w 0x34e003802702ea 0x72c3e0829b0405 0x17d45058a2f02e2 0x254c0d380070552) (w 0x36e06988511322 0x214406d806509f1 0x12ca069c0d31322 0x2edc6d140db8e02)) (q (w 0x34640128693035e 0x254c11684d1099a 0x178400482a9112e 0x16743ec800700c6) (w 0x2152004c0d3134a 0x1f6400488dd0502 0x36c466400981a6 0x2442888970622)))) (q (q (q (w 0x2600380d3134a 0x243c3108b2b12fd 0x3ac12480d382ea 0x215c42888530b42) (w 0x43c41a41118fb2 0x254c0b7c8c7070a 0x50c50d8991112e 0x2694650417b8552)) (q (w 0x65c24c87e0832f 0xe34088817b032f 0x2600380630012 0x286c0bdc8fb0a3d) (w 0x142445941998012 0x240cc81eb918a 0x2b42004c00700c6 0x26942da86a513ee))) (q (q (w 0x14142028169032a 0x26dc35983470ae2 0x1c00487070192 0x66614d8e768013) (w 0x2d7409b80e301a5 0x137c0cf80d382ea 0x18c64d80e505b6 0x391c0f68e0c83df)) (q (w 0x4dc08280650576 0xee404241f58262 0x21614d80790332 0x7d404281710f81) (w 0x17d41bb81ef1322 0x6403c819a810b 0x662fa86b5052a 0x12a40fa81810159))))))) (q (q (q (q (q (q (w 0x2144d28019119a 0x242fa8377070a 0x70c46c4019800e 0xcec16d84df033e) (w 0xcec46680e50d6a 0xc4468f40858d6a 0x99c5be825f158a 0xddc35a87010d86)) (q (w 0x236410387ec8337 0x172a0f7c9a50336 0x7bc1d088cd0e02 0x67c0038019010a) (w 0x6600482db09be 0x1c1c53183eb0a1d 0x6600480070032 0x24072819b0475))) (q (q (w 0x22da004c019000e 0x26da00cc5e109d2 0x6b406d40858192 0x258c5a484c283df) (w 0x271412986ad079e 0x23444ae82d1018a 0x3160dc85f50666 0x7d614d80790411)) (q (w 0x7bc0fec0c504ed 0x14fa103c0070012 0x11542e581a3029e 0x1c043618465035a) (w 0x5d411c414f8d66 0x217446c85950492 0x66210ec8e311d6 0x18a11cc45d1206)))) (q (q (q (w 0x233410ec007043a 0x1c0048207029e 0x12bc0628ef6840f 0x23ec46288dd03de) (w 0x1f6410385e1071a 0x316003800900c6 0xad427e818f03e1 0x1acc0038009018a)) (q (w 0x238c49988d8818b 0xe6437b81f18c5e 0x123c41e838d092e 0x114422683df024a) (w 0x143c192897d15a2 0x4ec35186a519ce 0x57c2e584050b6a 0x1c1c1d685710a0a))) (q (q (w 0x1c00486b3018a 0x4ee6f687be818b 0x17d40fa801900fe 0x3140f580090372) (w 0x314042800700c6 0x31f43934019800e 0x6b440387df0346 0x12bc38086c308ca)) (q (w 0x2140f5817b043a 0x1fc45c887d00c6 0x240628019071a 0x684014415f800e) (w 0xbbc0e58a2d0c5e 0x57c35a8377056a 0xe3403f88b7116a 0x1c00480c50032))))) (q (q (q (q (w 0x189444289ae8013 0x172c1928311079e 0x663808ebb01b6 0xa6c03c81910089) (w 0x6445740458bea 0x1c004884d0bea 0x1140bc87bc8033 0x116004800700c6)) (q (w 0x1143ee81171949 0x228c42680191142 0x39d409840198012 0xcec45740458592) (w 0x31600380090d6a 0x3146dd819b115d 0x1c0048019018b 0x2400383850b9e))) (q (q (w 0x2d9448c8ca08033 0x6a40d580db8552 0xaa47418bb7023e 0x22942ca88791152) (w 0x18c2f088a30032 0x6600488a7000e 0x1c00c80c51099 0x241c285cf0012)) (q (w 0x3446504019800e 0x22bc0f7814e818b 0x6600380090032 0x228445184f31901) (w 0x173c0048019029f 0x260048007070a 0xc2200cc18116b9 0x1bd4149834f0bb2)))) (q (q (q (w 0x3c2ba86c902a6 0x10bc14e8ab91066 0x214a0a9c6b30e0a 0x215c07280270386) (w 0x162405d8584804f 0x214401387d50302 0x802013c0e510ae 0x10bc0e282091086)) (q (w 0xa9404740bb853a 0xe1429e800f068a 0xa5c047c4df0e0a 0x1c14217829d1572) (w 0xaa40a1816f02a6 0x65c48580e512a6 0x179c0038009004e 0x2432e8007070a))) (q (q (w 0x5a40728044804f 0xddc27683ab0622 0x24382829d004e 0xec0054027800e) (w 0x1c1432e8027010a 0x22ba005c0070012 0x4c46dd8153011e 0xa7455c810f02ea)) (q (w 0x1c0048705085e 0x53c00588a3109a 0x1c1c285cf0016 0x31a445740278016) (w 0x2c01386b509da 0x2e00380090e0a 0xa741d284cb0175 0x9e32e80750e0a)))))) (q (q (q (q (q (w 0x27cc3448ab50071 0x1c1448b89270c92 0x9c1988333035a 0x24005842f053a) (w 0x13a40494007800e 0x4dc30581308013 0xf5a013c1730017 0x12fc4e183af0376)) (q (w 0x26fc0a5800f0446 0x76c0f085990bde 0x7409b403990c6 0x2334197839b031a) (w 0xe407287d910ba 0x1b742ce85991966 0x1162f786b10b72 0x215c42d803d10a1))) (q (q (w 0x19403c80f0811f 0x95c23987548127 0x9bc4e383570712 0x24c10282090396) (w 0x242c4a9822d034e 0x3942f781e3011e 0x178c4738dcc811f 0x72c391839b138e)) (q (w 0x814084811301c6 0x8b40d38131026e 0x242c4a9818d0126 0x3940478b071dba) (w 0x17bc2dc87d9008a 0x1ac437782f6808b 0x1aac0b980e513ee 0x17bc02281df0382)))) (q (q (q (w 0xa44434404587e2 0x1c022886f10e6 0x73400487b4808b 0x95c3aa4009808a) (w 0x11400480d8811f 0x130402e83bc8013 0xfc42038ab70766 0x8ea022c505098a)) (q (w 0x1142cc8cb30232 0x9a02ec0070bde 0x3ac06488b910fa 0x17445a81e311d2) (w 0x17bc02288bd01ca 0x1d4c00480c9000e 0x1c2f78009008a 0x112c1c085408013))) (q (q (w 0x1f437e86f1001e 0xd544a340278d86 0x190435886fd1d9e 0x2e9c03e810080bb) (w 0x190432e86dd10ea 0x293c013885c8127 0x77c0e583370d62 0x1c0048641038e)) (q (w 0x9e00380090126 0x3a049c33700b9 0x3ac41f682630a52 0x36ac049884f0c12) (w 0x1904274823b0dfa 0x9c0048007066e 0x3a013c02701b2 0x1a8c12c8bc1093e))))) (q (q (q (q (w 0xc2c3818571196e 0x1bcc0bb87be8127 0xe2c12c826f053e 0x1c0c32086b10946) (w 0xcdc01380930192 0x24c3a980070012 0x1c0048337004e 0x15d4235853e8013)) (q (w 0x10dc6ed85eb1d22 0x70442e40278e02 0x70205dc599004e 0x44206cc37f0d56) (w 0x36403180bb160e 0x1c00485ef07e2 0x12640b740bb9436 0x264448589530552))) (q (q (w 0xfc406c80bb10a2 0x2ee00480070bde 0x31dc35582870e55 0xddc0ef837f0ba6) (w 0x286c42740d98e02 0x13a411d88b301b2 0x2ee05d8009000e 0x1c14378851b001d)) (q (w 0x361411d80f18c82 0x1c1432083370896 0x2400380bb053a 0x1162f780448177) (w 0x1c00480bb010a 0x166465980388013 0xe62f786b10dba 0x2162f78cb308d5)))) (q (q (q (w 0x63426f819f1305 0x11da05dc851108e 0x214c04280bb01a2 0x2d740ab83410072) (w 0x211c42880ef031a 0x1c0048167010e 0x77c2c78082810f 0x1c2f7808710ba)) (q (w 0x1bc400740878012 0x2ee03e86fd0a2e 0x190442e81df038d 0x1ac404386410176) (w 0x15fa043c009000e 0x124c23540ef91a6 0xf740d380f48203 0x104c1e0844d0b56))) (q (q (w 0x21435585930202 0xe41f885ef00f2 0x2160048341000e 0x3d60388077075d) (w 0x104a080c5a3010d 0x1f1c23c83c100f2 0x3bc08088711792 0xe41f885ef0fea)) (q (w 0x3ba080c087000e 0x1c01c81010bc6 0x2841c940ef810e 0x108c3c2827b1b9a) (w 0x63416d87d908fa 0x3bc11341018906 0x37b43dc40ef810e 0x175c25787d7010a)))))))) (q (q (q (q (q (q (q (w 0x3bc437887310d6 0xe404382db0fb2 0x168c4344039800e 0xe60438039118e) (w 0xe4042c0b510e9 0x2ec0424039810e 0x21c00486b10c82 0x3b7a01cc0070072)) (q (w 0x21615a81df067e 0x22e404285a30361 0x1c274823b10ce 0x214201cc0390012) (w 0x7941d740858b46 0xf5c2008cb30446 0x166423f81b902ba 0x4419b86b10dba))) (q (q (w 0x21e15a837e8023 0x1c043802703f9 0x7d2077c0090072 0x1f2c088c3330472) (w 0x27dc28e414384ee 0x10dc00780d102d2 0x11940d684550346 0x37b40a187010d86)) (q (w 0x2404386b101de 0x18c00383f10bde 0x112c07840ef8072 0xa743828641066e) (w 0x233438084e481e3 0x1c01c80f101de 0x1f7c088813a81df 0x13a40d888b9095e)))) (q (q (q (w 0x3d2088c7d90052 0x18ac02d81ed0572 0x6e42d885b3089e 0x18a02dc5ef0b32) (w 0xe404385ef0222 0x44607780070012 0x54403f805b1db9 0x1c36e81111166)) (q (w 0x16e07780390012 0x16c382892d01d1 0x2400386b10072 0xe600380450013) (w 0x3240038e110b19 0x2601c823b0012 0xe63818bcd0b0d 0xfdc50482990fb9))) (q (q (w 0x219445786b103be 0x164400480070bde 0x219445188a9031a 0x274445040458012) (w 0x8ec0038009008a 0x3644574045808a 0xda202dc009000e 0x28bc00d813501aa)) (q (w 0x5d46508cd9021e 0x1c2dc801b8552 0x11402d884d10f2 0x462022c0091146) (w 0x11400384191c22 0x244578009115a 0x134657813480b7 0x934074cd4d0862))))) (q (q (q (q (w 0x45c07080d5147e 0x272077c92303aa 0x309435181730a82 0x77c62d85d10166) (w 0x1ac42dc884b109a 0x24c450830b0c82 0x1c0c2738865066e 0x24003804500b6)) (q (w 0x1140048088808b 0x16c057884c80b7 0x3141fa405b8012 0x6b40138629046e) (w 0x228c38084650af2 0x16c4328087109a 0x22bc0048007008a 0x240a740278012))) (q (q (w 0x13740034027804e 0x244578009004e 0x190405d88ae804f 0x1c3588045004e) (w 0xa240d9405b8012 0x77c69a837b12f6 0x1ca043c337056a 0x9c043884d00b6)) (q (w 0x244518007008a 0x96474a891e80e7 0x4741ac849f05be 0x4401c8c25013a) (w 0x1ac4039830b0e06 0x213402d88a1066e 0x1c0228027010e 0x32ac17140118012)))) (q (q (q (w 0x139c0b484791146 0xa743828917095a 0x228419b801110ca 0x9c043884d00b6) (w 0x1e0048007008a 0x1222004c5a310e9 0x1c9c2bd401188b6 0x12c434c40278666)) (q (w 0xddc43a40398562 0x162c653404590ba 0x16e0c682a91882 0x14dc0db836509e9) (w 0x1ce28184b90d66 0x1042043c00710ba 0x2a44b181e700e2 0x140c4b089d9055e))) (q (q (w 0x21a044c325079a 0x1c03988eb0b46 0x21e003807310ea 0x88409881070485) (w 0x26c03081308127 0xc4068819d0152 0x22c3168bc5005e 0x1acc5bb8c1d020a)) (q (w 0xf3425c850317c2 0x1cc38a85cb064a 0x21d2017c00712ea 0x1cc017854913be) (w 0x1cc4668007010e 0x1494007402f800e 0x18629b807d0063 0x1f6475800910b9)))))) (q (q (q (q (q (w 0x153444b831300b5 0x184003405b831a 0x21c05a885c810f 0x240c38f4087805e) (w 0x7fa04dc28f012a 0x331c03282250392 0x3042a68135188a 0x49419a81750172)) (q (w 0x1f6400385030972 0x9340e582a911d6 0x4144908363147e 0xc3403988e310ba) (w 0x25d404d84b90a06 0x1acc5bb80b1005e 0x2c403988cd000e 0x32943f6409b800e))) (q (q (w 0x4b40828073013b 0x2c4017806300ee 0x2ddc04d808b178a 0x1c28189750d66) (w 0x1b242cd81f8805f 0x2584044825512c6 0x1cc18684f5005e 0x1acc058850312ea)) (q (w 0x822017c0070972 0x1ce03b85f50376 0x7fa042c8c70109 0x2dcc017408980ca) (w 0x21c43a402f800e 0x21e003802f00c2 0x26e293853917a5 0x2f4c1ef81f10de1)))) (q (q (q (w 0x140c02b8e2709ea 0xa743828be5085e 0x18425c86b3010e 0x1f2043c007005e) (w 0x21c01780f100c2 0x1841d3407d800e 0x2dcc003807d005e 0x274466407d800e)) (q (w 0x2ddc27a81050136 0x18425c86b30a06 0x13fa030c007005e 0x21e25c86eb12ee) (w 0x48400b80fb0479 0x85c15a858f010e 0x1acc003807d00c2 0xbe00380b1005e))) (q (q (w 0x21ca030c10f07b5 0xba03ec8e70b46 0x2332043c1751462 0x15d400780070a6e) (w 0x21c01785710aee 0x17fc443819e805f 0x94437440878c06 0xbec10a409b86d6)) (q (w 0xb2475a82ca813b 0x179430c8e0c8153 0x14d446240af8b32 0x2ee13a86688173) (w 0x14e4060c527001d 0x8245d98cc881e3 0x446217801700ee 0x14843fd8bd30be5))))) (q (q (q (q (w 0x4760a289068233 0x25454c807303e5 0x1664330874106ea 0x1ce35c81df0bde) (w 0xaf407ac0f50245 0x1caa092c6dd06fe 0x27c6ae412d836a 0x1694332866b0c72)) (q (w 0x1934771409f8352 0x14940c2800e8277 0x516249800e8287 0x53e03b8071002d) (w 0x23320a9c05711b5 0x1f4c16441579bde 0x3114117891a82bb 0x26bc164802301aa))) (q (q (w 0x8e16d87d90552 0x1f520afc2290461 0x59e3f287e30816 0x5be13f87630f05) (w 0xb2c0d38089026d 0x1fb402f87de8113 0x5e629d88be82ef 0x21ba0bdc56b10d9)) (q (w 0x23bc475888700f6 0x61630185ff033e 0x21e20cbc1bd10cd 0x1ec4166419d9936) (w 0xb9c2e141a19bc6 0x1a5415581a38b82 0xc820d9c09d0592 0xbba0dac7850ed6)))) (q (q (q (w 0x65c45f41b783ae 0x6860af81a0832f 0x6ee072852d1161 0x6f603d803710bd) (w 0x22b20d0c6310341 0x1b920e1c0e50a5a 0x20446041c58432 0x213c017885e8103)) (q (w 0xfe435586d2838f 0xa740978201077e 0x22da097c1df066e 0x21720e4c8e5005e) (w 0xbc45f405980b2 0xbc43341cd91ee 0xbc46741db90ee 0xce422441e19166))) (q (q (w 0x1245eb815c83cb 0xaa4127835b1a0e 0x33ba0f3c0d501c2 0x310407341eb8632) (w 0x159446740e78552 0x22e401788ee83df 0x21f4017889c83e3 0x6ee01781ba83e7)) (q (w 0x34020fcc1cd03de 0x299a0fec31907f6 0x81635d8121057a 0x225a018c5370061) (w 0x214a103c9af078a 0x85e42a884f1006 0x1efc3e288030f85 0x2ca40ba8b388433))))))) (q (q (q (q (q (q (w 0x2ff44f3827f0cd6 0x1d7c3ad87590c2e 0x12045fb421d8ea2 0x19aa10ec2f5043a) (w 0x2112008c6170022 0x1a6436f822f887a 0x271c008841d096e 0x9413f84d1028e)) (q (w 0x6bc0be80030002 0x85406e895304ae 0xedc3ca82a9040e 0x1cfc3a8875f0eb6) (w 0xdc46c40038eaa 0x2e447140119186 0x85c0b380110816 0x28452282e48173))) (q (q (w 0x1994333827f0146 0x1d443af87550c2e 0x1c340ca88008143 0x214442787d503d2) (w 0x1cc3a740a390ba 0x28421c80a30022 0x1b7432e80b90c5e 0x231205cc21d0006)) (q (w 0x4420588e3006e 0x9fc1174147842e 0x355c09b865300d2 0x51c31780a102d6) (w 0x1d7c00180b901ba 0xe10e87510eaa 0x18bc05cc3671795 0x8740018cdd028e)))) (q (q (q (w 0x18e42ad8ebc8007 0x4da0bec00302cf 0x355c083810d1222 0x41e06e82cb02d6) (w 0x41c05184bd0021 0x195432c8985084a 0x1b443488cdd028e 0x1974001824502fa)) (q (w 0x6fc4e340038dba 0x51e2cf8698820f 0x5f615583170591 0x5f43ac8bfd0b09) (w 0x6606e81810032 0x5d4086c10d0261 0x85416681ab0066 0xce16482ab0032))) (q (q (w 0x363451085610305 0x10409b41af9a1a 0xb2a0dfc0dd1946 0x1a5468641e9828e) (w 0x1d540b5864f073a 0xb32103c0dd02fa 0x34340d582ab042a 0x4c404f8132843b)) (q (w 0x60c2d386530876 0x28842b0875512ae 0x85416482cd0d2a 0x22204fc21d0c6e) (w 0x28c0ef8597051e 0x4c4082897f0872 0x7a426887868113 0x1ac33580050b4a))))) (q (q (q (q (w 0x1e44099848904fe 0x25fc0b887610e62 0x1e1421187570ece 0x3412002c2cb043a) (w 0x2b401b88b30bde 0x1421c80a303be 0x1584164821d0112 0x27c15586c10dce)) (q (w 0x18dc103862f0dba 0x60c26a85a6800b 0x9fc28a808992ae 0x1d7c086815502e2) (w 0xab43a887550e3a 0x2a434a86970556 0x87400286e10dbe 0x4d2002c637040e))) (q (q (w 0x27e3298163007e 0x9fc0ad8e610111 0x27c0958171009e 0x1d5410381390ca6) (w 0x3843ac87230e72 0x2263a8875f01aa 0x22435f85610dcd 0xbbc2f789128113)) (q (w 0x28e05181df0d72 0xb0a054c147058d 0x144c05440ad8d2a 0x9fc24481650cd6) (w 0xfe09a8067007e 0xfc0958159009d 0x10e44ab83c9015a 0xd3c37086df0146)))) (q (q (q (w 0xf940e986530112 0x1e5439187470ebe 0x1d5410a87770f06 0x1b743ad87590ea2) (w 0x39406a80e10c5e 0x18dc103874f000a 0xfe685800319ba 0x228a027c1971165)) (q (w 0x15242f78b730482 0x14072803f154e 0x337431782070e9e 0x16685804f0006) (w 0x1a4437281610dc5 0xfe103809d0592 0x55a044c5cf1145 0x39406e80890162))) (q (q (w 0x342c0278005007e 0x121c05d40058006 0x1dac19082c8807f 0x397459387850d22) (w 0x1992051c20f168a 0x6d2054c60f181a 0xb24686856904ba 0x2dcc3a740ad8006)) (q (w 0x2b407280dd0112 0x1afc37485490152 0xdbc02786910d1a 0x83c31c81670da2) (w 0x236a001c003000a 0x3640ef88c110c6 0x6e00d81c6800b 0x160e681c9000a)))))) (q (q (q (q (q (w 0x77c46082dd01e9 0x14ec45840a981b2 0x6f446740ad8fde 0x2ee0e6804f005e) (w 0x2a400d4005800a 0x7340e480050b3a 0x225a001c0030176 0x1664317893d013a)) (q (w 0x76c433886d1006 0x40c317809c800b 0x21ac66e8a350066 0x21b41f885ef000a) (w 0x160ed801910ce 0x14072853b10c9 0x21d40ed80190fae 0x105c260814e800b))) (q (q (w 0x131428083fd09ea 0xfc42f786b70a0a 0x21a40b380048067 0x21b443381db0066) (w 0x61c4eb40038006 0x1404365400586b6 0x230c07ac5ef098a 0x4ae10b840b116a)) (q (w 0x4ac1b081af0ca5 0x1d3c098813700ca 0x18dc31783d90466 0x4ac03c8218828f) (w 0x51e0b981468257 0x194c372801d1319 0x5cc098813706c2 0xf643aa8005028e)))) (q (q (q (w 0xd6c08341479d8e 0x4d402380a4820f 0x4e2023c27d00ce 0xea4033c09f0ac2) (w 0xd8418982c50eaa 0x1c8c023812b19de 0x1d3c10d87350e72 0x35408382331d8e)) (q (w 0x11e0b9814701c2 0x17341b080670dd1 0x1ce439181730c5e 0x18bc2e687590eaa) (w 0x51c07080d5008e 0xf6404740478466 0xe240c389c680cf 0x19e1ec889700ce))) (q (q (w 0x23e46d802f1169 0x80c0a5897b0c09 0x9bc04785e90b32 0xa9c17b834f19be) (w 0x7c16587db0b56 0x19401e8093003a 0x4c409b810d020a 0x71c35c81df031a)) (q (w 0x1d040a5897a807b 0xbdc13485e90b32 0x16ac153812b011e 0x1a400f82cb0fb6) (w 0x4340828093003a 0x77c32e8131026e 0x168c01e81c70d72 0x11c0e681730392))))) (q (q (q (q (w 0x1c017839e803b 0x282400e80e5015a 0x168c0e381df0d72 0x7602381c9039a) (w 0x741398173178d 0x337442a40038006 0x76471886d006a 0x7e4338035109d)) (q (w 0x238c436803510a9 0x21a40978850807b 0xa747318ea2808f 0x2c42518033017a) (w 0xcdc1f880470a0a 0x342c0278cdd007a 0xf600184db0dba 0x76c097801b0175))) (q (q (w 0x136c01e81c90102 0x28c45b9401b8006 0x1b2c032880c807b 0x17bc0e184c50a02) (w 0x24e47988bd1196 0x1efc3e087090be1 0x69c100829f0f96 0x5a40c4812912a6)) (q (w 0x26c5a985490726 0x5740e58313000a 0xaa41ad89d71a12 0x77c180861c800b) (w 0x9bc08c88510fc2 0x20a04dc3371bea 0x2c406181df00e2 0x8cc04d88cd10ba)))) (q (q (q (w 0x22ca04dc093066e 0x26c45f87df0a6a 0x1d3c0498337000a 0x6c00182331d8e) (w 0x22f401788f4800b 0xd5c13887288127 0x4dc033810d08ce 0x153401e88b101ca)) (q (w 0x19e017818d007b 0x2824180861d0fdd 0x1adc03381c703be 0x19e0e48337005e) (w 0x1ffc1a780a71979 0xe1403388c1000e 0x1941f440678392 0xbc0fc80c30196))) (q (q (w 0x27e0e6889303de 0x230400385f70a0d 0x19c0f78893013e 0x7240e68093066e) (w 0xc00d8385000a 0x377c1dd8e8a8007 0x22a40828039147e 0x1b8c2a48b7309fe)) (q (w 0xfc435b86990956 0x67c45c81f10552 0x8442ff860111ba 0x21e2001c0030c06) (w 0x29bc64d814f08c6 0x222461b887d07e2 0x27ac5f740058fb2 0x6e29d85251c3e))))))))) (q (q (q (q (q (q (q (q (w 0x229c033c0e501a5 0x5200dc0050036 0x6c1c6401580f6 0x5446285db0cba) (w 0x14001801d10da 0x1d3a00dc8e3005e 0x1400d82331d8e 0x760a08b728037)) (q (w 0x2132049c4bd1099 0x229204fc865006a 0x3ac00540938126 0x5cc005c0e503c6) (w 0x3b745378396814b 0xbc058850310a2 0x4458340a787e2 0x1c3458540bd8bae))) (q (q (w 0x13ac25e893d10a2 0x39405e85991006 0x178c66e80a70112 0x2f61f8802f0cba) (w 0x11c2f9829d0065 0x176c05e84db19ba 0x4144a0404787e2 0x133c03284ab1bbe)) (q (w 0x140407283c10d96 0x2c426280890156 0x176c02388cd0a0a 0x15244c5404787e2) (w 0xd6c4eb83290396 0x1cec1af83928157 0x1ac4f78eab04fa 0x4dc397804101c6)))) (q (q (q (w 0x78c072821b0262 0x178c053809302e6 0x176c1f880ab0cba 0x214423a83fe80d7) (w 0x2c45b98503014e 0x232053c3f10bb6 0x232c0e1808d82e6 0x14c400740bd915a)) (q (w 0x2134061c4c5059e 0x30c42940cb9146 0x32c05780a51186 0x29c2ed8005017a) (w 0x11c055806b00b2 0x176c00d8d0b07e2 0x3a2200dc0050006 0x377c51f83bb0316))) (q (q (w 0x13fc01c8105121e 0x2a1c5b984ab1152 0xaa41f88549118e 0x67c5d081850d6e) (w 0x6c301860111ba 0x22c200dc02f000a 0xbc00e80399436 0x2a200ec01b0392)) (q (w 0x21dc00e81c7097a 0x72401783f1039a 0x1401e401d8036 0x63401781f10392) (w 0x140c1468b62807b 0x11e1f88bbb16e6 0x11c458818d0015 0x71c25e8b05011e))))) (q (q (q (q (w 0xc2ed801d007a 0xbc1f881f1000a 0x4da005c01b0392 0x19403c87cd0312) (w 0x13140ed85010d96 0x2c46781bd0376 0xbc00d81c9039a 0x2e00280030bb6)) (q (w 0x19742f180731169 0x26f4433884f003e 0x22fc45b80050006 0x6e76386dd0016) (w 0x1411985350fbd 0x6c02788b31172 0x23a00dc00b117e 0x1c042f184a51062))) (q (q (w 0x176c0ed80811b0a 0x73c46080070d62 0x19845258016803b 0x178c0478599085a) (w 0x1ac42ed805d117a 0xf646080070d86 0x6c01e801d038d 0xc00588b7117e)) (q (w 0x2a4405b4003800a 0xe8c36e899303f6 0x348c077400b89be 0x4b4480401b8006) (w 0x49463b8599034a 0x6c0fd804503be 0x23dc2f7823b10ea 0x2cc26f83a30016)))) (q (q (q (w 0x14bc219401b8006 0x35342188135031a 0x38406a8a3f06ae 0x5dc0ea81171246) (w 0x8ec27b8d230466 0x32cc157401d89be 0xf62f780570b32 0x1160ef894d01e1)) (q (w 0x10cc295813b0181 0x740fd81df1cda 0x23dc00d823302ee 0xe8c11d85ef0016) (w 0x137c27b8d230166 0x8b444b40038006 0x14ec3f2401b92a6 0x7607280dd114e))) (q (q (w 0x21b400a8d0b1189 0x11e26f81c911c6 0xc643f582a30e9d 0x238c00e8de3008e) (w 0x37466e80ac803b 0xc017801b01ca 0x118c0ba8850808f 0x2c4098813300ca)) (q (w 0x1665dd81050a06 0x295c29d84750fa9 0x140c02c80d101ba 0x214c008886a80b3) (w 0x343c59083c11312 0xb340d381a90126 0xcc434405d863e 0x77c0e086ab0e7a)))))) (q (q (q (q (q (w 0x89402e8d0b14f6 0x741f885ef0d6e 0x6a45d781c080bb 0x24c42685e30c22) (w 0xbc02e80e5013e 0x7ac00e83f10bde 0x11c001801d00b2 0x118c03b8b6280b3)) (q (w 0x88202ecbbb0a06 0x5cc02e88b101ca 0x71c25e80a903b6 0x137c1f8804700b2) (w 0x11e001801d005e 0x16626f8cdd0399 0x191443a8c430135 0x1aac2c9862f0e7a))) (q (q (w 0x704016810311b2 0x16442e81df097a 0x11c0e685ef07e2 0x137c002801d0d6e) (w 0x16001820d044a 0x3942b181791141 0xe8c4e880030036 0x53c091401d800a)) (q (w 0x1cf432e8073057a 0x1ae40ef8867003e 0x89436e81eb109e 0x14b4459404793a2) (w 0xc6413c80070546 0x3643ff8867117a 0x213c02388c112f6 0xc11289d1003a)))) (q (q (q (w 0x28fa00ec0050746 0x248c07080d501d2 0x226410581d5022e 0x6941114047917e) (w 0x77c2f781250942 0x6a41c88e3480b3 0xf402288d911e6 0xb402c8875060e)) (q (w 0x23dc02381fb03be 0x7445f823b0016 0x89400283a30bde 0x12740a240038006) (w 0x214c01a886a800b 0x57c00c809c8017 0x93c3188d830046 0x18d401f401d8552))) (q (q (w 0x4242a687290eaa 0x5f400d813704ae 0x3746528181037e 0x6e2f082db0fb2) (w 0x131c017801d015a 0x762f082db0fb2 0x11cc61f848702dd 0x8442ff860110e2)) (q (w 0x178400e8421041a 0x9b406d401d8cba 0x17e42ca811f0352 0x117c0ba81530a9a) (w 0xb6c3ec85b919ba 0xf243b78c3e8047 0x2e242ae85df0356 0x107c2ff860111a6))))) (q (q (q (q (w 0x15c01185fd0842 0x131c017801d09b6 0x6840b38018803b 0xc200cc5e101ba) (w 0x12e4652810519ae 0x71c77d86bb0a06 0xbc001801d1a16 0xbc66e8038803b)) (q (w 0x6840d94023803a 0xf9a016c6310bc2 0x28c5ff85c70096 0xb4230848108f6) (w 0x67c00c85e10342 0x22c403380348033 0x67c68581db038e 0xbc00e819d0046))) (q (q (w 0x5e400d87de803b 0x6e45c89bd0102 0x5e432e85630335 0x213c68588c10102) (w 0x219c00185b90036 0x286c450401b803a 0x8c00c801e8047 0x1c45083ef01ca)) (q (w 0xc00e887d0036 0x7ec3d1809e8033 0x1c1f785531326 0x6426f84e900be) (w 0x13dc0cf40198006 0xe3c18980e68037 0x21c1ad8d0903fa 0x2b200ec2db0fb2)))) (q (q (q (w 0x740f8805b01ca 0xb6c588854d0fb2 0x7601784df031a 0x22c200fcec70031) (w 0x8cc3f7853b019e 0x7400d801f03e6 0x63400184df005e 0x13dc45c401d8032)) (q (w 0x8cc29d81768047 0x1c1f740318046 0x17c43e80308073 0x6400e801f0072) (w 0xacc1ea87e08033 0x337442880350a76 0x2c428188690852 0x285200ec6dd0b72))) (q (q (w 0x7e07289ef1cd2 0x2b2c374836f03a1 0x7c08d863b0ad2 0x1c6c3a1874d0ef6) (w 0x4340718b3d0e46 0x2112018c0e5026e 0x18c40d080a10876 0x10ec3d0403581ca)) (q (w 0x399434686bf188e 0xd412586d108c2 0xc201ac0e50342 0x22466e84df02d6) (w 0xdcc552403d803a 0xfe30c8e0d0d46 0x178426d800b1772 0x11607285db0bbe))))))) (q (q (q (q (q (q (w 0x7e00f830f0e85 0x2c5dc842f007d 0xd32005c0e509b6 0xb410786d1006a) (w 0x1b7402280e50016 0x12c063893a8017 0x129c3e0403581ca 0xbe414481190d12)) (q (w 0x10d404e85430c5e 0x136c5dc842f1542 0x712016c595005a 0xd4016863d06de) (w 0xc40b8800b01d6 0x1b7466e8045007a 0x7404480e509be 0xb60c288c68017))) (q (q (w 0x2e36e84df0016 0x13c064805f0b9d 0x326c044403182a2 0x2e018801d0016) (w 0x2c00ec0bb03b5 0x2522005c03109be 0x111421186bf1876 0xaa431d85bd091a)) (q (w 0x1a3449f403d93ae 0x21c443846f0dd2 0x6242a6403f86b6 0xfc3188613007a) (w 0x1e2c0128d0d0042 0xf646e884d30e46 0x225c1278b350092 0xd6c0fe81e712a6)))) (q (q (q (w 0x2c26f80870552 0x37d409e82828043 0x9609b806906c2 0x68c6a4863b07cd) (w 0x36940b98024807b 0xf643a8875f0002 0x36642e24001810e 0xab4391804b01da)) (q (w 0x1cec0008eab0d2a 0xf6404387590e42 0x46f18df48003 0x1d643c0803c8003) (w 0x2012c7510e8e 0xf600584df0042 0xf4526840f1185 0x24ea01ec00b15da))) (q (q (w 0x2eb402581330086 0x21c1ec88e9004a 0xfe2ca800b09be 0x1dd46ba8e1d0b51) (w 0x33bc2ca8dd1058a 0x21c01e803f01c2 0x6400584df0042 0x92c6fa40218006)) (q (w 0xfe4748024807b 0x33540008595006a 0xf401080e503c6 0x6400584df010e) (w 0xf6401f40218006 0x2bb4526403f8b2a 0xfa021c00b02a2 0x335401e8001006a))))) (q (q (q (q (w 0x10c064800181ca 0x2c010802302a2 0x8ca010c0030032 0x2c18d88970036) (w 0x228a01ac0030032 0x37401a403d8852 0xd40588a2a806b 0x8400c85b9007a)) (q (w 0x10400f40358006 0x394098813701c6 0x2c01a801f82e6 0xc01085df0032) (w 0xf60b688bc806b 0x17c08a8535012d 0xd40a880cd007a 0x2c01085df0bc2))) (q (q (w 0x21e2010c0030032 0x326c440887d0162 0x8600c80211a46 0xbc46780b11161) (w 0xd420d8038806b 0x13a40f8808c806b 0x84005803501ca 0x22fa005c0030032)) (q (w 0x249446680b11c26 0x2c68588af119a 0x178406b84cc8033 0x337442e86bb0076) (w 0x8ec28280e510ea 0x7a010c8cd098e 0x226401080010bbe 0x342c00c84e911d6)))) (q (q (q (w 0x732000c00b0006 0x6600580011506 0x141c0ca8e130215 0x233400388750e0e) (w 0x7c1198924803f 0x23ac44c8019119a 0x40e688f7000e 0x142000c0030016)) (q (w 0xe5ac801700de 0x2e3f7802f0fbd 0x219a00cc0071161 0x261a00fc8b3027e) (w 0xcc4334021853a 0x2c4426403390da 0x26dc4334035909e 0xe00280028077))) (q (q (w 0x1d941cb84c10515 0x21d2002c5050d6e 0x9ac42e403d80be 0x140c07c8be10fda) (w 0x73447587fd04aa 0x39b400088bf0972 0x233405888be807f 0x7744cd403f807e)) (q (w 0x34405f838f0262 0x5cc1b882850622 0xfc26f80b503f6 0x3654186403f8002) (w 0x140c2fa8e331d36 0x12e405883d304aa 0x6e418280010372 0xfc43a88bf005e)))))) (q (q (q (q (q (w 0x137c01440438002 0x401f88750086 0x17d41f98414807f 0x41e982550a06) (w 0x3444082821e8087 0x168a022c63106b6 0x7c42d14047810e 0x12e04a82228093)) (q (w 0x2342011c0230b45 0x2674011888d035a 0x10c0dc84c70bea 0x138a011c001007e) (w 0x6e41e985f51d36 0x1460008371056a 0x15e1c7899b0261 0xdc444581d700a1))) (q (q (w 0xfc021802303f6 0x23442d840238002 0x10e0328060807f 0x28ba028c0010609) (w 0x249c15380950aa2 0x19406882d905aa 0x40b580611416 0x16e00085c880b3)) (q (w 0xfa02ec0010325 0x6e4104823503da 0xd0402e403f8002 0x419c81b90c32) (w 0x1c6f988b080c3 0x1b473988f680cf 0x1c645800700ce 0x1c4de88b080cf)))) (q (q (q (w 0x1d8414140698046 0x40472c8db91652 0x16142c4855708e2 0xe3c5a982290226) (w 0x21c4e08b390796 0x168a035c18d06b6 0x1c035806f91de 0x71a034c02300d2)) (q (w 0x1f6403380691d8e 0x115c45740678046 0x8c43280010046 0x8c00388f680d3) (w 0x23bc25787ef00c2 0x1c3ec8069137a 0x5a034c0670046 0x4199895d0426))) (q (q (w 0x115c034885c80d7 0x40338069108e 0x1c4de88f680d3 0x31416c40738046) (w 0x6e44de8877035a 0x1cc0008023000e 0xfc025407380ce 0xb4403882b70412)) (q (w 0x17d40dc8333004e 0x37b43db40278002 0x216c0dc85f503ea 0x1cc033884700d2) (w 0x1c4035403f8002 0xce40dc829d0412 0x422b404b8002 0x1a600082d080cf))))) (q (q (q (q (w 0xb4a035c00105a9 0x416b40738002 0x21e00082d880ef 0x3ca044c00101f1) (w 0x407d408d8002 0x24e00082b8811f 0xada04bc0010569 0x40d6409b8002)) (q (w 0x286000887a813b 0x249a051c0011105 0x410940a58002 0x2a6000888a814f) (w 0x2342055c0011135 0x41a440ad8002 0x2c600088fe815f 0x24aa059c0010645))) (q (q (w 0x40c740b58002 0x2f6000898e8177 0x26ea060c0011045 0x44e240c38002) (w 0x31e000895e818b 0x17b2065c0010dd5 0x42a540cf8002 0xa6000802881a7)) (q (w 0x2fa03ac00100e9 0x440340bf8002 0x266000809881ab 0x3f206bc0010665) (w 0x40dc40d98002 0x376000846481b7 0x114a070c00109f5 0x422e40e38002)))) (q (q (q (w 0x39e000837081cb 0xcfa074c0010509 0x424d40eb8002 0x3be000858e81db) (w 0x172000c00109f9 0x1843f08ce90622 0x186445180db0672 0x8c00388cf06b6)) (q (w 0x19c434405d807e 0x232c466803f00ba 0x1254076405d807e 0x8c45787090ace) (w 0x19e26f804680c3 0x794009849501b1 0x4e19c80db0e12 0x4c26f80670399))) (q (q (w 0x1b4030406780ba 0x19c011823b02da 0x10c3f6406180ba 0x21d414e804b0412) (w 0x4c030833901b6 0xe1403e804380ba 0x12c4b888728097 0x2172021c04300ba)) (q (w 0xfc428885b0026 0x35c03940138086 0x12e01f80848087 0x9c2fa80c501fd) (w 0x1a4049865d0046 0x9e04e80ad010e 0x4c06d804b10d2 0x12e01f88cd007e)))))))) (q (q (q (q (q (q (w 0x282a022c5e10089 0x1d3c45380df02fe 0x109a022c505008a 0x186009805d8c62) (w 0x184436801511c5 0x4c01f8023008a 0x1b7400240158096 0x54009865d0096)) (q (w 0x116011823e802b 0x32445c80f70075 0x12c3ec8023008a 0x168c00e4015802a) (w 0x7600a803f03e2 0x7201dc0071181 0x8c00a801909d2 0x7621981e0802b))) (q (q (w 0x15a413c827308dd 0x18c47568df506c2 0x4c013885c808b 0x211a013c0db002a) (w 0x215447d8027008a 0x215c009865d000a 0x214426f81c7000e 0x100c0118015007e)) (q (w 0x1600a803f0046 0x1a74009c1d709c5 0x22bc19c8ce30152 0x36c04b8023115a) (w 0x2a200ac00501ce 0xbc2009c3390026 0x25c098810503ee 0x3a406880e70622)))) (q (q (q (w 0x1aec013c00502e6 0x1a74013403f800a 0x22f411d833919c6 0x8c00a84e9007e) (w 0x4c43a402781b6 0x36c04b800110e6 0x4e013800501ce 0x1aec11d80b110cd)) (q (w 0x1401184e90026 0x4e00a802701b6 0x15a00ac02b024d 0x8c11d80a903ae) (w 0x3a406880e70622 0x9e01f800502e6 0x2ac17780150115 0x5635d809703ae))) (q (q (w 0x400a80a910e9 0x39c07480db0d76 0x9c009865d000a 0x8c05884088027) (w 0x4c01380db000a 0x1601180130476 0x156c17a85470165 0x5617588a08027)) (q (w 0x211a011c0390475 0x21a2013cec7137a 0x5a013c027010a 0x5a015c0c70176) (w 0x1aa01cc08d011e 0x32a01fc08f01c6 0xfc00b808d0242 0x12e35d809701de))))) (q (q (q (q (w 0x9c76388a31166 0x2194025886680af 0x22ca02bc02700ae 0x8a400940619d8e) (w 0x156c4d18cef16da 0x4e01382db033e 0x19e06180a3002d 0x92036c0ef119a)) (q (w 0x30d41da8595062a 0xd3c3e488c5071e 0x10406982f103be 0x1e340988137020a) (w 0x1aec04b806d0fc2 0x230c0b982db033e 0x15c0138013000a 0x3bc03388748027))) (q (q (w 0x9468787d6804b 0x4e013801310d2 0x4e009806110cd 0x9614780e503fd) (w 0x27414e870b0749 0x1060718086804f 0x76428c4057802e 0x4015406180e2)) (q (w 0xae04b86bb01de 0x10600b808f0081 0x5a02bc0c700ad 0x3bc07280e3040a) (w 0x1b606880e080cf 0x5ac2dd8131054e 0x214429d87e1021e 0x224021402b8056)))) (q (q (q (w 0x10606380408087 0x342c451802b1199 0x1244764402b8026 0x8245e9800f01c6) (w 0xa74217853d0a52 0x3e00280c3029e 0x1a5c466806d0999 0xac1b68b65054e)) (q (w 0x2332015c0131a16 0xac42880670162 0x22ca015c0131a16 0x1f7a036c02b137a) (w 0x213c11d80991a1e 0xac00988b300da 0x6646c487be80e3 0x38e401388bd013a))) (q (q (w 0x290445d402781d6 0x1b44278071004e 0x4c36e802b1166 0x26c03082228027) (w 0x35c021805701ca 0xc0a013c08900a2 0x54432402b80be 0x5627484df0056)) (q (w 0x75c0ee80a90081 0x5600a80128057 0x1c2c0488df10025 0x9c14e8029013a) (w 0x54031801309be 0x8ec4c9809e804f 0xe1426f86dd09d2 0x560138013002a)))))) (q (q (w 0xf4013cdf30025 0x9c43240438026 0x9e00984e90086 0x10e00280cd11b1) (w 0x137c3d180b70745 0x7ec00a855300af 0x9e00984df004e 0x137c030c05f0051)) (w 0x13c0270026 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,135252883775671),(1,72543592750015393731592337),(2,229),(3,2089172),(4,138551350870071),(5,85770363387932),(7,9335137987018958053533),(8,1026926830194294880),(9,15033426006),(10,123153826054241),(11,9798992004),(12,14228111444),(13,876598),(14,15033417824),(15,963831899351597120),(16,8892402627797768077505),(17,14363033726),(18,106114483273864),(19,123159597539425),(20,16913187009),(21,139102516600999),(22,139645158162518),(23,2089175),(24,139102582997056),(25,1013415476120436800),(26,1013409977488539702),(27,139103321989303),(28,14295408774),(29,117661972283478),(30,117110873972800),(31,14295646341),(32,14295728262),(33,1753188),(34,38387564214363876674420801),(35,69824760258615),(36,69275004444727),(37,118211795746999),(39,117654187327552),(40,117110941712541),(42,7010587003509603074183),(43,824228558381236311),(44,106113878384669),(45,14295531667),(46,69826572509239),(47,16980287575),(48,117662039941207),(51,118210453495973),(52,12617924772),(53,11946721428),(55,139646432976951),(57,12617924756),(58,12953510000),(59,103366039732372),(60,1187977),(61,139103321989175),(63,6980034645),(64,963839597006733376),(65,76170886965419913675849862),(67,12617810068),(69,1080982120351064196),(74,12953460911),(75,1499315),(78,16980123837),(80,12617965732),(82,12953559214),(83,12617588869),(84,16980091054),(85,135252212572310),(87,1148555906574942356),(88,139101174423716),(90,117109935161501),(92,8523726907),(93,12617924741),(94,1139548706716352662),(95,138552760508550),(96,139100905013276),(97,16979828883),(100,15100207189),(101,1107991073731559572),(103,1107991623487553702),(105,118209782268054),(106,9408979020254293794964),(110,140204712763585),(113,1351813),(114,1417381),(117,16980041901),(119,14429905031),(122,127008694263944),(136,8892344072203230396550),(140,9335137996365679485104),(142,626467785988668793880489656528),(147,7047507517102942773384),(161,76472528043444021796937863),(164,62128916766737),(166,574474001664461021613124935812),(188,117662039646294),(189,8302003212649144778806),(203,123709420126272),(207,7181353014),(209,2231327531125884027896671909560364),(216,139102583701558),(219,1107989974220161199),(222,1144053408674095230),(227,100064014549046),(230,16912466006),(231,117653516066871),(235,12282355879),(238,12282290311),(239,15503646887),(253,14362787894),(275,131948912058423),(285,16913187028),(288,8781695141207990845655),(333,12953460881),(334,16174817457),(336,279808000370424893023302664236),(366,118209782268051),(373,8523538497),(465,15436791910),(531,8523726903),(535,1974505),(537,15033172055),(559,1144040764491153513),(564,1085494516071661704),(599,3911146639523953696797),(610,127008694296791),(621,16107044928),(635,876631),(640,15101280465),(704,103912372183072),(710,1139534415145844822),(717,15436906723),(721,7114072119),(742,69826370871355),(743,123709285892160),(746,10134134813),(759,1908967),(770,139649050722388),(778,4132561606655657517102),(869,8560329705424642769032),(872,69827176570927),(956,15302434965),(1135,6752310062980900307046),(1166,8523595831),(1213,140200551833772),(1225,8523538487),(1235,745559),(1241,38387453542906633537437732),(1307,9999482902),(1317,9224480046622218576019),(1326,819740899793092629),(1335,972895730301067411),(1348,1153060609606516845),(1381,495453140528439334),(1386,572019282331623472),(1387,1107986125593821247),(1406,508942496181780497),(1410,1144046262049292393),(1412,138554573095017),(1418,1135033561142566982),(1446,572019281996062790),(1457,9371914363979785339006),(1476,59380540940324),(1536,9076883579334148350118),(1562,3837386693622905561120),(1608,9445818463007429894320),(1655,8523358268),(1681,712771),(1689,9224480048822248685746),(1690,1040435979809603750),(1744,572019281996062758),(1746,32038674285319895036256262),(1782,7584096273),(1786,8523358256),(1853,572019281996062765)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2720462 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x154c4c980570361 0x5400984df0476 0x10cc0094015804e 0x178c03f4013802a) (w 0x128c217811c802b 0x9e002852d0a0a 0x21ac02bc8d30b45 0x18e002801300f6)) (q (w 0x464036c26f1be9 0x1445a8013085e 0x18c429801110d6 0x235c46c80130afa) (w 0x137c0214063800a 0x10bc010406380c6 0x9c00440218946 0x5341ef8b1480e3))) (q (q (w 0x342608a6f05ba 0x46442e80ef0222 0x3621784a30a0a 0x34ca036c01300da) (w 0x48416e80bd03be 0x3ac05d80170982 0x1404b86bb01de 0x18c023806c80fb)) (q (w 0x18bc010807080db 0x1b740168013084e 0x21d2010c0130afa 0x360068027053a) (w 0x2a406085d50155 0x21d442386bb00fa 0x1b40068012804f 0x73c006c0630042)))) (q (q (q (w 0x7a010c00d10ce 0x15f4010801f870a 0x26ca010c00d0026 0x284306862f034e) (w 0x9bc1888c910d12 0x1c241b08df519de 0x213c21780130946 0x30042c6406d917e)) (q (w 0x177c1d186b903be 0x22fc427806d0bb6 0x18c00680210026 0x11a2010c00d10ce) (w 0x4d41c9806504de 0xd3c179810502e6 0x25c35c81df05de 0x3400f802080c7))) (q (q (w 0x136a006c0130afa 0x1f200fc00d044e 0x216c010c1730b02 0x23cc26d88bd003e) (w 0x7e175800d801a 0x173c01880290079 0xc606484df0afa 0x360068013003e)) (q (w 0x14429800500ad 0x342f18044803f 0x1e457e87b6808b 0x1404365817306c2) (w 0x11442a84c50bde 0xb4023800d0026 0x4c2be86dd003e 0x77c2f78082803f))))) (q (q (q (q (w 0x39ec2e681a2808b 0x343188595186a 0x15c02288e280af 0x12c01088d91612) (w 0x341c2865d01de 0x1416d819f02e6 0x11c427401f803e 0x28dc0394021803e)) (q (w 0xd3c082838f0622 0x1ae40ef8d3505e6 0x342f18057116e 0xb6c00f88b9116a) (w 0x140108173012e 0x4403d8852803f 0x142be88d910d6 0x8602e800c8023))) (q (q (w 0x91c35e8a8915a9 0x1c3405c8da50da2 0x84423885d013a 0x2d34565802d009a) (w 0x18c42be86dd1cf6 0x4c00f80110bba 0x7c0194021801a 0x17bc120402d8026)) (q (w 0x109c48e862f0a92 0xb4009807b11c6 0x4c00f8021032e 0x4dc03280f4805b) (w 0x1f540b5803514ba 0xb442a885d0a6a 0x4c00f81970042 0x33c05380248043)))) (q (q (q (w 0xfc2e780270002 0x197400980d30116 0x1aec04b82db001a 0x366d0800c8003) (w 0x340bd803711c5 0xb6c00081cb03be 0x4c0cb80110042 0xbac0184001803e)) (q (w 0x71a000c0010026 0x7ea006c0010092 0x137c02f84f70012 0x217a004c385001a) (w 0x4004800700de 0x5c0578a4a8013 0x1ad44bd82ee801b 0x73446080eb0056))) (q (q (w 0x2fa008c001012e 0x25c17980cb03ba 0x4e00088f70d6a 0xd4c0d182a10c29) (w 0xe3c1ca822b0882 0x69c1888b890b56 0x3444d3806b00e6 0x348c00981050262)) (q (w 0x177c61a801100be 0xb6c00d80430b2a 0x25c1c2804b02e6 0xdf40db40118012) (w 0x32009c6b5012e 0x2b5a006c6b50072 0xc44054838f03ae 0x1aec0b9809700fa)))))) (q (q (q (q (w 0x117c03f88c111ee 0x16e40088019000e 0x4600280010012 0x25ec07281270141) (w 0x77417982ef00a6 0x25c01f80b5001a 0x239400380130d6a 0x3600280010b36)) (q (w 0x38c0688311010d 0x23045b18131071e 0x4e000810502e6 0x1814068831100ed) (w 0x4c03f8131071e 0xd3c0828173160a 0x77c46f80631a6a 0xe14008800d012e))) (q (q (w 0x4e00280010012 0x1ac09380530071 0x1c4bd80e500d2 0x77c46f8d350026) (w 0x25c0088385001a 0x1fba004c0010012 0x21dc302805100b2 0x217c00c80010012)) (q (w 0x3c47b400d8002 0x131c00488770046 0x23bc25787ef0002 0x217c00088f5113a) (w 0x14a4001400f8002 0x37b43e6829b0322 0x12bc3f788f70186 0x21dc44e885f11de)))) (q (q (q (w 0x4007865d0012 0x6f447b4003801a 0x2443b8003119e 0xdd402a40038002) (w 0x5c05281dd012a 0x181401f80a100b6 0x25c00488770032 0x23da006c0010006)) (q (w 0x5401d80670162 0x34263800311b6 0x14000800910ee 0xc004887700ea) (w 0x2401e40038002 0x17c01480010032 0x64001802f0102 0x219a006c0010012))) (q (q (w 0xbc00c8009007a 0x1efa007c0010006 0x13643bc81490286 0x35406e800b0082) (w 0x19740148179013a 0x40028003005e 0x4007800d0032 0xc017800f00c2)) (q (w 0x72002c0010032 0x13a000c0050002 0x1400480010062 0x1a000c003005e) (w 0x18001098e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h20 h28 h44 h58 h59 h60 h62 h64 h76 h79 h81 h92 h100 h110 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720462 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4001,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1037 u92 92),(R u100 Z1849 100),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z272 u5 5),Z4085,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1204 u20 20),Z2025,Z2906⟩,⟨(R Z508 u76 76),(R u21 Z1462 21),Z2250,Z3294⟩,⟨(R u12 Z790 12),(R Z1603 u79 79),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3649⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4028 u20 20),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1073 85),(R u37 Z1880 37),Z2794⟩,⟨⟨Z372,Z4114,Z372,Z372⟩,Z1229,Z2053,(R u121 Z2938 121)⟩,⟨Z554,(R Z1524 u62 62),(R u110 Z2358 110),Z3323⟩,⟨(R u21 (R u1 Z842 1) 21),Z1647,Z2551,Z3816⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4046,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1112 85),(R u37 Z1911 37),Z2837⟩,⟨⟨(R u65 Z434 65),Z4132,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1288,(R u121 Z2106 121),(R u57 Z3118 57)⟩,⟨(R (R Z670 u69 69) u79 79),Z1545,(R u110 Z2378 110),Z3493⟩,⟨Z929,Z1712,(R (R Z2615 u59 59) u179 179),Z3909⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4065,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1166 85),(R u37 Z1971 37),Z2863⟩,⟨⟨(R u12 Z473 12),Z4150,(R u12 Z473 12),(R u12 Z473 12)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2188,Z3231⟩,⟨(R u15 Z743 15),(R u15 Z1563 15),(R u15 Z2398 15),Z3550⟩,⟨Z972,Z1782,(R u60 Z2652 60),Z3952⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4013 u62 62),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1041 u92 92),(R u100 Z1854 100),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z288,Z4089,Z288,Z288⟩,Z1215,(R Z2033 u36 36),Z2910⟩,⟨(R u12 Z515 12),(R u85 Z1487 85),(R (R Z2272 u76 76) u124 124),Z3304⟩,⟨(R u12 Z794 12),Z1609,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3665⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4033 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1078 21),(R u101 Z1891 101),Z2802⟩,⟨⟨(R Z378 u136 136),Z4118,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u57 Z1239 57),Z2057,(R u121 Z2942 121)⟩,⟨(R u12 Z566 12),Z1530,(R u110 Z2365 110),Z3351⟩,⟨Z901,Z1656,(R (R Z2563 u58 58) u178 178),Z3854⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4051,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1131 21),(R u110 (R u101 Z1933 101) 110),Z2841⟩,⟨⟨(R u65 Z446 65),Z4136,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2126,(R u121 Z3143 121)⟩,⟨(R (R Z697 u46 46) u142 142),Z1550,Z2382,Z3501⟩,⟨(R Z934 u81 81),(R Z1734 u36 36),(R (R Z2620 u59 59) u179 179),Z3913⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4070,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1170 85),(R u101 Z1987 101),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z478,Z4155,Z478,Z478⟩,Z1384,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z777,(R u15 Z1570 15),(R u15 Z2402 15),Z3602⟩,⟨(R Z983 u81 81),(R Z1788 u36 36),Z2677,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4019 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1052 21),(R u100 Z1866 100),Z2766⟩,⟨⟨(R Z298 u69 69),Z4093,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1220,(R u100 Z2043 100),(R u57 Z2925 57)⟩,⟨(R u15 (R u12 Z519 12) 15),Z1500,(R u37 Z2291 37),(R Z3312 u124 124)⟩,⟨Z817,(R (R Z1630 u64 64) u160 160),Z2486,Z3689⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4037,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1085 21),(R u101 Z1896 101),Z2811⟩,⟨⟨Z402,Z4123,Z402,Z402⟩,(R u57 Z1251 57),(R u57 Z2074 57),(R u121 Z3036 121)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1537,(R u110 Z2369 110),Z3359⟩,⟨Z920,(R u37 (R u1 Z1666 1) 37),(R Z2589 u122 122),Z3898⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4056,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1142 21),(R u110 (R u101 Z1939 101) 110),Z2852⟩,⟨⟨Z459,Z4141,Z459,Z459⟩,(R (R Z1336 u92 92) u122 122),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R u110 Z3192 110)⟩,⟨(R u110 Z712 110),Z1554,Z2387,Z3517⟩,⟨(R Z957 u20 20),(R u100 Z1751 100),Z2642,(R Z3943 u20 20)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4074,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1190,(R u101 Z1998 101),Z2889⟩,⟨⟨Z492,Z4161,Z492,Z492⟩,(R Z1390 u92 92),Z2209,Z3258⟩,⟨(R u15 (R u12 Z782 12) 15),Z1580,Z2414,Z3633⟩,⟨Z1018,(R u100 Z1799 100),(R u100 Z2685 100),(R Z3981 u20 20)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4024 u20 20),Z35,Z35⟩,(R u85 Z1062 85),(R u100 Z1870 100),Z2790⟩,⟨⟨(R (R Z350 u69 69) u79 79),(R Z4099 u62 62),(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,Z1224,(R u100 Z2048 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u15 Z524 15),Z1511,(R u110 (R u101 Z2310 101) 110),Z3318⟩,⟨(R (R Z824 u76 76) u79 79),Z1635,(R u121 Z2516 121),Z3706⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4042,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1107 85),Z1905,Z2815⟩,⟨⟨Z406,Z4127,Z406,Z406⟩,(R u121 Z1271 121),(R u121 Z2093 121),(R u121 Z3040 121)⟩,⟨(R Z643 u5 5),Z1541,(R u110 Z2373 110),Z3447⟩,⟨Z924,(R u101 (R u65 Z1692 65) 101),Z2594,Z3903⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4060,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1156 85),(R u37 Z1960 37),Z2856⟩,⟨⟨Z469,(R Z4146 u62 62),Z469,Z469⟩,(R (R Z1340 u92 92) u122 122),(R u110 Z2156 110),(R u110 Z3204 110)⟩,⟨(R u15 Z732 15),(R u15 Z1559 15),(R u15 Z2391 15),Z3524⟩,⟨Z968,Z1755,Z2646,Z3947⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4081,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1197,Z2011,Z2901⟩,⟨Z504,Z1447,Z2219,Z3262⟩,⟨(R u15 Z786 15),Z1588,(R Z2430 u79 79),Z3642⟩,⟨Z1027,Z1811,(R Z2695 u124 124),Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4003,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1038,(R u100 Z1851 100),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z284,Z4086,Z284,Z284⟩,(R Z1205 u20 20),Z2026,Z2907⟩,⟨(R Z511 u76 76),(R u85 Z1475 85),(R u100 Z2251 100),Z3298⟩,⟨Z791,(R Z1605 u79 79),(R (R (R Z2457 u44 44) u46 46) u176 176),Z3651⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4029 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 (R Z1888 u5 5) 37),Z2795⟩,⟨⟨Z373,Z4115,Z373,Z373⟩,Z1230,(R u100 Z2054 100),(R u121 Z2939 121)⟩,⟨Z558,(R Z1525 u62 62),(R u110 Z2359 110),Z3325⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1653 u92 92),Z2557,Z3817⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4048 u62 62),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1128,(R u37 Z1912 37),Z2838⟩,⟨⟨(R u65 Z440 65),Z4133,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1296,(R u121 Z2109 121),(R u121 Z3132 121)⟩,⟨Z671,Z1546,(R u110 Z2379 110),Z3495⟩,⟨(R Z930 u81 81),Z1729,(R (R Z2616 u59 59) u179 179),Z3910⟩⟩,⟨⟨⟨Z139,Z4066,Z139,Z139⟩,(R u85 Z1167 85),(R u37 Z1972 37),Z2869⟩,⟨⟨(R u12 Z474 12),(R Z4152 u62 62),(R u12 Z474 12),(R u12 Z474 12)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R u15 Z745 15) u143 143),(R u15 Z1565 15),Z2399,Z3551⟩,⟨Z979,Z1785,(R u60 Z2658 60),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4015,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1044 21),(R u100 Z1857 100),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z290,Z4090,Z290,Z290⟩,Z1216,(R Z2034 u36 36),Z2911⟩,⟨(R u12 Z516 12),(R u85 Z1488 85),Z2276,Z3305⟩,⟨(R u12 Z795 12),(R (R Z1627 u28 28) u160 160),(R u110 Z2465 110),Z3666⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4034,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1080 21),(R u101 Z1892 101),Z2803⟩,⟨⟨Z396,Z4119,Z396,Z396⟩,(R u57 Z1242 57),Z2064,(R u121 Z2943 121)⟩,⟨(R u12 Z576 12),Z1532,(R u110 Z2366 110),Z3352⟩,⟨Z903,(R Z1657 u92 92),(R (R Z2565 u58 58) u178 178),Z3866⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4052,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1133 21),(R u101 Z1934 101),Z2842⟩,⟨⟨(R u65 Z447 65),Z4137,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R u121 Z3144 121)⟩,⟨Z698,Z1551,Z2383,Z3503⟩,⟨Z936,(R Z1735 u36 36),Z2639,(R Z3916 u62 62)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4071,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u85 Z1171 85),(R u101 Z1995 101),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z479,(R Z4158 u62 62),Z479,Z479⟩,Z1387,Z2200,Z3246⟩,⟨(R u15 (R u12 Z778 12) 15),Z1571,Z2409,Z3603⟩,⟨(R Z985 u81 81),(R u100 Z1796 100),(R u100 Z2679 100),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4020 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1057 21),(R u100 Z1867 100),(R Z2775 u62 62)⟩,⟨⟨Z333,Z4094,Z333,Z333⟩,Z1221,(R u100 Z2044 100),(R u57 Z2926 57)⟩,⟨(R u12 Z520 12),Z1501,(R u37 Z2294 37),(R Z3315 u124 124)⟩,⟨Z818,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2488,Z3694⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4039,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1103 85),(R u101 Z1898 101),Z2812⟩,⟨⟨Z403,Z4124,Z403,Z403⟩,Z1256,(R u57 Z2076 57),(R u121 Z3037 121)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1538,(R u110 Z2370 110),Z3375⟩,⟨Z921,(R u37 (R u1 Z1672 1) 37),(R Z2591 u122 122),(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4057,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1143 21),(R u101 Z1941 101),Z2853⟩,⟨⟨(R u12 Z460 12),Z4142,(R u12 Z460 12),(R u12 Z460 12)⟩,(R (R Z1337 u92 92) u122 122),Z2147,(R u110 Z3198 110)⟩,⟨Z718,(R u15 Z1556 15),Z2388,Z3519⟩,⟨(R Z958 u20 20),(R u100 Z1752 100),Z2643,Z3944⟩⟩,⟨⟨⟨Z179,Z4075,Z179,Z179⟩,Z1191,(R u101 Z1999 101),Z2891⟩,⟨⟨Z495,(R Z4163 u62 62),Z495,Z495⟩,(R Z1391 u92 92),Z2211,Z3259⟩,⟨(R u15 (R u12 Z783 12) 15),Z1583,Z2416,Z3635⟩,⟨Z1019,(R u100 Z1800 100),Z2686,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4025 u20 20),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1064 85),(R u37 Z1873 37),Z2791⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R Z4100 u62 62),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1225,(R u100 Z2049 100),(R u121 Z2935 121)⟩,⟨Z528,Z1512,(R u101 Z2313 101),Z3319⟩,⟨(R (R Z825 u76 76) u79 79),Z1640,(R Z2537 u81 81),Z3756⟩⟩,⟨⟨⟨Z87,Z4043,Z87,Z87⟩,(R u85 Z1108 85),(R u37 Z1906 37),Z2823⟩,⟨⟨(R u1 Z408 1),Z4128,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1274 121),(R u121 Z2096 121),(R u121 Z3041 121)⟩,⟨Z651,Z1542,(R u110 Z2374 110),Z3488⟩,⟨Z925,(R u101 (R u65 Z1698 65) 101),Z2600,Z3905⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4061,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1157 85),(R u37 Z1961 37),Z2858⟩,⟨⟨(R u12 Z470 12),Z4147,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1341,(R u110 Z2161 110),(R Z3206 u122 122)⟩,⟨(R u15 Z733 15),Z1560,(R u15 Z2392 15),Z3525⟩,⟨Z969,Z1758,Z2647,Z3948⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4082,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1198,Z2019,Z2902⟩,⟨Z505,(R u21 Z1449 21),Z2220,Z3263⟩,⟨(R u15 Z787 15),Z1592,(R Z2432 u79 79),Z3644⟩,⟨Z1028,Z1817,Z2700,Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4006,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1039 u92 92),(R u100 Z1852 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z285,Z4087,Z285,Z285⟩,Z1213,Z2027,Z2908⟩,⟨Z512,(R u85 Z1478 85),(R u100 Z2254 100),Z3299⟩,⟨Z792,Z1606,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3661⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4030 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1076,(R u101 Z1889 101),Z2796⟩,⟨⟨(R Z374 u136 136),Z4116,(R Z374 u136 136),(R Z374 u136 136)⟩,Z1232,(R u100 Z2055 100),(R u121 Z2940 121)⟩,⟨(R (R Z559 u76 76) u79 79),Z1527,(R u110 Z2361 110),Z3327⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1654 u92 92),Z2560,Z3823⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4049,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1129,(R (R Z1931 u46 46) u166 166),Z2839⟩,⟨⟨(R u65 Z441 65),Z4134,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1305,Z2112,(R u121 Z3137 121)⟩,⟨(R (R Z693 u46 46) u142 142),Z1547,(R u110 Z2380 110),Z3498⟩,⟨(R Z932 u81 81),Z1730,(R (R Z2618 u59 59) u179 179),Z3911⟩⟩,⟨⟨⟨Z141,Z4068,Z141,Z141⟩,(R u85 Z1168 85),(R u101 Z1985 101),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u12 Z475 12),Z4153,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1379,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R u15 Z746 15) u143 143),Z1566,(R u15 Z2400 15),Z3559⟩,⟨Z980,(R Z1786 u36 36),Z2674,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4017 u20 20),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1048 21),(R u100 Z1859 100),Z2753⟩,⟨⟨Z292,Z4091,Z292,Z292⟩,Z1217,(R Z2036 u36 36),(R u57 Z2923 57)⟩,⟨(R u15 (R u12 Z517 12) 15),(R u85 Z1493 85),(R u37 Z2287 37),Z3306⟩,⟨(R u12 Z796 12),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u110 Z2474 110),Z3668⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4035,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1081 21),(R u101 Z1894 101),Z2804⟩,⟨⟨Z400,Z4120,Z400,Z400⟩,(R u57 Z1245 57),(R u57 Z2067 57),(R u121 Z2944 121)⟩,⟨(R (R (R u12 Z586 12) u28 28) u140 140),Z1533,(R u110 Z2367 110),Z3353⟩,⟨(R Z904 u20 20),(R Z1658 u92 92),Z2579,Z3868⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4054,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1140 21),(R u110 (R u101 Z1936 101) 110),Z2849⟩,⟨⟨(R u65 Z450 65),(R Z4139 u62 62),(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R u121 Z3150 121)⟩,⟨Z699,Z1552,Z2385,Z3505⟩,⟨Z954,(R u100 Z1749 100),Z2640,Z3917⟩⟩,⟨⟨⟨Z173,Z4072,Z173,Z173⟩,Z1180,(R u101 Z1996 101),Z2886⟩,⟨⟨Z484,(R Z4159 u62 62),Z484,Z484⟩,(R Z1388 u92 92),Z2201,Z3247⟩,⟨(R u15 Z780 15),(R u15 Z1572 15),Z2411,Z3613⟩,⟨(R Z988 u81 81),(R u100 Z1797 100),Z2680,(R Z3959 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4021 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u100 Z1868 100),(R Z2777 u62 62)⟩,⟨⟨Z336,Z4095,Z336,Z336⟩,Z1222,Z2045,(R u57 Z2927 57)⟩,⟨(R u12 Z521 12),Z1503,(R (R Z2299 u46 46) u173 173),(R Z3316 u124 124)⟩,⟨Z819,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u57 Z2490 57),Z3696⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4040,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1104 85),(R u101 Z1901 101),Z2813⟩,⟨⟨Z404,Z4125,Z404,Z404⟩,(R u121 Z1265 121),(R u57 Z2080 57),(R u121 Z3038 121)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1539,(R u110 Z2371 110),Z3378⟩,⟨Z922,(R u37 (R u1 Z1677 1) 37),(R Z2592 u122 122),Z3901⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4058,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1144 21),Z1958,Z2854⟩,⟨⟨(R u12 Z462 12),Z4143,(R u12 Z462 12),(R u12 Z462 12)⟩,(R (R Z1338 u92 92) u122 122),(R u110 Z2148 110),Z3199⟩,⟨(R u15 Z727 15),Z1557,(R u15 Z2389 15),Z3521⟩,⟨(R Z959 u20 20),(R u100 Z1753 100),Z2644,Z3945⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4077 u62 62),(R u100 Z180 100),(R u100 Z180 100)⟩,Z1192,(R u101 Z2000 101),Z2894⟩,⟨⟨Z502,Z4164,Z502,Z502⟩,(R Z1392 u92 92),Z2217,Z3260⟩,⟨(R u15 (R u12 Z784 12) 15),Z1584,Z2420,Z3639⟩,⟨Z1021,(R u100 Z1801 100),(R u100 Z2689 100),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4026 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1066 85),(R u37 Z1875 37),Z2792⟩,⟨⟨Z353,Z4101,Z353,Z353⟩,Z1226,(R u100 Z2050 100),(R u121 Z2936 121)⟩,⟨(R u15 Z531 15),Z1514,(R u101 Z2320 101),Z3321⟩,⟨(R (R Z826 u76 76) u79 79),Z1641,Z2541,Z3774⟩⟩,⟨⟨⟨Z88,Z4044,Z88,Z88⟩,(R u85 Z1109 85),(R u37 Z1908 37),Z2824⟩,⟨⟨(R u1 Z414 1),Z4129,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u121 Z1277 121),(R u121 Z2100 121),Z3105⟩,⟨(R (R Z666 u69 69) u79 79),Z1543,(R u110 Z2375 110),Z3489⟩,⟨Z926,(R u101 (R u65 Z1703 65) 101),Z2607,Z3907⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4063 u62 62),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1158 85),(R u37 Z1969 37),Z2859⟩,⟨⟨(R u12 Z471 12),Z4148,(R u12 Z471 12),(R u12 Z471 12)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2167 u122 122),Z3211⟩,⟨(R u15 Z734 15),(R u15 Z1561 15),Z2394,Z3545⟩,⟨Z970,Z1763,Z2648,Z3950⟩⟩,⟨⟨⟨Z258,Z4083,Z258,Z258⟩,Z1202,Z2020,Z2903⟩,⟨(R Z506 u76 76),(R u21 Z1452 21),Z2221,Z3292⟩,⟨(R u12 Z788 12),Z1597,Z2435,Z3645⟩,⟨Z1034,(R u100 Z1847 100),(R u37 (R u21 Z2710 21) 37),Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4009,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1040 u92 92),(R u100 Z1853 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z287,Z4088,Z287,Z287⟩,Z1214,Z2031,Z2909⟩,⟨(R u15 (R u12 Z513 12) 15),(R u85 Z1482 85),(R u100 Z2260 100),Z3300⟩,⟨Z793,Z1608,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3663⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4032 u20 20) u62 62),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1077 21),(R u101 Z1890 101),Z2797⟩,⟨⟨(R Z376 u136 136),Z4117,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1235,(R u100 Z2056 100),(R u121 Z2941 121)⟩,⟨(R (R Z560 u76 76) u79 79),Z1529,(R u110 Z2362 110),Z3328⟩,⟨Z883,(R Z1655 u92 92),(R (R Z2562 u58 58) u178 178),Z3825⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4050,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1130 21),(R u101 Z1932 101),Z2840⟩,⟨⟨(R u65 Z443 65),Z4135,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2117,(R u121 Z3138 121)⟩,⟨(R (R Z694 u46 46) u142 142),Z1549,(R u110 Z2381 110),Z3500⟩,⟨(R Z933 u81 81),Z1732,(R (R Z2619 u59 59) u179 179),Z3912⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4069,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u85 Z1169 85),(R u101 Z1986 101),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z477,Z4154,Z477,Z477⟩,Z1381,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R u15 Z749 15) u143 143),(R u15 Z1569 15),(R u15 Z2401 15),Z3560⟩,⟨Z982,(R Z1787 u36 36),(R u100 Z2676 100),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4018 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1050 21),(R u100 Z1865 100),Z2765⟩,⟨⟨(R Z295 u69 69),Z4092,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1219,(R u100 Z2042 100),(R u57 Z2924 57)⟩,⟨(R u15 (R u12 Z518 12) 15),Z1496,(R u37 Z2290 37),Z3310⟩,⟨Z797,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u110 Z2477 110),Z3670⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4036,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1083 21),(R u101 Z1895 101),Z2806⟩,⟨⟨Z401,(R Z4122 u62 62),Z401,Z401⟩,(R u57 Z1248 57),(R u57 Z2070 57),(R (R u121 Z2945 121) u122 122)⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),Z1536,(R u110 Z2368 110),Z3357⟩,⟨(R Z906 u20 20),Z1659,(R Z2588 u122 122),Z3896⟩⟩,⟨⟨⟨(R Z113 u131 131),Z4055,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u21 Z1141 21),(R u101 Z1937 101),Z2850⟩,⟨⟨Z455,Z4140,Z455,Z455⟩,Z1331,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3155⟩,⟨(R u110 Z710 110),Z1553,(R u15 Z2386 15),Z3506⟩,⟨Z956,(R u100 Z1750 100),Z2641,Z3941⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4073,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1182,(R u101 Z1997 101),Z2888⟩,⟨⟨Z491,Z4160,Z491,Z491⟩,(R Z1389 u92 92),Z2203,Z3257⟩,⟨(R u15 Z781 15),(R u15 Z1573 15),Z2413,Z3632⟩,⟨Z1016,(R u100 Z1798 100),(R u100 Z2683 100),Z3960⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z4023 u20 20),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1060 85),(R u100 Z1869 100),(R Z2778 u62 62)⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4096,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,Z1223,Z2046,(R u57 Z2928 57)⟩,⟨(R u12 Z522 12),Z1506,(R u110 (R u101 Z2304 101) 110),Z3317⟩,⟨Z823,Z1634,Z2511,Z3703⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4041,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1106 85),(R u101 (R Z1904 u69 69) 101),Z2814⟩,⟨⟨Z405,Z4126,Z405,Z405⟩,(R u121 Z1268 121),Z2086,(R u121 Z3039 121)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1540,(R u110 Z2372 110),Z3417⟩,⟨Z923,(R u37 (R u1 Z1678 1) 37),(R Z2593 u122 122),Z3902⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4059,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1154 u151 151),(R u37 Z1959 37),Z2855⟩,⟨⟨(R u12 Z463 12),Z4144,(R u12 Z463 12),(R u12 Z463 12)⟩,(R Z1339 u122 122),Z2152,(R u110 Z3200 110)⟩,⟨(R u15 Z731 15),Z1558,Z2390,Z3522⟩,⟨Z967,(R u100 Z1754 100),Z2645,Z3946⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4078,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1196,Z2009,Z2900⟩,⟨⟨Z503,(R Z4167 u62 62),Z503,Z503⟩,Z1393,Z2218,Z3261⟩,⟨(R u15 Z785 15),Z1586,Z2425,Z3641⟩,⟨Z1022,Z1808,(R u100 Z2692 100),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4027 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1068 85),(R u37 Z1876 37),Z2793⟩,⟨⟨Z370,Z4102,Z370,Z370⟩,Z1227,Z2051,(R u121 Z2937 121)⟩,⟨Z532,Z1517,(R u110 Z2356 110),Z3322⟩,⟨(R u21 (R u1 Z836 1) 21),Z1646,Z2548,Z3810⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4045,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1111 85),(R u37 Z1909 37),Z2830⟩,⟨⟨(R u1 Z415 1),(R Z4131 u62 62),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u121 Z1280 121),(R u121 Z2102 121),(R u57 Z3117 57)⟩,⟨(R (R Z668 u69 69) u79 79),Z1544,(R u110 Z2377 110),Z3491⟩,⟨Z927,(R u101 (R u65 Z1704 65) 101),Z2613,Z3908⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4064,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1159 85),(R u37 Z1970 37),Z2862⟩,⟨⟨(R u12 Z472 12),Z4149,(R u12 Z472 12),(R u12 Z472 12)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2170,Z3226⟩,⟨(R u15 Z737 15),Z1562,(R u15 Z2395 15),Z3546⟩,⟨Z971,Z1765,(R u60 Z2649 60),Z3951⟩⟩,⟨⟨⟨Z262,Z4084,Z262,Z262⟩,(R Z1203 u20 20),Z2021,Z2905⟩,⟨(R Z507 u76 76),(R u21 Z1456 21),Z2222,Z3293⟩,⟨(R u12 Z789 12),(R Z1600 u79 79),Z2444,Z3647⟩,⟨(R Z1036 u92 92),(R u100 Z1848 100),(R u37 (R u21 Z2716 21) 37),Z3999⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
