import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2722852 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 15906250925) (lf 1761367) (lf 3506497)) (node (lf 7674638256168252833928) (lf 1396149973036711958) (lf 53332690034775) (lf 3187075)) (node (lf 118207768879239) (lf 35738356260913) (lf 909359) (lf 118207768879239)) (node (lf 10805813401) (lf 14832738501) (lf 141304224555201) (lf 10805813401))) (node (node (lf 10000375941) (lf 12819243183) (lf 14564384921) (lf 3375445)) (node (lf 15944596496389) (lf 16845856923) (lf 1585320401323032608) (lf 100065759117336)) (node (lf 1261025489527668744) (lf 1153027620231151792) (lf 1666398938913718322) (lf 1261025489527668744)) (node (lf 1351717) (lf 13893165199) (lf 3547567) (lf 1351717))) (node (node (lf 13355835527) (lf 106114751766673) (lf 53332555816989) (lf 3318163)) (node (lf 99516339626131) (lf 68723570745373) (lf 1603340847750594628) (lf 105565330604086)) (node (lf 85837127663781805736280084) (lf 116561924366468) (lf 16577798361) (lf 85837127663781805736280084)) (node (lf 3691307015) (lf 123709085556881) (lf 3522845) (lf 3691307015))) (node (node (lf 684626317392527492) (lf 29140480991253) (lf 123709890978005) (lf 3457383)) (node (lf 1237015) (lf 139100905906333) (lf 1908965) (lf 125358687682646)) (node (lf 999887088542466190) (lf 1477224662940811272) (lf 1711436586065690716) (lf 999887088542466190)) (node (lf 1044931881714614408) (lf 1744981) (lf 3424565) (lf 1044931881714614408)))) (node (node (node (lf 9798992004) (lf 12684992653) (lf 1540278906820018198) (lf 3342661)) (node (lf 10134659219) (lf 855784546461073558) (lf 123710025195735) (lf 3416479)) (node (lf 12282159239) (lf 1441187619047702560) (lf 7449976881) (lf 12282159239)) (node (lf 10805780625) (lf 15906480269) (lf 3187075) (lf 10805780625))) (node (node (lf 13221798021) (lf 12819226767) (lf 15101272217) (lf 3490133)) (node (lf 46730922074117) (lf 35738222026781) (lf 141302345474265) (lf 138548666662936)) (node (lf 972865490711134344) (lf 1613893) (lf 2023603) (lf 972865490711134344)) (node (lf 1315106069726666756) (lf 6510223439) (lf 3178773) (lf 1315106069726666756))) (node (node (lf 7305658333200028598407) (lf 3959857203) (lf 53332555767885) (lf 3473761)) (node (lf 99516339658901) (lf 103916399665309) (lf 130307766132933) (lf 138550679928886)) (node (lf 6936696433977169445004) (lf 647239) (lf 17181884632) (lf 6936696433977169445004)) (node (lf 12282290311) (lf 123159329734800) (lf 3211559) (lf 12282290311))) (node (node (lf 112710479126669) (lf 1387137825643986964) (lf 139103053766813) (lf 3285391)) (node (lf 47830433718279) (lf 35738356244535) (lf 8389501005) (lf 1835104)) (node (lf 999903581216882830) (lf 181425459019852) (lf 1711436585126035516) (lf 999903581216882830)) (node (lf 163831125229612) (lf 1531270608053633044) (lf 3359031) (lf 163831125229612)))) (node (node (node (lf 4630585349) (lf 1433647) (lf 9076798002144061571222) (lf 3457353)) (node (lf 12013756563) (lf 1107989974220062870) (lf 14967070935) (lf 3539325)) (node (lf 7896026202252887867526) (lf 106115691421857) (lf 202317522141232) (lf 7896026202252887867526)) (node (lf 15101075617) (lf 6376005711) (lf 3260675) (lf 15101075617))) (node (node (lf 4764803079) (lf 35737416605713) (lf 8255135771) (lf 3473751)) (node (lf 46732801187861) (lf 35738221977645) (lf 8302034753247350751392) (lf 116558702215196)) (node (lf 12550643867) (lf 6778691653) (lf 1859795) (lf 12550643867)) (node (lf 12148056197) (lf 663629) (lf 3408153) (lf 12148056197))) (node (node (lf 1677860873) (lf 12282405043) (lf 53332555702301) (lf 3375461)) (node (lf 117110136316053) (lf 106115557138589) (lf 1062977070778040484) (lf 123158187999296)) (node (lf 8117414155484147122316) (lf 5839118407) (lf 8389615707) (lf 8117414155484147122316)) (node (lf 15637733541) (lf 5704933395) (lf 3162411) (lf 15637733541))) (node (node (lf 11745239183) (lf 103915996881045) (lf 139103322218653) (lf 3457393)) (node (lf 10256632912558071889926) (lf 106115691405495) (lf 68726792429613) (lf 10256632912558071889926)) (node (lf 53328528777241) (lf 14631420108) (lf 141304224522429) (lf 53328528777241)) (node (lf 1417261) (lf 121510599237829) (lf 3506487) (lf 1417261)))) (node (node (node (lf 9463472261) (lf 4228243495) (lf 123709622509781) (lf 3244363)) (node (lf 15944596496403) (lf 12819341499) (lf 53332690051105) (lf 105562780467216)) (node (lf 10330320810210796666888) (lf 141300197728433) (lf 1007667) (lf 10330320810210796666888)) (node (lf 123708011454621) (lf 14027448519) (lf 3416479) (lf 123708011454621))) (node (node (lf 10134560903) (lf 11879702673) (lf 9224371956933029675162) (lf 3342685)) (node (lf 83418980840616371454885892) (lf 68723839311917) (lf 827491) (lf 138548935098396)) (node (lf 1286173) (lf 11953940565911115702276) (lf 2023639) (lf 1286173)) (node (lf 125906229436549) (lf 6510223377) (lf 3522841) (lf 125906229436549))) (node (node (lf 10268778631) (lf 12282388627) (lf 68725718556701) (lf 3506533)) (node (lf 117110136283269) (lf 139101174472861) (lf 196819964149798) (lf 117661971955796)) (node (lf 12819112087) (lf 14362927238) (lf 138555311210682) (lf 12819112087)) (node (lf 15637815461) (lf 14698586323) (lf 3309867) (lf 15637815461))) (node (node (lf 7674566190327676371080) (lf 103366241058964) (lf 139103053652125) (lf 3359091)) (node (lf 10268893319) (lf 12953575599) (lf 139104127393965) (lf 10268893319)) (node (lf 35736342700049) (lf 7315628109) (lf 1139548160517701820) (lf 35736342700049)) (node (lf 4094009381) (lf 990910679573217428) (lf 3350935) (lf 4094009381))))) (node (node (node (node (lf 1106053) (lf 12684992677) (lf 52232641372183) (lf 3522881)) (node (lf 1204243) (lf 1396146124410372118) (lf 53332690001999) (lf 3219847)) (node (lf 118209782161559) (lf 35738356260897) (lf 7449731119) (lf 118209782161559)) (node (lf 10805813393) (lf 15906480325) (lf 17248821441) (lf 10805813393))) (node (node (lf 11074117765) (lf 12819226791) (lf 15101272277) (lf 3391829)) (node (lf 29139004497941) (lf 9224227824150620029082) (lf 141302345490653) (lf 105563317338136)) (node (lf 720660063086346376) (lf 1153027620231151776) (lf 2056439) (lf 720660063086346376)) (node (lf 55528894341157) (lf 16040845519) (lf 3383707) (lf 55528894341157))) (node (node (lf 11208417415) (lf 12953460881) (lf 68725718605909) (lf 3375457)) (node (lf 117108525670547) (lf 106115557187765) (lf 1603340847750594596) (lf 116560447045686)) (node (lf 85837127663781805736230924) (lf 125358017388676) (lf 17248887001) (lf 85837127663781805736230924)) (node (lf 1324087980348203014) (lf 123159329751244) (lf 3178789) (lf 1324087980348203014))) (node (node (lf 86321394720901) (lf 11363464594523139899412) (lf 123709890977949) (lf 3506535)) (node (lf 30238247673875) (lf 9298023808194401697964) (lf 1941613) (lf 1753174)) (node (lf 999903581619568790) (lf 180324605132808) (lf 1711436586065690684) (lf 999903581619568790)) (node (lf 127554490237064) (lf 51132995510293) (lf 3473717) (lf 127554490237064)))) (node (node (node (lf 1089541) (lf 15906349229) (lf 1540282755446259734) (lf 3375433)) (node (lf 10403094675) (lf 1107989974220161190) (lf 15101321435) (lf 3441021)) (node (lf 14429642887) (lf 11806208975238779502624) (lf 7315529777) (lf 14429642887)) (node (lf 12953329817) (lf 8707854109071898083468) (lf 3195139) (lf 12953329817))) (node (node (lf 1105927) (lf 8781505959783715618958) (lf 1008925627905638552) (lf 3539285)) (node (lf 46732801155093) (lf 68723839311931) (lf 141302345474209) (lf 1245208)) (node (lf 972865490711117960) (lf 5704884293) (lf 2056419) (lf 972865490711117960)) (node (lf 12148121765) (lf 663631) (lf 3277077) (lf 12148121765))) (node (node (lf 1122313) (lf 3557187603) (lf 68725987057749) (lf 3490145)) (node (lf 117108525703317) (lf 139100906021045) (lf 128108474179749) (lf 1490998)) (node (lf 8117288054694580748428) (lf 712775) (lf 16510681304) (lf 8117288054694580748428)) (node (lf 100067236438150) (lf 1728595) (lf 3227943) (lf 100067236438150))) (node (node (lf 774704907479523460) (lf 11363464594523139899412) (lf 139103322218709) (lf 3375473)) (node (lf 47832447000599) (lf 35738356211759) (lf 8389500973) (lf 138553766936676)) (node (lf 1318945) (lf 1695949) (lf 141304224768189) (lf 1318945)) (node (lf 1433773) (lf 12544200348022960848916) (lf 3408183) (lf 1433773)))) (node (node (node (lf 2483134469) (lf 3288719399) (lf 9076770979996205891734) (lf 3490121)) (node (lf 14161240211) (lf 4228358203) (lf 14967038159) (lf 3383707)) (node (lf 1253401) (lf 141300197744829) (lf 202317387923504) (lf 1253401)) (node (lf 106113677893785) (lf 6375989319) (lf 3293443) (lf 106113677893785))) (node (node (lf 2617434119) (lf 4362477613) (lf 14967087323) (lf 3490135)) (node (lf 46732801122309) (lf 35738221977629) (lf 9445746397716005191840) (lf 117658213859356)) (node (lf 14698127515) (lf 5704818693) (lf 1859763) (lf 14698127515)) (node (lf 15369412773) (lf 6510223437) (lf 3424537) (lf 15369412773))) (node (node (lf 9739988966106397196292) (lf 12550840499) (lf 68725987057693) (lf 3391845)) (node (lf 99516339626117) (lf 139101174472885) (lf 1044961022799544484) (lf 125357211287616)) (node (lf 8117414157133615890572) (lf 5839052807) (lf 8389615675) (lf 8117414157133615890572)) (node (lf 15637815463) (lf 6107619411) (lf 3195179) (lf 15637815463))) (node (node (lf 13892968591) (lf 103366241173668) (lf 139103053717709) (lf 3482023)) (node (lf 10268893331) (lf 12953575611) (lf 13429788191944442740780) (lf 10268893331)) (node (lf 35736342732817) (lf 5436448837) (lf 1153060609606910172) (lf 35736342732817)) (node (lf 3288703013) (lf 121510599237781) (lf 3522871) (lf 3288703013)))) (node (node (node (lf 10000343173) (lf 7449468967) (lf 14564384981) (lf 3260747)) (node (lf 29138736029715) (lf 12685107355) (lf 1585320401457348688) (lf 123154966773776)) (node (lf 1261025489527685140) (lf 141300197728417) (lf 811091) (lf 1261025489527685140)) (node (lf 123705863905425) (lf 14966989007) (lf 3449251) (lf 123705863905425))) (node (node (lf 11208302727) (lf 106114751783057) (lf 1810525) (lf 3211615)) (node (lf 86321931657363) (lf 68723839311901) (lf 1868003) (lf 1277980)) (node (lf 51129505521685) (lf 125908377247941) (lf 2023607) (lf 51129505521685)) (node (lf 1026919682631049348) (lf 663569) (lf 3277083) (lf 1026919682631049348))) (node (node (lf 9731907717) (lf 12550824083) (lf 68725718491165) (lf 3539301)) (node (lf 6641530511650192507012) (lf 103915996946589) (lf 196819158614054) (lf 138552693194836)) (node (lf 14966841505) (lf 4765294601) (lf 2072701) (lf 14966841505)) (node (lf 15637717129) (lf 14295916691) (lf 3326251) (lf 15637717129))) (node (node (lf 7674638247921714299016) (lf 1499191) (lf 9298167940976811344076) (lf 3391859)) (node (lf 12282175639) (lf 12819325111) (lf 130307430383788) (lf 12282175639)) (node (lf 53328528744465) (lf 14027432133) (lf 1153060608667254972) (lf 53328528744465)) (node (lf 7315234853) (lf 972894631594852500) (lf 3375425) (lf 7315234853))))) (node (node (node (node (lf 1204357) (lf 11611185293) (lf 1540282755446358086) (lf 3547567)) (node (lf 1543675923) (lf 11437260579116744491030) (lf 1576312652513886286) (lf 3375485)) (node (lf 12282159251) (lf 35738356162593) (lf 1958094) (lf 12282159251)) (node (lf 12953329821) (lf 15906611405) (lf 141304157438144) (lf 12953329821))) (node (node (lf 11074183301) (lf 11745419407) (lf 123709622493337) (lf 3424597)) (node (lf 46731190542357) (lf 1548349) (lf 141302345490649) (lf 123155503644696)) (node (lf 972865490711134356) (lf 1153027620231053472) (lf 2023651) (lf 972865490711134356)) (node (lf 55528894275589) (lf 8781650092566125265038) (lf 3211529) (lf 55528894275589))) (node (node (lf 13355901063) (lf 1466419) (lf 51133398294557) (lf 3408225)) (node (lf 117110136283283) (lf 106115557187741) (lf 1603336999258325028) (lf 123157516910646)) (node (lf 103914654638229) (lf 1630279) (lf 140753999036632) (lf 103914654638229)) (node (lf 12282355879) (lf 114912791199888) (lf 3195173) (lf 12282355879))) (node (node (lf 95117487743109) (lf 1387141674136125476) (lf 139103053766869) (lf 3539303)) (node (lf 47830433718291) (lf 9298023808194401632412) (lf 8389501029) (lf 125359358771296)) (node (lf 999903581619568782) (lf 180325276237832) (lf 1711436586065559612) (lf 999903581619568782)) (node (lf 127555161342088) (lf 1531274456545771588) (lf 3506485) (lf 127555161342088)))) (node (node (node (lf 1409359877) (lf 15906218125) (lf 9076798002144061571270) (lf 3408201)) (node (lf 12013707411) (lf 1107989974220161174) (lf 15101321431) (lf 3473789)) (node (lf 14429905047) (lf 1441187619047604256) (lf 202317522370640) (lf 14429905047)) (node (lf 15100813465) (lf 1695823) (lf 3227907) (lf 15100813465))) (node (node (lf 1543577607) (lf 1450033) (lf 6376104027) (lf 3359063)) (node (lf 29139004465157) (lf 68723570860085) (lf 141302345441489) (lf 100066027552796)) (node (lf 1270064576834265106) (lf 6778626117) (lf 2056403) (lf 1270064576834265106)) (node (lf 11611185285) (lf 6510223439) (lf 3211543) (lf 11611185285))) (node (node (lf 1677795335) (lf 3959873587) (lf 53332555767837) (lf 3514795)) (node (lf 99516071190661) (lf 139100906021021) (lf 130307497435301) (lf 116561118134336)) (node (lf 8117414157133615939732) (lf 5839052807) (lf 17181769944) (lf 8117414157133615939732)) (node (lf 11879637157) (lf 5839167571) (lf 3309863) (lf 11879637157))) (node (node (lf 918828891648401540) (lf 1387141674136010772) (lf 123709890928797) (lf 3408241)) (node (lf 47832446984211) (lf 1432179870104240174) (lf 7315497005) (lf 1867876)) (node (lf 18143888220177) (lf 1794253) (lf 139105067180221) (lf 18143888220177)) (node (lf 1532079) (lf 1531274456545656852) (lf 3424567) (lf 1532079)))) (node (node (node (lf 2483200005) (lf 4228259887) (lf 9076798002144061472918) (lf 3539273)) (node (lf 7748434236364146507923) (lf 4228341787) (lf 1843297) (lf 83572547584016)) (node (lf 13745439023113) (lf 141300197744817) (lf 1007715) (lf 13745439023113)) (node (lf 123705863938201) (lf 7449731143) (lf 3326211) (lf 123705863938201))) (node (node (lf 4764917767) (lf 4362477585) (lf 14698569883) (lf 3539287)) (node (lf 83417800140907063963435012) (lf 68723839311925) (lf 9445746396616225063072) (lf 123155772080156)) (node (lf 12550627475) (lf 6778560517) (lf 1728691) (lf 12550627475)) (node (lf 15369281669) (lf 53331750395921) (lf 3473689) (lf 15369281669))) (node (node (lf 84122371432583) (lf 12148170899) (lf 68725718556749) (lf 3424613)) (node (lf 117108525670533) (lf 106115557073053) (lf 1062977070777794724) (lf 138551351017536)) (node (lf 10805797015) (lf 14362984647) (lf 16980599003) (lf 10805797015)) (node (lf 15637733513) (lf 5839151123) (lf 3244331) (lf 15637733513))) (node (node (lf 927837190414786694) (lf 103366241173652) (lf 121510330736797) (lf 3506545)) (node (lf 100615582834835) (lf 106115691372719) (lf 139104127590605) (lf 100615582834835)) (node (lf 53328528777233) (lf 6241787981) (lf 1153060609606910140) (lf 53328528777233)) (node (lf 4094042157) (lf 119311307415701) (lf 3211583) (lf 4094042157)))) (node (node (node (lf 11074084997) (lf 7449600047) (lf 119311441764505) (lf 3293515)) (node (lf 46730922074131) (lf 16845889723) (lf 1585320401457348640) (lf 1179664)) (node (lf 1261021641035644936) (lf 141300197630113) (lf 811059) (lf 1261021641035644936)) (node (lf 123708011454617) (lf 14027448463) (lf 3482023) (lf 123708011454617))) (node (node (lf 13355786375) (lf 12953460909) (lf 53332555817045) (lf 3244383)) (node (lf 99516071190675) (lf 68723570810925) (lf 1876069) (lf 125356405981236)) (node (lf 51131384569877) (lf 117111747289221) (lf 16577650871) (lf 51131384569877)) (node (lf 1368103) (lf 6510223377) (lf 3293467) (lf 1368103))) (node (node (lf 10268778629) (lf 837769598330101906) (lf 105181121531399715726917660) (lf 3359079)) (node (lf 7822122132367603810436) (lf 139100905971885) (lf 196819963920422) (lf 1736788)) (node (lf 10403111055) (lf 5436399625) (lf 68727732019293) (lf 10403111055)) (node (lf 96768164659336) (lf 14698602707) (lf 3375413) (lf 96768164659336))) (node (node (lf 7674638256168252850316) (lf 34638307581975) (lf 8265136760400524181660) (lf 3252619)) (node (lf 14429659287) (lf 12819292335) (lf 138554371571884) (lf 14429659287)) (node (lf 53330676293657) (lf 14832771277) (lf 17249050849) (lf 53330676293657)) (node (lf 11879686309) (lf 990909030104334484) (lf 3408193) (lf 11879686309))))) (node (node (node (node (lf 1204359) (lf 15906218149) (lf 1540282755446358038) (lf 3227973)) (node (lf 1812127763) (lf 105015642742935) (lf 1576312102422495310) (lf 3391869)) (node (lf 14429642899) (lf 1441187619047702576) (lf 7449976913) (lf 14429642899)) (node (lf 15100813469) (lf 14832738445) (lf 3162371) (lf 15100813469))) (node (node (lf 13221666949) (lf 16040452263) (lf 14564368537) (lf 3473749)) (node (lf 29138736029701) (lf 35738222026805) (lf 141302345490593) (lf 125354526933016)) (node (lf 972861642219094152) (lf 1153027620096835744) (lf 2023635) (lf 972861642219094152)) (node (lf 1315079681447600132) (lf 1712209) (lf 3326217) (lf 1315079681447600132))) (node (node (lf 13356032135) (lf 3691421747) (lf 68725718605853) (lf 3440993)) (node (lf 86321931657349) (lf 139101174472891) (lf 1603340847750348836) (lf 125356540198966)) (node (lf 103914386137229) (lf 5839118407) (lf 17181884648) (lf 103914386137229)) (node (lf 11745419399) (lf 123159329751184) (lf 3227941) (lf 11745419399))) (node (node (lf 95118293082253) (lf 1387141674136125460) (lf 121510733455517) (lf 3342701)) (node (lf 30238247673863) (lf 1564735) (lf 7315693645) (lf 138553498501216)) (node (lf 999903581619536014) (lf 180325276221448) (lf 14020088513050138345532) (lf 999903581619536014)) (node (lf 127555161325704) (lf 1531274456545771540) (lf 3522869) (lf 127555161325704)))) (node (node (node (lf 2483101701) (lf 8707709976289488437388) (lf 8191327264458147414166) (lf 3424585)) (node (lf 14161191059) (lf 1107986125593821334) (lf 15101321423) (lf 3506557)) (node (lf 118209782145159) (lf 1441187618913386528) (lf 202317522370608) (lf 118209782145159)) (node (lf 12953329809) (lf 5436465223) (lf 3252619) (lf 12953329809))) (node (node (lf 2617319431) (lf 4362477615) (lf 8255168603) (lf 3408215)) (node (lf 46731190509573) (lf 68723570860061) (lf 141302345441441) (lf 105563585773596)) (node (lf 10537361555) (lf 5167947781) (lf 2056371) (lf 10537361555)) (node (lf 15369347237) (lf 6510223437) (lf 3375385) (lf 15369347237))) (node (node (lf 1677795333) (lf 3691405331) (lf 68725987057741) (lf 3539297)) (node (lf 117108257235077) (lf 106115557138605) (lf 1062977070778040516) (lf 117660629778496)) (node (lf 8117414157133615939724) (lf 581639) (lf 2056315) (lf 8117414157133615939724)) (node (lf 11208532105) (lf 6107603027) (lf 3326247) (lf 11208532105))) (node (node (lf 9731956871) (lf 99517816152213) (lf 123709890863261) (lf 3441009)) (node (lf 47832446984199) (lf 1432179320012849198) (lf 68726792429645) (lf 2064508)) (node (lf 35736342732825) (lf 1794255) (lf 141304224653501) (lf 35736342732825)) (node (lf 12483674284) (lf 119311307530389) (lf 3473719) (lf 12483674284)))) (node (node (node (lf 4630814725) (lf 7449485359) (lf 9076798001593970114710) (lf 3195211)) (node (lf 1220629) (lf 8254873627) (lf 53332690051153) (lf 85771570872336)) (node (lf 18143619751945) (lf 106115557105825) (lf 1007699) (lf 18143619751945)) (node (lf 106113677893777) (lf 7449862223) (lf 3350935) (lf 106113677893777))) (node (node (lf 9597689991) (lf 12953460911) (lf 16846119067) (lf 3277149)) (node (lf 83418980732527781374738436) (lf 35738221912093) (lf 1859683) (lf 125354795368476)) (node (lf 981886983818403986) (lf 55531042086981) (lf 1126035161941164210) (lf 981886983818403986)) (node (lf 99517413499013) (lf 794705) (lf 3490073) (lf 99517413499013))) (node (node (lf 9731907719) (lf 12550856883) (lf 51132995575837) (lf 3457381)) (node (lf 117110136348821) (lf 139101174472877) (lf 196819964149830) (lf 1572928)) (node (lf 10805764239) (lf 13826056326) (lf 16980598971) (lf 10805764239)) (node (lf 11879620745) (lf 14430150867) (lf 3260715) (lf 11879620745))) (node (node (lf 6493974569610265067656) (lf 99517749035156) (lf 139103053717661) (lf 3539313)) (node (lf 118207768879251) (lf 12953575607) (lf 139104127590573) (lf 118207768879251)) (node (lf 53330676293661) (lf 6241755205) (lf 1153060609606779068) (lf 53330676293661)) (node (lf 7315267629) (lf 990910679573217476) (lf 3277119) (lf 7315267629)))) (node (node (node (lf 13221568645) (lf 11879702695) (lf 15101272279) (lf 3342667)) (node (lf 46732801122323) (lf 12550824091) (lf 1585320401457250336) (lf 85772107743256)) (node (lf 1261025489527685128) (lf 869299194305052832) (lf 679987) (lf 1261025489527685128)) (node (lf 8265006124671490523280) (lf 14966972615) (lf 3514795) (lf 8265006124671490523280))) (node (node (lf 11208351879) (lf 11879686289) (lf 68725987057755) (lf 3293535)) (node (lf 117108257235091) (lf 68723570810909) (lf 59930162520101) (lf 1474612)) (node (lf 85835946946058649289785356) (lf 125908377182341) (lf 17249001705) (lf 85835946946058649289785356)) (node (lf 3691372583) (lf 123709085573265) (lf 3391773) (lf 3691372583))) (node (node (lf 10268844169) (lf 1482805) (lf 105181121517887267174711324) (lf 3408231)) (node (lf 7822230218758660702340) (lf 139100905971869) (lf 1612349146315407398) (lf 123159664394326)) (node (lf 855771900466610318) (lf 180325276237892) (lf 68726792364093) (lf 855771900466610318)) (node (lf 127555161342116) (lf 14430134419) (lf 3391797) (lf 127555161342116))) (node (node (lf 7674638256168252850312) (lf 1396149973036711974) (lf 1826911) (lf 3449251)) (node (lf 100615582834823) (lf 1581121) (lf 909391) (lf 100615582834823)) (node (lf 53330676293649) (lf 15906513101) (lf 17249050817) (lf 53330676293649)) (node (lf 12685025453) (lf 990910679573102740) (lf 3440961) (lf 12685025453))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1012378c34b0809 0xa42379c3510906 0x191a144c2890a52 0x9e2148c5b30cfe) (w 0x6de06981b705b6 0x9e237ac2510519 0x101a37bc0d30362 0x8140a446f9879a)) (q (w 0x145c1f246fb8406 0x1a2c31386fd8ac2 0x195432b859b0b3a 0x16762728331098e) (w 0x19b437fc6890ca5 0x91c05582668e03 0x1c16349862c8e07 0x1a4c2f447078c16))) (q (q (w 0x46c14085af0e13 0x1c36055870b848e 0x1914387c6890d0d 0x1c4e24e85610e23) (w 0x162438ac5c30351 0x46a38bc0010b0e 0x1c142d7471981d6 0x1c7628f84068e37)) (q (w 0x1c7e2b9852d07f1 0xf9a390c2470501 0x3e40044723879a 0x149c20a472581e6) (w 0x28c133440f881e 0x1c9e28f82b3082b 0x4a2394c5230ae5 0xbe40f7472b831a)))) (q (q (q (w 0x62c094472d85e6 0x1cc625c84d68e5f 0x18822dfc6890b7d 0x1482399c62d0d26) (w 0x17f233cc5a30cf2 0x15fc36b47358d12 0x185a39cc6ef0e6f 0x1a4c321473b8d06)) (q (w 0x1cfe39983e88e7b 0x127a3a0c67f0bc1 0x18043a1c59f0c96 0x198433986308e8b) (w 0x1d2638485dc8e8f 0x9aa3a5c2f70d95 0xc2c2fe85990bbe 0x1d3e34486228e9b))) (q (q (w 0x138436947518c8a 0x1cf639e862c8ea7 0x188c2cc86450941 0x1d5e39e84048eab) (w 0x18043acc64d0c95 0x1d7639a85de8eb7 0xa5e21882970259 0x9a2218c67f0c49)) (q (w 0x1d7e314859f0bca 0x3c23b0c745061d 0x1c242fd40f18b5a 0x1d8e29482748b5b) (w 0x7ba3b2c1810245 0x6040b04767847a 0x1da6123826882c3 0x1b8a131c24704c5))))) (q (q (q (q (w 0x1a4c335476b8a72 0x34436e466b8cba 0x190430e476d8d7e 0x1dbe0f483690bb2) (w 0xa3a3b8c5390a91 0x14ec2a447738392 0x31412a82748eeb 0x1de60d582788eef)) (q (w 0x176a3bdc2d30aed 0xfe22edc1e90b2e 0x724144477d87ae 0x724024477f85ee) (w 0x1e062ab81ee8093 0x7ba3c1c47707f1 0x1a242ef41fd83fa 0x1e1e32685e48f0b))) (q (q (w 0x1d7c1f447898c52 0x189a3c5c2470ebf 0xfa43c6c6570ce6 0x4bc04a478f898a) (w 0x1e4e06182590f23 0xc3a3cac24504d1 0x1d541f647978eba 0x1e6e32686288f33)) (q (w 0x19723cec2f70519 0x14d4147465d8d26 0x147c1f4479f8a4e 0x17662ec81e88f43) (w 0x3fc3d1c0f50011 0xa0a3d3c6cb0f4b 0x1a2a2f4c5a30bd2 0x19fc34547418e82)))) (q (q (q (w 0x1d063a085648f53 0x144a3d5c75d04cd 0x17ec18447ad8cda 0x1cd639a86868f5f) (w 0x4aa3d8c235061d 0xe0c27e47b3818e 0x1ede3d5830e8f6b 0x183a3dcc43b07ed)) (q (w 0x1ef632387bb8cfe 0x1f0624f87bf86ca 0x16322f6c67f0bd9 0x42ea87c38cfa) (w 0xb2c16e81ee8f8b 0x43e186188597 0x1a1c2b242dd86d2 0x1c442b247c38b32))) (q (q (w 0x9923e4c4a10f8f 0x94413b47cb848e 0x188c344860c8f9b 0x10e23e8c35f0f9f) (w 0x134221cc13308d2 0x91c13f446989ea 0xb3417081ee8fa7 0x1f56012820e859b)) (q (w 0x1ed22cac5970b29 0x13440f384d30402 0x146c26045978366 0x188c32983e50faf) (w 0x80c0f746538b32 0x1bd413b827505f6 0x193431947d984a2 0x7ba3edc5f10c67)))))) (q (q (q (q (q (w 0x2c41f347dd84ae 0x1c4425047df889a 0x1d5e3ab849c8fc3 0x1b1a3f1c3310da5) (w 0xf3420247e589ca 0x99c3ae83088fcf 0x1fa61db84a08ebb 0x1f6c14147eb82fa)) (q (w 0x1fbe116830e8fdb 0x16e23f8c64d0c25 0x1fce09085b98b42 0xc943fac2d50e59) (w 0x127a3fbc185064e 0xcc41f647f9877a 0x1ff619883e48ff7 0xfb43ffc4310d15))) (q (q (w 0x134c27183290ac2 0x145c1f3480189a2 0x167c34586290aca 0x167e2f085e50b36) (w 0x16362c7858d0001 0x147c2cd862507cd 0x167c2b282670d16 0x166e0bd84a08b1f)) (q (w 0x163a2f0c13102c5 0x1b1a312c0ab056a 0x94413946298662 0x17ce2d085f29007) (w 0xd8625087bd06c1 0x53a402c2ff0b09 0x2ac3b448078262 0x20262d085e68ed3)))) (q (q (q (w 0x7a2405c243063d 0xedc2cd47c58f8a 0x68419484d28b37 0x203e2cf8266901b) (w 0xad405588118a32 0xedc1af46258c4a 0x17562ea81e89027 0x158440ac7ff07cd)) (q (w 0x206628a84c0902f 0x7ba30cc61906d1 0xb240f7481b8586 0x1cd42b4481d85b6) (w 0x207e28b85648e6b 0x1664311868707ca 0x208632287e88c47 0x1924338c6730ce1))) (q (q (w 0x209625085131047 0x209e25087bd06bd 0xd7a414c3b70662 0x11343cc482b8662) (w 0x20be1db8798905b 0x20c62ef86890b61 0x19da419c6ff0c19 0x168630185130b42)) (q (w 0x9d241ac02504e9 0x2ac13448378406 0x15ae2b585369073 0x16d4308c6730c21) (w 0x246048825c9077 0xa8a41ec7cf07d1 0xa44250483f8262 0x13dc26848418242))))) (q (q (q (q (w 0x5f40b886ae9087 0x211e3a785b0908b 0x2424c44907c9 0x17722c3c5890b0e) (w 0x1c6c20445898e0a 0x1c6e1e680eb0e32 0x46a3f6c7ed0811 0xc7a425c3e7108e)) (q (w 0x18b4204484d831e 0x168e1f386210b46 0x17fc2d9c67f0b65 0x1ab2428c11b109f) (w 0x13c0904853889a 0x215e19f84d290ab 0x48242cc51f0811 0x106c2a5485b814e))) (q (q (w 0x99c28c856490bb 0x16662cc85df0d0e 0x46c2db878704cd 0x102c39e849e8bbf) (w 0x1e1e41d811e8d0f 0xffa42fc2450519 0x30c3c84861867e 0x1e4e1ed87928f23)) (q (w 0x1282431c4270a95 0xedc343475b8eb6 0x219e210854a90cb 0xf3422687550fbd) (w 0xafc058880e8eab 0x21a60258364901f 0x21ae095805f0d39 0x1042436c4e50ac1)))) (q (q (q (w 0xa7c29b486f87ae 0x1cf424d42a18542 0xda439d863a90e3 0xa6c171473b890e) (w 0x1d6112807485c7 0xc3a439c2350615 0x1284325864d0c02 0xa143ed84088c97)) (q (w 0x206e167881a850b 0x99a43ac20305c9 0x10a42a547498e92 0x15a43ff83e490ef) (w 0x214418748798662 0x21ee1eb83fa90a3 0x1942407c459101d 0x147426146938d26))) (q (q (w 0x19fc2f3865504d2 0x179e348868b0c0a 0x116439187ff0ac9 0x135a43ec2bf0162) (w 0x1dc243fc4090a36 0xeec1b24771883e 0x220e22c83e69103 0x1dc2442c4230a91)) (q (w 0x1ea432a47718b06 0x94441a88028f53 0xf74244840c906b 0x22263268662910f) (w 0x222e16282d503dd 0x1592446c7e307d1 0x1d1c2044815902a 0x2224309488f89ba))))))) (q (q (q (q (q (q (w 0x22260d082788c27 0x136a448c83306c5 0x1c1c1b148938a36 0x19be33f866e912b) (w 0x168a44bc03b0251 0x222a2d1c3cd0696 0x2266192832705ea 0xfac2b3c7ff0acd)) (q (w 0x195244dc33709de 0x1e3426046558cfe 0x198633986608cff 0x158a3c6c4590b45) (w 0x19cc32b489d89ca 0x4a400d81248caf 0x9d414c88748ce7 0x32413c487584ee))) (q (q (w 0x183e337860e913f 0xc8c19382410e59 0x228644984088cdf 0x9e2451c41910dd) (w 0x2222452c01b003a 0x1a4c3164889812e 0xd2c1988409098a 0x8840fe462d8972)) (q (w 0x1a4e06883fa83fb 0x9da453c53304e5 0x165400048a98a66 0x22ae1a584dc8b2b) (w 0x1592456c07102cd 0x7b417248af88b2 0x22ce0dc82769163 0x94437a8223051d)))) (q (q (q (w 0x22de25c84d8916b 0xd8a41bc83704ed 0x181430148b9907a 0xa2411281668c07) (w 0xeec289416785fa 0xd2c25c84da9177 0x1f6645a87d8917b 0x1da45fc5830ee9)) (q (w 0x14da460c03b007e 0x1cb4192408f811e 0xc06e48c38322 0x10c14548c5800e) (w 0x232623583f8918f 0x232e16b82c703dd 0xa22466c0b11105 0xcc437548cf85ee))) (q (q (w 0x1d601f807491a3 0x24237ac53b0de9 0x14ec2a34091853e 0x217629c885c853f) (w 0x19ba3bfc1090efd 0x115444d466f831e 0x164e2c980009137 0x22c5c58b0001)) (q (w 0x17440f440018b22 0x17462e981e88b23 0xda20f4c5d703d1 0x186c1b445d38c2e) (w 0x185e30e83688baf 0x14821b4c61f06d1 0x16da290c6890cf6 0x18142e045b78c9a))))) (q (q (q (q (w 0x164634085908b83 0x162a2e2c6830b89 0x1a0c2e8458b8d06 0x174e34185d28ba3) (w 0x172a2e3c67d0b8d 0x19f430345cb8cfa 0x633480008c0b 0x175a0f4c66903d1)) (q (w 0x19042de45d78cd2 0x181e320863e8b7b 0x185a2c9c6410b25 0x17e42e746178c82) (w 0x169e2fc85a68b9f 0x1ae22cbc4e10b2d 0x1f122fcc2b3056a 0x130a30dc24b0492))) (q (q (w 0x17cc140461d8dfe 0x13ec10585768c3f 0xffc1c1852d0c7f 0x1906235871f07f2) (w 0x6cc326c25504ed 0x8d427288ba8cd3 0x19f619886ec8cf7 0x1a0612881b104ed)) (q (w 0x1e7c341c1c90011 0x18fe31f85728d13 0x99245dc3db0011 0xbd419248d38f2e) (w 0x235e012827291ab 0x1c3c26185150ac1 0xf3c16e48d98dfe 0x2941f643d187a2)))) (q (q (q (w 0x23761db836691b7 0x237e090884707d9 0x13ea470c44d014a 0x15dc1398385040e) (w 0xe1629185290aea 0x1e143a787a104cd 0x15dc10087808f43 0x20442c747818af6)) (q (w 0x14e420d85488b1f 0x90411d81ee9023 0x238e071858c8483 0xda2472c2e7063d) (w 0x15e2473c3ad0766 0xf7421c48e98a5e 0x25221cc5550922 0x4bc12a83df020e))) (q (q (w 0x93c14040958182 0xf92475c0e3049f 0x42d548ed887a 0x16ae01483428003) (w 0x164a307c60f06cd 0x19c03b48ef8132 0xecc25048f180de 0x238e07388e28767)) (q (w 0x1282479c4e50981 0x7a42fb48f58896 0x1592149c29305da 0x17de15782ed8aa6) (w 0xbb20fac1f50ad1 0x20642b048f78556 0x600080b891f3 0x22da01ac03509b5)))))) (q (q (q (q (q (w 0x135a05cc2170426 0xd245bc393072e 0x12e426040338066 0x27404c845e806b) (w 0x18642eb858d0c6e 0x23ee1bc84c08133 0x158a47ec4e30ae5 0xa400448199032)) (q (w 0x24061dc836691ff 0x46a0fac1f703e9 0x1ef41b349038b6e 0x1efc2504367893e) (w 0x1efe1e783e48f7b 0x15e2427c84f0241 0xcd41b149058aae 0x24261968368920f))) (q (q (w 0x136a3d4c7a90981 0xb9c190490b8cbe 0xfec1c08342921b 0x14062890f87f2) (w 0x244e21d814e9223 0x121a48ac5f30cc9 0xf3c4764487885a 0xf5c20d83f8879f)) (q (w 0x245e1cc83c291db 0x127a48cc197064d 0x1b2248dc1210522 0x1394329491d8896) (w 0xb4413c491f8896 0x17ec38482809243 0x24962a885609247 0xae42758735061d)))) (q (q (q (w 0x235e46b82748e6b 0x1da493c07100f9 0x112c2ce492980de 0x240602889008b3b) (w 0xc32495c0a51105 0x13bc26040b98172 0xe0c1a1492d865a 0xbac0df827e925f)) (q (w 0x238c0e082829263 0x24ce2ec85d50b26 0x6603f801900f9 0x158a03ec1c50515) (w 0x10842a4407f856a 0x15f42a449358a72 0x24e6214853b126f 0x18fa49dc46b07fd))) (q (q (w 0x1f5c1f5493d8992 0x15a434584310caa 0xeec307867a87d7 0x24fe27184d48c1f) (w 0x25063218705080d 0xad427287a90ad1 0x25064a0849c8f53 0x1be24a1c57f0a91)) (q (w 0xef441249458e0a 0x13fc30b4947846a 0x10441cf83569293 0xf7c4a6c4131297) (w 0x3e4094494f8a72 0x135a02ac0550312 0x12824a8c4ff0692 0x4a2411c5111046))))) (q (q (q (q (w 0xe409549538202 0x1f842b44955824a 0x255e32e84dc8fc3 0x1bc216ac2d5063d) (w 0x5dc3aa48939126 0x256639987fc8eab 0x256e038821f00ed 0x23b24aec3d70825)) (q (w 0x1bd24afc8110ae2 0x231e128853b118e 0x1fda46dc33111b5 0x20424b0c2c50482) (w 0x28c08c49638afe 0x65c120832692cb 0x23ce25c88f292cf 0xfda4b4c74709b5))) (q (q (w 0x2584337496b8652 0x12e4198878e92c3 0x7401180768f1f 0x106620c877c92db) (w 0x21fe382865d10fd 0x15ea4a2c9450b5d 0x19fc1f4496f88d6 0x2206028888092e3)) (q (w 0xfa24b9c0d31165 0x12e426149758fae 0x25061e9894092ef 0x15a24bcc43f0902) (w 0x113c27487e90e22 0xae40fa830e8e23 0x25ee075840883eb 0x17924bec24704cd)))) (q (q (q (w 0x9c1fc49039206 0x5c4470497f87ee 0x1ece02e87b291c3 0x23fa4c0c1710941) (w 0x23fe13c827504aa 0xff24c1c17d0235 0x11341f6498591fe 0x15fc3bd4987814a)) (q (w 0x262e3c482669313 0x4aa4c6c1b304f1 0x12c1b1498f803a 0x264e05882669323) (w 0x4aa4cac18b0249 0x11dc2bc49978316 0x266e2e381a89333 0x4aa30fc61f0c69))) (q (q (w 0x202432d499d8302 0x26860c58322933f 0xe7e208839f0825 0x268e214819d0249) (w 0x269629c841b0821 0x99a3a8c751130d 0x48a33cc6790bba 0x23224c3c18900be)) (q (w 0xe041fd48c98846 0x248c18449a787f2 0x10a42c1854c9247 0x103402284109353) (w 0x14e41eb841b008b 0x219e29c88669357 0x14324d6c0430825 0x1512380c4c10e02)))))))) (q (q (q (q (q (q (q (w 0x1c7c49d85270992 0x26be02c81e49277 0x10de2ab8437026d 0x10744d8c0cb0f05) (w 0x14b42bb49b387ae 0x26de07c8122936b 0xfe24dcc03b00c1 0x83427e49bb87b6)) (q (w 0x26fe4c583e8937b 0xdfc1fb852d0ae5 0x63425a49c186f6 0x27160c384b09387) (w 0x127a4e3c20b09f9 0x169c02949c988fe 0x272e0bb83088b4f 0x1df24e6c3570819))) (q (q (w 0xa3a3bec0d1083a 0x14ec2a549cf84b2 0x274e213854893a3 0x23f6260843b11f9) (w 0xfda4eac2610a41 0x34413b49d788d6 0x276e0c6812493b3 0x21ba4eec53b10c5)) (q (w 0x914133486f8a7a 0x2f413b49df851a 0x4d415149e18366 0xa8e0d987cc826b) (w 0xc224f1c3f509a5 0x2ac38c49e5856a 0x27a6066800893cf 0x94c13949eb817a)))) (q (q (q (w 0x8dc3b349ed8366 0xde421683688ecf 0x27be211854486f3 0x135c26d821b0385) (w 0x7bc166890493e3 0x27c0598594920b 0x188e225862293e7 0x1c24075871d0501)) (q (w 0xa640f7471d8e0a 0x27de07d828893eb 0x27e6012801b03b9 0xfea30dc61b04cd) (w 0x27ee2938427017e 0x15a24cdc99b0ba9 0x1e1415e826503f6 0xf3431649fd8e1e))) (q (q (w 0x23e14e808e8c5b 0x1ef214ec1ff13f1 0xbd403e49f9876e 0x280627284c293ff) (w 0x1dca501c4270d25 0x14d413b410f821e 0x281627d85748ee7 0x1522503c3830681)) (q (w 0x14a44ec4a098b0a 0x114c25049d990c6 0x1c8e22587229417 0x13ea506c2570515) (w 0xeca27dc389041a 0x10ac4e843b38892 0x284629683fc941f 0x20fa509c39b0969))))) (q (q (q (q (w 0x25c1fd4a1584ae 0x112c2c74a178652 0x286e02e812a9433 0x24409985590a6d) (w 0xe244de40918542 0xe261eb89a48543 0x43a2acc37d1381 0x1c4a7410f8a7a)) (q (w 0x1cd61198734929f 0xf1e1e4836b078d 0x24421e4c25513c1 0x11241b4491187b6) (w 0x28447749a5887a 0x26f64ea83e891df 0x15ea4e0c1a504d1 0x39420449e18706))) (q (q (w 0x131250ec34b07aa 0x46a4cfc269133e 0x3343d24945928a 0x287e07585a28f4b) (w 0x132e01484cb0685 0x28861db84e50fc1 0x135a511c0590011 0x289625c84d78696)) (q (w 0x1912513c02f0385 0x28a627287e911b2 0x28ae08080f70011 0x28b62e9863b0909) (w 0x1302517c34b0811 0x28c628d832d09ce 0x28ce45e89150505 0x2d62c385a90169)))) (q (q (q (w 0x28d607b80bd0249 0x109c068805d132d 0x28e60e381dc946f 0x265a51dc0f30011) (w 0x26bc0044a3d83b6 0x75c09549af946e 0x24444d741d7862e 0x34421381d70366)) (q (w 0x1d9c51c81ee83af 0xb0c12a800900b2 0x34413c8277059e 0x73c4cb49af946e) (w 0x73e4d7842701a2 0x954004818b12a9 0x109c51b80d104ea 0x265c51e81d6932f))) (q (q (w 0x34421389af039e 0x75e50984b2839f 0x84e109821b0a21 0x534114820913e9) (w 0x5860b181610296 0x58e06286691221 0x8261e083bf06e1 0x18da10dc4e113a1)) (q (w 0x17340e142298bae 0x70e04280330b26 0xa3a2ebc0ab0eb9 0x2414291852f038a) (w 0xa7c36546378af2 0x241620f89368cd3 0x2512488c3b70a21 0xd1c1af499781d6)))))) (q (q (q (q (q (w 0xe044f049af8752 0x13be277876e8703 0x21f643e8519101d 0x836106820b02a5) (w 0x4da448c8910981 0x21ba049c093086a 0x5438b44358206 0x3c238bc26504ce)) (q (w 0x120430c40f18b16 0x7143ee486f8906 0x278629d8289051a 0xb724fac2b31325) (w 0x3ac1404a138656 0xf5c4e64a37848e 0x1dba4e6c5391356 0xd2c1af4a3989d6))) (q (q (w 0xa0c28f897a947b 0x29061ea8520947f 0x101a521c0c70245 0x10c44b4a4581da) (w 0x291e0818128912f 0x2d422284570c31 0x1e7c20840b58b1a 0x115e2258624888b)) (q (w 0x22823cfc34b1125 0xc32449c35301de 0x171c2ea4a4982fa 0x14a413941a7834e) (w 0x26b602389ac9497 0x1e7e382865d0f3d 0x1dba023c04706ad 0x10844e84a4d8a02)))) (q (q (q (w 0x27c42c985cc949f 0x294e0d0826c94a3 0x1e8252ac6570981 0x20cc1af47a18156) (w 0x213c1874a578982 0x296e3ff87fc94b3 0xfa2020c04106ad 0x26c4994a5d8662)) (q (w 0x297e47185d49267 0xb72530c0e30235 0x9241324a638136 0xcc422187be94cb) (w 0x96408287908f7f 0x23ec250479187b6 0x1dba47dc3af065a 0x3a42ca4a678582))) (q (q (w 0xcb452b4a6981ca 0x14440fb850c94d7 0x27960be89e494db 0x28fa537c3970e75) (w 0xc60758031005e 0x28fe1c8839306bd 0x228e29e810d1145 0x290a430c0d510c1)) (q (w 0xba43b74a4380ba 0x1632118c2150462 0x7044494a7181de 0xc0c1d9876e9127) (w 0x87426c4a7385d6 0x6f43e94a758432 0x29de059858c8fa7 0xe461cb83910a21))))) (q (q (q (q (w 0x1022457c2bb115d 0x29a42ca8a7986a6 0x16543df836894f7 0x154c2b147bf869a) (w 0x10241ad811c94fb 0x9b21adc3cd07d2 0xb7253fc2b10346 0x7ba540c333068e)) (q (w 0xa3417ac2f105ea 0xe3c1ca850c9507 0x11542218618871f 0x29961568a64872b) (w 0x2a06195834d1501 0x1172542c0ed0811 0x3b4127445d885a 0x4f409d8308849f))) (q (q (w 0x21604280f08277 0x1762078c8690245 0x1ccc517413d85d6 0x21a64fe87168e67) (w 0x10bc45bc8b71459 0x1d9c18f442f8a2a 0x1d9c1924a878e5a 0xc8c17887669513)) (q (w 0x1d9c46a42f1864e 0x235617882c71196 0x15a2545c03313e1 0x14641324a8d856a) (w 0x1c5c0f98306951f 0xac42ec430784ca 0x2a3c2b24a91854e 0x29e60778a78951f)))) (q (q (q (w 0x1a9a549c4b90989 0x1ad235ec6bd0156 0x1a5a54ac181031a 0x4aa54bc1810312) (w 0x13942634a9980be 0x112c22a8a2c898f 0x1c403b4a9b885a 0x2a7e0638008953b)) (q (w 0x534033813103dd 0x200a550c2cd02a6 0xbec0f74aa38366 0x1f441f44aa585fa) (w 0xb5611e82d4954f 0x200a042c0b30109 0x5fc3fc4aa98356 0x58609781608ff3))) (q (q (w 0x1a7c06080d30011 0xac40d182649557 0x2abe22686ba955b 0x534543c131150d) (w 0xe1c121806c829b 0x1cb40a68149063e 0x1644db406d950e 0x5860798160870f)) (q (w 0xc9c4dbc23d0e59 0x1d9c46149a19342 0x284a543c2d7058e 0x4240044a138666) (w 0x1652559c1051563 0xd7a55ac09d0152 0x2a944fb4ab786ea 0x2c454a81229573))))))) (q (q (q (q (q (q (w 0x17840f74abb812e 0x16341ca45e1954a 0xfa41f2809f0166 0x2a0621e8a80957b) (w 0x222a0fcc1f90351 0xbc444c8abf846e 0x159a0c9c19305e3 0x159e4668459057e)) (q (w 0x1f244cc0fb13b5 0x9d441b881d154a 0x22f24edc2510a76 0x1bb2560ca2f0e8e) (w 0x207445a80e10c5a 0x14ec3e682750342 0x492561c2510546 0x152a562c1950852))) (q (q (w 0x2943554ac789c2 0x1f643d38ac98d76 0x1f340d8809704f6 0xd2c3e04acb8a76) (w 0x2b2a566c04b02fe 0x2b2e35f80971586 0x21b2567c1050011 0xbc2568c7fd0ffe)) (q (w 0x206a178c1850b06 0x14430749ff93fe 0x304558460f8662 0x1a0c1474ab181a6) (w 0x3040698ab115a7 0x14ec1288ac31563 0xa1c14e8aa49587 0xf343c786ec853b)))) (q (q (q (w 0x2b563e681a10546 0x3724f4c08913d1 0x27a604489e9053a 0x27a456bc8350011) (w 0x22429d82510516 0x1aec3c686ee93d3 0x71407082cb15b3 0x2b0c5658ad513d2)) (q (w 0x2b540448ad707c2 0x3fc06e49e99596 0x27a407fc0890006 0x2b0c56583e115aa) (w 0x9d4165887493d3 0x136410b81e890eb 0x23dc14b85150b76 0x1a3c18581410aca))) (q (q (w 0x1e6c30185c10cba 0x1164441862b0c42 0x1aac35d86ef02de 0x7a60f882e7079a) (w 0x2b62041c083017a 0x33435581e901ca 0xb2c0f7808315a6 0x21d40de82a50532)) (q (w 0x1bd429d88b5051e 0x22041c25105fe 0x6ac25d81ef011e 0x20c41a88031546) (w 0x22d414781c910ea 0x14ec56189e90dea 0x20e1288acb05fe 0x94429d8ab113b5))))) (q (q (q (q (w 0x1f340d88ab2811f 0xb2c3c686d483d3 0x20d414e828b038a 0x7a43d2808901ba) (w 0x14ec12883e10d5e 0xbd403e41e981c2 0x94413a88371036 0x9444ff407d8a76)) (q (w 0x22407f8ad7052f 0x14ec1f081e900fa 0xa5c5548a8280fb 0x23c29d807d0dae) (w 0x1f656582510106 0x136c28a84b71001 0x1f603e86be8107 0x210a047c74f1041))) (q (q (w 0x6f456040ff835e 0x1bdc3bc806c83d3 0x1c14517406d85a2 0xbd639983e8853b) (w 0xf341f488470e31 0x16ee4b4897a8617 0x1bde1e687330ff9 0x11340bb808f0ff9)) (q (w 0x1cce04b8a5c811f 0x16dc3bcc63306b5 0x1e362f585f10e9e 0x23c23d2c29d0d09) (w 0xb7c44f480180ae 0x211e27b81ee906b 0x27b4453884303dd 0x78c0f3821f0596)))) (q (q (q (w 0x21d60768a129087 0x159244fc197063d 0x95400448f194b6 0x3243d9827712aa) (w 0x1caa4b4c429032a 0x2952395c05901f2 0x1ff456886270a2a 0x27a622c89db89ca)) (q (w 0x27b61e683310d76 0x2f4066872b0011 0x25a44f686ee8e57 0x4944aa8a3a92d3) (w 0x6c439589ed831a 0x13ba395c42912d2 0x8442a8855309e2 0xa9440e88f110f2))) (q (q (w 0x26ba277c0c904f2 0x112c31184ef0c1a 0xa941e683310dd2 0x1ba2277c0c904f2) (w 0x1cac27781a10b3a 0xcc44f486b489df 0x112c1e689da89e3 0xf34278859d8662)) (q (w 0x288a277c72b09de 0x13bc37744f180ba 0x134c3da84d089df 0x150c0f3462389c2) (w 0xb6c31186ec8e57 0xb6e06482791152 0xb6c311c1b30dd9 0x82c3da42db89de)))))) (q (q (q (q (q (w 0x263445484d309a2 0x20a105c1b309c2 0x19740f181bd0696 0x20e004862100b2) (w 0x13423dac20b0dd9 0x21dc29284d3140e 0x23c61f086ed09c2 0x165c1a584b709b5)) (q (w 0x18840f1865d037a 0x1ad4004888300b2 0xf9a4b4c4e1079a 0x13844b4844b0106) (w 0x2f406688f10dda 0xb6c1e687b5012e 0x20e277862309de 0xb6e064881d04f1))) (q (q (w 0x138443b85250b2d 0x136c25b85968c47 0x11341f386210cba 0x25c1a586230dce) (w 0x87c16d86b90416 0x13c40f381e3037a 0x1bac27081b30792 0x20e1e684ef0106)) (q (w 0x130216dc429126d 0x13be512835f0a0e 0x189c32e86110cae 0xd2c55787fd0c42) (w 0x1ba41e683310972 0x9dc29482db106a 0x15cc1bf89c28b2f 0xd2c27746238c7e)))) (q (q (q (w 0x197430886570972 0x1b9e1f486210c4e 0x165c04b83cd0662 0xd7c24088748b2f) (w 0xd2c37886f3145e 0x19da3dac3cd14f2 0x165c37648358c06 0x1314419882a8b2f)) (q (w 0x1b141db84b90696 0x2d2314c2db0c52 0xd8c3fe8a3f001a 0x1c143f8879b0fce) (w 0x3b407786510cb2 0xd2c3c7862d098a 0x2d619883cd0972 0x68431481a10226))) (q (q (w 0x18a603e80830b2e 0x194432e81c31179 0x1e3c31684c5015e 0xcc41e686ad0972) (w 0x684089807d016a 0x1d8c165821105be 0x20c2cb86290106 0x25c1e6878e816b)) (q (w 0x20c2cb81a1016a 0x6cc42140b58dda 0x2d427083c909e2 0x198427740838106) (w 0x18bc31886ff0c22 0xf263a38a24816b 0x13be1db84e514ad 0xd2c35580b512f5))))) (q (q (q (q (w 0xf3419886cb0972 0x2d6376808300fa 0x134c2688027140d 0x78c025811c804f) (w 0x16e433084db037a 0x3ac4bd86350c62 0xf34355834b0d96 0x9c25b80970366)) (q (w 0xf840d984e10416 0x14a401382768417 0x15f410545978a4a 0x165c2a585470856) (w 0xf8405a84e10366 0x1f6041807d0802 0x9e412981ab03dd 0x8fc400408384ea))) (q (q (w 0x82e018811e816b 0x120c1d683510d0d 0x14040df84d88c53 0x1d1e2748a3889b3) (w 0x78c0f3821f0395 0x230c10183268ffb 0x11bc1b848018322 0x1f435f446388c6)) (q (w 0x11be33f83e480fb 0xf9233fc8350619 0xcc44ed483391fa 0x21d6117830c9087) (w 0x225653c834d1129 0x22fa478c61106c9 0x18742d848fd8852 0x25a6198846e8c3b)))) (q (q (q (w 0x18b4317874f1379 0x12e419883cd145e 0xfa413084c48c5b 0x9863a786ff0a42) (w 0x16344f981a50f15 0x110c22a839506d2 0x10241c787be931b 0x1bfc382879b0cda)) (q (w 0x27c05986510cb2 0x18b428a89710982 0xf34198887908aa 0x26f615a87bf89ca) (w 0x11643cd868f1519 0xe3c54d49c3919a 0x1c1433884090df2 0x27a613385dd0bc6))) (q (q (w 0x102437c838f1459 0x20aa4ffc7050ce2 0x19641d583470fe2 0xcc443c84c1131a) (w 0x281e27282b5079a 0xf3434289ff0d19 0x1fc28c89e893ff 0x2ac15a83cd13fe)) (q (w 0x1f4312844308aa 0xda4281850e93d3 0x68c30d8a69045e 0x179c4048671034a) (w 0x140e07486910d1a 0x2a5409280e10f7d 0x270c214849500fa 0x1f415a83cd09ca))))))))) (q (q (q (q (q (q (q (q (w 0x227434584310e66 0x10c603e82b5079a 0xcc4092809712e1 0x281a2f3c7b30f4e) (w 0x179c4de80ed01de 0x13944e186bb032a 0xf3421484310a2a 0x13408e443180fa)) (q (w 0x1f405586aa8bcf 0x1aac28189fe8e67 0x1ccc40b889b0886 0x139415a83cd113a) (w 0x19f44b8450380fa 0x140c28a86ab0156 0x12541e6843109ca 0x286c4f6473380fa))) (q (q (w 0x2ec27847a7831a 0x6542148129158a 0x205e53483688f7f 0x1e8a399c7330ddd) (w 0x6543d98ac512aa 0x2c435e86b70852 0x1bb235bc25f012e 0xca449f46bd8e66)) (q (w 0xad438787a100fe 0x18bc4048a530e67 0x1e8e05582b50c6a 0x141c55e802f111d) (w 0xf8c1af83630756 0xd2c15a807f0aca 0x1844317870f0e9e 0x223e1e68a2f0c62)))) (q (q (q (w 0x2af244dc9511425 0x7043a7866112a2 0x1fb431786310a2a 0xf341a58a2f111e) (w 0x198444d493f848e 0x18c428a85510382 0x28bc447893f0fda 0x27c12383cd0696)) (q (w 0x21a63c28868911f 0x102437c83471459 0x110c2ee87051137 0xf342c7826708aa) (w 0x23dc175899a927f 0x1c3c4fe828104ca 0x18d431785f31012 0xc1a4cdc247056a))) (q (q (w 0xe42183c6031012 0x19d438b87e70466 0x182c3f888090e0a 0xeac1a3835f0c2a) (w 0x91c4f983e306d2 0x1e6c1ad439180fa 0x17742f287050b6e 0x28ba4e1c70306b7)) (q (w 0x83427e49ed8f46 0x9c26984d10706 0x27a42ae89ec89fb 0x18942708495079a) (w 0x274421486ab00fa 0x24fa4f4c0e109c2 0x27a43658247111e 0x38403e82b5092a))))) (q (q (q (q (w 0xfa43ff807e911f 0x134c268832909c6 0x27a655289e0927f 0x101432f84b7116d) (w 0xf343d18733127e 0x189422184550156 0x10bc20247338696 0x99c2ee87050cba)) (q (w 0x17840d787330a32 0x11541a586bb02ce 0x1aac055862510fa 0x274425784a50852) (w 0xad42708495079a 0x288c094442f80fa 0x270a063c0c70176 0x1aac399c0ab01d6))) (q (q (w 0x91c40786bb0f7e 0xad4447842f0d96 0x22217c6bd00fa 0x1af607c80f30f66) (w 0x1bba3d1c1870852 0x1494269442f885e 0x203e4de86e48f67 0x158a217c42f1009)) (q (w 0x1c3c2908265097e 0x112c42144bf8f0a 0x2016306882a8a43 0x263425f83ab068e) (w 0x281c19888790a2a 0x139412382b5079a 0x1b9440780ed01de 0x251a1a3c07d0d8a)))) (q (q (q (w 0xe4c54d44bf82fe 0xf261e486f0901f 0xfa420480330109 0x182c3a787050cba) (w 0xedc1a5882b0c1a 0xce25c83cd0662 0xd3444a802f0fd9 0x26bc38386f8810b)) (q (w 0x27cc2c689a510de 0x1c1e224809f0166 0x91c3ef878913e9 0x1c1430887b48f13) (w 0x21e631086270f6b 0xf34198873f0de1 0xedc1a58aa68e7f 0x2aea447c3cd0662))) (q (q (w 0x60452148958096 0x19141a68868916f 0x5fc1dc84a10f7a 0x261c091869d0096) (w 0x25c04f86bb0302 0x1b2c12387890b1e 0x21a622582b5079a 0x18c404b861101e1)) (q (w 0xd2c1e68a2f0b46 0xc0c314876e81e3 0xa0413382e90562 0x18d40df85f31012) (w 0xd2c1238a2f0fda 0x17743da85e2927f 0x1ba42c186d68f6b 0x17cc51b4947885e)))))) (q (q (q (q (q (w 0x26f621786d6931b 0xb5617b82d513d1 0xa4a472c2a511c9 0x270e14182938432) (w 0x1bc24f6c1b50ff9 0x2af2438c3b710e2 0x12042018a130fa2 0x1aaa3e8c3cd0906)) (q (w 0x1cac33949ff81f6 0xc7c004820300ba 0xa340c5823d04b2 0x1d2c355877f13d2) (w 0x26f44ff853b04f6 0x27b627089ec8e57 0x27b4376867d13b5 0x3e4079800900ba))) (q (q (w 0x1aac4edc44b079a 0x3c24f6c9470e56 0x1f424ffc44b076e 0x27fc07687d181de) (w 0x1f4365818b076e 0x112c4de83cd10e2 0x1cac4f686ab128e 0x283a395c42f0e72)) (q (w 0x15a427286ed09c2 0x9ec3a5831f054a 0x28dc472870293db 0x90c0c789ed0d96) (w 0x1914347859b0d3a 0x1d3c3cd85f31012 0xf8422583e70c56 0x44c24a83cd0802)))) (q (q (q (w 0x26f439587390156 0x10be4a3842f00fa 0x283216ac18505a9 0x13022cdc767062a) (w 0xcc431686f70aba 0x28bc31786ff0972 0x8d452c472b879a 0xc22472c17900a2)) (q (w 0x203c1f3484f909e 0x1c143cd897b0df2 0xa7a407c5dd0bca 0x10c4376494789c2) (w 0x10bc214854d09c2 0x225444844318d56 0x12e4070889592e2 0x1f8c272834b0e56))) (q (q (w 0x10a42a684e10ea6 0x1f41e684310d46 0x1dd2218c495085e 0x1e8c3df49bd8852) (w 0x1e9c04b89bf0bf2 0x23444de86c9048e 0x1aa4214854d09c2 0x1f41e684310daa)) (q (w 0x14544b84431885e 0xf3427283310a06 0x2ac08984950dda 0x10c4217894700fa) (w 0x17e625c89708a07 0x140c36987e309ca 0x2ac21783cd128e 0x1b2a281c07d0862))))) (q (q (q (q (w 0x1b4e03e82b50e66 0x1e8e07583cd101d 0x140c21886d30dad 0x1bac46886e68a07) (w 0x2632369c3cd128e 0xfa4185862b0606 0x2ac1e683310e66 0x18e41bb845c8dcf)) (q (w 0x176c425830b132e 0x1e3451b82eb0606 0x1ccc15982b1054e 0x1b5436986c901d6) (w 0x125421880ab0a06 0x10c6217807d079a 0x9ec03e80330dd1 0x10c421789470dda))) (q (q (w 0xf84215854888bb 0x44c217853b0802 0x18e60d68aa48a07 0x1176218850308b9) (w 0xd1e2ce84bd068d 0x28ba281c4e10a8d 0xf3443480e11336 0xad4225858f0166)) (q (w 0x1ba436586ab00fa 0x1e8c3814347868e 0xd1c05584570d8a 0x1174218807d056a) (w 0xaf414943478dae 0xd1e1a386ee8527 0x4a404b804b1171 0x1aac214819d1346)))) (q (q (q (w 0x3841a58331079a 0xcc444a419d8e56 0x3840ce86a509ca 0x12e41e6834b0e56) (w 0xf34290834700fa 0x10c62e5886e833b 0x3840de88cf0fc9 0x1cac45e897112f6)) (q (w 0x1c1425e84b90696 0xcc41f486210cba 0x6741a380ab079a 0x26a4374419d80fa) (w 0x13842a6445d8d56 0x117427086ec8a43 0x1bb222ec19d068e 0x1f44078459d833a))) (q (q (w 0x21e41f3818b013e 0x19a41db89db10e2 0x1aac2ce84e1128e 0xd1c217807d079a) (w 0x28da078c45d0896 0x1ccc3c682a5121a 0xc8a22ec0ab01d6 0x1c6c15282e702d6)) (q (w 0xd2c399878d0502 0x1384334824701d6 0x10bc03e80ab0dda 0x1bbc078819d068e) (w 0x67641e88dc81e3 0x2ae40d7823f03b9 0xbc1b2434780be 0x18dc29580fe805f))))))) (q (q (q (q (q (q (w 0x8d4186442f8af2 0x1c1c1f2459d82fe 0x120424183cd1426 0x18440174637813e) (w 0x29e41a686310fda 0xbc43c8636805f 0x1f41db8247079a 0x100c5098aa6869b)) (q (w 0xe4231bc0ef01da 0x126c1818449087a 0x17cc3218281093e 0x1be401786350e0a) (w 0x27c1db8247079a 0xc0c24f402f80fa 0x2024321828104ce 0x1be431a87050be6))) (q (q (w 0xac40d44391848e 0xf9a334c26704d2 0x1c143cd87e71502 0x170c33485dd0bca) (w 0x12e423746698b0e 0x26941b484e7066e 0x189c338851288df 0x17541f284ed0466)) (q (w 0x16344d288e706d2 0x13b6059809f13e6 0x17cc3228a730501 0x18ac3a782b1054e) (w 0x1b4e12383e9137e 0xc1c10982a709d9 0x17cc473824704fe 0xf9431386710c56)))) (q (q (q (w 0x13b2109c9f3134a 0x84e10982e905d6 0x167213fc61f0df1 0xc1e1de817f0e8a) (w 0xd8c1d8804f102d 0xfa4313861106be 0x100c07283cd1426 0xd4c3f643b181d2)) (q (w 0xba409e44038382 0xb1c3968a88827b 0x13b60c589a105ae 0x16ba30fc2370f01) (w 0x1c0a14ec11b053a 0x9fc18186351012 0x91c05589970df2 0x20c44f346d581d6))) (q (q (w 0x1cae123816f13ea 0x1e142ed82b10e05 0x16c44d282e905d6 0x260c241870d1096) (w 0x15f4374474582fa 0x11e41a047a381e2 0x22dc17084d5085e 0x1aec27081af09ee)) (q (w 0xedc01987550dda 0xf8435580fb13d2 0x1e9e365855b0e72 0x156c39c817d0539) (w 0x1f43d380ab079a 0x120c1d887a301e2 0x1e8c3d380ab0902 0x84a14ec07d01e2))))) (q (q (q (q (w 0x3bc4f98a1308de 0x1204241809f069a 0x1f42ad8739053a 0x84e07887a3079a) (w 0x1204369832b127d 0xa74241855b0e72 0xf3403e80f10f46 0x84c1db86370426)) (q (w 0xf3414e84810906 0x2b3434e42138f46 0x3ec0c089870246 0x1d5435d8213012e) (w 0x1e8c2ad8739076e 0x10ba14ec0f100fa 0x10ec37684e109ee 0x27a42d1803305c2))) (q (q (w 0x1d5435d829d01f6 0x1ce435586cb076e 0x3c403e87a30ab6 0xd1c4608008853b) (w 0x27a405d8067047e 0x5fc0918a430d3a 0xd9424f804b02d6 0x18c438286110c86)) (q (w 0xd2c01986f10dda 0x1d5435d829d01c2 0x1ce435586cb076e 0x3c42ad807d079a) (w 0x2562019c2130f46 0x84c37c802f0e0e 0xcc3d1855b0e72 0xbe07883cd00fa)))) (q (q (q (w 0x1a74025817f06cd 0xbc07089870246 0x1aac1db81810426 0xcc39c87890d76) (w 0x3c42ad83cd00fa 0x21c2017c0970f46 0x1e8c1e6821307c6 0xbc0778084853b)) (q (w 0x1f40198247053a 0x269424d402f879a 0x18443228595135e 0x674313874f001e) (w 0x3bc1e683e90f16 0x2161db839101da 0x21419983310cd1 0xbc1c880ef01da))) (q (q (w 0xcc1238739076e 0x3c42ad807d079a 0x1bb2017c2130f46 0x10ac4e884e10e7e) (w 0x1b54365840107c2 0x2ac08980f10afa 0xbe03e8213005e 0xbe017873701e1)) (q (w 0x153c3a786ff1065 0xf34517862d0c5e 0x20ca019c4b90662 0x1d3c37f82610a9e) (w 0x1cc428081c2810b 0xcc042865f117a 0xd2c1e683310972 0x1adc37240b38166)))))) (q (q (q (q (q (w 0x67605986cb128e 0x197c41585070e61 0x12e44b880850c1a 0x251c37641c38662) (w 0x6740e186cb0427 0x2a2a0cec3cd0696 0x3a42c9865f0b9a 0xcc0d2808501ca)) (q (w 0xf343c783310972 0x672130c34b0156 0x67603e80f1005e 0x1b2c10980b3111d) (w 0x10ac3ba86ca8167 0x1f4059819c8427 0x15da059c02f01e2 0xb6c355419d859a))) (q (q (w 0x2c435d429d8dd2 0x188c0e1847105b7 0x1534270834b0dda 0x1aac14e84290a46) (w 0x18320e1c3cd0dd2 0xedc25c882b010a 0xa7628186ed0cfa 0x38430689910245)) (q (w 0x12e41988033010a 0x261a019c34b079a 0x12fc1a6869d01c2 0x15d421d84e310e2) (w 0xd2c14e85230aee 0x1aac0e183cd012e 0x1f4078802f0166 0x1ff402e8340810b)))) (q (q (q (w 0x9940d087b308d2 0x21415283b70f6a 0xe1c01986ed09c2 0x60413d83e1012e) (w 0x149412387890d76 0x70c355834b053a 0x1f4078802f0166 0x20341344033879a)) (q (w 0xedc43c87b507d2 0xcc44786ed09c2 0x91c1a5829d0a4a 0x2cc078802f0386) (w 0xc2a019c3cd00fa 0xc0c29584d30652 0x1da451b85770342 0xd6c3c682a509c2))) (q (q (w 0x11c437387330dda 0x3ac39586bb0156 0x2ac1e68744810b 0x1ba2091c0eb0daa) (w 0x2cc0198123010a 0xce01780f100fa 0x1b5a042c42b0ee9 0x2ce355802f09da)) (q (w 0x78c19184e11119 0x6f402582a50342 0xa0c08e87030ed2 0x17cc2dc88090e9e) (w 0x5ac31a862f05ce 0xf344a2840704fe 0x3c607582470156 0x1fdc091c9b70645))))) (q (q (q (q (w 0x126438d41c3830a 0x2ac078834b143e 0x44c20083e10426 0x48c19340f1892a) (w 0x187a091c191150e 0x1ccc21d845d054a 0x1f4055802f143e 0x1b120c8c0b30dae)) (q (w 0x3c40c88123010a 0xbc059811300fa 0x1d4a042c3e10802 0x214360829f04c2) (w 0xbc059807d0322 0x2ce0778402810b 0x1bea078c2210f01 0x5540a84191825e))) (q (q (w 0x1d9c0f2415182a6 0x84e322849a82ab 0x170c3b481f90e05 0x986418826c83f3) (w 0x1ad213fca1503dd 0x3ec094429d82de 0xc2e2c98a908607 0x9fa1a0c557108d)) (q (w 0x9fe2bc84f7154a 0xd1e27a84790ae5 0x18fa1a6c2490edd 0xd042bd435b86fe) (w 0x15ca1a0c2cd0aee 0x8bc548435b86b6 0xe1e238834086cf 0x1d821c8c4ff1499)))) (q (q (q (w 0x14e448243b182fe 0x101e20e84348807 0x1112217c41b1399 0x6140a644358a7a) (w 0x2614001892e829b 0x15e429a83fd099a 0x9e423b82750a5e 0xd0a222c2df01ae)) (q (w 0xe0c2a684c912fe 0x15cc211852707ee 0x15f4442852308d6 0x2d60c180b488bb) (w 0x1b205dc0bb02c1 0x1604091406d830a 0x586166827e8247 0x482019c0330109))) (q (q (w 0x1782042c17900a2 0x136a13fcaa5115a 0x5bc08d4469922a 0x11e62f485ae88df) (w 0x12fe0bb817d0d3d 0x3ac2dd851d0fd9 0xef43ad859c89b7 0x16cc10544ed82fe)) (q (w 0x17ec2ff87090e0a 0x8cc11785da89eb 0x141e165808289ef 0x147629285330519) (w 0x186a295c90304d1 0x14ce53f826d034a 0x18fa2bac57d13dd 0xf6c3c145558aaa)))))))) (q (q (q (q (q (q (q (w 0xa4408d45818186 0x167601283fe8523 0xc322ddc2e710bd 0x54a186c30906ce) (w 0x1e21b3c06301aa 0x1e6099815d0412 0x3c619180f1064d 0x16d20aec22103dd)) (q (w 0x1441dd822191e2 0x11cc1b845c3810a 0x61c03c45e188ca 0x2a44299407980c6) (w 0xaa415b85d88a67 0x17661bd83428553 0xc3a2f4c0110989 0x7ce158826d03e6))) (q (q (w 0xdc20cec4770339 0x13e40f745ff8676 0x161c2d480b68c37 0x16a61ea8a44816f) (w 0x2230fc1831541 0x275a311c0bf019e 0xf641fb462d8686 0x18de00981a887b3)) (q (w 0x19a608d883112f9 0x3ac0b880a30bbd 0x6ac13946b5848e 0xff4046825c8d6f) (w 0x884090408d8a6e 0x28c13081208443 0x1e1c1b2425d8566 0xa0c28d846884c3)))) (q (q (q (w 0x14434e44698fda 0x136c28f84688da7 0x7bc17c832089b7 0x14bc2ab86b70ece) (w 0x281217cc2d31312 0x141c13a81eb0a5e 0xbe42a4847307e6 0xfda17cc2d3070a)) (q (w 0x3ac33445078a5a 0x11ac4bf862c8cd3 0x1ade07582608c5b 0x136a36ac24d0f89) (w 0xf4c16e44db81d6 0xb765178a1d12a2 0x28da372c08901b5 0x109c2a646e78e92))) (q (q (w 0x18b6296862c8df3 0x18b237dc52d13ad 0xd6e235835b0ab2 0x23222acc5230ae9) (w 0x15d6211846b1276 0x25bc2bb84c90df5 0x11ac2bb855908d6 0x147c51744c98846)) (q (w 0x1bee22884a08ab3 0xa6c0af4707875e 0xa6e050809882bf 0x15da38cc1710e31) (w 0x17d417745078a0e 0xc24119813c8e37 0x8a422f472b861e 0x13fc1a887308453))))) (q (q (q (q (w 0x1204220849c86a3 0x127422088e688bf 0x5405b449d893e 0xaa41758874816f) (w 0x1cce30b87318e56 0x1caa076c0ed14e1 0x4419c47378552 0x2a1239fc36506be)) (q (w 0x14c2d2858b07aa 0x224c1af83650022 0x1c1c39947458696 0x29c04d85948e93) (w 0x127c1ae840a8ea7 0x1bea1aec70710de 0x16341ae43b5876a 0x117e22f874886bb))) (q (q (w 0x1aec35f80d700d9 0x6942f4406d8dae 0x1d2c40545e990b6 0x23bc15446fb8d3a) (w 0x1d563b686aa8553 0x241a3adc0bf1445 0xd4c2054761809e 0x11bc47787368f0f)) (q (w 0x2874528478982de 0x9f426e478b8696 0xd8a3c6c65d10fe 0x18ec2c5832f009e) (w 0xf4c1cb8485145a 0x224c4bd887f0816 0x28741a5865d01d6 0x82c3c4478f8e0a)))) (q (q (q (w 0x1e8e121884c8417 0x1e9e47788550b25 0x1ed6382865d0f15 0x1efe026804f0c86) (w 0x1f161a587c1093e 0x149c3b1857107f1 0x1d8e06884270a96 0x1a5a3e8c6010e65)) (q (w 0x16aa34bc17702fe 0x9d429a8693134e 0x16ae068842704f2 0x247a349ca970255) (w 0x11c14447e38662 0x1f9606c88b2808f 0x46a2fcc3310bf1 0x138c03f47e78156))) (q (q (w 0x122c23084b09017 0x28940d18390901b 0x18c437f866112ee 0x145c2a884090c5e) (w 0xd2c272856314fa 0x203e3428651125a 0x205e0f285430649 0x20ae2918529107d)) (q (w 0x1de62db879b0ef1 0x2c6058898b1199 0xd216bc2d70af5 0xcc401a48338dfe) (w 0xfa427187d6806b 0x15ee3a786ff0af6 0x2a4090801107d9 0x19143a7864f0b72)))))) (q (q (q (q (q (w 0x20f615f86b48faf 0x1c5e27584e50e2d 0x20fe08f800d0235 0xd4e0e0835309b5) (w 0x7d60fa88f70ba9 0x4d62ab82c70269 0x6e60dc88a910ad 0xf42423c43f06d1)) (q (w 0xfb41f3802d0022 0x10621f6c11b0242 0x199c279441981ae 0x15443a344f38bb6) (w 0xd2c43246678aa6 0x1eb611687ac8e8f 0x203a425c3910a19 0x222c191480f8972))) (q (q (w 0x19744f8484d8332 0x198c3f8876090ab 0xd2c25c8a691516 0x202c26a45cf8b9e) (w 0x9b413381a10a32 0x91c3734663856a 0x1c143938a2e8dcf 0x11bc2d885af0f0a)) (q (w 0x206c04147278146 0xdde1bb8ab68107 0xd0a405c34906bd 0x27c53b4857934e) (w 0x21961db8a0a90bf 0x27221ccc39906ad 0x19fc48848698eb2 0x112c3f182128cff)))) (q (q (q (w 0x10fc4924213876e 0xa042d68a4890f3 0x16262c4897a8b5b 0xffa2fcc0ab0bf1) (w 0x195401a488d88da 0xf8c2b4488f8d16 0x22561178a5e87c7 0x22b611a8179061d)) (q (w 0x159220cc46d0831 0xae409e48b38886 0x13436a48b78e56 0x47c41f88eb0502) (w 0x164a2d9c5b30bda 0xfea2f6c09d0152 0x11b41fb46d58836 0x16ce18085b29173))) (q (q (w 0xb76382865d05b9 0x20161db87e31009 0x112212c4251119 0x145c20440458912) (w 0xf943e78a3c8913 0x14544b443e5879a 0x30c00447cf8a2e 0x23b420d897f111b)) (q (w 0x1b7435d83d71356 0x232621d844b08a6 0x162a466c7cf0ac1 0x28dc00048cf8136) (w 0x29d405c4001849e 0x162438140b98972 0x132c1fd424f879a 0x147c40a44cb934e))))) (q (q (q (q (w 0x16262cf826b0a32 0x167e3c2870f151d 0x1bba058c2bf0161 0x15d432048158896) (w 0x24f42a245758846 0x1c7c293852d0706 0x1ed2320c3f907fe 0x98430580eb01d2)) (q (w 0x29aa38fc34b06ca 0x120430c88dd89ce 0x13431487470b1a 0x12e41a5871f022a) (w 0xedc0be809b014e 0x109c20d86ab0dc6 0x15f4374855b0e72 0x108435541158d7e))) (q (q (w 0x1b7401980ab0dc6 0x49a08ac6bf022a 0x1dac210854b03b6 0x6c401986e31456) (w 0x76c392812691cf 0x239c36e84270ec6 0xd0c50147638362 0x274c320852708e6)) (q (w 0x109c0d981b10ec6 0x190642b8a0288e7 0x1d8e213854b0a4e 0x1a72320c4270c81) (w 0x161433d88578336 0x149c2a4831b0dae 0x130c37f866d0c82 0x76c2d5812b09ca)))) (q (q (q (w 0x6c437684b90ec6 0x109c23986ef0366 0x1afc36e81a10eda 0x16ae3b0878a88e7) (w 0x1c1432e87f112f6 0xd2c25c86510cb2 0x1fac2e783788ec7 0x25ec20486f10de6)) (q (w 0x182c30887050c92 0xffc1db8329147a 0x1ce422e85710dd2 0x1d8c26184e50dde) (w 0xf5c13a86e30696 0x152425c85350796 0x24015890f0a4e 0x299a0b1c6ed02c6))) (q (q (w 0x1a3438385690bee 0x130c46c86570c8a 0x25e427284d906a2 0x3ac25c817108a6) (w 0xde63b5853b0d96 0x1b5c272861d08dd 0x14ec36580eb0b06 0x139446c461d8ed6)) (q (w 0x1ba422983790cbe 0x1dba1bcc4b90c3a 0x117a223c44708b6 0x16dc2dc86010c9e) (w 0x5bc374862908de 0xde4377873908ba 0x14ec3b586cb01d6 0x116e3d3873686f3))))))) (q (q (q (q (q (q (w 0x2e44c1845f81c6 0x190c30185b90cba 0xb7205cc16f0c9e 0x1c6413085af009e) (w 0x26ac371834b01d6 0x2e4383849f08fe 0xedc0b7802b0972 0x1876559828e8173)) (q (w 0x117437480b90d96 0x16aa05cc6ef0e72 0x1b2c08786e30696 0xb722d5c02b0972) (w 0x12243b0886d06ee 0x1c1425c834b01d6 0xabc16084468e6f 0x14dc2a7856310da))) (q (q (w 0x254439b86e307ae 0x1fc434685ab09b2 0x196432b87050cba 0x2e427284c30ca2) (w 0x6841bc854b03a2 0x1cda05cc02b0972 0x196432b87f10d1a 0x1bbc27284c30ca2)) (q (w 0x152437186cb070a 0xac05c88110eea 0x9c413786bb0012 0x58c04b80d7018a) (w 0x6c40d084bb0972 0xd7205cc1b30dda 0x1fc43ac81190ec2 0x5c4075834b0b6e)))) (q (q (q (w 0xcd416e4163943a 0x58c32c84c5065a 0x1b8c07584b90e0a 0x1bbc2298a2882c7) (w 0x1bb42a182f904df 0x9c621186e902e2 0x206c0f782f30f45 0x90c13881e5038e)) (q (w 0x1b5c02580510d3a 0x58c2d789830232 0x1b8c07586ed0056 0x108c37481710836) (w 0x1bb4169826e8233 0x108c37486ab02e2 0xd4c0b185ae84df 0x9d413786d71306))) (q (q (w 0x46400480c504aa 0x3ac37684230dd2 0x46620d86e30d56 0x16d438786110e6d) (w 0x260c1a985b10b5e 0x1114377806d01d6 0x1ba435f81190d76 0x1b8c35586ed0846)) (q (w 0xb444b341198836 0x5542a182710d76 0x14426d869d037a 0x106c371834b0096) (w 0x20e04b808303da 0x1314050832d05b9 0x1c1432e889300da 0xd94306860b0dfe))))) (q (q (q (q (w 0x1afc36b83b70106 0x1bb425c84230dd2 0x106c37180eb0696 0xd2c1db826080db) (w 0x12e446e82dc8107 0x8a2050c0eb0696 0xd7c3f5832d1402 0x182c32186510e92)) (q (w 0x18a424080a10bf6 0x20c00683b70e8e 0x464036817d06a6 0x108c37486ab01d6) (w 0x1b8c1a586ed0972 0x1ed2006c6dd0836 0x27a2036c04f009a 0x3436581199566))) (q (q (w 0x6cc0d881ab0172 0x1aac35f86dd0342 0x113c250400d88e6 0x82425840b9875e) (w 0x7b60b7825c82c7 0x1da114c0290b39 0x65c12ec081073a 0x1f2c418811e84df)) (q (w 0x1d6c092427181d6 0x263a157c7250252 0x109c0c682af019e 0xd2c21d836085bb) (w 0x1dac1dc83f90652 0xf6c05f89fb02d6 0x2415788630d3a 0x16400e81db00be)))) (q (q (q (w 0x1c9217cc4270096 0xd7609383fb0052 0xc2424084830461 0x17f424f83b5061e) (w 0x98c2f287850eb2 0x60436b86bb0566 0x17f43d842318316 0x1a5c159826d0f0a)) (q (w 0x1cbc36b80550d3a 0x2406587250d76 0xd7404b80bf019e 0x109c0d088630a4e) (w 0xd7616e86e905f2 0x27dc12282e70e99 0x1e5c13143618c3a 0x8d415983610d96))) (q (q (w 0x1cbc0b5869d0dae 0x1c9415786bb00aa 0x2fc06780cb0012 0x1cf42504263812e) (w 0x1b8c114843b145e 0xf5c0b580e10e4a 0x132c09581270796 0x74429f83b704c6)) (q (w 0xbe421381a106ba 0x1a72131c2dd0dd2 0xabc02a816b0462 0x2fc06783b70012) (w 0x1dac36584cb012e 0x274c37c87750a4e 0x109c16e86e904c6 0x25c29542318342)))))) (q (q (q (q (q (w 0x149c0d085410996 0x14ec36580eb048e 0x53436b42638ed6 0x21ba0a6c2a5056a) (w 0x12242058565089e 0x13438286910b1a 0x1f2c13885dd1012 0x133439486ef029a)) (q (w 0x3ac29381a107fa 0x12242b0414d835e 0x177440487050d22 0xad40e186d6855f) (w 0x138c15787cb054a 0xfc423b84cf0dde 0x14940d0814d0876 0x284407414d81d6))) (q (q (w 0x67454886ef076e 0x1a7412182390dae 0x12c02881e50b26 0x20c1a981bd037e) (w 0x1aec0a686ed1466 0x25c04d80a3014e 0x153421186e90a56 0x148c0d0834b04c6)) (q (w 0x14ec36580eb048e 0x14aa041c6ab0ed6 0x68440886e301d6 0x24220a6c6ab048e) (w 0x12e4295899f0b9e 0x187431c828a833b 0x194447d861884c7 0x1b42c682af8c86)))) (q (q (q (w 0x26c053871f009a 0x120c1318245033a 0x12e41db87c50902 0x1bb40e886e90dc6) (w 0x251c14f88851022 0xaba0cec1a10d96 0x2842c686290902 0xd4c075834b0d0e)) (q (w 0x12e437486e3076e 0x138437688851022 0x70423c811e8143 0x85c26f41c1809a) (w 0x17bc2d6851b0cc2 0x6fc49882eb050a 0x2842a3421781d6 0x6740a6809b014e))) (q (q (w 0x1a72041c6ab0106 0x5ec36b86bb12c2 0x2212050c17d02e2 0xdc41bd83f70a4e) (w 0x12cc25a81d70916 0x284374842302d6 0x1a741218800829b 0x1aec0b7816d0dae)) (q (w 0x284374814d08da 0x1fdc55f81c28143 0x1aac0508082829b 0x1c244e187208107) (w 0x9c408f82bd0b5e 0x1b2c028824701d6 0x1a7441586e30b36 0xc643b3831510ba))))) (q (q (q (q (w 0x6840ec8243039a 0x28604186d70d56 0x25c0a9843b1451 0x28a20b6c78504d2) (w 0xf5c25d80911226 0x17ac51b86e30ed6 0x81412386ed02da 0xbdc396874b035e)) (q (w 0x97c0d0831f05ce 0x160c374857f0d56 0x298a048c1850106 0x120c08d883f0062) (w 0x232437180eb04e2 0x1c4424f843f08fe 0x1c1438483b70fd2 0x17943ac85b70bba))) (q (q (w 0x14d41fd416d8f96 0xa40128263102e 0x14ec08c81c5003a 0xc4c445816d0d96) (w 0x28404882a50406 0x1ba435581a1030a 0x24604186d70b06 0x4640da8a290dd9)) (q (w 0xafc0b640a18342 0x160c05086e882db 0x2412c879c8143 0x1dfc05081ad1566) (w 0x114c0b686cb0a76 0x1aac0d080910d76 0x20c36b85830dd2 0x2acc038896c8123)))) (q (q (q (w 0x1b2c37d82d51116 0x1e8a050c69d0486 0x1dc39680711116 0x90c00e8023035a) (w 0x24061819080ef 0xe8c282416d816a 0x15c004812f02ca 0xa0c0de81550456)) (q (w 0x1b8c2ee80eb0e12 0x222c42e87cb00e2 0x1e8c27082a5058a 0x1dc0b6872d0376) (w 0x1a7412180a1048e 0x5ac0b8817b0d76 0x1ce42c186e90122 0x1aac12f81a10dae))) (q (q (w 0x1b8a03bc2310106 0x1844270885d0f1e 0x1b2c3e585dd0bc6 0x5b415a81190376) (w 0x11b42be82290dde 0x1ba435d869d0846 0x5ac0be816f02f2 0x2272048c25f0342)) (q (w 0x1a3413280a18a32 0x25dc32d86571012 0x18443c7415589ca 0x1b8c3e585dd0bc6) (w 0x13844e8885d0d96 0x1ba421181550dda 0x1ba42be86ef056a 0x59635580830342))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,51509349614293674749765282574907785220),(6,11073650740),(12,7674638256168252850309),(19,8560320698774942154901),(23,17247690837),(24,103374594950219900188172295),(25,16979255381),(26,195720318328917),(32,13826056335),(34,74357239927539943622721671),(35,927850937397469334),(36,7305734894393693896839),(42,118757524643975),(54,15237452005479951835145),(58,113260906021007),(59,117109061845045),(60,68007870329103000978653317),(62,5839167540),(63,14020088513050138124341),(65,1153038613669412917),(66,1261043631469527057),(70,41543364900656515875497789603230171316),(71,3726679198787932004381),(72,77681342966345000944934937),(73,116010960257179),(74,118209647976595),(76,2515249074903823188992562502352900),(80,1711436584656011315),(88,4612068869479248314397),(89,391858251249369095),(90,95118293082247),(91,25388807397082652290990086),(92,1585335794821341216),(93,8191345248616529993875),(99,7969714102104837243029),(118,1787976884513071108),(120,9445872497404247769248),(127,1139538264443338925),(135,118209782366343),(138,9482765983901526302741),(140,12282331268),(145,16980385985),(154,9334921800491271078035),(157,11806335077677747380245),(158,1819489987813892140),(166,17181450397),(168,8117414155483945795724),(170,563005482785480740),(174,105015844151468),(175,7010614031154278482062),(176,76473782494107423305220253),(177,68010268698603397403902097),(178,7859056152908111814709),(179,999899734335553686),(201,1153027619761135769),(211,2140056525022651785220),(219,99517413433477),(220,8560320691626036068485),(224,2029367045683283148807),(225,140750441906333),(231,117110941851801),(235,9445746396616225054880),(244,752156668947218454),(246,2398315440155648008200),(249,96725429056282854917668884),(250,980563370873363775201135149088),(252,960734561463297070718536327172),(254,105015844151461),(260,123709689569425),(261,3813863041891659485211567396435548138635468822),(262,8744747577974843482260),(265,563005485268844629),(267,240186664340777326050021859353),(269,15369699511),(272,2951794321361308123144),(276,990910679572848773),(280,117109062574133),(288,106115355779217),(295,26297272838395678129823769),(302,7637744768020833730696),(304,2951794321361308139528),(305,1107986125593821349),(311,62569032400989367489888392),(319,67102135271650004267352209),(324,104465886920854),(328,1589788262325731348),(329,4611974283442249965607),(331,1107991623890297013),(333,2515249074903823188994761794166790),(334,8264843959344669401113),(335,17181769911),(336,16913375373),(337,125906363785364),(340,19647295278696244109811718),(357,139100905971886),(358,139100905914525),(363,9445872506202152771757),(365,85767611654165),(369,9298023808193998979227),(374,1711436584052031547),(376,123708011634845),(378,3210116319878328795156),(385,972878135564640392),(387,436900845264027665),(389,19647295310230786880356356),(390,14906410399176365350944),(416,9445872502353861918877),(419,9445872513899338244253),(422,27203708975707367282163756),(424,196819360079951),(425,47832447000583),(429,77380587534781988810170577),(435,66498779238544706290983045),(436,224306412503116),(443,180326148710470),(448,1153060606586691772),(450,9445872512250003554485),(451,9445872502354197463197),(452,122060220833942),(455,202317387915335),(456,499949041762123820),(458,1783494178157273166),(460,14027382918),(463,9076770979996205965462),(472,29319919473864323226796049),(473,1585320400853245984),(483,15034097808),(484,495451490656903250),(487,1531277205727518788),(488,3136320334185749331972),(492,990912329042010308),(497,114852565035843692616187925),(498,414379000178802756),(501,309517654545131344501353709588),(502,6896712539471997906047565113270292),(513,16980386007),(515,999917329071923353),(519,999917878962077846),(522,11363464594523139842073),(524,1013428127954018461),(530,8301994207652605010068),(535,122060220833998),(536,1328615222764298316),(538,8191327264456335212694),(539,1139548704904274066),(540,139102919516317),(546,139102516584605),(555,4612122914324849532953),(557,53174799067034486918234710443563302918),(558,16980386005),(559,53174799067034486918234710443563343878),(561,123709890871453),(564,3210048751039303434262),(567,10330469431197724491796),(579,1576312102623821902),(590,15054128484548450975773),(607,702645111263600673),(611,1603350193599184932),(612,9445872502354197782716),(613,8597155632980245651604),(619,196819964149847),(620,196819158491183),(621,391851654179504153),(630,436899745752399889),(631,4612140935872332218436),(632,10268852361),(633,37480722248663321169739820),(634,97019507005258390101475335),(635,224854490431537),(637,15906668685),(638,5111741693517791455449574748192925),(641,17181884645),(643,77380587498748243787415740),(654,124807321936022),(656,17181745368),(661,16020111946448387969302548),(665,1000348642757232654570198564870),(682,9445872501804106473676),(684,188022327238678),(691,37783433354946641343717405),(693,77682819070750988749480114),(698,1153060607929000084),(701,8458398706495536186236740628414484),(704,1139529467276009619),(707,213856219611140),(708,37782326446705681499455508),(709,216055242866692),(710,218254266122244),(711,4612100396326377136148),(712,213858904293420),(713,222652312633348),(714,224851335888900),(715,9113736533434378395812),(716,15385147558008749203476),(719,15385147558008749203492),(720,176478864670768),(721,414379000178327572),(723,15089544747482167164932),(724,1540282755446136851),(729,69951941785850744500964606805230690326),(731,3514649),(732,3547417),(733,1107986123713929267),(734,3318043),(735,3416349),(736,3547421),(737,315287709721722897),(738,3219749),(739,3252517),(741,3252519),(744,216057927548972),(745,216060075294796),(746,217707194990636),(747,210469454010749894714980565017),(748,125358352932996),(749,224854020571180),(751,18135842874288826065534996),(752,139103053717710),(755,1261021641035644935),(756,881497936505247464562423439365),(758,1824004580007124998),(761,3547447),(763,1711436584052023325),(764,3984951630218375110681),(767,1031444175731146949),(769,3547457),(770,3252549),(771,3318111),(775,4612140928723358785553),(776,3481929),(777,2941257),(779,222657145061452),(780,217709342736460),(781,1139541011611467950),(783,9335043388883103547537),(785,117108257235078),(786,4612100396326712680473),(788,436896997912608790),(790,76473819383094722090934476),(793,3514711),(795,1315106069726666765),(799,9445872513899271258316),(800,68916630976864701046227076),(805,29319845686888028388589600),(806,99516809379987),(809,15385071001765033975876),(810,3449189),(811,3481957),(814,3383655),(816,3481959),(817,7708078290577981584557795260669972),(819,563017580701925422),(820,26296350433634148407255060),(821,3023207),(823,140750441906321),(824,3481969),(825,972865490711134341),(828,36875853429412795251048468),(829,1657393389127606289),(830,15301517381),(831,4058720581118245339168),(832,100617461858437),(833,100616522317956),(836,950360136756641924),(841,7969682571958501474320),(858,29319661129369800717606937),(859,26297088370952190711504904),(862,972865490979594391),(873,9663881225),(874,968391031967482004),(882,6641530511650326749316),(883,26296424243129542303227924),(888,188022797295698),(889,1540284404713799759),(890,104465887043734),(891,454914145738465302),(894,114860497212369227316109380),(895,3416421),(896,4058770140507771895876),(897,11363577188362450542617),(898,3383639),(899,1585320400316006429),(900,3383607),(901,18740379584583234373206036),(902,25691961310803128658108438),(903,3416445),(904,563003284903133216),(905,37783433354953239219109920),(906,1747451633954234372),(907,762608847153317659686308298758),(908,84628386433217747979804692),(909,1765445692438265902),(910,15237433991081979469849),(912,1396149973036736534),(913,12544348973408069525524),(914,10268893316),(915,3210026231940245561366),(916,1153060609405583580),(917,14906410399176231149600),(918,12953575596),(919,972883632652992648),(920,14906410399175895416861),(921,792308828851619089900059754525),(922,563000535318634528),(924,17247993920),(925,427891448395448396),(927,99143871148965503710101574),(928,1391681012522254396),(929,1932097572764778528),(930,886468443387365297127413710864),(931,436900846740176918),(935,3416405),(936,13023838211936606199833),(937,1842001386330562566),(938,81919253839896),(939,29319919527919614859722784),(940,3514721),(942,19647332235247982129446932),(943,25692699239112873404039188),(946,707149264204234888),(947,12953534641),(948,11363577185613537116185),(949,2023510),(951,3320765255823988736044),(952,15101255873),(953,116010624778388),(955,117110606307475),(956,15827698275141298602004),(957,9445872513898734166197),(958,990910129817165977),(959,12953510023),(960,9445872497403912134830),(961,9335025395928627650708),(962,3416373),(963,1540282755445866503),(964,6491064339237608266384423516291078),(966,15237506048676554334263),(967,15238487838344264212505),(968,117110270566547),(969,959367336481177747),(970,1387207095077863444),(972,29319845709414273399390228),(973,3514709),(975,227055460081702),(976,15384967400829514850329),(978,209462804234262),(980,37782658546663396620116021),(981,1445688469291941908),(982,228710297731152),(983,1855518784765788192),(985,1112516666678870180),(987,19647258416744840497987604),(988,972894631594852445),(989,3449161),(990,3579082725450534092808),(991,13023842716634805641225),(992,3579091732649788833800),(993,1878069772278267964),(994,242665567619439931646781161497),(995,1589839396126556220),(996,37783433305410893599178784),(997,1387141674270367780),(998,100617461989524),(999,554002134573219925),(1000,1059703877337261229278270586909),(1001,1396207697866973237),(1002,71333560125763488272449669),(1003,13023815693936053395461),(1004,1107986125795016852),(1005,2810167),(1006,100617327853740),(1007,12544222866021097578525),(1008,37782916796576829731733536),(1009,1878069770869022805),(1010,1031441424804364421),(1011,10330559516384881221654),(1012,193520556802080),(1013,1585320401322909721),(1014,26297162157928486757777430),(1015,1441249191900184608),(1017,1950076232515354632),(1018,106115691421853),(1020,1585320401457127441),(1021,1531279404817883156),(1022,1044935180115050630),(1023,3121493),(1025,103366375415972),(1026,563005485268770886),(1027,8117414171977224265868),(1028,3547445),(1029,180325276311620),(1030,8302021240249244057760),(1032,17181630677),(1033,180326417088580),(1034,138544975421525),(1036,114861087508179586625601596),(1037,106115557138606),(1038,103915996954781),(1039,1711436584052219964),(1040,228704928890912),(1041,4058720595962860273696),(1042,3984933619668022067232),(1043,3579082725450534387744),(1044,3726679202636424069152),(1046,29319587432472643843104788),(1047,3579082728199178944532),(1048,2531609),(1049,229255422976068),(1050,3023169),(1051,99517749108884),(1052,11363577184513824161817),(1053,2695449),(1054,37782510923150869070585881),(1055,1261025489527685125),(1056,29319845686869884097691656),(1057,563005484933226578),(1058,864776896871931929),(1059,15053106167432971141196),(1060,12544222866021097775172),(1061,111225160306633757365321772),(1062,9445746381771072979101),(1063,19647332235236435579535368),(1064,19647258394216945212899348),(1065,6715317457704702353462),(1066,15238334717055304384518),(1067,123705863905296),(1068,1540278906014556182),(1069,10330415389651463372805),(1070,15571017941),(1071,1787975784867209222),(1072,8449599696438547423365),(1073,135255501217945),(1074,1585335794820972573),(1075,15571017881),(1076,1932166842198655008),(1077,972865490711117840),(1079,1783478785128718412),(1080,436900847076171858),(1081,11806208975238779371537),(1082,1441187619047596064),(1083,135255501316249),(1084,1711436585126076507),(1085,972895731307806868),(1086,562997787881807901),(1087,1860047125082587158),(1088,180324604780561),(1089,12544348966810663755796),(1090,140753998979285),(1091,9076811514592278274246),(1092,103366240018453),(1093,106115557081245),(1094,959353042293014660),(1095,209464213676117),(1096,3984951637364395507720),(1098,160949736560846396540644941828),(1099,972869339471618183),(1100,1013428675696337044),(1101,846780004411676652301242171414),(1102,1711436586065633340),(1103,7121298999746992775313),(1104,13209409035682053406742),(1105,1013431976379195575),(1106,103366240837765),(1107,124807187701924),(1108,124806717800596),(1109,196819964059686),(1110,1441187618913198097),(1111,14020088513048594620445),(1112,9298023808193663434908),(1113,14020088513048997437500),(1114,1107986125795221654),(1115,122113314260270412535881760),(1116,8302007727800893079709),(1117,117112149426308),(1118,196819360079910),(1119,123709555220663),(1120,6494006103054195196039),(1121,1153045212618424492),(1122,954848893111279751),(1123,104465887043719),(1125,139101174472878),(1126,14020088505353087189077),(1127,14499379546461262888964),(1128,1135032458745126981),(1129,19647258416744840498020384),(1130,1153060605781270688),(1131,103366241173637),(1132,15385147566807594008612),(1133,12544240884268098887705),(1135,27808430103891370167140360),(1136,3579051193653321211912),(1137,1787959290313760772),(1138,292766962805800977),(1140,1139540462862303411),(1142,120960709206164),(1143,1823973793681547270),(1145,195721459179588),(1146,12987070831176964505632),(1147,1711436584052072507),(1148,114861087508179586625798212),(1149,107607384908447333017559072),(1150,123708011634841),(1151,887312492832915590),(1152,1477234008655077393),(1157,228704995819558),(1159,8412688192243149996164),(1160,202317522280496),(1163,123159329734855),(1164,9445602263833278390417),(1165,29319919473846178935898120),(1166,9297978721614351212598),(1168,869294244891959444),(1169,19647332235249081641074710),(1171,7674638264415596716172),(1172,6493974569610130817159),(1173,12544348966810663755801),(1174,1603350193599430733),(1175,130307430326404),(1176,1396151622304153647),(1177,51508761352611926305290433746654371844),(1178,17181630617),(1179,139104731537624),(1180,139103321907353),(1184,29319919527921814218211350),(1185,139104731463873),(1188,222658554445900),(1189,74356907868128918732193926),(1190,9076770979996205498502),(1191,118761685434515),(1192,24025776207),(1193,7969961801733609947271),(1194,972865490711117959),(1195,227056533684262),(1197,6457112614906776092808),(1198,9076770979996407218326),(1199,1139528917520457876),(1201,139102651064513),(1202,84626762872026988114264072),(1205,990910679573217349),(1209,1031423832416821381),(1210,107606942218116409841975316),(1211,195720318328868),(1214,1387141674270367764),(1215,990910679573217413),(1216,12986944727638283100185),(1217,10330613566177009647636),(1225,11363577188362316300317),(1226,972883632652992660),(1228,9335178530960543547549),(1230,972863841443676296),(1231,30528992813381748808515604),(1235,972894631594926228),(1237,122060220833927),(1238,9076770979996205637767),(1240,9335025395928627650713),(1241,1139528917520195737),(1242,1153060607593439420),(1244,752184710319382660),(1245,990910679572709523),(1248,11363649242107861958661),(1249,767542169494614107608850989078),(1250,8302034753247350751389),(1251,138554371571901),(1253,11806353092076257116189),(1255,1107986124788383891),(1256,15571026103),(1257,140753998880921),(1258,126035018141776923609833493),(1260,1044952223686361241),(1262,127557644509337),(1263,762645420148287538240942415892),(1264,104465886970006),(1265,70126147164367078200475797),(1266,96718677692073663508422681),(1269,99516071190662),(1273,1842018980395655174),(1276,436899746087698440),(1278,15385147558008279416877),(1284,1135042361061736640),(1288,1130524467044843668),(1289,3320796782121629925382),(1291,972894631593811989),(1292,4612122914324513988628),(1293,972865490711117957),(1294,188022327025683),(1295,3394592769463074103316),(1296,4612140935322240778272),(1297,84122438541444),(1298,196819964174423),(1299,1324087980348203017),(1301,118207768879236),(1302,432397797070323788),(1303,188022327492630),(1304,195719848419405),(1306,7969961813278951940243),(1307,11437373172956055117849),(1310,180325746081860),(1312,15385134050510213890067),(1315,7969961814378463568008),(1316,11806353092076257017881),(1317,135802303979684),(1319,127557778727065),(1323,3984951637365066612804),(1328,10330424396850718212115),(1330,1387177408666705956),(1332,1842020078028251140),(1334,202317522141229),(1335,499951791480946764),(1338,196819158556719),(1341,123625283020400499682852868),(1345,9076667379610442629270),(1349,13209192868947253706775),(1350,14020088505352482988085),(1352,1819489987679658030),(1353,195719848296484),(1356,972865490711117969),(1358,6494042131851214160008),(1359,707149264137109638),(1361,125906699346101),(1362,12819292332),(1365,6678405983748827086872),(1366,11363649248705133297709),(1367,85768417288277),(1369,12282159236),(1370,1842018978516606982),(1379,16510656728),(1380,85772108210197),(1383,100615448477828)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722852,get4 s2722852 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722852 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x177438489330235 0x238c12385e50b6e 0x28920b6c6ab0baa 0x177432e89770a12) (w 0x12820c8c5e30cae 0x131428583290f72 0x178c32b84b912ee 0xf5c20d85e50eb2)) (q (w 0x68418781910dc6 0x1e142fe86ab0122 0x8c4041807702ca 0x1a720cec6dd001a) (w 0x6ec00480b5010a 0x23b41148581012e 0x1c6a042c4770836 0x29d42f485d102da))) (q (q (w 0x1b8c0c88a490972 0xa9c15886bb010a 0x6842c2819d0566 0x20c04882ff04be) (w 0x1dc0b284950d56 0x3437686dd0462 0x178c32b85dd0cba 0x1e142fe85e50b6e)) (q (w 0x41c0858008810b 0xa401286d4816b 0x43c4a6416d87ae 0x9a412282470d96) (w 0x12441b889a7012e 0x5b405a83890926 0x68420d83d70a72 0x98c04b879482db)))) (q (q (q (w 0x6844e881d10996 0x1e4c00441918a76 0xacc14786bb0392 0x676134826d048a) (w 0x9940e4824504c5 0x1bbc3c982b50012 0x67405181150d76 0x97c0d0853b0322)) (q (w 0x1aec08a87828323 0xad415980970dde 0x97c12387cb04d2 0x1b2c5598190833b) (w 0x1a220c8c1a1033a 0x266435d419d9566 0x1f2c15a82b30dde 0x14b41ed819d0d96))) (q (q (w 0x6ec10382030322 0x646376825f0342 0x1aec08a847707fd 0x9a415a82b30dde) (w 0x45612f82470f96 0x1bbc35d847702a1 0x54615282b50566 0x91428f81e90515)) (q (w 0x2784070815104ca 0x454365853b154a 0xa401181ad004a 0x2140b686e30322) (w 0x1aac04181a10dda 0x1b74006823100ee 0xc42c9872a8047 0x46c08f883f0136))))) (q (q (q (q (w 0x1c142db85fd0063 0x17742f287850e12 0x38405a86e30f96 0x3ac01840858d56) (w 0x16dc2ee87050e12 0xc63c285fd0bca 0x269c219849306e1 0x106c1eb88ed0712)) (q (w 0x1aac01887ca822b 0x11d44a780da8063 0x12441b885ff07ee 0xf5c1c481150926) (w 0x21401886e30836 0x20c048825f0342 0x1b2c11880770d56 0x8c0da81af0232))) (q (q (w 0x17fa018c6dd001a 0xe2421c83f70926 0x11dc20d83d7016a 0x26c053830a810b) (w 0xd2c0e0852b042e 0x21437180eb048e 0xad415986ef0d76 0x6bc08c86cb0062)) (q (w 0x2440b28023036a 0x1aac0d0808300ee 0x3636e800d0462 0x2a0a011c7430cb1) (w 0x9bc1b840318fba 0xdc203bc47508ce 0x15a2041c47508ce 0x2ea042c2c109d6)))) (q (q (q (w 0xb8c0a940918302 0xdcc19c40b58296 0xaec0b9830e8177 0x1a34050826a822b) (w 0x25dc32d86571012 0x32c35d411989ca 0x1aec4d886ee82a3 0x10920b2c2b50566)) (q (w 0x7c45d416d8196 0x5b44aa812b07f2 0x10a4065819508da 0x6463ac865882db) (w 0x8e1db80230069 0x12ca0cec00301b5 0x1f1c24d41ad891a 0x7363f18820836b))) (q (q (w 0x12820e8c88f1199 0x941fe41d98522 0x13c026858c83d3 0x106c1eb840c8407) (w 0x1bcc3b742058a72 0xdbc102847a842f 0x1cea102c37d122e 0x2122114c49f087a)) (q (w 0x20cc33642318656 0x204212cc67b09ca 0x22400442638b0a 0x672044c9ab0712) (w 0x222c403419d800e 0x98211dc23b0482 0x224476424180a2 0x9961eb841b12fe)))))) (q (q (q (q (q (w 0x9a637f870f1031 0x1d3c19884e512e9 0x29c467426b8dfe 0x9c607e872e84df) (w 0x57614c81ff02b9 0x102c202851b1515 0x267a142c65d0e0a 0xf3405842998a36)) (q (w 0xabe27c82d68163 0x6360c684290605 0x228a160c53b1285 0x15f426442c5891a) (w 0x6e606c81b885ab 0x11209ac2f30269 0x108c45c404587ba 0xb762be857485af))) (q (q (w 0x9fa102c39b0409 0x344320427f8306 0x8ee0cb823a85c7 0x2d20e0c0e70381) (w 0xdc205ac2a1041a 0x7ac45841338266 0x15442168564841b 0x47c0738ab48543)) (q (w 0x2ad453042f38242 0xbcc027804d0b2a 0xbe615f841485e7 0x1432061c0c31375) (w 0x80c2ea430b89e6 0x11c40c381ac8627 0x13720d6c41f0afa 0x47210cc219043a)))) (q (q (q (w 0xf3417a421d9076 0x66e0cd8a9885eb 0x28aa18ac0fd0251 0xce60c581251436) (w 0x13a41aec39109ad 0x15942b485150aa2 0x45611a811486c3 0x936155824d1245)) (q (w 0xa021b9c0eb09e9 0xa06384870510b2 0x98219ec33d07fd 0x22dc43a43798776) (w 0x134101859303ea 0x1c3c4c1811f013a 0x193c32286030b72 0x114c325409d8fd2))) (q (q (w 0xfea0fac1770576 0x145c3e1437b87b6 0xbac524437d8c8a 0x27447185d5045e) (w 0x193c30187350fae 0x1fa4322870f11ee 0xd24413409d82fa 0xf4c3ab43898752)) (q (w 0x1404411439b8902 0xe8e2298980873b 0x1642023c39f008d 0xec0e543af85d6) (w 0xee607385e6876b 0x1021eec0bf1329 0x2f413a40418742 0x206c35f43a184aa))))) (q (q (q (q (w 0xb4e16986be880b 0x105645389e304f1 0x2a72212c44d0db5 0x1dba11dc88b0476) (w 0x18c03d442d845e 0x1f7c28b87c880f7 0x1284322874f057e 0x112c1f344338896)) (q (w 0x119e06a888c888f 0x270a239c0ab1431 0x25f40758a37057a 0x18ac40485f3048e) (w 0x72a23cc0ab0e46 0x23fc43d447b8446 0x92e1258a408913 0x122e01d80390511))) (q (q (w 0x124622584530d61 0x233203fc51900fd 0x5f451044b38ffe 0xf2c20644c3856a) (w 0x84c421834508fe 0x15ea109c44b100a 0x48446f85b10876 0x15442408712898b)) (q (w 0x132e15c85da8993 0x236a03fc07f04cd 0x12ce27284590966 0x23b2267c423117d) (w 0x112c0e644d788ee 0x1bbc22b8478839b 0x1c8c37744798066 0x239434e44dd8066)))) (q (q (q (w 0x1bfc38788f889bf 0x106c1fb44f589ca 0x35c490450987ae 0x3ac237450b8d7e) (w 0xa0c149826688df 0x3ac2f885e5146e 0x20c19e4283848e 0xad44be429386e2)) (q (w 0x936174824c867b 0x1e1a1d8c2350761 0x15440da40ef81de 0x35400441b5887e) (w 0x159a28cc4d70b02 0x14b627284590f9e 0x45608a88350cf5 0x14de272833104d1))) (q (q (w 0xd6e235835b0969 0x1afa244c4890d7d 0x5dc416427584ea 0xeac1c7835e8a7f) (w 0x2721afc66d0c1a 0x18c1e2409d8896 0x2222099c1330296 0x14dc13584c7054a)) (q (w 0x25020a5c3310dfe 0x46a135c4810882 0x4ee2fd85af0276 0x13c42d88311381) (w 0xa6614c875e871f 0x1d721c7c0a7071d 0xa4447a44c7854e 0x9a41f182668523))))))) (q (q (q (q (q (q (w 0xe42134c7850e1e 0xdd6287851306ea 0x1ea21f1c3290cc5 0x11841ec450f8972) (w 0x1186062864c87b3 0x9a229bc46d0185 0x286272870f0142 0x41e1ef81070821)) (q (w 0x221a134c2e9075d 0xb4435f43af8a72 0x11941b6855485a3 0xf7e46b86be86db) (w 0x104602780a70239 0xa121f6c0ab07d9 0x154c12542858696 0x106620c86be8497))) (q (q (w 0xe6a06bc0d70d7d 0x85410b439b887e 0x2794187851f0492 0x180413381f3087e) (w 0x16dc3c285990e0a 0x5f415a85b10b5e 0x1196059885e842f 0x163a064c0c90d7d)) (q (w 0x1bd435f454f856a 0x85c22785988aab 0x95435f45618b62 0x5f410b812084ab) (w 0x7cc1a68266842f 0xd36184830f042a 0x158e0b780a303e5 0x1afa0d5c1ab0d7d)))) (q (q (q (w 0x9dc35f427384e6 0x6de0db86be84ef 0x1afa161c2c30d7d 0x34435f42cf859e) (w 0x9e613c86be81a3 0x37a06dc25f01b5 0x34c35f40df84be 0x30606086be81a7)) (q (w 0x1afa05ec0bd0d7d 0x33435f40c5818a 0x36606c86be819b 0x1afa0d8c1b10d7d) (w 0x94c35f425184a2 0xb2616486be84a7 0x6ea0d9c1b30d7d 0xb7c35f41bb84be))) (q (q (w 0x159e40186be85bf 0x1afa2bac7d90d7d 0x1f3435f457b903a 0x164645286be8b1f) (w 0x1afa2cac8370d7d 0x22d435f42cb8596 0x167645386be8b37 0x1afa2d5c8a90d7d)) (q (w 0xe1435f4095812a 0x16b646386be870b 0x1afa2dac77b0d7d 0x27ac35f45cf92e6) (w 0xa8e15186be8bcf 0x1afa2f4c77d0d7d 0x73c35f45ef93b2 0x17c651a86be839f))))) (q (q (q (q (w 0x1afa2ffca4b0d7d 0x2aac35f4297852e 0x18e655186be8c3b 0x1afa2cbc5970d7d) (w 0x97c0464445888a 0x6e60dc86be811b 0x1afa320c25f0dc9 0x1ddc35f42e385c6)) (q (w 0x67612f819c8c97 0x2d2326c7e50d7d 0x1dcc35f40b584be 0x196634086be84bf) (w 0x1afa20ac4150d7d 0x52c35f43a18742 0x118623086be8297 0x3c1f4851f1071))) (q (q (w 0x91c4c943e98022 0x196e07185928a3f 0x132a331c5ab09a5 0x68c0aa42ab8556) (w 0x1c3c03f44cb857a 0x5c0d3407f8f0a 0x1c3c46c84f50bee 0xcc377401789ca)) (q (w 0x7bc12b828c834f 0x14a6294827689eb 0x19ee12382b31245 0x1a06272844b03a1) (w 0x7ba0e8c4e503a1 0x9a438a415f82be 0x8d40bf867e84d3 0x189c32b88f28d0f)))) (q (q (q (w 0x4aa32bc3310ff6 0x4c13646898192 0x4e2df8785027e 0xd5a09fc3ab0a19) (w 0x14e420f83af008a 0xebe43e81a6808b 0x1e62022c36f0089 0x5dc41745bf812e)) (q (w 0x6c413c4697889a 0x1b8c01986dc8d63 0x15dc1c0862c8d7f 0x53a235c46b0a0e) (w 0x11dc4cc813109f6 0xad405041318aae 0x13ee2a888b28143 0x141e07180e70b0d))) (q (q (w 0x1ae22c3c91d0d85 0x1b0a212c491084a 0x20240fc449190a6 0x1284148864f0a0e) (w 0x5d425041f98156 0x1c3c37e4175877a 0xdbc23e42918e9e 0xb4c13a436f86d6)) (q (w 0x16b4567855488fb 0x18b605585de8a0f 0x1b8c21080cd0671 0xe8418d85f08673) (w 0xce40048421126a 0x16409443398dc6 0x1b8c210818b0202 0x14d413a43398672)))))) (q (q (q (q (q (w 0x2f412a82768743 0x84e10986ec84ab 0x2b1a2f8c6731445 0x1ae621086738a72) (w 0x190c333865d12a1 0x1f2425087e10a2a 0x1ac606686b08dab 0x49c01e83a10825)) (q (w 0x112453743a18202 0x1a1c2768307087a 0xce403e86dc89db 0x91c05841cf839e) (w 0x1aec0c986ca8163 0x23f43654193805e 0x17dc1b043398dd2 0x1e6c32e868f010a))) (q (q (w 0x116419c87df0c42 0xf340e78193057e 0xbc0a682da8327 0xccc30c80ed0b46) (w 0x120424183e50656 0xf340e78871076e 0x64a017c44b0326 0x1aea058c1cf0162)) (q (w 0x1ba42c180b1029a 0x160c374402f805e 0x9c44a785f08163 0x64e210818b01fa) (w 0x3de21080f7129d 0xbc0c9c1930dc5 0xbc0d38192805f 0x286c004402f8dba)))) (q (q (q (w 0x1c92079c0f301f2 0x109c095872f019e 0xf72067c18b005e 0x16402e80090e4a) (w 0xbe0178427019e 0x33e2b9831b0af1 0x3e622981710f91 0x62e25f829d0d49)) (q (w 0x94401d853b051d 0x1bc024419381f6 0x1be0c9818c8093 0x1bc2f384291131) (w 0x63629d857480df 0x1aea037c06f0dd1 0x1bc0c681770192 0x944087406f81f6))) (q (q (w 0x164403c8148821f 0x5f434d407980c6 0x5fc35241498d2a 0x7f4460419382f2) (w 0x15ec03380090ace 0x2a9417d80d30182 0x15540c6828f0b36 0x5240b582510a76)) (q (w 0xa2a0e7c06f0326 0x2a942bd801d12b6 0x165413a827700c6 0x73c559853b01a6) (w 0x5ac12881930292 0x118c099401d80de 0x34c00c83bf0782 0x42410f800900e2))))) (q (q (q (q (w 0x14ec1454019820a 0x6612882fd0032 0x15ec00480d300f1 0x5ac00c81050212) (w 0x19640044019803a 0x1bc08481050c3a 0x5e434e401d8272 0x1a0a00cc019003a)) (q (w 0x63414780d30182 0x6600c82510a76 0x1aea00ec06f0d55 0x6600c801d02de) (w 0x7637788f30dd9 0xf62037c25b0269 0x64c0a440718846 0x34e06a829280f3))) (q (q (w 0x1fa03bc06300ed 0x2b4009407f856a 0x41621f84c88027 0xec2084c18f0475) (w 0x7dc2164133877a 0x2a605483e8826b 0x1bdc01a855d13a9 0x2a4c17a807d0972)) (q (w 0xf34517862f0dfe 0x158201ac331034e 0x6cc269407d856a 0xc7c0e2888a8293) (w 0x63608682f70512 0x16c04041938486 0x2a32032c065047e 0x1eac39541cf8896)))) (q (q (q (w 0x7544e7800883ef 0xfaa0eac05d00b2 0x4fa0fec4590662 0x8e4493413f89fe) (w 0x5600a81a88477 0xab41248a6504ce 0x257212dc5c50ba2 0x11e29e83d7008e)) (q (w 0x217206ac0d50111 0x14c4268427189c2 0x11a05ac3f9016a 0x252c4ae40478206) (w 0xa4e270854484eb 0x9d214ec1b30bdd 0xf44ae427587ae 0x138414e403d8072))) (q (q (w 0x31e0638124853b 0x95400441258d7a 0x76e02c805d03b6 0x77a17dc0571251) (w 0x80a18dc28b02ba 0x1cc0b44339943a 0x7bc0d581e686c3 0x1aea01dc1c70076)) (q (w 0xec615282d90a3e 0x182091c1230d99 0xec0ef401b8036 0x80410381e68077) (w 0xef60ea8128840f 0x2f42ba43bf81f6 0xb9c18640bd81ea 0xc3627b836881eb)))))))) (q (q (q (q (q (q (q (w 0x221e0c51b12a1 0x1c5c09f43d980b6 0x2a342a8837487bb 0xad413484e5113a) (w 0x13a42b4437585d2 0xfa61ca84fb0c32 0x111a1f5c1950d11 0x112c3a7870f103e)) (q (w 0xa1c0ae81dc885b 0x10fe121889e850f 0x66419282371099 0x83c1bf83c2888f) (w 0x83e033808104ba 0x9ca12ec4f10251 0x8fc040437f84a6 0xa42040c18300ce))) (q (q (w 0x13440a484e30652 0xc2e1c8830a8523 0x9a1e1c61b0af1 0xab417644638b3a) (w 0x17b4071898285db 0xe8424444c98b26 0x10742f480d10ae2 0xf6602b83d88743)) (q (w 0x1e22023c41d008d 0x2abc36e441d88be 0xc2244c7e908bf 0xc611e8237021a) (w 0x1b5c34e81930d95 0x134e0e288ca8327 0x7c41588aa513bd 0x293c0c083bc83e3)))) (q (q (q (w 0x14f435584210206 0xef612484c68207 0x53c04587d501bd 0x2a94166861f09f2) (w 0xbf6034818305fa 0x95c0e282cd0785 0xbf414682890a5e 0x8b4186838d06e2)) (q (w 0x17f43c281f084af 0x95c33f8a490722 0x13b408684390d3a 0x10ec1f08401077a) (w 0x44c29e8449087a 0x8a0f8c17d0156 0x12e4271870114de 0xb34376867d0af2))) (q (q (w 0xa2429781c502c2 0x10ec200810d051a 0xedc29e8449087a 0x40c0be81f105ce) (w 0x8e22586ef0d96 0x882081c4f10605 0x38c2ea83490406 0x19fc385822f061a)) (q (w 0x1d741de82b10722 0x5860be8247076e 0x202426481f30279 0x13402786030b72) (w 0x2ac24f891b0c9e 0x9f44ab41f182fa 0x91c38185df0bba 0x2c26441f38156))))) (q (q (q (q (w 0x4bc33b80df0b72 0x2a440a9814f1222 0x1a40f982a50602 0x70421c818306e2) (w 0xe341cb85c30d3a 0x10040f8873b0726 0x44c12383b707c2 0x2ac0b082eb02fa)) (q (w 0x10ec21e84490046 0x108407b825c8017 0x1aac034c18101fa 0x60418a400b8016) (w 0x1f9c05488e281bf 0x16e4404874f0242 0x175428886770cda 0x5f405582b10602))) (q (q (w 0x13ca054c2e905d6 0x484008800f0532 0x16dc2c98a6d0a1a 0x179407180e70ce2) (w 0x1c0c31681f70bc6 0x5f405582470152 0x1b72007c2e905d6 0x1eec409400b8016)) (q (w 0x127c2098647068a 0x11fc29c83b70216 0xf5c13285090652 0x5f435540a98836) (w 0x26cc20d85190152 0x122005c43b0016 0x56c523404980ae 0x42e005845e8153)))) (q (q (q (w 0x54e320819d04e9 0x1b2c11a82470f6d 0x1aec15981618d3a 0x1540b5815b008e) (w 0x13c400481010252 0x25fc04b8153017e 0xf5c132841b11da 0x10ec00585390216)) (q (w 0xbfc24a82628017 0x42c22586dc8217 0x196c0fb41f18016 0x7ce05582470c5a) (w 0x3c33f88950e19 0x68c0f982a70722 0x1bac468838f0532 0x91c0e080ab076e))) (q (q (w 0x7dc4a4800e83e7 0x2ac12383b70bae 0x19dc10187f283ef 0x8bc071830b0baa) (w 0xe44007867f0e1a 0x12f40fb82b1054e 0x3e1db80ab03e6 0x8a034c0690d51)) (q (w 0x1094034817d001e 0x7c436d8449087a 0x13d2005c00b0216 0x544355400f954a) (w 0x23b44bf81528047 0x1a629c83d70836 0x1ba2085c4030dd1 0xe620a8c265091a)))))) (q (q (q (q (q (w 0x10d4258840f0392 0x54436e4153821a 0x83a0a8c00b0876 0x4bc1ec8009004a) (w 0x60c30f814f05f6 0x19c11f82e103d6 0x4be00586e880cf 0x12340a9414f835a)) (q (w 0x1141044153883e 0x1e142fe88ad0d3a 0x54c25886cb0e06 0xad424681870d56) (w 0x40454f4153883e 0x3dc27881290256 0x4bc20f8153032a 0x10ec0a8814f0dde))) (q (q (w 0x4a603486dc8203 0xa2407f81c5001d 0x100c37740ff8a3a 0x1aea0a7c6e9025f) (w 0x4a40a8c14f08b2 0x4a6080800b0876 0x2425384f112a5 0x23b44bf89d3017e)) (q (w 0x108429c83d704ca 0x54437486dd02a7 0x2c21d81010252 0x79c02b847a8017) (w 0xa940d0843f03be 0x40612187030ed2 0x5ac0cb86d30989 0x117c16c80f10cfa)))) (q (q (q (w 0x138436e80ab0dda 0x10ec36b88110a8e 0x2c2ad87390a72 0x205436e40f18d56) (w 0x1bfc1db87ac8253 0xf44d681dd09ca 0x3437786ed003a 0x1a41948ac708ce)) (q (w 0xf5c284841b11da 0x4a401ec53907c2 0x1a637480f10876 0xd9c031805b0211) (w 0x6140c64063830a 0x1a63b8806881e3 0x1b5a084c41f0ce5 0x1b5a034c00b00d2))) (q (q (w 0x2e0058069005e 0xc629e803101e1 0x212a034c7d703f1 0x1a43f440f190f2) (w 0xc82034c3b7039a 0xbdc094c28909a6 0x1d044be4151821a 0x180c2dc845a831b)) (q (w 0xc4a071c0e701c6 0x48410a8295010e 0x158c0a0830f03b2 0x5f415980a31396) (w 0x39e1d4880a810f 0x1441d8866f0d39 0xcc431588e11012 0x1ba436e86bb11b6))))) (q (q (q (q (w 0x5062bf86ab0dda 0x5440cbc1d30511 0x504365810d05ee 0x151c281841b083e) (w 0x50636b85390afe 0x240434e82431231 0x19f43fd86270c22 0x2ac16c85030dda)) (q (w 0x1b5c37487390dba 0x106c29c81410d56 0x21a0a0c55b083e 0xfb2043c8090b82) (w 0x197419583e70782 0x190c3cc85b90e9e 0x5f41db864f0c8a 0x1ba436e87eb0156))) (q (q (w 0x106c00581410d56 0x5c42194141883e 0x68623986aa82a3 0x1b5c03480310d95) (w 0xedc0a886bb08ae 0x1c243e981de80d3 0xb9c39685dd035e 0xc4121843f0202)) (q (w 0x5ac0bd869d0326 0x1aec0d082a500d2 0x1b5c37684e102a2 0x1bbc1db845703a2) (w 0x50435586e90dba 0xc620f841b0016 0x36a034c70f07d1 0xc487803d0106)))) (q (q (q (w 0x3841cf894f04ea 0x14e4563894303b2 0x1ea080c3b707ae 0x814020890f07b2) (w 0x103406a842f020e 0x14e4563894304ca 0xf2020c24307ae 0x1a7402084930106)) (q (w 0x14e44a184950d76 0x40401ec17102f6 0x191437f801c8083 0xca41db803d0942) (w 0x2b1c020809707f6 0x14e44a186dd07ae 0xf410986ee807b 0xc456389430016))) (q (q (w 0x204a01ec6ab0a72 0xe7c1a285e112d6 0x191c07087bb12ba 0xf5c1db87e903b2) (w 0x1aec26b86dc8083 0x1ce40be804080f7 0x1b742ad85391022 0x28c03d40418016)) (q (w 0x1060188041012e 0x19f436b817d0f31 0xedc02080ab158e 0x2c018803d0a72) (w 0x1bb426186d68083 0x1042c282930dde 0x125401885390016 0x3c201ec6ab007a))))))) (q (q (q (q (q (q (w 0x1bfc3878671125a 0x191432482ad057a 0x12e41db87e91442 0xf4085404189ca) (w 0x25443338a8c80f7 0x17ac32f86911262 0x6342cc88090a2a 0x20e15a8247067a)) (q (w 0x1bb40418a170a1d 0xf5c37487710dae 0x3c63b886e881ab 0x3c413182c50d95) (w 0x1ec377867301aa 0xf60058031007a 0x1b7437680ab0cad 0x1aac3778539158e))) (q (q (w 0xf403d80310016 0x25c02a81608063 0x14e407e812704ea 0x1b5c0b280f709e2) (w 0xc421083d7005e 0x11c0548406807b 0x1aec0bb803c808f 0xf5c21089b10dae)) (q (w 0x13c40238031005e 0xf6018842101ee 0x37c16d853f0d75 0x1b5c37686dd0662) (w 0x3dc27886b9076e 0xf40188421005e 0xbc21085391412 0x191201ec6e90062)))) (q (q (q (w 0x188c0954047885a 0x128c25589ab00f7 0x14e444280a982a6 0x35607b84f10842) (w 0x1bb436e867d0a1d 0x1bbc35c802f0dae 0x3542108539126e 0x2e018800b007a)) (q (w 0xc60ef83b503cd 0xf60e187f5088d 0x1d1c1b281170505 0x356075834b076e) (w 0x12742e682850c85 0x80c534859310de 0x3a40728221009e 0x5f4051872708a2))) (q (q (w 0x46a06fc34b076e 0xda4026875300fa 0x5f41cd862904c2 0x1d4c10b407d8696) (w 0x120c43783690406 0x3c61a5817d0736 0x164c31a86030e55 0xf4c3d282a081fb)) (q (w 0x1fc30683768203 0x18ec274826f0106 0x3ac0808485145a 0x20e1a58353056a) (w 0xc7a080c5a1061d 0x99a083c1851116 0x16bc3c287050ab2 0xc3a085c11d0b62))))) (q (q (q (q (w 0x1e143008533042a 0x6942d885b70b26 0xacc0f68121109e 0xc5c3c0411d8146) (w 0x232a090c31d046e 0x5061918325046e 0xedc24d837d10e1 0x19ec556813c82a3)) (q (w 0x185c2fe80ed0f0a 0x91c0bb873310de 0x50a09ec4830902 0x9b431b812d0882) (w 0x2b44e080130b8e 0xba411985930baa 0x16a407785bd05d6 0x1c1439589cb061e))) (q (q (w 0x190c30188090b82 0xedc24f864f0c8a 0x4e12382b302ee 0x2b62d480ef016d) (w 0x6943ac87070279 0x91c18788d30c02 0x15403d40b78566 0x13c444b81dc80ab)) (q (w 0x18ba03dc0bf0c46 0x2cc517885f00d2 0x1a60d383cd048e 0x18bc22a84431135) (w 0x69c1e6807f0a9e 0x794112816880ff 0x190406d80610116 0x6741fa87b3004a)))) (q (q (q (w 0x79c4dc81de804b 0x941fe833f099a 0x1ca42bb88cb0622 0x4842a385230a4e) (w 0x1f22012c4e10afe 0x1b2a045c2bf08a6 0x1b8c35d86e9107a 0x2fe00586ab0dde)) (q (w 0x140c1f8800d0f65 0x10ac1f084e1004a 0x67c05f857f0016 0xe2c010806a804b) (w 0x861f7808d0ada 0xf6c049811102d1 0x232c0e3802107fa 0x1d43968321058e))) (q (q (w 0xe92010c36b055e 0xd640e58073044e 0x18fc1b88a11033a 0xdb425d800b0042) (w 0x340ee40218afe 0x862a083e10042 0x4440e5847b06c1 0x155c0028003026e)) (q (w 0xe31f83710686 0xa9436586b50d55 0x1b8c0018381000b 0x6ea001c57f0016) (w 0x7740148343055e 0x15fc1b680210006 0x7a40dd40038242 0x1ca431f84f90706)))))) (q (q (q (q (q (w 0x151c0f385230a4e 0x1aec090857f0006 0x6e0ce801a8007 0x1b8c1fe80051369) (w 0x10dc0b440058016 0x1c01c80370e5a 0x24bc03082af019e 0x6c002801f0686)) (q (w 0xe2bf86bb0006 0x1aac02880a31081 0x10ac0128002800b 0x1aec002843b078e) (w 0x2c05f86e9076e 0x18fa001c16b033e 0xa2c282852f06d6 0x232c0ab81c50456))) (q (q (w 0xbdc09083210252 0x1e0cb8128800b 0x384355805112c9 0x128432785b9000e) (w 0x5ac28180050876 0x14ec2bf854705ee 0x27e2002c3b70d76 0x1aec028834b08a6)) (q (w 0x1437786ab0dc6 0xc374816b0016 0x246a001c69d033e 0xedc35580510146) (w 0x1a740b586e90d76 0x63c001c00308fe 0x1b2c0758726800b 0x1aec35586d7000f)))) (q (q (q (w 0x1400dc00b0dc6 0x180c2dc8086800b 0x37c250801f8c9e 0x63c35586d7076e) (w 0x9ec001816b0d76 0x1ba400586e3000a 0xafc22981508007 0x1600586e30d76)) (q (w 0xedc028834b0d6d 0x63c355869d0d96 0x1b8c001816b0582 0x12e403640218016) (w 0x2b1c3f586ed0c86 0xd2c1db822101be 0x14ec35586d70146 0x1aec010801b04f6))) (q (q (w 0x2c371800302d6 0x2b1c37640218dd2 0x1b2c02080258a76 0x1aac377883d08a6) (w 0x1ba400586e30d76 0xe0b580030042 0x1384563852509a1 0x2dc010c4e30dda)) (q (w 0x4cc11a80298202 0xedc0b581890d3a 0xacc00586e30dd2 0x5d201bc02f0dae) (w 0x23a4300843b0eb2 0x2a940ae88730402 0xa3c14481dd05ce 0x75409386230392))))) (q (q (q (q (w 0xacc0b5869d01f6 0x277429d802f0dae 0x3421380370d96 0x1b8c37486bb0066) (w 0x624001800b0d7e 0x4d41ce40378006 0x120c2a9866709d2 0x114c1cd808b0fc2)) (q (w 0xd2c1db82b3000a 0x1635d86d70dde 0xbc37186e9006e 0xe005816b0006) (w 0x50201bc57f11a9 0x15fc075870b05ce 0x28c001801b0d96 0x1b8c35d86ab02e2))) (q (q (w 0x7c3f5401b8016 0x9ec01b86d701be 0x1aec35583b70036 0x1ba400586e30006) (w 0x27e428a87be8037 0xd2c1db80f90fd2 0x1aac15f8453107a 0x6c37186bb0dde)) (q (w 0x5c4355401b8016 0x6e37486bb0036 0xa200fc3bf13b9 0x1ec43540298566) (w 0x1b5c014822d046a 0x4c21383b7005e 0x7a009c02f0dae 0x109c00986cb0a76)))) (q (q (q (w 0xcc35d86bf001a 0x1b5c0bb800b0dc6 0x5dc00286bb005e 0x1b8c37486bb0dae) (w 0x2c001801b005e 0x19743dd87448007 0x109c02a40058e0a 0x1efc1d1401380be)) (q (w 0x6e0b884530f7a 0x1aac34e81890025 0xbc35540138dba 0x2c371401f8dae) (w 0xce22e81228053 0xc3778029034e 0xf4c27f8484806f 0x28bc3c6840b0c7a))) (q (q (w 0x3ac1a5810b0672 0x25f42ee87050dce 0x1b2c24a82bf0146 0xde0018029006e) (w 0xce0d380330ddd 0x1b741e6852d0dd9 0x14ec2c184cf0a06 0xdc01480330dae)) (q (w 0xa2019c01f0006 0x1b72003c033000e 0xa437781a708ba 0xc242dd82f8806f) (w 0x5bc15985fb0bba 0x12e4036811c8083 0x5bc211821b0dda 0x1c9c07480e504f6))))))))) (q (q (q (q (q (q (q (q (w 0x1c9c07080410dba 0xdc014853b075e 0x1e0198003000e 0x5cc08a80210201) (w 0x4c00683bb046a 0x861f084230566 0xdc01083af0db9 0x1c37180330006)) (q (w 0x4fc3b740038016 0xab415e81bf0cea 0x1de422a84430abe 0x3ac50f824f0fda) (w 0x1e1a583cd048e 0x532001c0030d75 0x8600186d70e72 0x782019c4f11339))) (q (q (w 0xde27083410472 0x214425e82b104d1 0x25c098870b0a56 0x8e430f82cd03de) (w 0x91c0be8477045a 0x19c0ee818301d6 0x12c02780510d3a 0x136c13081bd001a)) (q (w 0x5f423b81a701d6 0x2c37180210696 0x10636583b70006 0x46c3f588fb0131) (w 0x1b42d786430ca2 0x5f4130804d009e 0x13625c83b70696 0x9bc30585c910a9)))) (q (q (q (w 0x13e02885c306ca 0x13c34e806704fd 0x120c02680e101d2 0x12e43e2847f0902) (w 0x9ec010817d0006 0xedc00586e30696 0x724233861e809b 0x1440f1869d038a)) (q (w 0x3d202ac4770096 0x18542c980ff0c06 0x29c04d80e101d2 0x154110826106ca) (w 0x3402686ed09c2 0x14ec0be8477034e 0x1b8c010834b0082 0x1ba41db80030016))) (q (q (w 0x24401940418dde 0x4e43558023084e 0xce23f802388ee 0x5fc009404d8e8e) (w 0x1d12026c04d00ab 0x1e7c3dd827d060e 0x190c32387050cba 0x1fe40094061876e)) (q (w 0x134011847f00c2 0xf54008858a8027 0x1eec37885c9147a 0x190c3238705050a) (w 0xd2c3e0849f005a 0xcc02a8023876e 0x1b8c0d3804d0026 0x2c02086e90006))))) (q (q (q (q (w 0x3cc06340138042 0x1aa406584270302 0x4e00180410026 0x1b8c0d386bf0db5) (w 0x4e009800b0043 0xce235814506b5 0xf1426683d9006d 0x75c25a834705ae)) (q (w 0x71c29185270e52 0xb541c38293028a 0x16042be84710066 0xc16e84670846) (w 0x2c01080130dde 0x41c11e800e8027 0x3e17b818502ce 0x863c8877f0011))) (q (q (w 0x90c03183d900ed 0x902010c7910042 0x30c1ec403382f6 0x90c0ef81dd0a86) (w 0xde1f0800d0d3a 0xf641a1846706f5 0x150c270805700b6 0x11d412181df03ba)) (q (w 0x53401b800d0d3a 0xd2c23481bd0066 0x1b5c1db80eb07c2 0xde0148003048e) (w 0x3c34e80e10065 0xc365853b0042 0xdc014847f0696 0x352007c3b70dae)))) (q (q (q (w 0x102c31886330c22 0x1d1a019c34b01d6 0x8434e40238046 0xcc011817b0d96) (w 0xc0098029001e 0x2c40a6400f8dae 0x3e001800f0da2 0x1f407280e901e1)) (q (w 0x4c15a83b70e22 0x86007802902fa 0x8e3a380eb0045 0x3c0be80290042) (w 0xd44335813e801f 0x3e00786e88043 0x182c19e811706c9 0xeac27f887f0bba))) (q (q (w 0xce1a580eb0106 0x102c053809b01f9 0x132c05d40378cd2 0xdd41b283630c12) (w 0x1f2c18281170ea6 0x19c43908411067a 0x16e4404870f0c22 0x18d431786310be6)) (q (w 0xad407583530816 0xbb43b740418696 0x17cc38789fd1262 0x181439f86150c1a) (w 0xd2c241848110de 0x14345404d848e 0x1342748a8d0d0a 0x109c3554005876e)))))) (q (q (q (q (q (w 0x1404513404d801e 0x289445e874506ca 0x1a2c382865d0f76 0x5fc24c8a8d0d0a) (w 0x15627283b70696 0xbbc119801514c9 0xc3c395834d0432 0x180c404865d0612)) (q (w 0xd2c39f86150c16 0x174c2fa8617056a 0x1c4443785c70c0a 0xedc15a84830902) (w 0x2a340fd801480af 0x183438785990b3e 0x21bc2e386050e7e 0xb44504015856a))) (q (q (w 0x16942e48053144e 0xcbc117823304b6 0x19c440983650a26 0x2024382865d0f76) (w 0x1a44342868b0d1a 0x1400a84e9151a 0xedc02b817f0932 0xf2c33c40058696)) (q (w 0xfdc2a98249012e 0xca421d830d07fe 0xedc2778a210202 0x1c4427284b90696) (w 0x10c402a4015856a 0x12e42778015065a 0x120c24083e1000a 0x1ba400f804d0696)))) (q (q (q (w 0x4c007800b0dc6 0x1f2c0568266800b 0x185430588090e0a 0x442d34015848e) (w 0x204c39f83650c12 0x1a8400480150056 0x4e4353821b10c2 0x4606183b707c2)) (q (w 0x4406584f10d25 0x4606181390266 0x1634317824b0721 0xac37883c90346) (w 0x25c23383cb0232 0xcd430c83ff07ee 0x139427780210652 0x10ec22780110972))) (q (q (w 0xedc0da81510696 0x1b8c001801f056a 0x2c00786e90026 0xf2002c04d000a) (w 0x2c367800f8b06 0x25fc2ec40118006 0x12d4442852705ae 0x11b421181990b06)) (q (w 0x5621185830a42 0xf600180050dae 0x13842ef80970169 0x61c376800d0066) (w 0x3ac12384950ab6 0xf84211846d056a 0x20c27280208067 0xda019c4950066))))) (q (q (q (q (w 0xd2c1a980330082 0x541f082b501d6 0xf400180050052 0x9436540158026) (w 0x82404b84de804b 0x295c194807107fe 0x2712019c423074e 0xeec027403788da)) (q (w 0x2acc01580490d3a 0x123c1aa80d30012 0x12e429b800b101a 0x22142538423004a) (w 0xcc01b86cb0a76 0x9427284b90696 0x11b401e82b50052 0x1421180150006))) (q (q (w 0x5b435540158026 0x160028003002a 0x1a04370876b158d 0x10ac00986df0db2) (w 0x56002800b0226 0x9436e84790dd1 0x1400581130856 0xf342fc402b802a)) (q (w 0x5401584e50dba 0x168a00ac013000a 0xf3412380ed08ca 0x5600a801e8057) (w 0x6a434784eb039d 0xad426e85890f36 0x14541ae40338896 0x73c2b282ed09d6)))) (q (q (q (w 0x18bc318870f0cc2 0xedc1f2832b056a 0x112c1e688710902 0x159428a8a8a806f) (w 0x1834305870f0cba 0xdc517802d06ca 0x172c015803313e6 0x120c43783690b8e)) (q (w 0x21c419583330902 0x1b741e6844b07ca 0x1415a834b076e 0x1b8c3748013002a) (w 0x1a0436e400b8016 0x1ba40058013000a 0x29ec1a883688017 0x18bc32f81a501ca))) (q (q (w 0x1394050815500fe 0x110c22a83cd056a 0x53400140158c4a 0x14366800b0b06) (w 0x46008800a8057 0x1b02003c0ab000d 0xc0058007001e 0x46009802b0022)) (q (w 0x2c00882f10dad 0x10a409240118006 0x2c0c3800f0d46 0xd92007c0110006) (w 0x1436e4011843a 0x1e00386ca800b 0xbd434785e507c5 0x22aa015c0ab0ef2))))))) (q (q (q (q (q (q (w 0xeac27f83650c26 0x18bc378402d8696 0xb45098a2d0f42 0x2040ef804b037a) (w 0x3a413f81af047e 0x12b401580e101ca 0x1a742708503094a 0x11541e680250dda)) (q (w 0x14ec13d86250886 0xad44728495002a 0xc00280070156 0xa4009800f0016) (w 0x27c1ee8068800f 0x18c44048671067a 0x31c07084090c6a 0x2cc3558429032a))) (q (q (w 0xd2c1e682b5048e 0xae0ca86aa802b 0x31c01280e10069 0x5401586ab0852) (w 0x3c0148007000a 0xe00180130016 0xa72002c44f108d 0x11443e840078006)) (q (w 0x3ac38c81d90b6e 0x12c0f1400b82fa 0x136c130800f837a 0x5600386aa8027) (w 0x141c16582230635 0x6cc29d82510c72 0x4a012c00309c2 0x111435d8171076e)))) (q (q (q (w 0xd2c07581b309c2 0x9436540138006 0x4c00184e10372 0x9c437186ef002a) (w 0x4e377845d0dd2 0x142a00ac59d09a1 0xc23040258006 0xae14087ae8053)) (q (w 0x175400087db0671 0xae408f883f0236 0x934140802b0b5e 0x122a000c34b01d6) (w 0x7240ef81e302ba 0x134419d89c6805b 0x17fc29287b30067 0x156c0d984e1158e))) (q (q (w 0xca01bc0030026 0x4c2ad86630b56 0x8b401840338006 0x1acc01ec20d03ea) (w 0x10541db803301ae 0x4c2ad81b309c2 0xdc21186df05fe 0xea020c00304e2)) (q (w 0x15342ff83190586 0xea024c0030a96 0xee1618405046e 0x6e40048049082a) (w 0x9c427080290d9e 0x10602080030366 0xedc06b803d0d3d 0x4c2ad86e90066))))) (q (q (q (q (w 0x13840d98415000e 0xc17f80370846 0x62c06b8032807b 0xc27081b3000e) (w 0xc430087ee800f 0x35c08d820d0b6e 0x156c0758033012e 0xf415280410026)) (q (w 0x6cc20a8423000e 0xc27082ff006e 0x52425b801a800f 0x35c1fa83b70d5a) (w 0x1c362834b0066 0xdc20a8423007a 0x10400981b309c2 0xaac08040078006))) (q (q (w 0x7a002c497000a 0x3c0084013800e 0x3ac1a583b709b6 0xcc04b80410026) (w 0x6cc2708037082a 0xec368400f8006 0x10540dc84230012 0x6cc27080370052)) (q (w 0x1b2c003800f0006 0xa40168008800f 0x94432681b30c72 0x1e00384e10006) (w 0x3e004805d0ff9 0x79c0ff82070029 0x9e2008c0030366 0xc148401388c6)))) (q (q (q (w 0xc164837e802b 0xc600386dc8037 0x4e00180070025 0x16ac194844d0b7d) (w 0xb7c26884d50d3e 0x140c1db80130ade 0x1bbc0d984e10d72 0xc0d386e30a72)) (q (w 0x25c2d540338062 0x12843228015085a 0x4c1528015876e 0xc22581b309c2) (w 0x4a019c0310066 0x4e00181b309c2 0x87c01f804302bd 0x79c00881e302ba))) (q (q (w 0x4c12a800f00b2 0xc0b581b309c2 0xf640f3400f8066 0x15ec2158239012a) (w 0x138400985970a96 0x4600180070366 0xcc00784bf00f2 0x1b8a007c01f092a)) (q (w 0xb7c2c24033834e 0x151c17f8495006f 0x138400381b30b2e 0x38a01dc0030026) (w 0xb2c0ec864f0422 0x2b2435d83b70912 0x44c24a858508be 0xec001817d05fe)))))) (q (q (q (q (q (w 0x4c2cb85470062 0x1c00781b309c2 0xca43a8403b8006 0x1ab424884d50fd2) (w 0x3c0be82df0ade 0x151c009803b0d86 0x138400381b30b2e 0x161c00a403d8006)) (q (w 0x4c152803d0d92 0x1b0c0be81b309c2 0xc01d800f000e 0xc1688036802b) (w 0xee1db86d4806f 0xec0bd80110d31 0x1254168857b0422 0xc00982a50226))) (q (q (w 0x1fa405280468023 0xf622588450d5e 0x1aec10881710075 0x112c008803d080a) (w 0x4c15280310e72 0x13840d985970a06 0x3c00a8003000e 0x460018272801f)) (q (w 0x6da00ac00304ed 0xc167403b8006 0xfe0018278807b 0x332020c0030189) (w 0xc06c40438006 0x1260018250808f 0xb4a025c00304a5 0xc2b3404d8006)))) (q (q (q (w 0x14e0018574809f 0x163a02ac0030af5 0xc20240578006 0x16e00182ca80b3) (w 0x25202ec0030b55 0xc1c240618006 0x19e00185ac80c7 0x16d2034c00307bd)) (q (w 0xc2e7406b8006 0x1ce00185ee80e3 0x165a03ac0030bfd 0xc3aa40778006) (w 0x1ee001841880f3 0xb8a03ec0030889 0xc325407f8006 0x20e001825e8103))) (q (q (w 0x322043c0030181 0xc068408b8006 0x246001814a811b 0x14a200bc003002d) (w 0xc0d940938006 0x266001847c812b 0x6204dc0030361 0xc0d540198006)) (q (w 0x28600181da813f 0xa8a051c0030c71 0xc35840a58006 0x2ae00183ea814f) (w 0x43a056c0030179 0xc14b40b18006 0xe00183a08167 0x1c270807710ed))))) (q (q (q (q (w 0x1c27e40b5812a 0x1ba405a86aa816f 0x3c37440b5801e 0x8ec0a3805c801f) (w 0x1aec34e8055016e 0x1d3c308892b1102 0x18c425784a9095a 0x28bc2818ac70c5e)) (q (w 0x69c00980770696 0x1afc36e80eb079a 0x2d400781090dc6 0x1b2c003809509c2) (w 0x1c40438008801f 0x4e00780a50092 0xc6c0e2805b0b09 0x22ba02ac4e1053e))) (q (q (w 0x1d3c38788830a2e 0x254024805480bb 0x3c29e82ff0146 0xc401980558212) (w 0x1741a5890a80e3 0x9c25b86e30d76 0xb418d8013037a 0xc4038853b09c2)) (q (w 0x254024800700aa 0x3c05280970146 0x14ec05986d6800f 0x1e00780a3000e) (w 0x3e02080470011 0x4e023809b0029 0xa34004803b1549 0x9e024810d00c2)))) (q (q (q (w 0x24023809b007d 0x1a406e402d8102 0xbc025806f0132 0x28c41184031809a) (w 0xcdc27386528077 0x24b40c880b88083 0x14e4058802680ab 0xa3c0e4800e804f)) (q (w 0x15c4016405380a6 0xb640889ab04ca 0x1ac20b836f06ad 0xfc2978535118a) (w 0x5640ad809f0022 0x1d9c19083270e5a 0x14e4017814d0062 0xbe4b1857f009a))) (q (q (w 0x1cc293809b121d 0x1c213808d10c6 0x3e033800e8063 0x16bc0df82a908dd) (w 0xa0426d802b06a6 0x14a015c0eb0696 0xee420e40538092 0x191402083d080bb)) (q (w 0xe2425080af069e 0x113404786971052 0x127a020c3b70662 0x16e432787eb090e) (w 0xedc26c8951083a 0x1860be87310c0e 0x17cc2dc893100b9 0x1cc447780610cca)))))))) (q (q (q (q (q (q (w 0x8a202ec17d0382 0xedc0be87eb0766 0xec1e7836880c3 0x16e43a786ff05e6) (w 0xcc4030864f0c8a 0x184c073403b82fa 0xee25c803b12a2 0x3ac01a802b0001)) (q (w 0xd2c26d81bf06a6 0x5e402883788003 0x1c7409d402b8696 0x1c14105405181d6) (w 0x190c30185f30b72 0xa6a030c0eb0c9e 0xadc428806786e6 0xeb42ed830d0e66))) (q (q (w 0xba4030849f093a 0x3ac135805105d6 0x2a028c45102fa 0x125c241873300ce) (w 0x3ac135845100a2 0x8bc2d9400b82fa 0x13945108735104a 0x5f43f48647076e)) (q (w 0x2401c828680a3 0x2602480290022 0x7f201cc08b0ec9 0x100c37784e50576) (w 0x1e435d80410dd2 0x49c0b580970116 0x3dc21086ed04ba 0x1c35588670142)))) (q (q (q (w 0xc054858480cf 0xde05580368007 0x66c37782590d39 0x1aec02086e90806) (w 0xc36e867d006e 0x10c053812b02d6 0x108405080671456 0x1b8c3b58867126a)) (q (w 0x1c35586ed05fe 0x1e421381268007 0x130201bc6ab0dba 0x15a434586550cfa) (w 0xe435d84590576 0x1aac01b803309ca 0xc20086ed0972 0x15c42c24037800e))) (q (q (w 0x152403f897f0956 0x4ac0418093007e 0x1b740068079084e 0xd400386ab05fe) (w 0xc376803701c2 0x19f412c4037800e 0x1a7401886dd0066 0x100401b805f0142)) (q (w 0x1c37686ab0006 0x2c03087ea8007 0x257c02d86e30422 0x1f40c586bb007e) (w 0x1bbc22e86e90226 0xb443486008063 0x62c25c86e300ba 0x1aec1db86ed0226))))) (q (q (q (q (w 0x1b2c22e86e900fa 0x762016c0070006 0x42005c0eb0016 0xf5c40882450ad6) (w 0x2c371876b005a 0x62c1db8031012e 0x117403e86e90d76 0xc08984bb0dde)) (q (w 0x12005c0070d96 0x93402882eb061a 0x840008023020a 0x15440886e301d6) (w 0xbfc24a817d0b0a 0x156c25c80030d96 0x600386ed09ca 0x12c255806505c9))) (q (q (w 0x5401f890f07f2 0x16003842305fe 0x14023848d0111 0x1aec08a869d0412) (w 0xf5c03d8811008a 0x1600386ed0ab6 0x25c152816f10a1 0x6c00a80110d76)) (q (w 0x8e411f81ef0096 0x6f41ec81dd045a 0xd2c01584db0d3a 0x1ba400286e301d6) (w 0x34014800b0002 0x600186cb0dba 0x1b2c376867d0075 0x1c00081a70006)))) (q (q (q (w 0x2740e686c6800b 0x4001817d000a 0x53c0194005800e 0x58a005c0050002) (w 0x1b8c022841f091a 0x183435d81830f1e 0x12cc328843b0d3a 0x740e8860f0122)) (q (w 0x156c37686e90cfa 0x4002800b000e 0x3a000c6cb0006 0x14c00980570012) (w 0x14ec02486dd001a 0x9c01940038002 0x1bb402086810d76 0x1c00180010032))) (q (q (w 0x96442b8102800b 0x24e405686ef0852 0x19f437680010a76 0x1c00286e90006) (w 0xc09780328013 0x18ec24282848017 0x9c2e985cb0dc6 0xd7c2218455072a)) (q (w 0x2440e886bb0ca2 0x2c25984e511e6 0x1ba433e80090d56 0x14000827b0dda) (w 0x5a000c0070006 0x1b5a001c70f010a 0x14bc03540058002 0xfc008894307e6)))))) (q (q (q (w 0x1ce4377804d00c6 0x3436e80050002 0x197426c4009800e 0x219432286430006) (w 0x12e4365800908a6 0x9435d81710dda 0x7c00286dd001a 0x13a001c0070002)) (q (w 0x34001853b0166 0xbc3774003800a 0x1bb43408033000a 0xe00386e90006) (w 0x230a000c001003d 0x1d402c803d046e 0x160c36e800d110a 0x1942004c0050006))) (q (w 0x7444880eb00da 0x139425c834b006a 0x437686e30cfa 0x1dc400480330ab6) (w 0x380050006 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h36 h44 h51 h56 h58 h59 h63 h64 h79 h92 h100 h120 h122 h127 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u115 := (R u51 Z2594 51)
  have u52 := (R u56 (R u51 (R u36 Z2653 36) 51) 56)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u84 := (R (R (R Z4033 u20 20) u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have u124 := (R (R (R Z4166 u60 60) u63 63) u127 127)
  have good : Claims4 f s2722852 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1106 85),Z2170,Z3618⟩,⟨Z405,(R (R Z1364 u28 28) u59 59),Z2383,Z3866⟩,⟨Z547,Z1608,(R u56 (R u51 Z2813 51) 56),Z547⟩,⟨(R u79 Z804 79),(R u101 Z1936 101),Z3306,(R u79 Z804 79)⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1157 85),(R u124 Z2259 124),Z3707⟩,⟨Z470,(R u85 Z1493 85),(R (R Z2461 u44 44) u64 64),Z3924⟩,⟨(R (R Z591 u28 28) u44 44),(R Z1654 u92 92),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z591 u28 28) u44 44)⟩,⟨Z883,(R u101 Z1997 101),Z3339,Z883⟩⟩,⟨⟨(R u65 Z127 65),Z1222,Z2333,Z3756⟩,⟨Z491,Z1520,(R (R Z2562 u52 52) u58 58),Z4050⟩,⟨Z694,(R (R Z1760 u97 97) u100 100),(R u124 Z3086 124),Z694⟩,⟨(R u51 Z956 51),Z2052,Z3458,(R u51 Z956 51)⟩⟩,⟨⟨(R Z189 u100 100),Z1296,Z2356,Z3789⟩,⟨Z512,Z1546,(R u124 (R u84 Z2688 84) 124),Z4125⟩,⟨(R u79 Z772 79),(R (R u36 Z1840 36) u44 44),(R (R Z3179 u58 58) u64 64),(R u79 Z772 79)⟩,⟨(R u84 Z1038 84),Z2117,Z3566,(R u84 Z1038 84)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1110 85),(R (R Z2194 u44 44) u59 59),Z3641⟩,⟨(R u65 Z434 65),(R Z1388 u92 92),Z2409,Z3875⟩,⟨(R u79 Z555 79),(R (R Z1629 u28 28) u64 64),(R u56 Z2863 56),(R u79 Z555 79)⟩,⟨(R u79 Z808 79),(R u101 Z1941 101),Z3318,(R u79 Z808 79)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1169 85),(R u124 Z2268 124),Z3713⟩,⟨Z474,Z1503,Z2473,Z3938⟩,⟨(R Z616 u92 92),Z1712,(R u121 Z2938 121),(R Z616 u92 92)⟩,⟨(R (R Z906 u17 17) u20 20),(R u36 Z2016 36),Z3412,(R (R Z906 u17 17) u20 20)⟩⟩,⟨⟨Z139,(R u57 Z1242 57),Z2340,Z3761⟩,⟨Z497,Z1532,Z2579,Z4063⟩,⟨Z718,(R u51 (R u36 Z1771 36) 51),(R u124 (R (R Z3101 u92 92) u122 122) 124),Z718⟩,⟨(R u84 Z970 84),(R (R Z2063 u100 100) u120 120),Z3500,(R u84 Z970 84)⟩⟩,⟨⟨Z288,(R (R Z1312 u28 28) u58 58),Z2365,Z3823⟩,⟨Z521,Z1554,(R u56 Z2767 56),(R (R Z4140 u63 63) u127 127)⟩,⟨(R u79 Z776 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z3184 u58 58) u64 64),(R u79 Z776 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2141 u44 44) u58 58),Z3572,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1129,Z2219,Z3656⟩,⟨(R u65 Z449 65),(R Z1392 u92 92),(R u79 Z2421 79),Z3879⟩,⟨Z562,Z1635,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z562⟩,⟨(R u79 Z813 79),(R u37 Z1960 37),Z3323,(R u79 Z813 79)⟩⟩,⟨⟨(R u1 Z92 1),Z1196,(R u37 Z2296 37),Z3721⟩,⟨Z478,Z1511,Z2483,Z3950⟩,⟨(R u79 Z647 79),(R u36 Z1726 36),(R u121 Z2942 121),(R u79 Z647 79)⟩,⟨(R u84 Z923 84),(R u56 (R u36 Z2023 36) 56),Z3433,(R u84 Z923 84)⟩⟩,⟨⟨(R u36 Z159 36),(R u121 Z1265 121),Z2344,Z3775⟩,⟨Z501,Z1538,(R Z2589 u122 122),Z4070⟩,⟨Z722,(R u51 Z1782 51),(R u57 Z3111 57),Z722⟩,⟨(R u84 Z1019 84),(R u57 Z2074 57),Z3517,(R u84 Z1019 84)⟩⟩,⟨⟨(R u79 Z334 79),Z1331,Z2371,Z3829⟩,⟨(R Z533 u15 15),Z1580,Z2771,(R Z533 u15 15)⟩,⟨Z790,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3200,Z790⟩,⟨Z1076,Z2154,Z3578,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u21 Z1140 21),Z2250,Z3665⟩,⟨Z460,(R u85 Z1475 85),Z2439,Z3903⟩,⟨(R Z587 u44 44),Z1647,(R u57 Z2925 57),(R Z587 u44 44)⟩,⟨Z819,(R u101 Z1985 101),Z3331,Z819⟩⟩,⟨⟨(R u65 Z116 65),(R u84 Z1214 84),Z2325,Z3749⟩,⟨Z484,Z1515,(R u57 (R u51 Z2490 51) 57),Z3959⟩,⟨Z671,(R Z1737 u33 33),(R u124 (R u121 Z3028 121) 124),Z671⟩,⟨Z929,(R u36 Z2029 36),Z3439,Z929⟩⟩,⟨⟨(R u84 Z175 84),(R u121 Z1277 121),Z2348,Z3782⟩,⟨Z505,Z1542,(R (R (R u51 Z2616 51) u52 52) u59 59),Z4114⟩,⟨(R u79 Z756 79),(R (R (R Z1815 u97 97) u100 100) u115 115),(R (R Z3155 u117 117) u127 127),(R u79 Z756 79)⟩,⟨(R u84 Z1028 84),(R u121 Z2096 121),Z3524,(R u84 Z1028 84)⟩⟩,⟨⟨Z401,(R (R Z1340 u92 92) u122 122),Z2375,Z3833⟩,⟨(R u79 Z543 79),(R u79 Z1587 79),Z2799,(R u79 Z543 79)⟩,⟨Z794,(R u37 Z1913 37),(R Z3209 u122 122),Z794⟩,⟨(R u21 Z1081 21),(R Z2166 u122 122),Z3613,(R u21 Z1081 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1107 85),Z2188,Z3619⟩,⟨Z406,(R (R Z1365 u28 28) u59 59),Z2387,Z3868⟩,⟨Z548,Z1609,(R u56 Z2816 56),Z548⟩,⟨(R u79 Z805 79),(R u101 Z1937 101),(R u124 Z3309 124),(R u79 Z805 79)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1166 85),(R u124 Z2261 124),Z3708⟩,⟨Z471,Z1496,Z2464,Z3925⟩,⟨(R Z612 u92 92),(R Z1655 u92 92),(R u121 Z2935 121),(R Z612 u92 92)⟩,⟨Z901,(R u101 Z1998 101),Z3341,Z901⟩⟩,⟨⟨(R u65 Z128 65),(R u84 Z1225 84),Z2335,Z3758⟩,⟨Z492,Z1527,(R (R Z2563 u52 52) u58 58),Z4054⟩,⟨Z697,(R (R Z1761 u97 97) u100 100),(R u124 Z3095 124),Z697⟩,⟨(R (R Z957 u17 17) u20 20),(R (R Z2058 u100 100) u120 120),Z3488,(R (R Z957 u17 17) u20 20)⟩⟩,⟨⟨Z284,(R Z1309 u28 28),Z2359,Z3791⟩,⟨Z515,Z1548,Z2753,(R (R Z4132 u63 63) u127 127)⟩,⟨(R u79 Z773 79),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R Z3180 u58 58) u64 64),(R u79 Z773 79)⟩,⟨(R (R u84 Z1039 84) u92 92),Z2135,Z3568,(R (R u84 Z1039 84) u92 92)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1111 85),(R (R Z2195 u44 44) u59 59),Z3652⟩,⟨(R u65 Z437 65),(R Z1389 u92 92),(R u79 Z2412 79),Z3876⟩,⟨(R u79 Z556 79),(R Z1630 u64 64),(R u56 Z2875 56),(R u79 Z556 79)⟩,⟨(R u79 Z809 79),Z1957,Z3319,(R u79 Z809 79)⟩⟩,⟨⟨Z88,Z1180,(R Z2271 u100 100),Z3715⟩,⟨Z475,Z1504,Z2477,(R (R Z3939 u63 63) u127 127)⟩,⟨(R Z617 u92 92),(R u36 Z1723 36),(R u121 Z2939 121),(R Z617 u92 92)⟩,⟨(R u84 Z920 84),(R u56 (R u36 Z2017 36) 56),Z3417,(R u84 Z920 84)⟩⟩,⟨⟨Z141,(R u57 Z1245 57),Z2341,Z3762⟩,⟨Z498,Z1533,Z2583,(R (R Z4064 u63 63) u127 127)⟩,⟨Z719,(R u51 (R u36 Z1773 36) 51),(R u124 (R (R Z3102 u92 92) u122 122) 124),Z719⟩,⟨(R (R Z988 u81 81) u115 115),Z2064,Z3501,(R (R Z988 u81 81) u115 115)⟩⟩,⟨⟨(R Z294 u69 69),(R Z1313 u58 58),Z2367,Z3826⟩,⟨Z522,Z1558,(R u56 Z2768 56),Z4146⟩,⟨Z777,(R u101 Z1889 101),Z3188,Z777⟩,⟨(R u85 Z1060 85),(R Z2142 u58 58),Z3574,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u21 Z1130 21),Z2220,Z3658⟩,⟨(R u65 Z450 65),(R u21 Z1449 21),(R u79 Z2426 79),Z3881⟩,⟨Z565,Z1636,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z565⟩,⟨Z815,(R u37 Z1969 37),Z3325,Z815⟩⟩,⟨⟨(R u1 Z102 1),(R u56 Z1197 56),(R u101 Z2304 101),Z3722⟩,⟨Z479,Z1512,Z2484,Z3951⟩,⟨(R u79 Z648 79),(R u36 Z1727 36),(R u121 Z2943 121),(R u79 Z648 79)⟩,⟨(R u84 Z924 84),(R u56 Z2025 56),Z3434,(R u84 Z924 84)⟩⟩,⟨⟨(R Z162 u20 20),(R u121 Z1268 121),Z2345,Z3776⟩,⟨Z502,Z1539,(R Z2591 u122 122),Z4071⟩,⟨Z723,(R u51 Z1785 51),(R u57 Z3112 57),Z723⟩,⟨(R u84 Z1022 84),(R u57 Z2076 57),Z3519,(R u84 Z1022 84)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z1336 u92 92) u122 122),Z2372,Z3830⟩,⟨(R u79 Z539 79),(R u79 Z1582 79),(R Z2778 u53 53),(R u79 Z539 79)⟩,⟨Z791,(R u37 Z1906 37),(R Z3205 u122 122),Z791⟩,⟨(R u21 Z1077 21),Z2156,Z3579,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1142 21),(R u124 Z2252 124),Z3666⟩,⟨Z462,(R u85 Z1481 85),(R (R Z2456 u44 44) u64 64),Z3909⟩,⟨(R (R Z588 u28 28) u44 44),Z1648,(R u57 Z2926 57),(R (R Z588 u28 28) u44 44)⟩,⟨Z821,(R u101 Z1986 101),Z3333,Z821⟩⟩,⟨⟨(R u65 Z117 65),Z1216,Z2329,Z3752⟩,⟨Z486,Z1516,(R (R (R (R Z2537 u81 81) u97 97) u115 115) u117 117),(R (R Z3960 u63 63) u127 127)⟩,⟨Z684,Z1755,(R u124 (R u121 Z3029 121) 124),Z684⟩,⟨(R Z934 u81 81),(R u56 (R u36 Z2030 36) 56),Z3446,(R Z934 u81 81)⟩⟩,⟨⟨(R u84 Z179 84),(R u121 Z1280 121),Z2349,Z3783⟩,⟨Z506,Z1543,(R (R (R u51 Z2618 51) u52 52) u59 59),Z4122⟩,⟨(R u79 Z760 79),(R u36 Z1822 36),Z3158,(R u79 Z760 79)⟩,⟨(R u84 Z1031 84),(R u121 Z2100 121),Z3525,(R u84 Z1031 84)⟩⟩,⟨⟨Z402,Z1341,Z2376,Z3835⟩,⟨(R u79 Z544 79),(R u79 Z1591 79),(R (R Z2802 u117 117) u120 120),(R u79 Z544 79)⟩,⟨Z795,(R u101 Z1932 101),(R Z3210 u122 122),Z795⟩,⟨(R u21 Z1083 21),(R Z2167 u122 122),Z3614,(R u21 Z1083 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1108 85),(R (R Z2191 u44 44) u59 59),Z3620⟩,⟨(R u1 Z408 1),(R Z1367 u59 59),(R (R Z2406 u15 15) u63 63),Z3873⟩,⟨(R u79 Z550 79),Z1614,(R (R (R (R Z2853 u115 115) u117 117) u120 120) u127 127),(R u79 Z550 79)⟩,⟨(R u79 Z806 79),(R u101 Z1939 101),(R (R Z3314 u120 120) u127 127),(R u79 Z806 79)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1167 85),Z2262,Z3710⟩,⟨Z472,Z1500,Z2467,Z3931⟩,⟨(R Z614 u92 92),(R Z1657 u92 92),(R u121 Z2936 121),(R Z614 u92 92)⟩,⟨Z903,Z2009,Z3352,Z903⟩⟩,⟨⟨(R u65 Z129 65),Z1235,Z2336,Z3759⟩,⟨Z495,Z1529,(R (R Z2565 u52 52) u58 58),Z4056⟩,⟨Z709,Z1765,(R u124 (R Z3099 u122 122) 124),Z709⟩,⟨(R u84 Z967 84),(R (R Z2060 u100 100) u120 120),Z3489,(R u84 Z967 84)⟩⟩,⟨⟨Z285,(R (R Z1310 u28 28) u58 58),Z2361,Z3792⟩,⟨Z516,Z1550,(R u56 Z2764 56),Z4133⟩,⟨(R u79 Z774 79),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R Z3181 u58 58) u64 64),(R u79 Z774 79)⟩,⟨(R (R u84 Z1040 84) u92 92),(R (R Z2138 u44 44) u58 58),Z3569,(R (R u84 Z1040 84) u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1112 85),Z2217,Z3653⟩,⟨(R u65 Z440 65),(R Z1390 u92 92),(R u79 Z2415 79),Z3877⟩,⟨(R u79 Z557 79),(R (R Z1631 u28 28) u64 64),(R (R u56 (R Z2880 u52 52) 56) u64 64),(R u79 Z557 79)⟩,⟨(R u79 Z810 79),Z1958,Z3321,(R u79 Z810 79)⟩⟩,⟨⟨(R u1 Z90 1),Z1182,(R u37 Z2278 37),Z3716⟩,⟨Z476,Z1507,Z2478,Z3945⟩,⟨(R (R Z644 u5 5) u15 15),(R u36 Z1724 36),(R u121 Z2940 121),(R (R Z644 u5 5) u15 15)⟩,⟨(R u84 Z921 84),(R u56 Z2019 56),Z3424,(R u84 Z921 84)⟩⟩,⟨⟨(R u36 Z150 36),(R u57 Z1248 57),Z2342,Z3763⟩,⟨Z499,Z1536,Z2586,Z4068⟩,⟨Z720,(R u36 Z1774 36),(R u124 (R (R Z3104 u92 92) u122 122) 124),Z720⟩,⟨(R u84 Z1016 84),(R u57 Z2067 57),Z3505,(R u84 Z1016 84)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1314 u28 28) u58 58),Z2368,Z3827⟩,⟨Z528,(R (R Z1577 u15 15) u63 63),(R u56 Z2769 56),(R (R Z4147 u63 63) u127 127)⟩,⟨Z788,(R u101 Z1891 101),Z3193,Z788⟩,⟨(R u85 Z1066 85),(R (R Z2143 u44 44) u58 58),Z3575,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1131 21),Z2221,Z3660⟩,⟨Z455,(R u21 Z1461 21),Z2435,Z3895⟩,⟨Z567,Z1641,(R u57 Z2923 57),Z567⟩,⟨Z816,(R u37 Z1970 37),Z3327,Z816⟩⟩,⟨⟨(R u1 Z103 1),(R u56 Z1202 56),(R u101 Z2320 101),Z3724⟩,⟨Z480,Z1513,Z2487,Z3952⟩,⟨(R u79 Z656 79),(R u36 Z1728 36),(R u121 Z2944 121),(R u79 Z656 79)⟩,⟨(R u84 Z925 84),Z2026,Z3436,(R u84 Z925 84)⟩⟩,⟨⟨Z172,(R u121 Z1271 121),Z2346,Z3778⟩,⟨Z503,Z1540,(R Z2593 u122 122),Z4077⟩,⟨(R u79 Z751 79),(R (R (R Z1812 u97 97) u100 100) u115 115),(R u121 Z3137 121),(R u79 Z751 79)⟩,⟨(R u84 Z1025 84),(R u57 Z2080 57),Z3521,(R u84 Z1025 84)⟩⟩,⟨⟨(R Z349 u69 69),(R (R Z1337 u92 92) u122 122),Z2373,Z3831⟩,⟨Z541,Z1584,Z2796,Z541⟩,⟨Z792,(R u37 Z1907 37),(R Z3206 u122 122),Z792⟩,⟨(R u21 Z1078 21),Z2158,Z3608,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u21 Z1144 21),Z2253,Z3668⟩,⟨Z463,(R u85 Z1488 85),(R (R Z2458 u44 44) u64 64),(R (R Z3917 u63 63) u127 127)⟩,⟨(R (R Z589 u28 28) u44 44),Z1652,(R u57 Z2927 57),(R (R Z589 u28 28) u44 44)⟩,⟨Z822,(R u101 Z1988 101),Z3335,Z822⟩⟩,⟨⟨(R u65 Z118 65),(R u84 Z1219 84),Z2330,Z3753⟩,⟨Z488,Z1518,Z2541,Z4042⟩,⟨Z690,Z1756,(R u121 Z3041 121),Z690⟩,⟨Z936,(R u56 Z2031 56),Z3447,Z936⟩⟩,⟨⟨(R u84 Z181 84),(R Z1282 u81 81),Z2353,Z3784⟩,⟨Z507,Z1544,(R (R (R u51 Z2619 51) u52 52) u59 59),(R (R Z4123 u63 63) u127 127)⟩,⟨(R u79 Z761 79),(R u36 Z1825 36),Z3166,(R u79 Z761 79)⟩,⟨(R (R u84 Z1036 84) u92 92),(R u121 Z2102 121),Z3563,(R (R u84 Z1036 84) u92 92)⟩⟩,⟨⟨Z403,Z1358,Z2377,Z3854⟩,⟨(R u79 Z545 79),(R u79 Z1596 79),(R (R Z2803 u117 117) u120 120),(R u79 Z545 79)⟩,⟨Z796,(R u101 Z1933 101),(R u124 Z3302 124),Z796⟩,⟨(R u85 Z1103 85),(R Z2168 u122 122),Z3615,(R u85 Z1103 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u85 Z1109 85),(R (R Z2193 u44 44) u59 59),Z3635⟩,⟨(R u1 Z417 1),Z1384,(R (R Z2408 u15 15) u63 63),Z3874⟩,⟨(R u79 Z551 79),(R (R Z1628 u28 28) u64 64),(R u56 Z2862 56),(R u79 Z551 79)⟩,⟨(R u79 Z807 79),(R u101 Z1940 101),Z3317,(R u79 Z807 79)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1168 85),(R u124 Z2265 124),Z3712⟩,⟨Z473,Z1501,Z2471,Z3932⟩,⟨(R Z615 u92 92),(R Z1658 u92 92),(R u121 Z2937 121),(R Z615 u92 92)⟩,⟨(R (R Z904 u17 17) u20 20),Z2011,Z3359,(R (R Z904 u17 17) u20 20)⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1239 57),Z2339,Z3760⟩,⟨Z496,Z1530,(R (R Z2567 u52 52) u58 58),Z4057⟩,⟨Z714,(R u36 Z1770 36),(R u124 (R (R Z3100 u92 92) u122 122) 124),Z714⟩,⟨(R u84 Z968 84),(R (R Z2062 u100 100) u120 120),Z3491,(R u84 Z968 84)⟩⟩,⟨⟨Z287,(R (R Z1311 u28 28) u58 58),Z2362,Z3817⟩,⟨Z520,Z1553,(R u56 Z2765 56),Z4139⟩,⟨(R u79 Z775 79),(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z3183 u58 58),(R u79 Z775 79)⟩,⟨(R (R u84 Z1041 84) u92 92),(R (R Z2140 u44 44) u58 58),Z3570,(R (R u84 Z1041 84) u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1128,Z2218,Z3654⟩,⟨(R u65 Z441 65),(R Z1391 u92 92),(R u79 Z2417 79),Z3878⟩,⟨Z558,(R (R Z1632 u28 28) u64 64),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z558⟩,⟨(R u79 Z811 79),(R u37 Z1959 37),Z3322,(R u79 Z811 79)⟩⟩,⟨⟨(R u1 Z91 1),(R u56 Z1191 56),(R u37 Z2290 37),Z3718⟩,⟨Z477,Z1510,Z2480,Z3946⟩,⟨(R u79 Z645 79),(R u36 Z1725 36),(R u121 Z2941 121),(R u79 Z645 79)⟩,⟨(R u84 Z922 84),(R u36 Z2022 36),Z3432,(R u84 Z922 84)⟩⟩,⟨⟨(R u36 Z156 36),(R u57 Z1251 57),Z2343,Z3764⟩,⟨Z500,Z1537,(R Z2588 u122 122),Z4069⟩,⟨Z721,(R u51 (R u36 Z1775 36) 51),Z3105,Z721⟩,⟨(R u84 Z1018 84),(R u57 Z2070 57),Z3506,(R u84 Z1018 84)⟩⟩,⟨⟨(R u79 Z331 79),Z1322,Z2370,Z3828⟩,⟨Z532,(R (R Z1579 u15 15) u63 63),Z2770,(R (R Z4167 u63 63) u127 127)⟩,⟨Z789,(R u101 Z1895 101),Z3199,Z789⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2147,Z3577,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1133 21),Z2222,Z3663⟩,⟨Z459,(R u21 Z1467 21),Z2437,Z3896⟩,⟨Z576,Z1646,(R u57 Z2924 57),Z576⟩,⟨Z817,(R u37 Z1972 37),Z3328,Z817⟩⟩,⟨⟨(R u65 Z115 65),(R u84 Z1213 84),(R u101 Z2322 101),Z3746⟩,⟨Z481,Z1514,Z2488,Z3953⟩,⟨(R Z669 u69 69),Z1729,(R (R u121 Z2945 121) u122 122),(R Z669 u69 69)⟩,⟨Z926,(R u56 (R u36 Z2028 36) 56),Z3437,Z926⟩⟩,⟨⟨(R u84 Z173 84),(R u121 Z1274 121),Z2347,Z3780⟩,⟨Z504,Z1541,(R (R (R u51 Z2615 51) u52 52) u59 59),(R (R Z4078 u63 63) u127 127)⟩,⟨(R u79 Z755 79),(R (R (R Z1814 u97 97) u100 100) u115 115),(R u121 Z3138 121),(R u79 Z755 79)⟩,⟨(R u84 Z1027 84),(R u121 Z2093 121),Z3522,(R u84 Z1027 84)⟩⟩,⟨⟨Z400,(R (R Z1338 u92 92) u122 122),Z2374,Z3832⟩,⟨Z542,(R u79 Z1585 79),Z2797,Z542⟩,⟨Z793,(R u37 Z1910 37),(R Z3207 u122 122),Z793⟩,⟨(R u21 Z1080 21),(R Z2164 u122 122),Z3610,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1156 85),(R u124 Z2255 124),Z3670⟩,⟨Z469,(R u85 Z1490 85),(R (R Z2460 u44 44) u64 64),Z3918⟩,⟨(R (R Z590 u28 28) u44 44),(R Z1653 u92 92),(R u57 Z2928 57),(R (R Z590 u28 28) u44 44)⟩,⟨Z829,(R u101 Z1995 101),Z3337,Z829⟩⟩,⟨⟨(R u65 Z126 65),(R u84 Z1220 84),Z2332,Z3755⟩,⟨Z489,Z1519,Z2548,(R (R Z4049 u63 63) u127 127)⟩,⟨Z692,Z1758,(R u124 Z3083 124),Z692⟩,⟨(R u51 Z954 51),Z2046,Z3452,(R u51 Z954 51)⟩⟩,⟨⟨(R u84 Z184 84),Z1288,Z2354,Z3786⟩,⟨Z509,Z1545,(R (R u51 Z2620 51) u59 59),Z4124⟩,⟨(R u79 Z771 79),(R (R (R u36 Z1839 36) u44 44) u52 52),Z3178,(R u79 Z771 79)⟩,⟨(R (R u84 Z1037 84) u92 92),(R u121 Z2106 121),Z3564,(R (R u84 Z1037 84) u92 92)⟩⟩,⟨⟨Z404,(R (R Z1363 u28 28) u59 59),Z2382,Z3861⟩,⟨Z546,Z1606,(R u56 (R u51 Z2812 51) 56),Z546⟩,⟨Z797,(R u101 Z1934 101),(R u124 Z3303 124),Z797⟩,⟨(R u85 Z1104 85),(R Z2169 u122 122),Z3616,(R u85 Z1104 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
