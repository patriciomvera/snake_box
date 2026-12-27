import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s2715732 : Store4 := (node (node (node (node (node (lf 57349) (lf 12175328519692063703106) (lf 69826438225983) (lf 15772467302)) (node (lf 83418980840616371454885892) (lf 1761367) (lf 3260747) (lf 83418980840616371454885892)) (node (lf 15906218125) (lf 140202833862875) (lf 17046683678) (lf 15906218125)) (node (lf 8523341855) (lf 68726792429645) (lf 1491056) (lf 8523341855))) (node (node (lf 2483200005) (lf 15906480325) (lf 3318163) (lf 139654889193596)) (node (lf 1476558856) (lf 136904298930377) (lf 3178861) (lf 1476558856)) (node (lf 11216124826914795126800) (lf 55531981545509) (lf 15436374118) (lf 11216124826914795126800)) (node (lf 1630403) (lf 110621361578709332567638062) (lf 1597547) (lf 1630403))) (node (node (lf 1140924421) (lf 62128917192783) (lf 3227941) (lf 1140924421)) (node (lf 123705863938193) (lf 53332555767837) (lf 13087408144) (lf 123705863938193)) (node (lf 16711590057) (lf 495453140528414758) (lf 15033761888) (lf 16711590057)) (node (lf 7822338331541218279556) (lf 811059) (lf 139651399532616) (lf 7822338331541218279556))) (node (node (lf 10134659219) (lf 6107603027) (lf 3277117) (lf 10134659219)) (node (lf 483373) (lf 69825498701911) (lf 1376286) (lf 483373)) (node (lf 4094009373) (lf 136904835899561) (lf 126455917625396) (lf 4094009373)) (node (lf 8486430125394151096454) (lf 8389615675) (lf 136353804124246) (lf 8486430125394151096454)))) (node (node (node (lf 1106053) (lf 1794255) (lf 69826371108926) (lf 139653412798566)) (node (lf 117110136348821) (lf 51682885648406) (lf 3277139) (lf 117110136348821)) (node (lf 4228243495) (lf 1843297) (lf 12080930868) (lf 4228243495)) (node (lf 4228358193) (lf 139104127590605) (lf 13422362691) (lf 4228358193))) (node (node (lf 1105927) (lf 7449747535) (lf 3211529) (lf 1105927)) (node (lf 163848) (lf 6376104027) (lf 3211631) (lf 163848)) (node (lf 3557187603) (lf 486445941139456036) (lf 16644333688) (lf 3557187603)) (node (lf 55531042054213) (lf 62129856946225) (lf 16644595832) (lf 55531042054213))) (node (node (lf 92918464454791) (lf 53331750395921) (lf 3227943) (lf 92918464454791)) (node (lf 417827) (lf 68725718556749) (lf 9664593936) (lf 417827)) (node (lf 4228358203) (lf 62129454243941) (lf 1376368) (lf 4228358203)) (node (lf 56630687899719) (lf 2040039) (lf 14227955796) (lf 56630687899719))) (node (node (lf 1946329107) (lf 102157552558725185994768402) (lf 3350935) (lf 1946329107)) (node (lf 1532077) (lf 69825498701855) (lf 1597470) (lf 1532077)) (node (lf 68723570745373) (lf 909419) (lf 138550545711156) (lf 68723570745373)) (node (lf 468418346611163204) (lf 68727732019293) (lf 126458870415456) (lf 468418346611163204)))) (node (node (node (lf 1335431) (lf 5436448837) (lf 141304291852512) (lf 16912449643)) (node (lf 5838659603) (lf 999917878962077846) (lf 3277149) (lf 5838659603)) (node (lf 1450033) (lf 6510313552) (lf 1597603) (lf 1450033)) (node (lf 507952) (lf 69826572574823) (lf 14362001475) (lf 507952))) (node (node (lf 2617434119) (lf 7449862223) (lf 3277077) (lf 2617434119)) (node (lf 1286173) (lf 53332555817045) (lf 3252619) (lf 1286173)) (node (lf 32988906012708) (lf 130307497435301) (lf 17046986878) (lf 32988906012708)) (node (lf 97926090784102505085681668) (lf 508967238281003088) (lf 17047249022) (lf 97926090784102505085681668))) (node (node (lf 112710479126669) (lf 101553310987325458780586000) (lf 3195179) (lf 112710479126669)) (node (lf 10773132750418740527108) (lf 105180088500219139439820828) (lf 12215091228) (lf 10773132750418740527108)) (node (lf 4094124085) (lf 62129454243913) (lf 12215287860) (lf 4094124085)) (node (lf 56630687883271) (lf 2089175) (lf 138552693194836) (lf 56630687883271))) (node (node (lf 1946329093) (lf 50583239802900) (lf 3342661) (lf 1946329093)) (node (lf 4094042157) (lf 69825364418639) (lf 15033171998) (lf 4094042157)) (node (lf 139100905971869) (lf 1958123) (lf 13423263816) (lf 139100905971869)) (node (lf 8560262142083443769540) (lf 68727664902204) (lf 138553498501216) (lf 8560262142083443769540)))) (node (node (node (lf 873787397950718084) (lf 7315497029) (lf 3227907) (lf 16912449648)) (node (lf 47830836371463) (lf 136904298930391) (lf 3244383) (lf 47830836371463)) (node (lf 3288702993) (lf 1153045214162190496) (lf 14362001443) (lf 3288702993)) (node (lf 581699) (lf 69826572574767) (lf 15302418532) (lf 581699))) (node (node (lf 10134610055) (lf 8781650092566125265038) (lf 3244315) (lf 10134610055)) (node (lf 103914654638229) (lf 51133398294557) (lf 10939924496) (lf 103914654638229)) (node (lf 103366241058964) (lf 129757741613220) (lf 1597608) (lf 103366241058964)) (node (lf 125908377215173) (lf 1007715) (lf 126457259802696) (lf 125908377215173))) (node (node (lf 7674638256168252833928) (lf 123709085556881) (lf 3326251) (lf 7674638256168252833928)) (node (lf 96218610196615) (lf 53332690034775) (lf 126454307012636) (lf 96218610196615)) (node (lf 68723570860085) (lf 66527500738633) (lf 116560312827956) (lf 68723570860085)) (node (lf 118211393167559) (lf 1761463) (lf 126458199326806) (lf 118211393167559))) (node (node (lf 5704425477) (lf 14497259668) (lf 3342663) (lf 5704425477)) (node (lf 7315234853) (lf 105784551419033653416149022) (lf 1925150) (lf 7315234853)) (node (lf 4228341791) (lf 62129722662957) (lf 15302312036) (lf 4228341791)) (node (lf 647245) (lf 17181941948) (lf 15301738596) (lf 647245))))) (node (node (node (node (lf 155653) (lf 1679555) (lf 69827176546398) (lf 15435956326)) (node (lf 117108525670547) (lf 52232641470535) (lf 3293515) (lf 117108525670547)) (node (lf 3288719399) (lf 123710025162959) (lf 1376291) (lf 3288719399)) (node (lf 69823216705567) (lf 68726792429613) (lf 16644489336) (lf 69823216705567))) (node (node (lf 4630683653) (lf 15906480269) (lf 3326211) (lf 4630683653)) (node (lf 180244) (lf 1117012018962530504) (lf 3244397) (lf 180244)) (node (lf 97318524493969) (lf 57731139018789) (lf 1335403) (lf 97318524493969)) (node (lf 1613893) (lf 110621361574202983892762670) (lf 917571) (lf 1613893))) (node (node (lf 4899020805) (lf 53331750395977) (lf 3309861) (lf 4899020805)) (node (lf 10805805200) (lf 68725987057741) (lf 116557896908816) (lf 10805805200)) (node (lf 12215287976) (lf 468430992672604198) (lf 15302197348) (lf 12215287976)) (node (lf 1630279) (lf 679987) (lf 117661971955796) (lf 1630279))) (node (node (lf 10403094675) (lf 5704933395) (lf 3211583) (lf 10403094675)) (node (lf 876603) (lf 53332690001951) (lf 12080021534) (lf 876603)) (node (lf 8389107757) (lf 128108474212521) (lf 12080472116) (lf 8389107757)) (node (lf 1646665) (lf 8523833435) (lf 138552827412566) (lf 1646665)))) (node (node (node (lf 1335429) (lf 1794243) (lf 1153061708313116862) (lf 917611)) (node (lf 810733704834072708) (lf 47834259308566) (lf 3178845) (lf 810733704834072708)) (node (lf 7449468967) (lf 53332622934096) (lf 1490979) (lf 7449468967)) (node (lf 4161241136) (lf 1067481769849749676) (lf 13423370312) (lf 4161241136))) (node (node (lf 1543577607) (lf 6375989319) (lf 3227913) (lf 1543577607)) (node (lf 10404369013426501156891) (lf 8255152219) (lf 3244399) (lf 10404369013426501156891)) (node (lf 11289668610479358230546) (lf 468429893160960036) (lf 16912449571) (lf 11289668610479358230546)) (node (lf 46734143692805) (lf 62129856716849) (lf 16912449603) (lf 46734143692805))) (node (node (lf 92918464454789) (lf 62128917192777) (lf 3260711) (lf 92918464454789)) (node (lf 1351717) (lf 51132995575837) (lf 136349106503696) (lf 1351717)) (node (lf 4094124059) (lf 66527500755045) (lf 16644374648) (lf 4094124059)) (node (lf 47833655336967) (lf 2040023) (lf 15772319828) (lf 47833655336967))) (node (node (lf 3556941843) (lf 1744981) (lf 3178821) (lf 3556941843)) (node (lf 1532067) (lf 69825364451415) (lf 13422362654) (lf 1532067)) (node (lf 95509714816837451367415836) (lf 876643) (lf 139650057355316) (lf 95509714816837451367415836)) (node (lf 468414498119122952) (lf 68727731888189) (lf 15033262176) (lf 468414498119122952)))) (node (node (node (lf 1597575) (lf 6241787981) (lf 3162371) (lf 17046683755)) (node (lf 2080563207) (lf 123709622509781) (lf 3293533) (lf 2080563207)) (node (lf 3288719377) (lf 1153045214564909264) (lf 13423108168) (lf 3288719377)) (node (lf 491568) (lf 62129856897103) (lf 14362894422) (lf 491568))) (node (node (lf 4764917767) (lf 7449731087) (lf 3277079) (lf 4764917767)) (node (lf 270231922305826828) (lf 68725987057755) (lf 3187075) (lf 270231922305826828)) (node (lf 32988906012692) (lf 129757943210180) (lf 12080971828) (lf 32988906012692)) (node (lf 97926681079912863791333380) (lf 508967238281003056) (lf 116561655005256) (lf 97926681079912863791333380))) (node (node (lf 918828892453707908) (lf 123709085573321) (lf 3244331) (lf 918828892453707908)) (node (lf 10773348923200854310916) (lf 105181121531399715726917660) (lf 10469531676) (lf 10773348923200854310916)) (node (lf 4094124061) (lf 66527500755017) (lf 12080144436) (lf 4094124061)) (node (lf 98530627489893313900199942) (lf 2089143) (lf 139652204838996) (lf 98530627489893313900199942))) (node (node (lf 3557007381) (lf 46734747664404) (lf 3211591) (lf 3557007381)) (node (lf 7315267629) (lf 52232641437727) (lf 15301640222) (lf 7315267629)) (node (lf 139100905906333) (lf 1941613) (lf 14228570196) (lf 139100905906333)) (node (lf 8560226109437932765320) (lf 68727664771132) (lf 139653010145376) (lf 8560226109437932765320)))) (node (node (node (lf 1409359877) (lf 7315628109) (lf 3252619) (lf 17046683760)) (node (lf 10256777031044682629126) (lf 123709622493385) (lf 3277151) (lf 10256777031044682629126)) (node (lf 7583703085) (lf 6913040483) (lf 14362632278) (lf 7583703085)) (node (lf 680003) (lf 62129856700463) (lf 15435874371) (lf 680003))) (node (node (lf 1122313) (lf 1712209) (lf 3293467) (lf 1122313)) (node (lf 720662262378037388) (lf 68725718605853) (lf 11275468816) (lf 720662262378037388)) (node (lf 12282405033) (lf 1062977070777794724) (lf 13423149128) (lf 12282405033)) (node (lf 117111478853765) (lf 1007699) (lf 13422649416) (lf 117111478853765))) (node (node (lf 1543675923) (lf 123709085524113) (lf 3178801) (lf 1543675923)) (node (lf 11342766245) (lf 69825498701915) (lf 139648446742556) (lf 11342766245)) (node (lf 4094074925) (lf 66528037642313) (lf 117659824472116) (lf 4094074925)) (node (lf 127008023060679) (lf 2039929) (lf 14362173526) (lf 127008023060679))) (node (node (lf 5704687637) (lf 118761551593620) (lf 3162443) (lf 5704687637)) (node (lf 7315365933) (lf 105785658228184424664121374) (lf 917534) (lf 7315365933)) (node (lf 8523341883) (lf 68727060930637) (lf 15436529766) (lf 8523341883)) (node (lf 745549) (lf 16980476092) (lf 138553766936676) (lf 745549))))) (node (node (node (node (lf 548871) (lf 1794253) (lf 69827176546366) (lf 136354877866086)) (node (lf 117110136283283) (lf 52232641372183) (lf 3342667) (lf 117110136283283)) (node (lf 4228259887) (lf 140202833862871) (lf 1376419) (lf 4228259887)) (node (lf 69823216607263) (lf 110016382146554406048989228) (lf 16912924796) (lf 69823216607263))) (node (node (lf 4630814725) (lf 5436465223) (lf 3350935) (lf 4630814725)) (node (lf 1476558856) (lf 1117015867454570696) (lf 3309933) (lf 1476558856)) (node (lf 97318390276241) (lf 59930162274341) (lf 1925283) (lf 97318390276241)) (node (lf 46734412161093) (lf 1144045712696983726) (lf 1597552) (lf 46734412161093))) (node (node (lf 4899086345) (lf 62127843418185) (lf 3326245) (lf 4899086345)) (node (lf 303139) (lf 53332555702301) (lf 117657408552976) (lf 303139)) (node (lf 16644489396) (lf 495453140528185382) (lf 15436415078) (lf 16644489396)) (node (lf 47834058006599) (lf 67076786634802) (lf 123159530176596) (lf 47834058006599))) (node (node (lf 10403111059) (lf 6107619411) (lf 3277119) (lf 10403111059)) (node (lf 10994736881380318609442) (lf 69825498701903) (lf 1490974) (lf 10994736881380318609442)) (node (lf 8389107741) (lf 136904835670185) (lf 12080513076) (lf 8389107741)) (node (lf 40136939708425) (lf 8523833403) (lf 139652339056726) (lf 40136939708425)))) (node (node (node (lf 1597573) (lf 1053962173398220994) (lf 141304359002337) (lf 1925232)) (node (lf 1237015) (lf 51682885550102) (lf 3195229) (lf 1237015)) (node (lf 7449600047) (lf 6510329948) (lf 1491107) (lf 7449600047)) (node (lf 507964) (lf 1135037413930401964) (lf 14227767363) (lf 507964))) (node (node (lf 2617319431) (lf 7449731143) (lf 3293449) (lf 2617319431)) (node (lf 10404369013426501148690) (lf 6376087635) (lf 3285391) (lf 10404369013426501148690)) (node (lf 1482805) (lf 486445941139210276) (lf 16912769148) (lf 1482805)) (node (lf 55531042086981) (lf 62129722695729) (lf 16913031292) (lf 55531042086981))) (node (node (lf 110512261177481) (lf 62127843385361) (lf 3309863) (lf 110512261177481)) (node (lf 55528894341157) (lf 68725718556701) (lf 139647641436176) (lf 55528894341157)) (node (lf 12685107355) (lf 57731273498697) (lf 16912810108) (lf 12685107355)) (node (lf 56629748359175) (lf 2039991) (lf 14227996756) (lf 56629748359175))) (node (node (lf 5704425491) (lf 51132995510293) (lf 3227973) (lf 5704425491)) (node (lf 1053944579064430754) (lf 52232909938719) (lf 14227767326) (lf 1053944579064430754)) (node (lf 139100906021045) (lf 1007723) (lf 1491011) (lf 139100906021045)) (node (lf 468418346611163144) (lf 68726792364093) (lf 15772418144) (lf 468418346611163144)))) (node (node (node (lf 1335443) (lf 7315529805) (lf 3187075) (lf 17047576702)) (node (lf 5838725143) (lf 119311441764553) (lf 3342685) (lf 5838725143)) (node (lf 7583703087) (lf 1013431976446263456) (lf 14227767331) (lf 7583703087)) (node (lf 1597507) (lf 62129856897071) (lf 15033172035) (lf 1597507))) (node (node (lf 4765048839) (lf 4058707078566841466894) (lf 3293463) (lf 4765048839)) (node (lf 88521223397525) (lf 53332555816989) (lf 3219847) (lf 88521223397525)) (node (lf 29140413874196) (lf 129757943210148) (lf 1491112) (lf 29140413874196)) (node (lf 97926681115943859833552900) (lf 508967238012370992) (lf 117661166649416) (lf 97926681115943859833552900))) (node (node (lf 113809185431687) (lf 123709085573265) (lf 3260715) (lf 113809185431687)) (node (lf 125906229469349) (lf 105181121517887267174711324) (lf 116558702215196) (lf 125906229469349)) (node (lf 8389107771) (lf 66528037642341) (lf 13087703092) (lf 8389107771)) (node (lf 98531217785703672605851654) (lf 1892567) (lf 123159664394326) (lf 98531217785703672605851654))) (node (node (lf 5704491029) (lf 50583239688212) (lf 3227975) (lf 5704491029)) (node (lf 4094009381) (lf 69825364418591) (lf 15435874334) (lf 4094009381)) (node (lf 1135011022429913260) (lf 68727060930661) (lf 14362787926) (lf 1135011022429913260)) (node (lf 8560262138234951729288) (lf 68726725247036) (lf 126459138850916) (lf 8560262138234951729288)))) (node (node (node (lf 2483101701) (lf 14027432133) (lf 3260675) (lf 138555109113976)) (node (lf 100065692762246) (lf 136904298930389) (lf 3318163) (lf 100065692762246)) (node (lf 62125695672337) (lf 1876069) (lf 15033720928) (lf 62125695672337)) (node (lf 811075) (lf 69826438291535) (lf 15436636262) (lf 811075))) (node (node (lf 1140924423) (lf 53331750412361) (lf 3178789) (lf 1140924423)) (node (lf 846764701413179532) (lf 53332555767885) (lf 12214992912) (lf 846764701413179532)) (node (lf 16711606453) (lf 1892455) (lf 14228455508) (lf 16711606453)) (node (lf 125908377247941) (lf 1007667) (lf 13422690376) (lf 125908377247941))) (node (node (lf 5570224147) (lf 941365585509941392) (lf 3211569) (lf 5570224147)) (node (lf 8560081976655523119240) (lf 53332690034719) (lf 286750) (lf 8560081976655523119240)) (node (lf 4094074909) (lf 128108608659625) (lf 123157382692916) (lf 4094074909)) (node (lf 118210990497927) (lf 8523849851) (lf 15772336214) (lf 118210990497927))) (node (node (lf 46732801187861) (lf 14295793812) (lf 3195211) (lf 46732801187861)) (node (lf 15906218149) (lf 105785658223678075989245982) (lf 16643981342) (lf 15906218149)) (node (lf 4228243487) (lf 68727060930605) (lf 1491051) (lf 4228243487)) (node (lf 745551) (lf 140754468831420) (lf 139653278580836) (lf 745551))))) (node (node (node (node (lf 9518817198302440767492) (lf 1695939) (lf 69827176415294) (lf 138553901154406)) (node (lf 117108525670533) (lf 51682885648454) (lf 3211601) (lf 117108525670533)) (node (lf 7449485359) (lf 140202833862863) (lf 12080021539) (lf 7449485359)) (node (lf 11732696719070832476190) (lf 110016824868412175078228012) (lf 17047142526) (lf 11732696719070832476190))) (node (node (lf 13221666949) (lf 6376005711) (lf 3178761) (lf 13221666949)) (node (lf 180232) (lf 1794139) (lf 3342701) (lf 180232)) (node (lf 3959857203) (lf 486445941139456068) (lf 1335408) (lf 3959857203)) (node (lf 55530505183301) (lf 62129856946257) (lf 16643981379) (lf 55530505183301))) (node (node (lf 9740205138888510980100) (lf 62128917192781) (lf 3211559) (lf 9740205138888510980100)) (node (lf 319523) (lf 68725987057693) (lf 126453501706256) (lf 319523)) (node (lf 16644489384) (lf 1908841) (lf 1376363) (lf 16644489384)) (node (lf 56630151028807) (lf 2089209) (lf 126458065109076) (lf 56630151028807))) (node (node (lf 1220629) (lf 5839151123) (lf 3326271) (lf 1220629)) (node (lf 1433773) (lf 53332689936415) (lf 548894) (lf 1433773)) (node (lf 68723570810925) (lf 893035) (lf 136351522422836) (lf 68723570810925)) (node (lf 44535120453641) (lf 2072701) (lf 125359358771296) (lf 44535120453641)))) (node (node (node (lf 1204359) (lf 1679437) (lf 141304224751841) (lf 16644923512)) (node (lf 2080563219) (lf 14967038103) (lf 3244381) (lf 2080563219)) (node (lf 16040468655) (lf 6510329936) (lf 1335363) (lf 16040468655)) (node (lf 4161241136) (lf 1957999) (lf 14228676692) (lf 4161241136))) (node (node (lf 4764803079) (lf 5302181903) (lf 3244301) (lf 4764803079)) (node (lf 102265051635858) (lf 14899962010) (lf 3342703) (lf 102265051635858)) (node (lf 33538661720085) (lf 130307766132933) (lf 17046683683) (lf 33538661720085)) (node (lf 55531042021381) (lf 62129722499121) (lf 17046683715) (lf 55531042021381))) (node (node (lf 9887797121270329483268) (lf 62128917192721) (lf 3162411) (lf 9887797121270329483268)) (node (lf 55528894275589) (lf 68725718491165) (lf 11275567132) (lf 55528894275589)) (node (lf 1548349) (lf 66528037642343) (lf 17047027838) (lf 1548349)) (node (lf 56630687948871) (lf 2089191) (lf 136353669906516) (lf 56630687948871))) (node (node (lf 46732801122323) (lf 50583239802948) (lf 3293509) (lf 46732801122323)) (node (lf 3288703013) (lf 69825364451359) (lf 14362001438) (lf 3288703013)) (node (lf 139100906021021) (lf 1941739) (lf 1597622) (lf 139100906021021)) (node (lf 468418346611146760) (lf 68727664902236) (lf 15033303136) (lf 468418346611146760)))) (node (node (node (lf 1597587) (lf 6241755205) (lf 3195139) (lf 16643981424)) (node (lf 5838659591) (lf 123709622509769) (lf 3211615) (lf 5838659591)) (node (lf 62125695688721) (lf 1153045214564909216) (lf 14228414548) (lf 62125695688721)) (node (lf 565315) (lf 69826572574799) (lf 15033983072) (lf 565315))) (node (node (lf 10134560903) (lf 14966989007) (lf 3162395) (lf 10134560903)) (node (lf 103914654638235) (lf 68725718605909) (lf 9663922192) (lf 103914654638235)) (node (lf 32988905898004) (lf 127558718357668) (lf 1376323) (lf 32988905898004)) (node (lf 117111747322053) (lf 508966138500743216) (lf 123158724870216) (lf 117111747322053))) (node (node (lf 7674638247921714299016) (lf 123709085556937) (lf 3309867) (lf 7674638247921714299016)) (node (lf 1324083581831888902) (lf 1826911) (lf 117658213859356) (lf 1324083581831888902)) (node (lf 33539064504349) (lf 62129454227529) (lf 109963242962996) (lf 33539064504349)) (node (lf 98531217821735768159698950) (lf 1892535) (lf 125358687682646) (lf 98531217821735768159698950))) (node (node (lf 3556941829) (lf 14497259716) (lf 3293511) (lf 3556941829)) (node (lf 3020201997) (lf 69825364353055) (lf 876574) (lf 3020201997)) (node (lf 1564735) (lf 62129722662989) (lf 15033876576) (lf 1564735)) (node (lf 8560262142083443753096) (lf 17181941996) (lf 15772450916) (lf 8560262142083443753096)))) (node (node (node (lf 4630585349) (lf 15906513101) (lf 3293443) (lf 139654620758136)) (node (lf 1543675913) (lf 136903762026697) (lf 3342687) (lf 1543675913)) (node (lf 7583703057) (lf 59930162520101) (lf 15302156388) (lf 7583703057)) (node (lf 1614019) (lf 69826438291503) (lf 876611) (lf 1614019))) (node (node (lf 4899020807) (lf 62127843434569) (lf 3195173) (lf 4899020807)) (node (lf 52231030431767) (lf 68725987057749) (lf 9664225296) (lf 52231030431767)) (node (lf 16711606441) (lf 495453140528414790) (lf 14362673238) (lf 16711606441)) (node (lf 125908377182341) (lf 811091) (lf 138551887888456) (lf 125908377182341))) (node (node (lf 3025491222364862709779) (lf 5839167571) (lf 3277107) (lf 3025491222364862709779)) (node (lf 385069) (lf 53332690001999) (lf 1335326) (lf 385069)) (node (lf 8389107765) (lf 128108608430249) (lf 125356405981236) (lf 8389107765)) (node (lf 118211393151111) (lf 8389615707) (lf 14362214486) (lf 118211393151111))) (node (node (lf 46732801122309) (lf 118761551593620) (lf 3244363) (lf 46732801122309)) (node (lf 15906349229) (lf 123710025195735) (lf 16912449566) (lf 15906349229)) (node (lf 8523341871) (lf 62129722466349) (lf 1925302) (lf 8523341871)) (node (lf 745539) (lf 2089087) (lf 15435915366) (lf 745539))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa1a311c1c9050d 0x1602312c1cf05be 0x28a313c57b069e 0xf74203462980f6) (w 0x18b612f82888c57 0x18be1f783bb04dd 0x7ca318c3bb080d 0xb8c14641f386be)) (q (w 0x18d603d81328c67 0x104c20a843d01a5 0xe442024637800e 0x14c02a80568c73) (w 0x18c0574053841a 0xf0c1444055816a 0x2d612f827080af 0xa4231dc3dd07e5))) (q (q (w 0x9ea31ec30303b2 0x1cc09941bb8376 0x18ca31fc3c302ba 0x12b42254633812a) (w 0x190618d833e8897 0xa1a321c4b508f9 0xf742014645877e 0x19261dd84028c8f)) (q (w 0x6dc13b464b850e 0x193e12f82728c9b 0xfe2328c3dd0809 0x6dc13f4653881a) (w 0x49c2018186836f 0x108421a4655877a 0x115c24e84828843 0x192a21ac0e50402)))) (q (q (q (w 0x1162117c22f0466 0xfe2119c0e5084a 0xe44204445982e2 0x14a42d480188c97) (w 0x16a61f184068a53 0x39232bc3c304e5 0x18c4144445788ae 0x137c27480188cb3)) (q (w 0x196e0ae813289d3 0x19762b8813f0a75 0x64a32fc37507e9 0x6e419b4661823e) (w 0x1996125830e8cc7 0x642333c15f07e5 0x12c420c46698302 0x19b600384530cd7))) (q (q (w 0xccc19b80fd0719 0x1c335847e81fb 0x12c423f43338402 0x19be1dc83288cd7) (w 0x3b2338c2e1050d 0x108a0b9c16f02e6 0xefc1934423884a 0xf741f7442584de)) (q (w 0x15e41ba85808ce7 0x19de0af81328ceb 0x63233cc24b0621 0x57c0c9467b82be) (w 0x19fe1be83f08cfb 0x1a340c2e30a01 0xfba20cc41b0832 0x4f429a441b86ea))))) (q (q (q (q (w 0x1a0e10c83ee827b 0x4ca336c66d01c9 0x57c03d8685877a 0x1a1e15f86678cce) (w 0x392344c24b03d1 0xee4193445388a6 0x11fe23f82008d17 0x4d2346c3bb07e5)) (q (w 0xba4270468f8cae 0x1a4e03d81348d23 0x1a34ac3bd080d 0xc32209c4150826) (w 0x1ec05a44158582 0x1a661ee841a8d2f 0x1a6e06280c90d25 0xa2a34ec0670145))) (q (q (w 0x254272469f84be 0x1a8e170830e8d43 0x2a2352c1410279 0xb8c27246a780ee) (w 0x4cc1de83f28d53 0x19de03986768d57 0x13aa21bc4b3086d 0x25427046ad812a)) (q (w 0x1ac6033827c8d5f 0x1ace2c2813f0a99 0x14ca35ac13f0a65 0x59c1f846a58d4a) (w 0x190c24b46b786fa 0xbf617e86438402 0x1a020bac14d02e9 0x47c33e468185c2)))) (q (q (q (w 0x1aee0af83f08d73 0x64a35ec1a304fd 0x60420346bf82ca 0xf0419446c185ea) (w 0x1b1616680b48d87 0x1b1e0e482f50519 0xa2c364c3bf067d 0x1b3603a84d08d97)) (q (w 0x7b2362c0750d89 0xe4420146cf849a 0x1b4e18d83408da3 0x1b561ce839f0869) (w 0xcfa36bc3910da5 0xbfc18b46d98772 0x1b761ba83f08db7 0x171a36fc1c90519))) (q (q (w 0x1a370c5cd0722 0xbfc14844238846 0x1b960e483448dc7 0xd0a373c3910765) (w 0xf7436046e98636 0xcbe19783f68d83 0x1bae2c2816509a1 0x6cc100866b08d9)) (q (w 0xdc61b883a488db 0x7020f0c1a103c1 0xa5c31e41c1833e 0xe2e1b7838a874b) (w 0xe1a1b7c36f0719 0xd9c1c2438786ce 0x31e06380d6870b 0x9a206bc0c90255)))))) (q (q (q (q (q (w 0x65c0da412b8336 0x6ce0cb81b2836b 0x75a0e9c19903a5 0x6640ea41d78332) (w 0x34606280d083ab 0x6c2134c3690741 0xda41d141b1832e 0x34e06280d2871b)) (q (w 0x1b5a1d0c0950d8d 0xbc411743a38692 0x18f61b486d4845f 0x18da029c01300a5) (w 0x107c0034637818a 0x105e20b8006883f 0x392003c41d000d 0x1144072441d889e))) (q (q (w 0x39622a80e4889f 0x80206bc45f01ad 0x11f4100445188f6 0x117e240820088ab) (w 0x80223dc4830401 0x12240954201890a 0x1076259841c8257 0x10fa228c4b308a1)) (q (w 0x12d4246443f896a 0x105e25a841688fb 0x1152227c4b5089d 0x12c42154455896a) (w 0x110625884408857 0x11d2224c4b10891 0x12b400344758962 0x39625680e4800f)))) (q (q (q (w 0x10b222fc4ad08bd 0x127421d442d893a 0x11be24e846e8877 0x124a23bc49d08ed) (w 0x127420f4481893a 0x11ee24e847a883f 0x1112233c46908cd 0x81c00c444588d2)) (q (w 0x67e0cf8018840f 0x62234c5a10031 0x68400c4195832a 0x80e10180188343) (w 0x62105c20b0031 0x166400c44838a72 0x12262c58018890b 0x62246c58f0031))) (q (q (w 0x16c400c44938b5a 0x12b62d28018893b 0x62258c5930031 0x167400c44b38ade) (w 0x14e62cb8018896b 0x622aac5550031 0x5c10640198982 0x1306288820c802f)) (q (w 0x832006c00d0419 0x149426040138026 0x11a62918468841b 0x120a0cac50f0329) (w 0x147c24244838a0a 0x12262898488890b 0x124a246c5170919 0x14c424e44938a5a))))) (q (q (q (q (w 0x12b629384ac893b 0x12ca258c51b0961 0x148425a44b38a1a 0x130628e8538896b) (w 0x62282c5090aa9 0x2402940198972 0x14e1b983388013 0xce609481270cd9)) (q (w 0x3400980170a51 0x5740c944b98c1e 0xe2c07f83f88a13 0x143e0c0818c8a1b) (w 0x72c20c451182ba 0x144e144828d04ce 0x145e17982ed08f5 0x157a28dc11f0321))) (q (q (w 0x160228ec56506aa 0x15c228fc57906aa 0x180a291c57906b2 0xfda292c34b06aa) (w 0x11ac0d8450d8a1a 0xca41dc83ee8a4f 0x98c13083328a5b 0xb0403a82748667)) (q (w 0x155632b81328a73 0x16a202cc03b00b1 0x91c100455f85b6 0xb74186456f8482) (w 0x26c00384328b17 0x11ec25283868867 0x164e16d830c8b1f 0x28a2cbc2b10b15)))) (q (q (q (w 0x11822ccc06d011e 0x10c20b5c16b01ca 0xad42c94431800e 0x164e034841e88c3) (w 0xc6c2cec391067d 0x16961b983b08b43 0x101a2d6c2470621 0x24c05345b18306)) (q (w 0xd9c1b483b08c1f 0x19b61ba83268cd7 0xd9c1b683f10c21 0x1b561ee86dc8d8f) (w 0xfba36bc06704f1 0xa5413c46ed86da 0x1bc61f083f28ddf 0x1bce08281070809))) (q (q (w 0x1bd60cd819704dd 0x1bde08281070811 0x8c0d8842308e1 0xdac19446f9832e) (w 0x1bf61e083428df7 0xfd2376c3670dd9 0x6b421246ff81e2 0x55437847018702)) (q (w 0x84434583ee8e07 0x10c404047058702 0x10c601983428103 0x1c1e08381030da5) (w 0x1c261158231067d 0xc9a218c0310861 0x1a416a470b8636 0x117c20c849100da))))))) (q (q (q (q (q (q (w 0xda4201470d88fe 0xf94203470f86da 0x86c193471182f6 0x1c5618d84308e27) (w 0x100a38bc14f0319 0x1c66172830f0452 0xfc237dc3670df5 0x63238dc38301e2)) (q (w 0xc7c1e2471d82f6 0x1a2c1f8431f87d2 0x5540bc818c87d3 0xe0c337871a8e3f) (w 0x5c00984848e37 0x3cc37f4721801a 0x1c8e108826e8dff 0x1c9610882150849))) (q (q (w 0x1012393c17d0321 0x12941c2472987ca 0x55438e44a588f6 0x1cae0bf81908e3b) (w 0x5c00680130961 0x11940c3472d8bba 0x986130826e88cb 0xb6e17282db08f5)) (q (w 0xc32397c2490621 0xf7431c4731858e 0xba40c084088e67 0x1cde01f80a68e6b) (w 0x64239cc1130e4d 0xe04193473b8e0e 0xfc0eb4381834e 0xc3a0ebc1ef03d2)))) (q (q (q (w 0xd40e947098e12 0x1cfe1ef83f28e7b 0xcfa01dc03b01b9 0x1c243a0c229044a) (w 0x1d0e0e181e88e13 0x6640cb81e90b11 0x46608c81928e8b 0x3423a3c2e7061d)) (q (w 0xb8c270474981f2 0x1d361dd86228e97 0xfa23a7c3910c8d 0x1d4e0af875186ea) (w 0x1d562a183550a91 0xc423abc2e30619 0x71c19f4759849e 0x11ac0d9475b8726))) (q (q (w 0xd3c2a4475d8826 0xb8c187475f8a8a 0x24404b84228ec3 0x1d8e23f82010a26) (w 0x714117c22f0469 0x6e413b4235872e 0x9e23b3c29b0ecb 0x11436747698526)) (q (w 0xc6c1a483288d9f 0xacc16c830c8ed7 0x1dbe16186788edb 0x1bfe0b186ff0325) (w 0xab615482ad04e1 0x65c0cd807b04e5 0x9dc01382788ee3 0x1dd603980a28ee7))))) (q (q (q (q (w 0x1a220ddc0870375 0x1a260cb819906b6 0x19c23bbc7710b19 0xc523bcc19b0332) (w 0xa2a3bdc30304a6 0x196a3bec19b0332 0x6e413d477f80fa 0x1e0622080d284f7)) (q (w 0x9e23c1c1b90675 0x57c0984785853a 0xe2e110838a8f0f 0x8ec3a2835b0b45) (w 0x19c32747458b12 0x1e2e080836e8f13 0x7aa3c6c2ff055d 0x9da3c7c1970332))) (q (q (w 0x58c33f421d843a 0x47c12683b48cff 0xdbe07f836e8f23 0x6740cc8351067d) (w 0x188c2c447938722 0x1e4c2c447958336 0x65c1a583268f27 0x10341fb4797833a)) (q (w 0x6740cc859c8f33 0x1e6e1a9833e8b3b 0x66c145809509cd 0x168a3cec5910332) (w 0xa542ca85890d12 0x14da3cec79d0526 0x15b43b885530276 0x4e22a9c79d0b1a)))) (q (q (q (w 0x5c246479d82e2 0x172e2e58013001a 0x1e7e10d82a90401 0xcfc1a1810b018d) (w 0xfbc10b81e88f43 0x1d6a3d1c37b048a 0x1fc211475b86a2 0xd6c30147a580de)) (q (w 0xce409947a786a6 0x1ea604a82888673 0xfd23c0c78108a5 0x1eae0b3813101f2) (w 0x1e1a3d6c22503a9 0x1ebe28380c50192 0x196617a81810cb1 0x6323d8c13b0a05))) (q (q (w 0x25432c47b382ca 0xa2226ec4dd0cb3 0xa5413d46498c92 0x1ec63d8850a8f6b) (w 0x64c1b9814f07f5 0x1ede08f824f076e 0x4aa3dcc21903d1 0x8840e0412b88be)) (q (w 0xf7417084028383 0x1ebe3d887ae8f77 0x140a3dec1b904f9 0x1a6c2834503827e) (w 0x32409a47bf8f62 0x1f063d88507018a 0xc62281c5030a15 0x84c16a4237846e)))))) (q (q (q (q (q (w 0x1f160a781308f87 0x14bc285c3d30a15 0x3243e244dd89ba 0xfe43d88507018a) (w 0x1042062c7af0a56 0x1a6c28a82930a16 0x141c28184dd0a32 0x1452062c0c50f62)) (q (w 0x31403387bf04f2 0x88c3c540c58f82 0x88e14a87648193 0x1c5214ac34b0dd1) (w 0xa5c3bd44dd8696 0x141e1b3879e8a07 0x163a285c3490b41 0xd54336451586ce))) (q (q (w 0x14ae077871a8a33 0x1c0211ac2f10469 0x84c392452f8592 0x168610987048b1f) (w 0x80211ac23f0469 0x164a336c2b1057a 0x4d22c9c0c500e2 0x3143ae469b819e)) (q (w 0x99c048828a8dd3 0xcfa382c1c90e03 0x17dc390471b8392 0x1c8601680c68bef) (w 0x2a4053805b0df1 0x24414446f9818a 0x1d7624b82fa8e4b 0x724145477b88aa)))) (q (q (q (w 0x69c1bb83268f17 0xadc137479f877e 0x31421186e90402 0x1ec61ba876a8f5f) (w 0xc5a337c66f0db9 0x42c1da4237846e 0xa4c13b410b8206 0x8641bc84348f7f)) (q (w 0x1f06062832b0652 0x1f161f182eb0805 0x1f1e04a82f50c91 0x1f2604a82ed0511) (w 0x10d23e5c47903a9 0x1f3606282eb05e2 0x3231ac1270c69 0x29a3e7c25904aa))) (q (q (w 0x84c18647d1812a 0x31431e47d3861e 0x104e06284128c7b 0x105a003c0c5000d) (w 0x3141994417818a 0x108e06284228667 0x107a20cc0c50831 0x31422b441f818a)) (q (w 0x8ce062823288af 0x1072229c0c508a5 0x314227441d818a 0x39606280e4889f) (w 0x10ca289c0c50a25 0x31421a4433818a 0x5ae062816a886b 0x202386c0c50e19))))) (q (q (q (q (w 0x3143b14081818a 0xce606283388ec7 0x1e023d2c0c50f49 0x117c24840c5818a) (w 0x115a3eac7c30f03 0x113406347d7883e 0x10f406947d9883e 0x11c20984268fb7)) (q (w 0x114c22480c68fbb 0x1f8617884088fbf 0x5c00680130981 0x108c10044c18bda) (w 0x40407f80bc8bdb 0x114424582d081ff 0x4cc01086368203 0x89c1d846378262))) (q (q (w 0x28a201c3970806 0xb6423f47e3812a 0x11d40ea47e585be 0x1ec05247e788fe) (w 0x1fae1be84348fd3 0x13e23f6c07b0c9d 0x108c3e544f98f8e 0x9c03181a08f97)) (q (w 0x1fc603d85548fdf 0x10d23f9c15f0315 0x110422947f582c6 0xf7c15b83ee8fef) (w 0x1fee11984ae8ff3 0x10d23fec3dd07e1 0x107c22647ff8236 0x32c09b48018f42)))) (q (q (q (w 0xde41bb84349007 0x201e0d48272900b 0x1d261958749064d 0x4c2404c06b0bd9) (w 0x6a42aa480b824e 0xbac2f6480d80f6 0x6a415b8260901f 0x99417582869023)) (q (w 0x107425048138392 0x205e0948432902b 0x10c01f841708b9 0x5ec39448198242) (w 0x207614d827e9037 0xfba40fc25b0629 0x15ba410c3df0552 0x208e186830f0566))) (q (q (w 0x209604880970845 0x209e1f0815907e1 0x10d2414c215070d 0xf642ee482b81e2) (w 0x20b608d818a8bbb 0xf5c300839109f1 0x3cc1d844f98c1a 0x13e42ee4601876a)) (q (w 0x17760d1864e89f3 0x15fc27c83d30c29 0x15fe0e5841889f3 0xec2306c2bd0621) (w 0xfbe1bd83ef0426 0x1856113822b03d1 0x20be0bf817b08ad 0x18e2418c6d90c71)))))))) (q (q (q (q (q (q (q (w 0x8b4100483387ca 0x20d61dc8340845b 0x10d241bc3910da2 0xb0c39748398452) (w 0x42408683408e5f 0x8c411383b49077 0x20fe115828a907b 0x209421181d10515)) (q (w 0x1f8641787e09083 0x1c4e0d6871304dd 0xdb407180d70789 0x117c24882d281af) (w 0xab424a82d281c7 0x65c1458287104a 0x97c1388273042e 0x12460fe82d288bf))) (q (q (w 0x138224ac7ad050d 0xdac06b47ad8fc6 0x1cfe15b873e81af 0xc3411282b108fd) (w 0x97c18782870fa6 0x19b42c783109087 0x35c42182df0fca 0x25c4128419000e)) (q (w 0x1f24270400784be 0x1abc14581cf0402 0x97c18d88410e26 0x75206bc5470a6e) (w 0x163e23c82011022 0x153c389c65909c1 0x163a0b8c1710ca6 0x1f44270458f8846)))) (q (q (q (w 0x1534297858f005e 0x18b4145822b02e2 0x97c2a080d70d5e 0x151c29b806d00f2) (w 0x35e3d68075099e 0x19b410081ad04dd 0xbc16f82d90846 0x1c053862d0516)) (q (w 0x1b429b854701ae 0x4b412f87ad00f2 0x122c1158450800f 0x85c15682d308be) (w 0x35e12f827104e6 0xb7c05188250cd9 0xfc222fc25f04e2 0xec4305452f87c2))) (q (q (w 0x7c0f286e88b1f 0x7c0f2846c9023 0x210e14580a50456 0x117c422c01f0151) (w 0x210a22fc25f04e6 0x9cc10b862d055a 0x1abc421c25f04e2 0x211e00385470a6e)) (q (w 0xeda391c7230621 0x11c2a48849823e 0x204421482110432 0x1f4401781e5082e) (w 0x1e4003853709c2 0x1abc145884700da 0xbc053400784be 0x14dc10081e58846))))) (q (q (q (q (w 0xaa4145822b0a8e 0xb240b8854c9097 0x1504003826f1096 0x1d4267806d00f2) (w 0x97c357862d108e 0x5c61088310800f 0x108c100866d0e45 0x1c16c80a7005e)) (q (w 0x1b403c85470a6e 0x97c145822b108e 0x138a003c6af0c5a 0x33409b4723812a) (w 0xaac116484782b6 0x107c41784070812 0x1ec0d78847104a 0x8b604b8091042e))) (q (q (w 0x14ce299807b0f59 0x20940514007800e 0x9c410b82f10402 0x1ec13981af055a) (w 0x55429742ad84be 0x6ac0e285ec82ab 0x134420684588357 0xf942d8452f8aee)) (q (w 0x212e1cc84088b63 0x202a426c225061d 0x5f4229480b82b2 0x7e4248484f82f2) (w 0x9cc10b86e88923 0xf4c2c0485184e2 0x6940e581aa90a7 0xa2c04c87a48357)))) (q (q (q (w 0x97c0d281ab0402 0x1d7417982ed00de 0x1be03f846d08aa 0xb7c04cc2f309e1) (w 0x6cc23784428357 0x3b627c80ec8397 0x5ca004c4f90011 0x13e407e417389f2)) (q (w 0x3627c800c81fb 0x5a009c4f90025 0x13e43e7401789f2 0x5c00984b489f3) (w 0x4bc1fa475d801a 0x215603d84e28f9f 0x15ac42bc07b04e1 0x14b63e7852c90b3))) (q (q (w 0xbea3e7c7ab0869 0x120a0fcc1f903f6 0x15420fdc00d002e 0x1b4420485b80f6) (w 0x1e8242ec25f0ac2 0x57c1fa485f8862 0x218e2a8858510c3 0x2196211802f0515)) (q (w 0x97c0368825014e 0xb6416f820110cf 0x97c13780230dea 0x21ae1de813090d3) (w 0x97c137817110d1 0x4ec0034869816a 0x25443287d0800f 0x804432c25f00da)))))) (q (q (q (q (q (w 0x21be2b6886d8ef6 0x8c43782f309c9 0x2d4434825f04de 0x21bc17684e490df) (w 0x3540a7813890df 0x8642bc83f50a6a 0x2d4033886f035a 0xcda437c25f04de)) (q (w 0x21bc2c2487186ba 0xcfc1ae857a90df 0x15e411582310676 0x4c4065832500de) (w 0xfcc39f83bd0772 0x1544431815f06e6 0x9c42b688690a6a 0x97c437826f0346))) (q (q (w 0x1bc10c886280df 0x1be12f886f04de 0xcee0a8815b08ad 0x9c4037807b0ad1) (w 0x133a037c25f10de 0x1c037486382ca 0x157603d855c90df 0x6b443682f310a9)) (q (w 0x9bc01186f510d2 0x21ce12f886f016a 0x27c04b81ed0dd1 0x21b411582270516) (w 0x8c37a886900da 0x21cc05a825f04de 0x109c39c804690e7 0x106420987d108a6)))) (q (q (q (w 0x158424f81d103f2 0x217603683d710ba 0x254412849f03f1 0xfd40b1885d0516) (w 0x21cc0d2821910c2 0x1c0c37a806f10d2 0x2d412f826f0046 0xbb442a406f90de)) (q (w 0x1be43780b500de 0x15a205ac86b07e5 0x97c037886f10ae 0x97c13880750a5e) (w 0x1be003858710d2 0x15920fcc31b0655 0x216c13842ed80f6 0xfe224fc25f00de))) (q (q (w 0xf4c24f417382e6 0x1be12f806f10b2 0x19b424fc07910cd 0x1bd603782df0ada) (w 0x1c37a856d08bd 0x1f8c03c886c8deb 0xbcc2b6806f0552 0x139403782c910b3)) (q (w 0xb2c42c485d8b0a 0x14be037885d0a5e 0x139242cc1af04e5 0x21c2297c6f50a5e) (w 0x1c29746f581aa 0x127e24f845e8a5f 0x219242ec03d014d 0x8043bd87e300f2))))) (q (q (q (q (w 0x1542432c06f0552 0x13c2297c52f07a6 0x1f8c3bd4867812a 0x21a616482bf0552) (w 0x14bc096855d0132 0x26603782bf0b2a 0xb8c22f812d10a9 0x38a22fc52f0ee2)) (q (w 0x9cc10b82a90356 0x1dd20d5c59504be 0x6ac278886d812a 0x4b4037845f0aba) (w 0x1f6a04cc0990a5e 0xfc4209832501f2 0x4cc09b83bd004a 0x1ec04b80910fe2))) (q (q (w 0x8ac0af869f0357 0xc2429782a90ef6 0x1dc403782c90132 0x211406b445f8a5e) (w 0x1ec3b882730abb 0xc24297825f08be 0x216406b445f8132 0x2543be884310d2)) (q (w 0x14bc037825f00f6 0x117c17980990612 0x13c089850881af 0x2b405980f70672) (w 0x9420c842f0872 0x2440ae8635026e 0x1dec115828b012e 0xaa412f877104e6)))) (q (q (q (w 0x14bc03e80990612 0x1f8c03780d70596 0x13e29780d700fa 0x13c2c380070ad5) (w 0x21940d5883e8133 0xb2415f85af04be 0x264027815f00de 0xb7c24f866c8133)) (q (w 0x13c0038586815b 0x2b404c855c8167 0x9cc027806f0b5e 0x182204cc25f00f6) (w 0x1dfc1e0833f07ae 0x219411582310132 0x15ac03d8273042e 0x1bc12f80ad0166))) (q (q (w 0x13e02785870b5e 0x63a037c6a10c59 0x9442840998e0e 0x13c1e9806e815b) (w 0x2ce00981fa80df 0x13c31680950a01 0xbd4270404f80de 0x35e1eb84b480df)) (q (w 0x3de03680790845 0x64a089c00709c9 0xe64202418f81de 0x13c32c81128357) (w 0x7ee32c84e28227 0x9ca089c04f0226 0x44c096825f10aa 0x4c2118c04f05ea))))))) (q (q (q (q (q (q (w 0xea40c5442f81f2 0xfc435b882f080a 0x62a21cc3dd02be 0xe641d9445f8de6) (w 0x209400f86a6893f 0x9b408982ad1086 0xbc417582170402 0x1a5c1188197009e)) (q (w 0x1fb408942318226 0x24440880a8855b 0x85c1368197045a 0xa1c089804f0066) (w 0xab4118862d04be 0x13e12f811310ae 0x4d409980f501a5 0x44e10981e881eb))) (q (q (w 0x13c2b180070af9 0x1ec3f184f6800f 0x107a003c007009e 0x1b04271404f812e) (w 0x8c610b80e2845b 0x1b62156c40f07f1 0x1a2c20d452f8722 0xcd401381c08837)) (q (w 0xdec3f54027866e 0x15761dc87c08383 0x117a336c0450fa1 0x1a2c36e445f82fe) (w 0x1aea345c3750352 0x1a5e0af86858d0a 0x142a24fc115093d 0x209410046d98392)))) (q (q (q (w 0x1f6e3f184fc8eff 0xd0a3f5c0250aa9 0xe5c21a47ed805a 0x20fe06480bc8fe3) (w 0xade16482b70869 0xe12190c32104e5 0x10644274815902a 0xc2e24a830a90ab)) (q (w 0x1ec24ac7e309c9 0x7440e785ec90af 0x2ac21b843c8bdb 0x49409180ec886f) (w 0x9cc118827081db 0xe5c24087e0824b 0x192a118c23105a6 0x2b409b42d38302))) (q (q (w 0x7409b40ad8aaa 0x38e12280e28fc3 0x216604b81d10d95 0x1c32432c11b0fbd) (w 0xc8c13948698482 0xe641cb855c90df 0x15762d88409080e 0x9c418587a508f1)) (q (w 0x200c19b430b84be 0xee436844798346 0x1dc409488508f4b 0x3400984889007) (w 0x21143744489802e 0x1ba604b80910c9e 0x17d62fc834f0be9 0x14521c4c38907ed))))) (q (q (q (q (w 0x87c28645f9842a 0x10041da421f87ee 0x21ce08a833a90a3 0x1e7a43ac2930ee5) (w 0x66c199479f86ae 0x1f2613287c88667 0x1f2a373c34f0dcd 0x66440847cb8332)) (q (w 0x11b60cb846c9023 0x7023f3c1990fcd 0xd9c40241c186ce 0x17b60cc85ec900b) (w 0x1eba3e0c6fb0f81 0xbc40847af8666 0x21de2fc83b49023 0x1252059c2550165))) (q (q (w 0xb4a24ac7ad027e 0x12543ed487985ea 0x1f6e07d83b2892b 0x133a1c6c7fb0719) (w 0x4f429947fb80ea 0x4fc42d413d8a96 0x4f40a08495027a 0x125403d85668a67)) (q (w 0x45411944958a66 0x4ec2c1485b8236 0x4f624a8533027a 0x1c4c24ac3d30a9d) (w 0x14ce09e83db028e 0x97c170884d0ce1 0xaf415887e68e27 0x97c14480330616)))) (q (q (q (w 0x97c17086710e26 0x193a185c2e10e1e 0xd1c03e815d08f2 0x1dc41854479800e) (w 0x19c609d85328617 0x147628f813b0a39 0x14942fa471380f6 0x17d63f184fa8a4b)) (q (w 0x13ca3f3c00706aa 0x4f43f3884d8fc6 0x4f400385330e26 0x17fc37488428e27) (w 0x97c1388217032e 0x211423646e98c9e 0x1ba41a786250c16 0x1c1eb82b10f4e))) (q (q (w 0x9c410b8713063a 0xac609e864f04be 0xac42f588671085 0x1c4c18e864f032e) (w 0xf5c03d85608563 0x1c15882ed069e 0xd3c2b042b1827a 0xf3c2c342ed8aca)) (q (w 0x16041ad830b0dd3 0xc2e09e8007067a 0x1f9e07081510c6d 0x1542185c2b10615) (w 0xc2c2bb48438562 0xac431382b11086 0x13d2158c13d000e 0x1c1a7830b8fc6)))))) (q (q (q (q (q (w 0x1ec1eb85f5027a 0x4f400383d705da 0x20bc23b81d49087 0x18b414386950066) (w 0x161c11881fd05d6 0x4d40a7815b0ca6 0x21c41ad80cb026e 0x68c2c0857d042e)) (q (w 0x97c1f3864f04e2 0xac41848533000e 0x210c23c833d0ada 0x154403d813d0e26) (w 0x210c00386271086 0x177437a4231827a 0xac629987130462 0x11e631386710461))) (q (q (w 0x4ec06a879d0d99 0x14cc389823100ce 0x4f400384790562 0x8c609d8626827b) (w 0xac62de834f0b71 0x115a09ac1290269 0x9e223cc82f1096 0x21cc0c845338106)) (q (w 0x19c641785dd831a 0xea072c0e508c9 0x32c0c980a90222 0x46c417403b826e) (w 0x28c048804e88cb 0x58422b404f8d36 0x11940c9415382a6 0x1e7c23f4161831a)))) (q (q (q (w 0x1196144851304ca 0xcea195c01f0655 0x19c6338816101be 0x7da34ac1270265) (w 0x63c09b41f784b6 0xd6c1d8418f82b6 0x9ee14d827a8d9b 0x1c4e32c83d709c9)) (q (w 0x8340098017033d 0x13b20dec1bf037a 0x27c3be41bf8cb2 0x66c143478f8f1e) (w 0x11ac0da479d8332 0x1e7e10881ea88d7 0x154239bc0970e6d 0xf5c37446b58d6a))) (q (q (w 0x214c30d46e98e26 0x210e1e985708e27 0x47c39c833b0325 0x2116017841f0fba) (w 0xc3c3e9802f10d1 0x18cc3e48757014e 0xa22429c09505c6 0x12ea433c2eb04ca)) (q (w 0x5740c64869823e 0x13a63f184e890e7 0x22a158c7a70561 0x19c3d647a780c2) (w 0xcbe19782768f5b 0x6c243dc3d30ae5 0xb1418841b18432 0x214a162c2430433))))) (q (q (q (q (w 0x1b42038c7e300e2 0x1c4270474d8e9a 0x214e1e984e480e3 0xe4437388290769) (w 0x21f612382189053 0x14dc1f380710a91 0x1f2427040718a8e 0xc3418782410faa)) (q (w 0x14dc09e83e70fa6 0x1c43a585490a8e 0xb563c082d480e3 0x1e061c981cf0c81) (w 0xa3243fc70f0c25 0x188c0e483bf10be 0xc3415a856e90bf 0x11f43e14881861e))) (q (q (w 0x188c42f8265088e 0x1f0e0e2846488fb 0x15962c0813b0ac9 0x155e2ab813b0ae1) (w 0x163e1b383690b1d 0x7b40f4801f0369 0x1dc035842290bf 0xc3c0f3828c9107)) (q (w 0x1c32442c2c50fca 0x1f4c1468225056a 0x86215ac30f061a 0x11c15a87e50492) (w 0x106420b8429110a 0x1f7210cc01b00d2 0x28c053826700ee 0xa340e8879d0512)))) (q (q (q (w 0x18cc0e787d48493 0x1f5215ac86d0f92 0x105e27a886d0f92 0x10a6311863f08f9) (w 0x99431f87090fa9 0xad427d447d877e 0x1f4c3ce860b0c7f 0xf9c09e830f061a)) (q (w 0x9241e986a08e1b 0xc3c18684290f6e 0x92638683e7027a 0xbc10c82670101) (w 0x28c144828d0036 0x1c8c10cc79d014e 0x9241f3813d0ac6 0x1a9c067832a8493))) (q (q (w 0xc3443f863e8513 0x4f43ce830f0fa6 0x119c32a432b87ce 0xeac08a818d0266) (w 0x14240ae80731102 0x1b4428043ab861e 0xcac1d587d50556 0xf9c15a847d0c4a)) (q (w 0xc3c3e9879d027a 0x15aa155c87f061a 0x7ee12482ab03f6 0xf9c3018241082d) (w 0xc3c3e9879d027a 0x7ec2b085ff061a 0xb8c42941fb8dd2 0x7ee0fd868103f6))))))))) (q (q (q (q (q (q (q (q (w 0x7ec09686a10431 0x7ec09d83e7027a 0x4ec2be421980e2 0x7ec03882190493) (w 0xd8c33142198d52 0x7ec09d82188557 0xd6c2b841fb80e2 0xd6c27542198b02)) (q (w 0x7ec3748626856b 0xad615a84fa8657 0x1072031c0630115 0x34c21e84130b3e) (w 0x4140938129012e 0x4cc051818f026e 0x5740398193031a 0x105e3f080a88757))) (q (q (w 0xeae0ae80730756 0x19c01d814f07f1 0x36c1e984110f7a 0xbb418483db0556) (w 0xd1c19582b10276 0x1ba40fd852500e2 0x1c61e985348077 0x138206dc82508e1)) (q (w 0x9420fdc54f10f2 0x115441784870a36 0xed41bc837708f6 0x1c40fd42518766) (w 0xf0441d40718a92 0x1c6038854483f7 0x2014155c11b0dcd 0x1b4c3e281d10fbe)))) (q (q (q (w 0x5ec1c8850b0f02 0x4ec350432b82fe 0x138c09d84e486ef 0xa3403588448853) (w 0x2543f187d10512 0x19040e887d888cf 0x744146447d8da6 0x99c3924487812e)) (q (w 0x4a4035804e84cf 0x13c144847c809f 0x19040e880c7089a 0x13e18d883b0da6) (w 0xec2f983d30aed 0x7243828800889b 0x139423284668ac3 0x102c1e982d70d42))) (q (q (w 0x5dc18d804f071e 0x1ac3f1404f8f02 0x13c1b484f708fa 0x10341b9876b019e) (w 0x149418d883b0f32 0x1c2c0d1827c809f 0x1f240bc8067100a 0x1e0402785010fc6)) (q (w 0x1494226831b1076 0xdcc3cc404f8e26 0x64a0bbc5af0f2e 0xe3e3e481790ffe) (w 0x10a41c782490ac5 0x53c10785650f02 0x5dc20686530a1a 0x15aa124c31b1076))))) (q (q (q (q (w 0x102e2c3838f8276 0x11340bb804f0492 0x194a027c52500e2 0x4bc3e042498e2e) (w 0x6440c6870702a2 0x1e0418d87e30f92 0x5dc124861b0a02 0x5de0278525089a)) (q (w 0x102a214c0c1103d 0x113402781770492 0xf4c2bc404f80e2 0x168a027c04f0bfa) (w 0x13dc19541778b3a 0x9260bb865909f6 0xdb4128870710c9 0x1f14369872903a2))) (q (q (w 0x1e0428586d90c72 0xec12484fb0722 0x196427981770cb2 0x1c6a027c525009e) (w 0x7461c884050772 0x46c22a837f0dcd 0x92606387df088e 0x8d436583450062)) (q (w 0x5ec1c887c50392 0xe4438d836b02fe 0x1b5c3f1403183a2 0x78c15284f103a3) (w 0x94601d83db0502 0x13c4152c6b10fc5 0xec12885b70372 0xcae1df856084a3)))) (q (q (q (w 0x1f443c58077007e 0x13941bfc0950fc6 0x1df41bf440b8ada 0xf4c205437f812a) (w 0x113609387e68817 0x126c0f6844b0e41 0xd0c3bd82fb048a 0x1b7c3c583bf04ca)) (q (w 0x102c28042fb8392 0x9ec421437f86fe 0x13aa205c7e300ce 0xdfc205844b8ece) (w 0x1402205c04f04a2 0x102c2e081b9054a 0x13ea152c04f06fe 0xdfe0bb86590062))) (q (q (w 0x18dc25081891051 0x1b9a0c4c44d083a 0x62408d815b085e 0xd041e083b90c72) (w 0x6261c8844d0492 0x4cc07a814b086d 0xc094806b00be 0x45443b849e8297)) (q (w 0xd8c0f8440b81be 0x16ec11d829b0372 0x52c20581890cd6 0x19240e181cf0506) (w 0x196418e83ab0d96 0x52e1c887c510b2 0xa14205870f0311 0x6261c887c5039e)))))) (q (q (q (q (q (w 0xbc40f8c17f0491 0xee41b587a50c72 0x11340c48345067e 0x21643e2814b0122) (w 0x5dc1bf84fb0722 0xc741f382a50cb2 0x52e038804f04a2 0xfc021819b0655)) (q (w 0x62604a87d10f16 0xda41ca839305f5 0x7243c586cb0336 0x1c4c0c484e306ee) (w 0x9ec2ab403b8076 0x19c3f1844a8313 0xee128803b0312 0x20dc38787110491))) (q (q (w 0x1f140e782850816 0x5ec0f842498722 0xdac3d2863905e2 0x9241a2833f0772) (w 0x21643e281890d3a 0x5dc27d83910062 0xf9c0a5803b0cb2 0x1c40278251063a)) (q (w 0xc43b382b08063 0x15ea018c04f04a2 0xee018860907a6 0xc401d865909e9) (w 0xee3e1828c8063 0x116a018c6e90061 0x1572027c121083a 0x92c2c740718b52)))) (q (q (q (w 0x4fc2a3414b8c16 0xf4430941898afa 0xdb435d41f18bb6 0xf642ed424986ce) (w 0x60433d42518afa 0xdac1b4879a854b 0x1d04113864485f7 0x53405b80ae8657)) (q (w 0x82412e406580ca 0x1d9c10f436b840a 0xd34385436b86d6 0xf342ba434d8352) (w 0x177a1bbc3cb06db 0x53c05b878d0cc2 0x96c061813d07f2 0x2ba1bfc3170626))) (q (q (w 0x30c18b40eb81d6 0xff2205c31304b6 0xc5c20580b70b4a 0x13341c8834f0476) (w 0xc4c12d84c9098e 0x13143c683d507a2 0x4f4189825b06fe 0xa4400781e086ff)) (q (w 0xfe40a68065015e 0x1f40ae855480cb 0x11403d80a880fb 0x1e3405b83f883c3) (w 0x63c42740b7862e 0x4ec2ad43fd90e6 0x10c01f841907fa 0x15d429f80a90b32))))) (q (q (q (q (w 0x176c2da84d700ea 0xff609e84ef0b22 0x1e34032c3d500c9 0xdfc12e80c107fa) (w 0xc5c18982050412 0xc5c1048064840b 0x160a032c0b70f1a 0xddc2f080b787b2)) (q (w 0x816102813d0413 0x130c2e1866d0b65 0x1521bbc36b09da 0x9e42ad82af02da) (w 0x21ec2e9416d8062 0x5b427685c30cb2 0x814032831707f2 0x170c43684d482db))) (q (q (w 0x18c157437f89da 0x4b41bf82790ee6 0xc4c1bb80c102da 0x18e0328205062e) (w 0x9e4157814d00a9 0x1961e6857280ab 0xfe402a816d8b9e 0x156102831700c6)) (q (w 0xfe40a786610985 0x15412d836b0b9a 0x108a02ac2050626 0x18e100808f0126) (w 0x4cc0158043102d 0x2b2102c0a30152 0x3aa056c3c30252 0x4f42ad40eb802a)))) (q (q (q (w 0xc429e436b8ab2 0xc409e848c86ef 0x1cb409e85ca87fb 0x8340cf87be8817) (w 0x13e42e58013002e 0xbfc02a442f84b2 0x29c00d80a2886f 0x11360de82768897)) (q (w 0xcca22dc2b30401 0x9d4138802b003e 0xd0a199c0a30152 0x1374053802d005e) (w 0x119e044876888cb 0x11f62ba813d0ae5 0xe1e11984a7070d 0x171224dc2e10e99))) (q (q (w 0xdaa250c13d0062 0x120a1b5c55b0062 0xaa414344c986c2 0x85c08944e384ca) (w 0xdd41d7885e8227 0x13e610d8100875f 0x10d2292c64305f1 0x73420c45578456)) (q (w 0x157613182708ab3 0x15960d2837b0c5d 0x12c42c7c3d90965 0xd0439e833e8963) (w 0x167e09d84b28b3b 0xfae1de83eb0265 0x169606786c30d35 0xfd22d4c1a30ea1))))))) (q (q (q (q (q (q (w 0x54259426d84da 0x172e1e980110016 0x172c298865909bd 0x14c601680a489bf) (w 0x5400584df0961 0x167c282400b8022 0x12c626480fc8023 0x107a264c2c90ac9)) (q (w 0x167226fc06d00f2 0x14c2fb456588ea 0xd5407e85f680a7 0xff429445cb868e) (w 0xd8c13b80fd053e 0x119404887dc8bef 0x189618d80a90146 0x474317c2df0869))) (q (q (w 0xedc18782b3022e 0x45e12787590e5e 0x41c16182b30c5d 0xec41db8311061e) (w 0x1f740358624823b 0x1c2c23282890df2 0x91c0f984b50636 0x1340d0819f0476)) (q (w 0xdd441381170032 0x1cb41aa83fd0926 0x122423481950b1e 0x2c10182070416) (w 0x14ac08e41178906 0x6542348117076e 0x124c1ba8355104e 0x81c2c7872d07fa)))) (q (q (q (w 0x1304005820b0406 0x122414f829b0a52 0x2c10182070416 0x13a4396411784d6) (w 0x82c10182070b1e 0x45c13f80670016 0x1cb40cf85f7090a 0x81c10584890b1e)) (q (w 0x45e241800b0406 0x35e1a780d70965 0x67c29485cb000d 0x163c205848d0e5a) (w 0x2c10382030416 0xa8434384c0823b 0x124c2468489023a 0x82c2c781170816))) (q (q (w 0x47600582070406 0x163c39680d7000d 0x2c10182070416 0x6206bc117091a) (w 0xd940fa804d0d72 0x124c08e80d70972 0x67c24181170816 0x82c244858f0342)) (q (w 0x440058203040e 0x6614f82768023 0x12c2008c0110905 0x163c396813d033e) (w 0x2c1058203040e 0x163c003872c81af 0x2c1058203040e 0x35c242801106ae))))) (q (q (q (q (w 0x45e14e827681af 0xf1c24e411d8982 0x1cb437484b50936 0x82c10182070b1e) (w 0x82c08e80110016 0x2c1018207033e 0x1aea06bc0d7091a 0xef406586dd00a6)) (q (w 0x14e0af8133026e 0x14a08ec3910e35 0x12340cf827d00ce 0xff4249835b000e) (w 0x80c103858f0e5a 0x35c294800b0416 0x167c24140118022 0xa1a008c0110a0a))) (q (q (w 0xa2a029c2651042 0x103402a40d78776 0x20f41cb864680ab 0x7040b483f0832b) (w 0x20ec04c41698466 0x20ec39d40998636 0xfc2b041a18636 0xb0c18841f38086)) (q (w 0xa32101c24303eb 0xef436e420785be 0x187c09f8586848f 0xf642c3424f8a9e) (w 0x106401f860e84fb 0x3ec07981928513 0x25c42e81208517 0x115c227841f08ba)))) (q (q (q (w 0xa7e0c9818d020a 0x4a4093813700ee 0x184c2a7838f02be 0xc431080cb0b5e) (w 0x18841ba83830bca 0x9f42f285d30062 0x15a150c587049e 0x118c04b81870a2e)) (q (w 0x41422b844f083e 0x86c1458193031a 0x49c09b80b500ee 0x3542b5815f0252) (w 0x184c15085fd0a9e 0xc431080cb0b5e 0x93c13e85e50ba6 0x2d609d854e80af))) (q (q (w 0xef402b86bb0ad6 0x17942e980310c42 0x15e2c3824f04fa 0x1e1c2b580b50b0d) (w 0xc431080cb00ae 0x174c127827d0bca 0x2ec0ba80bc80af 0x2ee10881b4816b)) (q (w 0x2f61ec83cb0289 0x9e2071c23f01c5 0x3bc09b4145810a 0x4bc092417581e2) (w 0x61e2b28452824b 0xde437380ef0ed5 0x93e1a4870a8423 0x106213ec1810c55)))))) (q (q (q (q (q (w 0xd9602182a1807e 0x154207ec1b901f9 0xdd4385438387b2 0xff61c88830871f) (w 0xaba01ac0350fbd 0xa42205c2770fde 0x118e051808d0e86 0x642150c2a108fd)) (q (w 0xd94053446981e2 0x64c0be87f48907 0xc52242c71f0322 0x8f43a344898182) (w 0x1c1c23287d6891b 0x89419544938636 0x23c04988548657 0x23c04984188937))) (q (q (w 0x5f40bc841c893b 0x16ac018858c8963 0x12d632c84fe8967 0x1092008c0110959) (w 0x85421a44258352 0x64c0c683f5020a 0x6fa256c6ff0e06 0x98c40341bf8062)) (q (w 0x10f4221841309be 0x1ee225cc03f0086 0x8560898673042a 0x1306315810d0c8d) (w 0x193202ac30100a9 0x95421744e98536 0xe1e1b38386885f 0x81a08ec3510239)))) (q (q (q (w 0x1e742894207838a 0x4d603581348a0b 0xea1d6c3ad075d 0xd2c232403b8f3a) (w 0x1c637d8070875f 0x124a232c6ed0959 0xd3c30344938696 0x294408869e895b)) (q (w 0x193c12f8271042e 0xc115846c8a27 0x11b634f85130c5a 0x1d7c1ed83d7028d) (w 0x2d2294c0070a27 0x186205ac0c901fe 0xf5c2c240c9895a 0x3fe003813d0192))) (q (q (w 0xc8c056809708d9 0x4dc099864f042e 0x1ec333873f0d8e 0x78c003877102be) (w 0x1474056c0ff027a 0x1392191c0070a52 0xb243d7802f0fa2 0x193c137807900da)) (q (w 0x18b4115819904be 0x1bd42a8406d8d3e 0xf5c18e806d0346 0x2b429480ff03c6) (w 0x8c4003406d8646 0x14a4003806d05da 0x8c4176406d815a 0x3fc1eb86a081ff))))) (q (q (q (q (w 0x1b40038529015a 0x4e40d1878880db 0x3540a785ff10e2 0x182c2b186c7069e) (w 0x14a4056832300da 0x462036c13d000e 0xf5c10c40ad82c6 0x1b6003806d0562)) (q (w 0x19ca006c00d0021 0xf740e0816905a2 0x3fe228848b0402 0x58e1ef82a907e5) (w 0xca20b4c2430c19 0x103418b419981de 0x142c2bc4231860a 0x9643ae42438b0e))) (q (q (w 0x50e1e6814284bf 0xbb609e80310b8d 0x30418c86db085d 0x44402c80a88647) (w 0x10bc02884f50cd2 0x30411886090eba 0x17642e3827900ce 0xac4231405185da)) (q (w 0xc5411d825b0b72 0x68c033805105fe 0x17642e387bf04f2 0x15ea028c0c105da) (w 0x16609e85d907b2 0x1822088c25504bd 0x8c60a784f50a1e 0x14412a83030629)))) (q (q (q (w 0xa4c191840f0c0a 0x14602c85c70182 0x3b402480d901b9 0xfdc0b781430662) (w 0x82c1568173065e 0x44410f808704ee 0xc6422c853304f2 0xc4302840f053a)) (q (w 0x1642e380510bb2 0xfe2028c5210182 0x8dc3ae80550462 0xbb4302840f053a) (w 0x1662ec813d0b8e 0x1e14076c0b90559 0x181414e821d00b2 0x176409e85c705da))) (q (q (w 0x164076831880b3 0xbb4302829d081e 0x1e142ec813d0b8e 0x4f417685c70c0a) (w 0x4fc2a240598bb2 0x47c33440ed8af6 0xf44304860309ea 0x14602c8051098e)) (q (w 0x16611482270c8d 0xd12088c3770a99 0x7aa084c109021a 0x178a05dc1ed0176) (w 0x1b430e410d896a 0x50435a411f8d66 0x50e3f288808283 0x7d20b7c81b030d)))))))) (q (q (q (q (q (q (q (w 0xb7c16c82010ade 0x1e7c0f641879046 0x12a4255845506ca 0x114429341f584d2) (w 0x69c2d081ee8417 0x8a639b8422843b 0xb7c118c23d061d 0x12e41df8748847b)) (q (w 0x95605488070086 0x2a4053809301ed 0x1664100847f06ca 0x3de2cb8169091a) (w 0xdac2b4822d0ab5 0x5a635a85670706 0xb1c0b284650621 0x7b41b287e4845b))) (q (q (w 0x40c083834484b7 0x15aa12fc1090322 0x17b20b4c16907a6 0x18cc04a82670896) (w 0x254146432385c6 0x5a60b48550865f 0x1f4c18780f11071 0x1cd437b855f0b62)) (q (w 0xdae0c081910a1e 0x1cb21bbc2170d05 0x82a183c301060e 0x154c2d340238046) (w 0x10be29786d08707 0x11562f1811f0ba1 0x20e04380830021 0x21e018813d0b99)))) (q (q (q (w 0xc42231c1590de1 0xc8c3e54465844e 0xc3c3e98225005e 0x29c171876d0c66) (w 0xc0c11c42258896 0x1b42e941d983b2 0x1b426a42398bca 0xa6c0db446d89ae)) (q (w 0x122e07c8136836f 0x5a2254c1670ffa 0x1f4c16a413b8276 0xbb617685d88957) (w 0x1392256c4a10ba9 0x143c27244b58ec2 0x131e33084bc8973 0x12d226ac0771011))) (q (q (w 0x18d225ac5810496 0x1ac31b451d82a2 0xa6421b45218266 0xef435d4437881e) (w 0x8a2293c15f0262 0x804051807700d6 0x1a842ba4229840e 0x14be16d86708a53)) (q (w 0x61a12cc2590631 0xdd433745518846 0x156e28784f08aa7 0x157e2bb813f0a81) (w 0x106a2b0c6e90b69 0x4f4277441b86ea 0x87e10f83188ac7 0x15961ba86bd07d1))))) (q (q (q (q (w 0x159e29d81a90a79 0xb5618782a905a9 0x322b4c8630a99 0x962006c0170026) (w 0xf8c29242598182 0x1a603483648ad7 0x11aa12bc2570019 0xc04006446b88a2)) (q (w 0x96612c8317046e 0x91c1f4826d0265 0x131c2c0424786ea 0x15e433a824e84db) (w 0x13d2127c5810af6 0x1d9428643018792 0x89604a8224862f 0x892263c26709c2))) (q (q (w 0x1dc052422584ce 0x164c22b450d8086 0xb040b883328adf 0x151c26787fb0a72) (w 0xefc190869282e3 0x1382190c07b0782 0xba41b54333830a 0x896171822485d3)) (q (w 0xdae2a283c90a95 0x5a2233c46702d1 0x57c35540898112 0x163e1bd83f48a73) (w 0x203a2c9c2b30619 0x165e10a828d0e02 0xe661cc86f30769 0x56409386d50a41)))) (q (q (q (w 0x2aa2cfc3dd0d6e 0x4a4035805f0cee 0x10ec17a82eb0506 0x114c22b85050832) (w 0x165c0f383990b3e 0x1df401f83dd0d6e 0x64202fc35b046a 0xc42e440ab90a2)) (q (w 0x3e437342838c22 0x10ee039818e85eb 0x64c35d80ef10d5 0x7ba077c15b0516) (w 0x5a2145c377048a 0x4b404541398272 0x21604281688117 0x5a206ac0d502d1))) (q (q (w 0x4b43d3437788b2 0x5160a2816888b3 0x2d205ec12d0179 0x195c34d40b5825a) (w 0x74347412d835e 0x1fac09b401f803e 0x3f42eb416980fe 0x20aa07ec34706aa)) (q (w 0xecc41081490de6 0x191c32887fd0806 0x13b20d7c3dd07de 0x13b21a3c031027a) (w 0x94c12b45058ac6 0x106a12bc31304a7 0x1fe415b8435035a 0xd2412341ad86ea)))))) (q (q (q (q (q (w 0xa4c226424782be 0x33606687b08837 0x1932226c2c30b1d 0xf542bd4563852e) (w 0x5a2cbc3d90b1f 0xe9414880150816 0xa5c3b984590116 0x1e3410640158ac6)) (q (w 0x2740cf83a501d6 0xe9437180128117 0x1612009c1dd052e 0xfec0d1833d049e) (w 0x2bc074814d0716 0x43c00480c2813b 0x140c0ec837101ce 0x274157800d04a6))) (q (q (w 0x4c14780370072 0xf443b982770116 0xcf41ec8223052e 0x52004c5630b2e) (w 0x1841d2801705fe 0x158c14b800f028a 0x2f423340098012 0x2614b82790012)) (q (w 0x47a006c0f30331 0x86c1c2400f827a 0x4e0af83f30d76 0x152a00ac7190869) (w 0xc8a00bc5830276 0x1b2414340378f92 0xe616f8393039e 0x186243844b0aa1)))) (q (q (q (w 0x1922045c2e30fa5 0x44204ec2e10722 0xa4c36b40af801e 0x30e1ec8534817b) (w 0x9e2073c3d10a9d 0x3a6061853f0f5a 0x1f8c3e88069109d 0x151c2a4811b09c2)) (q (w 0x1afc14d853b0a6e 0x14fc05780e9031a 0xc426785690186 0x1512034c0c30a7e) (w 0x43e38280eb87ae 0x41408d8457083e 0x6342258535007e 0x1f4404a871f0326))) (q (q (w 0x14ec29b854709c2 0x1524061853f015e 0x202088c0e90536 0x112c29a803f021e) (w 0x13843f187d1012a 0x2c4088815f0a6e 0xa6c29d826b00d2 0x30c29f80af01d2)) (q (w 0xb7c11e84c680d3 0x1a42a080af0a8e 0xa3422581e48187 0x1f4c15982010d5e) (w 0x14dc2a38267061a 0x30c0348541015e 0x1a603485410e96 0x52057c2e909c1))))) (q (q (q (q (w 0xb0c15980f30e3a 0x18ec35d845f0326 0x14fa00ac3dd02be 0x1a629a806907b2) (w 0xc4411682270e61 0x30e16383f307be 0x152a057c0af0a9d 0x9f427040e98796)) (q (w 0x6e400c410f85ae 0x4461e685348033 0x19a2034c0690a96 0x47e06084e110d2) (w 0x1a520a2c2d309c1 0x3ec0c5414d82a2 0x15220c5c11b0766 0x12540a34199828a))) (q (q (w 0x152a0a3c19907b6 0x153c0a3819f878e 0xf5c29a41478332 0x6e60bf884a8333) (w 0x3ae0a380eb0a69 0x1b320a3c06d0a7d 0x8fc1d841d98496 0x79617b84e083bb)) (q (w 0xed41d880f3089d 0x149417c8245092e 0x89e07d850e841b 0x7a400d82630ab1) (w 0x91413a826f03de 0x8cc1c38507034a 0x151c0e0822708a6 0x1a429e83510a6e)))) (q (q (q (w 0x9141558434834b 0x151c10681a50762 0xe441a882810a6e 0x69417784e0834b) (w 0x152c18e80eb0d22 0x1f7a0d2c1990a8a 0x7b41d880f3005a 0x8ac11f883d068a)) (q (w 0xd440758547034a 0x6960cc85450722 0x103c21b80b30625 0x70421a854d041e) (w 0x12ec07984e105de 0x151c3c883b50762 0x150414c82d70a6e 0x13842b4850e8167))) (q (q (w 0xc5418980c1081e 0x1e4405984bb0476 0x15040d2829903ca 0xd4407582d70d22) (w 0x2ce0cc85450722 0x1382079c8330a89 0x20d2079c0f30306 0x42e1c883990216)) (q (w 0x9143288515093d 0x15141c883510a6e 0x61417b82ef01be 0x66407980b309c2) (w 0x2cc085831d01d6 0x6642a2835101e6 0x37e234818c8167 0xada059c0b30a91))))))) (q (q (q (q (q (q (w 0x138417b8739015a 0x12ec29b85470e3a 0xafc2a082d70852 0x1a429e82cd099e) (w 0x3ac15f8541052e 0x1a429e80b30a76 0xbbc17b8200815b 0x524199823309c2)) (q (w 0x151c1c883ef0e66 0xf741f980fb0a6e 0x3ac05685490ce6 0x1672056c1990a8a) (w 0x101422783b908e6 0x40c41a40f38e52 0x17e424f40fb8de6 0x6040c580f30216))) (q (q (w 0xbbc17b85490722 0x14dc2a380ad09c2 0x151414080eb063a 0x3a428980b30332) (w 0xb0423240ad81ce 0x1a429e84cf02e2 0x14f405681468167 0x153a074c19f00d2)) (q (w 0x2b429f80e900de 0xf44057406f81d6 0x6ba056c5470a6e 0xf241cb854b0eaa) (w 0x1d3c23c854508f6 0x150c1ba85370a8e 0xdaa057c54900de 0x1bc2a187550692)))) (q (q (q (w 0x65429240e98a92 0x10a443480af0cd2 0x1fe40aa82c9021e 0x14dc2a386990cfe) (w 0xa5c14080690a7a 0xdd407480ad0a82 0xf742a4806f0a86 0x2be2a683d10a9e)) (q (w 0xc54434823b0155 0x3ae08f82d70852 0x5ac1cb83e30249 0x102420380710c62) (w 0x13840c0850f01be 0xf9c07587110372 0x150414b80e9015e 0x15241e8854f015a))) (q (q (w 0x1bc2a185370a8e 0x2b605880690a7a 0x18c40b5812f100d 0x60428780df00e2) (w 0x1c4429b854709c2 0xd5c034853d0372 0x14ec058806f0a86 0x6b2038c3e7015a)) (q (w 0x19fc0aa849f0806 0x201a057c37507ba 0xefc19080d10042 0x1c2075c327065a) (w 0x15342b382610552 0x2b429d8357015e 0x1a429e806f0a86 0x642081c5470a6e))))) (q (q (q (q (w 0x43e402817f022a 0x43c24f87f701d5 0xf542a240eb86ae 0xf940bd8639021f) (w 0x14f429b854701d6 0x3ae037854300d2 0x10941db824b01c5 0x38e1ab83790236)) (q (w 0x38c075861500e1 0x15342b380b10206 0x2b429d8357015e 0x1a429e806f0a86) (w 0x4b2038c5470a6e 0x1c4073407f80fe 0xfb413a40718a92 0x150c12386a4815b))) (q (q (w 0xf242a2800f00de 0x1a429e806d0a96 0x1c62a480710a7e 0x1a429e86c5001d) (w 0x952057c071099e 0x105203ac07d00ea 0x133c034853d0166 0x8ac0b7407d80e2)) (q (w 0x8440d0850b0722 0x150c2a3831b028a 0x3a42a480af00de 0x43c059c1110a96) (w 0x38e057853f03c6 0x150c2a685690cbd 0x39e2a4807100de 0x3ae206805504ad)))) (q (q (q (w 0x38c2a7830501ce 0x14fc03e8541052e 0xc1407540e3815e 0x1fec05140e7852e) (w 0x15140ed8291011a 0x153c14b81e30166 0x14f4166854d01ce 0x38c03884cf00d2)) (q (w 0x2bc29f807d0a82 0x37c3f884088167 0x1c440dc84e10302 0x39c2a780b305ae) (w 0xae416682cb0a9a 0x14f429b854701c6 0x14fc03884cf00d2 0x1f42a08549015e))) (q (q (w 0x14ec2b3807480fb 0x1bc2a1853700fa 0x1c426780690a7a 0x5fc3e6406981d2) (w 0x1ccc3a783ef1036 0x1be1ee867f0722 0x8ba038c13b00d1 0x16602c839d05e2)) (q (w 0x1d61c888350c71 0x1f62e9813d0bc9 0x2be2b9806d0ae9 0x1a2059c13f00d1) (w 0xc02340df8282 0x93442440e38136 0x3a61b0806881cf 0x1a06ac0d500d1)))))) (q (q (q (q (q (w 0x52439440eb869e 0x43e375826c8207 0xce2088c17f0355 0xac0c6843b020a) (w 0x57405480a30326 0xa6c0dd411f80e6 0x132c03684c2824b 0xc4236412d898a)) (q (w 0x24276413b89ae 0x4fe018807c827b 0x5062ba803108f9 0x10c02f414587a2) (w 0x3dc272405f850a 0x3de2b9857d0ada 0x1d8a06ec0dd00d1 0x25417187c90896))) (q (q (w 0x52600784b2828f 0xc1a0b5c00f0505 0xd243c0416f860a 0x60e1b4838c82e3) (w 0x12920c2c3671029 0x65c105418b86ce 0x8e0cb80228323 0x1a2a0cac0c104b1)) (q (w 0x41c07d419786ae 0x6661ee845e81f7 0xeb202cc1cf00b1 0xd6410e419f86f6) (w 0x7e03c801e834b 0x1a203cc31b075d 0xd8c03441ab86ba 0x6be1af8068835b)))) (q (q (q (w 0x1a2091c12300d1 0x12c034404d809a 0x12602480688097 0x7d2034c0d900d1) (w 0xacc2c540d986d2 0xd34056880c8373 0x51a056c07b0352 0x13a0d4c225091a)) (q (w 0x1ba4176404f8de6 0xba427f41bb8502 0x76e1e18802839f 0x157413982170365) (w 0x110c209846f04c6 0xac0ed80f5087a 0x6ce05480a3003e 0x76e26e802d0fd1))) (q (q (w 0x1cc0ae8417023d 0x137c2ae841e823f 0x7d623880ba83cb 0x217a0eec39303b9) (w 0x108c23f8471047e 0x82e021803f06ca 0x167a106c1ab0669 0x17c145420f8002)) (q (w 0x10e202fc3dd042a 0xad4175805f08f6 0xd1c27f84e709ee 0x10d202fc4eb046a) (w 0xf7435b8763041e 0x83c1bd86ba841f 0x83e26083dd046a 0x4dc1d3802503dd))))) (q (q (q (q (w 0x10640af86bb00ee 0x1c4435b845306ca 0x99c1078867012e 0xf7402f86470982) (w 0x13fc27b84e709d6 0x17e32c8347056a 0x34a107c0310b65 0x202c09980218042)) (q (w 0x10fc2278159024e 0x89e0ad882c843b 0xce01780330149 0x19c03d87b50b89) (w 0x8be0ac8694845b 0x632098c6fd0261 0x2fe3c58623017e 0x155a11dc70506c9))) (q (q (w 0x101432086471076 0x91e1ee831b0c7a 0x9362f4834f0bdd 0x3de2bb80f70ae1) (w 0x93e24d841f0bb9 0x15d20a5c14b0b75 0x3da12ac573000e 0x1dbc12d40f787a6)) (q (w 0x95e33287050496 0x966242885b0401 0x96e06984410945 0x652130c0710ae5) (w 0x47c09d4195881a 0x11540f0812d032a 0xf6c1e882a30bb6 0x4b63b880f700da)))) (q (q (q (w 0x1144253875b0025 0xf04069843d088a 0x4cc09b82c901f2 0x1ec333869707d6) (w 0x57c39f81690ee2 0xe6c1da40ad815a 0x114420e823f022a 0x4dc07c80d3087a)) (q (w 0x132403d851d0d2e 0x1cfc3b88603032e 0x57c0b480ad02be 0x2b6158812d0492) (w 0x2b403683d10b69 0x3e60388584815b 0xac41e8807104a9 0x10c24d40ad815a))) (q (q (w 0x64c05480a30236 0x120c229412d831a 0x3bc03580770936 0x4b6096817902fa) (w 0x99435d875b0381 0x2fc0bc83bb077e 0x1c6a09dc1c90212 0xefc3f986bb0752)) (q (w 0x13b405f813b0776 0x6541bf40bf8ba2 0x130c05f83db0546 0x170c2c682b10cc2) (w 0x2fe2d985cd0b8e 0x53c0af86530ba1 0xf4407b8261017e 0x96c00940ad815a)))))))))) (q (q (q (q (w 0x2fe24586968027 0x1b2c12f82f301b1 0xd4c04a832f0f92 0x1d1a06cc7050392) (w 0x1ce422940f78482 0x1664049849d0fba 0x72c07a413b803e 0x9c413982bd004a)) (q (w 0x14743b8813a82fb 0x28c09dc07b031e 0x11a0cac07b0152 0x4dc051801d0126) (w 0xbc098401d8152 0x124c05380d30e42 0x1ac03b841f093a 0x10ac2208449003a))) (q (q (w 0x4140bc884f08ae 0x61434b401d8cc2 0x34c2934131845e 0x1c7c42781850882) (w 0x4c40540d381de 0x1dc06980e507c2 0x1174090872f0262 0x64c0c68105043a)) (q (w 0x13ba009c15f01de 0x1b42ed81e3032a 0xda056c3d1015a 0x34e3b087570426) (w 0x4660c68119109d 0x8bc09981fb01c9 0x2b6056887a8263 0xc6c03c81d30f41)))) (q (q (q (w 0x9540568070830b 0x1c4313419587a2 0xda056c0ad032a 0xf3c05640378fa6) (w 0x5f6437817c815b 0x202c11783750041 0x454222823302aa 0x57c0c9818701de)) (q (w 0x57c096818c8043 0x61e110836e825b 0x6a20cac2c30b59 0x11440c408b8116) (w 0x1240258010808b 0x107c19d83388093 0x2a4049808f0086 0x93a025c18f0146))) (q (w 0x10c0c780a3011e 0x28c0548093032f 0x30e0b280c28127 0x29c0ca806b0541) (w 0x143405181b901ee 0x32b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,6980034645),(4,123709488275657),(5,163),(6,468429893160804397),(7,8322211925),(8,9798992004),(9,38085775508340685484597301),(10,4686036002956273795125),(11,16643981364),(12,136904567333065),(14,11053866268715675926812448221697610077365575450655),(15,46732801024005),(16,37783101304552712722464821),(17,262470492258846274375459053589),(19,8560320691077555454101),(24,139102516093015),(25,4764893191),(26,3911029531088892821543),(27,3911173667720666996767),(28,4169432591650964299855),(29,279806489139381418888288976900),(34,277320634131324067962964557833),(36,9799082121),(37,32039227741689150276100116),(38,13490069641),(39,314473646348532921974772826128),(40,1139537164662710374),(41,563009333156831302),(42,1148557008301678808),(43,139649050722388),(44,572025879065714767),(47,7379269653164534194229),(48,20771479608898944900327322833949736978),(49,262470492037476332791379714052),(50,16711843924),(52,11745419399),(54,8120885333),(55,314474553079791146386464628802),(56,1499188),(58,4685981958661636341798),(60,66527366520839),(62,1144053407936053374),(63,55531041890309),(64,207993875794555023565875363844),(65,117108525670534),(66,117107988783156),(67,139096342003799),(68,117108525670452),(69,4612163453320042135583),(73,34156065442655960849178644),(76,468430992873848879),(78,4685981958111478079510),(85,4685981958661099618352),(86,17114497145),(87,117661972742265),(89,2039991),(90,9298226454232768348213),(91,16644759672),(93,802216581217963555740656402436),(94,123709488275477),(95,562982942327283732),(97,68725986836509),(98,32040223829836485148057604),(99,161631296610310),(100,1135033558257049705),(102,4612194981816908029997),(104,1315079681447600132),(105,477438191860375583),(106,15369281588),(107,67625804152854),(108,311997464038493762913328185375),(109,1463717712080592900),(110,1044931881714614408),(111,2039860),(113,5639163528150468646624258305368070),(114,38085074311363110877102110),(115,508966138500685841),(116,16712016101),(117,544997684231725141),(118,16711991398),(119,8389042221),(121,172881721430971722680908198335741566500908),(122,10773348928149528936452),(123,62128917176351),(124,16912449588),(125,572014334193311791),(126,5111697122839862160943494338519126),(127,1416267480067650652310865052586768851905495086),(128,2150173130585465956269840052797468),(129,69826370838587),(132,468430990793498671),(133,4685981958661636489263),(134,138552827437180),(135,138550680191120),(136,69827176570927),(137,468425493705203782),(139,136904298897604),(140,1783483730581774353),(142,4685981958111545188425),(143,58278545891357),(145,11879702673),(146,1013427027636887685),(149,2150158273189152981948456065581074),(150,37783101304539517173538847),(152,171523084265780065543467763241622018703380),(154,3557064723),(156,103365100077108),(157,32039670490568516062863369),(158,1013428127147917342),(159,9372085517806377836631),(160,139102583701625),(161,8276203600957061104902096953032733),(162,140204712575097),(163,262472607989711064418839183391),(164,68177841807427),(165,109958344278113),(166,3959857172),(169,1819512527667970077),(170,8389492795),(176,1819524076030214204),(177,68725852823612),(180,46733271146501),(181,68177841971287),(182,14228062292),(183,1148541615004549206),(184,508963389520404559),(185,1153060604506030237),(186,29140346839060),(187,69825968529475),(190,2129893194443746015415063728660500),(193,38085258954455229361668140),(194,6612793476107387791844601454248008),(195,138554371514557),(196,2039915),(197,277331515718263861816842534956),(199,3557138452),(200,262470492258846274375459053572),(202,2535581006945450515872566634340374),(203,2292174750566298675416854131974150),(204,69827377463343),(207,802222928558244474498472001585),(208,57181517684783),(210,4612231009512804917256),(213,15638257893),(214,15638241481),(215,15638257865),(216,11953981098307493601284),(217,3689731660297085034516),(218,11953940565911115702276),(219,1013427027905683604),(221,139096341921879),(222,1031444175731146949),(223,1139480532833984596),(224,309519165997544756919495245870),(231,9297731038479125323842),(232,118761550700575),(233,12027664488512367419398),(234,12027736546106405347334),(235,807168341448901064183173947460),(236,4464621033075992436809),(237,36573806527532011868184583),(238,4169450606599632183369),(242,14942277077604128309252),(248,8456593494),(249,31435871780660139847598089),(250,1010190507817907441923709272068),(251,70125999545369695016329352),(252,468430992873914404),(256,15053020595190753755202),(257,68725986926665),(258,25994598643619853163020308),(259,436896997912944662),(260,983126),(261,1260136400722547094424145385844327162080018441),(262,129757876101284),(263,9334953287748799856712),(264,4686017992406457950253),(266,4686036001855420047430),(268,109963377582185),(271,9445872501804441993376),(273,125908511531209),(274,4612163453320042184735),(275,62126568153133),(276,2150175605558739445823429243478038),(278,69219268282666969377185813),(279,68723436593172),(280,53332622827593),(281,1842030525603495980),(282,572019280922140745),(283,1153045214162182304),(284,1144031967324389497),(285,14647178713120658440201),(286,53332153065545),(289,9371972910222634967110),(291,172884213733463819398723349341585698930732),(292,8389484597),(294,1035951067718557792),(296,876630),(297,123709689569481),(299,20771479608899247353156666175110299714),(300,2535581006945192283979031268245535),(308,13503584177088541343790),(317,1031448024021803156),(324,14647043593584146268164),(325,37783433377475084505653256),(330,544992186539229222),(335,2271892345193887405184151401414660),(338,69827377405983),(342,139104932864188),(354,53331481927709),(361,572019281996005407),(362,20605184110272661353157096541172285468),(365,122408425186410819356295234),(372,572015433302425631),(374,1139537163924217958),(378,38387859393793699971702821),(381,544994385696727110),(382,2555846082063747991168796903096350),(384,16710942750),(389,126450683011092),(395,9445872495206566822089),(399,37782953708079925550268453),(405,468430991934496847),(407,51682885550111),(413,1819512527668027438),(434,1787969188669833225),(438,16711860310),(443,140754468184116),(448,4612154448320548937801),(449,16644776003),(452,140754468774093),(455,4612194982366798454852),(464,572013783363952671),(465,572019281996062758),(469,54981420294173),(500,4612172464368527114300),(510,4685981958661636407358),(524,1787965337157812228),(525,8449622215536330580174),(526,1751958533056086060),(527,1823994134176776196),(528,3318039),(534,3318025),(535,4685981958661636603974),(536,468430992672219143),(537,25994340227052891329839108),(538,262470492037476332793191841836),(540,14905541237437054664757),(541,3557138461),(544,3252517),(548,3252519),(549,180229),(550,563012082338471996),(551,1769972931565568044),(553,1783483730447679532),(554,138552828133500),(555,1819512527466643500),(557,1010196854899879905402200621122),(560,69825498669085),(561,68725651234869),(563,1013428127953821748),(565,2150183033198864486649485104529412),(567,3318085),(570,3252551),(571,3318087),(573,14942340130748496445506),(575,14610298737421724516418),(576,3318109),(580,8302034751047790207121),(584,12839492374438441771036),(589,32038969473756370651242500),(592,1139533859148005463),(596,572025875709927444),(597,20605184110272963916698432820180697116),(598,1139533865389334624),(600,1751958533391613983),(602,100062068400201),(604,12214853692),(618,262470492037476332792856092678),(625,51133398310982),(628,123709353992393),(636,2211045119104011747347490360803356),(642,139102583947294),(644,3557163037),(647,8523317279),(648,69822545387549),(651,122407650373614628820762655),(652,4612231016111485501508),(653,7583809553),(654,5704736821),(655,125356540371049),(656,30225580730828577084637190),(657,1026930678418055273),(658,2150173131189928875084353894891550),(660,14362787863),(661,563007134804353069),(662,37782916828106975730901013),(663,314470926044037348120746016821),(664,21441953300487),(665,118761551274131),(668,68725651185684),(681,4612194982366663901220),(682,382843355748802580),(685,123153825923132),(687,16711942240),(688,127007955943496),(690,534854477731978015660810477628),(693,21103989431939094691250178431488901150),(695,262463237744553761984366157830),(703,119989097659022580941733892),(711,14429896806),(713,68725987065947),(715,1761382),(718,807170154911494033511581073480),(722,3984965149811403816965),(724,7268580177124371767356),(758,262474421489161483201370275844),(762,7516905492),(768,508967238012370989),(778,468426593351049284),(787,126456051998825),(788,5704687638),(793,53332152991775),(794,46733271195701),(797,69827377725500),(798,314470321470415540720478142508),(800,495453140528439366),(805,572019281996005438),(806,118761551667401),(808,69827377872958),(813,29140413816852),(814,16711745608),(816,7583793169),(817,1044961021927170212),(818,62128917299273),(820,8523218975),(824,1819524076030214197),(825,69827377856604),(826,125356540403821),(828,62128917282889),(829,8389115957),(830,8389042224),(834,563009331076177940),(835,68725986992181),(836,544997683828957251),(838,68725651431484),(843,68726724927508),(848,12214525975),(849,69825498636368),(854,109957001838615),(857,16913473660),(859,563017031214342189),(861,68727664902197),(863,8389001245),(864,69827377684511),(869,4058752127208035762198),(871,508963937397030929),(873,495453140528439334),(874,572025879736918076),(875,14497259541),(876,4685981958111746515017),(878,563017031214735420),(879,463922444504735766),(880,1035944471051493460),(882,4058752127208035786790),(884,1892439),(885,138550680191037),(887,118211795820692),(896,5839044627),(898,56630687899667),(900,468430992672825423),(906,468430992873545735),(910,8523849787),(911,8389091359),(915,3221610527),(917,8523218991),(921,572025879736934462),(930,114912387866691),(934,4685981958111276752969),(937,4612194982366663966773),(941,508963389319012425),(947,125909182619849),(948,123709488275604),(950,68725987041367),(951,563012082338472009),(952,5704802357),(954,3557007382),(955,14227628085),(956,69825498636355),(959,262470492369526738817313333252),(961,8707908163812835532964),(962,136904298897556),(965,463918595878494230),(967,468422194901835797),(969,900789752046608451),(970,900776556631875651),(974,6308945987),(976,10847153946333888954374),(977,37783433377475084505653318),(980,51682885648415),(981,563000534513369133),(984,563012082741321764),(985,8389115933),(989,572025879535558743),(991,123709488275652),(994,69826371084375),(995,69826371051551),(996,6107619359),(999,170158797597617918186886011465999340421166),(1000,5838725128),(1005,4169459613796068098093),(1006,21763099804354644795244548),(1007,3910970977696532979718),(1009,5838725140),(1010,119687567288493311217205314),(1014,3837386691973973352455),(1017,68723637919792),(1022,69827377856572),(1029,68723436593188),(1033,572013783632502857),(1037,8523726907),(1038,1013427027637207188),(1042,1842020080779714564),(1043,68726724976693),(1047,1819524075560099884),(1055,9298226469626132537492),(1056,123616465476733269268643844),(1059,55528894341140),(1062,125351037165588),(1067,100061397295157),(1068,495453140528324615),(1072,68726725247029),(1075,69825095983126),(1082,123709488275589),(1086,62128917159965),(1089,1842008535035191302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715732,get4 s2715732 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715732 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x13c20d4c1010f9d 0xb5418841b9825a 0x3840c588268397 0x126c02280a681c3) (w 0x12c077807700d6 0x57c33e818d020a 0x62e17484fa808b 0x16e20c805b01e9)) (q (w 0x16020f0c4310135 0xf2c05b41fb8166 0x84e05984d0816f 0x19ec173817904b1) (w 0x2cc2c3421d8cca 0x14602885e88443 0x882120c15f0ab5 0x73426a424f878e))) (q (q (w 0x940da4255838e 0xfc44180a2836b 0xbfc181841a84b3 0x2e005817284b7) (w 0x3b20b9c81b0069 0x1340fb40ed8792 0x1f1c27e404d8346 0x1ba4302861f0722)) (q (w 0x7de30b80b70bc2 0xe3c01185a50321 0x1ac030402386ea 0x96410040618146) (w 0x7243b6820703da 0xd9444180a88323 0xb7c3f28201040f 0xf4c2c142598eda)))) (q (q (q (w 0x13e41f841f783ee 0x102212fc3dd0c76 0x107c229882f073e 0xf601e80410832) (w 0xc5a130c0b303ed 0x10640a142638c9a 0x21f404b8091104a 0x84e10981f68287)) (q (w 0x98405b85290ee9 0x99e05b857484c3 0x1a8a109c2610425 0x48c06e42618496) (w 0x27206ec0e90016 0xf1c05982210d42 0x2cc05b836d0aee 0x2760fb80ed03ee))) (q (q (w 0x7ea074c4ab0619 0x87a04ec1f7013a 0x372091c3f90172 0x45c12e83310092) (w 0xfdc11b83190712 0xab400580b900d2 0x14cc20782630246 0x84c3c28083053a)) (q (w 0x19404e81f70d66 0x2dc0fb836d001e 0x41c29581828017 0x2dc2774049876e) (w 0x19416e821c80cb 0x16d43b785db0b22 0x13ba032c00b016e 0x1dbc0328593043a))))) (q (q (q (q (w 0x2c2c885db0b6a 0xc040fb4065816e 0x962034c06505c6 0x139c0c88091012e) (w 0xd44125876f0492 0xb8c27582e30016 0x13d2034c06500d2 0x17fc2dc8229012a)) (q (w 0x1940fb83c90b36 0x57c0348593089a 0x1ab403040838016 0x20c3ca86650b76) (w 0x196005806500d2 0x11342bc83490045 0x8e16f82d902be 0xe403080cf0efd))) (q (q (w 0x164c2bc83490f62 0x11342bd82490046 0x2cc00c856d04ce 0x7dc1e4806503c6) (w 0x157c005815f04d6 0x8e0fb81fb03ee 0x1860bf817b0069 0x1d3417882eb04bd)) (q (w 0xc2405887930312 0x57c10480ed049e 0x7dc011821304d6 0x8e0fb865d0016) (w 0x1ccc1d180cd00c1 0x15f42bc85870486 0x2cc00c83c70af6 0x8c0fb800b0792)))) (q (q (q (w 0x2e0b681f703f6 0x7dc00580b310ad 0x3c43ed400b8412 0x11dc10b81d68033) (w 0x1994338852f05ca 0x1a24125867904c2 0x168c0c540238016 0x8e0f1814b0046)) (q (w 0xd6c2d1860b0315 0x161a011c00b0046 0x8e011860907ae 0x1860e6803f03d9) (w 0x19940ec821b0a5d 0x13ec00583910cf2 0x78c0a5817705d2 0x1792032c00b06a6))) (q (q (w 0x2c31083d9027e 0x554238819e80d3 0x414072888304aa 0x4b433e844d040a) (w 0x3bc343867b0042 0x1994154806902be 0x161c12580610cf2 0x52c032861b0b5e)) (q (w 0x2c0f1802306a6 0x1ac14484528047 0x89c0a8811500ee 0x60428786690126) (w 0x16542f584f100cb 0x8e01185ef0be6 0x1a62c281450015 0x1dd405480430285)))))) (q (q (q (q (q (w 0x20e005868900e6 0x1a601183d300d1 0x1a241e8812d09dd 0x2c1ad81e30296) (w 0x52c34480230042 0x2c034835b03c6 0x8f40a384fa80d3 0x177c30585a30406)) (q (w 0x6ec30c802307a2 0x8c1e880690bbe 0xbb430340698016 0x24e1e885748123) (w 0xe404181130395 0x92c34483530392 0x24a01cc00b0cf2 0x9ac01c808387a6))) (q (q (w 0x78c0a58023015a 0xe6005806906a6 0xe42ef80310c31 0x2c01183d1015a) (w 0x804103847e8073 0x80c0ca80f7011e 0x1482047c6790566 0x180432083c107da)) (q (w 0x71c1c9875b03ba 0x19e4159808f05fa 0x78c0a582030cca 0x2c1a9824b00c2) (w 0x95a030c5df0b22 0x72400583530d12 0x1840e4863309f6 0x8c1e883ff0072)))) (q (q (q (w 0x1a41a981e30296 0x17ac0dc40398016 0xf4425685f10b2a 0xe4011800b0bde) (w 0x174c03284ec8047 0x1861ec856c8073 0x1644034c06509dd 0x23e12885970bca)) (q (w 0x31c09486d300b5 0x114c220844906ca 0x81401f80430206 0x2c1ad80a90146) (w 0x24e05e805b8722 0x24c00c80bd0409 0x24e1c8800b06b6 0x8fc122856b0c95))) (q (q (w 0xd6c085817f0222 0x81400c805a813b 0x274049803900f6 0xe44005835b0612) (w 0x5d417a81368073 0x19401c405b8016 0xd6c0bb802300d2 0x4da01cc08f0016)) (q (w 0xd02032c635018a 0x13b201ac33f006a 0x1ec27640698ed2 0x6600c805a811f) (w 0x19c03d87690ba5 0x140401f819680b7 0x179402d85af0152 0x6201cc0230072))))) (q (q (q (q (w 0x94401c40198722 0xea401a40398106 0xf0409887f3022a 0x6ec02f862080b7) (w 0x20e0f1800b0072 0xa0411c80310c41 0x44408187de8127 0x21641e083b90266)) (q (w 0xe4408e80190dca 0xd6c0b580830126 0x140200cc00b0072 0x7ba041c00b00be) (w 0x7fc3e28365074e 0x120422981b505a2 0x1c21c819908de 0x2c124815f06b6))) (q (q (w 0x2ce1bd837506fa 0x182405bc20d0bf9 0x4a406583ab0166 0x4cc09b837306ea) (w 0xc240af86970a72 0x78c04140b3845e 0x2e61df81f28107 0x2542d7878b014a)) (q (w 0x6405980830742 0x2c1ad80390046 0xe402f80928033 0x7d2041c1e30016) (w 0x15fc0f54093813e 0xa2c059c46b08fe 0x2f6005835b000e 0x17e00581e300bd)))) (q (q (q (w 0x4040e2823f03d9 0x3161ad8007034a 0xb440628365091d 0x1b740d3886107be) (w 0xd6c003875306ea 0x2dc062c15f0016 0x198426680c1016a 0x15c30484db02be)) (q (w 0x8c184805f0c26 0x1ac0398067000e 0x643c7808307ce 0x15e005835b0072) (w 0x204c10a820b0179 0x1c1ee82350db2 0x2c0e482fb06b6 0xefc0f980bc80bf))) (q (q (w 0xcbc3c580d705e6 0x72417d835b012a 0x17c28087c90016 0x14b4029810080bf) (w 0xc6c1ba81710702 0x72417d835b000e 0x36c05d40538016 0x15c029805e816b)) (q (w 0x1cc03580830f1e 0x8c184801900ee 0x66005835b0072 0x2c14083cf0121) (w 0x1e2a02bc0190072 0x25402fc7d10172 0x524056803109fe 0x641ad80570016))))))) (q (q (q (q (q (q (w 0x15e202bc00b0072 0xc2a041c57b041a 0x2de00c8039079e 0xf3c124812d09e9) (w 0x641ad80b70f1e 0x6602b800b0072 0xbec25f812d096d 0x2c1ad81c90d9e)) (q (w 0xf043ad8100816f 0x14e4099837b09c6 0xbec1ad80070d2e 0x2e60af800b0392) (w 0x1a341c987a30201 0x1e2c36580d702c6 0xbec1ad80070dbe 0x2d205dc00b0392))) (q (q (w 0xdd41d5409f813e 0x24a05ac0730d0a 0x31405c888300ee 0x2d426980bb012e) (w 0x1c141ad800702be 0x24e00581c905f6 0xe543d181590351 0x2ec1e182650726)) (q (w 0x1c3c586cb01ae 0x2c0e482fb06b6 0x2c418480b8816b 0x1dc029809e8173) (w 0x1c18480b50172 0x2c40e4800b06b6 0x1e7416b848880a7 0x24c02983830e8a)))) (q (q (q (w 0xc240f183db016e 0x15c00580390046 0x1da42e640198032 0x180a01cc06700f6) (w 0x13ea029c01907aa 0x186430585a3008a 0x6402985df010e 0x3ec02540458016)) (q (w 0xd4c01c84fb0cd2 0x8c2ef83d10c36 0x2c2d1860b008a 0x42432840398032) (w 0x854254863d086a 0x7241a980591026 0x91a025c00b045e 0x2cc1e184630f56))) (q (q (w 0x1cc11d88410202 0x12c23f820100ee 0xd4c02c8813042a 0x12e00587050392) (w 0x186402580d909f5 0xc2401c808700da 0x6430585a30046 0xd200cc00b008a)) (q (w 0xe441de83c10222 0x15b417484e48047 0x15d41e885868073 0x12e2d581ce808b) (w 0x14e2c882e909dd 0x15e30483d10bb1 0x16631083d10bc5 0x17aa049c12b063d))))) (q (q (q (q (w 0x17ca04fc3690f76 0x382058c5d507a2 0x209c23182b30126 0x1caa049c1271016) (w 0xf442d740b381f6 0x12842f840b58b22 0x2e60a08584816f 0x11ea05dc167017d)) (q (w 0xb1423082db0462 0x15ec1ea8574817b 0x181c02884d8817f 0x49c0ab813280a3) (w 0x28c01580a8818b 0x18e0318524818f 0x28c05480c701c5 0x13d41ea84ee819b))) (q (q (w 0xf5c05f40cf85d2 0x146067811f00a2 0x10b4072851b0199 0x175a05fc4570842) (w 0x112067c5fd07a2 0x36e02b80d987ae 0xf4430d405180a2 0x242e640dd8bbe)) (q (w 0x94402840e18b7a 0x166c1ea859080a3 0x4d402e817c81c7 0xac00f84330252) (w 0x13b403d86290152 0xae0718050803f 0x1f2417180f701d1 0x47c007861909fe)))) (q (q (q (w 0x146005816b0292 0x2dc14d81d109fd 0x2442b0845500a2 0x6401582810376) (w 0x5ac128402b8016 0xc6c384818480a3 0x10409480f500bb 0x110422480cd0136)) (q (w 0x114c216842108ee 0x28c05480c708ae 0x246005814d031e 0x24403386ef09d5) (w 0xba400c82810166 0x88c1ec8578816f 0xba405b834b09d6 0x14403080190016))) (q (q (w 0x242030c00b0056 0xba414080b3011e 0x2c02880610eee 0xba400f80190056) (w 0x14414080610eee 0x11200fc00b0032 0x7e140801f07b2 0x14e005803100a5)) (q (w 0x14c3bb82e90a09 0x14e0058051003e 0x1792030c16b0bb5 0x2e4005803107a6) (w 0x2b403e408f8016 0x7c029808f00fb 0x76c14a401f8016 0x14e005807b0066)))))) (q (q (q (q (q (w 0x100401e81e10141 0x20bc02780350842 0xf04094802301f6 0x314284818d077a) (w 0x57421d865b0a22 0x482011c25100e6 0x1040c0866900ea 0xc05180a90136)) (q (w 0xe740e940038002 0xa01ec0350f42 0x115c21080010fbe 0x9440a6844f08ba) (w 0x10c429883428003 0xf04094841f0066 0x107421e800101ea 0x63c0a6825108ae))) (q (q (w 0x115c23b803c8003 0x2001c44f088e 0x8b42f3403d8502 0x56c07940418b6e) (w 0x173437082d305ee 0x1da427681810a1e 0xcf401e80670082 0xa5201ec28104a2)) (q (w 0x1c5401980a5005a 0x9440a688470006 0xb618d800b0502 0x11bc0fc81b10651) (w 0xce18d833b025e 0x143c278806700d1 0xf401680770066 0xac00f828104a2)))) (q (q (q (w 0x11d424c402d8032 0xcfc115859d05f2 0x102433483b907c6 0xe7c07d817f080a) (w 0xe4238002807b 0x1474000831b00a6 0xf4016807b0003 0x6400f828104a2)) (q (w 0x534001402d8056 0x1d9c2eb86d70636 0x14cc09280110052 0x8c2e184d70536) (w 0x2c25680610b6a 0xe059800b037e 0x603d803d0001 0xb4030800300da))) (q (q (w 0x64015801f0016 0xcf4070824c8007 0xc1a78019003e 0x6ca011c02b0016) (w 0x64011802980f6 0xac00580030696 0x8c04385de8047 0xac0058003069e)) (q (w 0x1644004858c8007 0x5242c487710b2a 0x83c2da40238016 0x7c0118002805b) (w 0x242e940038032 0xf61e885c10be6 0x94c18984e902dd 0xa6c2f28055081a))))) (q (q (q (q (w 0x1f4256802d0062 0x9a2016c00b007a 0x2fc24084af0922 0x115c119803503ca) (w 0x1fc02981a10276 0x2a40c7834b0636 0x8c08f80290146 0x2c0a6800f03e2)) (q (w 0x7c001802d00f6 0x12a001c02b0032 0x13fa00fc0030c22 0x432011c611006e) (w 0x17442f885bf0012 0xb6001801f0032 0x16ac000834b0051 0xb4005800f0c22))) (q (q (w 0xc00c802b003e 0x13fc17180228003 0xac001800100b2 0x106408c87dc803f) (w 0x17ec03c81a10066 0x1f8c225806b0ece 0x17c427f80950fa2 0x16ac00c85bf003e)) (q (w 0x2b4064800f0c22 0x402c833d0c42 0x6005802b0006 0x92400a877901c5) (w 0xf442e040038002 0xc06d400f8b6a 0x7e05685d28007 0x894273802109f5)))) (q (q (q (w 0x400c80030492 0x8e0d687828007 0x92415284e70029 0xdd438480928053) (w 0x8c067834b0636 0x1ac16180cb06e6 0x8bc231880b104e 0xae005801f016a)) (q (w 0x76005834f0039 0x74009834b00b9 0x115c2278477088e 0x2d4007802b01ca) (w 0x64c07781050052 0x57c343867b0492 0x2c00180010032 0x1de404f8014803b))) (q (q (w 0xb0c22d40158612 0xb7c195830e8053 0xefc3f680a68057 0x17b44418841104a) (w 0x1dc16182b30052 0x4a014c02b00d6 0x92401080290696 0x6741e240138016)) (q (w 0x118c1f080130336 0x4140728127045e 0x9240c980ef044a 0x7400a815f0cf6) (w 0xe00080190006 0x1aea009c13d09dd 0xa3406b82f30382 0x109c0238005005e)))))))) (q (q (q (q (q (q (w 0x3bc0c681150962 0x2543e4801b0cfa 0x9243e8871f0fc6 0x752002c15f0cc2) (w 0x9944338287012e 0x19200ac1fd05d6 0x54168807b02d2 0xeac1bd84770902)) (q (w 0x1b543fe84390d6e 0x57c1ee81990c76 0xd543a940158492 0x9ec13f84f30346) (w 0x213200dc29b0016 0xdcc1ba80cb0046 0x6c0338697026e 0x2c036801f02be))) (q (q (w 0x54278800509d6 0x5dc0374015800a 0x6e005834f0492 0x19c2b2827b09e5) (w 0x16c099401d8536 0x57c34b814d0176 0x86005834f0492 0x84278801d09d5)) (q (w 0xd3c075801b003e 0x140af800b002a 0x3bc2d1829e800b 0x1dc124815f0e3e) (w 0x142fa84fb00d6 0x1600c80010006 0xa94009c01309d5 0x140008019002b)))) (q (q (q (w 0x16a4067401b80f6 0x6dc13d827f01fa 0x3c01e801f0536 0xf9c00580190036) (w 0x14000815f0006 0x4a00dc07b00ce 0xa9406e40138032 0x14000801b0026)) (q (w 0x904058401380f6 0x1400180010026 0xc940cc80648027 0x94434b8555026e) (w 0x540af81690176 0x40098019000a 0x40af80030ab6 0xea41e08034802b))) (q (q (w 0x4540bc86970266 0xd3c0c9818d0176 0x13bc2ef80d900ae 0x2c0f8815f0012) (w 0x5a424d818c8013 0x14040af80a30176 0x2c400480ad0ba6 0x540f880b5001e)) (q (w 0x6400180050026 0x3e4000c0010016 0x1603880b88007 0x582004c00100e1) (w 0x134408a80bd02a6 0x104418783770156 0x16042b683090496 0xa9c031400b8002))))) (q (q (q (q (w 0x7a40de8615048a 0x10c0e181df085e 0x23405482910b2e 0x96c0d180a30022) (w 0xa4c3df8067010a 0x2c2bb876910ea 0x1142b683d107b6 0x86400085810062)) (q (w 0x88c02880090ae2 0xe00080050006 0x160c002c00101bd 0xe00180090017) (w 0x6ac1068187066d 0x406a800307ce 0xc1f3820d107e 0x3e000808901aa))) (q (q (w 0x461bd82cf0ce5 0x4e000808904f5 0x562bb857d0071 0x6b43314019808a) (w 0x15c200dc00101aa 0x15dc00c801b096a 0xf9c37584b88033 0xc00c857508ce)) (q (w 0x17a00dc001008a 0xa042b684e50a52 0x30407384bc803b 0x15ec041800f06e6) (w 0x4c2b88581003a 0x3e00080d5063a 0x1c7431d82bb01fd 0xf9c35f86eb022a)))) (q (q (q (w 0x1344008857d0ada 0xc1358581046a 0xb3c28b87a88023 0xfd422b80e50776) (w 0x20c1b9815507e2 0x1ecc08d8115003a 0x15b41f386bf0dd6 0x442c084d10afa)) (q (w 0x354184831d001e 0x43b385710006 0x6400d87670432 0x1f8c38f856e8007) (w 0x5c0048002801f 0x4e2001c0050002 0x404440118002 0x5e00080d08027))) (q (q (w 0x35200cc0010101 0x2bc00540018002 0x7e00f85ce8037 0xbdc08d811501e5) (w 0xe4416986690302 0x15ec313802189ca 0x15f42c081e307aa 0x142c18281008a)) (q (w 0xff40b980748047 0x9c00840298722 0x53c014857b0356 0x604287811b022a) (w 0x864000857d0cd2 0x8c27280030b02 0xa040028583008a 0x600480030036)))))) (q (q (q (q (w 0x160a001c0090029 0x242c040118172 0x139436080b8802b 0x42bc401b8502) (w 0x541aa80208047 0x1c9a010c58f03c6 0x206c01a809d022a 0x9441c8831b0422)) (q (w 0x54001830906aa 0x94401085710b2e 0x242c1856d0046 0xe0048575000a) (w 0x9420e843d002d 0x2400d8002802b 0x114001c0090016 0x2c14080108017))) (q (q (w 0x15f406984e4802f 0x15c40d1881c8037 0x4c2c0801d0a32 0x6c2bb834b0636) (w 0x3400784e48037 0x1bac35f809900f2 0x7c2be801b09a2 0xc6c2b6834b000e)) (q (w 0x2c011801707ce 0x1e00485830006 0x9e2006c0030b0d 0x1392007c29b0026) (w 0x15b400785770116 0xfa2007c57d015a 0x19d428f810f009a 0x1bac06185770536)))) (q (q (q (w 0x440d7800f09a2 0x15b400385790af6 0x2b4005803107a2 0xec2007c001001a) (w 0x1c0417981e70092 0x112c01f80190076 0x1a8427287e30fa2 0x15b42c0867502aa)) (q (w 0x15f4056800b04d6 0xf4400880070af2 0x3c2b88523001a 0xfa2001c0010006) (w 0x19d42a98155002a 0x1ecc29581050b02 0x148c00186bf02ca 0x3c2be85790022))) (w 0x160c000800d07a2 0x50012 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h20 h27 h28 h32 h44 h58 h59 h64 h79 h92 h110 h120 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2715732 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u37 (R Z1888 u5 5) 37),Z3231,Z4149⟩,⟨Z484,Z2170,Z3666,Z484⟩,⟨(R u85 Z1112 85),Z2411,(R Z3980 u79 79),(R u85 Z1112 85)⟩,⟨(R u32 Z1563 32),Z2770,(R (R Z4061 u27 27) u120 120),(R u32 Z1563 32)⟩⟩,⟨⟨(R u1 Z43 1),(R u101 Z1937 101),Z3326,Z4167⟩,⟨(R (R (R (R u12 Z586 12) u16 16) u28 28) u140 140),Z2266,Z3810,(R (R (R (R u12 Z586 12) u16 16) u28 28) u140 140)⟩,⟨(R Z1205 u20 20),Z2551,Z4004,(R Z1205 u20 20)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z2830,Z4093,(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨(R u12 Z152 12),Z2019,Z3491,(R u12 Z152 12)⟩,⟨Z818,Z2342,Z3905,Z818⟩,⟨(R u92 Z1435 92),(R (R Z2616 u59 59) u179 179),(R Z4025 u20 20),(R u92 Z1435 92)⟩,⟨Z1760,(R u57 Z2927 57),Z4113,Z1760⟩⟩,⟨⟨(R u65 Z434 65),(R u57 Z2070 57),Z3602,(R u65 Z434 65)⟩,⟨(R u21 Z1046 21),Z2388,(R (R Z3963 u20 20) u79 79),(R u21 Z1046 21)⟩,⟨(R u32 Z1514 32),Z2688,Z4043,(R u32 Z1514 32)⟩,⟨Z1814,(R u57 Z3112 57),Z4130,Z1814⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u101 Z1895 101),(R (R (R Z3236 u59 59) u64 64) u191 191),Z4153⟩,⟨Z504,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3703,Z504⟩,⟨(R u21 Z1140 21),Z2435,Z3984,(R u21 Z1140 21)⟩,⟨(R u32 Z1608 32),Z2796,Z4079,(R u32 Z1608 32)⟩⟩,⟨⟨Z88,(R u37 Z1961 37),Z3352,Z88⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R u37 Z2278 37),Z3820,(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u57 Z1245 57),(R (R Z2563 u58 58) u178 178),Z4012,(R u57 Z1245 57)⟩,⟨Z1726,Z2863,Z4098,Z1726⟩⟩,⟨⟨Z173,Z2026,Z3501,Z173⟩,⟨(R u21 (R u1 Z847 1) 21),Z2346,(R Z3914 u120 120),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1449 21),Z2648,(R (R Z4030 u20 20) u120 120),(R u21 Z1449 21)⟩,⟨Z1773,(R u123 (R u121 Z3027 121) 123),Z4118,Z1773⟩⟩,⟨⟨(R u12 Z460 12),Z2086,Z3613,(R u12 Z460 12)⟩,⟨(R u85 Z1062 85),Z2392,(R Z3968 u79 79),(R u85 Z1062 85)⟩,⟨Z1520,(R u37 (R u21 Z2716 21) 37),Z4048,Z1520⟩,⟨(R (R Z1839 u44 44) u164 164),Z3166,Z4134,(R (R Z1839 u44 44) u164 164)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u37 Z1906 37),(R (R Z3315 u96 96) u120 120),Z4158⟩,⟨(R u12 Z516 12),(R Z2218 u105 105),Z3746,(R u12 Z516 12)⟩,⟨Z1182,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3992,Z1182⟩,⟨(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),Z2811,Z4083,(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨(R u1 Z102 1),(R u37 Z1972 37),Z3417,(R u1 Z102 1)⟩,⟨Z671,Z2330,Z3854,Z671⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2586,Z4016,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨Z1734,(R (R Z2880 u64 64) u184 184),Z4102,Z1734⟩⟩,⟨⟨Z288,Z2033,Z3519,Z288⟩,⟨(R Z904 u20 20),Z2351,(R Z3945 u27 27),(R Z904 u20 20)⟩,⟨(R u32 Z1501 32),Z2653,(R Z4034 u27 27),(R u32 Z1501 32)⟩,⟨Z1785,(R u123 (R u121 Z3037 121) 123),Z4122,Z1785⟩⟩,⟨⟨(R u12 Z470 12),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3641,(R u12 Z470 12)⟩,⟨(R u21 Z1078 21),Z2399,(R Z3972 u79 79),(R u21 Z1078 21)⟩,⟨Z1545,(R u101 (R u85 Z2742 85) 101),(R Z4053 u27 27),Z1545⟩,⟨Z1865,(R (R (R Z3180 u58 58) u64 64) u190 190),Z4139,Z1865⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u37 Z1911 37),Z3321,(R Z4163 u120 120)⟩,⟨Z530,Z2255,Z3753,Z530⟩,⟨(R u32 Z1196 32),(R Z2487 u110 110),Z3997,(R u32 Z1196 32)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z2815,Z4088,(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u65 Z125 65),Z2009,Z3445,(R u65 Z125 65)⟩,⟨Z709,Z2336,Z3899,Z709⟩,⟨(R (R Z1339 u89 89) u122 122),(R (R Z2592 u113 113) u122 122),(R Z4021 u20 20),(R (R Z1339 u89 89) u122 122)⟩,⟨Z1752,(R u57 Z2923 57),Z4107,Z1752⟩⟩,⟨⟨Z405,Z2052,Z3525,Z405⟩,⟨Z968,Z2383,Z3954,Z968⟩,⟨Z1507,Z2661,Z4039,Z1507⟩,⟨Z1796,(R u123 (R u121 Z3041 121) 123),Z4126,Z1796⟩⟩,⟨⟨(R u12 Z474 12),(R (R (R Z2166 u105 105) u110 110) u122 122),Z3651,(R u12 Z474 12)⟩,⟨(R u21 Z1083 21),Z2404,(R Z3976 u79 79),(R u21 Z1083 21)⟩,⟨(R u32 Z1556 32),Z2766,(R Z4057 u27 27),(R u32 Z1556 32)⟩,⟨(R u37 Z1873 37),(R (R (R Z3207 u110 110) u122 122) u125 125),(R Z4144 u120 120),(R u37 Z1873 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u101 Z1890 101),(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z4150 u120 120)⟩,⟨Z492,Z2181,Z3668,Z492⟩,⟨(R u21 Z1130 21),Z2413,(R Z3981 u20 20),(R u21 Z1130 21)⟩,⟨Z1569,Z2771,(R Z4062 u27 27),Z1569⟩⟩,⟨⟨(R u1 Z44 1),(R u101 Z1941 101),Z3327,(R u1 Z44 1)⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),(R Z2273 u76 76),Z3813,(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨Z1214,Z2557,Z4007,Z1214⟩,⟨Z1712,Z2832,(R Z4095 u120 120),Z1712⟩⟩,⟨⟨(R u12 Z156 12),Z2022,Z3495,(R u12 Z156 12)⟩,⟨(R (R (R Z824 u76 76) u79 79) u96 96),Z2343,Z3907,(R (R (R Z824 u76 76) u79 79) u96 96)⟩,⟨(R (R u92 (R Z1441 u76 76) 92) u96 96),(R (R Z2618 u59 59) u179 179),(R Z4026 u20 20),(R (R u92 (R Z1441 u76 76) 92) u96 96)⟩,⟨Z1765,(R u57 Z2928 57),Z4114,Z1765⟩⟩,⟨⟨(R u65 Z437 65),(R u57 Z2074 57),Z3608,(R u65 Z437 65)⟩,⟨(R u21 Z1057 21),Z2389,(R Z3964 u79 79),(R u21 Z1057 21)⟩,⟨(R u32 Z1515 32),Z2689,Z4044,(R u32 Z1515 32)⟩,⟨Z1818,(R u57 Z3117 57),Z4131,Z1818⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u101 Z1898 101),(R Z3261 u125 125),(R Z4154 u120 120)⟩,⟨(R Z506 u76 76),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3742,(R Z506 u76 76)⟩,⟨(R u21 Z1142 21),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3985 u27 27),(R u21 Z1142 21)⟩,⟨(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R Z2802 u120 120),Z4080,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨(R u1 Z90 1),(R u37 Z1969 37),Z3353,(R u1 Z90 1)⟩,⟨(R Z642 u5 5),(R u37 Z2284 37),Z3821,(R Z642 u5 5)⟩,⟨(R Z1256 u27 27),(R (R Z2565 u58 58) u178 178),Z4013,(R Z1256 u27 27)⟩,⟨Z1727,Z2869,Z4099,Z1727⟩⟩,⟨⟨Z179,Z2028,Z3503,Z179⟩,⟨Z883,Z2347,Z3915,Z883⟩,⟨(R u21 Z1455 21),Z2649,(R Z4031 u20 20),(R u21 Z1455 21)⟩,⟨Z1774,(R u123 (R u121 Z3028 121) 123),Z4119,Z1774⟩⟩,⟨⟨(R u12 Z462 12),Z2117,Z3632,(R u12 Z462 12)⟩,⟨(R u85 Z1069 85),Z2394,(R Z3969 u79 79),(R u85 Z1069 85)⟩,⟨Z1525,(R u37 (R u21 Z2719 21) 37),Z4049,Z1525⟩,⟨(R (R Z1842 u44 44) u164 164),Z3168,Z4135,(R (R Z1842 u44 44) u164 164)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u37 Z1907 37),Z3317,Z4160⟩,⟨(R u12 Z517 12),Z2250,Z3747,(R u12 Z517 12)⟩,⟨(R u32 Z1190 32),(R Z2482 u110 110),Z3994,(R u32 Z1190 32)⟩,⟨(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),Z2812,Z4084,(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨(R u1 Z103 1),(R u37 Z1974 37),Z3427,(R u1 Z103 1)⟩,⟨(R (R Z692 u16 16) u142 142),Z2332,Z3866,(R (R Z692 u16 16) u142 142)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2588 u113 113) u122 122),(R Z4017 u20 20),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨Z1735,(R (R Z2881 u64 64) u184 184),Z4103,Z1735⟩⟩,⟨⟨(R Z298 u69 69),Z2042,Z3521,(R Z298 u69 69)⟩,⟨(R Z906 u20 20),Z2353,Z3947,(R Z906 u20 20)⟩,⟨(R u32 Z1503 32),Z2655,Z4036,(R u32 Z1503 32)⟩,⟨Z1787,(R u123 (R u121 Z3038 121) 123),Z4123,Z1787⟩⟩,⟨⟨(R u12 Z471 12),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3644,(R u12 Z471 12)⟩,⟨(R u21 Z1080 21),Z2400,(R Z3973 u79 79),(R u21 Z1080 21)⟩,⟨Z1546,Z2753,(R Z4054 u27 27),Z1546⟩,⟨Z1867,(R (R (R Z3181 u58 58) u64 64) u190 190),Z4140,Z1867⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u37 Z1913 37),Z3322,(R Z4164 u120 120)⟩,⟨(R Z538 u27 27),Z2260,Z3754,(R Z538 u27 27)⟩,⟨(R u32 Z1197 32),(R u57 Z2490 57),Z3998,(R u32 Z1197 32)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z2816,Z4089,(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨Z141,Z2011,Z3447,Z141⟩,⟨(R Z719 u110 110),Z2339,(R Z3900 u20 20),(R Z719 u110 110)⟩,⟨(R u92 Z1422 92),(R Z2593 u122 122),(R Z4022 u20 20),(R u92 Z1422 92)⟩,⟨Z1753,(R u57 Z2924 57),Z4108,Z1753⟩⟩,⟨⟨(R u1 Z408 1),Z2055,Z3545,(R u1 Z408 1)⟩,⟨(R u92 Z1017 92),Z2385,Z3960,(R u92 Z1017 92)⟩,⟨(R u32 Z1511 32),Z2664,Z4040,(R u32 Z1511 32)⟩,⟨Z1799,Z3052,Z4127,Z1799⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z2167 u105 105) u122 122),Z3661,(R u12 Z475 12)⟩,⟨(R u21 Z1085 21),Z2406,(R (R Z3977 u79 79) u120 120),(R u21 Z1085 21)⟩,⟨(R u32 Z1557 32),Z2767,(R Z4058 u27 27),(R u32 Z1557 32)⟩,⟨(R u37 Z1875 37),(R (R (R Z3209 u110 110) u122 122) u125 125),Z4146,(R u37 Z1875 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u101 Z1891 101),(R (R (R Z3233 u59 59) u64 64) u191 191),Z4151⟩,⟨Z495,Z2188,Z3670,Z495⟩,⟨(R u21 Z1131 21),Z2414,(R Z3982 u20 20),(R u21 Z1131 21)⟩,⟨Z1573,Z2776,(R Z4063 u27 27),Z1573⟩⟩,⟨⟨(R u1 Z45 1),(R u37 Z1959 37),Z3328,(R u1 Z45 1)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R Z2274 u76 76),Z3816,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨Z1220,Z2560,Z4008,Z1220⟩,⟨Z1723,(R Z2854 u120 120),(R Z4096 u120 120),Z1723⟩⟩,⟨⟨(R u12 Z159 12),Z2023,Z3496,(R u12 Z159 12)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2344,Z3908,(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R u92 (R Z1443 u76 76) 92) u96 96),(R (R Z2619 u59 59) u179 179),(R Z4027 u20 20),(R (R u92 (R Z1443 u76 76) 92) u96 96)⟩,⟨Z1770,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4115,Z1770⟩⟩,⟨⟨(R u65 Z443 65),(R u57 Z2076 57),Z3610,(R u65 Z443 65)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2390,(R (R Z3965 u27 27) u79 79),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u32 Z1516 32),Z2693,(R Z4046 u120 120),(R u32 Z1516 32)⟩,⟨Z1822,(R u57 Z3118 57),Z4132,Z1822⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u101 (R Z1904 u69 69) 101),Z3293,(R Z4155 u120 120)⟩,⟨Z512,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3743,Z512⟩,⟨(R u21 Z1144 21),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),(R Z3986 u27 27),(R u21 Z1144 21)⟩,⟨(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),(R Z2803 u120 120),Z4081,(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨(R u1 Z91 1),(R u37 Z1970 37),Z3357,(R u1 Z91 1)⟩,⟨(R Z644 u5 5),(R u37 Z2287 37),Z3823,(R Z644 u5 5)⟩,⟨Z1288,(R (R Z2567 u58 58) u178 178),Z4014,Z1288⟩,⟨Z1729,Z2872,Z4100,Z1729⟩⟩,⟨⟨Z186,Z2030,Z3505,Z186⟩,⟨Z901,Z2348,Z3917,Z901⟩,⟨(R u85 Z1481 85),Z2650,(R Z4032 u20 20),(R u85 Z1481 85)⟩,⟨Z1775,(R u123 (R u121 Z3029 121) 123),(R Z4120 u120 120),Z1775⟩⟩,⟨⟨(R u12 Z463 12),Z2135,Z3635,(R u12 Z463 12)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2395,(R Z3970 u79 79),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1533,(R u37 (R u21 Z2720 21) 37),(R Z4051 u27 27),Z1533⟩,⟨(R (R Z1843 u44 44) u164 164),Z3178,Z4136,(R (R Z1843 u44 44) u164 164)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u37 Z1908 37),Z3318,Z4161⟩,⟨(R u12 Z519 12),Z2251,Z3749,(R u12 Z519 12)⟩,⟨(R u32 Z1191 32),(R Z2483 u110 110),Z3995,(R u32 Z1191 32)⟩,⟨Z1659,Z2813,Z4085,Z1659⟩⟩,⟨⟨(R u1 Z104 1),(R Z1983 u167 167),Z3428,(R u1 Z104 1)⟩,⟨Z698,Z2333,Z3868,Z698⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2589 u113 113) u122 122),(R (R Z4018 u20 20) u27 27),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z1737,(R (R Z2884 u64 64) u184 184),Z4104,Z1737⟩⟩,⟨⟨Z333,Z2046,Z3522,Z333⟩,⟨Z924,Z2354,Z3950,Z924⟩,⟨(R u32 Z1504 32),Z2658,Z4037,(R u32 Z1504 32)⟩,⟨Z1788,(R u123 (R u121 Z3039 121) 123),Z4124,Z1788⟩⟩,⟨⟨(R u12 Z472 12),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3645,(R u12 Z472 12)⟩,⟨(R u21 Z1081 21),Z2401,(R Z3974 u79 79),(R u21 Z1081 21)⟩,⟨(R Z1548 u96 96),Z2764,(R Z4055 u27 27),(R Z1548 u96 96)⟩,⟨Z1868,(R (R (R Z3184 u58 58) u64 64) u190 190),Z4141,Z1868⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u101 Z1932 101),Z3323,Z4165⟩,⟨(R (R Z559 u76 76) u79 79),Z2261,Z3756,(R (R Z559 u76 76) u79 79)⟩,⟨Z1198,Z2541,Z4000,Z1198⟩,⟨(R u37 (R u1 Z1678 1) 37),Z2823,Z4090,(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨(R u12 Z146 12),Z2016,Z3488,(R u12 Z146 12)⟩,⟨(R Z723 u110 110),Z2340,(R Z3902 u27 27),(R Z723 u110 110)⟩,⟨(R u92 Z1424 92),Z2594,(R Z4023 u20 20),(R u92 Z1424 92)⟩,⟨Z1755,(R u57 Z2925 57),(R Z4110 u120 120),Z1755⟩⟩,⟨⟨(R u1 Z421 1),(R Z2060 u120 120),Z3546,(R u1 Z421 1)⟩,⟨Z1038,Z2386,(R Z3961 u79 79),Z1038⟩,⟨(R u32 Z1512 32),Z2677,Z4041,(R u32 Z1512 32)⟩,⟨Z1800,(R u57 Z3106 57),Z4128,Z1800⟩⟩,⟨⟨Z478,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3663,Z478⟩,⟨(R u85 Z1109 85),Z2408,(R Z3978 u79 79),(R u85 Z1109 85)⟩,⟨(R u32 Z1561 32),Z2768,(R Z4059 u27 27),(R u32 Z1561 32)⟩,⟨(R u37 Z1879 37),(R (R Z3210 u110 110) u122 122),Z4147,(R u37 Z1879 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u101 Z1894 101),(R (R (R Z3234 u59 59) u64 64) u191 191),Z4152⟩,⟨Z503,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3690,Z503⟩,⟨(R u21 Z1133 21),Z2416,Z3983,(R u21 Z1133 21)⟩,⟨(R Z1579 u27 27),Z2778,(R Z4064 u27 27),(R Z1579 u27 27)⟩⟩,⟨⟨(R u65 Z70 65),(R u37 Z1960 37),Z3351,(R u65 Z70 65)⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),Z2276,Z3817,(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u57 Z1242 57),(R (R Z2562 u58 58) u178 178),(R Z4010 u120 120),(R u57 Z1242 57)⟩,⟨Z1724,Z2862,Z4097,Z1724⟩⟩,⟨⟨(R Z164 u20 20),Z2025,Z3500,(R Z164 u20 20)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2345,Z3911,(R u21 (R u1 Z842 1) 21)⟩,⟨(R (R u92 (R Z1445 u76 76) 92) u96 96),Z2647,(R Z4028 u20 20),(R (R u92 (R Z1445 u76 76) 92) u96 96)⟩,⟨Z1771,(R u123 (R u121 Z3026 121) 123),Z4117,Z1771⟩⟩,⟨⟨Z459,(R u57 Z2080 57),Z3612,Z459⟩,⟨(R u85 Z1060 85),Z2391,(R Z3967 u79 79),(R u85 Z1060 85)⟩,⟨Z1518,(R u37 (R u21 Z2710 21) 37),Z4047,Z1518⟩,⟨Z1825,Z3158,Z4133,Z1825⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1905,Z3302,Z4157⟩,⟨(R u12 Z513 12),(R u123 Z2215 123),Z3745,(R u12 Z513 12)⟩,⟨(R u85 Z1159 85),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3991,(R u85 Z1159 85)⟩,⟨(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),Z2806,Z4082,(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160)⟩⟩,⟨⟨(R u1 Z92 1),(R u37 Z1971 37),Z3375,(R u1 Z92 1)⟩,⟨(R (R Z665 u69 69) u79 79),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3825,(R (R Z665 u69 69) u79 79)⟩,⟨Z1305,Z2579,Z4015,Z1305⟩,⟨Z1732,Z2875,Z4101,Z1732⟩⟩,⟨⟨(R Z270 u5 5),Z2031,Z3517,(R Z270 u5 5)⟩,⟨Z903,Z2349,(R Z3943 u20 20),Z903⟩,⟨Z1500,Z2652,(R Z4033 u20 20),Z1500⟩,⟨Z1782,(R u123 (R u121 Z3036 121) 123),Z4121,Z1782⟩⟩,⟨⟨Z469,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3639,Z469⟩,⟨(R u21 Z1077 21),Z2398,(R Z3971 u79 79),(R u21 Z1077 21)⟩,⟨Z1536,(R u101 (R u85 Z2736 85) 101),(R Z4052 u27 27),Z1536⟩,⟨(R (R Z1844 u44 44) u164 164),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z4137 u120 120),(R (R Z1844 u44 44) u164 164)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u37 Z1910 37),Z3319,(R Z4162 u120 120)⟩,⟨(R u12 Z521 12),Z2254,Z3752,(R u12 Z521 12)⟩,⟨Z1192,(R Z2484 u110 110),Z3996,Z1192⟩,⟨(R u37 (R u1 Z1666 1) 37),Z2814,Z4086,(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u65 Z116 65),(R u101 Z1986 101),Z3441,(R u65 Z116 65)⟩,⟨Z700,Z2335,(R Z3897 u79 79),Z700⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2591 u113 113) u122 122),(R Z4020 u20 20),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,⟨Z1749,(R (R Z2885 u64 64) u184 184),Z4105,Z1749⟩⟩,⟨⟨Z402,Z2048,Z3524,Z402⟩,⟨(R (R Z957 u20 20) u27 27),Z2382,Z3951,(R (R Z957 u20 20) u27 27)⟩,⟨Z1506,Z2659,Z4038,Z1506⟩,⟨Z1791,(R u123 (R u121 Z3040 121) 123),Z4125,Z1791⟩⟩,⟨⟨(R u12 Z473 12),(R (R (R Z2164 u105 105) u110 110) u122 122),Z3649,(R u12 Z473 12)⟩,⟨(R u21 Z1082 21),Z2402,(R Z3975 u79 79),(R u21 Z1082 21)⟩,⟨Z1553,Z2765,(R Z4056 u27 27),Z1553⟩,⟨Z1870,(R (R (R Z3205 u110 110) u122 122) u125 125),Z4143,Z1870⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u101 Z1934 101),Z3325,Z4166⟩,⟨(R u12 Z567 12),Z2263,Z3757,(R u12 Z567 12)⟩,⟨(R u32 Z1202 32),Z2548,Z4002,(R u32 Z1202 32)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z2824,Z4091,(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨(R u12 Z150 12),Z2017,Z3489,(R u12 Z150 12)⟩,⟨Z743,Z2341,Z3904,Z743⟩,⟨(R u92 Z1429 92),(R (R Z2615 u59 59) u179 179),(R Z4024 u20 20),(R u92 Z1429 92)⟩,⟨Z1758,(R u57 Z2926 57),Z4112,Z1758⟩⟩,⟨⟨(R Z429 u137 137),(R u57 Z2067 57),Z3559,(R Z429 u137 137)⟩,⟨(R u21 Z1044 21),Z2387,(R Z3962 u79 79),(R u21 Z1044 21)⟩,⟨(R u32 Z1513 32),Z2683,Z4042,(R u32 Z1513 32)⟩,⟨Z1809,(R u57 Z3111 57),(R Z4129 u120 120),Z1809⟩⟩,⟨⟨Z479,(R (R Z2169 u110 110) u122 122),Z3665,Z479⟩,⟨(R u85 Z1111 85),Z2409,(R Z3979 u79 79),(R u85 Z1111 85)⟩,⟨(R u32 Z1562 32),Z2769,(R Z4060 u27 27),(R u32 Z1562 32)⟩,⟨(R u37 Z1882 37),Z3211,Z4148,(R u37 Z1882 37)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
