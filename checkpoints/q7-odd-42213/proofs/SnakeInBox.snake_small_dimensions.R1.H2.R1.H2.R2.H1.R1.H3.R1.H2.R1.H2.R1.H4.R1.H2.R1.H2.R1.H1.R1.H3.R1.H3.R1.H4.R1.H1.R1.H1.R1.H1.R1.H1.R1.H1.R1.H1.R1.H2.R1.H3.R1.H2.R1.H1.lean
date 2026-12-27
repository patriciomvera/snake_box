import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2743080 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138548666662936) (lf 57349) (lf 57349)) (lf 1925295) (lf 16040845519) (lf 2056403)) (node (node (lf 1155085) (lf 123157382692916) (lf 1155085) (lf 1155085)) (lf 1387137825643986964) (lf 6241869851) (lf 3482023)) (node (node (lf 2080563207) (lf 138553498501216) (lf 2080563207) (lf 2080563207)) (lf 4228243487) (lf 6913040483) (lf 3522871)) (node (lf 53328528793617) (lf 8486430125394151096454) (lf 132507057823917) (lf 3211631))) (node (node (node (lf 4630585349) (lf 138548935098396) (lf 4630585349) (lf 4630585349)) (lf 15906218149) (lf 123709085573321) (lf 8389615675)) (node (node (lf 82209907429036952849055752) (lf 1572971) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16711688373) (lf 68725718491165) (lf 3375385)) (node (node (lf 10268893333) (lf 16108052592) (lf 10268893333) (lf 10268893333)) (lf 12953460897) (lf 1892455) (lf 3375433)) (node (lf 303139) (lf 128107132035209) (lf 69826572574767) (lf 3252619))) (node (node (node (lf 4764803079) (lf 16912449566) (lf 4764803079) (lf 4764803079)) (lf 12819226791) (lf 8855378520966094717072) (lf 14020088513050138345532)) (node (node (lf 15944596496403) (lf 1925187) (lf 15944596496403) (lf 15944596496403)) (lf 16845856923) (lf 52232641437727) (lf 3490079)) (node (lf 119859250954395) (lf 13758963909) (lf 128108608659657) (lf 3424599)) (node (lf 125906229502117) (lf 1794243) (lf 9372026984762365821102) (lf 3506559))) (node (node (node (lf 1677795335) (lf 15436374118) (lf 1677795335) (lf 1677795335)) (lf 132503030833297) (lf 52232641470535) (lf 1148555360443678910)) (node (node (lf 10537312389) (lf 138551887888456) (lf 10537312389) (lf 10537312389)) (lf 139100906021021) (lf 53332690051153) (lf 3326251)) (node (lf 720662262378037388) (lf 56630151012359) (lf 1941739) (lf 3514795)) (node (lf 2617548809) (lf 1062963875027648652) (lf 1085498367919587536) (lf 10200793112)))) (node (node (node (node (lf 1335429) (lf 98966515908636) (lf 1335429) (lf 1335429)) (lf 1417261) (lf 1712209) (lf 1126035161941164210)) (node (node (lf 112710479126669) (lf 15772057652) (lf 112710479126669) (lf 112710479126669)) (lf 103915996995749) (lf 14967070931) (lf 3490055)) (node (node (lf 118207768879251) (lf 15772450916) (lf 118207768879251) (lf 118207768879251)) (lf 11732696719070832476190) (lf 1876069) (lf 3277119)) (node (lf 53328528744465) (lf 44535120453701) (lf 139104127590605) (lf 3342703))) (node (node (node (lf 4630683653) (lf 1572894) (lf 4630683653) (lf 4630683653)) (lf 8707709976289488437388) (lf 123709085573265) (lf 17114833147)) (node (node (lf 7674638256168252850312) (lf 16913006716) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16644571316) (lf 53332690034775) (lf 3490073)) (node (node (lf 17044376608787) (lf 16913358972) (lf 17044376608787) (lf 17044376608787)) (lf 581699) (lf 1612345298024710182) (lf 3490121)) (node (lf 1351843) (lf 1044945627757707400) (lf 110621361578709332567638062) (lf 3375485))) (node (node (node (lf 4764917767) (lf 1572899) (lf 4764917767) (lf 4764917767)) (lf 16040452239) (lf 6107586579) (lf 16980590780)) (node (node (lf 29139004497941) (lf 2031811) (lf 29139004497941) (lf 29139004497941)) (lf 68723570860061) (lf 140202833862875) (lf 3309861)) (node (lf 33537319477275) (lf 125907571875973) (lf 136905372803301) (lf 3391835)) (node (lf 1026919682161262724) (lf 5436448837) (lf 62129856716849) (lf 10939924496))) (node (node (node (lf 40133852209157) (lf 16107462768) (lf 40133852209157) (lf 40133852209157)) (lf 1466419) (lf 1540278906820018198) (lf 9408965512754617893054)) (node (node (lf 1237015) (lf 126458199326806) (lf 1237015) (lf 1237015)) (lf 106115557073053) (lf 12986944728738600452128) (lf 3326257)) (node (lf 846764701413179532) (lf 98531217821735768159698950) (lf 1941613) (lf 3391845)) (node (lf 162730271342600) (lf 7449747535) (lf 1085497268139327664) (lf 12886147096)))) (node (node (node (node (lf 1597575) (lf 117658213859356) (lf 1597575) (lf 1597575)) (lf 4094009381) (lf 53331750395977) (lf 17114783975)) (node (node (lf 17043571204103) (lf 139650057355316) (lf 17043571204103) (lf 17043571204103)) (lf 846776247694688404) (lf 16846119067) (lf 3293455)) (node (node (lf 18143619768341) (lf 139653278580836) (lf 18143619768341) (lf 18143619768341)) (lf 139650796044462) (lf 1603336999258325028) (lf 3178821)) (node (lf 123705863938201) (lf 12101424440460528091144) (lf 8855504637150434525356) (lf 3457393))) (node (node (node (lf 13221568645) (lf 14362001438) (lf 13221568645) (lf 13221568645)) (lf 3288719375) (lf 132506252353741) (lf 17114816699)) (node (node (lf 82814444134824463330082835) (lf 14362001475) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4094124083) (lf 69825498701911) (lf 3293467)) (node (node (lf 50031738740763) (lf 138554572243056) (lf 50031738740763) (lf 50031738740763)) (lf 1630403) (lf 9076870068535266394310) (lf 3244363)) (node (lf 1351717) (lf 876635) (lf 132507192058031) (lf 3473789))) (node (node (node (lf 11208302727) (lf 13422362659) (lf 11208302727) (lf 11208302727)) (lf 7583703085) (lf 14698602707) (lf 69826438225983)) (node (node (lf 10182836931262867980292) (lf 117661166649416) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 68723570745373) (lf 140202699612375) (lf 3457321)) (node (lf 33537050976269) (lf 8412634141899923931268) (lf 1080992019110461640) (lf 3277149)) (node (lf 319495) (lf 7315497029) (lf 13577312605488510795824) (lf 13087408144))) (node (node (node (lf 4899086345) (lf 16912769148) (lf 4899086345) (lf 4899086345)) (lf 483379) (lf 135804653068439) (lf 3227907)) (node (node (lf 17044108140551) (lf 16644751446) (lf 17044108140551) (lf 17044108140551)) (lf 139100905971885) (lf 1585320401323032608) (lf 3473717)) (node (lf 86441664369572614550765582) (lf 127008023060679) (lf 68727060930637) (lf 3539301)) (node (lf 483375) (lf 100949364644900102929432590) (lf 811091) (lf 117657945423896)))) (node (node (node (node (lf 1089541) (lf 10469859356) (lf 1089541) (lf 1089541)) (lf 12685025453) (lf 53331750363153) (lf 16712122600)) (node (node (lf 96216999387271) (lf 14362869846) (lf 96216999387271) (lf 96216999387271)) (lf 170427658059798) (lf 68725718605853) (lf 3391763)) (node (node (lf 1261025489527685140) (lf 16644882534) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12953575585) (lf 1062977070778040516) (lf 3211591)) (node (lf 123705863905425) (lf 128106595147973) (lf 69826572574823) (lf 3359091))) (node (node (node (lf 13221666949) (lf 876574) (lf 13221666949) (lf 13221666949)) (lf 7449600047) (lf 123709085524113) (lf 68726792364093)) (node (node (lf 14161191059) (lf 15301640259) (lf 14161191059) (lf 14161191059)) (lf 12685107379) (lf 69825498701855) (lf 3522845)) (node (node (lf 102814874558611) (lf 139654889193596) (lf 102814874558611) (lf 102814874558611)) (lf 55530505183301) (lf 9076870068535266164902) (lf 3359055)) (node (lf 6778429477) (lf 1925325) (lf 140203773452495) (lf 3383707))) (node (node (node (lf 11208417415) (lf 15033720928) (lf 11208417415) (lf 11208417415)) (lf 132504104607919) (lf 14094467220) (lf 1720444884026638398)) (node (node (lf 10537345173) (lf 13422649416) (lf 10537345173) (lf 10537345173)) (lf 106115557187741) (lf 1144037465621479630) (lf 3195179)) (node (lf 85837127663781805736280076) (lf 56630687899719) (lf 893035) (lf 3408225)) (node (lf 6912532487) (lf 14027432077) (lf 132507192107241) (lf 126453501706256))) (node (node (node (lf 110510650499207) (lf 12080144436) (lf 110510650499207) (lf 110510650499207)) (lf 1482805) (lf 1108003719927611542) (lf 3326211)) (node (node (lf 47830433718279) (lf 126458870415456) (lf 47830433718279) (lf 47830433718279)) (lf 1564735) (lf 123709957996704) (lf 3408183)) (node (lf 18144022470673) (lf 118211393151111) (lf 110016382146554406048989228) (lf 3457383)) (node (lf 1532077) (lf 14027448463) (lf 2056439) (lf 10201423896))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139648178307096) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1532067) (lf 14966972559) (lf 2056371)) (node (node (lf 9887797121270329483268) (lf 125356405981236) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11363464594523139899412) (lf 6376087579) (lf 3514795)) (node (node (lf 47830836371463) (lf 139653010145376) (lf 47830836371463) (lf 47830836371463)) (lf 8523341871) (lf 106993846205060452603936802) (lf 3178813)) (node (lf 18143888220177) (lf 8486466154191170060422) (lf 139104396091597) (lf 3244399))) (node (node (node (lf 1409392645) (lf 139648446742556) (lf 1409392645) (lf 1409392645)) (lf 12684992653) (lf 132505178595529) (lf 8523833435)) (node (node (lf 6493974569610265067656) (lf 1925312) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16711590041) (lf 12839366271999406604316) (lf 3408153)) (node (node (lf 10805780631) (lf 2031723) (lf 10805780631) (lf 10805780631)) (lf 869299194305052832) (lf 61029808136231) (lf 3408201)) (node (lf 319523) (lf 1044949476249747652) (lf 69826438291535) (lf 3449251))) (node (node (node (lf 2617368583) (lf 17046683678) (lf 2617368583) (lf 2617368583)) (lf 11745419407) (lf 1728595) (lf 1711436585126035516)) (node (node (lf 29138736029715) (lf 16107044931) (lf 29138736029715) (lf 29138736029715)) (lf 1548349) (lf 69825364418591) (lf 3522847)) (node (lf 981886983818403986) (lf 125907840344261) (lf 136905372803303) (lf 3473751)) (node (lf 125906229436549) (lf 1925339) (lf 9372022478413690945710) (lf 3539327))) (node (node (node (lf 4899020807) (lf 1335403) (lf 4899020807) (lf 4899020807)) (lf 132504104607889) (lf 52232641372183) (lf 1148555360443547838)) (node (node (lf 12147990677) (lf 139651399532616) (lf 12147990677) (lf 12147990677)) (lf 106115557138605) (lf 53332690051105) (lf 3178801)) (node (lf 846764701413228692) (lf 56630687883271) (lf 1958123) (lf 3539297)) (node (lf 3288653833) (lf 1695823) (lf 1085498367919587504) (lf 10200834072)))) (node (node (node (node (lf 1597573) (lf 12886179868) (lf 1597573) (lf 1597573)) (lf 3288703013) (lf 53331750412361) (lf 17114800375)) (node (node (lf 918828891648401540) (lf 131953475846196) (lf 918828891648401540) (lf 918828891648401540)) (lf 12685058213) (lf 16846151899) (lf 3178761)) (node (node (lf 118207768879239) (lf 131956697071716) (lf 118207768879239) (lf 118207768879239)) (lf 140200686117051) (lf 55531981545509) (lf 3309887)) (node (lf 10625756950164884652048) (lf 40136939708425) (lf 139104127590573) (lf 3375473))) (node (node (node (lf 4630814725) (lf 548894) (lf 4630814725) (lf 4630814725)) (lf 1433647) (lf 123709085556937) (lf 16980599003)) (node (node (lf 7674638256168252833928) (lf 17047224446) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16644472984) (lf 69825498701915) (lf 3522841)) (node (node (lf 32437673631771) (lf 17046683755) (lf 32437673631771) (lf 32437673631771)) (lf 680003) (lf 1612349146650951718) (lf 3539273)) (node (lf 1368227) (lf 1044949476249747592) (lf 110621361574202983892762670) (lf 3391869))) (node (node (node (lf 79187223900077411688054791) (lf 1573027) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 8781505959783715618958) (lf 1761491) (lf 139105000063164)) (node (node (lf 29138736029701) (lf 16912449603) (lf 29138736029701) (lf 29138736029701)) (lf 33538661785629) (lf 123710025162959) (lf 3375401)) (node (lf 51131384569883) (lf 15369609413) (lf 132506789388489) (lf 3490139)) (node (lf 1368103) (lf 6241787981) (lf 62129722499121) (lf 98965710602256))) (node (node (node (lf 4899020805) (lf 2031651) (lf 4899020805) (lf 4899020805)) (lf 434227) (lf 1540282755446259734) (lf 3162371)) (node (node (lf 17044108140563) (lf 14362173526) (lf 17044108140563) (lf 17044108140563)) (lf 139101174472877) (lf 1585320401457348640) (lf 3375413)) (node (lf 34636696870935) (lf 118211393167559) (lf 68727060930661) (lf 3424613)) (node (lf 162730942447624) (lf 7449731143) (lf 1007715) (lf 10201096216)))) (node (node (node (node (lf 1335443) (lf 123155772080156) (lf 1335443) (lf 1335443)) (lf 7315234853) (lf 62127843418185) (lf 17114783959)) (node (node (lf 25840603766799) (lf 1572931) (lf 25840603766799) (lf 25840603766799)) (lf 4228177943) (lf 1126021967331868826) (lf 3457297)) (node (node (lf 13745439023113) (lf 15435915366) (lf 13745439023113) (lf 13745439023113)) (lf 12953575613) (lf 1603340847750348836) (lf 3227973)) (node (lf 106113677893777) (lf 1477220814650114056) (lf 9298240007368015970476) (lf 3482023))) (node (node (node (lf 11074117765) (lf 15033171998) (lf 11074117765) (lf 11074117765)) (lf 7449485359) (lf 123709085556881) (lf 9372081034554964132026)) (node (node (lf 10134659219) (lf 14362894422) (lf 10134659219) (lf 10134659219)) (lf 8254890043) (lf 53332690001951) (lf 3391773)) (node (node (lf 10404369013426501156891) (lf 139654083887216) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1728707) (lf 9076870068535266394278) (lf 3260747)) (node (lf 3557138469) (lf 12175328519692063703106) (lf 140203907735759) (lf 3506557))) (node (node (node (lf 13355786375) (lf 13423108168) (lf 13355786375) (lf 13355786375)) (lf 7583703057) (lf 14430134419) (lf 1720444884832075870)) (node (node (lf 10268876947) (lf 123158724870216) (lf 10268876947) (lf 10268876947)) (lf 11658617006051033448476) (lf 140202699579599) (lf 3506473)) (node (lf 51129237020685) (lf 1630279) (lf 1117020816129425608) (lf 3211615)) (node (lf 843815) (lf 7315628109) (lf 13577312605488510795824) (lf 109960827043856))) (node (node (node (lf 4899151881) (lf 17046683683) (lf 4899151881) (lf 4899151881)) (lf 417811) (lf 1108007568553951430) (lf 3252619)) (node (node (lf 2080579607) (lf 138552827412566) (lf 2080579607) (lf 2080579607)) (lf 139100905971869) (lf 15101313232) (lf 3506485)) (node (lf 86441664369572064459407374) (lf 118210990497927) (lf 68727060930605) (lf 3359079)) (node (lf 10994736881380318609442) (lf 14027448519) (lf 811059) (lf 123155503644696)))) (node (node (node (node (lf 872488965) (lf 15771861020) (lf 872488965) (lf 872488965)) (lf 15906250925) (lf 62127843385361) (lf 2056315)) (node (node (lf 113809185431687) (lf 15033958496) (lf 113809185431687) (lf 113809185431687)) (lf 170428463366166) (lf 68725987057741) (lf 3490067)) (node (node (lf 1261021641035644936) (lf 138553901154406) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12953559217) (lf 1062977070778040484) (lf 3227975)) (node (lf 123708011454617) (lf 128107132035271) (lf 62129856897103) (lf 3391859))) (node (node (node (lf 13221798021) (lf 1925150) (lf 13221798021) (lf 13221798021)) (lf 7449468943) (lf 132505178546321) (lf 1711436586065690716)) (node (node (lf 12013756563) (lf 15302418532) (lf 12013756563) (lf 12013756563)) (lf 12685107355) (lf 69825364451415) (lf 3359007)) (node (lf 120409073885339) (lf 55530236715013) (lf 9076870067985174806694) (lf 3244369)) (node (lf 6778298373) (lf 1695939) (lf 140203773452463) (lf 3408255))) (node (node (node (lf 13355901063) (lf 15301640227) (lf 13355901063) (lf 13355901063)) (lf 132503030849681) (lf 14094467220) (lf 14093884496544365527102)) (node (node (lf 10268876933) (lf 15772221512) (lf 10268876933) (lf 10268876933)) (lf 139101174472891) (lf 1144037465621446862) (lf 3244331)) (node (lf 85837127663781805736230924) (lf 47833655336967) (lf 909419) (lf 3440993)) (node (lf 127005338427527) (lf 15906480325) (lf 132507192107185) (lf 16644177936))) (node (node (node (lf 110511187370119) (lf 13087703092) (lf 110511187370119) (lf 110511187370119)) (lf 33538661720085) (lf 1108007568553853078) (lf 3350935)) (node (node (lf 5838675991) (lf 15772418144) (lf 5838675991) (lf 5838675991)) (lf 4228341791) (lf 123709957996704) (lf 3424567)) (node (lf 53328528793629) (lf 127007486173319) (lf 110016824868412175078228012) (lf 3506535)) (node (lf 1925293) (lf 14966972615) (lf 2023651) (lf 15771828248))))) (node (node (node (node (node (lf 1106053) (lf 10469228572) (lf 1106053) (lf 1106053)) (lf 1925307) (lf 16040714383) (lf 1859795)) (node (node (lf 86321394720901) (lf 126455917625396) (lf 86321394720901) (lf 86321394720901)) (lf 1387141674136010772) (lf 8255135771) (lf 3547567)) (node (node (lf 5838725143) (lf 126459138850916) (lf 5838725143) (lf 5838725143)) (lf 8523341855) (lf 15504023779) (lf 3277117)) (node (lf 53328528777241) (lf 8486466157489704943750) (lf 139104396091565) (lf 3285391))) (node (node (node (lf 2483134469) (lf 1335326) (lf 2483134469) (lf 2483134469)) (lf 15906349229) (lf 114912858284177) (lf 8523833403)) (node (node (lf 7674638247921714299016) (lf 16107700336) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16711688345) (lf 12839492372788972978204) (lf 3424537)) (node (node (lf 10805780629) (lf 2031851) (lf 10805780629) (lf 10805780629)) (lf 1597507) (lf 1612349146651181126) (lf 3424585)) (node (lf 417827) (lf 936859236700815496) (lf 69826438291503) (lf 3187075))) (node (node (node (lf 4764852231) (lf 12080021539) (lf 4764852231) (lf 4764852231)) (lf 16040452263) (lf 6107619411) (lf 16980590828)) (node (node (lf 29139004465171) (lf 16107724912) (lf 29139004465171) (lf 29139004465171)) (lf 33539064504349) (lf 105785658228184424664121374) (lf 3211553)) (node (lf 119859250946194) (lf 15369576645) (lf 132506789404873) (lf 3490135)) (node (lf 810742502000967812) (lf 1053962173398220994) (lf 1974385) (lf 83572547584016))) (node (node (node (lf 1140924421) (lf 1925283) (lf 1140924421) (lf 1140924421)) (lf 864788446912544912) (lf 1540282755446358086) (lf 1148555359906676926)) (node (node (lf 12147925125) (lf 123159664394326) (lf 12147925125) (lf 12147925125)) (lf 106115557138589) (lf 53332689952801) (lf 3211569)) (node (lf 846764701413228684) (lf 98530627489893313900199942) (lf 1925347) (lf 3309923)) (node (lf 3288637449) (lf 5436465223) (lf 1085498367919390896) (lf 10939990040)))) (node (node (node (node (lf 1204359) (lf 10469531676) (lf 1204359) (lf 1204359)) (lf 4094042157) (lf 62127843434569) (lf 16712130791)) (node (node (lf 918828892453707908) (lf 16644472884) (lf 918828892453707908) (lf 918828892453707908)) (lf 12685058197) (lf 14967070875) (lf 3326221)) (node (node (lf 83573018345606) (lf 16644866148) (lf 83573018345606) (lf 83573018345606)) (lf 140200686117039) (lf 1603340847750594628) (lf 3350935)) (node (lf 88521223381137) (lf 1477224663142154308) (lf 130307497500845) (lf 3408241))) (node (node (node (lf 10000343173) (lf 1597470) (lf 10000343173) (lf 10000343173)) (lf 3288719399) (lf 132505178579145) (lf 16980598971)) (node (node (lf 1204243) (lf 13422362691) (lf 1204243) (lf 1204243)) (lf 16644571288) (lf 53332690034719) (lf 3244315)) (node (node (lf 50029859676187) (lf 17047576702) (lf 50029859676187) (lf 50029859676187)) (lf 811075) (lf 131407277777095) (lf 3162443)) (node (lf 1466531) (lf 1044949476249731208) (lf 140203907735783) (lf 3416479))) (node (node (node (lf 9597689991) (lf 1335363) (lf 9597689991) (lf 9597689991)) (lf 1450033) (lf 1794259) (lf 16980476092)) (node (node (lf 29139004465157) (lf 17046683715) (lf 29139004465157) (lf 29139004465157)) (lf 68723570810925) (lf 140202833862871) (lf 3408169)) (node (lf 51129505521685) (lf 13758931077) (lf 136904835899593) (lf 3178845)) (node (lf 385063) (lf 7315529805) (lf 1657386792662171728) (lf 12886081552))) (node (node (node (lf 1677860873) (lf 2031779) (lf 1677860873) (lf 1677860873)) (lf 3959857203) (lf 12617996332616565440534) (lf 3187075)) (node (node (lf 1677910035) (lf 15772336214) (lf 1677910035) (lf 1677910035)) (lf 139101174472861) (lf 12986944728738600452128) (lf 3391797)) (node (lf 52231030431771) (lf 127007486189767) (lf 62129722662989) (lf 3457381)) (node (lf 162730942431240) (lf 5302181903) (lf 1007699) (lf 13087473688)))) (node (node (node (node (lf 1597587) (lf 125354795368476) (lf 1597587) (lf 1597587)) (lf 7315365933) (lf 62128917192781) (lf 16577781975)) (node (node (lf 43432789794823) (lf 1597632) (lf 43432789794823) (lf 43432789794823)) (lf 170428463464486) (lf 68725987057755) (lf 3490065)) (node (node (lf 10330320810210796666888) (lf 15772467302) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 106115691421857) (lf 130307766132933) (lf 3293509)) (node (lf 123705863938193) (lf 1477224663142154248) (lf 9298226494919463764140) (lf 3506545))) (node (node (node (lf 13221601413) (lf 15301640222) (lf 13221601413) (lf 13221601413)) (lf 4228243495) (lf 132505178579089) (lf 2072701)) (node (node (lf 10403094675) (lf 15033172035) (lf 10403094675) (lf 10403094675)) (lf 8254873627) (lf 69825498701903) (lf 3440925)) (node (node (lf 10404369013426366930962) (lf 16913465468) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1859779) (lf 8781695141208057757862) (lf 3293515)) (node (lf 6778363941) (lf 1695949) (lf 140203907735727) (lf 3539325))) (node (node (node (lf 11208351879) (lf 14362001443) (lf 11208351879) (lf 11208351879)) (lf 11216124826914795126800) (lf 1720516) (lf 1720444884832075838)) (node (node (lf 10537312403) (lf 125357748158536) (lf 10537312403) (lf 10537312403)) (lf 11658900734477227884572) (lf 1008928926708973774) (lf 3522857)) (node (lf 51131384569877) (lf 47834058006599) (lf 1117024664621449416) (lf 3318163)) (node (lf 6912532487) (lf 14027432133) (lf 1657386792661942320) (lf 117657408552976))) (node (node (node (lf 79791760533807327459983364) (lf 17046986878) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3959840787) (lf 999917328870719638) (lf 3260675)) (node (node (lf 47830836387863) (lf 139652339056726) (lf 47830836387863) (lf 47830836387863)) (lf 139100905906333) (lf 123709957996704) (lf 3522869)) (node (lf 1318945) (lf 127007083520135) (lf 68726792429645) (lf 3408231)) (node (lf 1433773) (lf 14966989007) (lf 679987) (lf 125354526933016)))) (node (node (node (node (lf 1409359877) (lf 131951865233436) (lf 1409359877) (lf 1409359877)) (lf 12684992677) (lf 62128917192721) (lf 8523849851)) (node (node (lf 113811198697607) (lf 15302393956) (lf 113811198697607) (lf 113811198697607)) (lf 1396149972701069334) (lf 53332555702301) (lf 3178773)) (node (node (lf 1261025489527685128) (lf 139653412798566) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12953559201) (lf 1044961022799544484) (lf 3293511)) (node (lf 123708011454609) (lf 128106595147913) (lf 62129856897071) (lf 3506547))) (node (node (node (lf 1105927) (lf 16107044894) (lf 1105927) (lf 1105927)) (lf 11879702695) (lf 132506252353681) (lf 1711436586065690684)) (node (node (lf 14161240211) (lf 15435874371) (lf 14161240211) (lf 14161240211)) (lf 12819325083) (lf 52232909938719) (lf 3408159)) (node (lf 102265051635858) (lf 11953832472922519257092) (lf 132506789404901) (lf 3359063)) (node (lf 55528894275589) (lf 1794255) (lf 140203773255855) (lf 3441023))) (node (node (node (lf 13356032135) (lf 15302156388) (lf 13356032135) (lf 13356032135)) (lf 106114751766673) (lf 1605780) (lf 140204578824415)) (node (node (lf 12147957909) (lf 131954818023496) (lf 12147957909) (lf 12147957909)) (lf 103916399665309) (lf 1144036915530088654) (lf 3260715)) (node (lf 88521223397525) (lf 56629748359175) (lf 876643) (lf 3473761)) (node (lf 95668720124038) (lf 13758931085) (lf 132507192074417) (lf 138548129792016))) (node (node (node (lf 110510650499205) (lf 109963242962996) (lf 110510650499205) (lf 110510650499205)) (lf 1387141674136125476) (lf 9076798001593970114710) (lf 3416479)) (node (node (lf 47830836371475) (lf 131956428636256) (lf 47830836371475) (lf 47830836371475)) (lf 8523341883) (lf 15101198496) (lf 3473719)) (node (lf 18144022437905) (lf 127008023044231) (lf 139104396091621) (lf 3539303)) (node (lf 1433763) (lf 16040714439) (lf 2023635) (lf 131951596797976))))) (node (node (node (node (node (lf 1204357) (lf 10940022812) (lf 1204357) (lf 1204357)) (lf 1053944579064430754) (lf 8781650092566125265038) (lf 1728691)) (node (node (lf 95118293082253) (lf 12080472116) (lf 95118293082253) (lf 95118293082253)) (lf 12148170901) (lf 104576584825608357357961242) (lf 3383707)) (node (node (lf 5838659591) (lf 15301697636) (lf 5838659591) (lf 5838659591)) (lf 69823216607263) (lf 8634112179769926238370) (lf 3211583)) (node (lf 53328528777233) (lf 1646665) (lf 132507057627309) (lf 3309935))) (node (node (node (lf 2483200005) (lf 12080021534) (lf 2483200005) (lf 2483200005)) (lf 15906218125) (lf 132506252353743) (lf 8255135803)) (node (node (lf 7674638256168252850316) (lf 2031808) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12886376600) (lf 1826911) (lf 3473689)) (node (node (lf 1269787) (lf 16912449643) (lf 1269787) (lf 1269787)) (lf 565315) (lf 1612349146651181094) (lf 3457353)) (node (lf 811043) (lf 8560226109437932765320) (lf 110620845065368920025317422) (lf 3219847))) (node (node (node (lf 2617434119) (lf 12080930868) (lf 2617434119) (lf 2617434119)) (lf 16040583343) (lf 5839151123) (lf 139105000063164)) (node (node (lf 15944596496389) (lf 2031683) (lf 15944596496389) (lf 15944596496389)) (lf 68723570860085) (lf 123710025195735) (lf 3178789)) (node (lf 1286173) (lf 13490495621) (lf 136904835915977) (lf 3539287)) (node (lf 1026915284114751620) (lf 1679437) (lf 62129856946225) (lf 9663922192))) (node (node (node (lf 1677795333) (lf 16107044899) (lf 1677795333) (lf 1677795333)) (lf 1080961229026328720) (lf 1540282755446358038) (lf 1148553160883421374)) (node (node (lf 6641530511650192507012) (lf 125358687682646) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 139101174472885) (lf 1585320401457348688) (lf 3309873)) (node (lf 846763051944411276) (lf 98531217785703672605851654) (lf 2056427) (lf 3375461)) (node (lf 162730942447652) (lf 6376005711) (lf 1085498367650955440) (lf 98966247473176)))) (node (node (node (node (lf 1335431) (lf 109961632350236) (lf 1335431) (lf 1335431)) (lf 7315267629) (lf 62128917192783) (lf 16712130775)) (node (node (lf 1171471) (lf 138550545711156) (lf 1171471) (lf 1171471)) (lf 12148056213) (lf 14698569883) (lf 3211535)) (node (node (lf 1253401) (lf 138553766936676) (lf 1253401) (lf 1253401)) (lf 105565935583406) (lf 1603340847750594596) (lf 3547567)) (node (lf 106113677893785) (lf 12101424440460528091144) (lf 139104127393965) (lf 3441009))) (node (node (node (lf 11074084997) (lf 13422362654) (lf 11074084997) (lf 11074084997)) (lf 4228259887) (lf 114912724066449) (lf 17114816731)) (node (node (lf 1543675923) (lf 13423370312) (lf 1543675923) (lf 1543675923)) (lf 4228358203) (lf 53332690001999) (lf 3277083)) (node (node (lf 50029859659795) (lf 16644964464) (lf 50029859659795) (lf 50029859659795)) (lf 1614019) (lf 128108608413863) (lf 3195211)) (node (lf 1859747) (lf 876621) (lf 132507192058063) (lf 3441021))) (node (node (node (lf 10134560903) (lf 1597603) (lf 10134560903) (lf 10134560903)) (lf 7583703087) (lf 1728659) (lf 2089087)) (node (node (lf 10182728842672787832836) (lf 17047249022) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 68723570810909) (lf 140202833862863) (lf 3424553)) (node (lf 51131384602653) (lf 15369543813) (lf 136905372803273) (lf 3244381)) (node (lf 6912598055) (lf 6241755205) (lf 1657386792662171696) (lf 9664225296))) (node (node (node (lf 40133852274697) (lf 16912449571) (lf 40133852274697) (lf 40133852274697)) (lf 3557187603) (lf 122609976533143) (lf 3195139)) (node (node (lf 47830433718291) (lf 131955757547606) (lf 47830433718291) (lf 47830433718291)) (lf 103915996946589) (lf 1585320401457250336) (lf 3424565)) (node (lf 86441664369572614550798358) (lf 113812943986823) (lf 62129722662957) (lf 3506533)) (node (lf 385069) (lf 7449731087) (lf 1007667) (lf 109961363914776)))) (node (node (node (node (lf 873787397950718084) (lf 126454307012636) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879686309) (lf 62128917192777) (lf 16712130793)) (node (node (lf 9961593105863934074886) (lf 13423345736) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 170428463464470) (lf 53332555816989) (lf 3358995)) (node (node (lf 10330320810210796666888) (lf 131956831289446) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12953575601) (lf 128108474179749) (lf 3342661)) (node (lf 123708011454621) (lf 1477224663142137864) (lf 1957999) (lf 3539313))) (node (node (node (lf 11074183301) (lf 15435874334) (lf 11074183301) (lf 11074183301)) (lf 7449468967) (lf 132506252353737) (lf 68727732019261)) (node (node (lf 12013707411) (lf 15033983072) (lf 12013707411) (lf 12013707411)) (lf 12819341499) (lf 53332689936415) (lf 3490077)) (node (node (lf 10404369013426501148690) (lf 17047683198) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1613893) (lf 9076843046387410583718) (lf 3342667)) (node (lf 3557072901) (lf 1794253) (lf 132507191861423) (lf 3359103))) (node (node (node (lf 13355835527) (lf 14362632278) (lf 13355835527) (lf 13355835527)) (lf 106114751783057) (lf 1720468) (lf 1720444884831944766)) (node (node (lf 12147925139) (lf 126457259802696) (lf 12147925139) (lf 12147925139)) (lf 106115557187765) (lf 1144037465621479638) (lf 3162411)) (node (lf 85837127663781805736280084) (lf 56630151028807) (lf 1925227) (lf 3375457)) (node (lf 6912598055) (lf 15906513101) (lf 1657386792527724592) (lf 125353990062096))) (node (node (node (lf 84122371432583) (lf 12886376500) (lf 84122371432583) (lf 84122371432583)) (lf 837768498751226002) (lf 1108007568553951382) (lf 3293443)) (node (node (lf 1677910023) (lf 125359358771296) (lf 1677910023) (lf 1677910023)) (lf 7084401006900703232156) (lf 15101313184) (lf 3359031)) (node (lf 18144022470681) (lf 127008023109831) (lf 68726792429613) (lf 3424615)) (node (lf 1417379) (lf 16040730831) (lf 1666398938913718322) (lf 126454038577176)))) (node (node (node (node (lf 2483101701) (lf 16644276252) (lf 2483101701) (lf 2483101701)) (lf 11611185293) (lf 101553901283135817486237712) (lf 8389615707)) (node (node (lf 113261375774854) (lf 15436611686) (lf 113261375774854) (lf 113261375774854)) (lf 12953493657) (lf 68725987057693) (lf 3277077)) (node (node (lf 1261025489527668744) (lf 16107044971) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 106115557105825) (lf 1062975421309026468) (lf 3342663)) (node (lf 864779649611399312) (lf 128107132035269) (lf 69826572574799) (lf 3539315))) (node (node (node (lf 1543577607) (lf 2031646) (lf 1543577607) (lf 1543577607)) (lf 16040468655) (lf 8855446076609906966728) (lf 1711436586065559612)) (node (node (lf 1220629) (lf 15436636262) (lf 1220629) (lf 1220629)) (lf 12550824091) (lf 69825364418639) (lf 3440927)) (node (lf 119857237680274) (lf 11953940561512599404548) (lf 136904835916005) (lf 3408215)) (node (lf 88255274414894044026257412) (lf 1925327) (lf 8855513644349823500462) (lf 3473791))) (node (node (node (lf 1122313) (lf 15435874339) (lf 1122313) (lf 1122313)) (lf 132504104607917) (lf 1761367) (lf 1148555360443678942)) (node (node (lf 99516339626117) (lf 16644636744) (lf 99516339626117) (lf 99516339626117)) (lf 139100906021045) (lf 1843297) (lf 3309867)) (node (lf 103914654638229) (lf 56630687948871) (lf 1007723) (lf 3490145)) (node (lf 3288653861) (lf 15906480269) (lf 132507057856689) (lf 85772107743256))) (node (node (node (lf 110511187370117) (lf 117659824472116) (lf 110511187370117) (lf 110511187370117)) (lf 1387141674136125460) (lf 6376104027) (lf 3449251)) (node (node (lf 5838659603) (lf 16644833376) (lf 5838659603) (lf 5838659603)) (lf 69823216705567) (lf 1859683) (lf 3506487)) (node (lf 53328528793625) (lf 7896134315035445444742) (lf 132507057823949) (lf 3309933)) (node (lf 1532079) (lf 13893165199) (lf 2056419) (lf 16644243480))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d6a49dc35908c9 0x13ac49ec6a50f46 0x250630e8656927f 0xc341034943860a) (w 0x17b432b49458616 0x1da63d68768928f 0x1cf423549498f1a 0x4744a5c6a10d0e)) (q (w 0xf74045494d8966 0x2546259846a929f 0x254e30984d308e5 0x1c844aac7b90e79) (w 0xa624acc46b12af 0x1de437f85290be6 0x1d0c3a286810d06 0xd640e9846b0d03))) (q (q (w 0x25763dc86f692b7 0x46414b895f8d42 0x12e44a1496184d6 0x25963d687aa92c7) (w 0x25a631d89678eb2 0x15d424d896b89d6 0x184033800292db 0xc0c0e6829492df)) (q (w 0x19c433986db03e6 0x166432a49718006 0x23404d80a492e7 0x180432f4975878a) (w 0xe41a849778bfa 0x191422a84570afa 0x4f24bcc44d0c56 0x5120aec15d016a)))) (q (q (q (w 0x2554350497b8576 0x25fe08e897d88ce 0x17bc14b498180de 0x1ef437f89838cae) (w 0x1d043a2867f0d06 0x26162fa84668cff 0x19144c3c60108ad 0x262e13582969313)) (q (w 0x18a4322498d820a 0x26463098476931f 0x1ea44c9c7b90f6d 0x265e0828468932b) (w 0x11d623a85fd08f5 0x116223dc4cb06d6 0x1e324ccc0e5068e 0x173431d899b92ca))) (q (q (w 0x267e064827e933b 0x22424a8c0f512a1 0x19124d0c88f131e 0x140429249a38bf2) (w 0x1d643d686b2934b 0x269e31486488d67 0x1ad637787a30d69 0x269a4d4c7a70e5d)) (q (w 0x1ee43ab49ab85ce 0x17da4d7c7b7135b 0x1bba3ccc6870f32 0x1e4c3a146ef8f46) (w 0x257437549b18ef2 0x1fd42a687fe9367 0x26b439e49b58fde 0x1d7a4d6c4650e7b))))) (q (q (q (q (w 0x26de276875f8ec2 0x121624282b5026d 0x26e633e86ed0501 0x194a4ddc37108f1) (w 0x26fe23289bd8bda 0x191a4e0c34108a9 0x1ee43d449c38c52 0x271e1a0845c938b)) (q (w 0x13f24e4c6f70529 0x15a432549cb886e 0x182c30788f4939b 0x27463dc878a939f) (w 0x15f432649d38ee6 0x1a0e34186b693ab 0xecc36f87550e69 0x35c00b46b783e6))) (q (q (w 0xfb41f789be93af 0x26fe1b9801687df 0x1b824ecc2e70c91 0x115a370c1f30cf6) (w 0x17cc28849db8896 0x277e179864893bb 0x27861d483d50755 0x5a4f1c7ad0dd9)) (q (w 0x1932464c86d1192 0x1d8437949e58b06 0x27a606a845c93cf 0x226a4dfc331137d) (w 0x19324f5c191031e 0x1ee43b949ed8ad2 0x195a4f8c76713df 0x18ac24949f38c46)))) (q (q (q (w 0x1b7e36f81f293eb 0x17544e8c9d10f6d 0x119a4fcc65913ef 0x20b400b49fb928e) (w 0x127c0ad482d904a 0x1a1c37b829893fb 0x1eba500c6eb13ff 0x18fc13f86ef8dde)) (q (w 0x280e064849f059e 0x275a502c7a30f5d 0x127c31f49d781ca 0x28262258476940f) (w 0x282e37687ad0d99 0x1f82506c3450a39 0x26a43c04a0f8966 0x1e8c3a049a98766))) (q (q (w 0x284623287bd0e83 0x1c92509c2a10fd1 0x28563ad87258f46 0x197a50bc4ef072a) (w 0x1e8c37d4a198c52 0xa5450dc7bd0df7 0x4143f04a1d8cae 0x28864b187e0943f)) (q (w 0x19c2511c0710f89 0x289600186db0f42 0x146428e82210b25 0x28a61788206944f) (w 0x1b3e3c787a30d9d 0x139a16fc2df1451 0x1eac31f496992d2 0x259c31f4a298cfa)))))) (q (q (q (q (q (w 0x9f2516c4f11457 0x1e843984a2f84d6 0x28ce25884649463 0xa5251ac5890a31) (w 0xbd41034a3784d6 0x6e428842e185c2 0x28e64d7865685eb 0x139a33cc67b0cf1)) (q (w 0x1d843a2467b8ebe 0x79a51dc6ff0e8b 0xc1450e4a3d8372 0x28fe30e84b9143b) (w 0x13aa520c96709e1 0xb0c19149ad935a 0x291620b84f09487 0x1782523ca2b09d5))) (q (q (w 0x11aa524c5e70436 0x183430c4a4b9476 0x1652297c52f149b 0x7722f0c5e11492) (w 0x18c4103423d847a 0x294607d846a949f 0x20a2529ca3b0531 0x3d44a64a5582fe)) (q (w 0x295e52a8829129b 0x1ca252cc9650d45 0x1a1435547298ec2 0x296e20e84ee8d57) (w 0x297633986710005 0x47a343c6871391 0xf5c2ca493f927e 0x4722cac5e30bce)))) (q (q (q (w 0x1cc1c949c980da 0x2986370878894bf 0x18ea531c0e90231 0x1a1436a4a6587a2) (w 0x299e34287008dab 0x105c1ca4a69852a 0x1bd2536c07314d7 0x28940f946858d0a)) (q (w 0x289650a84f08deb 0x7ca537c4170719 0x17cc14a46db8db6 0x29ce2f6863a94e3) (w 0xeca53ac5eb0a19 0xb5c10347318e62 0xbbc16e820685af 0x1e463c9879094ef))) (q (q (w 0x13c42eb8a798eba 0x105c5128a6a94f7 0x29fe50a838c94fb 0x2a0637687ad0d45) (w 0x1c9a541c7690d99 0x2a1635387278f26 0x20ba05dc0bb04ed 0x24f42784a8782fe)) (q (w 0x19c44b74a89823e 0x3cc14d46718ce6 0x25be0c2880a8ce7 0xa545c95f0239) (w 0x19ca335c66d0cd6 0x1e4c368466d860a 0x13aa546c6a70da3 0x294c2344a8f830a))))) (q (q (q (q (w 0x2a4e07d826b1523 0x472527c567149d 0x5fc4a64a9581ee 0x1a963d186a4929b) (w 0x8f254bc6290cc1 0x17bc329423d8356 0x2a6e54082809533 0x9ac14c4a9d823e)) (q (w 0x2a8605f8456953f 0x29fe20b8a7f09dd 0x11a2551c34f0a39 0x1cc08e4aa58bea) (w 0x2aa6065811e954f 0x27fa555c1b903d1 0x17c0544aad81e6 0x9fc2f7863e955f))) (q (q (w 0x19f437687ab1563 0x90e121809e8cfb 0x1bb635489e704fd 0x1eae235873d09dd) (w 0x20ba4f3ca850239 0xd3c22e4ab381ea 0x2ade0398aaa956b 0x2ac255cc4b3104d)) (q (w 0x21da558c7b30de6 0x1c8255dc2a3054a 0xf6421f4abd8f72 0x1b2a21fc0a90146) (w 0x1bde37b8abf8f72 0x115a560c1051051 0xa944544ac3889e 0x2b1e2b5863a958b)))) (q (q (q (w 0x1822564c2a51051 0x18f2565c2c1057e 0x22aa566c573059a 0x1cf42734acf854a) (w 0x2b4e167880a95a3 0x173a16bc2e305ad 0x93c56ac65313a2 0x26cc13f4ad78b42)) (q (w 0x14741ed851a95b3 0x2b7619b845c95b7 0x116256fc6cf03d5 0x1ee43b34ae18896) (w 0x2b962f9850e95c7 0xf5c2f14ae78502 0x2a3408f4ae98bce 0x2bb603981ea95d7))) (q (q (w 0x11a4577c5f10a49 0x2bce05f811695e3 0xe9257ac5990ca5 0x4b435b4af78872) (w 0x2b8c3db4af98256 0x27de4fb86528f6f 0x14da571c7a30f79 0x2bee306853f0a0a)) (q (w 0x81a57ec08702d1 0x28143b54aff8b76 0x2c062658472940b 0x2c0e22884c708e5) (w 0x1f4a582c44b08f1 0xb5a583c07300da 0x81a16bc2e71252 0x45a584c2d905d2))))))) (q (q (q (q (q (q (w 0x27143b941178d56 0x14042b585270c7a 0x2c2e1fe85c0938b 0x1e3a4ebc33113ad) (w 0x2c363bb85cf0f46 0x149a587c78b0ba9 0x16642b58b0d961a 0x130c4a14b118a02)) (q (w 0xa742fa846c9627 0xa7258ac6fd0e86 0x1ef437e865b0bde 0x1ddc3bc87a30f26) (w 0x2c662f58524962f 0xc1408284c31629 0x17cc380829c962b 0x2c5c3e185270e1e))) (q (q (w 0xc1408284c31626 0x1c0621584fc853b 0x143a3b5c7a30ed5 0x15dc0da8641140a) (w 0x236c2a78920940b 0x2c6e3b0876e962f 0x27da571cae30eed 0x1d0c23249f78c3a)) (q (w 0x1de63c98778963b 0x13ea502c2d11409 0x13da58fc4270996 0x2afc3b94b21898e) (w 0x24404986f4957f 0x5bc0b8812b0252 0x15ac31e409382f2 0x2c8e1a9853a82f3)))) (q (q (q (w 0x11723b6c7930ed9 0xd4c29b4b258062 0xcdc2884b278396 0x90402c81dc9653) (w 0x2cb62be86469657 0x2cbe477835911b9 0x175a598c0530a6d 0x1982599c63b1336)) (q (w 0x184429d8b358bfe 0x2ce620d8396966f 0xa59dc3d709f9 0x184429946798cf2) (w 0x2cfe2638474967b 0xa72599c61d1665 0x165c330429d8b32 0x2d0e28085269683))) (q (q (w 0x5a24c8c4cd1321 0x14042944b458066 0x94c3fe4b4786b2 0x293c33047c58f8a) (w 0x1f7412989309693 0x2c6e58d86a88fbb 0x2d2e46e82530fa5 0x1dce3b98abd0725)) (q (w 0x1dda55ecae30cb1 0xb6c10347778f46 0x130c41347a385d6 0x2d3e2828530969b) (w 0x8a25a8c5051219 0x2062b481b10102 0x1f345a9c2531149 0x1b0e38786c296ab))))) (q (q (q (q (w 0x19525abc5150c89 0x16d45274b598c3a 0x198a5adc6670cc6 0x17bc30d829705f2) (w 0xecc518871296bb 0x2d7e2ff851e9463 0x199633285f90ccd 0x71a333c105106d)) (q (w 0x253a5b0c033043e 0x154121494f806a 0x90e0d58b2a80ab 0x9da595c1a916c1) (w 0x159c3194277835a 0x170e2b185c28c67 0x16fa1c2c3310709 0xcc41c045bf8ac6))) (q (q (w 0x141e19a85068703 0xd421bfc33106fd 0x6ac0ee4351865e 0xe0e198838283bb) (w 0x16422e0c5630b81 0x15842c945918ac2 0x71e0d481c68b27 0x7220e2c1a90389)) (q (w 0x183c30c41c98352 0x2ee15f80ba96c3 0x15ea15fc5631615 0x15642bc457b8ab2) (w 0xcfe193833e8af3 0xda21b2c32906c9 0xca41b343698652 0x16a62ad85a886cf)))) (q (q (q (w 0x16aa19ec3270679 0x156c2d345ab8ab6 0x140e2ae85028b4f 0x25e20dfc1a1037d) (w 0x12fc1f749798782 0x25d6008897487df 0xa4b8c1a112e1 0x19bc00146778cee)) (q (w 0xe33a80028cdf 0x2c2025c6890095 0x1a6405846758d2e 0x2c634d80b08d13) (w 0x7ca34bc6d703e5 0x1b740f946998db2 0x1a6e39683b283e7 0xeca36bc72f0765))) (q (q (w 0x1cd41d946d98e66 0xece39b83b28dbb 0x121a1f8c73907e1 0x1d2c243472d8e92) (w 0x140e3b28502890f 0x17da397c79b0bed 0x1e742fb47338f3e 0x1aee3dc86ba8bef)) (q (w 0xfc233ac7b90ce9 0x1eb434443f18f72 0x1cb63d6872c8d13 0x1a4a397c7ad0e5d) (w 0x1d8434a46938f26 0x1aa63b086a88d2b 0x12a360c7610d81 0x1d84058404b8ec2)))))) (q (q (q (q (q (w 0x121e3b084868163 0x1a5a35cc70f0d71 0x1e9434d46978f4a 0x19be3d3866e8d37) (w 0x1b5a34cc7a70d31 0x1e8438946d78f4e 0x1c4e3d0871a8e1f 0x7ca001c7850005)) (q (w 0x1e1436c41f38f0a 0x1a463aa86908db3 0x1c52358c7550d61 0x1d5438e47158eaa) (w 0x19de3aa86768e37 0x1a3236ec7550db9 0x1c34374468d8e1a 0xeee1dd80168dd3))) (q (q (w 0x5a199c333002d 0xc9400b432f865e 0xcc61988016864b 0x5a19ac335002d) (w 0x22ec00b43c18782 0x1c7645780168e1b 0x5a39ac895002d 0x231400b4737919e)) (q (w 0x1d2645980168e73 0x5a3a5c8bf002d 0x22dc00b47558fda 0x1d9643d80168ec3) (w 0xf1200bc7d1002d 0x213c1e24015802a 0x2e00583c48f0b 0x1e12008c0110789)))) (q (q (q (w 0x6bc28343c590ca 0x2ee0d680ba8a0f 0xcd2192c84d0649 0x69c2814335835e) (w 0x1c3642e870c8a07 0x1cd238ec8530e39 0x21d439b47359096 0x1ce643487388e6f)) (q (w 0x1d2a3a4c8570e91 0x1f943aa474b90c2 0x1d8642c87608eab 0x5a3b2c8470ec9) (w 0xedc4bc40178f92 0x1e4e00289748f0b 0x144a3cdc1b915cd 0x277413e479d8372))) (q (q (w 0x9b437a479f8372 0xd141d647a184de 0x1e7a3d2c4370a96 0x23223cfc9e30ed2) (w 0x24940058011002a 0x1eb63b4850e8f4f 0x1dac3dccae504f9 0x18f43da87af0d0a)) (q (w 0xa5a3e4c1b90ad6 0x2c4c3e8c7c314ce 0x1fb6082826b060a 0x213e26484cf0021) (w 0x1644432c2250c91 0x11741ed860110f7 0x18ea44ac98908ae 0x25940b781790296))))) (q (q (q (q (w 0x2c4c3e187bb0d86 0x15ac30e84c3060a 0x22ce182898c915f 0x221245bc33708b1) (w 0x297245dc87d06b2 0x119c235844706b6 0x222c2cc8884917f 0x21ee43d8644918b)) (q (w 0x133c467c42709e5 0x11541ed887a92eb 0x2b9e4c7862912f3 0x2632585c1290ce9) (w 0x175a56cc26b15b2 0x1db428746cf8d9e 0x1f2413e85eb0de2 0x20fa589c56b0372))) (q (q (w 0x17bc5894b6381e6 0x3a423c47c98f92 0xdc453688de9627 0x17ac31d4b6586a6) (w 0x2d9e3b489650a1e 0xe5a5b4c417072d 0x8842c84a25944a 0x73c0ea86f496d7)) (q (w 0x2db6314866283ab 0x2dbe12e8257040d 0x149a5b8c0ed14b9 0x2dce280859903a6) (w 0xbf40f381b50dbd 0x27ca5bac3030526 0x10541d94b778956 0x15b41d94b79881e)))) (q (q (q (w 0x2de427785d7096a 0x19e433b8b7516ee 0x464033806101da 0x188c3294b75823e) (w 0x1644301864a96f7 0x2cac04380890522 0x15b42e64b7d82d2 0x2e06300847896ff)) (q (w 0x17245bc84ab16f5 0x195431286e096f7 0x2e0e5bb85c916f2 0x2d0a5c2c0c7023d) (w 0x27342eb4b8783a6 0x47414981ea9713 0x165c253865e9717 0x175432884ee971b))) (q (q (w 0x68c0d081e68ca3 0x2e463558796971f 0x1f45c9c0791191 0x1b543558b8a972b) (w 0x1b743bf857a9717 0x2e5e07b86788af7 0x2e6603380610cf1 0x19e413880ed052d)) (q (w 0x6d40e881cd0dc2 0x2e6e0f681eb0376 0x3b45cec273052d 0x2e7c5cc8b9a973f) (w 0x2e7e25584ea9737 0xa425d0c4d10f4d 0x19225d1c0bf0362 0x89c4a74ba58c5a)))))))) (q (q (q (q (q (q (q (w 0x192c0b4845b16fa 0x2cac148494f81c6 0x253a595c0e302d2 0x1a7a4a7cb2b0c06) (w 0x125c5cf469f8006 0x30433c8b791657 0x2df6030806716ea 0x4725cfc3dd0119)) (q (w 0x6ec19e4ba781e6 0x20a25d4c50d0a1e 0x38c22b4bab860a 0x3b40608118975b) (w 0x2e2c33886da975f 0x2ec60e985288ce3 0x12e432c4bb38a02 0x3941924bb5860a))) (q (q (w 0x253c40f4bb781ae 0x2e6a5dcc175030a 0x29725ddca670daa 0x31c08e8bbd81ee) (w 0x1aa45d78b7516fa 0x103c3988b9b0dfe 0x2de45dd87c3082a 0x3a44c14b759656)) (q (w 0x2df62398479094e 0x2dcc48c861506e2 0x1f0c5ba86cb12ba 0x237c4358bbb0efa) (w 0x248c5958b79082e 0xc1441f4b75918e 0x2dd62258b751737 0x18541b88b9b16f9)))) (q (q (q (w 0x27bc4c98b731232 0x112c3b1875714ce 0x2e2c5d78b9896fb 0x2de43cb8bbb0d56) (w 0x237c5be8b2b16ea 0x231c491886b082e 0x2d965b2847296eb 0xecc2538bbb0e56)) (q (w 0x21ac59584ef0ca2 0x15b422588c71246 0x18542cf890d0bae 0x19462ea85991232) (w 0xeca338c2fd0ce1 0x2ebc3388b771776 0x1d8c3ab86ab1326 0x15b42d0859f0ca2))) (q (q (w 0x21ac2eb85d50ade 0x194648688c71246 0x2464253861516c9 0x1c943af8b7309de) (w 0x1e2c3c7879513de 0x2ee44868b750ca2 0x207a328c5c50896 0x1944338c44b175a)) (q (w 0xdac4a94651926e 0x2d407289be96cb 0x1344249845708e6 0x21b45b289c10f4e) (w 0x26fe30986290896 0x1aac5b1cb630239 0x2dd43cb8b8896eb 0x26fc46f8073082e))))) (q (q (q (q (w 0x112c5dc86510c52 0x39422b46518b8a 0x194632888f0937f 0x14925bac0c10ced) (w 0x1cd25bec5010b32 0x2e260058011002a 0x194632882e7114d 0x1cda5c5c1d10531)) (q (w 0x1cde496800b0022 0x2e66042807d0155 0x2eee0bf81851009 0x216a17fc2ff0cad) (w 0x2efe0d081a70a1e 0x1b825b8c0f716e1 0x2dee5bd8b8305fa 0x2e5a5c1c0f3052d))) (q (q (w 0x47c5d7811d018e 0x9c417e829503c6 0x1f0c3708a670d56 0x9441278b7b16f2) (w 0x2e5e25c883e96f7 0x21ac5958b7b09de 0x4725bdc8c71246 0x20fc079866d03c6)) (q (w 0x2ebe3b18a670d56 0x253e1738193129d 0x1a825bdcbaf16f5 0x2f0632b8baf9326) (w 0x1f0c5e1c6c302dd 0x299c4c98982978b 0x2dea4c1c7630eae 0x253c40f82e71772)))) (q (q (q (w 0x94c3ed88f10896 0x19462e28651114e 0xb9c32889a7126d 0x15ac2864651914e) (w 0xcb445c88cb129f 0x5fc4024b7b864e 0x2f1e30e81789773 0x1a5c169c70305a5)) (q (w 0x1b845bc47038566 0x18ec278861f0566 0x7cc3844bc98c86 0x2102384c2af0612) (w 0x157c3814bcb82fe 0xc8a381c6430c76 0xd41a84bcd85f2 0x38c0b4845b07ba))) (q (q (w 0x2f462af863a979f 0x112c5d64bc99792 0x112c5d6880a97a7 0x2f242e584f097ab) (w 0x2f5e310863e9793 0x184c3344bd98592 0x2f240c2870297b7 0x2f260bf883e8e07)) (q (w 0x20a5eec0bf08b1 0xb240ac81570046 0x2be45bc868d0dc2 0x105435c883f095a) (w 0x13ac27887b5081e 0x248c43582790e06 0x93c129856b118e 0x3045de402384a2)))))) (q (q (q (q (q (w 0x6ec36d811f023a 0x25945b38bd903ca 0x8c3b187590d56 0x231c491886b0ce2) (w 0x24d4486856b11e2 0x2f24128824f0ca2 0x20e24f86708047 0x140406b88b70a19)) (q (w 0xdc41b989191192 0x24da0acc44b1332 0x20fc23984b90c26 0x19c6478844b094e) (w 0xe9405f805f0229 0x3a43d3834108b2 0x2d94239847909a2 0x8a346c9370c26))) (q (q (w 0x194449a88f10106 0x1c0e20b8a7a8047 0x17ac2ce81cf1619 0x56433884ec916f) (w 0x1e343ca87690ebe 0x2e4a338c8f10bae 0xd0422c83a501ae 0xdc423984d10f4e)) (q (w 0x1f6c37088b71232 0x21ac204841d16f2 0x184c4cc88c71246 0xb44338844b16ca) (w 0xacc49b8bd3103e 0x190c31d861f0c3a 0x20fa159c56b11e2 0x1024346867192c6)))) (q (q (q (w 0x1dac3c881590bae 0x1ebc3d886ab1326 0x237c15987b50f52 0x23c42258bc90e06) (w 0x194449a890d0ad6 0x23c449a80830046 0x8cc32a40238ca2 0x165c2f24159845e)) (q (w 0x194605f811e8567 0x1a3612a86970dc5 0x1b8e19e86790e2d 0x297a381c3270052) (w 0x143a45bc329064e 0x3cc420455d8aba 0x95437483b295f3 0x8bc116829a8dd3))) (q (q (w 0x2e4e0dd81e8961b 0x2f425dec22f0529 0x6840f44bd18ab2 0x8343214bdf8346) (w 0x2f8e2d685e497c3 0x14a2068c69f01a1 0x8b45a140498092 0x11c024469f8466)) (q (w 0x1261e4833c808f 0x179a5f2c2f90529 0x14042864be78b5a 0x2fae03981e897d3) (w 0xb9c14886030c91 0x157c2ad86528c07 0x8bc11881708abf 0x2fb62d686648463))))) (q (q (q (q (w 0x2fbe3328597170d 0x15725f8c0730729 0x83431e455d8ab2 0x29d431e4bf38aee) (w 0x2fd6205839494eb 0xe5a5fbc03b065d 0x18454a4bf98832 0x9e01381e8952b)) (q (w 0x2c00a80110e19 0x2f861078be097f7 0x2ff60dd806703d9 0x7aa5ffc44b1375) (w 0x7b2600c6a70da2 0xb5a601c11f151a 0x14e216bc2e710e2 0x116a602c6130b5a))) (q (q (w 0x2fda603c44b01c6 0x129c23a4bf78352 0x2e264518b889813 0x302607483531811) (w 0x1952605c7830b4d 0x3cc14c4c0d8c4a 0xbc42c289c2981f 0x304e00a83309823)) (q (w 0x15e636e877f0af1 0x1dfe1b487130e61 0xe5a60ac17f1061 0x14c260bc4ef142a) (w 0xdc42d6847d0c0a 0x2e4c52e447d8a8a 0x19a25c9c2930db6 0x11f429882430bfe)))) (q (q (q (w 0xdc430a85ad180a 0x1aac3288ae08487 0x13bc60b8763066e 0x1946347809688fb) (w 0x279a347c10f0559 0xcdc41f839701e6 0x127c270881f180e 0x106420886e8980b)) (q (w 0x1d6c5f08b0d09e2 0x1a84352896512ba 0x12b425b811d0d46 0x231c491883f01e6) (w 0x1cc60288df00e6 0x25145ad46e991be 0x15a45f18918961b 0x13c431d81d30812))) (q (q (w 0x1b443ad8b5d03d6 0x1a9c352896512ba 0x2d6e08e86a30d42 0x74c0e883390efd) (w 0x1c9c0f58397072a 0x12dc08e86a70da2 0x1dfe03980f3095a 0x2e1c5f0cabf03d5)) (q (w 0x165c2d6891903a6 0x1dfc2708b5a97c7 0x248c374883f01e6 0x237c039890d118e) (w 0x184c2538b0d04be 0x21b4492893711e2 0x1386011892f0d1e 0x2c342708c111269))))))) (q (q (q (q (q (q (w 0x184c492886d094e 0x24bc347893711e2 0x1c9c1cb44e18046 0x47420c86e98d4e) (w 0x20fc0c980f30fb6 0xb946038bcf066e 0x237c24f881f0896 0x143c2f586408eff)) (q (w 0x1da4107820b041a 0x4c436b4b5b92ca 0x95417d86e502de 0x102c2088b5b0d1a) (w 0x1d6c11884e90832 0x1a8c35086a50d76 0x1dfc41f80f3023a 0x2434463892310d6))) (q (q (w 0x2d22098c8df00e6 0x8c612f8259128a 0x18bc3d383770a75 0x2c3432f85870bfe) (w 0x1b96309892510da 0x19845a4c60108a9 0x1e9c2c383db128a 0x179437284d109a6)) (q (w 0x72c0e984091232 0x1b443ad81eb09d2 0x2f8c11886a70d4a 0x2d8c43689250c26) (w 0x1cc48681310efe 0x24d2098c92f11be 0x24dc27081311356 0x4c6347802311e2)))) (q (q (q (w 0x74c2888a8303d1 0x2e5c09844e18a02 0x10640c987da8d4b 0x112c23e82e5179e) (w 0x11f646f849f103e 0x15dc11c82fd1725 0x18ec329894101da 0x25944c98a95023a)) (q (w 0x1d643ab86ab0daa 0x1a9423e84eb0ec6 0x231c491886b0c3a 0x1cc486868f11e2) (w 0x47223ec13111be 0x20fc18280f31782 0x1b9603986490c36 0x169a3adc1d303d1))) (q (q (w 0x25c32d86910f0e 0x10c0e981cd0bde 0x264c0b8866d052e 0x47435086bb12ba) (w 0x1b92021c30501e6 0x11f449a82e70d4a 0x25e34788df0262 0xaca098c5450485)) (q (w 0x1e9a121cb870ad2 0x1adc2d9862f078e 0xbec18086650cc6 0x231c491886b05f2) (w 0x89c18c80aa8567 0x2e1c2cb86650bca 0xa6c23ec6fd0ef2 0x3cc25684b70566))))) (q (q (q (q (w 0x1b43ed843b107e 0x2c3412f820900be 0x24bc4368925094e 0x2a2c14d469183a6) (w 0x12b425b82b30d4b 0x824348883f01e6 0x21b44928613161a 0x24dc098891903a6)) (q (w 0x2e5c478892f094e 0x25c3478023121a 0x2e1c1f585288567 0x1bd2256c1d30a02) (w 0xa6c13882730602 0x11f4348c0f3181e 0x18403687db0876 0x248c435805f00ce))) (q (q (w 0x74c12f8209118e 0x24bc4368925161a 0x7a41348ba288fb 0x1aac36a8c0f022a) (w 0x1a9235dc0f314ce 0x2e1c2cb866505f2 0x3cc23e86bb0efa 0x24943098b0d05c6)) (q (w 0x4c448c81d310da 0x2ba2098c83f125e 0x143a171c5450b5a 0x1a440da81e7041e) (w 0x1dd453386d50ed2 0x121c2fb447d8efa 0x112430f8495025e 0x19bc36b893504e6)))) (q (q (q (w 0xd942f287190b06 0x2e1c29484ad0b2e 0x231c491886b08fa 0x4be0e98501078e) (w 0x1f6c13182e31232 0xe1c033806100da 0x8c41714365885a 0xd8402542e38b5a)) (q (w 0x9340dd812f012a 0x1dec36a81eb03d2 0x74c07984ad0efa 0x16a40da8a60812b) (w 0x2e1c0f482710602 0x27bc3688c0f0536 0x3cc35086a712ba 0x47404a812f83a6))) (q (q (w 0x10b41b282e31232 0x134c41f87a701e6 0x24dc309813109a2 0x2494491886b10da) (w 0x8c49788f1121a 0xacc04b83870d1e 0x4c64c98670812b 0x25944f782430c75)) (q (w 0x20c27587590eae 0x1e4c46442438c3a 0x19242c280d70c56 0x2eb4492864d08ae) (w 0xd8649a82e71382 0xd962f385970ca5 0x24643ab85451326 0x1874041824309d6)))))) (q (q (q (q (q (w 0x4744af866c8107 0x20c1b0424381e6 0x98c478844b1332 0x254159890d0876) (w 0x1b43ed868f00be 0x20e04b8023125e 0x14e42f785970cb5 0x25744c981cb052e)) (q (w 0x20fc35083050486 0x112c23c80e9023a 0x1e9a1b0c3710c2a 0xd8223ec423085a) (w 0x90c41f43618a8a 0xd8448c848783a6 0x24bc04b82b30106 0x8e04a88f10046))) (q (q (w 0x19b4041ca1b12c5 0x8e5e48022812b 0x191a04bc0d708ad 0x25c08642b38c5a) (w 0x112c23b847300b6 0xd86011810f0c1e 0x432338c073112d 0x1a3e23b847300b6)) (q (w 0x12e4348c61d148d 0x1b960088bf68d77 0x14ca38cc00b06a1 0x150c2d6865f0bfe) (w 0x197c2ff85308eff 0x150c3bf85ad0a5e 0x1e1e533877c8eff 0x1e4e25a84ab0db9)))) (q (q (q (w 0x298625a84ab0e61 0x1442343c6870d95 0x6840d38bdf1506 0x24b400a87369507) (w 0x2a2e22584548e6f 0x4ba586c3531625 0x1a8444f89ef095a 0x3cc5b0811d0a86)) (q (w 0x228442485c51052 0x102c0218828825f 0x2a2c19b8c170832 0x22740978897094e) (w 0xd8433885c50046 0x74c5f085288087 0x1aa408a412f8a02 0x4725adc6ff1627))) (q (q (w 0x2d8e0f58a8d951a 0x2e4e5458337182d 0x175a5cbc5ab0b9d 0x10c4524ba38ad6) (w 0x105c2538b928087 0x19c444b83610086 0x97c12c82068087 0x159c32f892c86c3)) (q (w 0x2ab435046718ac6 0x2e4e49e84ee955b 0xa840214bc1823e 0xa8452a40438046) (w 0x10e021802317bf 0x2f861b583731825 0x248400a80110e71 0x175c53c84ec97c7))))) (q (q (q (q (w 0x3016225899897ef 0x14dc298824503b9 0x4be129812e848b 0x1162603c5650a0d) (w 0x10745fb4c1181ae 0x304e4e0887a97ef 0x306630c854f0c52 0xe9406b80790e69)) (q (w 0x2e241a0842f08b2 0x2d94602847309a2 0x3044198442f8896 0x301422583730732) (w 0x1f345a98bf68733 0xe64239842f094e 0x22945ea856b093e 0x112c44e884b1152))) (q (q (w 0x112c60c860f0a9e 0x16fa1ccc60f0c32 0xe64011442f848e 0xb0c4e643998086) (w 0x299c336882897ab 0x227c0e98b730efa 0x2fde44e88ab114a 0x2fda60cc7870535)) (q (w 0x18642a785470732 0x10e01180430c1e 0x143c5a181df0b9d 0x114c19943998f22) (w 0x13ac4d7865297ef 0x8c1508042935f 0x5a2021c02317be 0x160c4c74bdf8112)))) (q (q (q (w 0x307630586189837 0x17f4324828d08ad 0x226260fc6190bf2 0x3cc41840438086) (w 0x308e37b81e89843 0x8e01182a10085 0x1432021c06f17f1 0xd4c2394bf98aea)) (q (w 0x309e1ed8350984b 0x22b2614c7810b51 0x30ae1948327071a 0x11ca25bc4b709dd) (w 0x165c2934c2d89a2 0x14be2978532985f 0x30ce3058c318a62 0x14b461ac3fd0701))) (q (q (w 0xfec237837e986f 0x127c4b5446f80b6 0x108427d4c39830a 0x166430e899c9877) (w 0x166430e8ad4987b 0x182c2df866095ab 0x22be08288ae987f 0x8c2620c57d0c89)) (q (w 0x197a621c6110b5a 0x1445984c45986e 0x311e4b384ec9663 0x119a624c5ed08cd) (w 0x16fa39ec4eb0e7a 0xcca625c3fd0a5a 0xfec1c0407b80f6 0x114c626c47908ee))))))))) (q (q (q (q (q (q (q (q (w 0x166432c4c4f8c1e 0xec28b81c698a3 0x314e2f6873c8a2f 0x29043214c55948e) (w 0x16040e0851a9483 0x315e282851a8383 0x316629f85050a31 0xd642354c5b8ad2)) (q (w 0x317e17689a698bb 0x30c251cca3909d5 0x3186306853f0a0a 0x22fc07780f90cf1) (w 0xfc2631c7310766 0x25542cf835507de 0x26c429243ef9326 0x253e280894e87e3))) (q (q (w 0x1732632c9b10a51 0x27462cc8af513a2 0x1152633c60b16d9 0x27bc5784c69868a) (w 0x1c841ca4af192aa 0x31b6571865498d7 0x1cf2637c5010a1d 0x12542548c71888a)) (q (w 0x31d621084f298e7 0x3ec2344c778996 0x31ee282860898f3 0x31f622a803908ad) (w 0x46263fc19b09ed 0x5fc4154c818192 0x2ede5db84569907 0x3216261867f08d9)))) (q (q (q (w 0x115c643c0b50649 0x22f2247c48f18fa 0x105c46185431762 0xcb41938329071a) (w 0x3182644c7790e4e 0x36c6434c8b8b2e 0x32360c08a5a990f 0x414259817b0e79)) (q (w 0x324621b84f2991f 0x324e070834708b9 0x29be193832914dd 0x184c5ae80f31055) (w 0x265a5aec61d119a 0x14c24cbc32b0652 0xdb630885b906da 0x325630885ad0cbd))) (q (q (w 0x4145e1cbc30e8d 0x32124cbc9970966 0x3216082832b0652 0xcac1948bc308d9) (w 0x325e26786649787 0x2c1924c998b66 0x32762138c9b802a 0xbd264fc61508f1)) (q (w 0x712650c32d064e 0xbb43264ca38442 0x26ee30a89ba994b 0x329e19683291761) (w 0x3272654c2ed0c91 0xd1422c4c9d8862 0x18a417586469957 0xaec3244cad8b16))))) (q (q (q (q (w 0x32be3148c5f0282 0x32c605a80e10649 0x31f4300897b0c91 0x151c45e497b864a) (w 0xcac30d87989967 0x10a427d4cb5865a 0x32e63428770996f 0x123c4bd4cbb8502)) (q (w 0x11dc1fd847892f7 0x32fe3078476997b 0x55a660c54f1839 0x2e0a35ac27f0d6a) (w 0x299c4c64cc384d6 0x414261846d0e8e 0x20ac18289db1162 0x233444982a110f2))) (q (q (w 0xcac19486490c52 0xbb40a04cc5816a 0x151c52641418576 0x332636681ec998f) (w 0x25ec66281411125 0x1ad20a0c8c7091e 0x1ad613582cf0192 0x21e44bdc2a11125)) (q (w 0x127c09386b5198b 0x203445a81851196 0x115c05e813e8d6b 0x1ad635a87eb190e) (w 0x231c643c2a51125 0x1bc43b685109997 0x333e65388bc999b 0x31e43a18727116d)))) (q (q (q (w 0x328245bc32b0652 0x297c43c87230ed2 0xc9c19488b70046 0xd3c1a388ad1172) (w 0x1fac1928cb108ba 0x231c0a086b51996 0x32fa192c8b5091e 0x321c3f54a5f89a6)) (q (w 0xc9405e845699a3 0x231c24786b51962 0x9ac43c40bd8282 0x2dec46143258e5e) (w 0x1ad64608c9c891f 0x327616082bd0cc5 0xc92658c7270725 0xcac3ba88930542))) (q (q (w 0xc96653861d065a 0x1862669c7450bed 0x335e3068cd58a86 0x2f0a192c325117a) (w 0x29325e1c3050986 0x2dec45e8cd98a7e 0x1e643ba8767194e 0xa8443c826b0e5e)) (q (w 0x232c30e832d0656 0x232c19288c31126 0x330a192c8c70282 0x299c4158cdb860a) (w 0xcb4195826b0e66 0x65c27c4cdd8c3a 0xcac13585f699bf 0x23322fbc61d065a)))))) (q (q (q (q (q (w 0x33864638325183a 0x16b4247c53f091d 0x19842cb8525117a 0x1de414b861b05f2) (w 0x1d0c53387690e5e 0xcac19487470e7e 0x329a671c60b065a 0x31e2672cb7b13e2)) (q (w 0xcac19480fb19c6 0x299c5ae872e99c7 0xcac653877d0eea 0x338c45884cd065a) (w 0x1fac43c826b1196 0x339e05f89da96bb 0x2d7629f8b5d1179 0x22e465081b91975))) (q (q (w 0x338c4588ce716ba 0x50443c826b19c2 0xc944668ccb0fd6 0x231c4bd88c7017a) (w 0x5062258472817b 0x16e239805b08ed 0x151c2838acb0289 0x16c246800d0a9a)) (q (w 0x150c24743258c1e 0x1da44f78ca7117a 0x1cc1c987230e42 0xca42258325115a) (w 0xc9605e83271182 0x4fa247c48d0289 0x16c246845701b2 0x3419287eb0896)))) (q (q (q (w 0x2b2a192c60f017a 0x11540a1834b0a0e 0xde400889db01b2 0x34085847906fa) (w 0x183c225805b091a 0x2334336882a8287 0x1df45338893195e 0x123445e8ca703a6)) (q (w 0x1fac225860f00b6 0x230405e83250286 0xde61ed85908287 0xaec160864b08aa) (w 0x150c29f814503f2 0x112c02d848d0286 0xc9430780bd001a 0x183c225805a8287))) (q (q (w 0x141e36086fe864b 0x420a1c14316c1 0x11e423a83f508a2 0x16430783ab13c2) (w 0x15f428d405180a2 0x16602c847892f7 0x13dc2dd8197061d 0x4f4248865f0cc6)) (q (w 0x2f40068c9d028a 0x65c44949e18c1a 0x224c13383229597 0x16b456584fd0866) (w 0xaec16082bd0cc2 0x51409f81f903fe 0x34460848d109e 0x278605e89e10c1a))))) (q (q (q (q (w 0x252628689490b99 0x22e4456856b082e 0x165c30c853f0a8e 0xc9c63386651196) (w 0x18343bf88c3065a 0x32be2c681c496bb 0x20ac4cb8c8319a1 0x22c40938b5d05f2)) (q (w 0x265e4f088b50286 0x151c4568c891639 0x129c30c832b0652 0x22c44f088b5132e) (w 0x21e24cbc60d0286 0x255c63c45f78bee 0x1fac4f0c0730726 0xc9c19583290546))) (q (q (w 0x1d9c29f8b7a963b 0x232c30e87990c32 0x9ac306832d0656 0x9f4161864896bb) (w 0x1d9c3428cb51907 0x22e40dc82f50ee2 0xcb419386190a7e 0x21e45ae826b0c1a)) (q (w 0x33544614b1d963a 0x233466388ad163a 0x18340a188b1132e 0xa2e145851a932f) (w 0x11742fe85150c31 0x160c1a84b1d9312 0x10c40084b5d8afa 0x13dc27e848d07ea)))) (q (q (q (w 0x32d6037811c9913 0x30fa65dc4090719 0x13740ff82c1057a 0x322424683f5028a) (w 0xaf600684f709fa 0x4fa61fc19b1125 0x13ca09fc48d1596 0x1d0c393813f1976)) (q (w 0xaf461f87eb18f2 0xc9c19588c10652 0x2b2e45888b5001a 0x10be32f842f0cc5) (w 0x2f0c4664c898c16 0x10dc00884911912 0x4fc279842b0842 0x49c46082bd02ea))) (q (q (w 0x2b2c45688b5001a 0x49e458882b020a 0x15342a78ce51185 0x50c09380bc827f) (w 0x74c54940bd932e 0xa8415288790fd6 0x329a093c32b0652 0x49c44942bd8ef2)) (q (w 0xcac1948c78824f 0x11b415e87429527 0x414194832b0966 0x22f40a188b11056) (w 0x9fa05ec0bd132e 0x112c4e0414384d6 0x265e0c48a5a857b 0x112c52dc0d908ad))))))) (q (q (q (q (q (q (w 0x2f0e2ed83229597 0x16a65dc17f09d5 0xa5a665c5f90c02 0x1932283c16f0a0e) (w 0x2f44634cd19676 0x65c1728162817b 0x1ad600886b499c3 0x13ca672c34508b9)) (q (w 0x4464d4ce9899a 0xace2be82b29937 0x1ad621388c10d69 0x32aa64dc8c11935) (w 0x132c64d4ceb889e 0x18bc2494ced898e 0xfdc3324cef8992 0x1cbc37c4cf187ea))) (q (q (w 0x1154300864499e7 0x33de1ea83d719eb 0x33dc64d844d13e9 0x33e663f889293eb) (w 0x2d6a61fcc3f09f9 0x2d6e0798cc300da 0xc14466831d134d 0x20ac40680c916b6)) (q (w 0x224c0ce81970f9e 0x30fc3f584fd02ea 0x22c46718618901b 0x3374466860b099a) (w 0x13cc46588c704d6 0x203661f87eb101a 0x33125adc543199d 0x231a406c8c7101a)))) (q (q (q (w 0xca42924c3f949a 0x330e61f88bd065a 0xa6415280fb0fd5 0x1df453381d31126) (w 0x183c458826b1986 0x22f42cc88c70c32 0x30fe4638cc5187e 0x186461f860b1199)) (q (w 0x2edc2fb88cc987f 0xe3c394844d19de 0x1cc05e83270652 0x16a2fbc80d0812) (w 0x255c1c74bb788a2 0x17dc5db88b118f2 0xc9c195832900e6 0x1faa1c7c80d0812))) (q (q (w 0xe3e456838f19f2 0xe3c30c813f1965 0x22f209fc635118e 0x7ac65381cb0a76) (w 0x1cac39086d513de 0x1f3c12980710722 0xfdc1f988c3115a 0x326c35a84210852)) (q (w 0x10241938329027e 0x2bec5bd413f901a 0x7ac65381cb117a 0x1c8436a876913de) (w 0x1c41c8872b0e46 0x230c45687cf04a6 0x1ad4210842907e6 0x102419383291936))))) (q (q (q (q (w 0x1814249438f8c6a 0xe3c05e813f0bfe 0x124a09fc8c7101a 0x4fc05e85f90bfa) (w 0x4fe40688c7071e 0x2bec29d85ff10f5 0x7ac65381cb117a 0x1cac39086d513de)) (q (w 0x1f3c12980710722 0xfdc1f988c3115a 0x326c35a84210852 0xe3e20483270652) (w 0x2f41c783bd13e9 0x231c09f88cb101a 0x329c4e985d0871f 0x230c3e782530b32))) (q (q (w 0x15a464d86b50852 0x102405e86450926 0x182c30688cd117a 0x232c1c785f90bfa) (w 0x2f640688c7027e 0x233441583051909 0xfd44588c9b0992 0x2f640680bd19da)) (q (w 0x1dec09fc7291855 0x316467b8b7a871f 0x1da44f78ca7117a 0x1c41c887230e42) (w 0x102446383270652 0x10ac45683d707aa 0x10cc3e784311186 0x22d205ec80d017a)))) (q (q (q (w 0xe4639380bd14de 0xe444568547199d 0x2a4c01143918ef2 0x2f445a82a30fd6) (w 0x1da465088790bef 0x22f445c8ca70eea 0xe443a185470a9a 0xe443a185f68d6b)) (q (w 0xe3e1c78ca68723 0x105c1c8853f117a 0x2f445a86b5115a 0x22b420b838e8723) (w 0xe3e05e88b50d6a 0x22e417a813f0edd 0x21e41c788bd0a7e 0x105c19683270722))) (q (q (w 0x2f445a86b5115a 0x4fe5b088b0817b 0x30aa05ec0bd187d 0x22b420b893b12ae) (w 0x114c4dd438f8656 0x91402885368723 0x1462a383710c1e 0x153c5b045f78a0a)) (q (w 0x1dbe05e88c30d6b 0x1864093860d1179 0x230c3b788b10a9e 0x2240554127817a) (w 0x321c45b87ea8edf 0x4fe09f8127115a 0x1cc09f877316b5 0x2f446183270652)))))) (q (q (q (q (q (w 0x49c4568c870fd6 0x49e21185e6817b 0x13ba05ec0bd118d 0xd141d1413f894e) (w 0x1f3e1c084728ee7 0x11da3f5c3451515 0x328c28c480d88a2 0x22de30288b58a3a)) (q (w 0x136245cc0d319d5 0x133432f48cb876e 0x255e10f81c4919b 0xa624e9c07d0749) (w 0xdf45fb49f5930a 0x29be30a847508ee 0xeb41fe80530709 0x18442984a938746))) (q (q (w 0x2dee30a8bfe96b7 0x2fde2d686110a71 0x2ffe17e83030d6d 0x874615c03b0389) (w 0x19142ff851b0a32 0x202a61fc57d13aa 0x543aa4c8585e6 0x321e3fd800b0022)) (q (w 0x326e210842b0021 0x257407d8985052d 0xadc1034ca192aa 0x328e3248645044a) (w 0x2f8e490800b17c5 0x329e05b828704ed 0x9fa659c1771901 0x114461647a18f42)))) (q (q (q (w 0xb3c5034c2d8c26 0x41c5c54a078c3a 0x330e36f86771717 0x16fa109c2130c85) (w 0x9f2662c249080a 0x25944f182cd0426 0x333e1f283668427 0x337603983591299)) (q (w 0x69c0d183590a51 0x6840d18bea99c7 0x2ca6594845a97d7 0x119a676c5690a1d) (w 0x144442d49bd937a 0x33e6036811e99df 0x212267dc0fb0531 0x112c6554cfd8542))) (q (q (w 0x34063028a0c99ff 0x16b4681c611152d 0x2af655e85269a0b 0x341e2cb84a70cc9) (w 0x1b32684ca1b0ca9 0x68c67d47ad8f5a 0x12c43294cfb834a 0x127c2784d0b8c3a)) (q (w 0x33f667e886a9a1b 0x1652617cc2f0cc9 0xff41bf4d0f8b5a 0x2124152886a9a23) (w 0x34562cb85cc9a27 0x1164655833719dd 0x2142677c1a70342 0x1bf43688cef17d6))))) (q (q (q (q (w 0x6940d180fb0532 0x344c3f18281017e 0x6840d2872f0886 0x278c67e8845034e) (w 0x16cc0934cef8ed2 0x21443688bea824f 0x2efc14c854d0dfa 0x9f43f1863701f6)) (q (w 0x6840d281a3054a 0x212460e8cfd108a 0x278c3b4861d10e6 0x33ea31bccef10d6) (w 0x1f8a31bc6370df2 0x146231bc6371a26 0x16b4619487387ae 0x27b616189ec977f))) (q (q (w 0xf7e1ef82270b21 0x320a677c2a50fc5 0x21140d081a50bf2 0x186431b886f19fa) (w 0x1f8c67d86f913c6 0xb0c13e4c83854a 0x345e300845a9a27 0x212268cc0bf15b9)) (q (w 0x1a143be4c839906 0x26e64dc86cc9a37 0x347628789ed04f9 0x347268fc2a51091) (w 0x33ec37c89e30ed2 0x6840d28d1f0fc6 0x21bc67e8845034e 0x33ec67746378c6e)))) (q (q (q (w 0x2124671877d14ce 0x14fc2a6885f10a2 0x18de641863710b6 0x13f2437c5b50f45) (w 0xf2c2524c8387ea 0x18de31b886a99c7 0x14a25dfc543177d 0x1db40f485110716)) (q (w 0x1bac37889ef0da2 0x68e0d381a10346 0xa040d3c33717b9 0x217c03981a31506) (w 0x150c3f1885b10a2 0x2d8415285490a9e 0x6840d288490896 0x18dc42a8cfd108a))) (q (q (w 0x18dc67388548347 0x21140d081a50502 0x171c5c341a599fa 0x151c42d885f18de) (w 0x21540d08b610a9a 0x21440d188670c6e 0x1bac4f78b8f17d6 0x694378876d0da2)) (q (w 0x68468f87e28343 0x68e08483908343 0x6962c184310bd1 0x27921c8c6851a25) (w 0xf741a8463785da 0x211606d84568fc7 0x21aa424cae315e9 0xcb428141a18342)))))))) (q (q (q (q (q (q (q (w 0x140e2258cbe865b 0x30c23bfc6110efd 0x112c52f48518c1a 0x216e305866290ab) (w 0x15ea42fc00d189d 0x1844171457b8ab2 0xfbe25f83ee85c7 0x135e26b83bd09b5)) (q (w 0x136e29a85fb0a71 0xb8a04bc44f012d 0x152461f42e38772 0xfbe20683ee8a6b) (w 0x2dd217ac50105e9 0x1b9229cc1a1018e 0x261c4ef46e5802a 0x288c3f7486781c6))) (q (q (w 0xf7c0b4486b960e 0x1bd2511c64d13bf 0x8bc15780af008e 0xa640f3828104fa) (w 0x299c36a8685146e 0x1bd60d081d304d6 0x1bd40f3820d04f9 0x74c13586d50d0a)) (q (w 0x8e434381e6841b 0x1a1e5c381d30d3e 0xa402380af0ced 0x257414085110532) (w 0x1b3436589e30ed2 0x6e428080bd04d6 0xa02023c1a103a6 0x9ac342820d003a)))) (q (q (q (w 0xf4419e420d817a 0x144428780210716 0x11c0f4820d0ee2 0x74c29486df0e2a) (w 0x6e413586870a02 0x1a7e0d08b870ab6 0x112631384490e65 0x189e398870f0679)) (q (w 0x112437146f587a2 0xf44107869f0dea 0x1dc4288850f0716 0x156c25680bd041a) (w 0x7a402081e7170e 0x68428081d30a52 0x8360de82808083 0xe2e2c282610bd1))) (q (q (w 0xa62224c4b31051 0x1c0a246e383a6 0xf6c32646f582ce 0x39414683510e2b) (w 0x2264225845708aa 0x13cc20483948e67 0x256c3bd84a70e52 0xd640e980fb168e)) (q (w 0x295c44d4a5f80e6 0x1ccc1ac889d14be 0x1cc2a1889f0a92 0xa8c3f4854f112e) (w 0x25544fa4733983e 0x10e427e4a5792ba 0x111c077846894bf 0x33341404a8386b2))))) (q (q (q (q (w 0xabc1588294960f 0x29c653885268563 0x29025bac233045e 0x14925c7c4170ad6) (w 0x3ec08d452586b2 0x2fae4848bfa97bb 0xbc62c282f10c99 0x47c08e80af0e05)) (q (w 0x3bc23340af8342 0x307e0cb84fc97f7 0x1d4c2624c31886e 0xd6423444c58dae) (w 0xce42b6850c8ea7 0x1e1c14c4c3f8be2 0x9cc14c4c4f968e 0x82c0df4cbf81fe))) (q (q (w 0x12e425988f4837f 0x20c42588842999b 0xc144fd4ccd999a 0x2bfa677c1050986) (w 0x2bfe308853b0ac6 0x1e6a641cc8309ed 0x15bc35b4cfb8ed2 0x684288850f07a2)) (q (w 0x18541b88b0299fb 0xc14082829a9a27 0x274e1a389d29a3b 0x347e31184bb0ca5) (w 0x348607a84bd08cd 0x1ada691c71f06cd 0x34960d084bb097e 0x349e21984290015)))) (q (q (q (w 0x13aa694c60508b5 0x24a695c4ef0796 0x6840ea40938342 0x19ae0d0866a83ab) (w 0x19ba001c1a10005 0x68433c466f8342 0x29760d08a5c8cf3 0x1b7a33bc1a10ced)) (q (w 0x68437046df8342 0x1b6e0d086da8dc3 0x1a6234bc1a10d2d 0x6840f946998342) (w 0x22fe0d088be83e7 0x1a3235bc1a10d6d 0x684381468d8342 0x3460d080d08e07))) (q (q (w 0x2dc2384c1a10e11 0x6846314b718342 0x2ffe0d08bfe98c7 0x330a3d0c1a10f41) (w 0x1b643a841a18342 0x1b7a3a8cce30db3 0xd742944cc38cee 0x34b60dc88e699c7)) (q (w 0x2af2697c14502cd 0x1a2a698c5010b32 0x182c50c468b8cd6 0x27e620b89f89a67) (w 0x247269ac4170ba9 0xeca69bc60b0c1a 0xd541c64d398cf2 0x17cc2934d3b8816)))))) (q (q (q (q (q (w 0x299c69ec9ef0532 0x350615087fe9a7f 0x350e17c898d0fc1 0x16941818d09146d) (w 0x6e41404d0983ae 0x2a5a6a3c26b1a8b 0x66c27e486f90de 0x89c11281689a93)) (q (w 0x1a6c3a684a29a97 0x11d2240c4811a9b 0xc8a6a7ca6f0702 0x1732112c2250436) (w 0x7fc17b43e787ce 0x12a43984d5183ea 0x36c22e4d53895e 0xb41d24d55868e))) (q (q (w 0x2c8a6abc34708ba 0x3ec14b4b238396 0x159c3234d5984d6 0x2c8c57646478ac2) (w 0x356e2b2856317e2 0x7b26aec53d0a65 0x1742984d5f8372 0x15942b18d618a66)) (q (w 0x1cc438983669ac7 0xefc26a867086cf 0x74c51b47138786 0x359e0e986729acb) (w 0x14324b9c61d12e5 0x153428d4b1b9636 0x2bb40d888db1ad3 0x35ae2b2856103ce)))) (q (q (q (w 0x146428d82a11855 0x15942b081fb0a92 0x35be0be811c9adb 0x1f3a6b6cd6d1249) (w 0x35c630783250896 0x194a6b9c5730d6d 0x264c14c852b1812 0x35ac365895d13de)) (q (w 0x321c44481d304d6 0xefc1dc82a50542 0x35aa604c5990786 0x74c13582990dee) (w 0xa84643888901f6 0xf0c1df83b9054a 0x93430e8c0911da 0x24246b68921124a))) (q (q (w 0x159c2b086449813 0x19ee33d87949ad7 0x3024494831b0c8d 0x35b630586609813) (w 0x159c4928c09125a 0x1b7a604c3170ac6 0x11c3438215058e 0x1da44f7827d0a1e)) (q (w 0x79c36686cb13c6 0x74c13589290372 0xc6c15086471112 0x30242808557049a) (w 0xbf410a869e808f 0x278c1358d6504fa 0x143c36589ef12ba 0x14040dc86cd0ed2))))) (q (q (q (q (w 0x24a416b86468d0f 0x1aa465942d78402 0x35d634381e69813 0xe32023c0471249) (w 0x331c48a4d7786b2 0x34642894d79808e 0x1b344f187690f36 0x24a40dc856b03da)) (q (w 0xc6c15086471112 0x1c946ad4d7b849a 0x175c3cb878f0daa 0x150c6bd89208f1f) (w 0xee41e1853f17d6 0x11c48a8073077e 0x67427e4beb91b6 0x7b4505827c9ab7))) (q (q (w 0x8f26bdc1b904d6 0x158c5f585331ac6 0x11c48a860d0aca 0x184433040479af2) (w 0x2fae07d8a56847b 0x348a6bcc06d03d5 0x15ac2e74d238cf2 0x321c02389249afb)) (q (w 0x11e1e183bf0772 0x11e02382a51249 0xee628d8c2b0a31 0x7ee2b2856103f6) (w 0x29aa1dfc3051075 0x3fc23343c386a6 0xe405a83309aff 0x2d62258c7c8073)))) (q (q (q (w 0x158c2b386131199 0x11e02388a2919b 0x35d60e981b91ae9 0x36061028201061d) (w 0x7b203ac68b00e9 0x17402c468b80e6 0x360e370878880b3 0x2d0a6c2c59d0d6d)) (q (w 0xc3a6c3ca3d157e 0x80430586610626 0x159c3238563040a 0x14cc6b181dc9b13) (w 0x2dcc48a8d638c1a 0x6e414286eb13de 0x1fec40d89090192 0xa94176888903f6))) (q (q (w 0x24842b2820105ae 0x15842b180470bc6 0x362449686470586 0x1a7a16bc8a31252) (w 0x27c60dc8c6f13e2 0x159410085631ac5 0xb3416389f09ac7 0x2e1a4f8c56b0f92)) (q (w 0x27c44844d8993de 0x22246b1891503f6 0x248416b88a30542 0x15842b180470bc6) (w 0x318c19d839683f7 0x1ebc4aa83ef0e4a 0xb5e46085570f52 0x29b22b0c60708ad))))))) (q (q (q (q (q (q (w 0x1adc1f783550e42 0xa8444482cd058e 0x125424d82d702f2 0x155c2588ad712d2) (w 0x187420b856b1182 0xd4422a42d780e6 0x149a460cc7d0e4b 0x1da43bb8c6f03be)) (q (w 0x27bc3b5839895af 0x14043d487af0f62 0x105c25884e68733 0x15442b5878e9ac7) (w 0x1e3e46d85c50a12 0x15be2b7856d0d6d 0x1f426c5caf10d41 0x363633f87d1930a))) (q (q (w 0x1492508ca1115e9 0x28443de85f10eee 0x14961ac859915ea 0x6e403981d31845) (w 0xa9444487fb1aca 0x245458b82f90542 0x24842a489090a86 0x24b433088a303f6)) (q (w 0x158c2b381fb0c2e 0x182465384569423 0x159410287130896 0x15962b381fb0c2e) (w 0x15ac1408d190f39 0x1c4e3b489e30372 0x153448a895b11b5 0x1be438989090a7e)))) (q (q (q (w 0x159446688ed1ab2 0x191c13580f31252 0xc4c44487fb1076 0x19c425382a1054a) (w 0x185c496866105f2 0x28442b1856703f6 0x24b46c086608acb 0x158c2b381fb0c2e)) (q (w 0x6e413e45638aca 0x74c3438aaa8acb 0x1cc45182a11112 0x150c2a489151212) (w 0x158c0fd8921162e 0xfac1b445678ff6 0x2aac1ca85cd03a2 0x1c6c36687230f1a))) (q (q (w 0xb3412786df0e26 0x15ac3c782d7058e 0x105c6b589290f92 0x24542a388db00e6) (w 0x158c0fd86170aae 0x222413585670ff6 0xe4432342d78542 0x27c45b989290efa)) (q (w 0x22240dc826b0ac6 0xc4419143698542 0xb0c167881b032e 0x23ec6b589290f92) (w 0x814100836905ae 0x158c2b3864f008e 0x25ca023c2a11112 0xefc6b282019436))))) (q (q (q (q (w 0x14fc48a8d6b1252 0xa8444480471212 0x228c2b3856303f6 0x11c15288a2808f) (w 0x7ee5b886da808f 0x9fa102c0370389 0x12c452842d78586 0xe46136827c86d3)) (q (w 0xefe25a85a30ca5 0x29722abc073072d 0x18ea2b1c6db03a2 0x2de22b3c61f08fe) (w 0x185e27584ef092a 0x191e07780f90cf1 0x18f2338c06714b9 0x2bd2389c621058e))) (q (q (w 0x127c547471b8c3a 0x11e02389248f1f 0x149a3fdc0e11569 0x166457a881b8bd6) (w 0x22260838a5c9077 0x33e335869d019d 0x1a7611a82390a4d 0x46a451c41709cd)) (q (w 0x19e2466c06101f2 0xb9c64248db820e 0x23ee03681ec91db 0xc8a484c5cd123d) (w 0x6fc0f54915849a 0x7cc38241bf83d2 0x10dc1d141f385aa 0x10ac5f142d58a8a)))) (q (q (q (w 0x248613886de8e0b 0x24961af81cf0d6d 0x9a494cd410fcd 0x15145fb4027803a) (w 0xf941f585cc925b 0xbfe31282fe9423 0x25c613581b312e1 0x294631282af0cad)) (q (w 0x14f42d6850516b5 0x94412786da951f 0xe461638390962f 0x7a25adc5ef0c75) (w 0xcc4ab403f807e 0xb2c14240338a3e 0x16b411e49578366 0x14142d68d5c97ef))) (q (q (w 0x74c2954c238c22 0x4a407e80b0990b 0x35762ff85189a83 0x2e726b5c53d0a31) (w 0x162c0e24b9d81fe 0x35ae2828d6a9b03 0x81a4a2c0471289 0x11c2ca4207808e)) (q (w 0xb8602382e08b2b 0x289a53bc04714ed 0x11c5844a27808e 0x178602385e09613) (w 0xb7a3d1c0470f45 0x11c00542df808e 0x2dbe0238b6e8017 0x52008c0470021)))))) (q (q (q (q (q (w 0x11c4274015808e 0x8c60238230909f 0xd8238cc0470e31 0x11c6214361808e) (w 0x2f860238be09887 0x142651c0471945 0x11c2fb4051808e 0x326e0238c9a8bef)) (q (w 0x1b92693c0471a4d 0x11c68746e5808e 0x11e023886e9a1f 0x175a3ccc2710f31) (w 0x21be2e685ab049e 0x1d923ccc6210f31 0x1a5c1694d8f8016 0x1adc17d84c485a7))) (q (q (w 0x443a544c597fe 0x197a6c8c00b002a 0x446c74d938bfe 0x3c4164d8f802a) (w 0x9f2416c0130012 0x14426cac63f0bde 0x15ac2894d978a02 0x366e07a8cb29b33)) (q (w 0x36760cd81911015 0x197a494c9290fd1 0x367e1c283fb07fa 0xe9a6d0c0f51009) (w 0x187c3964da387ae 0x36962ce85d48e5b 0x170a6aec57d1ab9 0xafc2994da78846)))) (q (q (q (w 0x1d4e4d887529b53 0x20fa4d8ca790ba9 0x5ec41f4a798966 0x2b8e571852a9b57) (w 0x1d143bc87c11075 0x322c4424dad8e86 0x1e9a329caf50ca6 0x1e2a645c4290866)) (q (w 0x319463c4daf95e2 0x31e607d811898cb 0x31ae1f7835518d5 0x81a58cc5991631) (w 0xf6c2c9458b8b16 0x29746a94db18a36 0x36d626e84f29b67 0x19141da83b707ae))) (q (q (w 0xd7c3d54db790f6 0x1cf26dcc4af081e 0x75c2934dbb82fe 0x15c46b94dbd8b3a) (w 0x36ee2598dba9ae7 0x21da6dfc5eb19f9 0x173a6e0c80905da 0x24621f4c5d707d2)) (q (w 0x1ba408e45cf89b6 0x132426787a68dd3 0xba42da85949b87 0xfcc1c24dc59612) (w 0x136a6e3c3a9075a 0xd6c69c4dc98b2e 0x373654081189b97 0x1c225a1cc6d1685))))) (q (q (q (q (w 0x24ea636c299046a 0x316a568c41715a2 0xfc262dc5cd066e 0x14941ac893b0bd6) (w 0x62420e84f087e3 0x374621884fc9b9f 0x34e26e9c4c90f4d 0x37226eac36306be)) (q (w 0x1c0446f4dc986a6 0x41441f4dd791fe 0x290e17c8a429bb3 0x5ca108c21103e5) (w 0xafc6304135826a 0xafe2cc83f082e7 0x1021f8c6a10231 0x6dc4b84ddb93de))) (q (q (w 0x294e529846692e3 0x2a426eec74508c9 0xdfa6efc1d106b6 0x1c459c405780ae) (w 0x1d9c36a8dda9673 0x14040dc850f0ee2 0x32b44a24ddb84d6 0x8c26f0c663195b)) (q (w 0x10045b645dd8bba 0x9126f1c6290cc2 0x297458b4d119a22 0x27260c489c89bcb) (w 0x224267cc18919f1 0x27b43cd4de78542 0x153430c479b850a 0x37ae4b882809bd3)))) (q (q (q (w 0x46a6f6c5851289 0xb9c6154def9502 0x30ae28c851b05d6 0x21da6f8c21d0389) (w 0x37b44e14df38e66 0x294a682cd051bdb 0x36fa6fac10703a2 0x196432b85a10b3e)) (q (w 0x360428e42ff85fe 0x70c28e46598a32 0x108c2f443498692 0x18ac1b083430dca) (w 0xacc2ff851b0a32 0x340a372c57d165a 0x264c41d4d038b76 0x36a429b4d8193de))) (q (q (w 0x36fe07a883e9b53 0x1e8c17589451a05 0x1b962a586e49a07 0x5400580110e39) (w 0x37e654082849bef 0xd826fdc5b10f45 0xd0c51a42b38566 0x16bc1e28206946b)) (q (w 0x18ac31688510b62 0x37f62c185850bfe 0x237a6ffc585040d 0x21f2700c5430a8a) (w 0x140e24e039982 0xee410b851a9c0b 0xee60e58dc8842f 0x2a5a62bc53d18ad)))))))))) (q (q (q (q (q (q (w 0x2cec43d4dc98b7e 0x18b42c54b3b8c8a 0x381e2c486448b17 0x38266b28a1b18a1) (w 0x47251dca3b08cd 0xf5c43d4e0b80c2 0x383e0c884fc9c1b 0xb84324858b0c99)) (q (w 0x37266f18dc88b17 0x191215bc2b705ed 0x87428f42f79c1a 0x120e2418132843b) (w 0x10341f7859f161d 0x383619b8658961f 0x3612708cca10d41 0x374c27b4d858b36))) (q (q (w 0x384e0d9827c9ba7 0x25da70ac22702c9 0x41c6ef4e178b72 0x2e7e01a8b9e9bbf) (w 0x348270cc3cf0e05 0x2f403a4d21888a 0x348e1948d2280eb 0x37f26a0c4471a81)) (q (w 0xca41b34dfd8a86 0x35ce2ac8d7286cf 0x37522b7c5590add 0x156c6c24dd58652) (w 0x2dd60eb8b749b0b 0x102635c40d18d5 0xca449240418372 0x33f62ae8cfc924b)))) (q (q (q (w 0x37126ddc0f51b75 0x1cc5ee4dc585da 0x1f0c2f98a6897bb 0x29a62cc8c51157a) (w 0x1924326862d1bfd 0x2442170c2e1157b 0x36da628c8e30a9a 0x1b440204dff8c56)) (q (w 0x286c4c64e1b93de 0x167c2cc8d229c3b 0x38863c385289c3f 0x16aa4ffc9ff0d41) (w 0x6dc1404e239b06 0x389e1b1846c9c4b 0x23fc6eb8c831ba5 0x31942f98a909ba7))) (q (q (w 0x30645b94c6581f6 0x16e46194c1983a6 0x3472619c5050a7e 0x28ee26181051476) (w 0x375e1ac85991909 0x2e9616f8ba5040d 0x6bc43a85ad1679 0x186446f4b3d8356)) (q (w 0x1cc0dc8a9c9c53 0x278c3b4879a953b 0x25f408c479b8372 0x3bc6e6828092fb) (w 0x3bc4be4e2b84de 0x252c08c4e2d888e 0x38be68f86b69297 0x387a67dc9e319f5))))) (q (q (q (q (w 0x11ac23389bd088e 0x38c6315887a9c3f 0x1964719c03708b9 0x14142a08345141a) (w 0x26c64d884ee9c6b 0x2b0a71bc3411711 0x5fc41e4ac381aa 0x24f649e81189c73)) (q (w 0x38ee25980f509de 0x46271ecd03134d 0x105c5e04e3f9b7e 0x38cc5514bc180e6) (w 0x10e43ed4e41869e 0x23fc41f84fd02fa 0x21944c74e4382ea 0x19e45bc48658c52))) (q (q (w 0x391e0bd87e09c8b 0x392604280e102d1 0x392e28285411419 0x1922726c3f50151) (w 0xb2c36f4dfd9bfa 0xcec4ee4e4f858a 0x1cc24eec1bd041a 0x119c45f8445187e)) (q (w 0x255425883ef187f 0x394e1ea83509ca3 0x209a72ac26d04fd 0xee44de4e5799de) (w 0x25544c9836914ae 0x195a1dcc4b101f6 0x243272cca670f86 0x2f7446f8e351a8a)))) (q (q (q (w 0x1be437f89e30d52 0x2e6c6ac4e3584d6 0x21b471e89371c6a 0x119c2238dea9c6b) (w 0x74405e84b105fa 0xa9a6f5c26b0532 0x1e6c41a4e359c6a 0x1a8c71a8cef19b2)) (q (w 0x33be350899312aa 0x3364488885d1c79 0x1a8c4f18cef1a8a 0x33be1538e3504d6) (w 0x129c39f87bb1c3d 0x38f427b879b11c6 0x14fc2a188d511ba 0x214c71488cd00ce))) (q (q (w 0x46c08c8bdd02ea 0xa9c30680fb19de 0x3832466ce35198e 0xff41bf8393000a) (w 0x14fc57d853306a6 0xe1c30688f70a0a 0x12c42af8dea8a67 0x2bec1e1893299df)) (q (w 0x1b6a1e1c91119ae 0x6cc0db8907117e 0x9fc1408afb055e 0x319c253846b06a6) (w 0x8d42998cef0786 0x356414c82f90396 0x25544c987271a8a 0x1a8435389e312ba)))))) (w 0x117c5ee80730d46 0x38d413580fb017a 0x2af919a 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(17,1026920227353051161),(19,162730271219717),(25,8707894651363544957069),(28,7342691439533838475398),(31,1333086382838702087),(32,108209781791927237704302596),(33,12101501001654058819601),(35,631425893670518123384773517474),(36,1459210814321369092),(37,129659876868988179732037639),(40,1121523315976626377),(42,13825794191),(43,963883583378350223),(44,1108003719927357575),(45,1108007568553951367),(58,21761550277852453192908804),(61,63778253305456582278062212),(64,6936768500364279586829),(65,1400689311489990687),(73,389300641935207681905832873525591345864708),(74,4686035998004511760409),(75,1482899),(87,693269394247027544480156811270),(88,129660319644891343849947155),(90,1761413),(93,12081062043),(94,67),(103,19948309149407446254534660),(104,19949194611137382822494212),(139,15975024496765919461384),(147,9408924972659309617328),(151,4169428086950012788744),(152,1860122994069708897),(154,389329884951174371177438964367626783047694),(159,1585389670891126816),(160,135254830145734),(161,169328817643540),(172,1720444884831576111),(174,102265387180181),(185,76775977105068579482034350),(188,14020088513050473963580),(208,51509734987504993403814789031726825476),(209,1040449724912705683),(210,9335137996365679403184),(211,14093426709),(223,89471284000410157895974916),(224,8892375604550803300525),(226,98967590576260),(227,125355869642884),(228,125356406513796),(234,262474420603587145679784525828),(238,11678310534),(249,37480611392548597035008028),(253,262463237744553761984097738756),(256,11474446839727078039614),(258,98967590576277),(259,102266259734690),(262,11363649242107861958661),(264,37480611392548597034950684),(265,15385147558008279416877),(267,8707908163813707776177),(270,8707894651363545030829),(274,1067459227310989472),(280,77078097884015240020369570),(286,1148555359906750654),(289,4685644149102332813320),(290,9076843046387410583686),(315,102266662445202),(325,8707908163813707849909),(334,38388006967746292265304095),(343,5132021612429292547655681848844308),(344,170428396429350),(345,76473450452699253461885090),(347,7084410015749225414812),(350,14430085321),(351,38387564200847579160395849),(361,32038784983802034472189980),(362,8892371098750475092164),(363,1387212592636117012),(367,1139514621721690274),(368,1139543208554152093),(369,77077913371520365246292130),(376,139104395632813),(378,1603338098971279413),(379,1139548160786202833),(383,4259926916113631044249863330461796784100638751),(402,136904097587335),(406,222108194734179),(407,887298196832829572),(408,896305396087570564),(409,950348591616016516),(410,124804368744580),(414,1459208065542299652),(415,1459221259950268420),(420,8560320698774204096645),(424,1026932878649892996),(432,1085473625552068770),(434,945859036354888407119979036766),(435,262474119257666047147497807878),(436,12618144956902162350105),(438,9408884439714182586569),(444,1080994217999245484),(447,963883583378350214),(448,1035941177416278150),(449,1035945575462789254),(450,1035945575865442438),(453,9335137996364538290321),(455,60450460408816211336028227),(456,1387177408666705956),(460,14056927951404959326309),(473,15053020595190753755202),(476,124830151204862002941583385),(477,932334193106534532),(479,14093884496543895789647),(480,986377388634980484),(482,119860593524899),(495,131957302001805),(499,13577312605488510918735),(500,1657386792527716400),(503,15237582624165011775561),(504,1855500640340590612),(535,77078245480486929828659406),(543,4868332964281059952614886513688712),(548,105559626604631),(567,122608969900183),(570,122060220711062),(573,1013428127551529110),(574,1117025213370474697),(576,262472305979617089645590052891),(577,10404391531424638009371),(578,1270082716897075218),(579,9150157074339610173448),(583,122608030015634),(598,196819494412367),(603,12986944721041146249247),(610,17614218290707897049534109230584676396),(619,139653010940118),(621,1071984270166769830),(624,463926291520061448),(641,136904097587350),(643,28412044382406501225152534),(651,128106326491301),(658,38387896287281850478157897),(663,75264709141079201391853767),(666,1139547611097505972),(668,14942159953224739758086),(683,1477224663142137881),(686,195720251220004),(687,210015244607582),(688,1466516),(689,262463237744553761985037221892),(690,1387164214594281522),(691,1711436585126060123),(695,279807395833728110513388732462),(700,2271899778577775274351287710793772),(701,307042076661112988414421516332),(709,1139536611484385437),(712,1080994217999302828),(713,1135039063399170220),(714,76171219038349435975631020),(723,13503521126143398363182),(724,13503584177088541343790),(725,13503584176538181550126),(735,1080995317645164718),(736,1144046262788145326),(737,1144045712428351662),(743,9150657044827889516646),(750,77078097884012491241300130),(752,76171219038349435975893196),(763,1121523316177952969),(769,1139516820744863892),(779,8276094665860639745236720700375072),(787,262470492037476336092465086468),(793,1144052860663316666),(795,1139543210634780829),(803,15089828501747556081668),(808,14462598659849064669190),(809,7748497031952146794153035915051060),(812,76473118411324069168709764),(818,140203706269886),(819,126450683011095),(821,1751936540138848260),(822,1396185706023608345),(823,1769950938648330244),(824,14647012045845893816326),(825,1396149971895705625),(826,124824616366432827151122451),(827,1823994134176776196),(828,1842008532686258180),(829,1661881595122647120),(830,15385147558008749203476),(831,1544804497485185046),(832,1544791301734842390),(833,3514653),(834,3547445),(835,1337638915230441525),(836,126033542186047456325828627),(837,1333105625097601049),(838,33853833920188962826453008),(839,9076798001593969737874),(840,38388006895683750760775712),(841,3481873),(842,3514641),(843,1751958533056086060),(844,1769972931565568044),(845,14352044320389790793794),(846,1612345298024652847),(847,13208332683066888069164),(850,2287567419519688425480),(852,3514649),(853,3547417),(856,3318043),(857,2892061),(858,136905372655817),(859,262470492037476332793191841836),(860,3547421),(861,38388006895682649101434911),(864,3514655),(865,3547423),(871,1337631218984419376),(872,3481897),(874,3547433),(875,14499618272979467206722),(876,12876304794493026664514),(877,1783483730447679532),(878,14942340130748496445506),(879,1819512527466643500),(880,1842030525603495980),(881,170431214927894),(882,76473450452703651844030626),(884,24181209923189713613799432),(886,1265544484197122068),(887,3121461),(890,65893393982524857099845765),(891,2548009),(893,3449143),(896,123708817088672),(897,2804229396311583113222),(898,72543851193610551338541168),(900,38085074311364760144543774),(902,1026900988382969956),(903,3252549),(905,1711436585125765173),(906,139101979844796),(908,8412697195593711812805),(909,14093884498193834369118),(910,900800198816596040),(914,1026936177453236356),(915,3481929),(916,3514697),(918,126035128804232467466305562),(919,1878068121400131634),(920,14610298737421724516418),(921,1139547611097202869),(922,105562915258500),(923,1144034165945630846),(924,1080944183911415920),(926,29319919527919614859411478),(928,3449175),(930,3514711),(932,963850593599782998),(933,1035908187637710950),(936,2515281262251981717995589676318748),(937,13245226163519336554518),(938,684627416702812184),(941,162734633418760),(943,3514721),(944,1008886589873487968),(946,810728206269186100),(948,3416421),(949,3449189),(950,3481957),(951,62871706577752443885592712),(953,1044961021591625926),(955,3449191),(956,3481959),(959,1148554810352263390),(962,139104395944136),(963,2941239),(967,12987070831177568067609),(968,3481969),(969,122408425186410819356295234),(972,1860055372158091323),(973,1878140139612839956),(974,1603340847750348853),(975,1878056574514593845),(976,51177427936563469212387987540404125700),(977,1139516821281816738),(978,1085493419378811016),(979,136354073264332),(981,29319919505397767626555414),(982,1337628469735735332),(987,3137893),(988,107605761626495690752827428),(994,1080947483116707864),(996,563012082606768181),(999,609136020754357694537387278470),(1000,14131746243216962732054),(1006,1135039057157390385),(1009,1026930679424852100),(1013,15369691337),(1014,572025877991694367),(1021,15369216133),(1030,1108007568822427798),(1037,1612356293946564646),(1046,1335326),(1053,115465624213973144219402278),(1058,14094114949),(1060,13245334269153927553118),(1063,1148541615004549255),(1064,1121527164670107874),(1066,1148554808607236246),(1069,1148555360644874430),(1071,9187514494832574906515),(1074,17114833069),(1075,16980025501),(1077,109961364504585),(1079,911234490275623093608414576718),(1081,8560320698774741164228),(1085,1139548160786202828),(1092,14647106643978392584196),(1098,139104328908948),(1105,12987016787982040137801),(1111,314474553079768619037713752093),(1113,1396185709312122911),(1114,8560320698773868544132),(1115,8560320690527531335812),(1116,125907571515539),(1117,8486403092793753395252),(1119,983027757818548728225922727940),(1120,125358420099272),(1122,8855473082259450224692),(1124,136349240836228),(1125,1144037465621381325),(1126,5132021626030741328730060159655956),(1127,132506252460239),(1133,15089828501747421822980),(1142,139100905971740),(1149,1333091880396857361),(1156,13577884562641187070032),(1162,869299194304921649),(1168,1819512526996881452),(1170,2150190460839210870385627984396327),(1172,10200973336),(1174,9408924972109151125670),(1181,12618036868861838114889),(1182,1589788262325731348),(1183,29319919527889374464344072),(1184,1720444885033271358),(1185,1720444885033271327),(1186,1148524020670759074),(1187,1720444882952806462),(1188,34156213174253781957345348),(1189,28412966809682178847457300),(1190,3579060201952221798408),(1191,13134644792563942072388),(1192,12618009843414641926169),(1193,1148536116574019782),(1194,3383639),(1195,1387137825308385300),(1196,1481735960290443286),(1197,463922444504735766),(1198,3383607),(1199,2547993),(1200,2287634973514098982932),(1201,1720444885033295903),(1202,3416445),(1203,3121505),(1204,37783433354953239219109968),(1205,37783433354953239219109920),(1206,37783433323428041827393568),(1207,864776896871931929),(1208,6287861445940965769256792995545094),(1209,14093884498193834369086),(1210,140203907621071),(1211,140203706269907),(1212,9335178533161177743570),(1213,9335137996365948010660),(1214,28412966863725374375903252),(1215,28412966863725374375903240),(1216,232759024547822918320613670929),(1217,1589840493758890006),(1218,1540282755446104086),(1219,2056340),(1220,16980476052),(1221,170428463489046),(1222,1396163717401845791),(1223,17114833132),(1224,1148541614467727510),(1225,3383679),(1226,3137917),(1227,12987016787982039588881),(1228,115462211281029),(1229,3121521),(1230,37783433377478385121067088),(1231,11363464594523139842073),(1232,1062948476562669620),(1233,16980566252),(1234,1612349146651205702),(1235,17114833084),(1236,13540387581146570522690),(1237,140204712665269),(1238,29319919527919614859722784),(1239,38387896273767753061204000),(1240,34156213124710336557350944),(1241,2548021),(1242,1049422282772512792),(1243,15827743316089871400992),(1244,1337598229742911508),(1245,1040449725517078678),(1246,115465033918161135642271766),(1247,14094344325),(1248,14094541001),(1249,140204713017532),(1250,309521886228302928163606331430),(1251,13758963860),(1252,1261061223655587857),(1253,132506252288160),(1254,139104999669869),(1255,136905774579798),(1256,38387896287284599861264464),(1257,936859236700397701),(1258,139104396026044),(1259,896315842521899142),(1260,139104999710901),(1261,1761428),(1262,107605761594955099728412677),(1263,72544293960492768682025108),(1264,3210102804131778953241),(1265,3416373),(1266,139104395829436),(1267,1481701871268839432),(1268,13154623635),(1269,88521223381088),(1270,16979435581),(1271,3383655),(1272,563012082741321781),(1273,1720444882952871998),(1274,12618969113984703447062),(1275,38388006967750141026107440),(1276,314470926191611300160465256496),(1277,115465033918152339079282710),(1278,703187724824897537175839735820),(1279,154484739457046),(1280,169877902245910),(1281,37783433305389451108917273),(1282,37783433323428591448727581),(1283,14020097521897922011165),(1284,135254830145686),(1285,2531625),(1286,1044961022799585444),(1287,684600476050317336),(1288,1657386792527716423),(1289,136901345607704),(1290,2892105),(1291,29319919473868721944264712),(1292,1148557009711120606),(1293,3137847),(1294,4686022485557167570975),(1295,83568722378775),(1296,14093997089284835516440),(1297,76473413554704755757129876),(1298,29319845686892426971840520),(1299,76171182117838041390874820),(1300,1878069772278267964),(1301,1589839396126556220),(1302,37783433305410893599178784),(1303,169328817643556),(1304,11990861078954968186946),(1305,12618144956902162448454),(1306,9335097462319832735945),(1307,170428463489062),(1308,38387896215219308503482400),(1309,572004986935099423),(1310,1333121018596032550),(1311,4686035998005317124127),(1312,37782916796576829731733536),(1313,869291495843684413),(1314,12987016787981905764384),(1315,37783433305411993916112928),(1316,1085498367650955437),(1317,1400671166997774358),(1318,16712007911),(1319,1148555905367113890),(1320,1720444882952626235),(1321,3468379744108309430294),(1322,105559626096665),(1323,1860038328989302806),(1324,3121433),(1325,14094147737),(1326,1787965337157812228),(1327,123708548317329),(1328,119688342092277903713206338),(1329,1261090910939324436),(1330,14020088513049064480837),(1331,3547447),(1332,4685981958111276548134),(1333,12101573072442572193800),(1334,12101573072442572193817),(1335,8523395679379461947524),(1336,13209264933140576059430),(1337,1711436585126035539),(1338,114861087508179586625601596),(1339,851279847053607069),(1340,136345952182359),(1341,34156139337732942207516704),(1342,34155733486834876428845064),(1343,34155733495842075683880992),(1344,2531609),(1345,12618036865012607426579),(1346,2695449),(1347,900773256620154905),(1348,29319845686869884097691656),(1349,1761476),(1350,1337586683192983560),(1351,1148550411634647238),(1352,3210102802481169088534),(1353,72241878047169870420320452),(1354,153933775577095),(1355,1148557009711120574),(1356,1720444884026638387),(1357,1265540635704983572),(1358,30528070408622418444886036),(1359,170427859386390),(1360,1720341),(1361,1044961022799282309),(1362,1540278906014556182),(1363,1261048029985841174),(1364,10330415389651463372805),(1365,1333121018595950600),(1366,1265538985632194585),(1367,7674638256168252850185),(1368,15790975927630359339028),(1369,900767759061950487),(1370,15369142405),(1371,10920927395334150471705),(1372,810701265616691252),(1373,16711360564),(1374,1139543209493774498),(1375,2941225),(1376,12885614615),(1377,1286291),(1378,138555176460412),(1379,14020088513050473963612),(1380,16711360542),(1381,14429692057),(1382,14020088513050473570349),(1383,139654688088190),(1384,279805582297442758076450619465),(1385,864776898751209525),(1386,38388006967749042118574128),(1387,1042471547653755158164010713137),(1388,3210012724991264808980),(1389,1044961022799618212),(1390,1212485),(1391,202863116861448),(1392,14430011540),(1393,1724939137335214118),(1394,1603340847750209572),(1395,1148557009308385490),(1396,1085498367650930864),(1397,1337586683192967176),(1398,1333105625097617433),(1399,1612349146651058246),(1400,15237506057473788264470),(1401,10330847735215691055112),(1402,14093884496544566927454),(1403,8301940165559205372040),(1404,138546786803735),(1405,1121523316177813670),(1406,6936754982421794029713),(1407,631419243840446821342454792354),(1408,9076811512392852299974),(1409,1108009218089869510),(1410,135254360244374),(1411,30528992813381748808515604),(1412,869298643609600157),(1413,1022563257273840241868556894227),(1414,1108003719926571031),(1415,4685981949314176983088),(1416,38388006967746293204910118),(1417,15827450544176243048456),(1418,15643410979491829563423),(1419,1783487581959700529),(1420,13208440781556264263750),(1421,1265570875697807428),(1422,1139547610292052116),(1423,1085491219684516000),(1424,123709756727456),(1425,9076870067985173766183),(1426,9933234309),(1427,9076843046387409543207),(1428,13135027617773587808292),(1429,12987079838376621506589),(1430,1139548160853319868),(1431,8855401035659521876039),(1432,9076843046387410083975),(1433,38388006967749041380261936),(1434,1148553160883462334),(1435,9408911461310067622054),(1436,1477242805083996177),(1437,9335178533160573739168),(1438,1085495069048594558),(1439,1013430327111630998),(1440,1148555360443285615),(1441,38387896273771052065603622),(1442,6936718953624775065733),(1443,13208332683068834390054),(1444,2056388),(1445,1080973871395962929),(1446,810717758291107892),(1447,9076870068535266418886),(1448,136354945851492),(1449,131954280636433),(1450,131954281414705),(1451,1139548160316448965),(1452,1720444885033402430),(1453,1711436585126035507),(1454,9335137999112780685444),(1455,1130533264211607716),(1456,16712007895),(1457,1771058585455820980232),(1458,1148536116574019785),(1459,15385147566807594008612),(1460,12101573072442572177416),(1461,1080994217999302821),(1462,1148557009710989502),(1463,869296994543485073),(1464,1787965337627713540),(1465,1612358493171146853),(1466,1612459097813557295),(1467,1720444883154198590),(1468,123314603042287727034376258),(1469,127008023060630),(1470,13208440776058035019846),(1471,13577312605488041033805),(1472,1130538760830238870),(1473,1396149972701011993),(1474,10330320812410021150725),(1475,196819964190821),(1476,119860593524928),(1477,170430141186055),(1478,1148555360442638431),(1479,309519165702428384634585186336),(1480,3023129),(1481,1265564827913945120),(1482,1117003218305556617),(1483,7464832944337904382840132078010414),(1484,62871559003799854209179781),(1485,16644038719),(1486,170430141284371),(1487,108313439338637),(1488,9408956492909435797708),(1489,13577366650332836921392),(1490,1139510223205400738),(1491,1261025489930362888),(1492,107606351922306052008804424),(1493,12885942335),(1494,14094344349),(1495,3137817),(1496,196819494387782),(1497,196819494412358),(1498,1720444884026662943),(1499,1108007568822427783),(1500,702614870398566425),(1501,85768416796697),(1502,1396143375564267558),(1503,1148554810352263394),(1504,34155733495842073133391892),(1505,72846599242907868252831904),(1506,115758115495227372037423126),(1507,14020097521898996146236),(1508,136345951674393),(1509,1134975282328117273),(1510,869298093987987519),(1511,68916520251368112685056157),(1512,208915598762076),(1513,14429888669),(1514,139104999022653),(1515,1711436584052031547),(1516,1711436584052023325),(1517,9408965508355497582782),(1518,1261055729318699028),(1519,7564011834922329342097),(1520,65894390187793823386845316),(1521,1080983771162443888),(1522,170437120507942),(1523,9408924972660920287408),(1524,1603340847884836932),(1525,1860038328989302809),(1526,1148550411634589886),(1527,13209017296739560644709),(1528,1477224663142154265),(1529,14020088513049668231213),(1530,12101501004952929615880),(1531,1148555360108077246),(1532,13134644785966536564804),(1533,12617996332616565071891),(1534,1333121018260299781),(1535,314468809833471633322033012780),(1536,154484605239304),(1537,1771049578256566222856),(1538,118210990350469),(1539,15436906723),(1540,15827545123067422515222),(1541,14610325770565971460142),(1542,1720444884026376251),(1543,1396143374825938969),(1544,115461875736723),(1545,9335178533160573616329),(1546,963823652342865945),(1547,29319919473868721810046984),(1548,4685981958111746310166),(1549,140204713058509),(1550,17114800360),(1551,123709018349725),(1552,117653515739159),(1553,1148550411634647206),(1554,1108007568553951303),(1555,1067478469435760772),(1556,14462814868921438027822),(1557,76473265998789109008048317),(1558,140202431144134),(1559,108208269694890480801431590),(1560,1085491218744877213),(1561,1148554809681158351),(1562,1076486768202145926),(1563,1076488417469587590),(1564,37783433354953239218593817),(1565,1013431975842226336),(1566,38388006967749042118557776),(1567,3969998170393894388983600433318137190303318020),(1568,139105000104165),(1569,9408924972108614082722),(1570,631424986976117399559463297158),(1571,14056855885013754445856),(1572,1540298698834763798),(1573,1080995317846433966),(1574,74357424376962982666748038),(1575,31133566489232893689511958),(1576,9372067513853228646472),(1577,37178048044889095121666070),(1578,309514329740872988338164072470),(1579,1085497268072390820),(1580,1121526065091354820),(1581,911199133069738041490151178309),(1582,12618036868861838041110),(1583,140204712665245),(1584,136905171460325),(1585,465523892125557326400555437718122614956036),(1586,3800421137436423536665),(1587,1148557009912316094),(1588,15369650377),(1589,4685981949314176983048),(1590,6287858970060776531540951024517142),(1591,1603340847884836900),(1592,29319919527921814218211350),(1593,4612122917624860639254),(1594,123709957988553),(1595,123709488226505),(1596,1261055726567235604),(1597,9224480049372071608498),(1598,1720453),(1599,123709957873817),(1600,10330415389651731947542),(1601,15101190304),(1602,196819964190790),(1603,981897982155882520),(1604,77078245493997728710770894),(1605,1117016417277452433),(1606,12987016787982039638033),(1607,3579082729299630088221),(1608,132506252460233),(1609,13490167941),(1610,1148555360108077278),(1611,1148548761964372158),(1612,1148550411231813822),(1613,1013429776953188487),(1614,1148553159809392795),(1615,1040449725517054102),(1616,1860038328989499417),(1617,1139548157497426082),(1618,139104060186781),(1619,12483715221),(1620,139104999710877),(1621,125908175888532),(1622,9408979014204631015586),(1623,8744788127965018103940),(1624,1914069978505052168),(1625,10330415389101976133654),(1626,10330505461644010897425),(1627,1013431975841890449),(1628,2924853),(1629,12986944728738600050713),(1630,1108003719927685270),(1631,170430141087763),(1632,140204444623049),(1633,262463237744553761983627837444),(1634,131957436235919),(1635,16711999689),(1636,228701640097800),(1637,138003609215111),(1638,139652338819167),(1639,12027736547755672788998),(1640,1139534414541717664),(1641,1544801748974714930),(1642,136905708413159),(1643,16712081639),(1644,16711999717),(1645,1396185707030241305),(1646,3800466176181677580313),(1647,1013431975909269661),(1648,8301904127413720400020),(1649,13208332681418627137543),(1650,15369576596),(1651,1761301),(1652,140202833797328),(1653,125907571474579),(1654,1603411766250586148),(1655,520008287440323363908794496543136275415060),(1656,140201759989950),(1657,1400686560898859058),(1658,16980476100),(1659,16980254925),(1660,1261061223655571473),(1661,1878060425019826196),(1662,59152937974807478921969944492704645156),(1663,125908511432852),(1664,1044961021792952484),(1665,9408979015304142626978),(1666,77078356138428423663485090),(1667,140200484135007),(1668,572024229797994543),(1669,14093884498193632993367),(1670,12987070831176628568093),(1671,631425591254555267487008948396),(1672,609138741206458775317889220742),(1673,1040455223679312073),(1674,1657456062096048208),(1675,16845930644),(1676,565269),(1677,2941237),(1678,1396185709312000031),(1679,1720444884026613847),(1680,1540281106178498585),(1681,30830486416546749686530052),(1682,2576128491667288936085707345477676),(1683,1013429776952729733),(1684,15235317908),(1685,1585320401457225760),(1686,1026938368556441637),(1687,65893393982524857099894924),(1688,38387564200851427920691238),(1689,1148557009912447198),(1690,13577312605487772540976),(1691,136905774579814),(1692,262470492037476332790507159556),(1693,12101501009351378804804),(1694,15238406781248626540566),(1695,15976740414958627766294),(1696,129660504112334830194294803),(1697,11437841596797472383000),(1698,1387164214124494868),(1699,169331569106964),(1700,123709018349721),(1701,1067448230181314708),(1702,262472305979671133941301526556),(1703,549710364806472495737670254724),(1704,864795044384989340),(1705,119687567288493311217205314),(1706,13490135173),(1707,114362699792517),(1708,1396163717401845785),(1709,123709018349713),(1710,9335183037310225391812),(1711,1333121018596032520),(1712,9076870068535266394247),(1713,106390158108042179981795401),(1714,170431215026229),(1715,1396172513494687769),(1716,9187541524128665772196),(1717,1085497268072390852),(1718,1148555360645005502),(1719,10330316306611169271816),(1720,9187514498681872695496),(1721,309519165997544756919495245870),(1722,572013784303312944),(1723,12101528030949210136644),(1724,1333091880531075089),(1725,454896551270416392),(1726,13577366650333441073200),(1727,1540282755446358035),(1728,15237582624166085640230),(1729,1652879341253935148),(1730,279808000370424893023302664236),(1731,4058747622506614882342),(1732,227056533954661),(1733,10367565622014466637846),(1734,14130777969297078075414),(1735,981897982156111924),(1736,1035947774888738918),(1737,1148553160883462366),(1738,114859316620739711664037924),(1739,1603338098971279396),(1740,13134644792563807584292),(1741,10330568523584068886553),(1742,123705863905308),(1743,77078245480481431196590214),(1744,702609372504858647),(1745,71637415024765417651994760),(1746,13577312601638340788271),(1747,76775681952659249403863214),(1748,628947897750361596845895303334),(1749,136345951674397),(1750,12655038453846748413990),(1751,13614192578987347722262),(1752,623994323909329235073576566948),(1753,2150175607069896720337864199553028),(1754,9371959419221741011150),(1755,76776124724062113167581398),(1756,34155954870289456265691158),(1757,3579082729299630088217),(1758,1612350795918622767),(1759,136345280520215),(1760,1139514621653581852),(1761,1148554259522642124),(1762,5172611206156221633643797888123037),(1763,70126184003803232857030790),(1764,77078356160951372085706926),(1765,17614096576439607659686152916426702852),(1766,1391629878721429524),(1767,12987016787981905371153),(1768,132506252320928),(1769,1148554255159525448),(1770,262474421489161483201370275844),(1771,13208440776058034905161),(1772,16643710999),(1773,486445391383273476),(1774,1932095923027591238),(1775,391858252457328647),(1776,631425893818114613765943599266),(1777,1148557009710866622),(1778,279806487847947183247622979588),(1779,1144051207502807092),(1780,136905708314825),(1781,465557791779977110242777742641601087455252),(1782,77078356138407532808339618),(1783,1391626030229389320),(1784,103915929772164),(1785,1139547611097202740),(1786,423386199231971335),(1787,981897982156275784),(1788,1265544484197007380),(1789,76473450497756140792160418),(1790,9335174030111306211516),(1791,76776124679019519622734038),(1792,132506789404744),(1793,9408961006402317910068),(1794,98967590576263),(1795,139105000005837),(1796,4685981958111276548149),(1797,1261025489527685127),(1799,123709018054809),(1800,1265563178176593945),(1801,1387141674136125485),(1802,8744603462786767626394),(1803,1148544913472381135),(1804,3431418694817707868166),(1805,128463605808585524415709188),(1806,1724926490199891999),(1808,1400676115538296870),(1809,311994441502579288907440308268),(1810,1387137825643855877),(1811,103366958029716177836752903),(1813,26296092093637178211598355),(1814,3468379716618840866835),(1815,519972560380954583698545606348842729848876),(1816,1139542662422683852),(1817,13154689157),(1818,5132063717805465761081350491938836),(1819,981897981954924736),(1820,1080925489729904665),(1821,29319661219429147404869652),(1822,1148557008704118946),(1823,10331293621815840284692),(1824,127558718603397),(1825,1117003214949195801),(1826,2292174757820739162940198124306436),(1827,684600471889092632),(1828,846764701413154949),(1829,127008962584740),(1830,67405252188283597323616392),(1831,14905446626656480772125),(1832,4605588466690855702943667074354803879377551364),(1833,1026935627428962436),(1834,1387141674538803220),(1835,14094852802351228182580),(1836,1400689311288639550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743080,get4 s2743080 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743080 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20ba1e1ccc711a5 0x3ec08c817f198e 0x264c6778ca08a67 0x1a844f1895d12aa) (w 0x3ec25885330d46 0x214c71e88e28a67 0xabc1e18533198e 0xabe46682a71c6a)) (q (w 0x211c71e8e571bcd 0x2f7435089551326 0x22341538cc710fa 0x22cc3f042af855e) (w 0x14ce15787fe8787 0x38f437c83c31005 0x33643fa82a70f36 0x1fd21e1c7e50fce))) (q (q (w 0xf0c29948b399b2 0x349c1a842af855e 0x6e43dc45338882 0x4400a832e8f73) (w 0x23361a7834b078a 0x1c6400a833308b5 0x1c661e280110016 0xe5c1ca83391b95)) (q (w 0xca41958464872f 0x22fc1f58c0a8653 0x30fa195c46b137a 0x261c32443eb8ed2) (w 0x33be40f8c0b85da 0x382a6e5c711067d 0x8e44a34de781f2 0xcae19589bd08ce)))) (q (q (q (w 0x33ba0d0c1b30341 0x229c15780bf0192 0x336444a4cef911a 0x37f66fe8ca49c17) (w 0xabc05f8e0b19dd 0x25544c9832a9c1b 0x37f61768dfc8657 0x33be6778cd71c19)) (q (w 0x2fc705ccd71c15 0x387e350811c9c1b 0x68605e826b0341 0x1352714cb930239) (w 0x119a71ac3b5076e 0x2f40674e57888a 0x297408188be819f 0x35fe2238d7e8207))) (q (q (w 0xaba72dccef0ffd 0x1fba157ce5b1c1a 0x73451b4e0d998e 0x127435b4e5b8606) (w 0x26604c80a29cbb 0x115272fc19b114d 0x398e1998e61865e 0x440058015078a)) (q (w 0x1e14733c4311ccb 0x39a64e584fd1906 0x69e3cd81a70f3d 0x39ae3cf8d190509) (w 0x39b606280cd0ced 0x36dc67b86010e49 0x36c092853f09fa 0x18347058619198e))))) (q (q (q (q (w 0x39b4727472599ae 0x39be13585649cdb 0x376a738c44d08ad 0x2b3c4014e738ad2) (w 0x39de4f7869e9ceb 0x1c0a73cc86d1c79 0x115273dc28504de 0x74c52b4e7d889a)) (q (w 0x74c4ff81189cff 0x102740c0fb04d6 0x1b443bc8d45019a 0x9ac37c86fd13c6) (w 0x340e6818d049d07 0x50a682c3f50bc9 0x2fa2742c1191502 0xfec1bf4e87866e))) (q (q (w 0x6bc59e853b0a8a 0x2b6259ec00f0356 0x1d1423384431542 0x3a26082898d0dfe) (w 0x61406486ed0231 0x9fa376c26b01f6 0x1a844f18955130a 0x11f42034e8b8d46)) (q (w 0x309c2db809d06de 0x115463e87a7065e 0x19244ea86010c56 0x18dc6528ac305c2) (w 0x3a2c08c409d90da 0x12c41828e88880f 0x11f649b883f0586 0x19bc34c80cd12ad)))) (q (q (q (w 0x196c11d85a70f02 0x119c1f680450bda 0x1d143e1817108d6 0x4a409589e30d82) (w 0x141c37c86ff14ce 0x9ac1828105131a 0x27440f804582f6 0x137c22f84d7107e)) (q (w 0x12c449188c70b8a 0x27623e8521126e 0x1bfa094c1051cfd 0x4ae0828d591812) (w 0xfb606481851d01 0x11f63ec841911ad 0x340c2d68b3d1929 0x135e30886290c9e))) (q (q (w 0xc140828a4b1319 0x11625880448b6f 0x292e22185f11651 0x2722594c0731a45) (w 0x168c3284c0981f6 0x196c33781710b4a 0x18403686c10f86 0x299c2f6844700ce)) (q (w 0x359c51d82430dfe 0x90e07a830503a6 0x19463ff883f118e 0x179c1c585b11749) (w 0x98c46f8e010876 0x272408e87db00e6 0x21b41828ca10d42 0x219c40f817b0966)))))) (q (q (q (q (q (w 0x1ffc328891901ea 0x20fc0bd84b3053e 0xc421c5c867103e 0x11a188c1f503f2) (w 0x1822023c2eb128a 0x6bc1e28651889a 0x11c4d34a3b835a 0x306c30586291476)) (q (w 0x182c0238dec9477 0x348e3758564974b 0x17926f6c007184d 0x307210cc5850432) (w 0x1bb43f04e7f8a9a 0x1bb43fb4e81900a 0x328470f4e89902e 0x41407d87e09c3f))) (q (q (w 0x7d40fc830e9d17 0x3a36082895a861f 0x348a747c2b7134d 0x74c07d881514ae) (w 0x116a691c26b0dda 0x2c008833301ce 0x162446683c5002a 0x31f461384549d23)) (q (w 0x3a0c68e4e938c8a 0x200c3ef87f51d2b 0x3a247408d2303a6 0x117c66682c305da) (w 0x4ae182812a9a47 0x1b5434280271a89 0x6e46ed8c6f0ee2 0x37ea6edc1d304d6)))) (q (q (q (w 0xc141a984db10ea 0x295c4c6846b0396 0x37ee082895d12aa 0x3a2640a89070089) (w 0x37ec37585651222 0x348c74085210a86 0x33342e282c305da 0x348e05e826b08be)) (q (w 0x200c3f08e950fbd 0x5fc1214dfb83a6 0xfb441188050487 0x3a0605e845f199a) (w 0x37ee7408dfb0fe9 0x20dc40b89130089 0x1f7a740c0bd123a 0x1fe440187e1008a))) (q (q (w 0x2a046a24045817a 0x3a5e0648cb31d2b 0x203c18280731c3d 0x9ac0bf8e971046) (w 0x3a5408e4e1f81f6 0x201403980c9030a 0x117c6668e1f105e 0x20d270fc0fb04d6)) (q (w 0x11470f89111d12 0x2f46fd8e81198e 0x20d412187f4808b 0x117c6668ddb1222) (w 0x32c5944243817a 0x46408e8a950186 0x5fc1f18ca10d42 0x199c6c885b7060a))))) (q (q (q (q (w 0x90c48e88370fee 0x329432485690c56 0x348c0228dfd0c6e 0x11622f8ccd0b8a) (w 0x2612121c5f51465 0x186231bc6a112aa 0x14d402246678a9e 0x19452e4045854a)) (q (w 0x83c17e86db0d1a 0x7a465f8b8b1cb6 0x35d47418ddb146e 0x2f413581d30d0e) (w 0x37346a240658372 0x205c54ac0c9030a 0x37ac6504b29920a 0x1a844f1895d12aa))) (q (q (w 0x3a344144d238d46 0x15926f5c45f199a 0x2f561358ddb17aa 0x2afe5a38abf1555) (w 0xfc26fccdf9023d 0x17f474943f194ae 0x279c1ca4dfb8bf2 0xa642f88e2093cf)) (q (w 0x348c5ee4a919522 0x3072691c0fb0962 0x17d45484dfd8a92 0xf6c22e4c6598ca) (w 0x387e314898f10f6 0x165c14d8787170d 0x74c6338d3305f2 0x21ee71a887a9c43)))) (q (q (q (w 0x39a399c2a10e65 0x66c7344e81802a 0x3a3619b879c9d13 0x3a56300856908b6) (w 0x191274bcb8b1cd9 0x159430085f319da 0x69e0dc8769034e 0xb0c3268e950c91)) (q (w 0x1da43cd80bf034e 0x1c640058e80834f 0x13f464187850862 0x3a24176831d1396) (w 0x3a0665c828499db 0x3a5628f820508b5 0x69a74cc4c91929 0x74c5a341a793c6))) (q (q (w 0xc147088e3e9d37 0x144271fc4c302ee 0x2af274ec1bb0676 0xc3464b4abd8f46) (w 0x32d60c18cb49d3f 0x1c622dbc4c30b6d 0x3a863c289890b06 0x387a632c0fb18c9)) (q (w 0xccc22a4ea381ba 0xf1400580151d4b 0x31fc264884f119a 0x3192753c98f0b12) (w 0xd646324ea983a6 0x447304eab83a6 0x36c0698cf7078a 0x225427e8dff0c02))))))) (q (q (q (q (q (q (w 0x262756c19b1b6e 0x320a04cc3c100ee 0x16f474f43c18336 0x352475382f68b7b) (w 0x111469c4e9f8c52 0x3a9e05980e69a73 0x3ab2757ceab11bd 0x10ac2794ead8782)) (q (w 0x2a6e54d8bdc9d63 0x275429a85ff0515 0xa2e2a4857d1882 0x1f9c082826b189d) (w 0x313e15287e10fde 0x225c0d387751d35 0x69e0e98c4f10ee 0x313e3fb8e89113d))) (q (q (w 0x335c6278733034d 0x4943148b3a834f 0xf0a392c8950e4a 0x2fc39287e90542) (w 0x117c0d38551112a 0x23020d3cdfb0c32 0x19242c183c38c02 0x13f259dcced0c9a)) (q (w 0x192417b8c4f863a 0x33dc627871499db 0x33b430088c108aa 0x309c5a44b3b9676) (w 0xa34072864d0c92 0x3ad63bc8b149d67 0x29275bcddb10f9 0x13cc0cf80310806)))) (q (q (q (w 0x320c2ef8c27173e 0x3a844c4845d084e 0x33dc1e1403185e2 0x17e430c42f185ee) (w 0x177e58e84568787 0x2c763158b571cf9 0x193432485151691 0x23347488cf496af)) (q (w 0x33d61e28332973f 0x1fec3008e070022 0x23345cf84551586 0x19245ab83c2973f) (w 0x30661828c189d23 0x3326129806d1991 0x57c15b8d511b91 0x2f520afc9a710ca))) (q (q (w 0x341a750c77d0d0a 0x6143fb4d0785f2 0x12742784eb9902e 0x20ca75ec4111d77) (w 0x3d441a4ebf8986 0x19fc3e889fa9d83 0x20ca3e8c305020a 0x5ec4144d9b9b36)) (q (w 0x30aa762c80b1d87 0x15f462089d50bfe 0x96e12d82069857 0x370263cc18518f1) (w 0x17b415f48ed91da 0x2d2432442bf8a4a 0x2d261268bcc8a4b 0x38ba6e0c1d31b01))))) (q (q (q (q (w 0x15942b685c704da 0x171e128824f0f72 0x20cc3dcc4c30fa1 0x192c3008a5a9c5f) (w 0xbb406c818f13be 0x296e20a8eba93bf 0x3f645f80fd0205 0xa12081c6d90949)) (q (w 0x1e7a0a6c14f029a 0x53e0dc85651cf6 0x1296035833b16d1 0x236a323c0670c8d) (w 0x394436cc3291afe 0x129424e84970766 0x25541948d6307de 0x2e123cfc9930abe))) (q (q (w 0xd7c4d248db80ce 0x157c4954b858b36 0x39ee2a083ac8abf 0x117275dc06703d5) (w 0x6147234ec781b2 0x3b26259882e9c8f 0x13bc275849716f1 0x277606689dc9d97)) (q (w 0x30fa766c5991a3d 0x3fc4444ecf86aa 0x15642ad890881ff 0xe34010833e9113) (w 0x3ec6404909872a 0x32c06186789903 0x7c01085129da3 0x3b4e15787f6803f)))) (q (q (q (w 0x225c76acca5101d 0x251e4a38a329daf 0x21f2519c00b0665 0x3b6644288831d36) (w 0x3a5276dceab106d 0x3afc15f421d843a 0x3b7606e88949d2b 0x13f276fc0db116d)) (q (w 0x3a8c17b85fd02be 0x57e3148ae71c3e 0xbde1d680530745 0x2b9e1e08e9f1d59) (w 0x11aa74fc0c31c59 0x2fea751c0f906c6 0xa4c2954bfb888e 0x472756c9ef15e2))) (q (q (w 0x3b8e07a8ee182ee 0x11aa47dc25311f5 0x2dac1484ecf9d9e 0x1c5422d4b6b8c96) (w 0x193411086010b22 0x1646173860313b2 0x2232301c1771051 0x3b9648689191bb6)) (q (w 0x237c773c2a5112d 0x22746ed88769dd3 0x3b9677282a5113e 0x39b2775c2bf1149) (w 0x28f46a28565045e 0x1b5434280631aca 0x1df455f881f14ce 0x3a6c0e9826b194a)))))) (q (q (q (q (q (w 0x243448c888d114e 0x2afe7508e9a80c7 0x227c44e88770bf2 0x3ba403182a50c32) (w 0x3bac44b4063817a 0x18a750c4b1113e 0x18e77285590ad2 0x3b966a28e6d0ac9)) (q (w 0x3bae48e8ddb1221 0x3ade46b8eb711a9 0x227c44e8abf112d 0x3bb631482a51576) (w 0x3bb40228deb113d 0x37ae03185510aa6 0x37ac777c2a51135 0x3b5a6f5c0630aa6))) (q (q (w 0x238c75b80650ad2 0x37ac46b88d511b2 0x154c2a88eed0b8a 0x2c54413406580c6) (w 0x3b6444881d30ef2 0x3bb403288851176 0x216a031c0630aa6 0x2afc3fa4065894e)) (q (w 0x3ec59445539d56 0x23e444f87f718be 0x154e13586290aa6 0x12c415f80450ff9) (w 0x1ffc3f987e91006 0x1f4441b40459d56 0x11447c891d0962 0xfb476a40458aa6)))) (q (q (q (w 0x225c75b87ef0ad2 0x18c02288d711a6 0xfb6755887c808b 0x18c02288850fce) (w 0x18e6f18a3a808b 0x234a2a9c4b1057d 0x154c3fe48bb9d56 0x229c0d3889c9477)) (q (w 0x69c3fa4abf9d12 0x13720d3cabf0ffe 0x13cc30088c1076a 0x57c1788dff1b6e) (w 0x18620afc45f15ce 0x15440af87ff1bf6 0x57e7558045034e 0x1140af8b3b113d))) (q (q (w 0x57c59d889682bf 0xe2c49b4045808a 0x69e14f88a682bf 0x11439980450ffe) (w 0x29e450b438b9d56 0x69c3ff8073030a 0x23fc497881f082e 0x1fa20d3c86706b2)) (q (w 0x3aa402282a10546 0xd64022838b034e 0x114150889e834f 0x225a0d3c1a71232) (w 0x69c46f80450542 0x69c55f87fe834f 0x1ffa1c5c9191d5e 0x24641c58edd1d5e))))) (q (q (q (q (w 0xc430c438b808a 0xa847598dfb112a 0x114433838b0546 0x39e404e4031834e) (w 0x11601888a7111a 0x229c22f84d702bd 0x26c2022c031008a 0x8f45b68597094e)) (q (w 0xaba04ec6110c52 0x13ba0afc86713be 0x12c420b8d63029a 0x25544c98946829b) (w 0x136c1a9814d0eae 0x1b543428a3d0396 0x12c44fc85970372 0x8f63128cfc834f))) (q (q (w 0x1f0c32b8b770bd6 0x27e42d081a70ee2 0x69e0dc8b0f0962 0x1dc40a6879f0dd5) (w 0x6e4258872b0ec6 0x1da41498e508717 0x53403587590eae 0x1b543428a3d03da)) (q (w 0x22340dc81a70716 0x1d5a035c923118e 0x1ffc0c284ef0772 0x207c4978417053e) (w 0x69e25888a702be 0x171c16280ff162d 0x264c1f789dd1ca2 0x1d643ab86850ed2)))) (q (q (q (w 0xe2e49188c70ec6 0x1ac1c58dab09dd 0x243425881a7111a 0x57c40f892f082e) (w 0x38f449b406b914e 0x1142aa88a700d6 0x237c43688ff0062 0x1db43af879e808b)) (q (w 0x1bac37886f30e4e 0x396c74b406b8962 0x15946a2876314ce 0x1ae135806b029a) (w 0x22520a6ca4b08cd 0x57e43382af01b2 0x2daa0d3c9f305fd 0x1804303864b07b6))) (q (q (w 0x38c1798bad08ba 0x2284449806a85e7 0x112461f406b8372 0x1a8c350876912aa) (w 0x279c08e833b06aa 0x61403980fb0dd2 0x229440587e9082e 0x225c449889d1142)) (q (w 0x1140af82af0542 0xd541f542ff8062 0x305c50b87590676 0x27425381e309de) (w 0xa5c14c82f916da 0x27620b895d12aa 0x15946a2815509e1 0x9ac04e86eb0eae)))))))) (q (q (q (q (q (q (q (w 0xa94761409d882e 0x554560809c82ab 0x2294405806b1156 0x21dc44b889d1142) (w 0xbfc15182a5017a 0xc4022860d02be 0xa8415282ae80d7 0x11466b806b1136)) (q (w 0x1c9415740458062 0x117c7058cd71d66 0x20fa035c0450062 0x219c40f87ff1c7e) (w 0xa344d38937055e 0xab204ec2af017e 0xc4157809d0b22 0x2b9c453409d80d6))) (q (q (w 0x1ac022845f013a 0x27603588a6808b 0x20fc0aac7b9126d 0x11404e84d702bf) (w 0xc6035803108be 0x11631282fd0cad 0x282204ec19509f1 0x105c44442ff899a)) (q (w 0x150c60e438b923e 0xfbe2d78b4e87d7 0x1572224c19709ed 0xb3c52344d78ed2) (w 0x13760c284db893e 0x158a2aac9631051 0x68413e4563839a 0x16461358a670d0a)))) (q (q (q (w 0x171e22e8edf08a9 0x240448787a511c1 0x158c5b882988c4b 0x1c9613580c30196) (w 0x2dc43b6833b1b31 0x1c946a2811b0de2 0x1f2416682c70db6 0x9ac0dc80731cb6)) (q (w 0xc0c0eb8b428e67 0x1e96101813c8f3f 0x115c24982bb02b9 0x18ac324862b089a) (w 0x6bc304415d89ee 0x4c3d241ad835a 0x1614175864c8f4b 0x1616263815c85d7))) (q (q (w 0x355a444c31d0c91 0xdac239494787f6 0x2d4073845693bb 0x320c1e249df8896) (w 0x277c17681970e2a 0x277e00988571516 0x1cc555822d03d9 0x1da45f449f38372)) (q (w 0x277626589dc93f3 0x2afe4078177105d 0x35ba573c4cb1875 0x2f8416a4b1580da) (w 0x2c5f18d91065e 0xe0216ac011002a 0x2a2a594c3f30022 0x4400a83c5065e))))) (q (q (q (q (w 0x11025a1c4331a4e 0x131c5a18e6919ee 0x66c6a484f71906 0x2d3e2658cb69687) (w 0x2b9c2c287011cc9 0x425a1c19b1686 0x2dae2c28e6118ee 0x3c1e2810d08f5)) (q (w 0x2db42258b6a96db 0x2e025b5c5851686 0x2daa5b6c6450bf2 0xb3c3764b6b857a) (w 0x47400e811896ef 0x7641b18c649703 0x30ee0ce80a8982f 0x1834282853f0a61))) (q (q (w 0x1eec56b87bc8a63 0x140438d859915aa 0x2aec4464ad58ad6 0x7e40ff826695af) (w 0x2a3c02e8c2284cf 0x30fe466845480bb 0x1caa632c2cd1c25 0x10545bf4cb78d0a)) (q (w 0x33f629f851c96ff 0x11aa693cd850b99 0x2bc64aa8af1171a 0xdc40d581af0a6d) (w 0x363a29bc8570c2a 0x22d26c8c4d309a2 0x5cc57d48b58a92 0x1cd20b9c1fd0356)))) (q (q (q (w 0x7f600780090026 0x36ae1ac84170f55 0x2cb262bc57d18ad 0xd742954db78c52) (w 0x152c50641d983b2 0x1f92295c1af0352 0x37ee0fe8deb854a 0x3092686c4171a19)) (q (w 0x37ec4644c25894e 0x3c00980091bff 0x384e1f983809c17 0x217471fc54d1419) (w 0x6bc0d48ada9ca3 0x232228dc51b0b26 0x164e00780130012 0x14ea56dc4b31049))) (q (q (w 0x6bc0d5860d1a2a 0x15b44648d15882e 0xd543c6873110c2 0x1da4222835306b2) (w 0x3b3c233846b117e 0x213400780090026 0xffc5574e6190c6 0xd4c1bf83f314d6)) (q (w 0x9341298d15002e 0x1ac438856b0bae 0xe1c00780090026 0x1c9c284845f082e) (w 0x5e43687430f22 0x5d400b8e9b0e95 0x3c004801309de 0x1d5c3a18779082e)))))) (q (q (q (q (q (w 0x1e3468a401792aa 0x15ac286886d0ed2 0xcec430803110e2 0x39842f8835306b2) (w 0x142400b846708d6 0x30cc1bf4017870e 0x6ac007817315f6 0x1d2c7558e0a8357)) (q (w 0x2400985c50356 0x217422f8387001e 0x7dc28d4017802e 0x23220d5c1af0352) (w 0x3c0048013002e 0x7de16787c8802f 0x212c00b80fb1bd5 0x3c00480131192))) (q (q (w 0x212c1508846802f 0x209228dc86d07ff 0x14fc3a581d3181e 0x2400985c50356) (w 0x1d2a412c26b001e 0x5cc2b4861b13a2 0x269c326864910ea 0x3c00480130b8a)) (q (w 0x1cac533882482e7 0x1cc22a833716d2 0x1d2420b81730896 0x3c0098009002e) (w 0x2da20b9c86d0a36 0x2fc19b827f196e 0x112c4ed807308aa 0x4c00480170e92)))) (q (q (q (w 0xb0c28d826b001e 0x21b44258deb02e6 0x2096176871482e7 0x2fc6a28cb70aad) (w 0x1c3422a89db066e 0x112c00780090026 0x9ac00b8749082e 0x2400981730a36)) (q (w 0x212c4368deb001e 0x140c087810c802f 0x5ce00780131bd6 0x2400987491192) (w 0x5c253884b001e 0x18ca00bc01715b6 0x183c6b881ad077a 0x303228dc44b0406))) (q (q (w 0x1c5c19e485d85fa 0x20b60bf882c955f 0x39420d5c54d0355 0x83256dc1af0352) (w 0x7c3b8868504d6 0x2b94106401f8196 0x30360de89e30ed2 0x1a8c00f882d1551)) (q (w 0x6a472880cb181a 0x164c00b8853035e 0x6bc0d48e3e803f 0x164c00f83fe905b) (w 0x6bc0d48d68803f 0x164c15087348353 0x6be00780090026 0x21c40d5856b0e19))))) (q (q (q (q (w 0x3c00480130b8a 0xffe2c9801710a6 0x74c07d853710c1 0x1b4435481e90236) (w 0x9ac10686f10de6 0x303603381bd0196 0x83465bca0b03d1 0x151c3a5826b03a6)) (q (w 0x1c340de8067181a 0x6bc3b280cb0352 0x24009801f0ad2 0x164c00b8853001e) (w 0x1bac70d86f0803f 0x329440341a984d6 0x6be13582810192 0x14de2a382af0a6d))) (q (q (w 0x39cc0dc81a9035d 0x1d9429b874b15b6 0x3c00480130542 0x331c4304537821e) (w 0x1c3415087651bb6 0x171429b81ab07fe 0x214c00780090026 0x1cd400f8593002e)) (q (w 0x37ec00780090026 0x1a1c0f440178b26 0x14dc60e806710ea 0x1d2c4f881d310e2) (w 0x1d940dc8dfb149a 0x4c00780090542 0x6bc0338cb6803f 0x74c43885690a6e)))) (q (q (q (w 0x151c3a589f11bb6 0xa843b281b9003e 0x4c00780091bf6 0x32c0618cc2803f) (w 0x351463281d1058e 0x1a144f98aab145e 0x6e4431884d0daa 0x11720d5c26b00e6)) (q (w 0x9ac6a281af817e 0x3a417f874887ff 0x1ccc43a811b17ba 0x5c42c8863109a) (w 0x3c009800900e6 0x1bcc4ae86a9035e 0x1e7419b83ff0dd6 0x21c42b581ab0ee2))) (q (q (w 0x1d5400b88591676 0x1c741508765054a 0x4c004870d003e 0x27c43a541ab801e) (w 0x6ac59d860d10e2 0x1c3400f82a10eca 0x216400780090026 0x131c319401f802e)) (q (w 0x112c0d682030a36 0x13340b941ab8c1e 0x6ac2c289de82e7 0x3aac3a482a102e6) (w 0x33643a58e0b021e 0x20b438e801710b2 0x4c0078009003e 0x7e0868476802f))))))) (q (q (q (q (q (q (w 0x5020b9c3051c11 0x5c39a41ad8996 0x5e00780090026 0x80e1288b7505a5) (w 0x7e2668613003d 0x4c00480171191 0x183c2394017801e 0xe261c4850c87ff)) (q (w 0x299c3bc87c31075 0x13341ff451b8dfa 0x1d2c2a3824487ff 0xcd415087651bb6) (w 0x164e2a68a268a6f 0x398a399c2a50e69 0x3aac3a54807802e 0x20ee265805a905b))) (q (q (w 0x11a2426c4c700b5 0x18bc32848638bda 0x1cc65886a68ca3 0x21ce4398a2690eb) (w 0xbc1d349df8746 0x146411083d7038a 0x10f46ad402f944e 0x2dd6222879895b7)) (q (w 0x74433c85630766 0x2b1c4cd85d2981b 0x3cc4e445d38ad6 0x32de06d84589963) (w 0x201a661c0c30cdd 0x545f1cbe30016 0x132468ac42b1936 0x356e27b8c8309fa)))) (q (q (q (w 0x35a64f189651b29 0x179a6cac5eb0c7d 0x6e47154deb8a86 0x177c44a4dfb8186) (w 0x38fe54681ec9c37 0x1044728c49b09e1 0x39860398e288823 0x22aa1f7c37707dd)) (q (w 0xeaa731c8910542 0x3aac47143ab80be 0x398c49b4e73923a 0x273c7558d369cc7) (w 0x72401d845c939f 0x23d4755891d0a7e 0x9e430c84570896 0x26e40f44e79939e))) (q (q (w 0x72429f891d03a6 0x186473c80bf006e 0x9e40d8826b139e 0xec0e449b980e6) (w 0x31a273cc45d19ca 0x7242a68345116e 0x238c73cce79006e 0x26e640182791372)) (q (w 0x3ec54fc1d3153d 0x2a6e1358a9a9d13 0x38ca4dcc9b9126d 0xd1445b4e338076) (w 0xd645484e979956 0x2b3c4dc4e9b83a6 0x140458349b9926e 0x26e64dc8e62959f))))) (q (q (q (q (w 0x1d6a32cc0370cb1 0x2a34555475b80e6 0xddc5804a8d80e6 0xb3c14243778c2a) (w 0x113c6084b018192 0x398e16385629823 0x3ade16885730c85 0x1c4434b82750cd5)) (q (w 0x31b414b4275867a 0xf261e4833e8d2f 0x2cea567c1b9159d 0x2dac2c28c83173e) (w 0x2cc05a8ea7032e 0xa9a636c44b08ae 0x131c4064ec39676 0x33f62828cfc9dab))) (q (q (w 0x34e21a3c347196d 0x144439781bb088e 0x14bc298472f8ed2 0xe12297c5051a6e) (w 0x14c6002807f1cf6 0x1dce441854d0ee5 0x26ba348c4b10d21 0xdac00549af98a6)) (q (w 0x2c9c2354be197c2 0x2c9e07d895517d6 0x1c843c58c5b0aad 0x14fc282860d164e) (w 0x2c9e6308597082e 0x363a629c34b08b9 0x11d265bc4330852 0x320c279812307e6)))) (q (q (q (w 0xd142c941238996 0x164e2fe85fb1382 0x2212124c249013d 0x2b1a69cc1eb03a6) (w 0x39ee30e8943132a 0x5023dbc7b712e5 0x364c29d4ed78c1e 0x3b665ad82989b27)) (q (w 0x33ca76ec305104d 0x33ce1398cbf088e 0x319c6f184d1187d 0x3b7e225888f0c16) (w 0x211c76f8cad10ed 0xc3c7474edf911e 0xc3e153888f1596 0x211c18788651289))) (q (q (w 0xaf4749430f911e 0x319c6f184d11b1e 0x182c2258edf061e 0xfc2187c88f0c52) (w 0x3ec0e98881030a 0xa9467688ed0fce 0x151c44286290c92 0x21fc43b888f183a)) (q (w 0x2fc63384a7061e 0x193c4d085d91c3e 0x223c3058c1d152e 0x223c187887f00d6) (w 0x176655d87e680d7 0x1ac432894510ed 0x21f2035c88f108e 0x363c755848918d2)))))) (q (q (q (q (q (w 0x32b43f38c671bc6 0x26842c4887715ae 0x2214305864f108e 0xc3c43f806b19b2) (w 0xfdc27d406b911e 0x3624350430f8632 0x306444244898232 0x15342a380f31106)) (q (w 0x224415286190fce 0x1ad4445860f00d6 0x27d2432c87d104e 0x23b60e98dad0a36) (w 0x219443f87b9104d 0x2196035889110ee 0x22442a985351115 0xe1c447803100d6))) (q (q (w 0x2aec157453590ca 0x14d64478535110a 0x279a4d0c4b9104d 0x140c23980e906a6) (w 0x285a60cc44b0c1e 0x30642538e61161a 0x2194039888b082e 0x14d443f860f0896)) (q (w 0x1ba419b8454961b 0x140734ced80e6 0x217c1c084571b13 0x112c3078479197a) (w 0x14d405a887e9c3f 0x3a3c75384569d1f 0x112c5868cd71c3e 0x21941c3810f030a)))) (q (q (q (w 0x1764404853510fe 0x31f46138ca48bb3 0x29c2586c44b08aa 0x3292538ca670eee) (w 0x112c22a8b610a2a 0x176429a887f111e 0x2c3443b4e1f90ee 0x14d443f85d91c3e)) (q (w 0x14d64328387111e 0x176621384311b1d 0x2aec43283871d85 0x142444785351102) (w 0x13dc18e88769c3f 0x3a4444582bf094e 0x1ac448887f0516 0x14d4440888f10ca))) (q (q (w 0xa9a035ce1f1106 0x112c5cf8cbd18da 0x220c035860f0b0a 0x220455d888f1c3e) (w 0x3364761406b8a6a 0x220455d806b110a 0x223c43283870a6a 0x13f42638cb680d7)) (q (w 0x21960ca853589ee 0x1762636c62f196d 0x176627b84fd098e 0x5dc0798ce70229) (w 0x387e55d87e7104e 0x30ba747c1970bb1 0xa6444885f3099a 0x22146b381d3060a))))) (q (q (q (q (w 0xc6441380f319ae 0x1a844f7895d0bb2 0x1cc74788091c3e 0x176643b8abb0fce) (w 0x5dc07981170f85 0x224425388271286 0x2fc753899108ee 0x202422589db18fa)) (q (w 0x183c55d87e700d6 0x1b0c240816e9323 0x3cc4fb87c30b3e 0xf1c182894302fa) (w 0x11041298891104e 0x1f2c25384cd0812 0x21942248c8309fa 0x21e44c88147032e))) (q (q (w 0xe1c26f806b110e 0x222c55d87e700e6 0x1b5466c8d3882df 0x17542e987971106) (w 0x14d2240c06b0c3a 0x14d612987cb033a 0x2aec3f380730902 0x13ec0ce87ca8903)) (q (w 0x2cca2e9c4090836 0x3364441856b0a6a 0x174c0358481118a 0x31b427d44819116) (w 0x32dc27e45358cbe 0x67429a85d38992 0x2aec3f389cf1122 0x111c6068bea8a6b)))) (q (q (q (w 0xd5419d850b036a 0x1ba471f89810d42 0x5f458a83c713ce 0x133c26488271b1e) (w 0x1cc4438879094e 0xc6427b450b81f6 0x142c361c6650bab 0x3aac4428cd91106)) (q (w 0x2aec3f3889100d6 0x222c29a87cb04a6 0x1b0e26686c28dd3 0x1b0c20d86e910fd) (w 0x224444585350f96 0x32d422488088dd3 0x142c2e887970d56 0x15ac07d841b04a6))) (q (q (w 0x3aac4428cd91106 0x21960358abb0fce 0x6742e9819d09ed 0x222c43287cb0ba7) (w 0x1f9c75588850b5a 0x27746c748659576 0x344c307844b1382 0x359c3f3499190fa)) (q (w 0x25cc3e18a671576 0x273e182888500d6 0x273c4c8816f0901 0x5bc73d49cf8b8a) (w 0x17144c88cd91106 0x264641384a700d6 0x129c4e7c9cf104d 0x29a24fbc06b15aa))))))))) (q (q (q (q (q (q (q (q (w 0x74c24084a71dba 0x220c6f4887d02de 0x22142e2860f13ee 0x332c61b83fe82df) (w 0x198a240c4cd0c02 0x3074240842f061e 0xc3e266860f1bd2 0x307424085d50cc5)) (q (w 0x120630786c3099a 0x27de17c8d67104d 0x30ec3e5806d025d 0xd4c1ce839b047e) (w 0x18044ee83ff0b7e 0x1df453389f710b6 0x222c6628885170e 0x120460e8cc1198e))) (q (q (w 0x133455d87e71106 0x4be30786c30b2e 0x4bc66c8dfd061d 0x176443e412f8d86) (w 0x18640b7888b0a9e 0x153c1f6416f8c1e 0x2b52187cabb0fce 0xc3c4458883169a)) (q (w 0x1ac442816f10fe 0xc3c2a683ec861f 0x5bc43f8abb0fce 0x2924102430f910a) (w 0x196c2cb8a0d1956 0x130c3368a670f86 0x187421b8827060a 0x17ec55d87e700d6)))) (q (q (q (w 0x37a42c98de90bfa 0x21f40e9806b0c6a 0x2aec3f3830f1d56 0x8160b7887f110a) (w 0xe6e0e9829d104d 0x1df45338d1d104d 0x27042f08597170e 0x17f41cd888b086e)) (q (w 0x21f410286191106 0x21fc18781d31d56 0x2aec31a87e702de 0x26920b7c88500d6) (w 0x1ebc4f7876b0712 0x220a102c5010f52 0x25944c98ac70ca6 0x358c187c7590eae))) (q (q (w 0xc3a1c4c06b0c3a 0x1dca187c06b0c3a 0xc3c2738409158e 0x22121cdc06b0c3a) (w 0xe761a9837116fa 0x2e4a1f6ca2b09cd 0x6260c489c9083a 0x220c43e8e9d1d9d)) (q (w 0x17c44428afb198e 0x119c0e581d306a6 0x1da44aa8beb08d6 0x221c43c87590eae) (w 0x1cbc39145d981f6 0x17c4631833b094a 0x119c0e883550bda 0x25545f5846b130a))))) (q (q (q (q (w 0x26a443744a581f6 0x1c843c58a6b1422 0x2c9c441856b094a 0x21e40398eab110a) (w 0x2ea2361c06b110e 0x15ac28087670e22 0xd7c4418a570d36 0x22142a68ea903a6)) (q (w 0x1b0c43e8cc7183a 0x21e4273849b092a 0x1ac07d864f110e 0x14da2ecc88d0bb2) (w 0x1c4403c866b015a 0x6ec19b8049074a 0x274c3b3850f0a1a 0xd4c52b856b0a02))) (q (q (w 0x3aa460b81d31106 0x331c60e88850a9a 0x1764204841710fa 0x182c43c81890f96) (w 0x1ac15287e701f6 0x21fc29bcab9111a 0x182c59a88508bb3 0x1ed469f87a88d87)) (q (w 0x3aac66c88848e5f 0x21fc3058de910fa 0x1dce44682a50fce 0x10242e9850b0f95) (w 0x151c43e84fd09ee 0x1f9c43f806b183a 0x9343b98883054a 0x176444081970646)))) (q (q (q (w 0x94c28545d3911a 0x14d427e87cb0812 0x16ec3328cc710fa 0x1ac42385d31612) (w 0xa943f3887f0c9e 0x1dcc441888d032e 0x158a285c5d91102 0x2e0c5ce853584e2)) (q (w 0x1a9435081bb12ba 0x1b40be8b151c7e 0x2e0a2e9c0fb04a6 0x2ff24d2c29b0a6a) (w 0x26942f981bb0f5a 0x1eb607d8b83173a 0x1cc055843910f9 0x77c57249a580be))) (q (q (w 0x257414d8b830f5a 0x46c35186a10ed2 0x21c4d28169017e 0x209c10485d30f96) (w 0xbe41898317128a 0x3ec423888710f2 0x65c43f82a50fce 0x22043b988830ad6)) (q (w 0x77e446806b0bb2 0x22147558d5b10f9 0x22040cb81df0a16 0xa943f3887f0bb2) (w 0x22120efc5c5111a 0x272c43e8eab19ae 0xa943f3887f032e 0x142e0ef888b111a)))))) (q (q (q (q (q (w 0x89c18c848d02c9 0x178c36183f509aa 0x14142ca8deb1b8a 0x16b43bf8c430a86) (w 0x1ac31a8847177e 0x174e7558e02844f 0x222c2858227110a 0xa943f3887f03be)) (q (w 0x2d045c341df911a 0x89e4ae89ef13ee 0x310c2a18ae91b21 0x142e42385ad0efe) (w 0x10c1ae802b0ced 0x82c34685290dbe 0x1d6c0f585f304e6 0x27bc36887270532))) (q (q (w 0x1a9c17d830112ba 0x1cc55386a50d42 0x3cc0e98cc110fa 0x22142e2888710f2) (w 0x2204413817f0a16 0xae44681df025e 0xae0158ad70fcd 0x1f2c021c0f30311)) (q (w 0x18c42538b6f104e 0x182c42386610cca 0x4bc440802b1116 0x223456b87e703be) (w 0x186462584728313 0x14a630586630c02 0x14a42538043104d 0x151c5b040439116)))) (q (q (q (w 0x1e5c3558aa710fa 0x21f42fb88828a53 0x3cc2948d351afa 0x134c41385bf02fe) (w 0x1f2c5b786310cc6 0x6242cb823f0086 0xac445860b108e 0x1ac0ef812f1102)) (q (w 0x93456b87e7111a 0x2042eb4043862e 0x1b443c880a111f6 0x20603682530d26) (w 0x2a9c4428cc710f9 0x20437e86a713ee 0x10c015888b083a 0x77c097888102fe))) (q (q (w 0x2b5c3f380f3111a 0x206423894505d2 0xcdc0f28af315c1 0x2fa463781898bae) (w 0x1be437e87690f22 0x22144418d670ad6 0x21f403585470a9a 0x2d84079817f154e)) (q (w 0x4bc440802b1116 0x22340ef8ad70fce 0x27c2298b64847f 0x29c5cc80790eca) (w 0x21f411f84090156 0x22040bf8043154e 0x3cc44681df025e 0xc3417c8ad70fce))))) (q (q (q (q (w 0x2043e580870326 0x254a11fc847128a 0xdc4028809f0c0a 0x2ac053887d00f2) (w 0x21f204fc409082e 0x27c2258cc719da 0x1a844ae89f7110a 0x1f2c0c98087047e)) (q (w 0x211c4a2830d0102 0x5fc021802b1116 0x22340ef812f1102 0x20656b87e701e6) (w 0x1cc73084a71831 0x186c1018178813f 0x15ac11382fb0bae 0x153444288831ace))) (q (q (w 0x27bc3c88b61198e 0x1a84353896512ba 0x51c30588870d46 0x3cc04f887d00d6) (w 0x222c56b87e702fe 0x77c09788810056 0x6242874179911a 0x6263b887970a1a)) (q (w 0x182431789c11b1d 0x624533829904d2 0x301c28081d30ad6 0x2d942a688851106) (w 0x1ac2258b61198e 0x27c43e81790c16 0x22040bf802b1116 0x3cc44681df025e)))) (q (q (q (w 0x276a04fcad70fce 0x18f430d8609194e 0x18413a41798896 0x2fa40f58bfd036a) (w 0x1dac2e48c0f18de 0x1ebc3978a670daa 0x74c2b581790f6a 0x15344428883180e)) (q (w 0x221c43c8b61198e 0x8ac43e80f300d6 0xc8c1618b0905b2 0x105420e87cb0326) (w 0x211c040809f082e 0x2204015888b0c16 0x1f9c44681df025e 0xae413804315ae))) (q (q (w 0x186c08c8a59158d 0x140c644888301d2 0x129c5b2854d198e 0x171452284eb10fa) (w 0x10e5b0844b00d6 0x10a040c0f3104d 0x2044ed80bf127a 0x1f9c0c2806b093e)) (q (w 0x22040158809054a 0x360a021c88d025e 0x186c13885a9140a 0x27bc1138299095a) (w 0x1404244823912ba 0x2a9c44186a50d42 0x21f42a480bf00e6 0x199c5b089db0102))))))) (q (q (q (q (q (q (w 0x1ac24f864f110e 0x1f9c0158809030a 0x182c0978881054a 0x222c285888503a6) (w 0x1f9a015c88d0086 0x335c44282a50ba6 0x10e015887f111a 0x193c374859710c9)) (q (w 0x2234021802b10fe 0x27e0ce8d5a8103 0x1f2c097c2531af1 0x222c11386cb013e) (w 0x182c6f488830086 0x21f4663888503a6 0x223455d87e70102 0xc644f78bee82f3))) (q (q (w 0x10840f584fb0d96 0x363c129806d099e 0x222c04f89c10f96 0x182c6f488830086) (w 0x21f4663888503a6 0x223455d87e70102 0x22040bc862f0c02 0x21fc021888b0a6e)) (q (w 0x1d044fa402b8056 0x342c3e187bd14ce 0x98c21d85e70b2e 0x1a842a789c90f96) (w 0x74c4768beb1116 0x12c40358cc7110a 0x1f9c07d802b1122 0x2da2021c88d054a)))) (q (q (q (w 0x1a843908bdd1a32 0xe2424d8495094a 0x335c66c888b1106 0x21f47558073110a) (w 0x1ac44388790086 0x1f9c01588910962 0x1862021c88d054a 0x13fc02840818a92)) (q (w 0x105c3b5887d0a1a 0x2b544b487af110a 0x1ac30e856b158e 0x74c04a882680a3) (w 0x1ac0158891013f 0x5e644682a50fce 0x22120c4ccd71119 0xe8a0bcc18902f2))) (q (q (w 0x27bc43e839d0a8e 0xcdc4428409082e 0x14456a89690f52 0x5e4445856b158e) (w 0x2244446806b0c3a 0x146021887f0056 0x231464283530735 0x1ddc43e85f7110a)) (q (w 0x1eec3de841712ca 0x222c187865309ce 0x187402888830102 0x183c015889100d6) (w 0x146446804310fe 0x4542f981e10a21 0x299c35587691706 0x5fc4b187c30f76))))) (q (q (q (q (w 0x3a44138095060a 0xdf457d84791106 0x1d9402c809f110a 0x31f405f80d5066e) (w 0x202422589db08aa 0x27e307806b093e 0x21fc04f89a100a1 0x223415287e70086)) (q (w 0x1ef2021c02b1122 0x14632a87c314e2 0x27e05f833715c1 0x16520bcc7d1104d) (w 0x62658482e90b62 0x175a0efcd8d1281 0x3ec0ef420384a2 0x5e444842278962))) (q (q (w 0x335c0b741798056 0xac44880431102 0x26444e74239911a 0x22040b782391116) (w 0x223401588910086 0x21fc5a681788087 0xae01588910086 0x10e12c87a30565)) (q (w 0x2dc23b848b0c11 0x112c22b80b78166 0xfba0b7c5050c2a 0x15fc6b541798c2a) (w 0x2edc1c04239919a 0x1014124423f985a 0x2a3c02e837e8493 0xfcc4bb895284eb)))) (q (q (q (w 0x131c6b842b387ee 0x32b46f1430d877a 0x184c6f0430f8c26 0x12e40bf84ee86e3) (w 0x1ee03f807a8713 0x286203fc3b51195 0xe6e2d984d30c26 0x2320bcc53d02f1)) (q (w 0xdf464f408d8446 0xe761a289e88447 0x285a1f7c0db1649 0x11e423b8353094e) (w 0x1fe03f8350880b 0xcc2229cc7d08aa 0x3b5c19285030166 0x122625c8cba864b))) (q (q (w 0x124a245c00d1b11 0x279a01cc4550072 0x18bc21744a580de 0x328c1238a18885f) (w 0x276a256c6290cc6 0x112c63e850b864a 0x136e30e84da8a1b 0x14a63b4896514e9)) (q (w 0xf8229bc0cb1985 0x32440840338066 0x15fe43f83e18fe2 0x24c219ec0210679) (w 0x3c452e45958c4a 0x65452f40eb81d6 0x1474551832e81e3 0x16ce40387388b53)))))) (q (q (q (q (q (w 0x21a20e1c5a90386 0x19440084017802e 0x233428c45a98b72 0x16fc6578cfc8b7f) (w 0x172629f8505119a 0xeee06980db0775 0x2d3a298c5310389 0x379c52e45d3833a)) (q (w 0x14fc29745d991b6 0x27621e809c8a5f 0x287217fc61305fd 0x14ac00b45f784d6) (w 0x14be290852e8a57 0x2132312c4c902b9 0x133c70b445188a2 0xace26982b28ca3))) (q (q (w 0x102329cb3d002d 0xf1416a404184d6 0x195619488be85ab 0x38aa374c17f1c75) (w 0xca407e472f8186 0xfc607d83f081fb 0x53a39cc3cb0ea1 0x7c1c1414f93c6)) (q (w 0xca61948ece803f 0x3a620d3c55d034d 0x310c5f343838c5e 0x187c23f863e8ea3) (w 0x1dae30e8ac68ecb 0x267a3b9cbbd03cd 0x2d7c59647ad859e 0x22ec47c47af8afa)))) (q (q (q (w 0x1f4604381648f97 0x6a4010801d160d 0x74c3438a2f03d2 0x1f9e0dc850104d6) (w 0x202630984cd00b5 0xe02413c54916c1 0x13cc66584730856 0x211e30085f9076a)) (q (w 0xe4a426c2c313c9 0x21021e4c3950792 0x2b14400486599b6 0x21e658986f290d3) (w 0x1f7448d81d315d9 0x6e4487882719b2 0x1334438850c8fbb 0x246c75588e090fb))) (q (q (w 0x22062cc805090ff 0x1bdc14d488383a6 0x112c61f46f795da 0x243c2e9830d110b) (w 0x1b443ad8aab0fba 0x9ac57c82990dfa 0x3aac47982a1111e 0x2b14400838700e6)) (q (w 0x174e0e985211152 0x1bf403387790081 0x6e4343829903d2 0x24e4447890f04d6) (w 0x183c43e82a11bd2 0x74c4548ac51002 0x1023eec5d311c2 0x1be44f18d450196))))) (q (q (q (q (w 0x221e37e87790da2 0xa62035c2a100d5 0x1ac135888b910e 0x2b144008de9121e) (w 0x174c47081d31152 0x74c68e8840911b 0x182c49c87dd11e6 0x17142c947dd911a)) (q (w 0x243c44685d311c2 0x223c3ee826b110e 0x2b1440088a90542 0xd1401688b49123) (w 0x243c47085951956 0x9ac44388911262 0x17f43ee82a1111e 0x200426f888d0bf6))) (q (q (w 0x2be42e988a9158a 0x246a2cacac51002 0x1c622e9c595198e 0x115c22e83d5089a) (w 0x20840cb84fd1906 0x24e238cc0bf0192 0x2a6c479887d10ca 0x1c646a286eb12ba)) (q (w 0x1ac487826b0372 0x165448d88a919b2 0x2b1440085d311c2 0x174e2268c688b2b) (w 0x18142fe853f0489 0x1f760e98d868e33 0x1d2432c37f0489 0x1d60f481e704a6)))) (q (q (q (w 0x21f607d84b111d9 0x2382361c5ad0d85 0x1462446c91b0aa6 0x3b2a1a1c3431b46) (w 0x34452e86791aa6 0x24042ca8934911f 0x22ee5bd880e9123 0x47a45fc073127d)) (q (w 0x3942323c1190c8e 0x12bc25483b316f2 0x1c5c19e46178c2e 0x379c38180af0c8e) (w 0x23162f88e9c8e07 0xa5a465c35517e9 0x23b64ae8955154a 0x13f249ec34d08b9))) (q (q (w 0x98412d493f8866 0x115473c8d0084b7 0x17d43a98bb084c3 0x14c23a9ce9b0be6) (w 0x289c4ef822107ae 0x28a2110ccfd18b2 0x21da298c7590bda 0x30cc13a402b8056)) (q (w 0x12a422289ac90ef 0x2646246866892d3 0x18ea205c40b09dd 0xf3624d84e7079a) (w 0x80a4cfc0f508d5 0x167c5ff82038ae6 0xef421749a1882e 0x26961e28be0885f)))))))) (q (q (q (q (q (q (w 0x73453386d50ee5 0x26a668b8ca88ee7 0x1d4621b85450ea1 0x2992173c2e70055) (w 0x20ec00849cf879e 0x9c068483b88a2 0x141429e81c093a7 0x184431786628383)) (q (w 0x5fc2598e6093d3 0x27de2698ba093eb 0x88a502cb1915e9 0x9cc29a4a118216) (w 0x11742268e368a6b 0x148c1b44a1788ae 0x2876150802a8a47 0x242c6f485fd18d1))) (q (q (w 0x9ac0e98299110e 0x331c48b4a2981f6 0x28743fe8a291457 0x1c12514c8dd054a) (w 0x2b9c27b84fd098e 0x1c1646e8a2911de 0x20f2517c4d1085d 0x9ac0e98887181e)) (q (w 0x2966036868c9493 0x37a44858a491455 0x19644ef4a498c1e 0xd4c1a28cab141a) (w 0x17f4305893306d2 0x242c2a68de90bf6 0xa6437f88870e8a 0x3ec135827903a6)))) (q (q (q (w 0x1ff452488ef1456 0x3542d9465991fa 0x1c1432c49df81c2 0x196646e8a1d054a) (w 0x11c54b8bc31385 0x74c4454047974a 0x11e30580468e0b 0x283414c88871221)) (q (w 0x26e413580fb03a6 0xd924e1c8f5123a 0x12c43eb82630876 0x22d401683a886cb) (w 0x28ae2a783451956 0x28ac1b28aa11a89 0xda423383530bda 0x1aa43a287c31392))) (q (q (w 0x1be437f8a6713c6 0x17f42fd854f04f2 0x3ec13584b10cce 0x283401b88b486cb) (w 0xde2a783451956 0x9ac371c3650dc5 0xdc66389051d82 0x9e433385fb0bfa)) (q (w 0x9ac07d86e29457 0x307433385fb1386 0x287432c854f198e 0x297e66d88368dc7) (w 0x17ec4e186e306ca 0x153c6638c1d0cce 0x1f9a1b2ca1d0cb2 0x221c51b824d1486))))) (q (q (q (q (w 0x23a413581d31aea 0x270c01b836511ce 0x199c60e85fb0bfa 0x19642a78279198e) (w 0xac452c4365943a 0x7a42ac820f1cb6 0x35d434388870fce 0x74c13581b91bb6)) (q (w 0x17a41238da6841f 0x32c2123c3170bc6 0x221c6b242b1955a 0x2d841b2431784d6) (w 0x23421b2c6590a9e 0x25441746e396c2 0xd9446b81d3012b 0x62618d81889487))) (q (q (w 0x89e5b0822711a1 0x272435083b90dc5 0xa4c19182630fa6 0x14240c4822705f2) (w 0x280c407863510a6 0x626700826b0c3a 0x89a10bc5db042d 0x2c2410b832305f2)) (q (w 0x235463085050b62 0x290c70080950312 0x9e430e8a03101e 0x287432c826b10a6) (w 0x16b4297409586ca 0x33c43178df68313 0x2ba42c089451ada 0x214c11885e30bce)))) (q (q (q (w 0x1b8a10bc5490c16 0x1eb437986a918f2 0x214c584880f0192 0xac4417422784d6) (w 0x9ac19182630fa6 0x203c05f8afc8527 0x1a943d6811910d6 0x5fc07989e30d52)) (q (w 0x359441786f90dfe 0x89c14982f9128a 0x235c0e982170b6a 0x214c46a85490312) (w 0xc5a10bc8e304d6 0x16d446b8b09179a 0x5c2113c8530b5a 0x28c3bf808f094e))) (q (q (w 0x21c46b817f01e6 0xbe44a28317105e 0x235a047c26310a6 0xb0c5df85650352) (w 0x23c6b683230bfe 0x89c135805f00ce 0x5fc5d3408f84c6 0x20ba047c08f105e)) (q (w 0x19cc41740a39962 0x32c2b1832305f2 0x31941c882c30186 0x278c37d85651a8a) (w 0x98c04786bd0d7e 0x236445680a30fa6 0x23e0dc88e304d6 0x28e6878d4b0bc5)))))) (q (q (q (q (q (w 0x235c70085ad1886 0x31941c880bf0d3e 0x1a844f189ef1a8a 0x9ac429808f0d46) (w 0x6e428488e30c6a 0x2a54079882e811f 0x25410b808f101e 0xd9432c82a504d6)) (q (w 0x1524615408f943a 0x5c637180958062 0x152446b820f11a9 0x23445b082178a86) (w 0x238402388e3012a 0x28741b28853011e 0x303c41740478cb2 0x235413581d3110e))) (q (q (w 0x23e66b854911ae 0x196450e88d116c2 0x186430788e8812b 0x91c1914227998e) (w 0x1f9c2b4824d0586 0x1fdc73a8ddb1aea 0x91e2a78cc7183a 0x2042fd85fd006d)) (q (w 0x287413c87f50527 0x196415280470fde 0xac412387ee8563 0x196450e82a5008e) (w 0x17f401b87f4808f 0x9e433382470bf6 0x3ec38242478fde 0x20404a88d711aa)))) (q (q (q (w 0x91c4718cd70c16 0xa9450e865904d6 0x2d842fd89c28563 0x153c6638667183a) (w 0x287432c82470562 0x5f408a42b1854a 0x221c14988f6862f 0x9ac13c81d30532)) (q (w 0x331c47c436581f6 0xd9635a88e506ca 0x196402382471396 0x20ba297c2a5143a) (w 0x21ac05f811502fa 0x1aa456d84570fa6 0x235c0e982990dfe 0x3ec30c8cd70bfa))) (q (q (w 0xac4469821704d6 0xa9402382470a5e 0x91c04a8a1d0cb2 0x14bc1528a1d0cb2) (w 0x2560dc8b00808f 0x221c14c80fb0dc5 0x85e46a826b03a6 0x20bc041c08319b5)) (q (w 0x2544d98cda848f 0x234c0cb880f105e 0x235c1f588e3048e 0x21e204ac8d5042e) (w 0x21ac06487ad01e6 0x65c0ce880f105e 0x1eb210bc26b02ea 0xac613580c91b9a))))) (q (q (q (q (w 0x3024371452f81e6 0x235c0e98c0e8b03 0x257466d88e30312 0x64c3e985810d42) (w 0x9ac0ba852f101e 0x25410b88d3105e 0x2561528047011e 0x254470808f02e1)) (q (w 0xc742fc8648811f 0x9e414940958cce 0x83c41b4171811e 0x6266638a2b0f72) (w 0xa4e40a820f102d 0x624473820f044d 0xb3c149819706ca 0x331c6038c1d1386))) (q (q (w 0x246a0c4c54f16c2 0x297a113c90f041e 0x83c2b286eb12ba 0x278c3d6429384d6) (w 0xa640cb86f9102a 0x241451581d306ca 0x9ac14988e71d82 0x331c6038c1d1386)) (q (w 0x89c0c4854f16c2 0x30745b08c071386 0x11c04a8171198e 0x178a047c08f0a9e) (w 0x200a04ac5e91b4e 0x1f820b8c54f183a 0xb1c1158d250bee 0x15dc2ba87e7012a)))) (q (q (q (w 0xdc3fa8ddb0ad2 0x1fdc2fd85fd03a6 0x9e430e8cc70cce 0x193c2a787f9017a) (w 0x23c3f7832102e2 0x376a01bc2a5008e 0x199c3fa85f9139a 0xdc4008ed30dca)) (q (w 0x1fbc18e87e504f2 0xde152808f008e 0xdc023cb610fe1 0xa9404787ef0a9e) (w 0x1cf42f68a38806f 0xdc50e408f8962 0x74c6778916806f 0x25743d682991262))) (q (w 0x320435186a113c6 0x1ff407d802b04d6 0x5c601b8a28812b 0x1c120c4c60f1bd1) (w 0x2924477422784d6 0x1ff4150802b02e2 0x5c6152803711ba 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,1966243),(15,5172583969359073119696188846784646),(17,1026920227353051161),(19,162730271219717),(21,1474612),(23,41875550220003123967794708519209828517),(24,139103523373143),(25,71335072983976759036248244),(27,1121528811319328840),(28,619037123106298518987569537158),(31,1333086382838702087),(32,13209201878897367883780),(33,9335137994714264248482),(34,210015244501051),(35,1121523860765327384),(36,1459210814321369092),(37,129659876868988179732037639),(40,4686022494356817559590),(42,13825794191),(43,963883583378350223),(44,1108003719927357575),(45,1108007568553951367),(46,1148550411634647175),(49,77078356174465470240923838),(50,1148555360644612191),(53,136902150684724),(58,6003873038891839809186222586249220),(61,7785431311701242953865),(63,76775202269755489650253956),(64,136905708413157),(65,4686035998005518393369),(70,918838238302544004),(71,38386973855493774584840214),(73,389300641935207681905832873525591345864708),(74,72542190689353007771156509),(75,1482899),(76,36391186522030295863961056291794813060),(78,1085491220153868433),(79,14428971029),(81,347129889829874501647611943012970697826452),(87,693269394247027544480156811270),(88,129660319644891343849947155),(90,1761413),(91,74357276821027540949966995),(93,12081062043),(94,67),(103,1033125766064871882756),(104,19949194611137382822494212),(117,14647012049144898576388),(120,123708548292753),(126,119998505593084561550729220),(127,1787976885251268612),(129,307041169708493860410606764060),(139,15975024496765919461384),(145,123709488226457),(147,9408924972659309617328),(148,1860043277261791263),(149,4685864837028946092057),(151,1333127614658977809),(152,1860122994069708897),(154,389329884951174371177438964367626783047694),(159,1585389670891126816),(160,135254830145734),(161,169328817643540),(166,881516676589458967585890795542),(167,126034243279441138918268934),(170,139654620438559),(172,1720444884831576111),(174,139103322226907),(175,17047683159),(183,1040457422702567571),(184,136902150586440),(185,4685981958111276474399),(188,1085494519158989007),(196,136904567349449),(208,6287809446716622969688732872097796),(209,1040449724912705683),(210,9335137996365679403184),(211,63477857651019558785384092990754291743),(212,1391668916484743172),(213,628949711471123401617901682851),(214,1108009217821368518),(215,1605653),(223,89471284000410157895974916),(224,1085494519158710445),(225,594281345004146879235148103814),(226,98967590576260),(227,125355869642884),(228,125356406513796),(234,262474420603587145679784525828),(236,1612349146650976263),(238,11678310534),(239,4686035996358532907030),(249,37480611392548597035008028),(251,563012082606710813),(253,262463237744553761984097738756),(254,1573027),(256,11474446839727078039614),(257,1657393389933035565),(258,115154243088435036375621705),(259,102266259734690),(262,11363649242107861958661),(263,4685977454512118865945),(264,37480611392548597034950684),(265,15385147558008279416877),(267,4564037395173951330111551013560345),(268,9335137999663073304749),(270,71335072983977857943838900),(272,23021427557448562566071508091093750459686261784729),(273,1040449725516660871),(274,1067459227310989472),(275,463926290513338390),(280,77078097884015240020369570),(284,8892371100950639263949),(286,484583194484865643738354659482244573675556),(287,631423777459952433327421112520),(289,12618144956902162350131),(290,9076843046387410583686),(291,60450977016729465528950809),(292,16040190086),(301,1085469776657268881),(304,9187523509728478527668),(307,131953946140816),(314,77077913371533560258347208),(315,102266662445202),(325,139104932995301),(334,38388006967746292265304095),(343,1139537711398584407),(344,4611924726801770946582),(345,140202162659535),(347,7084410015749225414812),(350,14430085321),(351,4685981958111276752969),(361,32038784983802034472189980),(362,557138912068617926376648736870),(363,1387212592636117012),(367,1139514621721690274),(368,1139543208554152093),(369,77077913371520365246292130),(371,139101174472756),(373,139104395731117),(376,1139542662422601928),(377,1139542662422372509),(378,1603338098971279413),(379,1044949476249731207),(383,140202833797270),(390,9187514500331408646344),(391,77078356084376432981581986),(392,17047216301),(395,84625951183758698876117000),(402,9187478466033005797508),(404,59157582676319694354885823030704128004),(405,68623971425745345577507974570825662468),(406,222108194734179),(407,887298196832829572),(408,896305396087570564),(409,950348591616016516),(410,124804368744580),(414,1459208065542299657),(415,1459221259950268420),(417,70126147164360480325681288),(419,115462211051653),(420,8560320698774204096645),(424,1026932878649892996),(432,1085473625552068770),(435,262474119257666047147497807878),(436,12618144956902162350105),(438,9408884439714182586569),(440,631425893818038048723517841570),(443,1040455223410835663),(444,1080994217999245484),(447,963883583378350214),(448,1035941177416278150),(449,1148550411634614491),(450,1035945575865442438),(452,12987079838375883300889),(453,1657456611449118793),(455,60450460408816211336028227),(456,1387177408666705956),(459,3657466509065925752195006043365936717879115780),(460,14056927951404959326309),(461,1148557009375387855),(462,125907571548307),(469,1044949476249747465),(473,15053020595190753755202),(476,124830151204862002941583385),(477,932334193576419462),(479,14093884496543895789647),(480,123708951240857),(481,16846364904),(482,119860593524899),(484,99143871148959455724503044),(486,114860939934234693262360653),(495,131957302001805),(496,7895909108658213396501),(499,13577312605488510918735),(500,1657386792527716400),(501,140204444623079),(502,37783433305411993916276796),(503,10268778629),(504,3468379719917845553172),(511,9408960997608574828742),(514,4990005140189343627692524196593672),(515,232759023736076107084845989908),(517,12986944728737727979552),(520,12987070831176427577376),(535,9408947495057036656859),(543,4868332964281059952614886513688712),(548,123709957873821),(552,1108009218089869447),(553,9371972933319762002120),(567,122608969900183),(570,122060220711062),(573,1013428127551529110),(574,8486403073003550941265),(576,9408960997608574746817),(577,10404391531424638009371),(578,1270082716897075218),(579,9150157074339610173448),(580,12987079838376688607257),(581,810733705035423879),(583,122608030015634),(594,24181209932196912868540433),(598,1148557009710989474),(603,12986944721041146249247),(610,17614218290707897049534109230584676396),(619,229255355867172),(621,38388006895683748143300637),(622,37783433305411991298613273),(624,463926291520061448),(641,136904097587350),(643,28412044382406501225152534),(645,1121518367435669636),(646,136904097587362),(651,128106326491301),(653,11474446833129337110566),(657,846789374361613980964590247961),(658,16980148412),(660,15385147566807593812028),(661,15369576611),(664,1589839394113216572),(665,4868342873544436110257308260958405),(666,3911007009242331013124),(667,14499438108649850052614),(668,14942159953224739758086),(681,4685981958111478079561),(682,1720480619295645793),(683,1477224663142137881),(686,195720251220004),(687,210023767433310),(688,1466516),(689,32038969451238373051219972),(690,1387164214594281522),(691,1711436585126060123),(695,279807395833728110513388732462),(700,2271899778577775274351287710793772),(701,307042076661112988414421516332),(703,7896017197252722999317),(706,139103322202327),(709,1139536611484385437),(712,8782545827965852241332386650013700),(713,9298280545262623301833),(714,138555177050236),(723,13503521126143398363182),(724,631423777792034362898391646343),(725,13503584176538181550126),(729,131951194325124),(731,572004986129915935),(734,1148541613930717359),(735,8707908163813708087502),(736,1144046262788145326),(737,1144045712428351662),(739,1044961020786147481),(740,616563963479792805475801006212),(743,9150657044827889516646),(745,15369724105),(746,123709957873855),(748,983009019209995686307134906386),(750,77078097884012491241300130),(751,139104932896916),(752,76171219038349435975893196),(769,105555331096601),(779,8276094665860639745236720230613024),(786,140204712927451),(787,262470492037476336092465086468),(793,1144052860663316666),(795,1265563178176503830),(803,123622995624126564075249684),(808,1148544913673707727),(809,74357719596932903822712958),(810,119998505593084561550655492),(818,140203706269886),(819,136905708413129),(821,1751936540138848260),(822,1396185706023608345),(823,1769950938648330244),(824,14647012045845893816326),(826,124824616366432827151122451),(827,1823994134176776196),(828,1842008532686258180),(829,1661881595122647120),(830,15385147558008749203476),(831,1544804497485185046),(832,1544791301734842390),(833,3514653),(834,3547445),(835,1337638915230441525),(836,126033542186047456325828627),(837,1333105625097601049),(838,33853833920188962826453008),(839,9076798001593969737874),(840,38388006895682650913603616),(841,3481873),(842,3514641),(843,767560909431238121950898536470),(844,1769972931565568044),(845,14352044320389790793794),(846,1612345298024652847),(847,13208332683066888069164),(850,2287567419519688425480),(852,3514649),(853,3547417),(856,3318043),(857,2892061),(858,136905372655817),(859,262470492037476332793191841836),(860,3547421),(861,38388006895682649101434911),(864,3514655),(865,9408961006405808873662),(871,1337631218984419376),(872,3481897),(874,3547433),(875,14499618272979467206722),(876,15090976935049859096580),(877,1783483730447679532),(878,14942340130748496445506),(879,1819512527466643500),(880,1842030525603495980),(884,3579060207449779937300),(886,3579060196456140087321),(887,3121461),(890,65893393982524857099845765),(891,2693503884329320914966),(896,123708817088672),(897,5679290113561550589482291622518802),(900,38085074311364760144543774),(902,1026900988382969956),(903,3252549),(905,1711436585125765173),(906,139101979844796),(908,9187519006129522262150),(909,14093884498193834369118),(910,900800198816596040),(914,8052884167513039545320817406713877),(915,3481929),(916,3514697),(918,126035128804232467466305562),(919,3209972179399069605907),(920,14610298737421724516418),(921,1121480429653770372),(922,105562915258500),(923,1144034165945630846),(924,307041169708493862060008423452),(926,29319919527919614859411478),(928,3449175),(930,3514711),(932,963850593599782998),(933,1035908187637710950),(936,77077913371531360362569890),(937,463918595274489878),(938,684627416702812184),(941,1333122119449739289),(943,3514721),(944,1008886589873487968),(946,1711436584253612092),(948,3416421),(949,14020097521898996146268),(950,3481957),(951,62871706577752443885592712),(953,238047623241764),(955,3449191),(956,3481959),(962,139104395944136),(963,2941239),(967,12987070831177568067609),(968,3481969),(969,122408425186410819356295234),(972,1860055372158091323),(973,1878140139612839956),(974,1603340847750348853),(975,4686022494356817879087),(976,51177427936563469212387987540404125700),(977,1139516821281816738),(978,10940022939),(979,136354073264332),(981,29319919505397767626555414),(982,11363757328498918924313),(983,9335137994714465665188),(987,13171547294508356788286),(988,8523538463),(994,1080947483116707864),(996,563012082606768181),(997,8486511190180530675737),(999,609136020754357694537387278470),(1000,6936754982421794078865),(1006,495452590638014512),(1009,1026930679424852100),(1011,572013784303370293),(1013,15369691337),(1014,572025877991694367),(1021,15369216133),(1027,80273342496881),(1028,1148541614467727495),(1030,1108007568822427798),(1037,1612356293946564646),(1042,1139523418888609949),(1043,136905372770519),(1046,69518621680665624408825881),(1053,9076811512392852275335),(1058,14094114949),(1059,9261301476626448179405),(1060,13245334269153927553118),(1062,139104395829309),(1063,1148541615004549255),(1064,1121527164670107874),(1066,1148554808607236246),(1069,1148555360644874430),(1070,210015244632123),(1071,9187514494832574906515),(1073,1540298698364862486),(1074,609136625549358436973670891654),(1075,16980025501),(1076,138555176222744),(1077,109961364504585),(1079,911234490275623093608414576718),(1081,76171182117838041390915780),(1082,1265551632163700761),(1083,77078208564475836403204296),(1085,76473782543651420004671702),(1086,4685981958111478079513),(1087,9298194951023394218009),(1088,4686022496006085001254),(1089,572024230469492798),(1090,125908712874190),(1091,11474338740137854648345),(1092,139104999710881),(1093,31133566336097861169782806),(1094,623991300413729154540505931863),(1095,32154296157679423409373186054131757113508085415940),(1096,16912449632),(1098,139104328908948),(1105,12987016787982040137801),(1111,314474553079768619037713752093),(1113,1121523311009628184),(1114,75264524633102766765932676),(1115,8560320690527531335812),(1116,125907571515539),(1117,8523364121745671389212),(1119,29319919527911914922516500),(1120,125358420099272),(1122,1603336998251732997),(1124,136349240836228),(1125,12101501009351378804744),(1126,125908712800453),(1127,132506252460239),(1133,1261025489796145157),(1142,1860034479557951510),(1149,1333127614524760081),(1156,99143871148963304418385990),(1162,869299194304921649),(1168,1819512526996881452),(1170,2150190460839210870385627984396327),(1172,10200973336),(1174,9408924972109151125670),(1181,12618036868861838114889),(1182,13758529669),(1183,123708816752785),(1184,1720444885033271358),(1185,1720444885033271327),(1186,1148524020670759074),(1187,1004417080006090885),(1188,34156213174253781957345348),(1189,28412966809682178847457300),(1190,3579060201952221798408),(1191,13134644792563942072388),(1192,12618009843414641926169),(1193,1148536116574019782),(1194,3383639),(1195,1387137825308385300),(1196,1481735960290443286),(1197,463922444504735766),(1198,3383607),(1199,2547993),(1200,2287634973514098982932),(1201,1720444885033295903),(1202,3416445),(1203,3121505),(1204,3579082731498989207584),(1205,37783433354953239219109920),(1206,37783433323428041827393568),(1207,864776896871931929),(1208,6287861445940965769256792995545094),(1209,14093884498193834369086),(1210,140203907621071),(1211,140203706269907),(1212,9335178533161177743570),(1213,9335137996365948010660),(1214,28412966863725374375903252),(1215,28412966863725374375903240),(1216,232759024547822918320613670929),(1217,1589840493758890006),(1218,1540282755446104086),(1219,2056340),(1220,16980476052),(1221,170428463489046),(1222,1396163717401845791),(1223,17114833132),(1224,77078245480485829578571931),(1225,3383679),(1226,3137917),(1227,12987016787982039588881),(1228,115462211281029),(1229,3121521),(1230,37783433377478385121067088),(1231,12617996332615759814681),(1232,4103510000743510116061263543995689964820512831),(1233,16980566252),(1234,8043748803320638677191),(1235,17114833084),(1236,1139518470817554580),(1237,140204712665269),(1238,29319919527919614859722784),(1239,314470019017617731374681423894),(1240,34156213124710336557350944),(1241,2548021),(1242,1049422282772512792),(1243,15827743316089871400992),(1244,17047003262),(1245,1040449725517078678),(1246,115465033918161135642271766),(1247,14094344325),(1248,14094541001),(1250,309521886228302928163606331430),(1251,13758963860),(1255,1711436586065436741),(1256,38387896287284599861264464),(1257,732880452451601299967869861894),(1258,139104396026044),(1259,896315842521899142),(1260,139104999710901),(1261,1761428),(1262,9076811512392852299977),(1263,131951932645510),(1264,3210102804131778953241),(1265,3416373),(1266,139104395829436),(1267,24181209932196912868540424),(1268,1148544913472446654),(1269,88521223381088),(1270,16979435581),(1271,3383655),(1272,563012082741321781),(1273,10920927395334150545433),(1274,29319661219451687393239062),(1275,1148554259388358860),(1276,1878060425154437188),(1277,115465033918152339079282710),(1278,703187724824897537175839735820),(1279,154484739457046),(1280,169877902245910),(1281,37783433305389451108917273),(1282,115465624213973144219402310),(1283,14020097521897922011165),(1284,135254830145686),(1285,2531625),(1286,1044961022799585444),(1287,684600476050317336),(1288,1040449725516685447),(1289,136901345607704),(1290,2892105),(1291,113263188115604),(1292,1148557009711120606),(1293,3137847),(1294,16711688244),(1295,83568722378775),(1296,14093997089284835516440),(1297,76473413554704755757129876),(1298,29319845686892426971840520),(1299,76171182117838041390874820),(1302,37783433305410893599178784),(1303,9408947495057036632279),(1304,11990861078954968186946),(1305,65894242622850079749456006),(1306,9335097462319832735945),(1307,170428463489062),(1308,38387896215219308503482400),(1309,594257162724064806676216750104),(1310,1333121018596032550),(1311,4686035998005317124127),(1312,37782916796576829731733536),(1314,12987016787981905764384),(1315,37783433305411993916112928),(1317,1603362837983027236),(1318,16712007911),(1319,1148555905367113890),(1320,1720444882952626235),(1321,3468379744108309430294),(1322,105559626096665),(1323,1860038328989302806),(1325,12987016787980898795549),(1326,1787965337157812228),(1328,119688342092277903713206338),(1329,1261090910939324436),(1331,3547447),(1334,12101573072442572193817),(1335,8523395679379461947524),(1337,1711436585126035539),(1338,114861087508179586625601596),(1339,851279847053607069),(1340,136345952182359),(1341,34156139337732942207516704),(1342,34155733486834876428845064),(1343,34155733495842075683880992),(1344,2531609),(1345,12618036865012607426579),(1346,2695449),(1347,900773256620154905),(1348,29319845686869884097691656),(1349,1761476),(1350,30528070408615821375119382),(1351,1148550411634647238),(1352,3800421130838011592726),(1353,72241878047169870420320452),(1354,30528955852337956302037014),(1356,1720444884026638387),(1357,3210062260737734287380),(1358,30528070408622418444886036),(1359,170431214952470),(1360,1720341),(1363,1261048029985841174),(1364,10330415389651463372805),(1365,1333121018595950600),(1367,1837510434241421316),(1368,15790975927630359339028),(1369,900767759061950487),(1370,15369142405),(1371,10920927395334150471705),(1373,16711360564),(1374,1139543209829318818),(1375,900805692213174297),(1376,12885614615),(1377,1286291),(1380,16711360542),(1381,14429692057),(1382,14020088513050473570349),(1383,3800484180133484576788),(1384,279805582297442758076450619465),(1385,864776898751209525),(1386,4686036006804967432286),(1388,3210012724991264808980),(1389,132506252222609),(1390,1212485),(1391,202863116861448),(1392,14430011540),(1393,1724939137335214118),(1397,1337586683192967176),(1398,1333105625097617433),(1399,1612349146651058246),(1400,1022615550695204518670360952854),(1401,10330847735215691055112),(1402,14093884496544566927454),(1403,8301940165559205372040),(1405,1121523316177813670),(1406,6936754982421794029713),(1407,631419243840446821342454792354),(1409,1108009218089869510),(1410,135254360244374),(1411,30528992813381748808515604),(1412,869298643609600157),(1413,1022563257273840241868556894227),(1414,9335079440222996930717),(1415,4685981949314176983088),(1416,38388006967746293204910118),(1419,1783487581959700529),(1421,1265570875697807428),(1422,139103859155163),(1423,1085491219684516000),(1424,123709756727456),(1425,9076870067985173766183),(1428,8486484173537817460935),(1429,12987079838376621506589),(1430,1139548160853319868),(1431,8855401035659521876039),(1432,9076843046387410083975),(1435,9408911461310067622054),(1436,1477242805083996177),(1437,9335079445720555069620),(1439,1013430327111630998),(1441,1139534415212847257),(1442,6936718953624775065733),(1443,13208332683068834390054),(1444,869298092913451057),(1445,1080973871395962929),(1448,136354945851492),(1449,131954280636433),(1450,131954281414705),(1451,139103859155132),(1452,1720444885033402430),(1453,1711436585126035507),(1454,9335137999112780685444),(1456,16712007895),(1457,1771058585455820980232),(1458,1148536116574019785),(1459,15385147566807594008612),(1460,12101573072442572177416),(1461,76472860093842898354847876),(1462,1139540462526840982),(1463,869296994543485073),(1464,1787965337627713540),(1465,1612358493171146853),(1466,15237573608719688327227),(1467,4612122915423555657753),(1468,123314603042287727034376258),(1469,127008023060630),(1470,13208440776058035019846),(1471,13577312605488041173069),(1472,1261025489527685125),(1474,13208377720165559361615),(1475,196819964190821),(1476,119860593524928),(1477,170430141186055),(1478,1148555360442638431),(1479,309519165702428384634585186336),(1480,3023129),(1482,1117003218305556617),(1483,7464832944337904382840132078010414),(1485,16644038719),(1487,9335083945472294289560),(1489,13577366650332836921392),(1490,77078356174462718240612514),(1493,12885942335),(1494,14094344349),(1495,3137817),(1496,196819494387782),(1497,196819494412358),(1498,1720444884026662943),(1500,702614870398566425),(1501,85768416796697),(1504,34155733495842073133391892),(1506,115758115495227372037423126),(1507,14020097521898996146236),(1508,136345951674393),(1509,1134975282328117273),(1511,68916520251368112685056157),(1512,208915598762076),(1513,14429888669),(1514,11364333897556675043381),(1515,1711436584052031547),(1516,1711436584052023325),(1517,9408965508355497582782),(1518,1261055729318699028),(1519,7564011834922329342097),(1520,8043748802220925706402),(1521,8855419053362740609158),(1522,170437120507942),(1523,9408924972660920287408),(1524,1603340847884836932),(1525,1860038328989302809),(1526,1148550411634589886),(1528,1477224663142154265),(1529,14020088513049668231213),(1531,1148555360108077246),(1532,13134644785966536564804),(1533,1540282755445891091),(1534,1333121018260299781),(1535,314468809833471633322033012780),(1536,154484605239304),(1537,1771049578256566222856),(1538,118210990350469),(1539,15436906723),(1540,1261061227816362001),(1541,139101174210708),(1543,1396143374825938969),(1544,13154820243),(1545,9335178533160573616329),(1546,963823652342865945),(1547,56630687506439),(1549,140204713058509),(1550,17114800360),(1551,123709018349725),(1552,117653515739159),(1553,1148550411634647206),(1554,1108003719926767687),(1555,1067478469435760772),(1556,14462814868921438027822),(1560,1085491218744877213),(1561,1148554809681158351),(1562,1076486768202145926),(1563,1076488417469587590),(1564,37783433354953239218593817),(1566,38388006967749042118557776),(1567,125908712833230),(1568,139105000104165),(1569,9408924972108614082722),(1570,631424986976117399559463297158),(1571,14056855885013754445856),(1572,1540298698834763798),(1574,74357424376962982666748038),(1575,123709018349757),(1576,9372067513853228646472),(1577,15369609364),(1578,309514329740872988338164072470),(1579,1139543212379906212),(1580,1121526065091354820),(1581,911199133069738041490151178309),(1582,12618036868861838041110),(1583,140204712665245),(1584,136905171460325),(1585,465523892125557326400555437718122614956036),(1586,1387177408264028205),(1587,1148557009912316094),(1588,15369650377),(1589,4685981949314176983048),(1591,1603340847884836900),(1592,29319919527921814218211350),(1593,4612122917624860639254),(1594,123709957988553),(1595,123709488226505),(1596,10330613578271906013204),(1597,9224480049372071608498),(1598,1720453),(1599,123709957873817),(1600,10330568523584135995417),(1601,15101190304),(1602,196819964190790),(1603,981897982155882520),(1604,77078245493997728710770894),(1605,1117016417277452433),(1606,12987016787982039638033),(1607,3579082729299630088221),(1608,132506252460233),(1609,13490167941),(1610,1148555360108077278),(1611,1148548761964372158),(1612,1148550411231813822),(1613,1013429776953188487),(1614,1148553159809392795),(1616,1860038328989499417),(1618,139104060186781),(1620,139104999710877),(1621,125908175888532),(1625,10330415389101976133654),(1628,2924853),(1630,1108003719927685270),(1631,170430141087763),(1632,140204444623049),(1635,16711999689),(1636,1873559569809219601),(1637,138003609215111),(1638,139652338819167),(1639,12027736547755672788998),(1640,1139534414541717664),(1641,1544801748974714930),(1642,136905708413159),(1643,16712081639),(1644,16711999717),(1645,1396185707030241305),(1646,3800466176181677580313),(1647,1013431975909269661),(1648,8301904127413720400020),(1649,13208332681418627137543),(1650,15369576596),(1651,1761301),(1652,140202833797328),(1653,125907571474579),(1655,9335092931777203462169),(1657,549493036447744019),(1658,65894242622850078675615876),(1659,16980254925),(1660,1261061223655571473),(1661,1878060425019826196),(1662,1121523316177797284),(1663,125908511432852),(1665,9408979020804250935458),(1666,8892402629996657107120),(1667,140195182403647),(1668,572024229797994543),(1669,14093884498193632993367),(1670,106390084321065883868069917),(1671,631425591254555267487008948396),(1672,609138741206458775317889220742),(1673,1040455223679312073),(1674,8855450585157538005193),(1677,2941237),(1679,1720444884026613847),(1680,1540281106178498585),(1681,314468810091766581100472901652),(1682,2576128491667288936085707345477676),(1683,61146779985817524438604509915531132972),(1684,15235317908),(1685,1585320401457225760),(1686,1026938368556441637),(1687,65893393982524857099894924),(1688,38387564200851427920691238),(1689,1148557009912447198),(1691,136905774579814),(1693,12101501009351378804804),(1694,15238406781248626540566),(1696,129660504112334830194294803),(1697,11437841596797472383000),(1698,1387164214124494868),(1699,169331569106964),(1700,123709018349721),(1702,262472305979671133941301526556),(1703,549710364806472495737670254724),(1704,864795044384989340),(1705,119687567288493311217205314),(1706,13490135173),(1707,114362699792517),(1708,1396163717401845785),(1710,9335183037310225391812),(1711,1333121018596032520),(1712,9076870068535266394247),(1714,170431215026229),(1715,1396172513494687769),(1716,15385147558008749203492),(1719,10330316306611169271816),(1720,9187514498681872695496),(1721,309519165997544756919495245870),(1722,572013784303312944),(1723,12101528030949210136644),(1725,454896551270416392),(1726,13577366650333441073200),(1727,188022797295635),(1728,15237582624166085640230),(1730,279808000370424893023302664236),(1733,10367565622014466637846),(1737,77078097870500594793889958),(1738,1711436584522055740),(1739,1603338098971279396),(1740,13134644792563807584292),(1741,84633071946762460648939545),(1742,123705863905308),(1743,77078245480481431196590214),(1744,702609372504858647),(1746,13577312601638340788271),(1748,628947897750361596845895303334),(1749,279805582297442755326731616278),(1750,12655038453846748413990),(1751,13614192578987347722262),(1752,623994323909329235073576566948),(1753,2150175607069896720337864199553028),(1754,9371959419221741011150),(1755,1148557009375502524),(1756,34155954870289456265691158),(1757,3579082729299630088217),(1758,1612350795918622767),(1759,136345280520215),(1760,1860056472676524126),(1761,1148554259522642124),(1763,70126184003803232857030790),(1764,77078356160951372085706926),(1765,1747451636101980164),(1767,12987016787981905371153),(1768,132506252320928),(1769,1148554255159525448),(1770,262474421489161483201370275844),(1771,13208440776058034905161),(1772,16643710999),(1773,59380540940341),(1774,1932095923027591238),(1775,391858252457328647),(1778,279806487847947183247622979588),(1779,1261055726567235591),(1780,136905708314825),(1782,1067478469435760787),(1783,1391626030229389320),(1784,103915929772164),(1785,1139547611097202740),(1786,423386199231971335),(1788,18135842811238431282331656),(1789,3726634145196116484115),(1790,140204444623077),(1791,734167012603887640),(1792,132506789404744),(1794,98967590576263),(1795,139105000005837),(1796,4685981958111276548149),(1797,1335320),(1798,1121523311009398808),(1799,123709018054809),(1800,1265563178176593945),(1801,1035942826683719814),(1802,8744603462786767626394),(1804,3431418694817707868166),(1805,139104932987028),(1806,1724926490199891999),(1808,77078356174452266839613462),(1809,311994441502579288907440308268),(1810,1387137825643855877),(1811,103366958029716177836752903),(1812,29319919473846178935914504),(1814,3468379716618840866835),(1815,123153825923159),(1816,1139542662422683852),(1817,1351813),(1818,123160269340877),(1820,1080925489729904665),(1822,1148557008704118946),(1824,127558718603397),(1825,1117003214949195801),(1826,2292174757820739162940198124306436),(1827,83569393541149),(1828,846764701413154949),(1829,127008962584740),(1830,67405252188283597323616392),(1831,14905446626656480772125),(1833,1026935627428962436),(1834,1387141674538803220),(1835,1540282755714834454),(1836,1400689311288639550),(1837,170432825565231),(1838,17614238568165740544017971682778382365),(1839,136354542657689),(1840,29319919473868719394070550),(1841,2535563663694314068745031096877060),(1842,14631420108),(1843,1085491219885859022),(1844,139104395993248),(1845,15385971721688360329252),(1846,262463237855265752723526688774),(1847,169331569164341),(1848,1794196),(1849,9371981927318366642201),(1850,139654687866904),(1851,15237474531174938746924),(1853,38388006967745193223880735),(1854,1794244),(1855,140204444524745),(1856,1607818055877165076),(1857,1400676115739484189),(1858,2213847997219260776468),(1859,1603389776487833701),(1860,1396172515172589593),(1861,10201260055),(1862,1603389776487817269),(1864,139104932896956),(1866,67704531880377345194516553),(1867,8560320685028899192964),(1869,463918595274326038),(1871,3468379728164182761491),(1872,72544035579977143990100055),(1873,12618036868861837647879),(1874,882794597205459076),(1875,6641530511650326749316),(1876,56630687875097),(1877,56630687899673),(1878,15237506057473788264511),(1879,1117002665663586329),(1880,123709957972169),(1881,1139536063473557653),(1882,13245334249909587853343),(1883,14020088508101261893661),(1884,8486204919017993150497),(1885,1333091880531075077),(1886,12986944719391476154397),(1887,1008876141962584151),(1889,9335079445720554963096),(1890,105563586043937),(1891,13154623641),(1892,900773258164101192),(1893,8276094662233603991441753449431069),(1894,14093884491596093415511),(1896,15089733919008555704326),(1897,9334863232799689334808),(1898,1108009218089869462),(1899,136904097587398),(1900,114859390407724804742627350),(1901,1035875747950215193),(1904,10330316308810393894920),(1905,10330568511489306730504),(1906,6247244631740855145399419461148678),(1907,136902620684360),(1908,13423026248),(1909,9371981942711529603125),(1911,136904231297120)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743080 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x250a149c11303d1 0x24ba190ccdb1436 0x3a3422e436582e2 0xdbc1d1452f8c72) (w 0x16c60608db28b03 0x32420d6c36b0359 0x7c239436b898e 0x309c01a86f4803f)) (q (w 0x26a4316862b0afa 0x116c6f68d2e8bb7 0x59c30084910582 0x14146d88cfc8583) (w 0x9f222dc1c50a7e 0x1ef434287410486 0x2da2121cd0b0f86 0x21442cb841718b6))) (q (q (w 0x3902248c53f0a0a 0x12422f4c53f0a0a 0x2402248c7270f22 0x13244f445f78b2a) (w 0x114e229850c8bf7 0x23ea32cc6ab14c5 0x14ba339c2530d9e 0x1da45b38cfb017e)) (q (w 0x2b0c403452f8372 0x12a44b546bd9926 0x93c35b46bf8c3e 0xce41aa82d10592) (w 0x29f452086bf14f6 0x105c24f8185144a 0x39aa164c56b00e6 0x185a367c1b913c6)))) (q (q (q (w 0x191c30b46e38cf2 0x398461289e68dcb 0x1016039840501d2 0x8c01546f5882e) (w 0x21040bf8aa68df7 0x3d44fa470591c2 0x32941ef82c08e83 0x23cc2bf82ed1952)) (q (w 0x2f1a160c0bf1132 0x5a43b682c30f62 0xd619b80351b32 0x15fe0ba8a0f09dd) (w 0x225c45082c91015 0xb2644e87e91126 0x2c1a3bfc33b0651 0x395a3e9c26b0372))) (q (q (w 0xe446f248538952 0x1b543428b8b0d16 0x1dc406180cb14ce 0x9ac0dc879d1536) (w 0x39d449c802b0ad6 0x336448880310542 0x331c471892b017a 0x1b843c4886e90f3)) (q (w 0x1c8c3c687731a76 0x14bc16682c70ee2 0x6e42b587c91b32 0x24ca480c26b082e) (w 0x335c455833710f2 0x144c2e5855690f3 0x1b44393876d1abe 0x6e41358d450de2))))) (q (q (q (q (w 0x39d4488802b00e6 0x331c4718cd90542 0x36624e1ccd71266 0x27260dc8d451972) (w 0x23d44ed80bf1385 0x21e619b88ab10f2 0xaa4e1c26b1391 0x6e454d429f853e)) (q (w 0xa8473a80bf0056 0x2a2c47a88e308ba 0x21e467e8911198e 0x2a43cc8ab1372) (w 0xd6c23549b9927a 0x187c1f64107820e 0xc143f043ed892a 0x273608585b29397))) (q (q (w 0x1fca4f3c9931285 0xa943fe49e9854a 0x25045a485d693eb 0x112427e84a70812) (w 0xb3c3c687bb0fbe 0x15ac3e482c30a5e 0x5962478164941f 0x321c49f83d904ce)) (q (w 0x2b0c2248c8309fa 0xb0c16783230fbe 0x1fc4082877e84cf 0x13dc54584a70fc2) (w 0x25543b6879d066e 0x1fe42b286eb0de2 0x5923bfc26b0ad6 0x321c13383d90616)))) (q (q (q (w 0x112464184fd0992 0xb0c16787df1586 0xac50788790efe 0xb3c6bd42678542) (w 0x21ac3e287df07b3 0xac133819d032e 0xa943fa87ef0542 0x27a42a3853f0a86)) (q (w 0x183430c854313ea 0x14fc1508b3a84cf 0xa943f98cc70c32 0x99e30682670bee) (w 0x386c66c8eb3054d 0xa6a3bfccd7198e 0x27a605e82970a6a 0x1f8a4fac2670fd1))) (q (q (w 0x3b1c06c8169006a 0x1f2416182cf1016 0x21e201ac5090372 0xf6440547e39756) (w 0x17dc1518ec70056 0x1f344c7825300e2 0xf5421983d7112e 0x2e2427e889d0856)) (q (w 0x283e1f588a519b2 0xf62514c5b9192d 0x331c44b8abb00e2 0x336444e8c670bee) (w 0x28ae1f588a504a6 0xc401583d90bed 0x227444b80710546 0x133444c8cc704a6)))))) (q (q (q (q (q (w 0x6646ce87cd1456 0xfac2fd88a5141e 0x226c17c8a2919b2 0x6664fa82670fc6) (w 0xc21ecc2671135 0x386a3f1c5470a7e 0xbc427e4a2b824a 0x331c515ca2b05e3)) (q (w 0x364a521ccd919ae 0x29ba524c5b907e6 0x367427b49cd939a 0x133c2648a0e94b3) (w 0x20a2507cd9d14b2 0x3a417f8899131a 0x1594375895d052e 0x9ac0cc8a0f059e))) (q (q (w 0x283e13389f507b2 0x1f242b5852f0f75 0x13d42108a1694b3 0x250425380d9006a) (w 0xb3c4058d9d14b2 0x66450788790f92 0xd613389f507b2 0x183401a8cd51149)) (q (w 0x336444e403584ce 0x27d455d8267006a 0xd452188a8806b 0xd613389f507b2) (w 0x4840698223065d 0x386c090ca8b18fa 0x29343f188990896 0x276a0ccc8a903fa)))) (q (q (q (w 0x3b92090c44b0242 0x299c34287731716 0x99e0dc826b017a 0xf6644c87b91051) (w 0x336444e8a590aa9 0x664151802b114a 0xa8c1104555806a 0x398a110c5050a8e)) (q (w 0x9f43f1c0bd059a 0x30cc1a2822093eb 0x11341b68b888443 0x3644e384570c0a) (w 0x22743e482cf1016 0x151c151802b0442 0x21e445281990c6a 0x240455d42218aaa))) (q (q (w 0x30cc2a3c89d06db 0x225c43c88a10a42 0xdb2480c3371132 0x226444b88a10a42) (w 0x7e413b436d866e 0x2194151845b001a 0x141429f85e918f6 0x18bc226836d113a)) (q (w 0x21e431a860d1712 0x6642aa82211202 0x151a1b6c035114a 0x2284290836d0696) (w 0x155401a88a50332 0xcdc11088971132 0xa8c2c68e0486db 0x316467e8a2710ca))))) (q (q (q (q (w 0x1834282853f1866 0xb3c763880a8a8f 0x151c44e8abb0f92 0x66431a822106da) (w 0x6662aa8879114a 0x8864e6810914dd 0x335c0cc81fd0241 0x66651f88288243)) (q (w 0x12e4182817b1471 0x486152812086db 0x15fc2eb8d431229 0x14bc37c87590f1a) (w 0x20042b587c90586 0x105c150802b055e 0x1fa401a8cd70ffa 0x151e09088b30242))) (q (q (w 0x15562d483b70b91 0x5922bfc1211425 0xc2c19280d5010e 0xc8c22b8c7d128a) (w 0x151c3f8844b0fca 0x59609087e90326 0x1f140b28a2110f1 0x1e343dd85d7049a)) (q (w 0xb0c167852f0fbe 0x15ac2bf802b0f92 0x4843fe8035082e 0x9360748cbc82cb) (w 0xd426f864f08a5 0x21e201ac44b0fca 0xe1c3f280351c7a 0x200428485470fe2)))) (q (q (q (w 0xd60b281210fd2 0x1fd429f8547008d 0x2d8201ac121006a 0x151c3f880350a86) (w 0xd60908e0d0242 0x14a2023c279054d 0xaa090c56b15ba 0xa2432540dd81ba)) (q (w 0x596315844d18f6 0x260a0edc1db15fd 0x3ec610428981d2 0x20a4457880a8617) (w 0x114e44c88a5113a 0x10ac2108c9b1465 0x151e0058cf48857 0x16ca2bfc2a11135))) (q (q (w 0x2784472458d99ae 0x48445445c991a6 0xda439f889d114a 0x311470d88790046) (w 0xff42e488510a86 0xd3c16182a107f6 0x1174148837f066e 0x181c22186050896)) (q (w 0x26fc0728e330c02 0xd430683530b1a 0x9040ee4121812e 0x16e4330853b03bb) (w 0x22945e388a88483 0x119c39f8965113a 0x226c01180fb0962 0x2c70d824110f2))))))) (q (q (q (q (q (q (w 0xd3416182a10a86 0x1c6422e8291048a 0x181c2218605089a 0x26fc0728e330c02) (w 0x90609080350c1a 0xcd42d985430489 0x25c30681210482 0x3ec258897c8243)) (q (w 0x226c120c96f0046 0xd4422e80bf01c6 0x14fc0908005006a 0x2682122c4430542) (w 0x22a43b58d0b092a 0x228444e8897114a 0x19fc4b287910f82 0x119c39f87430e8a))) (q (q (w 0x8c01880fb0962 0x9141e3889b017a 0x14fc2a180350886 0x22a2122c8790542) (w 0x226c12085f50332 0x7fc2e0853b0396 0xed41db87150c66 0xa3407183510c12)) (q (w 0x115c22a80bf050e 0x1401a8879048a 0xa8429f85430242 0xb2445441998c1a) (w 0x7fe0878899114a 0x3b5c02c865d0a75 0x7fc44d40598c1a 0x18244d380590483)))) (q (q (q (w 0x115c143828d01c6 0x14fc2a18121006a 0x1660cc860d0542 0x29dc17782dd03b5) (w 0x7e40a241db801e 0x76c0b382910a2e 0x38c22e835107ba 0x8a0a2c005012e)) (q (w 0x5140b3c1ff0062 0x181c226844b0afe 0xd4150819900b2 0x16629f85430242) (w 0xd422f80231135 0x191415082410542 0x1154071835107b6 0x1642ff860508ae))) (q (q (w 0x1401a85430a7e 0x2a9c44b40598242 0x51607d83b90d42 0x51443c83eb02cd) (w 0xd4150896f0046 0x16602c8a4c8047 0x14b412284d512ed 0xdec226837d149a)) (q (w 0x2f720a2c12100b2 0x66646988e510ea 0x8c2a182a102cd 0xdf41a980350332) (w 0x115419b812100b2 0x51422b80e3017e 0xf546da402399b2 0x11747388351076a))))) (q (q (q (q (w 0x8c66c80e317a6 0x26043e64059800a 0x1aac5794121912e 0x250c44c87c313b6) (w 0x17dc41480f3115e 0x21e426f810f0efe 0x1cc40588a5094e 0x202c3018035112e)) (q (w 0x114a0a2c035113a 0x51428584f502ea 0x17dc66c8cd7002e 0xd408782a10efe) (w 0x1443c802309be 0x5160158cc700b2 0x12ec1688bff13d1 0x25744aa8329178e))) (q (q (w 0x1a84635876912ca 0xce407d8bdd0d46 0x202c44c80730676 0x228444e8897114a) (w 0x2a142ab4167817a 0x22640b3819997ba 0x2a2c22e80bf112e 0x1640a284091ca6)) (q (w 0x17dc66c8cd7000a 0xd408782a10efe 0xac663802309be 0x112c1ec405990f2) (w 0x21e402c85b3137e 0xac1508cd7012e 0xed432888c080b3 0x25fa0a2ccd90046)))) (q (q (q (w 0x13cc27e84a702ea 0x113449e8b8882cf 0x17420edc9bf01ca 0x60c3c88121171a) (w 0x2d4c5ee880b0d4e 0x11743e680bf01c6 0x2e242048e530866 0x1804221844d02ce)) (q (w 0x3ec0ed8073114a 0x17c458d4121912e 0x394c05f816717ba 0x48422a8457066e) (w 0x225c039889d01f6 0x1334285412183b6 0x15ac0ed81211132 0x5c306889d114a))) (q (q (w 0x1dfc2fb8cd919ae 0x8c26f8035021e 0x331c02c82a1028a 0x445f140238056) (w 0x4862538ed680b3 0x1620a2c97708ad 0x65449f4059802a 0x76e1a98b368307)) (q (w 0x12bc1aa89591195 0x38e071802a83ff 0x32841a984a71b25 0x1a9435081cb11da) (w 0x90603980fb154e 0x31c2122c0110a8d 0x832143c4a9092e 0x8360348aa91502)))))) (q (q (q (q (q (w 0xb2637f86a90235 0xa62106c0cb0419 0x278c4ae8d450222 0x9ac55586cd0d96) (w 0x37bc6a2411180e6 0xd408782a685bb 0x309a153c02304f2 0x386c652852501c2)) (q (w 0xbbe66b82ed198e 0xd21a6c509054e 0x3cc54a43699776 0x9ac01a881d107a) (w 0x5c71e437b8046 0xc144c1838886ff 0x35121c4c0f30972 0x20bc0648cdb1366))) (q (q (w 0xdfc43c86f5101e 0x9ac306844b06f6 0xda466b80350046 0xb0454e437b998e) (w 0x9ac663837b11a2 0x8c13c8cef0c6a 0x142466b8035021e 0xb06153834d06d2)) (q (w 0x25741a6ccdb1065 0x32443c8d450dd6 0x331c59d881306fe 0x8c13c826b05de) (w 0xda62848cd7006a 0xdee3e18a6719b5 0xb061608369054d 0x33646638b3b11ed)))) (q (q (q (w 0xda60118279054e 0x105c40a81850809 0x235448582ef0896 0x183466c8cc711ce) (w 0x43c011827919de 0xbbe1b48cd7006a 0xda648586f511a9 0xb0616082ef054d)) (q (w 0xbbe065806705b9 0x299c34289f50531 0x5c444b437f84d6 0x1abc2428a02878f) (w 0x3b407b801b0006 0x4644fe815701e6 0x1bcc3548683023e 0x2f43d682cf093e))) (q (q (w 0x61401180c904d6 0x5c286401b806a 0x2f1c41a43d999ae 0x336c22a883d0696) (w 0x131c266805910f2 0xd4225837707b2 0x452229ccd70046 0xc2c418817700e6)) (q (w 0x234401180350192 0x114c37986a9198e 0x1bac4ae86850f6a 0xb3c01a826b0f5a) (w 0xcdc54544538046 0xb3c2b58a75090b 0x1a143da86f10eda 0x9ac16085f70f5a))))) (q (q (q (q (w 0x23da27ac0350046 0xfac47e84f519b2 0xfac1a6887887d7 0x17dc3d686eb12ba) (w 0xd4011826b0582 0xb042fb845311ca 0xb0400d88f2869b 0x183437a43eb869a)) (q (w 0x23842258035030a 0x114e160801b198e 0x6c2298cd71261 0x6e160834d07d6) (w 0x2fc420817f1539 0x8c135890f08ae 0xd41608cc711c2 0x88a1a6ccd90896))) (q (q (w 0x35416e85b301d2 0x2d40398457017e 0x9ac40e83651216 0x335c22580350046) (w 0x114e03982dc87d7 0x2c140748835105e 0x33ec39144f5817e 0x22ec40a8a6d0ad6)) (q (w 0xdf4198846f01aa 0x2722198c0bf06a6 0x5fc1b4837d890a 0x115c05f833109ea) (w 0x8c135860d0a16 0x5c2258cc7006a 0xd3466c83eb19ae 0x1f8a198c44b18fa)))) (q (q (q (w 0x5fc2298a8d0186 0x1a8c367826b01e6 0x3cc0bf82ef154e 0xcc4153434d84d6) (w 0x2fc1be42a78036 0x112c66b845711fa 0x17dc011826b11ee 0x13f2198ccd90582)) (q (w 0x112c22a80b51ca6 0x21e21b4c197198e 0x129c26688050642 0x3364198836907b2) (w 0xb042fb8023006a 0x21e419088288663 0x8c1ec84a7099a 0xcc416085f7006a))) (q (q (w 0x16ca198c3311136 0xa9c19843699586 0x33ec66442a78036 0x11740c180bf0faa) (w 0x1d247298e7d0022 0x26e2198c8e71586 0xcc463e80e1089a 0x34b447788e70ad6)) (q (w 0x335c66c84fd1906 0x23cc66380350046 0xa9c40881970582 0x6e15388990036) (w 0x1cc55384910d4d 0x20c43c887711de 0x23cc011830b1062 0xd400d88e50582)))))))) (q (q (q (q (q (q (q (w 0xcc61538cc711a2 0x6c4728c150069 0x20c2198c331054e 0xb044798023069a) (w 0x331c468803511d6 0x6c472833111ce 0x1bbc0a1401b854e 0x158c26b86a2854f)) (q (w 0x37ec08e82cd058e 0x1cc0dc87c9151a 0x9ac10680fb017a 0x83601180350036) (w 0x2d9c354849b0e05 0x1dc437c86ff0f3a 0x37ec2b1837f0532 0x3ec13580bd05de))) (q (q (w 0x2d246ac43318372 0x102437c878d0bae 0x234c10b84fd0a5e 0xb0c16682c70662) (w 0x83446c87c9112e 0xd4011810f0ad6 0x1552106c01b198e 0x7d457d8da907fa)) (q (w 0x1422d81f904ee 0x3401182790582 0x117c663853f1a22 0x9de30685050036) (w 0x331c198ccd911a9 0x5b4241437d841a 0x68432a84470cea 0x1c943588a9b036e)))) (q (q (q (w 0x255405e86db0dbe 0x257414c81cd1ab2 0x241a0b6c26b01f6 0x2dd425143d999b2) (w 0x19e43a7832d0c2e 0x15c40618a5d0cee 0x1c4c74281b70c7e 0x5b416383910c42)) (q (w 0x1eb46328b8b07b2 0x278c4b2895d0ec6 0x47435186a10d56 0x1484106837d00e6) (w 0x6c07d826b017a 0x3532106c023006a 0xf242228b6906aa 0xcb43888799067e))) (q (q (w 0x15c406186770cd6 0x1c4c0a181b70c7e 0x5b416383910c42 0x25743938c651716) (w 0x1a8435389e312ca 0x1cc13580bd0d46 0x175c1e8833e86fb 0x106c39387911672)) (q (w 0x15c4251433f84a6 0xcfc3d887130c7e 0x62e31082c70316 0x1cc424d85711339) (w 0x62c20b81ff0b56 0xcb43888799088a 0x19ac36287810e9e 0xbec29b8a5d0cee))))) (q (q (q (q (w 0x25746ac8b8b05fa 0x3ec039826b017a 0xdf45ee80cb0186 0x372a0c5c62103e2) (w 0x7fc24a8b690d36 0x119c1968cd2867f 0xd6c22287650cee 0x1c443a683c90946)) (q (w 0x172c0f5432d8c7e 0x19ac1ad81d117e2 0x18fc2b8833f065a 0x1ea436587210e26) (w 0x2f416386210316 0x30c07d807304d6 0x62e1be8bdd0196 0x1c3c52e835b0791))) (q (q (w 0x1b2c39081eb162e 0x1cc05e816d0ac6 0x3194505868a865b 0x1eb219fc2510366) (w 0xcb21e4c0c91bde 0x62c5ee80cb0186 0x1cc1e4833f06fa 0x14841ec826b01f6)) (q (w 0x834011801b006a 0x320c26480588317 0x2f420c1c18309ee 0x1e343d8838b0946) (w 0xec42ae87690eda 0x29742b1874f075e 0xf2416381d10186 0x44419f82ef08a6)))) (q (q (q (w 0x62c03981b90f92 0x6c07d826b017a 0x83401185c5006a 0xa646bf85628317) (w 0x112437c873f094e 0xb1c16680bd0a5e 0x9ac00d80fb05de 0x35fa196c0350046)) (q (w 0x7342b187090962 0x1be439f8d590532 0xcfe07d826b017a 0x138c70c85f11be9) (w 0x2d9c3ce850f0186 0x5fc19f876919f6 0x9ac177832d11a6 0xd400d88d901f6))) (q (q (w 0xb1c16688970372 0x331c01182cf101e 0x8c106856b0f92 0x62c66383310316) (w 0x1f8c0888a8c8317 0xd54398847f0c82 0x17c46ef846914ba 0x1e7428783390bd6)) (q (w 0x1d1c3b887b50652 0xbbc0dc80c306fe 0x9ac05e856b08a6 0x124437e420d81f6) (w 0x1cc13b81cb0532 0x171407d802304d6 0x6c66388e1006a 0xb040c585f718c2)))))) (q (q (q (q (q (w 0x1c8c3b4851284ef 0x1cc41cb856d0672 0x25545c5885314ba 0x7fc20b80bd12ba) (w 0x7fc350870483ff 0x114c17781b90186 0x249c13b890f00e6 0x9ac0c585f711c2)) (q (w 0x3ec66382c10046 0x9020c5c0350036 0x16b436182f91796 0xd42fb801b0c1a) (w 0x24c42a18cc711c2 0x336a0ffc2c10316 0x21e4420870512be 0xb0401185f703fe))) (q (q (w 0xd400d80fb198e 0x1eb4632816c83ff 0x1d140a6416d84d6 0x1be437f80bf0ed2) (w 0x336c26181b905ba 0x237441e890b00e6 0x21e452685430a7e 0x3ec663802304d6)) (q (w 0x5360c580350036 0x59c32883d50a65 0x39c4525845d08ae 0x3ec485814d198e) (w 0x5360c580350036 0x53447e834d1079 0x2fc061837f0ee2 0x1cc22982ef0372)))) (q (q (q (w 0x150c29f891f1216 0x62c07d802304d6 0x186401a801b03fe 0x335446e401b8c1a) (w 0x1834663818b0036 0x8e6348c128037 0xd666d83050401 0x10243b48e870759)) (q (w 0x187438d89d10f76 0x1474b414d8ad6 0x116403d82a31b8e 0x22e41a2854d0036) (w 0x18ac01c8456800b 0x62e172802a82cf 0xdc1c3828b1675 0x355a01bc2a10b8a))) (q (q (w 0x183c0d641ff9b3e 0x8061db8e30835b 0x6c30584c9085d 0x9de0bb82b08483) (w 0x5f60be84431301 0xa2e2b585711211 0x2ed20dec1bd160d 0x6144d742a186f6)) (q (w 0x2862151c4b101f6 0x184c269895307fa 0xb0606c89c68563 0xb760c982630edd) (w 0x46a058c0c30161 0x171a034c0690196 0x2f4c01542e5868a 0xcb626588ce8653))))) (q (q (q (q (w 0x2902198c49512d1 0x8fa19cc4150ae2 0x291a11fc3bd09a2 0x281a19fc61f092a) (w 0x3a6a1bdc71b132a 0x42c5bd437d820a 0xa46148802a86ff 0xaa073c27901cd)) (q (w 0x35c01540df81be 0xa36146802a81af 0xaa072c0e50055 0x9e4155428f851e) (w 0xaa613c82a88557 0x7220e2c2790389 0x9e405d41c984f2 0xb7e16f802a8177))) (q (q (w 0xaa1cbcbad0055 0x25c01543af979e 0xec64cc802a812f 0xaa1dec9ab0055) (w 0x276401543d199c2 0xfae13c88b687b3 0xaa20dcc050055 0x275c015442f90ce)) (q (w 0x116e13c8d5088a7 0x33ba1a4c3490055 0x9e415b446984f2 0x11be13c8b3a856f) (w 0x87223fc2791da5 0x9e45cf421d84f2 0x121613c88b48907 0x3a9a157c279055d)))) (q (q (q (w 0xbcc015449184f2 0xbe13c802e85e7 0xaa251c2791be1 0x9e476144d79822) (w 0x70e0e1802a89eb 0x122a019c2790065 0x9e4130448b84f2 0x25613c809484c3)) (q (w 0xaa0e0c1c10055 0x9e4172402b82ca 0x7ac591839482cb 0xb960d9828484f3) (w 0xe562bc89f30d6d 0x7ea0d7c1af0285 0x7ee13582991cb6 0x297408a81490d11))) (q (q (w 0x2bb40ec8b1716e2 0x14742a688d100e6 0x166429385f109fe 0x6c40db87af11de) (w 0x74c13588b111d6 0x2874162801b11d2 0x1bf43bc86d10df2 0x239c14086ff0d52)) (q (w 0x52650e826b1a8a 0x38920ecc9a711e9 0x2cb227fca1d04d6 0x7ea285c5491aba) (w 0x22c447582c50292 0x255c00d88e903a6 0x52627f8a1d03b2 0x9fc140885d0421))))))) (q (q (q (q (q (q (w 0x9ac4758a670f86 0x162c11581470c6a 0x142c477859910ae 0x19342b48ddb11ce) (w 0x23d400d88e9143a 0x20c2108c2ed134e 0x142e13584ff981e 0x142c10880bf1351)) (q (w 0x6c47481d3143a 0x2fc60583e08423 0xf0a289ca1d021e 0x239c32686490a2a) (w 0x28741358513159e 0xb5c00d88e9066e 0x9ac28986f913c6 0x19c0fd43c3943a))) (q (q (w 0x144e0f381e904a2 0x13fa28bc2fd12e1 0x74c50e826b0786 0x28721e1c01b11d2) (w 0x6c47481d30a16 0x7641f082d68a17 0x142c37c89e30422 0xf0c50e826b021e)) (q (w 0x526161814883b3 0x84440883e104fe 0x9ac08786f913c6 0xa1216bc3c3143a) (w 0x84440883e10292 0xbf44b883c3021e 0x23ac07681d9146e 0xb5c14c80f71162)))) (q (q (q (w 0x23a40e98a1d04d6 0x144c0b841498036 0x52437886d10eb6 0xbf407680f712e2) (w 0x76416b8a370532 0x287413588b111d6 0x52600d88e903a6 0x9ac375895d09fd)) (q (w 0x6c47481d3143a 0x846550827e83b3 0x2adc1c88e770d95 0x31940e988e71a5a) (w 0x20447742d784d6 0x52447981d905ae 0x5c450e801b11d2 0x84413d811a85af))) (q (q (w 0x1bf4368875b0bfa 0xa6437f86a900e6 0x76418581d304d6 0x5c450e801b11d2) (w 0xcdc0d7421185ae 0x1c9c3ad8b6904f6 0x6c47486fd0da2 0xb2414c41af80e6)) (q (w 0x1aa40d7811a84f7 0x74c13582990dfe 0x6be039801b11d2 0x60c253871b11e9) (w 0x64c0d788e50892 0x204457682530faa 0x52447981d90f5a 0x1bf436882110b8a))))) (q (q (q (q (w 0x9ac14c8a670f86 0x6c47481d3143a 0x9861a28260835f 0x28740d788d10a9a) (w 0x3892164c30b035f 0xb2447342d78196 0x2c5c36d859d0fba 0x319445888eb16e2)) (q (w 0xb5c00d88e90422 0x7640a488f30722 0x239a0a4ca1d04d6 0x23a40a48227035e) (w 0x34b20a4ca1d0036 0x52650e81490592 0x6cc51b82fd03f5 0x1b443ad81af836e))) (q (q (w 0x76637586f112ba 0x7ee6688c8300b1 0x6c3fb8ddb1439 0x8463058de90fea) (w 0x31d44e38e710f4d 0x31d2164c9c71b86 0x271c1208059099e 0x108468a42c98592)) (q (w 0xe8c1ba81c28723 0xf0e26b85050a82 0x114c0e186051955 0x135c1d183ad00a6) (w 0xf862588d808747 0x281a19cc49b0671 0x2d92210c49f188e 0x128c28f44ff8896)))) (q (q (q (w 0x115422e860501b6 0x142e06d8ab48947 0x162289c0c11c59 0x246216ac2d50b8a) (w 0x344c26388610a1a 0x6b41bb89188a3b 0x147416a41ad8896 0x6b622589c1035a)) (q (w 0xb5650480b30219 0x11d400980390029 0x31f424880e708f6 0xe615e844b0bf2) (w 0x253a28ec4a71921 0x229c5b589350f6e 0x24bc49b883f060a 0x16cc2868809121a))) (q (q (w 0x25c19b851d002e 0x1fac225841b08aa 0xb5220dc4a7035a 0x129c20d848b0072) (w 0x3b544d2847885ab 0x106e4ee883b021a 0x1e941e284c70925 0x17e4086832f08f6)) (q (w 0x2cfc008410d8836 0x67a1e2c37308f6 0x67e27984f70872 0x243449b814d1269) (w 0x13cc1c38365073e 0xaec1bc864b033e 0x16209ec13d03f2 0x324409e849318ee)))))) (q (q (q (q (q (w 0x4341e28471009e 0x183c3098c7d08aa 0x1fac225841b0bf2 0x43616a82bd035a) (w 0x5426380391019 0x3404b80b308f6 0xf12006c10d057a 0x382c22a832f0216)) (q (w 0x112c0878d5501a6 0x2dac4534015857a 0x24dc41f8035126a 0x1ffc06a8c93125e) (w 0x34194860f0c26 0x11c464881ad002a 0x183c46482bd078a 0x5400680d51926))) (q (q (w 0x5400680d50836 0x112c22b82bd0896 0x561b288a4801b 0x184c31784d10cbd) (w 0x2ce4af8aa68073 0x193405a8b5d1515 0x6c45340d5801a 0x12e41828d30821b)) (q (w 0x5360b58a36827b 0x5ae0e881010531 0x536135814d0531 0x1fc20cfc4cd18fd) (w 0x22640d6c149054a 0x23c215dc8f103f3 0x1de440d41ad835a 0x10216ac6fd00a2)))) (q (q (q (w 0x9ac6a282f50052 0xd9650e88988083 0xb560e982d51ac9 0x33921cfc14911e1) (w 0x1ec1d2836f0776 0xf161a288b90a56 0x153420dc29f114d 0x14ac03d8345075a)) (q (w 0xa9c32144399172 0xb3c6a488ff093e 0x1624453881f126a 0xcc76380bf0ad2) (w 0xf14122843919ca 0x18141a283ad0a9a 0x22e4295807b089a 0xf164db8ab0854f))) (q (q (w 0xb3c41f817b0966 0x24d447f881f093e 0xaec20481650a9a 0x10ac67280bf0896) (w 0x14ac45c844d054e 0x2a0b2c3451d8e 0x36f43d0400b87e6 0x9fc0d981b70be6)) (q (w 0x93c6d241b3850a 0xb3c24f867c8873 0x11e624b8e5c88e3 0xea41f58a350015) (w 0x128c325400b8c0a 0x180412283d70753 0xc1416a43d7889a 0xea223dc599107e))))) (q (q (q (q (w 0x74c1f043a98c02 0xf8450c893687c3 0x1f6c12985d70f16 0xaec47f892f1232) (w 0x10941fa83a90ad2 0x152c2a083d707ee 0xd140b2800b0a9a 0x102403d844b0bfa)) (q (w 0x113429582a70856 0x1420d400b9172 0x14ac225800b01ba 0x3904073400598d2) (w 0x115422e8605089e 0x2e2a58005068a 0xd1422a87fb07d5 0x1602005c00b0a96))) (q (q (w 0x3a92008c0110846 0xd1400584d70a56 0x4421682f680f7 0xd2430283b08023) (w 0xd14008807a82cb 0x174c2a5800b02ca 0x113c22682448017 0x1ee1858a1e8023)) (q (w 0x173a0b2ca7911e1 0x20fa122c1cb03a6 0x2ebc08c42a78f72 0x4640e589fe85ef) (w 0xe440ba84fc8753 0xec600588ff0ba6 0x26f21ebc177107d 0xec21f0c9551326)))) (q (q (q (w 0xec600287ff1792 0x1f403c839d0b65 0x107437444258016 0x10b464188fe885b) (w 0x1f6c005892f017e 0x1ffc21287eb11e2 0x20fc1a2845d000a 0x10b621688f088bb)) (q (w 0xd1451a802f1419 0x2e4467c402f8016 0x124e129841d0bae 0x15a424984fd11fd) (w 0xd1401783a10066 0x232402980bf0ffe 0x38421287db125e 0x3394071800b073a))) (q (q (w 0x39f402c402f800a 0x2c22e8345005e 0xbc3028c68805f 0x3d42598e28805f) (w 0x143ff8cff11e2 0x107441f805f0762 0x64c3ed800b125e 0x229c017819711fe)) (q (w 0x2fc3f5842c8067 0x23fc41f87db0066 0x229c01781970326 0x143ff800b125e) (w 0xce16b8dd4805f 0x12cc4a68d21130a 0x20fc02f892301ea 0x278c01680e7015a))))))))) (q (q (q (q (q (q (q (q (w 0x1d8c52d86a112aa 0x24d423489190d56 0xec408f86a308e2 0xbc40f80c900be) (w 0x143ff800b125e 0x12bc2bd85d6815b 0x373c4cb8253092e 0x2e543ed43a1883a)) (q (w 0x2b44ab8ceb0742 0x1e444f188c70a12 0x1aac3b18a5b0d4e 0xec408f86a308e2) (w 0xbc40f80c900be 0x143ff800b125e 0x2840a98dce815b 0x1f43ed841d04a6))) (q (q (w 0x1a9c3498ceb0b66 0x296c447803d1bce 0x17c1d88923118e 0x2fc056800b125e) (w 0xbc40f80c70182 0x4720a9c0050ffe 0x54c3b186ab01f6 0x143ff805f0762)) (q (w 0x9c412886e082a7 0xa645b183b3045e 0x3ec0e98db90d4a 0x2cc426b88c8845f) (w 0xee41a489370c22 0x8bc48c85050a82 0x231c1a280fb050e 0x1a844ae80ad1246)))) (q (q (q (w 0x47c355876314b6 0x143ff805f02a6 0x24bc1d8802f103e 0x1fac47840ad8016) (w 0x452056c0ad02a7 0x8be07d81d31802 0x1e448c87db04a6 0xb407385b30786)) (q (w 0x24bc1a2852b017e 0x17c1d880050ffe 0x2c2e98391005e 0x2b447f800d11e2) (w 0x370c27d402d99ca 0xb42278454805f 0x304447402d868a 0x1d5c63c88db14b6))) (q (q (w 0x19c117405f8d42 0x1a64337853904a2 0x1a7418487070e16 0xa6465f85f304e2) (w 0x17c4ae89ef0536 0x2b660b887d03a6 0xc26253868108d9 0x17c52b84b30159)) (q (w 0x231c0e98c1701f6 0x246402fc7ff1246 0x38c147881f1c96 0x1fac47880050762) (w 0x17a056c00b125e 0x1fac47883b1000a 0x17e005892f1232 0x7a41388671162d))))) (q (q (q (q (w 0x6c414c8cbf03ce 0xa4460b80fb03a6 0x257436882ad0316 0x248c46386a10d4e) (w 0x294a0f3c9190ffe 0x2e04068827314f2 0x231c07d81d30232 0x207c0f38de70886)) (q (w 0x1fac478891900be 0x24bc00287ff0762 0x2b465586070016 0xd0c1fb801080bf) (w 0x70c1ba8d61074e 0x2c1a2852b0a82 0x34a402f844f0bfa 0xb41a280ad1956))) (q (q (w 0x3ec0e9830880bf 0xdbc00889191d62 0xf0c221835308a6 0xe446348ce5074a) (w 0x23c402f88ff0ba6 0x2c1a2852b0fd6 0x17e01680050ffe 0xe142458c1f114d)) (q (w 0xfec27940ad876a 0x31a467280ad0022 0xe94006805f000a 0x174c1c883ad0a82) (w 0xd14016800b11fe 0x191c6f38ed0815b 0x25ac2f689ac8387 0x79e1a9893514f2)))) (q (q (q (w 0x25343d580611c89 0x185a030c0f50966 0x18441f42718386 0xe742d980190e5e) (w 0x79c24f8495103e 0xd0c2b4835306ea 0x392c51385190362 0x231c1a285050a82)) (q (w 0x24bc01683b11246 0x23c402f89350016 0x143ff80ad0fd6 0x27bc57784648033) (w 0x12bc2cd835f12aa 0x1d7c5c086e2805b 0xd8c03041b18d52 0x246449188c70002))) (q (q (w 0x24d441f80f518e6 0x1ffc056800b125e 0x1fac4788019000a 0x7472240018762) (w 0x3d44a6894b0f56 0x29cc6dd401d8966 0xa02030c49b0ae2 0x37540658b810c6e)) (q (w 0x6c43d9801d00c2 0x246449188c70002 0x20fc07a8c730966 0x1cbc00c800b125e) (w 0x24d400287ff015a 0xec402f87eb11e2 0x6c675181b0803b 0x7437586f312aa)))))) (q (q (q (q (q (w 0x231c005892f0e5e 0x17c49a83b11246 0x1ffc07a80191232 0x2b441f84b3000a) (w 0x6c200ec7eb11e2 0x6dc52e41b18e8a 0x1ecc03087310002 0x17c49188c70362)) (q (w 0x3d46dc8c730966 0x24bc49a83b1107e 0x2b43f588f10016 0x6448c80050ffe) (w 0x17c1d88e9f003a 0x20fc25980050ffe 0x63f588f1015a 0x12cc695896700c1))) (q (q (w 0x317c52889368033 0x944453899303e6 0x2aa460186a1049e 0x51c03381b71bf2) (w 0x32c31a83b11246 0x402f800b125e 0x3b2a00ec0050ffe 0x93c3b180618dc2)) (q (w 0x300c35582cb058a 0x19c0db88db1bf2 0x1ffc0658923118e 0x17c056801d103e) (w 0x14005892f0762 0x13ac3598156803b 0x2b453c801c8363 0x12c44de401d82a6)))) (q (q (q (w 0x40a0a9c99312aa 0x1d1469587c11a3e 0xf84233873d0eae 0x79e6dc84b10b32) (w 0x1ffc02f83b11901 0x1a843f588f1000a 0x11146df81e683e7 0x13ac277840f0e72)) (q (w 0x207c62f89370962 0x231c3ab88a703e6 0x2b431a83b11246 0x11a448c800b125e) (w 0x143ff800100be 0xf820f3c7eb11e2 0x1ba20f9c4b10b32 0x110c20a8cab017e))) (q (q (w 0x25445fd84671baa 0x248c429883f0966 0x2c49780ad003a 0x23c400084691232) (w 0x17c0f389550fd6 0x23c46df80050ffe 0x600287ff0fd6 0x221200ec01108ad)) (q (w 0x182c25640ad8562 0xa3e07a894a83cf 0x11cc27988471651 0x8b440d42b18c02) (w 0x6c186415982b2 0x24446288260845b 0x6c50e891d044e 0xe1c47a80fb126e))))) (q (q (q (q (w 0x313c4d34261801a 0x5c42e286250722 0x7fc1994309870e 0x270424585fd089e) (w 0x16f43d38cf7138e 0xef471e87a30c4a 0x18a443689a718be 0x34130810f0612)) (q (w 0x263c2b4821083ff 0xa946e942118ffe 0xe1c26f82110336 0x39a410087368423) (w 0x66c38080050782 0x7fe0ff82111006 0xf04734820100b1 0x8460cd8701000a))) (q (q (w 0x1fdc2cc89cb05a9 0x1ffc00d8171143a 0x8460ff83870422 0x1f6c3e1806d022d) (w 0x130c182819d0cae 0x20fc72180fb1906 0x7fc26f88f10f4e 0x18ac30d800d0422)) (q (w 0x1ac17385250682 0x180422b80bf0c6a 0x174c241406b87b2 0x8041c88db4822f) (w 0x2434113891884c3 0x5c41cf830b08d2 0x84408783870b8a 0x1f1a184c06b001a)))) (q (q (q (w 0x1be43668cdb11f6 0x2412186c1b90f36 0x20d423483051c12 0x129c0ce830d11ce) (w 0x225463a8c83017e 0xe1c184801504c2 0x84408781ff0c9e 0x39a0ffc06b001a)) (q (w 0x10ac63a8ca9128e 0x339408b8601089e 0x7fc2958c690ba6 0x1ae108810f00d6) (w 0xc2c0ba82c31d09 0x25741228298822f 0x2d5c74881190d42 0xfec185811703ff))) (q (q (w 0x5d413584cb0802 0x9ac0ff42119906 0x1e8c1d4824a83ff 0xc2c0ff8315063e) (w 0x7fe00b817504d6 0x7fc05a849108e9 0x109c1fc83f707e6 0x65c1e0821109e6)) (q (w 0x19220ffc0bf1906 0x2304300844b022e 0xed403580bf03fe 0x180444441179906) (w 0x45e641811708ae 0x23c20ffc15f11e1 0x3a42108c8df18ba 0x1ffc2378c83063a))))))) (q (q (q (q (q (q (w 0x45e03583c1022e 0x180431588cd0439 0x15f44ea8c410bfe 0x45c03581ad0062) (w 0x91626387a6843b 0x6942f28c3716d9 0x122c2488cf70b06 0x115c17682590f4e)) (q (w 0x112c06a8abd0b0a 0x45c035886d016a 0xde01b821d1686 0xbc206ac7150a49) (w 0xedc06a831d0906 0x3560358117006e 0x10242cb8daf0b99 0x6966e184f90cca))) (q (q (w 0x69449b812b107d 0x3ec497831d0626 0x207c48c88df06b2 0x6b4157806b0ffe) (w 0x192432285691952 0x45c06a80590c56 0x66455f412b806e 0x256c23f4199880e)) (q (w 0x1ec20481990fde 0x39f427e84a7066e 0x386c0ae80bf063a 0x32a432482c30256) (w 0x6b406a80590c56 0x1ee01b811700d6 0x1ec2c2848308dd 0x7ea03dc11700d6)))) (q (q (q (w 0xdc0cd86490c56 0x34c04c40d580f6 0x1640088b6f08ae 0x142c67b8441011a) (w 0xbb43d182f109fa 0x1ec0cd80d505b6 0x1ac08b8037002e 0x160c4ea88c0811b)) (q (w 0x1804173864d00d6 0x57a04cc08d07b2 0x1ac0d680311d22 0xc604682e7134e) (w 0x1c5404b883b065d 0x5c0188a8b016a 0xf642fc86010132 0x162018c08d05ce))) (q (q (w 0x3ec4a5406b8b12 0x2661ac8c84811b 0x18a46e4845b0c91 0x15b433c8aae81ab) (w 0x86288850f0042 0x263208bc84916f9 0xc144b0412b85f6 0x338a0aec17f01e6)) (q (w 0x9bc0db81b303aa 0x9fc14285f304da 0x3b407b866a82bf 0x3de0c38a4081db) (w 0x19e06580671bf1 0x6660398aeb0eb5 0x23220d2cbc50cad 0xa720d6c1090216))))) (q (q (q (q (w 0x75641a81b383a6 0x20fc40f849f06d9 0x5340ab41fb8c3a 0x12e4210414d8d06) (w 0x6c084885e82af 0x8764bc86448213 0x92e4f18aa10285 0x20da12cc34f15c1)) (q (w 0x3ad45a342618fda 0x1bcc4ae814c84db 0xfcc2f3414d8dd6 0x2a3c2d682751886) (w 0x41452b42758a7a 0xaf40b38be0850b 0x8a20b3c3730896 0x2514191422984be))) (q (q (w 0xa7672c898a84bf 0xabe26884d300b1 0x89c567811309c1 0x1c3437d81b904d6) (w 0xed41c083fe85b7 0x209c1a881ab0896 0x6c46441ab8036 0xcbc38e8eab10c2)) (q (w 0x21b40b8884a85e3 0x201c3a482f1070e 0x6ac46442f1865e 0x16cc006832f0c6a) (w 0x21c401881fc8357 0x382c178832f0356 0x5c446441ab865e 0x1d8419b82da83fb)))) (q (q (q (w 0x21b400d874b0356 0x6ae1978dff065e 0x7f216dcdff065d 0xcbc4258387100e) (w 0x6ac00d882c83fb 0x7f438e88c905b6 0x3aac5b087488357 0x382c3a585b30a92)) (q (w 0xcbc295871d0036 0x2a720d5c8c90356 0x10dc1c841fd8192 0xbc600d8d7085b7) (w 0x8e2184c613145d 0x184c11f4239876a 0xb7621a82dc847f 0x164a18ac01b1911))) (q (q (w 0x18a41b8431d8016 0xcbe1fa8a48863f 0x388a110c0170441 0x16943cf43438ab6) (w 0x2de05c80b68693 0x60a05cc3270c4d 0x8cc0ac4183832a 0x6561ac826c82b3)) (q (w 0x1afa119c6110b51 0x5fc00c426d892a 0x6860db81a08033 0xac2193c00d09e9) (w 0x85c3f742b18bf2 0xd3e29786ce842f 0x3de167849f01ed 0x6621b6c7331191)))))) (q (q (q (q (q (w 0x153c38e81d30222 0x121438681b916c2 0x6c570874b017e 0x1d5419a81ab0b66) (w 0x6ae464819986da 0x112c30984cd003d 0x20b40b8401f801a 0xdb43aa88070036)) (q (w 0x1cd40d587491192 0x232450e87348357 0x34ac6ea41ab8356 0x248c0b888a0866b) (w 0x226435a889686df 0x32a21b8c01502e2 0xa9444f43758c56 0x2821c0c01b0fee))) (q (q (w 0x24d2050c18702a2 0x28440f8ba31446 0x1a543cb8d45017e 0x1b4c36a82c313c6) (w 0x94c6af8d7b0d9a 0x1064038826b0b8a 0x1dec50240a18a12 0x132c12241518f82)) (q (w 0x2ac02680a6830f 0x29e55987ee809b 0x227a055c56b069d 0x9bc140410d821a) (w 0x3cc11340c38186 0x154430c42459066 0x221c607883284df 0x37a413588f703a6)))) (q (q (q (w 0x6c47c860b143a 0xe1628087d2869f 0x115419b88cd11ee 0x23e42698457017e) (w 0xc921c8c44b0036 0x21641c889db01c2 0x226a1c8c01b047e 0x23fc1c8839d943a)) (q (w 0x6c6ed88f88723 0x330447e439f8ad6 0x2b622580ac8743 0x27bc3da8d951761) (w 0x2f6a1d2c6eb0d0a 0x2ec42cb85f317ca 0x74c4ae89ef190a 0xea663e8490874f))) (q (q (w 0x20ca090c3530241 0x6c47c83ad806a 0x854038868c8763 0x35d46ed868703d2) (w 0x8560e981b90fce 0xede22589a300b5 0xedc26c84011a09 0x23da021c57d0086)) (q (w 0x3840d543b79bd2 0x31321dcc9db1586 0x14c58243c38896 0x1664571404f809e) (w 0x3bbc47f405392e6 0x35f411b8a3c87b3 0xb1c72a4237849e 0x80c1a185cc87c3))))) (q (q (q (q (w 0xd141f584548687 0x91447c43eb8a9a 0xac2df424591ee 0x315c282853d02f2) (w 0x20ca015c6150afa 0x12cc14243f381e6 0xbb42ed8ca487ef 0x2fc06488231952)) (q (w 0x1344035898e87f3 0x1792035c30f063e 0x8662e1821904ca 0x1f3a01dc03b0389) (w 0x71630984cd1012 0x246a132c3190cc9 0x114c22b430f9d56 0x133422581411012))) (q (q (w 0x16218fc611002e 0x35ba1fdca290bf6 0x1fdc41b87d900de 0x2643f7406f91ae) (w 0x4ac0b640998fee 0x5b62138e648257 0xffe21885870bc9 0x10c42f283db08a9)) (q (w 0x18c4732865306c2 0x2fdc51484cd0c02 0x16b41c1864f17da 0x374473243618c22) (w 0x318a1edcb1f1642 0x24ec2fa844505ae 0x133c2648e648803 0x1982203c70109ee)))) (q (q (q (w 0x39944e085fd0c02 0x107664c86650992 0x18046658c3508e5 0x108630986630cca) (w 0x2a4044809b00b1 0x160c732404d809a 0x126c31c8d2680b3 0x103c25b4089892a)) (q (w 0x21040bf88008137 0x10960c28a5a8153 0x3992213c3d90fe5 0xe61cd8c1b0072) (w 0x11d43008353074d 0x2a7c074861308ee 0x6360c68bde874f 0x37e06f8b450521))) (q (q (w 0x27a417d83010db5 0x44c36381be8857 0x772013c02701da 0x319202ecc2300ba) (w 0xa7c3fa40ed84d6 0x7761638bd68227 0x36dc01c85b505bd 0x44e089889c8073)) (q (w 0xaf415781670281 0x6aa00bc0170c26 0x260098009001e 0x632007c0f31dc1) (w 0x36c1b6401381b2 0x112c06e845682cf 0x80c044815e81bb 0x27da044c3e1082e)))))))) (q (q (q (q (q (q (w 0x2430984ad1836 0x5760ae883c82bf 0xd4c3b186591609 0xb7e20b8a7f09de) (w 0x235c2cc82a1105d 0x34c50881aa86db 0x134402c442d8896 0x241cd898f03ce)) (q (w 0x3542c782b680b3 0x263c0f389a7055e 0x164004860f0036 0x399460380b681ab) (w 0xf0c65e82bd0fd6 0x112c248848b01ce 0x5e411c87a6816f 0x6e474082f481cf))) (q (q (w 0x8e66fe82ae82f3 0x18a40f38e07055d 0x112c314821d0012 0xaf61c28910856f) (w 0x146221ac0d9008d 0x31042ff897b0076 0x276c63e80b68077 0x2de307801b0896)) (q (w 0x276c19b80bf0fa5 0xea22ec5011516 0x5e201dc5490afa 0xcdc1a880bf109a) (w 0x112c54589db18fa 0xb840fa803b0d6a 0xdac11641798012 0xcb470781f59cce)))) (q (q (q (w 0xacc1588314845b 0x90426684f305b6 0x10a42198e648563 0xac600d82b08567) (w 0x81c2e1825b07fd 0x191422d82190c5a 0x39942c1843113ca 0x161406a801b065a)) (q (w 0x233c0fa42198012 0x7d626682b109e6 0x2a2c00688cd1455 0x115a091c1230b0a) (w 0x112c17f825b8752 0x39941c1823e8563 0x33a44ba84370862 0x1ad4586804685c3))) (q (q (w 0xbfe05b8b610a92 0x22a43f480831051 0x106420243159136 0x10121b5c7f50fae) (w 0xdac567838108fa 0xdae1c3860f0036 0x2040b8838700fd 0x112c5458c7d062a)) (q (w 0xbfc2e2864f0c1e 0x7660e981d880ff 0x1adc0d78a1b077d 0x74c13583e10502) (w 0x6be076861d1a12 0x1fe004807f0a19 0x227c2cc82a11051 0x6c44d87e9114a))))) (q (q (q (q (w 0xbde17b8af485ff 0xbde17b830d1209 0x1fd43e285990fb9 0x2940ba82f70fee) (w 0x86c11280e906e2 0x100c65e83870622 0x2c341ef837907ea 0xdd430d85151cca)) (q (w 0x3294654882516c2 0x129c05f804f05fe 0x2a2c4ed80b70772 0x6c22f844b0a1a) (w 0x2403f864f0c1e 0x5443948a6c814b 0x12e40bf8bc08437 0x376c4f687e6844b))) (q (q (w 0x24c4041883c85ef 0x12540ec81ae8107 0x89405488390936 0x2382054c0bd1782) (w 0x2a441b41af848e 0x1fac04181af044a 0x83c4854083894e 0x2b3c41a40a9922e)) (q (w 0x7662cc826b0542 0x76448d89c31209 0x143400d80830152 0x276c05f8a8b066e) (w 0x2243f740838012 0x1fac34287770f22 0x1fd43e187bd0f7e 0x20043fe8ad50e36)))) (q (q (q (w 0x20c05e87f70ff2 0x129c03f80a50036 0x244ed80bf0a1a 0x2261d888fc8107) (w 0x29404187f30bee 0xb34172407f80fe 0x24440bc80b68107 0x22ac48e82eb0076)) (q (w 0x22aa01dc01b00b2 0x14547754059856e 0x2d8462f8ca50ad2 0x16400d8a8b016e) (w 0x27e4351403b8076 0x3cc74281190c72 0xcdc05f88cd113a 0x295441484d109a6))) (q (q (w 0x227c2868a8b13b6 0x2400d88ab1152 0x29615e891c80b3 0x97c134817506d5) (w 0x197458486090452 0x2942ee85e50b6a 0xd4472983dd05ba 0x7245b08667184e)) (q (w 0x17140408171180e 0x13c54583370036 0x2b0c63e81990c1e 0x14344ed80bf016e) (w 0xb7a027c0090896 0x210c49988e302fe 0x183c3f5834b0472 0x2a2c19b850d094e)))))) (q (q (q (w 0x2a600489db017e 0xabc5b083410aa1 0x2fc02780a9014a 0x143454589db066e) (w 0x13e02c80090036 0x2fc46683850fe9 0x276c26884d3066e 0x1fdc401850d1516)) (q (w 0x1fc00d803b009e 0xd3c1c8403b8012 0x226c48187f3016e 0x20fa01dc07f0076) (w 0x52c13f404f8712 0xc1437c850713c6 0x3241358cdb01e6 0xba40c987d080b3))) (q (q (w 0xb64247816080ff 0x1c0c98e49010a 0x100c726400781c2 0xee01d82aa810b) (w 0xd648c8035107d 0x1ffc63e825b14de 0x229c01889350896 0x2212070c0090076)) (w 0x1620b0c4c70996 0x384253883f02ee 0x386497881f0ffe 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644874441),(1,1805979735667294212),(2,15369576601),(3,1004408830312980613),(4,163),(5,16175112393),(6,15101255881),(7,1261024940040331272),(8,14161658060),(9,923341288241307793),(10,16107044936),(11,1148557009308278985),(12,37783101264014817846616089),(13,2040039),(14,13826097300),(15,77077507516134640141353094),(16,59152937974807478257833098148273266694),(17,1139548160786055369),(19,732890728837639914272332111893),(21,9335137995816192106548),(22,15237519568273341603919),(23,9408956494008477647008),(24,16980385985),(25,419245490406851381802327715417638234693650),(26,74961886890406794962051097),(27,1139543211976958005),(28,77078356138427325628039220),(29,1008924524232286261),(31,1333086382838702087),(32,108211996324561212201017397),(33,42208120912557121041162610791205322887),(34,210015244501051),(35,12886147125),(36,1459210814321369092),(37,129659876868988179732037639),(38,4868318109604165922084120947654791),(39,1116962533086461977),(40,4686022494356817559590),(41,38388006967746291124650022),(42,13825794191),(43,963883583378350223),(44,314465183166580639694477041689),(45,1108007568553951367),(46,1148550411634647231),(47,136354811420724),(48,479136350120297425260026634645980542402589),(49,77078356174465470240923838),(50,1148555360644612191),(51,2213847999418753818629),(52,10330505473188882989061),(53,77078356133923726000922786),(55,84633293776101446645497878),(58,6003873038891839809186222586249220),(61,1139534413736116277),(63,869289846375661713),(64,136905708413157),(65,1387177408263987220),(66,8228180198765087563912),(68,616566683378009625550721032217),(70,3468379737510031597588),(71,38386973855493774584840214),(73,389300641935207681905832873525591345864708),(74,72541157491527148764397597),(75,1204276),(76,108207347258586713270444056),(77,12987016787981033013279),(78,1085491220153868433),(79,14428971029),(80,614066620687752279068890275857),(81,347129889829874501647611943012970697826452),(82,76775276074692847824445460),(83,900803494196871191),(84,75264487739608567334576153),(85,1878069771674361909),(86,1148557008570106071),(87,693269394247027544480156811270),(88,1062177338641738441851440119827),(89,1400659618434326550),(90,1761413),(91,1121514515185467445),(92,32039854985043498058162180),(93,12013756469),(94,67),(97,1387137824704372755),(103,1033125766064871882756),(104,19949194611137382822494212),(106,77078356174448424522055733),(107,10000425012),(110,14429659188),(111,6936777500419930759220),(112,614090802967528090908832276533),(113,10537312308),(114,10000310324),(115,9150670555079096615127),(117,14647012049144898576388),(118,169333179719725),(120,123708548292753),(123,37782916796570230849773585),(126,119998505593084561550729220),(127,1787976885251268612),(129,307041169708493860410606764060),(131,1540282755446284295),(132,1121514518138265747),(134,1572966),(136,3726571094801736015897),(137,125351036878872),(139,38387896287281850947977286),(144,136903626842183),(145,9335174029560744960153),(147,9408924972659309617328),(148,1860043277261791263),(149,68627683591982260999249266564179157017),(151,1333127614658977809),(152,1860122994069708897),(154,389329884951174371177438964367626783047694),(158,38387564200851428121821215),(159,1585389670891126816),(160,135254830145734),(161,169328817643540),(162,140203706269844),(164,1121513967912140825),(166,6267492366631437491215913026035732),(167,126034243279441138918268934),(168,15790984946377372188742),(169,15237582622516415488022),(170,139654620438559),(171,314474552489378214395135647773),(172,14094924830806597050415),(174,72540235154328960844898324),(175,1148557009845362903),(176,125909182701783),(178,136353803935839),(179,84122639941766),(181,170427658002439),(182,1085491219885859020),(183,1040457422702567571),(184,136902150586440),(185,4685981958111276474399),(190,522439109545253668435404177425),(193,1148549861475590289),(195,1117016417613045964),(196,136904567349449),(197,106115556941876),(198,7564011833272793464977),(202,38387195256955056484040735),(204,9187446902900583858229),(207,1148541614467588249),(208,767554864101150264854581649426),(209,1040449724912705683),(210,314473645684251962642765398038),(211,63477857651019558785384092990754291743),(212,1391668916484743172),(213,9798992004),(214,1117010915356762244),(215,76169705905361605649408025),(216,240188780772595860250367836180),(217,4686036006804967317535),(222,30528992813381748808384517),(223,89471284000410157895974916),(224,1085494519158644788),(225,123622995624126565484593177),(226,77077507516134644034158792),(227,125355869642884),(234,68913457754040667925676119),(237,9408911461309530554439),(238,1711436584052023349),(239,4686035996358532907030),(243,1148557009912316066),(249,124826276857168573766492182),(250,140204444491991),(251,563012082606710813),(252,16711860310),(253,1116978478018699361),(254,30528070408622418444918809),(255,17047683286),(256,139104328909019),(257,1657393389933035565),(258,115154243088435036375621705),(259,102266259734690),(262,309519165886913837021411057689),(263,4685977454512118865945),(264,103372308125991632708026390),(265,15385147558008279416877),(266,2576143350272896772993434046079022),(267,557133471090570230726507692085),(268,626472924403017501419630723125),(269,314470925933356883128531599385),(270,1139548160786202834),(272,8855477608954727702660),(273,1040449725516660871),(275,463926290513338390),(278,9187564039927040811161),(279,31133049804735902688378888),(280,77078097884015240020369570),(281,77077839584555615481380999),(283,111232096440049602734235695),(286,484583194484865643738354659482244573675556),(287,1148544363515273416),(288,1148554810285105371),(289,2576175537922622588514282166984740),(290,8486529217773179412505),(292,16040190086),(293,229262267744309),(294,1108003719927685143),(300,125908510998661),(301,945841693856555061),(303,77076142290418560287391904),(304,8486074299785392349237),(306,1148548761762930849),(307,15975357804924149080093),(310,4612172460519565484064),(311,9187586566172522086600),(312,479164098140114835557433659434000871325721),(314,631422266339602925635977617570),(315,4611924726252015132694),(316,54504352029562670621589363099101954056),(317,1844845557902167146504),(322,1860038328989302815),(323,3579078225696647258134),(324,1589853690113278014),(325,812186593374793230411010482246),(326,12684795956),(327,28412966809682179250135060),(328,846774597487591476),(329,10920643648214781845525),(334,4686022485557973000214),(335,12953264180),(336,4685968444011107835929),(337,38387453493360439626801177),(339,16644038743),(340,16644571189),(341,16644243509),(343,1148549861341847756),(344,9408852905715999899701),(345,123709689569425),(349,1753174),(351,4685981958111276752969),(352,112713432015001),(356,1148549861475950740),(361,32038784983802034472189980),(362,572017632728301621),(363,1387137825643896837),(365,123709689569481),(368,140203907621079),(369,77077913371520365246292130),(371,139101174472756),(375,3726481021159048658949),(376,1121518367436030152),(377,1139542662422175796),(378,1603338098971279413),(379,1139480531626139701),(388,1148549861811642583),(389,14361501719),(391,9298194909239469219865),(395,84625951183758698876117000),(398,1135044011872788681),(399,9408920468511134507060),(400,4686035996356250951705),(402,9187478466033005797508),(403,9335079445721561366581),(404,14429691956),(405,68623971425745345577507974570825662468),(406,132506252402895),(407,9408947490107824922790),(408,4612122917624860950560),(409,950348591616016516),(410,479135186984953884648568406876631385391108),(412,4612194978516762591264),(414,1459208065542299657),(415,4612122919274396745760),(417,61147043699235356224753855194479411246),(419,115462211051653),(420,572024229798387759),(422,309517050082244048586826571801),(423,77078208487898147646603289),(432,9408924972110761697470),(434,136903559659572),(435,262474119257666047147497807878),(436,131951932522628),(438,569512869048237612723597647897),(439,7517069384),(443,1040455223410835663),(444,1080994217999245484),(445,314474553079777631738687561757),(446,463918595274326047),(447,1040449724912705671),(448,16710942744),(449,1148550411634614491),(450,463926291520200724),(453,1657456611449118793),(455,60450460408816211336028227),(456,9408848402119325360224),(458,27039029280733547775747421557884760515996335570969),(459,14094147636),(460,14056927951404959326309),(461,1148557009375387855),(462,136904230830132),(463,75263896975367770611646517),(464,9408960997057878687840),(465,594281345004065825439253545012),(466,11400650844136947630140),(467,124833029005076127409823797),(469,1044949476249747465),(470,554635525606818109447677059097),(471,68916520251368111275745332),(473,15053020595190753755202),(475,9187586557374481858656),(477,932334193576419462),(478,140204712665140),(480,123708951240857),(481,9076834030390317596806),(482,2535541389237231488941044099448852),(483,136902620348488),(484,37780887443024900887068680),(486,114860939934234693262360653),(488,8301904114219379490868),(491,136341656674329),(492,15033639008),(493,132506252402848),(496,1387177408666705940),(499,13577312605488510918735),(500,1657386792527716400),(501,1121522214786596917),(502,4612122919274396909628),(503,10268778629),(504,3468379719917845553172),(505,123151744966679),(507,1860039978256744479),(508,5152358509832562888776593252229141),(509,9408920468511134417086),(512,3813846674439143418487930540430834944115646489),(514,609131486839280785675740512281),(515,140202833682592),(517,12986944728737727979552),(520,12987070831176427577376),(525,16644251700),(526,9408924975959052460222),(528,9408875427566387265726),(530,12987016787980898770969),(531,15033171992),(533,119695093600579740055552004),(534,1040449721691447428),(535,16979828788),(538,105563653578805),(540,1657386792192180271),(543,4868332964281059952614886513688712),(548,123709957873821),(552,1108009218089869447),(553,896305396288897076),(558,118204413026357),(572,2150175606465101724096830399414301),(573,1116962534160392245),(575,9334737104521325355032),(576,9408960997608574746817),(579,9150157074339610173448),(580,12987079838376688607257),(581,702645114753835061),(594,24181209932196912868540433),(610,17614218290707897049534109230584676396),(621,38388006895683748143300637),(622,37783433305411991298613273),(624,463926291520061448),(639,140202162643145),(641,136904097587350),(643,28412044382406501225152534),(645,15369183365),(646,136904097587362),(649,3468379716619109343251),(651,6287861445940965791774791132397574),(653,11474446833129337110566),(657,846789374361613980964590247961),(658,16980148412),(660,15385147566807593812028),(664,1589839394113216572),(666,3911007009242331013124),(668,14942159953224739758086),(681,4685981958111478079561),(683,1477224663142137881),(687,210023767433310),(688,1466516),(689,32038969451238373051219972),(690,1387164214594281522),(691,1711436585126060123),(695,279807395833728110513388732462),(712,8782545827965852241332386650013700),(714,138555177050236),(723,13503521126143398363182),(728,144295842390971137499199812168315419279364),(731,572004986129915935),(746,123709957873855),(748,983009019209995686307134906386),(751,139104932896916),(752,76171219038349435975893196),(763,138555176222816),(818,140203706269886),(819,136905708413129),(821,1751936540138848260),(822,1396185706023608345),(825,4169450593400995913745),(827,1823994134176776196),(828,1842008532686258180),(829,1661881595122647120),(834,3547445),(835,1337638915230441525),(839,9076798001593969737874),(840,38388006895682650913603616),(843,767560909431238121950898536470),(844,1769972931565568044),(847,13208332683066888069164),(850,2287567419519688425480),(852,3514649),(853,3547417),(856,3318043),(858,136905372655817),(859,262470492037476332793191841836),(860,3547421),(861,38388006895682649101434911),(862,110511455780977),(864,3514655),(872,3481897),(874,3547433),(875,14499618272979467206722),(876,15090976935049859096580),(877,1783483730447679532),(878,14942340130748496445506),(879,1819512527466643500),(880,1842030525603495980),(882,479164098140114835557433659433999461982228),(884,3579060207449779937300),(886,3579060196456140087321),(890,609131486839352852615627276313),(891,2693503884329320914966),(893,1026874047126208537),(903,3252549),(909,14093884498193834369118),(915,3481929),(916,3514697),(918,126035128804232467466305562),(920,14610298737421724516418),(924,307041169708493862060008423452),(928,3579060207452598558745),(930,3514711),(936,77077913371531360362569890),(937,463918595274489878),(941,1333122119449739289),(943,3514721),(948,3416421),(949,14020097521898996146268),(950,3481957),(953,238047623241764),(956,3481959),(962,139104395944136),(963,2941239),(967,12987070831177568067609),(968,3481969),(969,122408425186410819356295234),(979,136354073264332),(981,29319919505397767626555414),(988,8523538463),(996,563012082606768181),(997,8486511190180530675737),(1011,572013784303370293),(1014,572025877991694367),(1028,1148541614467727495),(1043,136905372770519),(1058,14094114949),(1063,1148541615004549255),(1065,1540284404982276118),(1066,1148554808607236246),(1069,1148555360644874430),(1070,210015244632123),(1073,1540298698364862486),(1076,138555176222744),(1077,109961364504585),(1079,911234490275623093608414576718),(1081,76171182117838041390915780),(1085,76473782543651420004671702),(1086,4685981958111478079513),(1087,9298194951023394218009),(1088,4686022496006085001254),(1089,572024230469492798),(1090,125908712874190),(1091,11474338740137854648345),(1093,31133566336097861169782806),(1094,623991300413729154540505931863),(1096,16912449632),(1105,12987016787982040137801),(1111,314474553079768619037713752093),(1119,29319919527911914922516500),(1122,1603336998251732997),(1124,136349240836228),(1126,125908712800453),(1133,1261025489796145157),(1142,1860034479557951510),(1149,1333127614524760081),(1156,99143871148963304418385990),(1168,1819512526996881452),(1170,2150190460839210870385627984396327),(1172,10200973336),(1174,9408924972109151125670),(1184,1720444885033271358),(1185,1720444885033271327),(1186,1148524020670759074),(1188,34156213174253781957345348),(1190,3579060201952221798408),(1192,12618009843414641926169),(1193,1148536116574019782),(1194,3383639),(1195,1387137825308385300),(1197,463922444504735766),(1198,3383607),(1200,2287634973514098982932),(1201,1720444885033295903),(1202,3416445),(1203,3121505),(1206,37783433323428041827393568),(1207,864776896871931929),(1209,14093884498193834369086),(1217,1589840493758890006),(1218,1540282755446104086),(1219,2056340),(1220,16980476052),(1222,1396163717401845791),(1224,77078245480485829578571931),(1225,3383679),(1229,3121521),(1231,12617996332615759814681),(1233,16980566252),(1235,17114833084),(1240,34156213124710336557350944),(1242,1049422282772512792),(1245,1040449725517078678),(1248,14094541001),(1250,309521886228302928163606331430),(1251,13758963860),(1255,1711436586065436741),(1257,732880452451601299967869861894),(1258,139104396026044),(1261,1761428),(1263,131951932645510),(1265,3416373),(1267,1860056473481756703),(1269,88521223381088),(1271,3383655),(1272,563012082741321781),(1277,115465033918152339079282710),(1280,169877902245910),(1283,14020097521897922011165),(1290,2892105),(1293,3137847),(1294,16711688244),(1298,29319845686892426971840520),(1302,37783433305410893599178784),(1304,11990861078954968186946),(1309,594257162724064806676216750104),(1311,4686035998005317124127),(1312,37782916796576829731733536),(1314,12987016787981905764384),(1319,1148555905367113890),(1321,3468379744108309430294),(1322,105559626096665),(1323,1860038328989302806),(1325,12987016787980898795549),(1326,1787965337157812228),(1328,119688342092277903713206338),(1331,3547447),(1334,12101573072442572193817),(1340,136345952182359),(1342,34155733486834876428845064),(1345,12618036865012607426579),(1346,2695449),(1347,900773256620154905),(1348,29319845686869884097691656),(1349,1761476),(1352,3800421130838011592726),(1353,72241878047169870420320452),(1356,1720444884026638387),(1358,30528070408622418444886036),(1359,170431214952470),(1363,1261048029985841174),(1373,16711360564),(1376,12885614615),(1380,16711360542),(1381,14429692057),(1382,14020088513050473570349),(1383,3800484180133484576788),(1384,279805582297442758076450619465),(1385,864776898751209525),(1386,4686036006804967432286),(1388,3210012724991264808980),(1389,132506252222609),(1391,202863116861448),(1400,1022615550695204518670360952854),(1402,14093884496544566927454),(1403,8301940165559205372040),(1406,6936754982421794029713),(1407,631419243840446821342454792354),(1409,1108009218089869510),(1410,135254360244374),(1412,869298643609600157),(1413,1022563257273840241868556894227),(1414,9335079440222996930717),(1415,4685981949314176983088),(1416,38388006967746293204910118),(1422,139103859155163),(1424,123709756727456),(1425,9076870067985173766183),(1429,12987079838376621506589),(1431,8855401035659521876039),(1435,9408911461310067622054),(1441,1139534415212847257),(1445,1080973871395962929),(1448,136354945851492),(1450,131954281414705),(1452,1720444885033402430),(1453,1711436585126035507),(1456,16712007895),(1457,1771058585455820980232),(1459,15385147566807594008612),(1463,869296994543485073),(1464,1787965337627713540),(1465,1612358493171146853),(1467,4612122915423555657753),(1468,123314603042287727034376258),(1470,13208440776058035019846),(1471,13577312605488041173069),(1472,1261025489527685125),(1474,13208377720165559361615),(1475,196819964190821),(1477,170430141186055),(1479,309519165702428384634585186336),(1483,7464832944337904382840132078010414),(1485,16644038719),(1489,13577366650332836921392),(1490,77078356174462718240612514),(1493,12885942335),(1496,196819494387782),(1497,196819494412358),(1500,702614870398566425),(1514,11364333897556675043381),(1516,1711436584052023325),(1518,1261055729318699028),(1519,7564011834922329342097),(1523,9408924972660920287408),(1524,1603340847884836932),(1525,1860038328989302809),(1529,14020088513049668231213),(1531,1148555360108077246),(1532,13134644785966536564804),(1533,1540282755445891091),(1534,1333121018260299781),(1535,314468809833471633322033012780),(1540,1261061227816362001),(1543,1396143374825938969),(1547,56630687506439),(1549,140204713058509),(1550,17114800360),(1556,14462814868921438027822),(1560,1085491218744877213),(1564,37783433354953239218593817),(1566,38388006967749042118557776),(1567,125908712833230),(1568,139105000104165),(1569,9408924972108614082722),(1572,1540298698834763798),(1576,9372067513853228646472),(1577,15369609364),(1578,309514329740872988338164072470),(1583,140204712665245),(1587,1148557009912316094),(1589,4685981949314176983048),(1591,1603340847884836900),(1593,4612122917624860639254),(1594,123709957988553),(1597,9224480049372071608498),(1598,1720453),(1599,123709957873817),(1600,10330568523584135995417),(1601,15101190304),(1602,196819964190790),(1605,1117016417277452433),(1606,12987016787982039638033),(1607,3579082729299630088221),(1608,132506252460233),(1609,13490167941),(1610,1148555360108077278),(1614,1148553159809392795),(1616,1860038328989499417),(1625,10330415389101976133654),(1630,1108003719927685270),(1631,170430141087763),(1632,140204444623049),(1638,139652338819167),(1639,12027736547755672788998),(1645,1396185707030241305),(1646,3800466176181677580313),(1647,1013431975909269661),(1651,1761301),(1657,549493036447744019),(1659,16980254925),(1661,1878060425019826196),(1665,9408979020804250935458),(1667,140195182403647),(1668,572024229797994543),(1670,106390084321065883868069917),(1671,631425591254555267487008948396),(1677,2941237),(1680,1540281106178498585),(1681,314468810091766581100472901652),(1682,2576128491667288936085707345477676),(1689,1148557009912447198),(1691,136905774579814),(1694,15238406781248626540566),(1696,129660504112334830194294803),(1698,1387164214124494868),(1699,169331569106964),(1700,123709018349721),(1702,262472305979671133941301526556),(1703,549710364806472495737670254724),(1705,119687567288493311217205314),(1708,1396163717401845785),(1714,170431215026229),(1715,1396172513494687769),(1716,15385147558008749203492),(1721,309519165997544756919495245870),(1723,12101528030949210136644),(1725,454896551270416392),(1727,188022797295635),(1730,279808000370424893023302664236),(1733,10367565622014466637846),(1739,1603338098971279396),(1740,13134644792563807584292),(1741,84633071946762460648939545),(1744,702609372504858647),(1749,279805582297442755326731616278),(1750,12655038453846748413990),(1756,34155954870289456265691158),(1758,1612350795918622767),(1760,1860056472676524126),(1761,1148554259522642124),(1768,132506252320928),(1770,262474421489161483201370275844),(1771,13208440776058034905161),(1772,16643710999),(1773,59380540940341),(1774,1932095923027591238),(1779,1261055726567235591),(1780,136905708314825),(1785,1139547611097202740),(1790,140204444623077),(1792,132506789404744),(1796,4685981958111276548149),(1800,1265563178176593945),(1801,1035942826683719814),(1802,8744603462786767626394),(1805,139104932987028),(1806,1724926490199891999),(1808,77078356174452266839613462),(1811,103366958029716177836752903),(1814,3468379716618840866835),(1815,123153825923159),(1818,123160269340877),(1820,1080925489729904665),(1822,1148557008704118946),(1824,127558718603397),(1827,83569393541149),(1831,14905446626656480772125),(1833,1026935627428962436),(1839,136354542657689),(1842,14631420108),(1846,262463237855265752723526688774),(1847,169331569164341),(1848,1794196),(1849,9371981927318366642201),(1850,139654687866904),(1853,38388006967745193223880735),(1855,140204444524745),(1857,1400676115739484189),(1860,1396172515172589593),(1861,10201260055),(1864,139104932896956),(1866,67704531880377345194516553),(1869,463918595274326038),(1871,3468379728164182761491),(1872,72544035579977143990100055),(1876,56630687875097),(1877,56630687899673),(1878,15237506057473788264511),(1879,1117002665663586329),(1883,14020088508101261893661),(1884,8486204919017993150497),(1885,1333091880531075077),(1886,12986944719391476154397),(1887,1008876141962584151),(1890,105563586043937),(1891,13154623641),(1892,900773258164101192),(1893,8276094662233603991441753449431069),(1894,14093884491596093415511),(1896,15089733919008555704326),(1899,136904097587398),(1900,114859390407724804742627350),(1901,1035875747950215193),(1905,10330568511489306730504),(1906,6247244631740855145399419461148678),(1907,136902620684360),(1908,13423026248)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743080 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x277c02d86150069 0x24d4225892f08ae 0x20fa01ac8a70062 0x24d401a84a70642) (w 0x1ffc07088a70062 0xea01ac03b126e 0xd426684490562 0x243201ac03b114e)) (q (w 0x5e616780e18f92 0x726368872704f1 0x353a0ecc4090ce5 0x31f422b825b0916) (w 0xf6a112c0090896 0x129c02c4229832e 0x20fc0ba8937044a 0x207c1ed82e1065a))) (q (q (w 0x1ffc01d8035001a 0xec45380350452 0x2a2a02cc0b7006b 0x13f45908e6507aa) (w 0xec02c81971906 0x896004850c80b3 0x6c2a8822982c2 0x8e6006860f0c32)) (q (w 0x129c0b08ad51139 0x227c0fa88ab0a1a 0xd2123c0090036 0x227211cc03b0472) (w 0x22ac3f4889f041e 0x8e42e2882700b2 0xec01a801b03ea 0xee25c8172806b)))) (q (q (q (w 0x20fc01d806b126d 0x24641358acf121a 0x115405f842d066e 0xd4225845718fa) (w 0x244978935114e 0x6b465e405991fe 0x18ac63e8455119a 0x15f462089a30c02)) (q (w 0xcdc1c2891882e7 0x31f422a80bf085a 0x243401a844b08ae 0xd449a805902e6) (w 0x5ce565881e80b3 0xd447f8059093e 0x24340b084f680b3 0x67c48c89370fce))) (q (q (w 0xb3c0cd80db085a 0x229c01a8b43126a 0x5cc225845700b2 0xec4524059806a) (w 0x227446688290f0a 0x2c1465e837308ba 0x34c0cc88ab0216 0x2a2c4ed8c7d01aa)) (q (w 0x202c24f88a90896 0x226c08783810c1e 0x2b2c01a8059054a 0x48c2fb40d5806a) (w 0xa9426f88a5048e 0x165456987e68247 0x48c4138219113a 0x7d4455810f0702))))) (q (q (q (q (w 0x2eac16a4123854a 0x229410cc59902e7 0x7d44558123045a 0x164152838101aa) (w 0x1b6a01ac035021e 0xe5202cc2c7059a 0x20c1f0863b0822 0x278c4b286d10ec6)) (q (w 0x12d435186a70d56 0x1cc45f811f0956 0xc1c4a040838c3a 0x264c55380eb00b2) (w 0x1aec3b187570d56 0x5fc06584b90912 0x2c8464584fc80b3 0x244a240d5833a))) (q (q (w 0x48e004820681d7 0x2c220fac009149d 0x245b742078012 0x8e60048332845b) (w 0xb8a118c0090461 0x2462142478012 0x9a60048afe84b7 0x340a13cc00908a5)) (q (w 0x2471e42b18012 0xaf60048ba4856f 0xeea16ac0090649 0x243a842d98012) (w 0xb7e00483a285bb 0x97a0f3c00903cd 0x2413a425f8012 0x1ae004806a84eb)))) (q (q (q (w 0xe2021c0090085 0x1b418b40098012 0x142c0b781aa8073 0x88c65e847709b2) (w 0x13b20b7c6150896 0x24640b7817b0512 0x20fc25c83050076 0x237c20b82ab006a)) (q (w 0x5be49788ff0c9e 0x88e22b8c7d0859 0x40434287731dc9 0xc1427689830ec6) (w 0x9ac41f817b0972 0x105c4638923006a 0x24340dc892f11be 0x872080c8ff02de))) (q (q (w 0x24dc314844b00d6 0x406453881f0202 0x112c1e188450359 0x10b422b416f8c26) (w 0x20fc0bd81568513 0x23fc46f8417126a 0x129c1e24157903e 0x5bc22b805b017e)) (q (w 0x184c49a82cf006a 0xaac41f817b0896 0x9620b7c81f11fe 0x5bc14480db81b6) (w 0x207c0bc82ab0896 0x237c47f8935082e 0x24bc0808157126e 0x55e68d8d448203)))))) (q (q (q (q (q (w 0x5e6135816f96e6 0x1a1c54f803f00e9 0x31406681d31d06 0x24640dc810f02f2) (w 0x243449b81ad1376 0x112c0008017068e 0x4041558387125e 0x144864017903e)) (q (w 0x24bc155881f03ee 0x5e0808017126a 0x24640cf847b126d 0x61c110403f8556) (w 0x50c05f80db18a6 0x1ed434282cf0556 0x18743e4863f121a 0xb3c01f819f126e))) (q (q (w 0xd44538b43126a 0x207c00b82ab125e 0x11541a5890c802f 0xb644c4403f85ee) (w 0x3a0c48680430afa 0x1e9c41f83051aca 0x5c40f8785007e 0x112c3278919114e)) (q (w 0x4c43d4403f8556 0x207c01f8935140e 0x5340a1403f91fe 0x112c01a8457017e) (w 0x5c0af8935059e 0x207c47f883f02f6 0xfc49b891903a6 0xaac2258222807f)))) (q (q (q (w 0x66c1ed403f807e 0x5c15588a7007e 0x3a0c5cd8d64807f 0x5c40f800b121a) (w 0x10e48c8937007e 0x1a7a03ac00b1219 0x5ac0a782fb0eea 0xb3c2ba85771aca)) (q (w 0x20fc49a8ddb1d06 0x207c005815f121a 0x9ac01f8387002e 0x232200bc9190086) (w 0x68c1bf844b068e 0x2b2c155803f002e 0x16ec09140178556 0x1d742cb81c8807f))) (q (q (w 0x1da43e181a68087 0x40614b86f914ce 0x10e412781cf15bd 0x73c0ac81ea8247) (w 0x3cc0598c0e8263 0x74c1f9827a8167 0x53600d88f904d6 0x53e314844b0439)) (q (w 0x1d8c536812109cd 0x105c35386ab0e4e 0x210c10d88368243 0x2c142818353094e) (w 0x46a0acc60f0036 0x4840ac80e919ce 0x1cc307840502fe 0x2b20acc44b082e))))) (q (q (q (q (w 0x6c0ac815f847e 0x56600d860f04de 0x57c673815d1265 0x183c13781590036) (w 0x285427341598036 0x140c1a984a714da 0x57620b860f160a 0x1cac5338a9f106d)) (q (w 0x2fc22c83370aae 0x5fc0ae80e90236 0x183c00d8121080a 0x486225841700e6) (w 0x247c4618e390105 0x20c02c883c8107 0xe9a02cc91f1186 0x22fc35084a712ba))) (q (q (w 0x6c48b8073023e 0x2a1455340839c72 0x21541a980e90726 0x116419b88cd12a6) (w 0x8fc71c8083017e 0x1cc00d80591266 0x6c137844b1262 0x1660ac81210c1e)) (q (w 0x1ff4041c03b0fc1 0x200a074c01b0fee 0x9bc00d80e902be 0x3a602c801b0c1e) (w 0x200c00d80830fed 0x2a2a090c0590ffa 0x48411282af0696 0x4844f887f48243)))) (q (q (q (w 0x6c3fb80e91002 0x5c01a80590ffa 0x237400d836c80b3 0x3a602c87ef002e) (w 0x8fc60e80ad0aa1 0x6c07488e3015b 0x238a074c059002e 0x1fba090c7ef035e)) (q (w 0x9bc090864f0152 0x164074860f0036 0x81461e4059802e 0x3a62cc856b0ed6) (w 0x2c7413d824d1109 0x183c30c826b03a6 0x339c00d88f90896 0x2d40b082d48243))) (q (q (w 0x2d6225812108ae 0x2d42fb80891205 0x8a400b408980e6 0x9bc00b80590112) (w 0x22600b801b0c1e 0x17da05ac2290fe5 0x2d43fa832701d2 0x1fdc3fe87f31006)) (q (w 0x6c02c80350112 0xc40234089802e 0x58410b84f6816b 0x1864018855111c2) (w 0x234c44b860f0036 0x22600b80590112 0xe4440980c90299 0x16404487f300e6))))))) (q (q (q (q (q (q (w 0x175402340e9802e 0x48600d84cd0842 0x22409080e911a5 0x50a02cc01700b2) (w 0x5cc44f4089874a 0xa9400d889f0b32 0x5c02c82a51156 0x48615288a481d3)) (q (w 0x3a600b805901d2 0x222056c01b0159 0xd4c05f80d915a6 0x6640858b0508ae) (w 0xa94307844b01b6 0x2b445489f1113a 0xa9400d889f0212 0x16401a80e90242))) (q (q (w 0xe1c00a4035802e 0x188c2b78cfa80b3 0x168437c8905056a 0x37a4283829d0b3e) (w 0xa8466d80f3060a 0x247441b84b902fe 0x22605e826b0036 0x20d2056c157170d)) (q (w 0x36e135884302de 0xec079822718a1 0x2241c3854d01b6 0x18641c3801519ce) (w 0x9ac056403b8c1e 0x1fdc04188028113 0x5400b801b0076 0x22201dc035070e)))) (q (q (q (w 0x6e434382270526 0x240c47b81d30b32 0x37a405a87f311f2 0x183c00d803b0bee) (w 0xd41c38015002e 0x23e41d689028107 0xe1c00a801b001a 0x27c40c487f48113)) (q (w 0x20c01d80890fee 0xe1c00a80170036 0x303c420403b806a 0x243c13581d3110e) (w 0x3992041c01b1236 0x13fc00d83091382 0xd3c44d40898896 0x22401d40ad801a))) (q (q (w 0x5201dc017006a 0xe0445583870432 0x22a2044c2a5021e 0x22744f882a5029e) (w 0x541c08089000a 0xec152810f070e 0x6f201ac017006a 0x7f440b403b8676)) (q (w 0xd3441b40899d72 0x224586891b01b7 0x6c4898381120a 0x9ac2a485c502e2) (w 0x243c58680b68113 0xfe454e40e9802e 0x5c410781110106 0x4260e9826b0b8a))))) (q (q (q (q (w 0x42440182f71001 0x3a600b803501d2 0x9ac4888a3f1069 0x27c54e410983a6) (w 0x9ac039811109c2 0x85204fc1b903a6 0x1f9c30e82c70692 0x376c2ac809f1006)) (q (w 0x5c404480e90212 0xd400b85490b8a 0x240a044c01716c2 0x2da074c8f7041e) (w 0x1fca05bc3db032e 0x6c05b88f901d2 0x2245b085490b8a 0x2260238035002e))) (q (q (w 0x3a61cd8c1b1cc9 0x36e48980db1209 0x27c41a817f0165 0x20c06d826b03a6) (w 0xec0d440838036 0x351c280826b0077 0x2fc04187f70fea 0x20411f80e913b6)) (q (w 0x5c4044860f0036 0x20600b80350b8a 0x37f400d80b70489 0x5c04084810fe6) (w 0x2060238089006a 0x20e00b86b50069 0x202023c171008d 0x5c43f440818106)))) (q (q (q (w 0x1524020889c8107 0x278c3b486d10ef2 0xa5437c86fd16c2 0x227c13581d3060a) (w 0xa9445588290036 0x2fc01d827c8083 0x9ac565845715a6 0x227445481b90a02)) (q (w 0x6c1528897113e 0x8fc6fe80e90896 0x20435a801b0082 0x7fc00bc017006a) (w 0x5c15388f0806b 0x105c3a0883e8077 0xf4c1e789488083 0x3512040c1030e72))) (q (q (w 0x1a844f189931532 0x38b439885d90d46 0x2040c280c9093a 0xf2c4a440818962) (w 0x286c5ac4089879e 0xf4c044409f9ab2 0x5442f68ddc8113 0x2ce1af84bf022e)) (q (w 0x2de20a867b16fd 0x34945ff85a1013d 0x27e16682c7097e 0x361206dc01702c9) (w 0x1e3411b40e9858e 0x257409541038d9a 0x7c411d81348213 0x3f435687830b4e)))))) (q (q (q (q (q (w 0x1a46908bfb0cb6 0x1a8436087450f86 0xd5465086ff14ce 0x16dc13b830519b6) (w 0x1a6261861d01ea 0x27ec13e84470a2d 0x25544c9898508ce 0x1d8c3ab8a670d0a)) (q (w 0x12c43d584ef06b6 0x23c449188c7126e 0x3f646f8417002e 0x36c6d582b71231) (w 0x23c449a88a701fa 0x3f649788df002e 0x295c6bf80450ac5 0x552022c9551326))) (q (q (w 0x20fc0bd881f18be 0x24d447888a701fa 0xadc49b40fd802e 0x2a7c14b89191736) (w 0x9ac73786eb12ba 0x3f4000890d114e 0x74c54840fd926a 0x36c108410b84d6)) (q (w 0x3a0c3a2890d0016 0x207c48c8a9f0dfe 0xec49b8c5f0562 0x229c00b893501fa) (w 0x281c4b388a28077 0xfd402640fd893e 0x113422782390022 0x2554624863e8023)))) (q (q (q (w 0x228c3ac875712ca 0x2b344cd8202809b 0x2c3c0f282428223 0x2ffc2cf835518d6) (w 0x1341f6849b0222 0x105c258861d03be 0x323402189b08223 0x105c03882530302)) (q (w 0x45e2dc86648087 0x6340b180bb0465 0x14ec2dd8249040e 0x45c21f805500ae) (w 0x45e06c818f0c22 0x8b418d8c9d02c5 0x3640c78611022e 0x58c15c8268822f))) (q (q (w 0x15402b8c7b00fe 0x135421f862f091a 0x18442828011010a 0x2322008c0071c6a) (w 0x198405d81390466 0x8b418d81f502c6 0x1c008825704ba 0x141400b81171c6a)) (q (w 0x24bc3e4890d0c22 0x1e15580d9031e 0x46075831315f9 0x1c1f7807706d1) (w 0x36402187db0022 0x13424f881f031e 0x24dc308883f0966 0x3a6c48c85050222))))) (q (q (q (q (w 0x231c3e4890d04d6 0x5c47882ab1246 0x229c49788df09be 0x407040078076) (w 0x1e01d892f000e 0x11ac0e582f903b5 0x25744aa8a57131a 0x16b448685650dd6)) (q (w 0x9ac74d891904ea 0x55446f801711e2 0x5c478883f0966 0x237c1ac810a809b) (w 0x1d202ac01711e2 0x2a7c37c89e31cde 0x207a02bc919009a 0xc4c18c848d1c2a))) (q (q (w 0x2fdc64a80f701d6 0x10ec2b4862f0fb6 0x49c2f187a70812 0x16b412d824717ce) (w 0x15c70087b9126e 0x1341c3801711e2 0x229c01d8007107e 0x139c2988ad0800f)) (q (w 0x3764003403b882e 0x1c8a003c01711e2 0x3fc48481b71ad2 0x1362318d530e1e) (w 0x24d400382c3134d 0x7340d04057806a 0x1c412981ed03d6 0x2845a8804280eb)))) (q (q (q (w 0x15c167881f031e 0x2464308892f000e 0xaac453810512b6 0x5c478883f0966) (w 0x7d2021c03511be 0x16e435b86690456 0x19a203bc61107c6 0x1e9c317813b007e)) (q (w 0x184449188c700ee 0x21bc142878a807f 0x1b5c35b8781039a 0xfc24687a707c6) (w 0x440b18169010e 0x126c31c80d90026 0xb0c49188c7092a 0x2464259818f0c9e))) (q (q (w 0xd546b983428027 0x1e44429846b039a 0x1d5c3ae8955050a 0x10c3ed80131146) (w 0x20fc259810512b6 0x193c45382ab118e 0x207c16682c7006a 0x23c40038057059e)) (q (w 0x24bc46f8417002e 0x119c46280ce8027 0x1d146a38d7f020e 0x1be437f89e30ed2) (w 0xc8c48682f9052e 0x15448c825b04ea 0x9ac53c883f020a 0xb3c40f818f0026)))))))) (q (q (q (q (q (q (q (w 0x23c446f803500ae 0x229c155810f002e 0x402009c0070586 0x6e41358105060a) (w 0x23c449788c7126e 0x4486883f01b6 0x269c01fc013002e 0x10e00382c3126a)) (q (w 0x1e9c0b189871321 0x1734437859707c6 0x15648c86110c9e 0x2de4667844508d9) (w 0xbe438f878900aa 0x40c0b5898d0dc2 0x2ac37c873f0f1a 0xb04486856b13e2))) (q (q (w 0x248c463800101b2 0x24bc00983870586 0x63c16682c701b6 0x1c02182cf103e) (w 0x9ac01f82ab114e 0x5c478883f020a 0x1a7c3c38a9e807f 0xc1470e89628087)) (q (w 0x15c00b88f1107e 0x96c0514055926e 0x10c48c8e010b5a 0x364486883f020a) (w 0x63c1c388f10002 0x207c02a80170556 0x18d416782c7059a 0x1c009803f00ae)))) (q (q (q (w 0x34c0b34001914e 0x12f4096872c800f 0x13f41ea8dc28027 0x1fb441f403f89ee) (w 0x23fc4788031126a 0x3522021c0170002 0xfc76340558866 0x1543ed403f903e)) (q (w 0x350463f80751b86 0x1bcc17d895d0da2 0x50c56c86eb0de2 0xaac00b88f11246) (w 0xc449a82cf04d6 0x31fa02bc00111fe 0x243462980759b86 0x1f6c03882531af6))) (q (q (w 0x2fc0188935059e 0x23fc155883f00ae 0x15e46f892f0002 0xfa02ac05500e9) (w 0xaac0cd805500ae 0x10c49b800111fe 0x2b6c3ed403f8552 0x278c36080ed0126)) (q (w 0x2b6437c86ff019a 0x20fc0828305131a 0x24d463f82cf094e 0x23c449188c70062) (w 0xaac00088ff002e 0x72021c2a9103e 0x3641548dd10782 0x447f80430322))))) (q (q (q (q (w 0x1d200ec03f0556 0x23fc453819b1ba2 0x7449b82ab0002 0x1324159401d807e) (w 0x229a01fc4f709fa 0xaaa021c9350062 0x101c00088ff1cbe 0x447f801d006a)) (q (w 0xb3c24f8a2c8003 0x9f47368280803b 0x15607d8380806b 0x203a02bcc810701) (w 0x207440b88230aa6 0x154c05381f280e3 0x204407e88d080eb 0x1ba203bc8ef11ea))) (q (q (w 0x6c48b8837082e 0xa3c41e407f8192 0x32403f855306b2 0x210c07a8daa810b) (w 0x24e74a88f8810f 0x28647e88d31206 0x2474499803b11c5 0x1c4167849f09b6)) (q (w 0x400d801700ee 0x234420b801c8147 0x12c430e88ef1022 0x1de47a88f300ee) (w 0x12c4051888d1261 0x5c03b80010036 0x200c5bb89388147 0x5c03b80710146)))) (q (q (q (w 0x11fa051c0010036 0x5c0fc855300fe 0x2143fe407f8002 0x5c0fc84b100fe) (w 0x28ec75c407f8002 0x7e4038807f030a 0x1fe000801b002e 0x61403a86a11901)) (q (w 0x1fc46b88dd0fde 0x6c00b81f900e2 0x333404340758002 0x247449988e3030a) (w 0x6c03880751006 0x1d6000801703f2 0x1fe64080fb1b15 0x5c0fc80750141))) (q (q (w 0x1da03ac0010036 0x1de40887f1030a 0x200a042c0750145 0x3ae43fe87ef0aa6) (w 0x1dc0388085030a 0x1d4000801b002e 0x239400d809280e3 0x1c447e88d31206)) (q (w 0x22aa038c001002e 0x5c15d82a51d42 0x1c41ec80010036 0x1d8c09f885a80e3) (w 0x3244b086ab05f2 0x18a423f805500ae 0x165c03f87e080af 0x1d625384b31a66)))))) (q (q (q (q (q (w 0xd6403a8e8b1b55 0x19202bc41700ae 0x3ec4b0808d05f2 0x245c3fe8b2f0192) (w 0x40fc801b00ae 0x391c03880170c52 0x36ac25381e680af 0x205c3ef881d1b42)) (q (w 0x400b81f90036 0x1c402b87df1772 0x1b7472786ec80af 0x1d8c14c8a5b03ae) (w 0x1aac1438db912ba 0x9ac64080fb0d42 0x23743f7880f030a 0x15c45688d911ae))) (q (q (w 0x400b81f90036 0x4087838080af 0xa945608e9a80cb 0x9ac000801703f2) (w 0x225c02b806500ae 0x15e0008057054a 0x2bc43508cb31065 0xd64314860b01f6)) (q (w 0x234c409801b11f2 0x5c0fc8057084e 0xaea02bc0710002 0x2ddc48d4065802e) (w 0x341c4b040758fee 0x32407d807f011a 0xec2b8804c80ef 0x127c5c78e9b1482)))) (q (q (q (w 0x1dc3fc8801059e 0x1d41ac841704d6 0x27bc6de404d8036 0x188425787571ae6) (w 0xcc401d84f10bd6 0xb3c24f801d1482 0xd6420b82a51152 0x4026810f0702)) (q (w 0x1f841528ec4803b 0x1c400e818502f6 0x402b8065017a 0xee09087fc803b) (w 0x19400e893116ee 0x205a00ec00100ae 0x5c408801b1d56 0xa94405404d8002))) (q (q (w 0x7402680718fbe 0x94001401d8002 0x1ae4357828302b6 0x3e407a81370d0a) (w 0x1d8c2f7862101de 0xcfc26e8c550362 0x3240c28ec90f1e 0x5c46888ad0fde)) (q (w 0x2001c49f059e 0x238440780031dce 0x23e2001c057003a 0x234c472801b1d56) (w 0xc0008017084e 0x1a844ae8a9e8007 0x247407d8c81003b 0x962588e750036))))) (q (q (q (q (w 0x264c3b1855f00c1 0x258435086ab046a 0x320416282cb07e2 0x13606486ed01f6) (w 0x8a02bc1b700cd 0x8e30c85f90bfa 0x2026c0bd0099 0xa9445040678702)) (q (w 0x255c03040758ff2 0x1bac3ab830305fa 0x3b2a030cdc11c12 0x1d5c14c80cd0db2) (w 0x370428d8dad00c2 0x9ac05e80751cea 0x94000806703a6 0x4012804d0002))) (q (q (w 0xc1c3801500ca 0x32fc0d08034804b 0x1bac18182fd1716 0x74c6e08e090a36) (w 0x39d4258803584d6 0x6141c0801500ea 0x2f40018387004a 0x246a012c00100ca)) (q (w 0x2574633829903a6 0x32044b086a105f2 0x400d826b01f6 0x11e2026c4a70192) (w 0x13bc20789a7124e 0x1aac11a876309d6 0xb1416583f112c2 0x1bb407d8c810586)))) (q (q (q (w 0x25405e804d0192 0xa9444e404d821e 0x840f440618fea 0x32fc5c587710da2) (w 0x6e474182670de2 0x74c030850117aa 0x1d44348de90c52 0x182c1c38381002a)) (q (w 0x134000806784d6 0x614033404d817a 0x405e8025009a 0x2bd2012c0650006) (w 0x2e146de8ecd047a 0x1bc44f789930eda 0xdea026c5010dd6 0x2ddc1c08e750962))) (q (q (w 0x39fc3e4806080cf 0x400a806716ee 0x9400182cf070e 0x39fc40a402580ca) (w 0x205c43e82271046 0x9c2033c0fb0036 0x19c40e40778ebe 0x19c038800080cf)) (q (w 0x5c40880030002 0x7447c4003804a 0x204c6cd80fb0036 0x5c001842711ca) (w 0x43c05a40038002 0x400184df0bee 0x2a7c5ee88d6803b 0x1bac379895d0d52))))))) (q (q (q (q (q (q (w 0x19406480fb0286 0x7416780010036 0x17dc152807a803b 0xd4452402589be) (w 0x129c67b884f1cea 0x49400384f709fa 0x7e470d80250fd2 0x2f426f80170bee)) (q (w 0x1e00080750702 0x197a01ac1b30fc1 0x11b42538067930e 0x2ec405f85970be2) (w 0x1de43a281430132 0x1be437e86ff13c6 0x39d43058e8b153e 0xd6400d82cf006a))) (q (q (w 0x5c15d82a50fde 0x7400380010702 0x3ab44b940358006 0x35ca038c5991326) (w 0x3b3442e863d097e 0x1a144c987b50e36 0x9ac684827f0dd6 0x164203fc61d0b32)) (q (w 0x1df406280cd05fa 0x375c03f80531a12 0x74c1ac82cf0c3a 0x25745608a9e80a7) (w 0x32142cb806680ff 0x41454f86fd0ef2 0x314c73284cf1052 0x1fc3758143017e)))) (q (q (q (w 0x14c73a860b0482 0x1d405e89f100c2 0xaec44b8359059e 0x400e8381002e) (w 0x7400380350006 0x400e803b0006 0x13f409280b4800f 0x8c2a6820105b6)) (q (w 0x426f85f71c36 0x37a200ec0070006 0x7dc4824035863a 0x14e31a801b006a) (w 0x74c0a180fb1401 0xb3c064805304d6 0x27c401a806080a7 0x19402983810c6a))) (q (q (w 0x1c1c380150002 0xd440a4007803a 0x205c75589f1101e 0x208415287df0036) (w 0x5c40882a500f6 0xc40e880b0002 0x8c48d4003800e 0x1d0441b40078036)) (q (w 0x235c1c0801d882e 0x5c0fc801b11f2 0x21f447140358002 0x14e62f8eab11a6) (w 0x2384033ccdd1081 0x7e400180530bee 0x14e01a8001002e 0x21a42a98c5f1ce9))))) (q (q (q (q (w 0xd402984270fde 0x40fc8003054a 0x36470d4035802e 0x22a475580538fd2) (w 0x6c01a8897113e 0x5c00081f90006 0x82402286ea806b 0x12c41358d4705de)) (q (w 0x1544828379017e 0x19342928e1b123a 0x1c1768c5f0a9a 0x244c47c891b0702) (w 0x7e4001801b117a 0x23da003c001002e 0x2fc052887d05ee 0x149470d83eb066e))) (q (q (w 0x6c1768c5f1926 0x24e2022c0010006 0x243a03ac5f710fa 0x9ac0e980fb1116) (w 0x11403a860b1bd2 0x40fc8035000e 0xbdc4da4045802e 0x21a462f80231cea)) (q (w 0xc1528007008a 0x1e0008035070e 0x845bf8a55015d 0x1a843b3878b05ea) (w 0x140401e8893070e 0x2dc01940218372 0x3b3457a80810bde 0x844f7899316fa)))) (q (q (q (w 0x12c4059804d0186 0x140445088930b32 0x21ec0f340218372 0x7e401088ab0c52) (w 0x5c00d889f1136 0x324c1f5889d0d7a 0xc45480350002 0x1c4548053000e)) (q (w 0xea003c0030002 0x245c00a80219d56 0x40fc801b000e 0x324c1f54007802e) (w 0x386c01284348047 0xc00080070b2a 0xa2c4e78a30800f 0x166430e8d770b9a))) (q (q (w 0xafc25f84bb06b2 0x963c587210f52 0x104c04f8d4d0c7d 0x187403887a9004a) (w 0xafc25f84bb06b2 0x6c00e88d6804b 0x3e452e401d8002 0x18ec5ad886305ae)) (q (w 0x138c0ee86db1ae6 0xce41584a904e2 0xe3c451849b0801 0x2a0c1c582030066) (w 0x255401687950eba 0x1c9c355868512ca 0x1cac39187210e52 0x1cc3a08a6d0246)))))) (q (q (q (q (q (w 0x3b24016c359082e 0xcfc74f8dd48067 0x236454380570672 0xd6019802d1d52) (w 0x38b43688ebb1ba9 0x70c768824f0d4e 0xd8c1d986b7124a 0x64417404586be)) (q (w 0x1140538c72809b 0x22b446c810f009a 0xb454382cd058e 0x7475480350066) (w 0x9c200ec065000e 0x2412016c6a30eb2 0x22f401680ab0046 0x20da016c01b1226))) (q (q (w 0x6c016803382fe 0xd63548076805b 0xb401a86ff1d11 0x4cc0584035817a) (w 0x10e436f86b10cee 0x84c3c882d703ba 0x1bf437f89e312ca 0x305c74484610df2)) (q (w 0x138c13580fb1d52 0xb40a384a909ca 0x1c032803502fe 0x3a201ac0010006) (w 0x92c2938acd079a 0x11143d487570ef2 0x1bf42f684430be2 0x3a245298beb0df2)))) (q (q (q (w 0xd413580fb03a6 0x1c032801d005a 0x241a01ac0010006 0x11660e854d13e2) (w 0xd4022887d1255 0x19400e802d017a 0x760008003000e 0xeda016c01b0f95)) (q (w 0xd6481860b073e 0x3a22022c02d1d7e 0x23e438d87c314ce 0xb401a80450036) (w 0x1c00b801d11ca 0x337441e401d8002 0xd600d8917005b 0x6c48b802d11b9))) (q (q (w 0x16400b88ef0002 0x1f8200ec01d11fa 0x3b9c3f7402d9592 0x136135837c808b) (w 0x1fbc3f0801b0fee 0x400b801d0576 0x225c0268ac880a7 0xaec1c08053054a)) (q (w 0x14e0008017003a 0xe044f8802300c1 0x1c00e805300af 0x401d80010006) (w 0x1024252401d803a 0x60c27981750f9a 0xd6401288ab09ee 0x227c450889701f6))))) (q (q (q (q (w 0x6c00b84491132 0x426f8007028e 0x9605e8003003a 0x400b81491131) (w 0x6c003826100a7 0x5f43ec40718002 0x9040c18c3f106e 0x24146418071123a)) (q (w 0x235c44f820d032e 0xc003801b1226 0x14c07d8025094e 0x7aa038c001003a) (w 0x238c0c1886b1696 0x299c36887c30e36 0x74c7448eab0dfa 0x94253805300e2))) (q (q (w 0x43c00e8003000e 0x13dc4f587e8804b 0x17c423684a70892 0x1bfc3bc87451762) (w 0xb40828a9f0dfa 0x1141c084df06b2 0x400b80250576 0x1f62012c003003a)) (q (w 0x6e407884fd03b2 0x227c48281970ad6 0x2442029c0230036 0x112420384a70e36) (w 0x299c44e87c3032e 0x1940298e8913e2 0x740128023000e 0x1a00ec0010006)))) (q (q (q (w 0x94001800100ae 0x8448b4003803a 0x23bc00088dd0036 0xc02c80170006) (w 0x54c2918a568007 0x20da003c4b112aa 0xcac350401d80d2 0x1546918aa70196)) (q (w 0x1714000801b1226 0x19425880bd0006 0x3b6a010c0651d56 0x6c032802102fe) (w 0x2c44e40218002 0x225c44f80fb044e 0x400d802102e2 0x8603280030b8a))) (q (q (w 0x6c47c8037113d 0x19475580030002 0xc2e2801c8047 0x1940108023061e) (w 0x19475580010036 0xc2e28001008e 0xaf4031401d821e 0x278c08488368043)) (q (w 0x19448986a30d42 0x2a9a012c0010036 0x8418780250066 0x227c48e8d3700aa) (w 0x7400180010036 0x860328eab00ca 0x940cb803f00dd 0x23e413583c9102e))))))))) (q (q (q (q (q (q (q (w 0x43c44f891d00aa 0xc3c0398387003a 0x6c03280210046 0x11c0328eab0002) (w 0x43c00080030b8a 0x860bb880a803b 0xaec000804d0701 0x40168017003a)) (q (w 0x330444b4023803a 0x39d43dc802c804b 0x5c00e80010576 0x17140118171004a) (w 0x5b2000c0010006 0x102c36e40038862 0x5e75e8b2b0f26 0x106c00ec0011575))) (q (q (w 0x441fd40238002 0x4015401197be 0x450e8934804b 0x39412c402b9152) (w 0xde01187e88067 0x225a01fc0230559 0x1bd445240478312 0xe5c307896f008e)) (q (w 0x11e00088270896 0xfc02382291135 0x6142434037806e 0x24dc2178919103e) (w 0x237c0398009004a 0x402f803111fe 0x24bc20b804e8013 0xc447f805f11be)))) (q (q (q (w 0xdc01187ff0012 0x24da012c0010056 0x1ffc004802500d6 0x287401b802b0046) (w 0x24ba004c001006e 0xb9c4ea40258082 0xc447f80250002 0x17c46f88f1114e)) (q (w 0x2401187ff126a 0x2c43f402b8002 0x2401581f90036 0x115201bc0231002) (w 0x153416f88730c0a 0xac470803f868a 0x7e401b80670002 0x17dc01188010012))) (q (q (w 0x26015801b1236 0x3a4201bca1d0fd1 0x11e00085df051a 0x13600080231251) (w 0x2600480470055 0x4453829f0ffd 0x175c12783428057 0x23b4591829a808f)) (q (w 0x38c0c58010809f 0x1312008c001033a 0xc044e784c1097a 0x23b41c6886308d6) (w 0x14e0828955017a 0x15c42508bd9008d 0xa5c0e68920808f 0xc0437040558536))))) (q (q (q (q (w 0xecc36e805505f6 0x12640094055817a 0x11c02a4013888a 0x414101805306aa) (w 0x9442b98b96808f 0x1b5c02a878103de 0x4c0238413081a 0x4e4b280bd020a)) (q (w 0x274a019c0010065 0xca440f40478002 0x29843c740538002 0x2dc4369875f0822) (w 0x2f408f88db004e 0x40e9818500e6 0x10643738254804f 0x7ac27880170416))) (q (q (w 0x1b443b181310eb6 0x1a9c35589ef1326 0x61403980bd0d42 0x9c08e401783a6) (w 0x127c0c28073002e 0x1a641ab8c28802f 0x17cc1058bb10a4e 0x27bc36882990eb6)) (q (w 0x1a9c18082fb12ba 0x3c3528b630d42 0x142400b883f01e6 0x61403989230012) (w 0x237c0e9802b00a6 0x6fa00bc00100be 0xa429c86d50d92 0x2a24512876306ba)))) (q (q (q (w 0x5c20b8a4514fa 0x1cc05e850903a6 0xac0c2805f11be 0x40298009093e) (w 0x18bc2688668802f 0x185407385ad00ba 0x240a381fa804f 0x20fa014c8f100a6)) (q (w 0x29143b186ab001e 0xa449b8027125e 0x61424f80171232 0x17c46f80730012) (w 0x447880530056 0x2441ae804a802f 0x31c0df86c70cd6 0x1b4435481150182))) (q (q (w 0x3cc33686fd0dfe 0xf6c41f87db02ea 0x74c03980bd01aa 0x220449740278002) (w 0x18744538b9b004e 0xba013c8df03a6 0xed41fe88a704ca 0x20240e281411c26)) (q (w 0x9c49b8613099a 0xac00485090a42 0x23fc029844b00be 0x9e00088f1002e) (w 0x115c22882791605 0x246430a8377187e 0x112c00b88ff004e 0xab200bc00111e2)))))) (q (q (q (q (q (w 0x2464153893704ea 0x5c22f88df1d56 0x402f802b021e 0xac00b8025004f) (w 0x96000805f11be 0x179c24685af1cc9 0x22c131843d013a 0x62c0cb83d102d2)) (q (w 0x70429e8e41114e 0x5c75589190a0a 0x314c02f88df0056 0x4071802511fe) (w 0xbe15380168053 0xbe412981cb0ded 0xfec3ed8441065e 0x18446e1801119be))) (q (q (w 0x24bc453802f126e 0x9447f8c530052 0x3aac48c80fb01c6 0x17c46f802b002e) (w 0x384400740118002 0x20fa007c3050986 0x34344ae89230026 0x1aac39387910ec6)) (q (w 0x47435186a10d4e 0x9c4978eab00e6 0x3ec008881f0012 0xac02f801711be) (w 0x207c1eb8001005e 0x1b92008c02b0022 0x109446d8de70b62 0x37200bc1850f1e)))) (q (q (q (w 0x450e87e90002 0x512012c2bb0022 0x9e1788ed707fa 0x441b288270021) (w 0xc1402840298002 0x22940e985991052 0x2430e8a1d021a 0x42017c0010022)) (q (w 0xe72025c02f0152 0xb5401340518002 0x62450e81611156 0x9e00080110066) (w 0x142019ca1d113d 0x9401780270096 0x42012c0110052 0x2264013c001143a))) (q (q (w 0xd643a94025804a 0x2431a803e8053 0x34f2004c0010022 0x1401b402f92ba) (w 0x160008011008a 0x1401481050059 0x1600880250702 0x2c1e38eab0065)) (q (w 0x14008801b0b8a 0x225a005c001004a 0x147558009004e 0x6c019800b004a) (w 0x6aa002c0010022 0xca004c07900fa 0x2872005c0010036 0x414840118002))))) (q (q (q (q (w 0x9e00080e2804b 0x392014c00101ad 0x41d740338002 0xfe0008096806f) (w 0x342025c0010779 0x437d40538002 0x15e0008df280ab 0xca202cc00105a5)) (q (w 0x4179405d8002 0x18e000818a80bf 0xc7a032c001053d 0x408940678002) (w 0x600080de80d3 0x1ae42080311051 0x1fba037ceaf11e1 0x4448c40719dd2))) (q (q (w 0xcc0d54075913e 0x15447f40338052 0x229c03287ff00ef 0x1543f44079800a) (w 0x4403c8005003a 0x1e4008889b00f2 0xb442d18bfe80f3 0x127c34882a3011e)) (q (w 0x25bc4058c7312da 0x3ec05e861d0962 0x1ee002889d1142 0x22a203ec2a700f1) (w 0x1fe03e88a500ae 0x399408d84230755 0x39c435086cb008e 0xd4c0a38027138e)))) (q (q (q (w 0x1ec0038c1719e6 0x153c07d8ea903a6 0x227c28088930c3a 0x743f4889d0036) (w 0x3aac44b4007800a 0x227c00e87e9000e 0x6c03c807f114a 0x31c19a400780fa)) (q (w 0x3ec289828707e2 0x1f2023c757030a 0x1e003807b8022 0xb2030c00500c1) (w 0x18444f81d3027a 0x18603e801b000e 0x1e4030887d113d 0x1ec03e801b000e))) (q (q (w 0x1c7178078800f 0x2434008889c800f 0x340034061800a 0x1ee00e892e80f3) (w 0x1f6225803f0d1d 0xc402bc057114d 0x1fe00384df1122 0x13cc35084a713cd)) (q (w 0x31f405f8e53022a 0x112c0798a8b08ae 0x1cc040c005000e 0x1c1ed817511be) (w 0x13403f8079107e 0x1cc040882880f3 0x4403f804d078e 0x20a203fc0790d6a))))))) (q (q (q (q (q (q (w 0x13402e807f0042 0x8615d80790022 0x8449780111149 0x365a03cc2a70043) (w 0x19dc0dd81e9067a 0x1fe37086df0e2e 0x1963fc80651141 0x4012821f038d)) (q (w 0x5a401b86070003 0x9601380631862 0x14013800102d1 0xde3dc80208003) (w 0x9600281970049 0x2061c3801d0105 0x20403881950059 0xe040e9802100c2))) (q (q (w 0x389c03f402d80f2 0xc0c17e85f51a4a 0xa6c14c81b50aea 0x299c3a28d9717d2) (w 0x1df43bd86cb0ece 0x2a4c5c3802f066e 0x178430e8cf30b2e 0x165428081d301f6)) (q (w 0x17f402b889f1382 0x153c333817106de 0x117c0308387086e 0xb405e801b0042) (w 0x15e002800700f2 0x9440b800f106d 0x6c0038eab113e 0x8402b83c700e6)))) (q (q (q (w 0x20f2007c02d00f2 0x2272007c00f006e 0x86002890f0062 0x1df4533866d00d5) (w 0x1d43f48b7303a6 0x10c008801b003a 0x860038021001e 0xcdc3dd814b0a51)) (q (w 0x2a2c73d8943034a 0x129c0bb830501e6 0xfc347881f107e 0x15ac30e844b00ba) (w 0x1d40078615021e 0x12841f384c4804b 0x1dac5f980590f16 0x2714588856713de))) (q (q (w 0x2dcc1a4839905fa 0x166444181d315aa 0x229c00d8075005b 0x2f430e84df1142) (w 0x3c00380610ad6 0x1c26f802c8063 0xb6007856b0c3a 0x440158923004a)) (q (w 0x8405e80610062 0x158400040258576 0x92000c027032e 0x22ba018c83f0f72) (w 0xde012800f02ee 0x3492000c0630001 0xbf43b58bf30112 0x14041a483991622))))) (q (q (q (q (w 0x16640e98ad51106 0x1a403283810ad6 0x8430e80bd004a 0x15e0028031001e) (w 0x2274450802d113d 0xc400d8021017a 0x7544824059800a 0x3e0028025001e)) (q (w 0x2f440c802d102d 0x1c02c800f0002 0x1e01080310036 0xdc41c802d106d) (w 0x8405e800f000e 0x1e01880570036 0x110c3a284a708d9 0x861a9892c801f))) (q (q (w 0x3adc3218b5b0d2d 0x1334309807c804b 0xc62238b0a805b 0x1c401801d126d) (w 0x114660803a806f 0x107201dc0370056 0x22aa022c59705f2 0x15e003893702e2)) (q (w 0x97a02cc00500a9 0x1f6c0c9826315fa 0x9e03180271812 0x860e580211231) (w 0x25545f58129133e 0x29e441f80270d42 0x12c49a40279982 0x343a02ec8a70097)))) (q (q (q (w 0x1d9a030c0050a8a 0x18448c8c6f0252 0x18d41048577036a 0x107a030c005121a) (w 0x17c402483e517f2 0x1d7c4cf846709d2 0x1be437f87690e8a 0x248c25980610856)) (q (w 0x1f6c131803b01f6 0x20fc002890d0e76 0x19e438b805d093e 0x2e0408c80c10bb2) (w 0x61407d8c091bce 0x33044538027103e 0x2542013c03b00ae 0x12cc1fb81290042))) (q (q (w 0x9c350883f12aa 0x330401d8059017a 0x23fa010c01500ae 0x8602b80210742) (w 0x84013c3c711bd 0x126036822e8043 0x33044e38dc31921 0xbc0228d6680bb)) (q (w 0x2fc01c86a112ba 0x24643ed81d300ba 0x229c07d82dd033a 0xaec6608407107e) (w 0x3402b803b002a 0x24da006c0270042 0xdc02a8e730036 0x140038903070e)))))) (q (q (q (q (q (w 0xbe459b4015801a 0x1a841fb8ca10396 0x25342d6811d06a6 0x20fc48c817f0966) (w 0x8622f830b00de 0x1cc0108eab0015 0x3aac44f400b870e 0x2e00580588043)) (q (w 0x134005805111fd 0x1ff2005c015001a 0xd4497401580f6 0x2c47e801500aa) (w 0x13a005c005001a 0x325433285ff05f2 0x564ae85ad0c22 0x1c4558011126d))) (q (q (w 0x440378918804f 0x1a82017c3870042 0x161c7718dc3002a 0x20fc2f2881f01d6) (w 0xc07d800106c2 0x16b41c188a70462 0xaec017801b0c22 0x9c039810f005a)) (q (w 0xe026800b001a 0x1400d860b04dd 0xc499892f0017 0xe003800d070e) (w 0x24da006c00500ed 0x5600388a70096 0x1e441f480b91b31 0x1d0c0f181e10ed2)))) (q (q (q (w 0x111c6bf8a530e7e 0x2e0408c805304e6 0xc2b5811d1bce 0x26c1b3402781f6) (w 0x4a43b1895103a2 0x1a84355895507ee 0x12cc00c826d004e 0x66001856b02fe)) (q (w 0x243449180bd107e 0x30e2013c0050056 0x127c2598c8f0bda 0x2de40f28ba2805b) (w 0x1d7433c8b670f22 0x46400b80c10eb2 0x127c08e8de71702 0x5e2b5818504da))) (q (q (w 0x1a844b2895d0049 0x127c01680170d46 0x24342b580fb004e 0x2f400688ff1246) (w 0x1c00a802b0006 0x10447f4015800a 0xc00a802b001a 0xfc02d801e801b)) (q (w 0x1334309844b00ce 0x10ac0188a5c802b 0x4bc5fe81b50a6a 0x1a9c4ae86d111f6) (w 0xf412980390d42 0x2fc01987db01ea 0x101c164819d107e 0x207c463890d1246))))) (q (q (q (q (w 0x24dc00a88f10002 0xac087800d114e 0x1400380030b8a 0x1c9c3c88012803f) (w 0x1a8c35086a712ba 0x1c75580731dc6 0x10c49184df107e 0x7c46f8001103e)) (q (w 0x229c49b801511e2 0xc2e2810f001a 0x2a000c0070056 0x22ac44c8059015a) (w 0x13400080030b8a 0x360008011000e 0x17c45480191051 0x227445088931016))) (q (q (w 0x1400680030b8a 0x74c5f580468027 0x25944ae8ed8802b 0x127c00b86a30d42) (w 0x129c71088a90ad6 0x3ec7548013002a 0x74c01187e90042 0x228444e88931156)) (q (w 0xc44d801b113e 0x1c002800d0002 0x2d5402487cc8027 0x227c00680030b8a) (w 0x1dea00ac0010036 0x2ecc2798455001e 0x227c44e8af706a6 0x3ec12082db0036)))) (q (q (w 0x2fc00a8009001a 0xa43f4840702ea 0x400e800b0592 0xc2e280131156) (w 0x31d2002c007000a 0x141a08e65109e 0x90400582c90066 0xc2e288ab0026)) (w 0x400880070002 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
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
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h27 h28 h32 h44 h52 h58 h59 h64 h79 h92 h106 h108 h110 h122 h128 h188
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743080 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3938,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1068 85),(R u101 Z1998 101),(R u121 Z2940 121)⟩,⟨⟨Z247,Z4041,Z247,Z247⟩,(R (R Z1312 u28 28) u58 58),(R u37 Z2285 37),Z3335⟩,⟨⟨(R u27 Z529 27),Z4139,(R u27 Z529 27),(R u27 Z529 27)⟩,(R u27 Z1570 27),(R u57 Z2490 57),Z3579⟩,⟨Z786,Z1814,Z2792,Z3820⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3959,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1109 85),Z2042,(R u57 Z3112 57)⟩,⟨⟨Z379,(R Z4073 u32 32),Z379,Z379⟩,(R u92 Z1433 92),Z2349,Z3432⟩,⟨⟨(R u92 Z594 92),Z4155,(R u92 Z594 92),(R u92 Z594 92)⟩,(R u92 Z1649 92),Z2594,Z3652⟩,⟨(R u21 (R u1 Z836 1) 21),Z1863,Z2815,Z3854⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3979 u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1166 85),Z2060,(R Z3183 u58 58)⟩,⟨⟨Z460,Z4092,Z460,Z460⟩,(R u85 Z1493 85),Z2400,Z3465⟩,⟨(R (R Z668 u69 69) u79 79),(R u106 Z1749 106),Z2676,Z3719⟩,⟨Z927,(R u101 Z1898 101),Z2856,Z3885⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4004,(R u20 Z149 20),(R u20 Z149 20)⟩,Z1224,Z2181,(R Z3259 u128 128)⟩,⟨⟨(R u106 Z503 106),Z4112,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1536,Z2437,Z3525⟩,⟨(R Z719 u110 110),Z1784,(R u101 (R u85 Z2736 85) 101),Z3763⟩,⟨(R u20 Z992 20),(R Z1957 u110 110),(R Z2906 u128 128),(R Z3919 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3944,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1076,Z2011,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z288,Z4045,Z288,Z288⟩,Z1319,(R u101 Z2313 101),Z3347⟩,⟨⟨Z542,Z4143,Z542,Z542⟩,(R Z1577 u32 32),Z2541,Z3610⟩,⟨Z795,Z1819,Z2796,Z3825⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3966 u32 32) u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1128,Z2046,(R u121 Z3132 121)⟩,⟨⟨Z404,(R Z4077 u32 32),Z404,Z404⟩,(R u92 (R (R Z1442 u84 84) u91 91) 92),Z2383,Z3437⟩,⟨⟨Z619,Z4159,Z619,Z619⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2618 u52 52) u59 59),Z3658⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1868 u108 108),Z2830,Z3873⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3987 u32 32),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1171 85),(R u57 Z2083 57),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨⟨Z471,(R Z4098 u60 60),Z471,Z471⟩,Z1510,Z2411,Z3495⟩,⟨Z674,Z1754,Z2684,Z3735⟩,⟨(R Z933 u84 84),(R u37 Z1906 37),Z2869,Z3899⟩⟩,⟨⟨⟨Z156,Z4010,Z156,Z156⟩,Z1235,(R (R Z2194 u44 44) u59 59),Z3263⟩,⟨⟨Z512,Z4126,Z512,Z512⟩,Z1540,(R Z2457 u44 44),Z3551⟩,⟨(R Z723 u110 110),Z1791,Z2753,Z3776⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),(R u37 Z1961 37),(R Z2911 u128 128),(R Z3925 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3951,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1081 21),Z2022,(R u121 Z3036 121)⟩,⟨⟨Z305,Z4049,Z305,Z305⟩,(R Z1339 u122 122),(R u101 Z2322 101),Z3388⟩,⟨⟨Z566,Z4147,Z566,Z566⟩,(R (R Z1605 u79 79) u91 91),(R (R Z2565 u52 52) u58 58),Z3632⟩,⟨Z816,(R Z1841 u52 52),Z2802,Z3829⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3971 u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1132 21),Z2051,(R u121 Z3144 121)⟩,⟨⟨Z429,Z4083,Z429,Z429⟩,(R u21 Z1452 21),Z2388,Z3447⟩,⟨⟨Z634,Z4163,Z634,Z634⟩,(R u101 (R u65 Z1698 65) 101),Z2641,Z3665⟩,⟨Z883,(R u37 Z1885 37),Z2839,Z3877⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3993,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u20 Z1195 20),(R u121 Z2102 121),Z3231⟩,⟨⟨(R Z484 u42 42),Z4104,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1520,Z2420,Z3512⟩,⟨Z688,Z1761,(R Z2696 u84 84),Z3746⟩,⟨(R u27 (R u20 Z944 20) 27),(R u37 Z1911 37),(R Z2882 u52 52),Z3905⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4014,(R u20 Z160 20),(R u20 Z160 20)⟩,(R u57 (R u27 Z1248 27) 57),Z2215,Z3321⟩,⟨⟨Z517,(R Z4130 u60 60),Z517,Z517⟩,Z1544,(R (R Z2461 u44 44) u64 64),Z3568⟩,⟨Z749,Z1799,Z2767,Z3783⟩,⟨(R u21 Z1050 21),Z1983,(R u57 Z2926 57),Z3930⟩⟩⟩,⟨⟨⟨⟨Z35,Z3955,Z35,Z35⟩,(R u85 Z1104 85),Z2029,(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨⟨Z332,(R Z4069 u32 32),Z332,Z332⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2339,Z3403⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4151 u60 60),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u92 Z1638 92),(R Z2588 u122 122),Z3644⟩,⟨Z821,Z1847,Z2811,Z3833⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3975 u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1144 21),Z2055,Z3178⟩,⟨⟨(R u65 Z441 65),Z4087,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1478 85),Z2392,Z3458⟩,⟨⟨Z650,Z4167,Z650,Z650⟩,Z1724,Z2645,Z3680⟩,⟨(R u20 Z898 20),(R u101 Z1892 101),Z2849,Z3881⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4000,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1217,(R (R (R u106 Z2167 106) u108 108) u122 122),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u106 Z498 106),Z4108,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1529,(R Z2432 u79 79),Z3519⟩,⟨Z695,Z1773,(R u37 (R u21 Z2710 21) 37),Z3759⟩,⟨(R u27 Z956 27),(R u101 Z1935 101),Z2886,Z3911⟩⟩,⟨⟨⟨Z174,Z4036,Z174,Z174⟩,Z1288,(R Z2220 u108 108),Z3327⟩,⟨⟨Z521,Z4134,Z521,Z521⟩,Z1553,(R (R Z2485 u110 110) u128 128),Z3574⟩,⟨Z779,Z1809,Z2776,Z3789⟩,⟨(R u85 Z1062 85),(R u101 Z1988 101),(R u121 Z2935 121),Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3939,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1069 85),(R u101 Z1999 101),(R u121 Z2941 121)⟩,⟨⟨(R Z270 u5 5),Z4042,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1313 u58 58),(R u37 Z2291 37),Z3337⟩,⟨⟨Z530,Z4140,Z530,Z530⟩,(R u27 Z1571 27),Z2511,Z3598⟩,⟨Z788,Z1815,Z2793,Z3821⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3960,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1110 85),Z2043,(R u57 Z3117 57)⟩,⟨⟨Z400,(R Z4074 u32 32),Z400,Z400⟩,(R u92 Z1436 92),(R Z2351 u42 42),Z3433⟩,⟨⟨(R u92 Z597 92),(R Z4156 u60 60),(R u92 Z597 92),(R u92 Z597 92)⟩,(R Z1656 u128 128),Z2613,Z3653⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1865 u108 108),Z2823,Z3861⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3980 u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1167 85),Z2064,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z462,Z4095,Z462,Z462⟩,Z1500,Z2401,Z3467⟩,⟨(R Z669 u69 69),Z1750,Z2678,Z3721⟩,⟨Z929,(R u101 Z1901 101),Z2858,Z3886⟩⟩,⟨⟨⟨(R u20 Z151 20),Z4007,(R u20 Z151 20),(R u20 Z151 20)⟩,Z1228,Z2188,(R Z3260 u128 128)⟩,⟨⟨(R u106 Z504 106),Z4113,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1537,Z2439,Z3545⟩,⟨(R Z720 u110 110),Z1785,(R u101 (R u85 Z2742 85) 101),Z3764⟩,⟨(R u20 Z995 20),Z1958,(R Z2907 u128 128),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3946 u32 32),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1077 21),Z2016,(R u121 Z3026 121)⟩,⟨⟨(R Z296 u69 69),Z4046,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u92 Z1325 92),(R u101 Z2316 101),Z3351⟩,⟨⟨Z547,Z4144,Z547,Z547⟩,Z1583,Z2551,Z3611⟩,⟨(R Z801 u32 32),Z1822,Z2797,Z3826⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3967 u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1129,Z2048,(R u121 Z3137 121)⟩,⟨⟨Z405,(R Z4078 u32 32),Z405,Z405⟩,(R u92 (R (R Z1444 u84 84) u91 91) 92),Z2385,Z3439⟩,⟨⟨Z621,Z4160,Z621,Z621⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2619 u52 52) u59 59),Z3660⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1869 u108 108),Z2832,Z3874⟩⟩,⟨⟨⟨Z113,(R Z3988 u32 32),Z113,Z113⟩,Z1180,(R u121 (R u106 Z2093 106) 121),(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z473,Z4099,Z473,Z473⟩,Z1517,Z2413,Z3508⟩,⟨Z681,(R u106 Z1755 106),Z2685,Z3739⟩,⟨Z936,(R u37 Z1907 37),Z2875,Z3901⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z4011 u60 60),(R u20 Z157 20),(R u20 Z157 20)⟩,(R u57 (R u27 Z1239 27) 57),(R (R Z2195 u44 44) u59 59),Z3317⟩,⟨⟨Z513,Z4127,Z513,Z513⟩,Z1541,(R (R Z2458 u44 44) u64 64),Z3563⟩,⟨Z736,Z1796,Z2764,Z3778⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),(R u37 Z1970 37),(R u57 Z2923 57),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3952,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1083 21),Z2023,(R u121 Z3037 121)⟩,⟨⟨Z308,(R Z4065 u32 32),Z308,Z308⟩,(R u27 Z1358 27),(R Z2325 u110 110),Z3395⟩,⟨⟨Z567,Z4148,Z567,Z567⟩,(R u92 Z1633 92),(R (R Z2567 u52 52) u58 58),Z3635⟩,⟨Z817,(R (R Z1842 u44 44) u52 52),Z2803,Z3830⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3972 u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1133 21),Z2052,Z3155⟩,⟨⟨(R u65 Z434 65),Z4084,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1456 21),Z2389,Z3452⟩,⟨⟨(R Z642 u5 5),Z4164,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u101 (R u65 Z1703 65) 101),Z2642,Z3666⟩,⟨(R u20 Z894 20),(R u37 (R Z1888 u5 5) 37),Z2840,Z3878⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3994,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u20 Z1201 20),(R u121 Z2106 121),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u106 Z489 106),Z4105,(R u106 Z489 106),(R u106 Z489 106)⟩,(R Z1521 u32 32),Z2425,Z3514⟩,⟨Z689,Z1765,(R Z2697 u84 84),Z3752⟩,⟨(R u27 (R u20 Z945 20) 27),(R u37 Z1913 37),(R Z2883 u64 64),Z3906⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4015,(R u20 Z161 20),(R u20 Z161 20)⟩,(R u57 (R u27 Z1251 27) 57),(R Z2217 u108 108),Z3322⟩,⟨⟨(R u27 Z518 27),Z4131,(R u27 Z518 27),(R u27 Z518 27)⟩,Z1545,(R (R (R Z2482 u108 108) u110 110) u128 128),Z3569⟩,⟨Z750,Z1800,Z2768,Z3784⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1985 101),(R u57 Z2927 57),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3956,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1106 85),Z2030,Z3105⟩,⟨⟨Z333,(R Z4070 u32 32),Z333,Z333⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2343,Z3408⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4152,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u92 Z1643 92),(R Z2589 u122 122),Z3645⟩,⟨Z822,Z1850,Z2812,Z3835⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3976 u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1145 21),Z2056,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4088,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1481 85),Z2394,Z3460⟩,⟨Z654,Z1728,Z2646,Z3691⟩,⟨(R u20 Z899 20),(R u101 Z1894 101),Z2850,Z3882⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4001,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1218,(R (R (R u106 Z2168 106) u110 110) u122 122),(R Z3237 u59 59)⟩,⟨⟨(R u106 Z500 106),Z4109,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1530,(R Z2433 u79 79),Z3521⟩,⟨Z697,Z1774,(R u37 (R u21 Z2716 21) 37),Z3760⟩,⟨Z981,(R u101 Z1937 101),Z2889,(R Z3915 u60 60)⟩⟩,⟨⟨⟨Z176,Z4037,Z176,Z176⟩,Z1305,(R Z2221 u108 108),Z3328⟩,⟨⟨(R u27 Z522 27),Z4136,(R u27 Z522 27),(R u27 Z522 27)⟩,(R u27 Z1565 27),(R (R Z2486 u108 108) u128 128),Z3575⟩,⟨Z781,Z1810,Z2778,Z3791⟩,⟨(R u85 Z1064 85),(R u101 Z1995 101),(R u121 Z2936 121),Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3940 u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1073 85),(R u101 Z2000 101),(R u121 Z2942 121)⟩,⟨⟨Z284,Z4043,Z284,Z284⟩,(R (R Z1314 u28 28) u58 58),(R u37 Z2296 37),Z3339⟩,⟨⟨(R u27 Z531 27),Z4141,(R u27 Z531 27),(R u27 Z531 27)⟩,(R u27 Z1572 27),(R u121 Z2516 121),Z3602⟩,⟨Z790,Z1817,Z2794,Z3823⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3962 u79 79),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1111 85),Z2044,(R u57 Z3118 57)⟩,⟨⟨Z402,(R Z4075 u32 32),Z402,Z402⟩,(R u92 Z1439 92),(R Z2354 u42 42),Z3434⟩,⟨⟨(R u92 Z603 92),(R Z4157 u60 60),(R u92 Z603 92),(R u92 Z603 92)⟩,Z1659,(R (R Z2615 u52 52) u59 59),Z3654⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1866 u108 108),Z2824,Z3866⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3983,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1168 85),(R u57 Z2076 57),(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨⟨Z465,Z4096,Z465,Z465⟩,Z1506,Z2406,Z3470⟩,⟨(R (R Z670 u69 69) u79 79),(R u106 Z1752 106),Z2679,Z3722⟩,⟨(R Z930 u84 84),(R u101 (R Z1904 u69 69) 101),Z2859,Z3895⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4008,(R u20 Z153 20),(R u20 Z153 20)⟩,(R Z1229 u84 84),(R (R Z2191 u44 44) u59 59),(R Z3261 u128 128)⟩,⟨⟨(R u106 Z505 106),Z4124,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1538,Z2444,Z3546⟩,⟨(R Z721 u110 110),Z1787,(R u101 (R u85 Z2745 85) 101),Z3773⟩,⟨(R u20 Z1001 20),(R u37 Z1959 37),(R Z2909 u128 128),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3947,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1078 21),Z2017,(R u121 Z3027 121)⟩,⟨⟨(R Z298 u69 69),(R Z4047 u60 60),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u92 Z1326 92),(R u101 Z2317 101),Z3380⟩,⟨⟨(R (R Z559 u79 79) u91 91),(R Z4145 u60 60),(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,Z1588,(R (R Z2562 u52 52) u58 58),Z3613⟩,⟨Z814,(R (R Z1839 u44 44) u52 52),Z2798,Z3827⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3968 u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1130 21),Z2049,(R u121 Z3138 121)⟩,⟨⟨Z406,Z4079,Z406,Z406⟩,(R u92 (R (R Z1445 u84 84) u91 91) 92),Z2386,Z3445⟩,⟨⟨Z622,Z4161,Z622,Z622⟩,(R u37 (R u1 Z1678 1) 37),Z2626,Z3661⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1870 u108 108),Z2837,Z3875⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3991,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1182,(R u121 (R u106 Z2096 106) 121),(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨⟨Z476,Z4101,Z476,Z476⟩,Z1518,Z2414,Z3509⟩,⟨Z684,(R u106 Z1756 106),Z2687,Z3742⟩,⟨(R u27 (R u20 Z941 20) 27),(R u37 Z1908 37),(R (R Z2880 u52 52) u64 64),(R Z3903 u32 32)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4012 u60 60),(R u20 Z158 20),(R u20 Z158 20)⟩,(R u57 Z1242 57),(R Z2196 u59 59),Z3318⟩,⟨⟨(R u27 Z515 27),Z4128,(R u27 Z515 27),(R u27 Z515 27)⟩,Z1542,(R Z2459 u64 64),Z3564⟩,⟨Z740,Z1797,Z2765,Z3780⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),(R u37 Z1971 37),(R u57 Z2924 57),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3953,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1085 21),Z2025,(R u121 Z3039 121)⟩,⟨⟨Z318,(R Z4066 u32 32),Z318,Z318⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2332,Z3397⟩,⟨⟨(R Z586 u28 28),Z4149,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1635,Z2579,Z3639⟩,⟨Z818,(R (R Z1843 u44 44) u52 52),Z2804,Z3831⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3973 u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1140 21),Z2053,Z3158⟩,⟨⟨(R u65 Z437 65),Z4085,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1467 21),Z2390,Z3454⟩,⟨⟨(R Z643 u5 5),(R Z4165 u60 60),(R Z643 u5 5),(R Z643 u5 5)⟩,(R u101 (R u65 Z1704 65) 101),Z2643,Z3668⟩,⟨(R u20 Z896 20),(R u101 Z1889 101),Z2841,Z3879⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3997,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1206 u32 32),(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u106 Z492 106),Z4106,(R u106 Z492 106),(R u106 Z492 106)⟩,(R Z1524 u32 32),(R Z2430 u79 79),Z3515⟩,⟨Z690,Z1770,(R Z2699 u84 84),Z3756⟩,⟨(R u20 Z946 20),(R u101 Z1932 101),(R (R Z2884 u52 52) u64 64),Z3908⟩⟩,⟨⟨⟨Z163,Z4016,Z163,Z163⟩,(R u57 Z1254 57),(R Z2218 u108 108),Z3323⟩,⟨⟨Z519,Z4132,Z519,Z519⟩,Z1546,(R (R Z2483 u108 108) u110 110),Z3570⟩,⟨Z777,Z1801,Z2770,Z3786⟩,⟨(R u85 Z1060 85),(R u101 Z1986 101),(R u57 Z2928 57),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3957,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1107 85),Z2031,(R u57 Z3106 57)⟩,⟨⟨Z345,(R Z4071 u32 32),Z345,Z345⟩,(R (R u27 Z1367 27) u59 59),Z2344,Z3412⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4153,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u92 Z1644 92),(R Z2591 u122 122),Z3649⟩,⟨Z823,Z1854,Z2813,Z3840⟩⟩,⟨⟨⟨Z88,(R Z3977 u79 79),Z88,Z88⟩,(R u85 Z1156 85),Z2057,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4089,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1487 85),Z2395,Z3462⟩,⟨(R (R Z665 u69 69) u79 79),(R Z1734 u42 42),Z2674,Z3716⟩,⟨Z903,(R u101 Z1895 101),Z2852,Z3883⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4002,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1222,(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3251⟩,⟨⟨(R u106 Z501 106),Z4110,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1532,(R Z2434 u79 79),Z3522⟩,⟨Z698,Z1775,(R u37 (R u21 Z2719 21) 37),Z3761⟩,⟨(R (R Z983 u84 84) u91 91),(R u101 Z1938 101),Z2892,Z3916⟩⟩,⟨⟨⟨Z180,Z4038,Z180,Z180⟩,(R (R Z1310 u28 28) u58 58),Z2222,Z3331⟩,⟨⟨Z525,Z4137,Z525,Z525⟩,(R u27 Z1566 27),(R (R (R Z2487 u108 108) u110 110) u128 128),Z3577⟩,⟨Z782,Z1811,Z2790,Z3792⟩,⟨(R u85 Z1065 85),(R u101 Z1996 101),(R u121 Z2937 121),Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3942,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2009,(R u121 Z2944 121)⟩,⟨⟨Z287,Z4044,Z287,Z287⟩,(R u92 Z1317 92),Z2299,Z3341⟩,⟨⟨(R u27 Z532 27),Z4142,(R u27 Z532 27),(R u27 Z532 27)⟩,Z1573,Z2537,Z3608⟩,⟨Z792,Z1818,Z2795,Z3824⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3964 u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1112 85),Z2045,(R u57 Z3124 57)⟩,⟨⟨Z403,(R (R Z4076 u32 32) u60 60),Z403,Z403⟩,(R u92 (R (R Z1441 u84 84) u91 91) 92),Z2382,Z3436⟩,⟨⟨Z618,Z4158,Z618,Z618⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2616 u52 52) u59 59),Z3656⟩,⟨(R u21 (R u1 Z849 1) 21),Z1867,Z2829,Z3868⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3984,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1170 85),(R u57 Z2080 57),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z470,(R Z4097 u60 60),Z470,Z470⟩,Z1507,Z2409,Z3488⟩,⟨Z671,(R u106 Z1753 106),Z2681,Z3724⟩,⟨(R Z932 u84 84),Z1905,Z2863,(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4009,(R u20 Z155 20),(R u20 Z155 20)⟩,(R Z1231 u84 84),(R (R Z2193 u44 44) u59 59),(R Z3262 u128 128)⟩,⟨⟨Z506,Z4125,Z506,Z506⟩,Z1539,(R (R Z2456 u44 44) u64 64),Z3550⟩,⟨(R Z722 u110 110),Z1788,(R u101 (R u85 Z2746 85) 101),Z3775⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),(R u37 Z1960 37),(R Z2910 u128 128),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3949,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1080 21),Z2019,(R u121 Z3028 121)⟩,⟨⟨Z300,Z4048,Z300,Z300⟩,(R u92 Z1328 92),(R u101 Z2320 101),Z3384⟩,⟨⟨Z565,Z4146,Z565,Z565⟩,(R (R Z1600 u79 79) u91 91),(R (R Z2563 u52 52) u58 58),Z3620⟩,⟨Z815,(R Z1840 u44 44),Z2799,Z3828⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3969 u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1131 21),Z2050,(R u121 Z3143 121)⟩,⟨⟨(R u1 Z408 1),Z4080,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1449 21),Z2387,Z3446⟩,⟨⟨Z631,(R Z4162 u60 60),Z631,Z631⟩,(R u101 (R u65 Z1692 65) 101),Z2630,Z3663⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1876 37),Z2838,Z3876⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3992,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u20 Z1189 20),(R u121 (R u106 Z2100 106) 121),Z3211⟩,⟨⟨(R Z481 u42 42),Z4102,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1519,Z2416,Z3510⟩,⟨Z687,(R u106 Z1758 106),Z2690,Z3745⟩,⟨(R u20 Z943 20),(R u37 Z1910 37),(R (R Z2881 u52 52) u64 64),Z3904⟩⟩,⟨⟨⟨Z159,Z4013,Z159,Z159⟩,(R u57 Z1245 57),Z2214,Z3319⟩,⟨⟨Z516,Z4129,Z516,Z516⟩,Z1543,(R (R Z2460 u44 44) u64 64),Z3566⟩,⟨Z747,Z1798,Z2766,Z3782⟩,⟨(R u21 Z1044 21),(R u37 Z1974 37),(R u57 Z2925 57),Z3928⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3954,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1103 85),Z2028,(R u92 Z3087 92)⟩,⟨⟨(R Z323 u5 5),(R Z4067 u32 32),(R Z323 u5 5),(R Z323 u5 5)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2333,Z3401⟩,⟨⟨(R Z587 u44 44),Z4150,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u92 Z1637 92),Z2583,Z3641⟩,⟨Z819,(R (R Z1844 u44 44) u52 52),Z2806,Z3832⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3974 u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1142 21),Z2054,Z3167⟩,⟨⟨(R u65 Z440 65),Z4086,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1475 85),Z2391,Z3456⟩,⟨⟨(R Z644 u5 5),(R Z4166 u60 60),(R Z644 u5 5),(R Z644 u5 5)⟩,Z1712,Z2644,Z3670⟩,⟨(R u20 Z897 20),(R u101 Z1891 101),Z2842,Z3880⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3998,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1216,(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u106 Z495 106),Z4107,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1527,(R Z2431 u79 79),Z3517⟩,⟨Z694,Z1771,Z2700,Z3758⟩,⟨(R u27 Z954 27),(R u101 Z1934 101),(R (R Z2885 u52 52) u64 64),Z3910⟩⟩,⟨⟨⟨Z172,(R Z4035 u32 32),Z172,Z172⟩,(R Z1282 u91 91),(R Z2219 u108 108),Z3325⟩,⟨⟨(R u27 Z520 27),Z4133,(R u27 Z520 27),(R u27 Z520 27)⟩,Z1547,(R (R (R Z2484 u108 108) u110 110) u128 128),Z3572⟩,⟨Z778,Z1808,Z2771,Z3787⟩,⟨(R u85 Z1061 85),(R u101 Z1987 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3958 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1108 85),Z2034,(R u57 Z3111 57)⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R Z4072 u32 32),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u92 Z1432 92),Z2345,Z3417⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4154,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1646,(R Z2592 u122 122),Z3651⟩,⟨(R Z824 u79 79),Z1856,Z2814,Z3841⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3978 u60 60) u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1159 85),Z2058,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z459,Z4090,Z459,Z459⟩,(R u85 Z1490 85),Z2399,Z3463⟩,⟨(R (R Z666 u69 69) u79 79),(R Z1737 u42 42),Z2675,Z3718⟩,⟨Z908,(R u101 Z1896 101),Z2855,Z3884⟩⟩,⟨⟨⟨Z141,Z4003,Z141,Z141⟩,Z1223,Z2170,(R Z3258 u128 128)⟩,⟨⟨Z502,(R Z4111 u60 60),Z502,Z502⟩,Z1533,Z2435,Z3524⟩,⟨Z709,Z1782,(R u37 (R u21 Z2720 21) 37),Z3762⟩,⟨(R u20 Z990 20),(R u101 Z1941 101),Z2898,Z3918⟩⟩,⟨⟨⟨Z182,Z4040,Z182,Z182⟩,(R (R Z1311 u28 28) u58 58),(R u37 Z2278 37),Z3333⟩,⟨⟨(R u27 Z528 27),(R Z4138 u60 60),(R u27 Z528 27),(R u27 Z528 27)⟩,Z1569,Z2488,Z3578⟩,⟨Z784,Z1813,Z2791,Z3816⟩,⟨(R u85 Z1066 85),(R u101 Z1997 101),(R u121 Z2939 121),(R Z3937 u60 60)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
