import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2720876 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123157382692916) (lf 57349) (lf 57349)) (lf 12550824083) (lf 16711950551) (lf 141304224555201)) (node (node (lf 6493974569610265067656) (lf 138553498501216) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 68723839311925) (lf 130307497435301) (lf 3350935)) (node (lf 123708011454609) (lf 6778626117) (lf 1957999) (lf 3408241)) (node (lf 90673421238059478307602444) (lf 7449731143) (lf 16577781975) (lf 138548935098396))) (node (node (node (lf 2483200005) (lf 12214689846) (lf 2483200005) (lf 2483200005)) (lf 170427993702438) (lf 53332555816989) (lf 3416479)) (node (node (lf 15944596496389) (lf 17046683755) (lf 15944596496389) (lf 15944596496389)) (lf 139100905971885) (lf 9076870068535266394310) (lf 3490121)) (node (lf 125905692598437) (lf 98531217821735768159698950) (lf 140203907735727) (lf 3506557)) (node (lf 3154436111) (lf 7583965263) (lf 17114816699) (lf 1376291))) (node (node (node (lf 11208302727) (lf 139650862661696) (lf 11208302727) (lf 11208302727)) (lf 16711606441) (lf 16980353229) (lf 3244315)) (node (lf 18790686740) (lf 69823216672815) (lf 1117024664621465828) (lf 3539287)) (node (lf 127005338443943) (lf 647245) (lf 1657386792661942320) (lf 10200793112)) (node (lf 62126769446959) (lf 1080978823360118928) (lf 210015244730478) (lf 15435874339))) (node (node (node (lf 9887652997286160605188) (lf 17047249022) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 1531963) (lf 23623114832) (lf 3178801)) (node (lf 103914386137229) (lf 175926223028284) (lf 68726792233005) (lf 3506533)) (node (lf 876591) (lf 7315529805) (lf 1666398938913718322) (lf 138548666662936)) (node (lf 106114751733905) (lf 1810581) (lf 9408965512754617893054) (lf 1597608)))) (node (node (node (node (lf 1204357) (lf 15772057652) (lf 1204357) (lf 1204357)) (lf 33538661720085) (lf 136354475983000) (lf 141303419248833)) (node (node (lf 7674638256168252833928) (lf 15435915366) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 68723570810925) (lf 1062975421309026468) (lf 3473729)) (node (lf 417827) (lf 13758931077) (lf 69826572574799) (lf 3506545)) (node (lf 12684992677) (lf 14027448519) (lf 2105593) (lf 1376286))) (node (node (node (lf 13221568645) (lf 138550679928886) (lf 13221568645) (lf 13221568645)) (lf 12282388631) (lf 68725987057693) (lf 3547567)) (node (node (lf 10182836931262867980292) (lf 139654083887216) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1564735) (lf 9076870068535266164902) (lf 3244363)) (node (lf 125906229436549) (lf 127008023044231) (lf 131407143362735) (lf 3441023)) (node (lf 11879702695) (lf 62128917192781) (lf 68726792364093) (lf 12214255651))) (node (node (node (lf 13355835527) (lf 15033983072) (lf 13355835527) (lf 13355835527)) (lf 16711688373) (lf 9298167940976811278492) (lf 3522847)) (node (lf 1319065) (lf 140200686117051) (lf 1941739) (lf 3342685)) (node (lf 127005875364007) (lf 1679555) (lf 9445818464107210014928) (lf 98966247473176)) (node (lf 11216124826914795126800) (lf 6107619411) (lf 1720444884832075838) (lf 16107044899))) (node (node (node (lf 112711552868493) (lf 14362173526) (lf 112711552868493) (lf 112711552868493)) (lf 12685107379) (lf 9445746397716005126304) (lf 3391797)) (node (lf 8117414157133615939724) (lf 12953575601) (lf 132507057823949) (lf 3424615)) (node (lf 1925293) (lf 14027432133) (lf 2056419) (lf 10940022812)) (node (lf 8855301943827497320616) (lf 1761367) (lf 141304359002305) (lf 15436415078)))) (node (node (node (node (lf 1335431) (lf 139650057355316) (lf 1335431) (lf 1335431)) (lf 1387141674136010772) (lf 6241869851) (lf 3195139)) (node (node (lf 12013707411) (lf 138553901154406) (lf 12013707411) (lf 12013707411)) (lf 139101174472891) (lf 1612349146651181126) (lf 3227973)) (node (lf 1466531) (lf 1630279) (lf 69826438094895) (lf 3449251)) (node (lf 15906218125) (lf 14966972615) (lf 8389615707) (lf 14362001438))) (node (node (node (lf 7231862348606289805445) (lf 117660629778496) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 9076653868811560468630) (lf 16980353243) (lf 3227925)) (node (lf 12147990677) (lf 35738356211759) (lf 128108608659625) (lf 3391821)) (node (lf 1368103) (lf 4765294601) (lf 1974385) (lf 11275468816)) (node (lf 12819226791) (lf 132506252353743) (lf 1711436585126035516) (lf 1335363))) (node (node (node (lf 7305658333200028598407) (lf 1597547) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12953395353) (lf 140202699612375) (lf 3309863)) (node (lf 119859250946194) (lf 140200551866551) (lf 1941613) (lf 3440993)) (node (lf 11879653543) (lf 1794255) (lf 9445818464106941382832) (lf 13087473688)) (node (lf 132504104607919) (lf 1728659) (lf 140204578824415) (lf 16912449571))) (node (node (node (lf 9961593105863934074886) (lf 138552827412566) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 16845856923) (lf 8634112179769926238370) (lf 3522869)) (node (lf 157232243359758) (lf 565315) (lf 132507057627309) (lf 3178861)) (node (lf 1532067) (lf 15906480325) (lf 1859763) (lf 105563585773596)) (node (lf 3557187603) (lf 22951944262) (lf 141304358904033) (lf 2031784)))) (node (node (node (node (lf 873787397950718084) (lf 117659958689846) (lf 873787397950718084) (lf 873787397950718084)) (lf 846776247694688404) (lf 16846119067) (lf 3293443)) (node (node (lf 7748434236364146507923) (lf 2031723) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 139101174472885) (lf 131407277777095) (lf 3375433)) (node (lf 55528894275589) (lf 5839052807) (lf 140203907735783) (lf 3391869)) (node (lf 4228259887) (lf 14966972559) (lf 17114833147) (lf 16107044894))) (node (node (node (lf 4764803079) (lf 15772155968) (lf 4764803079) (lf 4764803079)) (lf 12953510057) (lf 16980386013) (lf 3424537)) (node (lf 118209782145159) (lf 69823350956079) (lf 136905372803301) (lf 3408215)) (node (lf 10846928735012479320070) (lf 1477224662940811272) (lf 62129722499121) (lf 15771762704)) (node (lf 16040583343) (lf 132505178579089) (lf 1153060609606779068) (lf 15033172003))) (node (node (node (lf 1677795333) (lf 2031811) (lf 1677795333) (lf 1677795333)) (lf 864791196094234776) (lf 1144036915530088654) (lf 3260715)) (node (lf 51131384569883) (lf 1581121) (lf 68727060930637) (lf 3539297)) (node (lf 15637749897) (lf 1053962173398220994) (lf 1007667) (lf 10201423896)) (node (lf 132503030833321) (lf 1810643) (lf 9445881521099734106302) (lf 12080971828))) (node (node (node (lf 113811198697607) (lf 15033262176) (lf 113811198697607) (lf 113811198697607)) (lf 68723839311931) (lf 1603340847750594596) (lf 3473719)) (node (lf 88521223381137) (lf 1630403) (lf 139104127393965) (lf 3285391)) (node (lf 3288703013) (lf 8707854109071898083468) (lf 16712130791) (lf 126454307012636)) (node (lf 12550840499) (lf 9076798001593970114710) (lf 141304224751841) (lf 105565196386356))))) (node (node (node (node (node (lf 155655) (lf 125356405981236) (lf 155655) (lf 155655)) (lf 6863008549520194945170) (lf 2040033) (lf 141303956250849)) (node (node (lf 7674638247921714299016) (lf 139653010145376) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35738221912093) (lf 1062977070778040516) (lf 3375425)) (node (lf 1008911880453030032) (lf 6778560517) (lf 69826572574823) (lf 3441009)) (node (lf 11879686309) (lf 5302181903) (lf 16577781943) (lf 139648446742556))) (node (node (node (lf 4630683653) (lf 15772074038) (lf 4630683653) (lf 4630683653)) (lf 170428463505446) (lf 68725718605853) (lf 3449251)) (node (node (lf 29139004497941) (lf 17047576702) (lf 29139004497941) (lf 29139004497941)) (lf 139100905971869) (lf 9076870068535266394278) (lf 3539273)) (node (lf 125906229469349) (lf 127008023109831) (lf 132507191861423) (lf 3539325)) (node (lf 7449468967) (lf 62128917192783) (lf 16846119099) (lf 1376419))) (node (node (node (lf 13355786375) (lf 14362001475) (lf 13355786375) (lf 13355786375)) (lf 16711606425) (lf 14832738461) (lf 3277083)) (node (lf 153933305774088) (lf 69823216672799) (lf 893035) (lf 3178845)) (node (lf 100616656707719) (lf 745551) (lf 1657386792527724592) (lf 10200834072)) (node (lf 62126769446957) (lf 1080987069898670224) (lf 1720444884832075838) (lf 15436374118))) (node (node (node (lf 86321394720901) (lf 123159664394326) (lf 86321394720901) (lf 86321394720901)) (lf 4228358203) (lf 193520556802128) (lf 3211569)) (node (lf 6936696433977169445004) (lf 175926223028272) (lf 110016382146554406048989228) (lf 3539301)) (node (lf 10994736881380318609442) (lf 6241755205) (lf 2056439) (lf 139648178307096)) (node (lf 132504104607913) (lf 1613973) (lf 141304359002361) (lf 14362673238)))) (node (node (node (node (lf 1335429) (lf 131953475846196) (lf 1335429) (lf 1335429)) (lf 1387141674136125476) (lf 1794139) (lf 9482770506746634698944)) (node (node (lf 1204243) (lf 15772467302) (lf 1204243) (lf 1204243)) (lf 68723570810909) (lf 1062977070777794724) (lf 3506497)) (node (lf 811043) (lf 125907840311429) (lf 69826572574767) (lf 3539313)) (node (lf 11611185293) (lf 14966989007) (lf 2040041) (lf 12080021534))) (node (node (node (lf 11074117765) (lf 139650191573046) (lf 11074117765) (lf 11074117765)) (lf 12819292327) (lf 12839366271999406604316) (lf 3383707)) (node (node (lf 10537312403) (lf 16913465468) (lf 10537312403) (lf 10537312403)) (lf 35738356244535) (lf 9076870067985174806694) (lf 3260747)) (node (lf 6641602578041397330052) (lf 963883583311200390) (lf 140203773255855) (lf 3506559)) (node (lf 12819243183) (lf 7584096337) (lf 1711436586065690716) (lf 12215148598))) (node (node (node (lf 11208417415) (lf 15302418532) (lf 11208417415) (lf 11208417415)) (lf 12148088985) (lf 140202833862875) (lf 3309861)) (node (lf 1269787) (lf 106115691372719) (lf 1958123) (lf 3318163)) (node (lf 127005875298439) (lf 1794253) (lf 9445818464107210014896) (lf 100065759117336)) (node (lf 97318524493969) (lf 5839151123) (lf 141304358985951) (lf 16107462768))) (node (node (node (lf 112711552966797) (lf 15772336214) (lf 112711552966797) (lf 112711552966797)) (lf 12685107355) (lf 1859683) (lf 3424565)) (node (lf 8117414155484147122316) (lf 12953575585) (lf 132507057823917) (lf 3457383)) (node (lf 1433763) (lf 14832771277) (lf 2056403) (lf 11275567132)) (node (lf 1466419) (lf 188022327492678) (lf 141304358969585) (lf 1376363)))) (node (node (node (node (lf 1597575) (lf 105565330604086) (lf 1597575) (lf 1597575)) (lf 12148170901) (lf 14967087323) (lf 3227907)) (node (node (lf 14161191059) (lf 139653412798566) (lf 14161191059) (lf 14161191059)) (lf 103916399665309) (lf 1612349146651181094) (lf 3293509)) (node (lf 1859747) (lf 5839118407) (lf 110620845065368920025317422) (lf 3187075)) (node (lf 8707709976289488437388) (lf 16040714439) (lf 8389615675) (lf 15033171998))) (node (node (node (lf 1105927) (lf 123158187999296) (lf 1105927) (lf 1105927)) (lf 12282405033) (lf 14832853149) (lf 3277077)) (node (lf 12147925125) (lf 35738356211743) (lf 136905372803303) (lf 3457357)) (node (lf 30239724199943) (lf 5436399625) (lf 62129856946257) (lf 100065222246416)) (node (lf 11745419407) (lf 123709085573265) (lf 139105067180221) (lf 1597603))) (node (node (node (lf 1122313) (lf 16107044931) (lf 1122313) (lf 1122313)) (lf 16711688361) (lf 140202699579599) (lf 3162411)) (node (lf 1286173) (lf 140200551833775) (lf 68727060930661) (lf 3473761)) (node (lf 15637749927) (lf 1925327) (lf 9445818463007429755056) (lf 117657945423896)) (node (lf 132503030849681) (lf 14698602707) (lf 140204578824383) (lf 16912769148))) (node (node (node (lf 96216999387271) (lf 139652339056726) (lf 96216999387271) (lf 96216999387271)) (lf 1548349) (lf 1876069) (lf 3359031)) (node (lf 157234323775514) (lf 581699) (lf 139104127590605) (lf 3342701)) (node (lf 1925307) (lf 13758931085) (lf 1728691) (lf 13087506460)) (node (lf 3959873587) (lf 14967038151) (lf 141304358904001) (lf 16912810108)))) (node (node (node (node (lf 1409359877) (lf 123157516910646) (lf 1409359877) (lf 1409359877)) (lf 1499191) (lf 9224371956933029675162) (lf 3318163)) (node (node (lf 1220629) (lf 2031851) (lf 1220629) (lf 1220629)) (lf 106115557073053) (lf 128108608413863) (lf 3408201)) (node (lf 10773348923200854310916) (lf 6912794631) (lf 132507192058063) (lf 3416479)) (node (lf 3288719375) (lf 16040714383) (lf 16980599003) (lf 2031646))) (node (node (node (lf 4765048839) (lf 131954281152576) (lf 4765048839) (lf 4765048839)) (lf 12953510041) (lf 15101304989) (lf 3473689)) (node (lf 1253401) (lf 69823350956063) (lf 132506789388457) (lf 3424599)) (node (lf 10847144907794593103878) (lf 180324605132808) (lf 1657386792662171728) (lf 16644177936)) (node (lf 16040452239) (lf 132506252353681) (lf 1139548160517701820) (lf 15033720928))) (node (node (node (lf 1677860873) (lf 16912449603) (lf 1677860873) (lf 1677860873)) (lf 1116998272919437464) (lf 1843297) (lf 3309867)) (node (lf 51129237020685) (lf 35738356260913) (lf 68727060930605) (lf 3375461)) (node (lf 8560081976655523119240) (lf 1679437) (lf 811091) (lf 15771828248)) (node (lf 106114751766673) (lf 1728709) (lf 9445881521099733975230) (lf 12215189558))) (node (node (node (lf 113261375774854) (lf 15772418144) (lf 113261375774854) (lf 113261375774854)) (lf 68723570860085) (lf 1603336999258325028) (lf 3506487)) (node (lf 106113677893777) (lf 1728707) (lf 8855504637150434525356) (lf 3309935)) (node (lf 4094042157) (lf 1695823) (lf 17114783975) (lf 10469859356)) (node (lf 12148170899) (lf 1843415) (lf 141304224751809) (lf 12080144436))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126455917625396) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1482805) (lf 1843353) (lf 141303956250817)) (node (node (lf 7674638256168252850316) (lf 16644866148) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 68723839311917) (lf 1062977070778040484) (lf 3408193)) (node (lf 303139) (lf 11953940561512599404548) (lf 62129856897103) (lf 3457393)) (node (lf 12685025453) (lf 7449731087) (lf 16577650871) (lf 286750))) (node (node (node (lf 4630814725) (lf 131953610063926) (lf 4630814725) (lf 4630814725)) (lf 1396149973036711974) (lf 68725987057741) (lf 3482023)) (node (node (lf 29138736029701) (lf 16644964464) (lf 29138736029701) (lf 29138736029701)) (lf 139100905906333) (lf 8781695141208057757862) (lf 3162443)) (node (lf 125905424130181) (lf 118211393151111) (lf 140203773452495) (lf 3359103)) (node (lf 7449600047) (lf 6510223437) (lf 9372081034554964132026) (lf 12080021539))) (node (node (node (lf 10134610055) (lf 14362894422) (lf 10134610055) (lf 10134610055)) (lf 12953493673) (lf 16980353181) (lf 3359007)) (node (lf 18790686728) (lf 96114251527134608856825886) (lf 909419) (lf 3277149)) (node (lf 127005875314855) (lf 12175328519692063703106) (lf 132507192107185) (lf 10939990040)) (node (lf 62126769446929) (lf 1080987069898653840) (lf 210015244730430) (lf 1335403))) (node (node (node (lf 95118293082253) (lf 125358687682646) (lf 95118293082253) (lf 95118293082253)) (lf 4094124059) (lf 15101321425) (lf 3326257)) (node (lf 8117288054694580748428) (lf 175926223011888) (lf 110016824868412175078228012) (lf 3359079)) (node (lf 1433773) (lf 7315628109) (lf 2023651) (lf 10469228572)) (node (lf 132503030800529) (lf 14832672917) (lf 141304359002353) (lf 15033761888)))) (node (node (node (node (lf 1597573) (lf 16644472884) (lf 1597573) (lf 1597573)) (lf 1387141674136125460) (lf 6241869907) (lf 9482770504547611443392)) (node (node (lf 1812111379) (lf 131956831289446) (lf 1812111379) (lf 1812111379)) (lf 68723570745373) (lf 1892455) (lf 3522881)) (node (lf 1351843) (lf 15369543813) (lf 69826438291535) (lf 3391859)) (node (lf 15906218149) (lf 16040730831) (lf 2056315) (lf 12885426206))) (node (node (node (lf 13221601413) (lf 12885450816) (lf 13221601413) (lf 13221601413)) (lf 12282290327) (lf 12839492372788972978204) (lf 3293453)) (node (node (lf 12147925139) (lf 17047683198) (lf 12147925139) (lf 12147925139)) (lf 35738356244511) (lf 132506789404901) (lf 3293515)) (node (lf 8412490009117514285188) (lf 1035941177349128326) (lf 8855513644349823500462) (lf 3539327)) (node (lf 11879702671) (lf 6510223377) (lf 1711436586065690684) (lf 12885426211))) (node (node (node (lf 13355901063) (lf 15435874371) (lf 13355901063) (lf 13355901063)) (lf 16711590057) (lf 140202833862871) (lf 3211559)) (node (lf 50029859676187) (lf 140200686117047) (lf 1925347) (lf 3375457)) (node (lf 6715398561535624495238) (lf 1925325) (lf 8892402629997261095088) (lf 105563317338136)) (node (lf 132503030849705) (lf 1761491) (lf 141304358887647) (lf 2031651))) (node (node (node (lf 918828891648401540) (lf 131955757547606) (lf 918828891648401540) (lf 918828891648401540)) (lf 16845889723) (lf 6913040483) (lf 3473717)) (node (lf 8117414157133615890572) (lf 9445602264933595480224) (lf 139104396091597) (lf 3506535)) (node (lf 1532079) (lf 15906513101) (lf 2056371) (lf 98966515908636)) (node (lf 3691421747) (lf 22951944274) (lf 141304358969569) (lf 1925288)))) (node (node (node (node (lf 1335443) (lf 12214362166) (lf 1335443) (lf 1335443)) (lf 12685058213) (lf 14832853147) (lf 3252619)) (node (node (lf 10403111059) (lf 16107044971) (lf 10403111059) (lf 10403111059)) (lf 139100906021045) (lf 1612345298024710182) (lf 3342661)) (node (lf 1351717) (lf 6912860231) (lf 110621361578709332567638062) (lf 3219847)) (node (lf 1433647) (lf 13893165199) (lf 8523833435) (lf 15435874334))) (node (node (node (lf 1006706695) (lf 126456722931776) (lf 1006706695) (lf 1006706695)) (lf 12282405017) (lf 139103053766813) (lf 3375385)) (node (lf 100615582834823) (lf 69823350956087) (lf 132506789404841) (lf 3359055)) (node (lf 56628540203047) (lf 5436383241) (lf 62129856946225) (lf 105562780467216)) (node (lf 16040452263) (lf 132506252353741) (lf 1153060609606910172) (lf 14362001443))) (node (node (node (lf 13745036271623) (lf 16107724912) (lf 13745036271623) (lf 13745036271623)) (lf 16711688345) (lf 1008928926708973774) (lf 3195179)) (node (lf 15944730714125) (lf 864796144299327662) (lf 62129722662989) (lf 3490145)) (node (lf 11879653541) (lf 1794243) (lf 1007715) (lf 123155503644696)) (node (lf 106114751766697) (lf 14430134419) (lf 140203773386943) (lf 17046683683))) (node (node (node (lf 113809185431687) (lf 125359358771296) (lf 113809185431687) (lf 113809185431687)) (lf 35738222026805) (lf 59930162274341) (lf 3408183)) (node (lf 157234323775502) (lf 680003) (lf 139104127590573) (lf 3211631)) (node (lf 1053944579064430754) (lf 15906611405) (lf 1126035161941164210) (lf 117658213859356)) (node (lf 3691405331) (lf 14967038103) (lf 141304358772929) (lf 17047027838)))) (node (node (node (node (lf 2483101701) (lf 125356540198966) (lf 2483101701) (lf 2483101701)) (lf 1396149973036711974) (lf 1810525) (lf 3326211)) (node (node (lf 15944596496403) (lf 16912449643) (lf 15944596496403) (lf 15944596496403)) (lf 139101174472877) (lf 127008828350631) (lf 3424585)) (node (lf 10773348927598900822020) (lf 56630687948871) (lf 132507192058031) (lf 3441021)) (node (lf 7449485359) (lf 1712209) (lf 16980598971) (lf 16912449566))) (node (node (node (lf 9597689991) (lf 16644571200) (lf 9597689991) (lf 9597689991)) (lf 16711688375) (lf 123709890863261) (lf 3490073)) (node (lf 153933305774088) (lf 69823216705591) (lf 136904835899561) (lf 3473751)) (node (lf 100617059377319) (lf 180325276237832) (lf 1657386792662171696) (lf 139647641436176)) (node (lf 8781505959783715618958) (lf 1080987069898670284) (lf 1153060608667254972) (lf 15301640227))) (node (node (node (lf 92918464454791) (lf 16913031292) (lf 92918464454791) (lf 92918464454791)) (lf 1116992775226982552) (lf 193520556802128) (lf 3326251)) (node (lf 51131384569877) (lf 1441187619047702576) (lf 68726792429645) (lf 3391845)) (node (lf 385069) (lf 5436448837) (lf 811059) (lf 131951596797976)) (node (lf 132504104607917) (lf 14161584277) (lf 9445881521099197104318) (lf 12886278208))) (node (node (node (lf 1187857) (lf 131956428636256) (lf 1187857) (lf 1187857)) (lf 35738221977645) (lf 1603340847750348836) (lf 3522871)) (node (lf 123705863938193) (lf 1859779) (lf 9298240007368015970476) (lf 3342703)) (node (lf 7315267629) (lf 5436465223) (lf 17114783959) (lf 131951865233436)) (node (lf 12550856883) (lf 2040023) (lf 141304224686305) (lf 13087703092))))) (node (node (node (node (node (lf 1106053) (lf 12080472116) (lf 1106053) (lf 1106053)) (lf 33538661834789) (lf 2039961) (lf 141303956119745)) (node (node (lf 7674638256168252850312) (lf 139653278580836) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 68723839311901) (lf 1044961022799544484) (lf 3440961)) (node (lf 319523) (lf 15369609413) (lf 62129856897071) (lf 3482023)) (node (lf 15906250925) (lf 12322920481182758518798) (lf 2040055) (lf 1335326))) (node (node (node (lf 11074084997) (lf 16644489270) (lf 11074084997) (lf 11074084997)) (lf 12282388647) (lf 53332555702301) (lf 3514795)) (node (node (lf 29139004465157) (lf 138554572243056) (lf 29139004465157) (lf 29139004465157)) (lf 7084401006900703232156) (lf 9076843046387410583718) (lf 3195211)) (node (lf 125906229502117) (lf 127007486173319) (lf 140203773452463) (lf 3383707)) (node (lf 7449468943) (lf 7583965261) (lf 2072701) (lf 12080930868))) (node (node (node (lf 11208351879) (lf 15033172035) (lf 11208351879) (lf 11208351879)) (lf 12953493657) (lf 139103053652125) (lf 3490079)) (node (lf 153933305774088) (lf 106115691405495) (lf 1007723) (lf 3293533)) (node (lf 127004935774343) (lf 1695949) (lf 141303419363561) (lf 11275534360)) (node (lf 11215908654132681342992) (lf 1728595) (lf 210015244632126) (lf 1925283))) (node (node (node (lf 112710479126669) (lf 126458199326806) (lf 112710479126669) (lf 112710479126669)) (lf 12819341499) (lf 15101321377) (lf 3375413)) (node (lf 8117414157133615939732) (lf 12953575613) (lf 139104396091621) (lf 3408231)) (node (lf 1532077) (lf 100344827939109294114897932) (lf 2023603) (lf 10469269532)) (node (lf 132504104607889) (lf 120960373522580) (lf 141304359002337) (lf 15302197348)))) (node (node (node (node (lf 1204359) (lf 138550545711156) (lf 1204359) (lf 1204359)) (lf 1387137825643986964) (lf 8255152219) (lf 9482761497348356702400)) (node (node (lf 10134659219) (lf 16644882534) (lf 10134659219) (lf 10134659219)) (lf 106115557187741) (lf 61029808136231) (lf 3547567)) (node (lf 1368227) (lf 1026932878448541828) (lf 69826438291503) (lf 3252619)) (node (lf 15906349229) (lf 14027448463) (lf 8523849851) (lf 548894))) (node (node (node (lf 13221798021) (lf 13087801408) (lf 13221798021) (lf 13221798021)) (lf 105015642841239) (lf 15101305051) (lf 3326223)) (node (node (lf 10537312389) (lf 139654889193596) (lf 10537312389) (lf 10537312389)) (lf 69823350956091) (lf 136904835916005) (lf 3342667)) (node (lf 8412526040113556504708) (lf 5436399685) (lf 9372026984762365821102) (lf 10939924496)) (node (lf 16040468655) (lf 7583965201) (lf 1711436586065559612) (lf 12886237248))) (node (node (node (lf 13356032135) (lf 15436636262) (lf 13356032135) (lf 13356032135)) (lf 16711590041) (lf 140202833862863) (lf 3227943)) (node (lf 10404369013426366930962) (lf 140200686117039) (lf 2056427) (lf 3408225)) (node (lf 11342766245) (lf 1695939) (lf 9445818464107209818288) (lf 10201096216)) (node (lf 106114751783057) (lf 1794259) (lf 141304358756543) (lf 2031779))) (node (node (node (lf 1171471) (lf 16644751446) (lf 1171471) (lf 1171471)) (lf 12550824091) (lf 15504023779) (lf 3506485)) (node (lf 1288063580369010702) (lf 1597507) (lf 139104396091565) (lf 3539303)) (node (lf 1925295) (lf 14027432077) (lf 1859795) (lf 100066027552796)) (node (lf 3959857203) (lf 188022327492678) (lf 141304358969537) (lf 16107503728)))) (node (node (node (node (lf 1597587) (lf 13087719478) (lf 1597587) (lf 1597587)) (lf 12148056213) (lf 14967070875) (lf 3260675)) (node (node (lf 12013756563) (lf 16108052592) (lf 12013756563) (lf 12013756563)) (lf 139100906021021) (lf 13208364209366475784230) (lf 3293511)) (node (lf 55528894341157) (lf 6912925767) (lf 110621361574202983892762670) (lf 3375485)) (node (lf 3288719399) (lf 16040845519) (lf 8523833403) (lf 876574))) (node (node (node (lf 2617319431) (lf 12885778496) (lf 2617319431) (lf 2617319431)) (lf 16711606453) (lf 15101305037) (lf 3408153)) (node (lf 118209782145171) (lf 35738356146207) (lf 136904835915945) (lf 3359063)) (node (lf 56628540137479) (lf 180325276237892) (lf 62129856716849) (lf 13087408144)) (node (lf 12819226767) (lf 123709085556881) (lf 1153060609606910140) (lf 14362632278))) (node (node (node (lf 1677795335) (lf 2031683) (lf 1677795335) (lf 1677795335)) (lf 16711491737) (lf 1144037465621479630) (lf 3244331)) (node (lf 51129237069845) (lf 1144019871287689390) (lf 62129722662957) (lf 3514795)) (node (lf 15637749925) (lf 1925339) (lf 1007699) (lf 126454038577176)) (node (lf 97318390276241) (lf 14698569875) (lf 9445881521099734106334) (lf 17046986878))) (node (node (node (lf 113811198713999) (lf 126458870415456) (lf 113811198713999) (lf 113811198713999)) (lf 35738222026781) (lf 1603340847750594628) (lf 3424567)) (node (lf 1288063580369010702) (lf 1614019) (lf 130307497500845) (lf 3244399)) (node (lf 1417261) (lf 15906480269) (lf 17114800375) (lf 123155772080156)) (node (lf 12282405043) (lf 122609976533143) (lf 141304224751857) (lf 100067638165556)))) (node (node (node (node (lf 4630585349) (lf 126456051843126) (lf 4630585349) (lf 4630585349)) (lf 170428463505458) (lf 68725987057755) (lf 3350935)) (node (node (lf 29138736029715) (lf 16913358972) (lf 29138736029715) (lf 29138736029715)) (lf 139101174472861) (lf 131407143297191) (lf 3457353)) (node (lf 99517413531813) (lf 56630687883271) (lf 140203907735759) (lf 3473789)) (node (lf 4228243495) (lf 6510223439) (lf 17114816731) (lf 17046683678))) (node (node (node (lf 10134560903) (lf 138551351017536) (lf 10134560903) (lf 10134560903)) (lf 12282306713) (lf 139103322218653) (lf 3522841)) (node (lf 153933305774088) (lf 34638307647519) (lf 136905372803241) (lf 3490135)) (node (lf 96218610196615) (lf 180325276221448) (lf 13577312605488510795824) (lf 85772107743256)) (node (lf 1450033) (lf 1008921229322190992) (lf 2089087) (lf 15302156388))) (node (node (node (lf 92918464454789) (lf 17046683715) (lf 92918464454789) (lf 92918464454789)) (lf 1116998272785121432) (lf 23623114844) (lf 3391789)) (node (lf 103914654638229) (lf 1441187619047702576) (lf 68726792429613) (lf 3424613)) (node (lf 483375) (lf 6241787981) (lf 679987) (lf 16644243480)) (node (lf 132503030833297) (lf 1810629) (lf 9445881518900173848766) (lf 1376323))) (node (node (node (lf 44533509398537) (lf 16644833376) (lf 44533509398537) (lf 44533509398537)) (lf 35738221977629) (lf 130307766132933) (lf 3277119)) (node (lf 123708011454621) (lf 1613893) (lf 9298226494919463764140) (lf 3375473)) (node (lf 7315234853) (lf 7449747535) (lf 17114783927) (lf 16644276252)) (node (lf 12282388627) (lf 1761433) (lf 141304224686273) (lf 117659824472116))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfaa458c2b305c1 0x11143bf48b3862e 0x22d6139827f0b76 0x22de31c87110da1) (w 0x163c2e248b988be 0x5d245ec2c31177 0x1712164c2c9059e 0x1c6c36e42cf8aae)) (q (w 0xfc245fc7010dbb 0x18d4460c62b0d6e 0x1b2462c0c51187 0x1c9c35b406d86e6) (w 0x882464c699118f 0x1bac33d84950aba 0x1af435f86250c4e 0x1c9c339462587e2))) (q (q (w 0x87c466c6351197 0x1c62467c1ed0182 0x234e36788d18e36 0x109422f88d58b56) (w 0x15c425148d789ba 0x9ac06848d98ace 0x18d2072c0e501da 0x236e1f6826b918e)) (q (w 0x87a46ec05b018a 0x19ec46fc5c50ab2 0x1afc31186270e52 0x157c1f648e18d76) (w 0x23960f6821e91c7 0x1c92473c5990b69 0x23ae38b88e98e4e 0x9fc476c0a30419)))) (q (q (q (w 0x95c3ee48ef8abe 0x178c47348f1907a 0x23d6236849091e7 0x23de2cc85e90b71) (w 0x23c247cc71b0d09 0x178c41f425584aa 0x17ec42048fb8bde 0x1a9a47dc8fb115e)) (q (w 0x9443f848fd8e2a 0x16e212ac8f104aa 0xa6447b48ff8b32 0x240e39386cc9203) (w 0x241e23089058e4a 0x92e125824f0fe1 0x20f2127c7110cd5 0x23ec45588ad0bd2))) (q (q (w 0x1bac38386bc8cd7 0x2426465866691f7 0x1ada485c55b08f5 0x243e1f5890d9206) (w 0x1a2c488c6d70da9 0x19a248ac4611227 0x94c3af491791f2 0x246612a87470e9a)) (q (w 0xfac48dc5570b81 0x247e38d86ce923b 0x92c3ec82571019 0x24862cc85b68497) (w 0x1a0a491c2b50b89 0x179c47f49258e4e 0x24a64658682924f 0xb8a495c4e70b79))))) (q (q (q (q (w 0x1b34230492d9252 0x196c36586ac925f 0x5d2498c163068a 0x62499c4cb0a42) (w 0xe1448e4935815a 0x14842a543838706 0x187c32e438589ce 0xb3c1f5465d82c6)) (q (w 0x24de2ae847a923b 0x5d249cc2a30b71 0x1c6c334493b8b3a 0x1f3c42c8018927b) (w 0x111c27685bc90b3 0x250636b866e927f 0x1c924a1c2d102e9 0x25161718925924a))) (q (q (w 0x1712372c7270dc9 0x166c20d49478b2a 0x252e32d81629293 0x24e24a6c439124d) (w 0xdc42a4494f887e 0x254e16783ec92a3 0x8824aac92905c1 0x1c724abc62b0ce6)) (q (w 0x1c4438e424f849e 0x256e12785ae92b3 0x87249ac0b31269 0x1a0c170495d856a) (w 0xad44aa821c92bf 0x23e647c871892c3 0x168c2ba496385c2 0x1bd24b2c3cf0b47)))) (q (q (q (w 0x23f6289834511fa 0x1afc48e49678572 0x19ec31186270e52 0x188e15a821d0cee) (w 0x1ca435dc7110d75 0x248c4b4c3eb123b 0x188e31185590abe 0x1a724b5c2bb05c5)) (q (w 0x25be368896d8e22 0x25ce2308971867a 0x1d2c4bac2410e8d 0x25e62cc85d692ef) (w 0x1ca433bc7110ced 0x25f62e2821d12f7 0x1432b870f0c25 0x26061d5892e92ff))) (q (q (w 0x261618889839182 0x120c243818d09f9 0xa541508174930f 0x262e48884609313) (w 0x136421288d508b9 0x1c642d748d58aae 0x234c2d7498d8c42 0x19ca4c8c463131f)) (q (w 0x264e23089039206 0x82a4cac30d130d 0xad4171499783da 0x266e0f6821c9333) (w 0x267614b82a502e9 0xaec23089050b89 0x187630f861c933f 0x15d230fc1fb0131)))))) (q (q (q (q (q (w 0x1b3c22f49a183fa 0x269646387169347 0x19ec35fc6d70d7d 0x163c161897c934f) (w 0x247e48f86689353 0x118a4d5c3ab08c1 0x244c17049ad91a6 0x117a4d8c45f135f)) (q (w 0x9cc176490f921e 0x258e4b185ae9367 0x8344dac91705c1 0x26e61d58462936f) (w 0x21b24c7c98f08bd 0x61c2a449bb87e2 0x243422f49bd8aa2 0xb524e0c3f1137f))) (q (q (w 0x6c4115814d04a6 0xe442eb85df0b42 0x13c08782f90656 0x269c1f849c387fa) (w 0x271e2cf8454938b 0x270e24f85791385 0x27262a489bd09fd 0x16b24e5c5a102e9)) (q (w 0xa0417288f991f2 0x7b41408960939b 0x93412987ff1062 0x4c40878819029a) (w 0x25840a287e292c3 0x25840a087e292c3 0x8824b0c04f10e6 0x7b41f889cf934e)))) (q (q (q (w 0x1f6418887db13a3 0x20944e8880a93a7 0x8f412489d293ab 0x188c41d49d78262) (w 0xcac1c48551104a 0x1f6a4ecc31105f2 0x4c418887dd0c46 0x16b4299846093b7)) (q (w 0x1c9438c86d50b82 0x1a2c31586210c4e 0x14ce2c786830d0a 0x58c14084db0b59) (w 0x186c32d87850f16 0xae426283450d5a 0xbd41e488d5055e 0x1c641f588bb0b82))) (q (q (w 0x18ac31086b70e4a 0x11841bd86cd0d9e 0xbe41d5832b133e 0x186e3ee858f0622) (w 0x152431586b71375 0x273417284d10d06 0x15443f746278502 0x1f6431381bf0cb7)) (q (w 0x186c3ee832b0712 0xbe42c789db046e 0x25844eb804f0622 0x1a8230dc49b093e) (w 0x186c3fa46278dae 0x15444ec88a88c37 0x1a8617c832b0712 0x170436ac5350b59))))) (q (q (q (q (w 0x18ac31087250e32 0x118417286cd0d9e 0x1fdc14083ab0a66 0x1fe2299c58f0c46) (w 0x14ce299881313a2 0x14cc41589d11021 0x93412981510d42 0xc444b0861b028a)) (q (w 0x126c24f804f0262 0x186e314863e8a67 0x14ce4e183fd0a65 0x184e30a86130009) (w 0x13fa04cc4190131 0x18562a5855106da 0x1bf2311c3d30b45 0x18a433e463f8cba))) (q (q (w 0x1a860a081748cfb 0x19c23c2c3ab0679 0x25fc0b146718c52 0x25864b7846291ab) (w 0x58a4bfc3ab066d 0x155423b46578cae 0x1aa635483449377 0x1c124ebc3ab0fdd)) (q (w 0x150c36987058e0e 0x25843c249d988c6 0x17ac45347858756 0x17dc45449618bc6) (w 0x26824b0c961115e 0x5440ba814d0b3a 0x43c2a889bd0352 0x19a438d863693bb)))) (q (q (q (w 0x278636e869a93bf 0x1a342a186290e15 0x1a7e383869e8c53 0x25c10149e38c76) (w 0x279e4f180c693cb 0x25744f4c5591245 0x1b3431586730e4a 0x13d4242472588c2)) (q (w 0x27b62ac85c493d7 0xfba4f7c8cd0189 0x27ce0f689f1939e 0x18e24e5c4cf1395) (w 0x27d634386398e22 0x27e617189f78182 0x17624fdc2b30445 0xbe419549fd8b32))) (q (q (w 0x280619187e293ff 0x1fd2501c3fd13fd 0xabc31f49db93b6 0x17042e281a50a26) (w 0xcac1c4865a8c7f 0x126c02783e905f2 0x164063465b893e 0x196a503c0a5140b)) (q (w 0x1a0c172465b930a 0x16e435b82730c56 0xf1c2b583d907d6 0xd4c1c487ef13ba) (w 0xfa418882f90656 0x126c24e81bf009e 0x261432d8579093e 0xe2419543d98fba))))))) (q (q (q (q (q (q (w 0x2752315c2f90aa2 0x196e1f4862b0622 0x11844eac8c10d99 0x5444c2865a93bb) (w 0x4c41ec8145049a 0xf6624d849f009e 0xeac4bc872510e5 0x20c44ff88190722)) (q (w 0x127c027813107fa 0x196e2bc814507b2 0x196c1fe862b10d9 0x126c24f804f02a2) (w 0xff43f1462b87b2 0xf661ec862b0cb7 0x8f41fe89d30fc5 0x4c41ec82530492))) (q (q (w 0xf9c17f833887b3 0x14de29b84608673 0xf62315c9831049 0x1b3422f43d98b12) (w 0xfc420e89be930b 0xfbc2af8220937f 0x2826186848693a7 0x274a505c55f07dd)) (q (w 0x2802339c6730d6e 0x15e42c485df13b6 0xbe41958391093e 0x5240d8824d009e) (w 0x312195c24907fa 0x276e17286b793ea 0x93419582370299 0x31a195c04f021e)))) (q (q (q (w 0x274441449f5814a 0x283618883f09403 0x16ba507c0650109 0x19a438c820d0ab2) (w 0x6cc03d46218c42 0x18f44a0820c8367 0x1c664f180c48cd3 0x22ea4a0c0eb0ec9)) (q (w 0x7fc2ba49e38576 0x5143ee4a1187a2 0x4c45004a139026 0x9043f94a0190e2) (w 0x14cc4078a01142b 0xf6418883230b12 0xcae0278a030656 0x20404380670779))) (q (q (w 0xdbc1de40f981f2 0x15421ecc0870102 0x26d410545338bee 0x9c41378574936b) (w 0x136c14485ac9403 0x2866486845c942f 0x286e11289a707dd 0x1344269848510e9)) (q (w 0x19cc39387170b5a 0x218c40088330502 0x100c43e4a1d9036 0x28862018880943f) (w 0x88a484c9090419 0x220a511c2e31252 0xcac4e18a258806 0x289e1b884849387))))) (q (q (q (q (w 0xb92512c32b1449 0xa1c1724a2993ee 0x155c08a8a1c9457 0xa040f689f30416) (w 0x1c9c33388331002 0x93440d88630ce6 0x127424d83110262 0x22042f5887d0bde)) (q (w 0x17b43f281450bc6 0xff419589c3144a 0x127615d85c48937 0x152a339c55d08f1) (w 0x88a440c55106da 0xc5c1f849c393de 0xfbc2ad849093df 0x28761d7833c93e7))) (q (q (w 0x170205fc09b017d 0x11bc2534a258a06 0x1b7a516c579095e 0x28be2d6895992b2) (w 0x5d2518c0b710b1 0xcf2147c28f0536 0xe4c29749e793ce 0x28d62ad84949467)) (q (w 0x128a49ac2f91269 0x1c443814a3788de 0x8962ac82249473 0x1baa36fc7110dbd) (w 0x134c2d646eb8e0e 0x28f618884aa9477 0xcd423e4a3f8a02 0x1a7651c869c88fb)))) (q (q (q (w 0x16da51cc4390b79 0xc5c4364a4189ce 0x291602184a69487 0x12523c5690bb1) (w 0x15ec251461d8c3a 0x250e16989429493 0xcf2525c9250b8d 0xebc28185410d3a)) (q (w 0x293e2368492949b 0x1252346c68f0d19 0xfb2528c31708da 0x7a248ec49d123a) (w 0x272c2ec41e98306 0x104023808094a7 0x1ba638886e894ab 0x1c4614e829102e9))) (q (q (w 0xcf252bc46f0941 0x61c24248c99192 0x1926347864894b3 0x272a347c58f0b85) (w 0x296e2ef85db0a42 0x25164f182bb1289 0x177a52ec5690911 0x1b22eec5dd0ac6)) (q (w 0x11c0d9406d805a 0x6ce0888202808f 0x14b2101c4cf0b49 0xbe4196452d8996) (w 0x11c617e8470865b 0x532187c2f7061d 0x132c297414d821e 0x13ee26484fa8a5f)))))) (q (q (q (q (q (w 0x13fa27ec4c909f9 0x43409644ff8992 0x4ae086812a825b 0x2792097c10d025d) (w 0x132c51945a584de 0x139626184e48bbf 0x4e2271c4c309c5 0x41c09d4139820e)) (q (w 0xbc617883048277 0x1452182c2f30641 0x131428b4321898a 0x144e26285128a2b) (w 0x47208dc1050235 0x1864002411d820a 0x184630880048a2f 0x58a002c6170009))) (q (q (w 0x19540b146178ca6 0x58e32c81628c33 0xd120c0c65f0301 0x1a9c1a246538d4a) (w 0x196635583448cab 0xd1232fc6ad0689 0x1ac41b343458d5e 0xd9e35983668d4b)) (q (w 0x15821c3c6b5070d 0x1c9c32245618e1a 0xe1e39383868c8b 0x1a920c0c71b0301) (w 0x1c6c2b046a58e36 0xd9e38383668ac3 0x191a31ec6d70c79 0x1c4c30b46478dae)))) (q (q (q (w 0x194e38986528c2f 0x1862308c7150c21 0x1c5432a46198e2a 0x18c638786308cab) (w 0x1a42327c70f0c9d 0x1be400246918e1e 0x58e37c8162800b 0x18b232cc6f90cb1)) (q (w 0x1b2c349462d8d96 0x1a5e36586968d27 0x145a353c6cb0d8d 0x1b2c32f45178d96) (w 0x18be340862e8cbf 0x62332c6810cc9 0xbec00c434f869e 0xbde17b801885f7))) (q (q (w 0x62340c8510031 0xbe400c42ef85de 0xbf617e801885f3 0x621a4c3490031) (w 0x1f8400c435586aa 0x1ab642580188d57 0x62357c82f0031 0x218400c46b190ba)) (q (w 0x1ad642a80188d67 0x62363c8450031 0x213c00c46cb902e 0x1be63a880188daf) (w 0x62383c8490031 0x1cdc00c470d8ffa 0x663b980188e1f 0xd6200bc01706b1))))) (q (q (q (q (w 0x341ac47138f66 0x4e0098358801b 0x11c21acc7c70e25 0x4442d244718226) (w 0x1a063e286808b4b 0xbf2177c7b105dd 0x1e8c35542fd8226 0x1ab63df86ac8d57)) (q (w 0x1ac2357c7af0d5d 0x1f5c35946b18fa6 0x1ad63e586b48d67 0x1b2a363c7b70d8d) (w 0x1f0c36b46cb8f56 0x1be63a286f88daf 0x1c32383c7bb0e0d 0x1cbc387470d8f4e))) (q (q (w 0x663b480188e1f 0x1c4e13f82810f01 0x1c560f881ef11a9 0x34009801710b1) (w 0xacc10f471b9136 0x1cbe2c184a68e4f 0x19f410f4737828a 0xed42a447518e5a)) (q (w 0x63c2dc477389d2 0x20123d9c4fb0f03 0x6e416a47c7862e 0x1f862cc89790bb6) (w 0xfc41e583190c25 0xacc41547fd87da 0x7b439348178576 0x1ece3d985b4905f)))) (q (q (q (w 0x211628c84b511b1 0x21260f6890911c9 0x212e28c81450945 0xcfa427c4450b71) (w 0x61c49d48518756 0x176a42ac5bd0b72 0x73c0ba485d8b32 0xea41a241db83b6)) (q (w 0x16542e048618746 0x242626a853a91ab 0x1f3c44d81db0e75 0x24ee30d80c483b7) (w 0x21724f2c1f5043d 0x114438d4a338afa 0x27f4519839714bf 0x157c10f4a338afa))) (q (q (w 0x298e2ce85b894c3 0x117a319c0050c65 0xb0c2e34a658842 0x29a6161879a94cf) (w 0x16e2535c98b0e11 0x10c438d4a6d86ea 0x166449085b906ea 0x29be15d879a86eb)) (q (w 0x1242538c09d0a2d 0x150a539c46d0a06 0x194040447588ea 0x29de0fd857494eb) (w 0x237a53cc64901e5 0x1b64366867d11d2 0x131c2d6889c91bf 0x58c33f4a7b8986)))))))) (q (q (q (q (q (q (q (w 0xc3a0b1c263058a 0x3b41f38373005a 0x164c2d7402d8162 0xb162be85e084c7) (w 0x170a33fc0b91461 0x894518c199033a 0x1702112c199032e 0x17944bc4a7d8a26)) (q (w 0x1996332834494ff 0x2a060cc81970445 0x137c541c17b0b61 0x18ce31980a8950b) (w 0x293e0ce8197149d 0x11da543c5190aa1 0x2742164a8988da 0x1aa432c86130d8a))) (q (q (w 0x8642b685b89517 0x131c26285c0951b 0x6640cd80f4951f 0x2a4e1b284769523) (w 0x170254ac3cd07cd 0xb8254bc46106fe 0x26ec2d64a99855e 0x2a6e1cf833c9377)) (q (w 0xb8254ec02f05ed 0x3ba54fc279055a 0x2a0a077c1990336 0x2c41f3419b82fa) (w 0x43454e4a83879a 0x2a8637b8512953b 0x25e22e1c5970b85 0x13bc4904aa38a3e)))) (q (q (q (w 0x179447f42a18542 0x2a9e37e8512954b 0x2a62554c8b70189 0x5242514a9984f2) (w 0x17941504aab8a3a 0x3400986c68543 0xcfa556c86b002e 0x17824b7c46112de)) (q (w 0xa1c3bf4aaf8ad2 0xacc33e82229563 0x1a341704ab38db2 0x2ade1e683f8956b) (w 0x2a524b8c97108c5 0x1b6417f861b017e 0xb8205fc46112de 0x171a55cc6390d0e))) (q (q (w 0x292c1714abb91d2 0x111c21a871a9497 0x2afe2ce85ba957b 0x232c47489e9043d) (w 0x17cc1648a5a93d3 0x18ec34f833e9583 0x7441648a529587 0x1c6a529c5f303ba)) (q (w 0x6d40ba4ac58882 0x15a42ce84a70942 0x2b1e2de85b909de 0x16da45ec97b1179) (w 0x14742544ac98b3a 0x2b362c7898e9597 0xc3a567c0131539 0x15a42514ad1801a))))) (q (q (q (q (w 0x12cc2f585190bae 0x175c2b484a095a7 0x12cc56985190656 0x19f43774ad38bd6) (w 0x10a4143896295ab 0x23e647c82e092c7 0x1b32466c8cd0445 0xacc4e14abb9576)) (q (w 0x2b5e2f189209387 0x150a35bc6b705c5 0x2aa42304ad989a6 0x2b76214845e95b7) (w 0x7760ee81d102e9 0x118256fc31107f1 0x232c10f4ae1916e 0x2b962ac8ae38d06))) (q (q (w 0x16442d54ae785c2 0x27a615a89e895d3 0x129c25081b50299 0x11c62668470836b) (w 0xad44f4868305c5 0x2bb65368ad695d7 0x3b2577c58f0b81 0x11044734af180ce)) (q (w 0xaec5254af389da 0x2bde02b80c495eb 0x1e6a57cca4f05c5 0x137423b4afb8566) (w 0xdc418744dd8602 0x2bfe0a3815a95fb 0xcfc19b80570609 0x22c457289629603)))) (q (q (q (w 0xacc07a4ae58566 0xac409a821c9607 0x2c1637a8320843b 0x128a425c4b51095) (w 0x16fc250849b8936 0xa042d64b078aee 0xe441fb89fe9613 0xeb423043f7809a)) (q (w 0x2c3624083e69617 0x16d2587c57f13f9 0x139c2da4b118bfa 0x2c5626989ba9627) (w 0x2c5e2bd851914a5 0x2912526c3171499 0xa0458a40418082 0x2c562ab83ec948b))) (q (q (w 0x243622f890d07d9 0x27f258cc557131d 0xc542484b1b8bd2 0x140c2e34b1d8a0a) (w 0x155c4864b1f8576 0x26b42d84b21931e 0x2c8e27a85ba935b 0x121251aca351165)) (q (w 0x128a592c4eb024e 0x1212195c4a10656 0x231c1f64b2788de 0x12bc23784829653) (w 0x2cb60a58a2c9657 0x1b34597c5571651 0x23da4cfc461133e 0x14f2598c29f088a)))))) (q (q (q (q (q (w 0x11bc195453d837e 0x1aa2599c579095e 0xe0c1c34b358ffa 0x23a446385090626) (w 0xe1e47d84908707 0x15dc42e4b3787e2 0x231c37289f29673 0x2cee236847893e7)) (q (w 0x107c486c3c91219 0x26e446985b0967b 0xb92469c42509b2 0x2cfe142819b8336) (w 0x1e3a5a0c46f0ae9 0x28c060478f8e4e 0x2d1612687de9687 0x2cca5a3c2b511c1))) (q (q (w 0x14842ee4b498a02 0xbd417983ee9697 0x2d3e1dd8468969b 0x14642eb4b518bfa) (w 0x113c2ee4b538af6 0x6360c6812a96ab 0x16e25abc29f0b79 0x11142dd4b59853e)) (q (w 0x166414e85b696b7 0xff44214b5d89ea 0xfbc13580c096bf 0xacc46f845e84d7) (w 0x2ce62f18b3896c3 0xb825b1c40710ad 0x163c4914ae395c6 0x2d9e16188e496cb)))) (q (q (q (w 0x13ea5b4c0ff08d1 0xacc1714b6b86e2 0x2dbe323867a96db 0x2dc639382b301e6) (w 0x14ea5b9c4e70909 0x4aa45fc477117e 0x1e3c4164b7589ee 0x1b0433e87df04a6)) (q (w 0x7b417982f507de 0xff44218b450ff6 0x854242478f902a 0x2d1602d80c4902b) (w 0x8325bbc1e50aa1 0x19f43934b7983da 0x3cc5b7821e96f7 0x2dfe21d846896fb))) (q (q (w 0x2b223c7c78f10ad 0x14642a44ac989ce 0x2e0e0d5854e9703 0x121a5c2c19109f9) (w 0x167c20d4b8788de 0xad410f4b898896 0x63c27e4b8b83da 0x2e3e4b68686971b)) (q (w 0x82a29fc7050a7d 0x241c2e34b918502 0x2e5603380889727 0xe342a54b978772) (w 0x148c2a54b998aa6 0x2e7613f895e9737 0x2e7e243818d0905 0x8c25d0c43b124d))))) (q (q (q (q (w 0x17942da4ba38b0a 0x239a5d2c59909ce 0x2ea621c8ba78bce 0x4aa551c44f1545) (w 0xa041704bab8316 0x2ebe4718220975b 0x267428e81cd0a95 0x15ec2504bb18b7a)) (q (w 0x26862c189a09767 0x2ed628c857b0951 0x6245dbc02f0255 0x15a42428bb98906) (w 0x17dc273892b0b6a 0x12540d181389777 0x11bc39b4bbd8922 0xa7c2ff85bc977f))) (q (q (w 0x5d44ce8abe9783 0x4c00b86f8957f 0x2c3a3adc75b001a 0x238c10f4b0f9286) (w 0x5d25e1c8c71196 0x16e42da818f04ce 0x24410981b2978b 0x1c5638a820c8427)) (q (w 0x16c25dfc4b1177d 0xe6c2964bc782fe 0x2f1c10541bb8376 0xe6e468893d0512) (w 0x2e425e3c2b512a5 0xfc25c8c1050212 0x2f2618b8a5111f6 0x2f2e2148287131d)))) (q (q (q (w 0x231255ccab90181 0x244456e4bcd862e 0x1ed61fe87b495bb 0x42c08383170929) (w 0x2f3e47482ce892b 0xfb251bc149146d 0x9343d0491b9236 0x14642bd89fc97a3)) (q (w 0x2f465e887cc97a7 0x2f5608481070441 0x17045128b490f81 0x2f5e1d585409693) (w 0x118a5ecc42908c5 0x5045654bdb875a 0x2f761c989fe9597 0x140429d4bdf8946))) (q (q (w 0x16c5548b0a97c3 0x2f445c887a49553 0x2f8e5ef87369723 0x1f345f2c2530f41) (w 0x2e4649e8b910f5a 0x1f345f3c2410f41 0x2fa411087a897d3 0x2e4433a8109020e)) (q (w 0x2fa628c8b069723 0x2fae1bb819109f5 0x16642dc82730415 0x1d9c2228bc70faa) (w 0x1afc39680c10146 0x19ec33e893d0c7a 0x4140848bd50cea 0x2e443e88bd10f4a))))))) (q (q (q (q (q (q (w 0x2fb61ef8b2a97ab 0x1d0c5ea8be70f51 0x1d0e5f287ad080e 0x2d6c5eac56b07cd) (w 0x9fc04d8767088a 0x83c17f84d104e6 0x42423d84790416 0x2f443d2810b020a)) (q (w 0x1b3c36e86d90ce2 0x155c18883ea820b 0x4143de8b49177e 0x2f943d684950f82) (w 0x178c3ea85f70f92 0x1ee45c887d10e86 0x23a437288c70806 0x11843d487a10d9a))) (q (q (w 0x1f2408383ab0e4a 0x1d0c2f187d50bee 0x2f943d68b910fa2 0x1c42082c4030f72) (w 0xaec17041078a42 0x42e1af842c8213 0xdf424ac55707d5 0x160c51b4725952e)) (q (w 0x1d9e1ce84608e87 0x2c6a082c1050f99 0x246a3d0c57f059a 0x2fa23d2c3f1147e) (w 0x4143da47a98966 0x1eb627785bc820b 0x1ed627683b50aa5 0x1f323dcc29f127d)))) (q (q (q (w 0x2d8c3a74105820a 0x1ef61bb8b848e9f 0x2f4a3e0c5e916b9 0x17fc3dc47c98bca) (w 0x1f362bd8ad28f73 0x212a195c5790655 0x15e45a047d18af6 0x212e25a8aca8fab)) (q (w 0x2ec251bc59915d9 0xd1c1e14a3f896a 0x159425443c3878a 0x178c51b43c5894a) (w 0x12a625c8bba894b 0x29c21c1c3a10705 0x2c3251bc1050142 0x16e42de8a8d0ad6))) (q (q (w 0x29c605882a3088a 0x2bf2565c017159d 0x16f42b583e7005e 0x2c41518939151a) (w 0x2fac076402f888a 0x46410749398b7a 0x2b4e2f38978959f 0x154a576c5f1169d)) (q (w 0x2eba0efc4ef03be 0x1f725a4c8cb118e 0xf2c1f74b4f849a 0x26b25b1c31716bb) (w 0x12425c2c3ab09a6 0x2e462368491862e 0x2ebe2cc857f0ae9 0x156c18084d508ed))))) (q (q (q (q (w 0x15f41e983f89763 0x2eee0fa822087a7 0xf125e8c4071135 0xb0c4a94bd38a4e) (w 0x3400b870e97cb 0x25e239cc7390026 0x10f42344be78bc6 0x68c2a0443d876a)) (q (w 0x241c5124be9832e 0xedc1d9800c97d7 0x2fc62b783e697df 0x2fce230835f08bd) (w 0x1231fc1050c7d 0x4143084005820a 0x1876082861c8c23 0x145a309c1050c25))) (q (q (w 0x4144a54517820a 0x1976082865c9297 0x185a32bc1050cad 0x41430c4617820a) (w 0x1ff608287fc8c33 0x2a2a498c1051261 0x4143194a8b820a 0x58e08281628c67)) (q (w 0x1c5259ac1051669 0x104c22a4105820a 0x2fd61cf89308e2b 0x2fde3af83ff10dd) (w 0x2fdc1fe84070ea5 0x2fee203875c97f3 0x2ff615d89ed136d 0x2ffe28b86510275)))) (q (q (q (w 0x42c32cc6590d89 0x245e48b820a8d8b 0x1b0c08580d701e5 0x11845f9837f0ca6) (w 0x1a0c32284c508be 0x215c06bc68b1222 0x251c45d85c705c2 0x2d7a085cbfd0576)) (q (w 0x1a0c06b88c7169a 0x251c5fe810b05c2 0x35e15d85c71176 0x11bc0a284b10945) (w 0x35c55a872c8217 0x34407540d78576 0x46c28b864a8c8b 0x2ad62bb8be68237))) (q (q (w 0x2d7e2bb85791125 0x5c00680130e0d 0x18741a24be790f6 0x300607d82ec97fb) (w 0xaa416688e50e95 0x41e0838b1a9807 0x30160c8818f01d9 0xf14350c10f0d41)) (q (w 0x194c361842a980f 0x834010811a8ca7 0x5b4153411b8416 0x250c2f04c0982ca) (w 0x24a649488b09817 0x16da059c0b307cd 0x42a606c4c9099e 0x10c4ff4c0f8b06)))))) (q (q (q (q (q (w 0x304e25684a29823 0x3056251804f0941 0x2ab260bc4cd0996 0x100443d4c1987fa) (w 0x306e26d89308803 0x124260ec40310f5 0x15dc2ec4c1f8aba 0x3082611c8a31843)) (q (w 0xba444d8c218bde 0x3062174c4cf0996 0x30661a6835306ae 0x21ea612c63d1685) (w 0x29344354c278872 0x2f443ad805b07fa 0x78439c81bf1136 0x228c1a6835706a6))) (q (q (w 0x1fb40f1889705d2 0xcac20089fe85d3 0x132c2c584a1182e 0x222c2bc84cd06a6) (w 0x15ec2ec42e985d2 0xba6174889a869b 0xd4e2428bb70905 0xc6031830d0061)) (q (w 0xfc21abc57b1635 0x29841f74401968e 0x93422282a68e73 0x5a456b85e30b6a) (w 0xba42648173099e 0x904472882282d3 0xa0416f86831196 0x9342ec88090552)))) (q (q (q (w 0x15dc0df84cb099e 0x5a444f82e91072 0xb9448989aa949b 0x29861748839037e) (w 0x227c140824d1011 0x2984174883902d2 0x226c52685eb112e 0x19720b4c89b183a)) (q (w 0x22ca526c27504fa 0x298646388e9059e 0x6fc57582411045 0x228c44d82e91072) (w 0x24c20b4c7ed02d2 0xc5c51a42e9850a 0x1bf251ac8c70dca 0x13c1964b1b8cba))) (q (q (w 0x2f4608a820a976f 0x1fb2283c5071261 0xb9c16a4c178482 0x5cc0b785770bb2) (w 0x133c6068c170996 0x5ce12987ec82df 0x5a42a589b9112d 0x244461384c90996)) (q (w 0x303413982e10d16 0x133c26485b5083a 0x208c0b98839056a 0x227c0b788a3182e) (w 0x25564aa88e482df 0x133c15482b51845 0xa0441189550996 0x5cc41c824d1012))))) (q (q (q (q (w 0x5be3f68c1702de 0x26aa0b9c6bb13dd 0x140c577872b1222 0x17bc45185fb113e) (w 0x1334265832b1116 0x181c43d8605112e 0x1b9424844cf82de 0x11845f586cd0aaa)) (q (w 0x171a2f7c5030756 0xad45a388e30ea2 0xcac2f7888a8c0f 0x17dc44b84cd0996) (w 0x17e443d85e31146 0x22ca3f6cc1902de 0xc5c4ee4809918e 0x21ac41cc3ab1047))) (q (q (w 0x132c583888b07fa 0x225c2f6887b099a 0x19422f6c16f0bd6 0x208a44bcbbd0a2e) (w 0xcac2a6888b073a 0xff443d860b10d6 0x133426484cb0806 0x1fb4267816f02d2)) (q (w 0x123c4be41698bda 0x181c5a3840111c6 0x18f4060416f856a 0x1326106848f8cde) (w 0x278419b44cb83d6 0xcbc29d44cd88ee 0x135c26a8930865f 0x135e4718750899f)))) (q (q (q (w 0xad45b285ed91c2 0x1d464b48a248c17 0x12423f6c3a70a85 0x1d44394855b0dd2) (w 0x1d4618b8503144a 0xcb20b4c58b02d1 0x27c5fe48238092 0x21ee28685c090d7)) (q (w 0x118a378c6170de1 0x222e1d283011526 0x16402b86110cc5 0x107c430489f8392) (w 0x16b2451c45f08c2 0xb7a4b4c59304f6 0x2786142897d8386 0x274e01c803713a5))) (q (q (w 0x289609d86190c99 0x2a4e15c82af1295 0x2d5a0b4c1691135 0x124a44dc601087e) (w 0x238c3934b658aaa 0x15060d28540977b 0x124e0cf81a50925 0x56a606c41d08c5)) (q (w 0x137c2d64c17825e 0x30762c985ac9833 0x842611c1c50a85 0x3062613c27d022e) (w 0x9e460e4c19850a 0x30ae0a584a69853 0x2eca616c5950689 0x30be256851908de))))))))) (q (q (q (q (q (q (q (q (w 0x195a618c57f0461 0x202a619c2ad056e 0x2044401880f174a 0xae0158baa986b) (w 0x15ec23785191825 0x304e2b484829757 0x2b4e2bd852715a5 0xb8261bc4ad0905)) (q (w 0x11bc61b4c3981ba 0xb260b482c8986f 0x26520bac16902e9 0x5a430a499582d2) (w 0x26760b4899c8c2b 0xa3a4c3c169130d 0x5a44e4428f82d2 0x250e0b489429393))) (q (q (w 0x2622388c1690e21 0x5a4006498982d2 0x21560b48854801b 0x5a009c1690025) (w 0x5a4563401782d2 0x294e0b48a52958f 0x2b42560c1691581 0x5a40ee4ad182d2)) (q (w 0x2c5e0b48b1683bb 0x2c3a5e2c1691789 0x5a451f4b0f82d2 0x2afe0b48abe947f) (w 0x2b2a5f7c16917dd 0x5a46054acb82d2 0x301e0b48c069817 0x41a350c1690d41)))) (q (q (q (w 0x34386410782d2 0x30ee158894a82d3 0x16ec1bb8c0509f5 0x4c36b4c3d81da) (w 0x5a261fc00d002e 0x1aaa0b4c0170026 0x16c2620c00d002e 0x15641054c438502)) (q (w 0x2e1e2588b86988b 0x252a623c17905bd 0x16ba624c27504fa 0x11b423d45af988a) (w 0x312e28085dc88f7 0x23fa626c123170d 0x312627c5e7133a 0x7640ba405580aa))) (q (q (w 0xe5c22a4c51839a 0x62629c85d13fa 0x315600680170026 0x82a62bc1890b79) (w 0x152a62cc27d022e 0x316e25a851903b2 0x5d2620c0131881 0x67c09d42c7858e)) (q (w 0x2eee5dd89e518bb 0x42a163c2cb058d 0x42e2c18bbf0bbe 0x11a20bfc17f0415) (w 0x139c60942cb8762 0xcda609cb130976 0x2f7c2534c5f86be 0x128a630c4b717bf))))) (q (q (q (q (w 0x8c4284c638bbe 0x178c47f4c658036 0x319e0bb893091ff 0x1cea634c12113d5) (w 0x14742514c6b80b6 0xecc1db871a98db 0x139c25d848498df 0x31ce1a5845898e3)) (q (w 0x31d6242837109f9 0x145a385c68d0e15 0x136460d4c778066 0x31e60208c609837) (w 0x1ada385c70b05c5 0xb8a63dc05b038a 0x2b0c0624c7d8382 0x31fe34f833c9587))) (q (q (w 0x1c6a464c0571191 0xf12640c44b089e 0xc5c5394c838a02 0x48452c815a94e7) (w 0x2ff618c8bfc94b3 0x2394110819f02c5 0x138e37884e282c7 0x1bc61d58a191165)) (q (w 0xc5c4598555070d 0x31821c3c5030ea2 0xc446414a198af2 0x320e0e182e498c3) (w 0x313a61dc2ab1875 0xaa44d94c4f887e 0x3de06780f69367 0x1172642c5df1665)))) (q (q (q (w 0x267456349039206 0x26742dc484b9096 0x29ae535853a990f 0x31c60868c710f95) (w 0xb224e7c9cf07d9 0x32262ed87c18f82 0x16642ec839710b9 0x2f765ee81b490bb)) (q (w 0xb22645c41302d1 0x13bc4a14c8d89de 0x32460c4812a991f 0x324e3e48c8d1241) (w 0x14643e48c8d0a95 0x149c1ab4c8d962e 0x325629384a286af 0xe163f383850fe9))) (q (q (w 0xd5a631cc63094d 0xd5e388829d0592 0x84264bc4ed1881 0x2b240ee4c9993be) (w 0x2b262778c5a83bb 0x15ec0ba86a11929 0x146c1ac817498b7 0x166c2ce832b0a3a)) (q (w 0x325627684ef0ad2 0x16f464dc4ef02e9 0x16e42b4859d1556 0x327e0e98532993b) (w 0x328627781850a95 0x26741528521161d 0x27b649289ec9947 0x1212652c0070255)))))) (q (q (q (q (q (w 0x3182653c3530306 0x12b45934ca98262 0x8ae11583c4964f 0x27f2655c527161d) (w 0x145c6244cad8a5a 0x13cc22385b4995f 0x140c599881e888f 0x322c2dc4cb18a02)) (q (w 0x9cc59c885d094a 0x166417182e50552 0x2ccc4014c8b8aee 0xdb43d94cb38a02) (w 0x32b642e8cac996b 0x16d265bc267054d 0x315c4f54cb5996a 0x7046244c5789ea))) (q (q (w 0x32ee5e186349973 0x1d0a48ac91512d5 0x14142834cbd8a4e 0x27b64f689b68a0f) (w 0x2a8a1e9c45107a5 0x17f43da4aa38bce 0x31c60898c708f6b 0xfb2555c5831555)) (q (w 0x15fc6054cbf8792 0x32362f98c8c9817 0x328a64ac4b31929 0x130c60d4ca38bca) (w 0x133e26184ce9837 0x2eea283c4c50a0d 0x2a3c31f4bbb8006 0x212e25a884a8c7f)))) (q (q (q (w 0xba660c00715f9 0xaa45e1402f94e2 0x167464d4a718f92 0x267464dc5b90b7a) (w 0x95c120874a9987 0x331e02d80c6998b 0x15b62b1856d0461 0x2482030c06106cd)) (q (w 0x255c31a436794da 0x255e58d85149243 0x2c1a4f6c9ed05c1 0x29b623784af0a4a) (w 0x292a583c26705a9 0x1c1433c4b1b8a16 0xb8c5e186829993 0x18e44e980c49997))) (q (q (w 0x19724e9c8cb118e 0x333e0e18ccd8382 0x250c2778ca10b6d 0x16642f287c90a32) (w 0x11bc5dc8b268b6f 0x1f2456489429773 0x44c3e84ac98bca 0x10fc51f47d19592)) (q (w 0x17f42988c7109ce 0x262453181749593 0x1f5c28c8a4894c7 0xbf23ebc10f0226) (w 0x29260098017001a 0x302668c5690b71 0xc4446048db91b6 0x52410683c50cce))))) (q (q (q (q (w 0x327466182730a3a 0x1daa669c583088a 0x259a66ac67111de 0x2a3c16785c1152e) (w 0x259e36c872d17e6 0xb942ac81790c7d 0x3274139820d0422 0xfac22f8313083a)) (q (w 0x231c474868b0db2 0x18d431e861b127a 0x14c424680c10c6e 0x1f6231fc7d90b06) (w 0x155c4b34a9799a6 0x33543ec42f585ea 0x157c1e48a9705ea 0x16dc3fa848d0c7e))) (q (q (w 0x17dc3f8463f8a62 0x1fc231fc63f12cf 0x32763f28a978806 0x21fa669c4030f35) (w 0x18fc64e4cd58bfa 0x18fc25987f08c7f 0xb6412c87470f46 0x335e247820e8c7f)) (q (w 0x9f45498b1b1295 0x230c0604b1b84ea 0x84408c81049187 0x32e458d4105984e) (w 0x1b6430d80c09637 0xeac66dc46119b3 0x21d231fc63f0fde 0x100c3f248758806)))) (q (q (q (w 0x1d1c31f8c9c99bb 0x139c5f684a88c7f 0x32763fe865697db 0x337e21884411881) (w 0x100c40d823d1065 0x338e201881a99c3 0x18fc3ed823d0fb9 0x2d5e2228b568c7f)) (q (w 0x1022672c35711ed 0x2152673c45b07d2 0x1fc20e7c2ed039e 0x1e04473463f8c7e) (w 0x1c9423047818b32 0x213e427873e8e4b 0x215621884410eb5 0x33a62fe85e51105))) (q (q (w 0x32e61708cb905c5 0xc1c2444ceb9526 0x2c5424e4ced89e6 0x107445c80c099df) (w 0x231c47487a499e3 0x90445680c10c6a 0x160c66885b90b32 0x254c45647a5828a)) (q (w 0x33d6208886099e7 0xfb429883c905e9 0x33de41e88ad0c1a 0x33dc3e889ab1149) (w 0x18d430d88c70db2 0x33c43d282410182 0x2b123d2c63f091a 0x157c46d47d18862))))))) (q (q (q (q (q (q (w 0x1e941398ac5841a 0x90443f47a5891e 0x20323d2c63f0f4a 0x1e9631f87a50482) (w 0x1f2264acc950b71 0xeac20e8825178a 0x20ac2cc846108be 0xeac17a4cf18f56)) (q (w 0x1b641f684610792 0x5045068bd285eb 0x1b6417a882b19e2 0x30431a861b118e) (w 0x2f4e40984b7091a 0x18d430d88c705e9 0x2f4c2f1882b0182 0x1e94413881b1026))) (q (q (w 0x2b123d2c63f091a 0x2b160608637127a 0x2f4e0a2858317c5 0x22b25f1c1091159) (w 0x16e4493858d093a 0x9cc562449d8872 0x30431a88e9093a 0x249e1d3853a893b)) (q (w 0x203441e849d0f35 0x27fc1e2449d8482 0xebc63f863a99e3 0x18d263fccc700b6) (w 0xaec06088db179e 0x12742f388ad0f36 0x209a24ec241107a 0x18fc3d2849d0806)))) (q (q (q (w 0x8e41298826893b 0x315224ec63f093a 0x11143d2c4310882 0x331e0e18a92979f) (w 0x282267bc18702b5 0xf1267cc46f024a 0x155c2e08501141a 0x283647488c71652)) (q (w 0x1cde17e82f90e6d 0x179c62787811955 0xa0c4a54cfb8872 0x331c1724cfd84ee) (w 0x13544934cc785c2 0x24da46ac8d5068a 0x249e08c8acf0606 0x1ff41e48bb10d51))) (q (q (w 0x231c1c1893787da 0x331c0ae8c489763 0x33ae28b815d99d6 0x33fe4a181fd0461) (w 0x18fc24e8cc50ebd 0x18fe1e58bfe893b 0xfc45a48ca91235 0x3316201883c9953)) (q (w 0x2d241f682c10c7d 0x86c3c788c71786 0xfc4630891a8c7f 0x2e2c098883d096e) (w 0x232c46388e90442 0x12740f680c10c6a 0x232c3938cd29a03 0x7b466280c10c6a))))) (q (q (q (q (w 0x8440bc82e49a07 0x43fe4d0584fa 0x1e3c32b864f0276 0x26ac44a40018436) (w 0x341400088a10f92 0xaa40f68221091a 0x1e4c47282b10556 0x1a2c36c81ed0e4e)) (q (w 0x186c49e88cb118e 0x30431b86350c7a 0x4ee24e8d011a06 0xaa43e489ab1075) (w 0x186c46586d911ca 0x20cc42080c10c6a 0x12746808d030276 0x7b4393879a8277))) (q (q (w 0x231c4748ca89a03 0x19f439685c49953 0x2214567863e9a07 0x2d241f884b10076) (w 0x18d449e88c71952 0x7b424680c10c6e 0x341e15488ce9a0b 0x15ec67287d110ba)) (q (w 0x1f3c682866b115a 0x169c09d82d904a6 0xacc4aa413b893a 0x7cc0bd80009a0b) (w 0x231c10f82231572 0x30431a88cb1502 0x1f244d5880a8003 0x178c64580010552)))) (q (q (q (w 0x32a434586d91022 0x30431a863d0c36 0x94c20187f91002 0x4ec4068807096e) (w 0x1e4a000c49d091a 0x7b431a88cb0e4e 0x322e10d82588277 0x1fc2684c001093a)) (q (w 0x34362018d0b8002 0x18fa687c43919c9 0x12bc01d87e7124e 0x231c6548b4907e2) (w 0x18dc31a893d0dba 0x26e2493c48d0182 0x1fbc45bc0c1116e 0x33941ab841d1926))) (q (q (w 0x1e8c3f289270fea 0x342424e80010bf6 0x43ec8d0d1a16 0xd5e39387408003) (w 0x217442a45fb8cfa 0x1d7a42acc0319ca 0x9fc42749278002 0x1afc5e3484f84e6)) (q (w 0x1cb2601cb8b0cf6 0x1d340f68c030bf6 0x17ee000849d0e92 0x17ec601c2530e8d) (w 0x321a2fdc001124e 0x232c1ab4c87888a 0x1d34427820d0cce 0x178c2cc874903da)))))) (q (q (q (q (q (w 0x249c24e85fb0ec6 0x44938c030002 0xf045f7830e8003 0x1dba1abc3690712) (w 0x43c0a281411986 0x4462887b48783 0xf9c28d89ff15a2 0x16742cd84a3094e)) (q (w 0x10e42b185690ad6 0xe34255449d896a 0xda41ab86a115a2 0xf9c49c8469054a) (w 0xa5c2b4856b0b36 0x10e42348939196a 0x17ee00989fe86af 0x1ed63b78c090215))) (q (q (w 0x129c25183930bf5 0x166c1f386a1060e 0x11bc2b1856b0b3a 0xd1c63945fb8962) (w 0x31ac06249278f66 0x12aa601c63517df 0x33bc28083111426 0x231c474891b07e2)) (q (w 0x15a41ab80fd1806 0x2ca460143578ac6 0x11a41f380fd078e 0x16d43d98cb506e2) (w 0x12aa1abc43906ae 0x166c22c83970722 0x1a8449385630ad2 0x119c49c82a5052e)))) (q (q (q (w 0x11cc3bf879b06ae 0x28c2df809b07d2 0x17ec2dc43578872 0x10e42378c570f6a) (w 0x10e42fd43c78962 0x56c1e78b0c88b3 0xe4c0d780410026 0x2efc607810b17a6)) (q (w 0x209c258846f0b06 0x16d422382970d42 0x315c1e384590b72 0xd5c442846f0962) (w 0x28c2df809b07d2 0x301a085c4390002 0x246c1f885010622 0x20f21abc8c711d2))) (q (q (w 0x1e6c1ab86830212 0x16e413982a5052e 0xfa425a8439093a 0x42c1e0877f1592) (w 0x4051809b0872 0x28c3bf410b90fe 0x166c56883e686af 0x3f45a843c78ad6)) (q (w 0x4c00b82f6888f 0x119e186830706b2 0x2b4400b82fb07cd 0x11a61ac8013001a) (w 0x2832085c10b04bd 0x339c085449d828a 0xcf41808bfc8217 0xe045504563867e))))) (q (q (q (q (w 0x17ee1f8891b0ffa 0x1a1446386dd126d 0xc6446247b58d06 0x23a4677492780ae) (w 0x145c0ae8683118e 0x20f4452879b124e 0x27c052889910ae 0xc3417b4a0d8002)) (q (w 0x42c66a8a0c9427 0x13d422c410b99ce 0x226c07f85b91272 0x1b416381ce88b3) (w 0x73e14f80ed180a 0xf9c0e780ff0811 0x11145ab85b90ad6 0x209c3e7877f053e))) (q (q (w 0x4051809b07d2 0x180420441cf8216 0x42e1f4810b039e 0x2354663850b19f9) (w 0xfb40d282ce839f 0x2032163c5fb1236 0x180422c410b8216 0xfc222cc445053e)) (q (w 0x231c5a4863f0076 0x19f43968cf28bf7 0x29a42df88e511c2 0x1dba085c80d0216) (w 0x33bc3c94601893a 0x23a4463840319c2 0x1ed418c8cea8c7f 0x32c41c0881d0f6b)))) (q (q (q (w 0x246c3c78813104a 0x18fc24e8a8f07e2 0x23a44638253096e 0x206a31fc09f014a) (w 0x42a44dc4030482 0x26ac41248d58482 0x18fc366889b11aa 0x261231fc10b0002)) (q (w 0x107422287770c02 0xc3c0038a028c03 0x139c2998bf10712 0x226e0e68c6d09da) (w 0x330c51f884b0a3a 0x9041e087ab0ede 0x100c300863f0bee 0x405185790136))) (q (q (w 0x42a1e0c10b096e 0x1f9a300c3c119ba 0xbcc3ee87ef0f6a 0xe04547809f014a) (w 0x231c1f888e91236 0x231c48d85011666 0x275c23042f391d2 0x42c00082f30d9a)) (q (w 0xb1a179c6010782 0x123446388e9169a 0x1cac53e42c7814a 0x1afc37a8595032a) (w 0xfc43088a8b1986 0x1f7c3f587a30ed6 0x169c1998927073e 0x14c404f80a50146)))))))) (q (q (q (q (q (q (q (w 0x11845f980c5083a 0x1b341c0c48d08be 0x14c42fb82c70c6a 0x4085860105e6) (w 0x8f43ed42c78782 0x180664a8bc085e7 0xf0408582f3058d 0x1cb45f28792858f)) (q (w 0x2e2c33d867d0d7e 0xb1c3f282531066 0xf0608584030216 0x17ee24685fb1301) (w 0x2e2c5a3867d05e9 0x29424685fb1076 0x25ec4a942f584a6 0x18fe15a8b8b168e))) (q (q (w 0xbd43f780a50bf5 0xb1c000810b0782 0x212c0a0889a85eb 0x14742598579147e) (w 0xf062fb84451986 0x2b1c2a88389078d 0x1ee414f81d10b72 0x14741e0825917da)) (q (w 0x1ddc3dd84451986 0x100c25985f70af2 0x1ebc1e08770878f 0xa7c30045fb84a6) (w 0xe02300c5f7088a 0x32a431a86cd0bf6 0x17dc25983c70c7e 0x28c085809b05ea)))) (q (q (q (w 0xb1e163821b0002 0xc641e58c650c65 0x231c3fd89dd07da 0x1184368896d0d9a) (w 0xbd620188010756 0x201c5d88cb31235 0x1b7447488c70ff6 0xeac23086cf0d9a)) (q (w 0x100c40082f50142 0x1e9c1e087d885eb 0x417a880b0136 0x1f621c0c2c70216) (w 0x17ee3fb83c78482 0x2a2a37ac2c70216 0x117c5f98a65073e 0x32a449386cd08c2))) (q (q (w 0xe043b680a10dea 0x169c17a880b0966 0x100c40087fb100e 0x42e16380010216) (w 0xb1e3e78cfb1159 0x21fa17ac1c31865 0x28c085877f058e 0x1dda163c8270002)) (q (w 0xe063c187691a1e 0x27f43c38527189d 0x20f44aa82a90566 0x15ec5d085e704e6) (w 0x42c3bf887f115a 0x97237ac0010146 0xe04598888308b2 0xfa4163821b0dea))))) (q (q (q (q (w 0x4051810b0136 0xb1e08588ac84bb 0x11143c08cab190d 0x112c62a43818b32) (w 0x2ea45a98aa309da 0x1e0c3bb85990af6 0x112c234445999d2 0x2d4c5518ba509da)) (q (w 0xb1c2cc857b1752 0x11642228ce90136 0x42c00080a304ba 0x328c49f425d90fe) (w 0x976673825c858f 0x2fcc01c837d1515 0x32fc22f80c508c2 0x1166450885f07e2))) (q (q (w 0x1fd2234c6831161 0x1bd6085825d0482 0xf0630083c104b1 0x18f435f891108b1) (w 0x210412987f488b3 0x1e7c22c867b0e4e 0x220c37a882b03da 0x100c052810b0b4e)) (q (w 0xe0222cc00104ba 0x904051876b0f46 0x2dec36c46f58bc6 0xeac12984610ee2) (w 0x1e1e3b2877d0ed6 0x19ec62486471521 0x1dc44728ccb12aa 0x12cc3e48c8d0552)))) (q (q (q (w 0x7b449385170f0e 0x1dec3bb87650ede 0x20ca3b4c78f0ed2 0x1e1e3c9881b1a0a) (w 0x1eae1a3834b08a9 0x321c35080111431 0x11bc599852704b2 0x16e414b87811662)) (q (w 0x1ed62cc85e3088a 0x1ecc25987d70781 0x1f843c387ab0f6a 0x2cc42dc8273052e) (w 0x178c37a8769088a 0xfa420184590b32 0x294051810b0136 0x9742bc8001013e))) (q (q (w 0x1166220816884bb 0x29aa37ac25d1019 0x10c422c47698a02 0x9cc45885fa88b3) (w 0x1e9c67285b90ff2 0x17ee34685e30b32 0x1aa419884d50d49 0x200c06a80cd0ac6)) (q (w 0xaa4536861301e6 0x314c0b4809d0142 0x111421884410eda 0x19244b685fb083a) (w 0xc4c36c86cf0da2 0xeac4ee84610632 0x15ec3fd880707d2 0x42c3c588110bc6)))))) (q (q (q (q (q (w 0x437a84031002 0x30e422f40cd84ba 0x2f0c3b686830d9a 0xaa43fb83c10ff2) (w 0x12cc3e485b7191a 0x100c40080cd1016 0x9743d388110dea 0x336000809b0216)) (q (w 0x1d7a06ac3cb07d9 0x1274497410b819a 0x100c3aa83ab096e 0xf2e18c83f082d3) (w 0x1d8c3ae81690e8d 0xfaa0b4c0cd0216 0xb3c2e3813118c2 0x232c46388e912ba))) (q (q (w 0x2f943a042cf856a 0x1d8c49788c711d2 0x1d7420187550756 0x42c06681690e96) (w 0x42c066897482d3 0xad41678b9c87d7 0xf0439f891903da 0x5a425983eb0e96)) (q (w 0x100c3aa87450e92 0x1d8c000809b0216 0x109c4984169819a 0x1d142f48854859f) (w 0x1eac3f043eb8af6 0x1ed40b687b3093b 0x15ec2cc8445190e 0x70c64e45b78bc6)))) (q (q (q (w 0xb8417282ab0562 0x1b64366868d118e 0x16dc39f80a708c2 0x1d3c1f482d9109e) (w 0x1d2c2cc87590e8a 0x1d741d5874912ea 0x178c00084030eaa 0x29e066810b02d2)) (q (w 0x33941f5841d1205 0x1d741d580a70e9a 0x100c3aa87450e92 0x29e066810b02d2) (w 0x10742dc8c091789 0x1cfc3a6827f1362 0x1f241e08c8d0552 0x16643a280a70966))) (q (q (w 0x100c3aa89750bc6 0x5a408580010136 0x21fa000c0cd0e92 0x71439840a7880a) (w 0x42e32e8aa6819b 0x23ba096c12d0431 0x2d0c46d8637127a 0x277c5bc41698146)) (q (w 0x28c26443eb8182 0x8322fdc1ed0b6f 0x18d449e88c711c6 0x1a960518b430c6e) (w 0x2ee237ac3171181 0x309433d473f895a 0x2714472474d91ca 0x9a45d7474f8586))))) (q (q (q (q (w 0x2e943c08471054e 0x1c9a3acc431079e 0x2ef23c3c1ed138a 0x41a3dac8cb118e) (w 0x15d2083c29d0592 0x44c1ac884b879e 0x1d6462941118222 0x1a943ad47598f92)) (q (w 0x1d645e284310f4a 0xfa412c8ca31812 0x2bcc088840708b6 0x1d6613985990aee) (w 0x11c415382690ae9 0x10c41e78ba50f02 0x213e2cc87c918a6 0x2bf242acc09160e))) (q (q (w 0x6cc1f3889b8012 0x37c04042138426 0x301c1e08c1101c2 0xf3c109857508e2) (w 0x154422a81b7077e 0x14840e687e113fa 0xa9414b8ba511ce 0x90442a84451986)) (q (w 0x116c1f48759097e 0x15dc5798111080e 0x1d3436540e18b32 0x4c3ad82a91286) (w 0x1e946298017001a 0x16e427784450862 0xfa408880e115ae 0x2bcc2bb859908b6)))) (q (q (q (w 0x6142a740e1880e 0x12fc12c418589de 0xa9616a81ab0aa2 0xa9412087a31945) (w 0x101c1338185054e 0x2ad41c5857710ba 0x213a070c0e10a3e 0x10c429085b9190e)) (q (w 0x6162cc8c5313fa 0x99e0fa808d16e1 0xa960b2816705a9 0x15d41f380910365) (w 0x1e2418b874e8123 0xb0c3a642a78fea 0x1fd43c4876b0e8e 0x180415387e88783))) (q (q (w 0xa9e20382f30782 0x2d621e0cc99018d 0x1c6419e4455888a 0x7b413f85b68c03) (w 0x304c2cd84668b6f 0x166c589474d9626 0x2cac28d83df08ce 0x1cf23acc4e71666)) (q (w 0x101c3a3473d80b6 0xf84003812c8eb7 0x6c44c48a63029a 0x7ac4258c40825b) (w 0xaa4190821f06f6 0x28dc33e89fd0df6 0x2f2436085010346 0x249c1f88b371186))))))) (q (q (q (q (q (q (w 0xc5c10d878f0b32 0x1f9c236848d08e2 0x21740d5838487c3 0x12e45208cdf1312) (w 0x1dac1f08473174a 0x15dc2cc85310f46 0xe163ad802f15e6 0x27fc4738cc107cd)) (q (w 0x2ed404d839119be 0x15bc31a812d0182 0x1ea43e48a710ae2 0xfa43f487cd0966) (w 0x122a096c21b0542 0x12e4520821507be 0x8562cc8ba509ce 0xa8608987a90f85))) (q (q (w 0x8543ad8385025a 0x85611b87da825b 0x9245a7412d825a 0xf862258b52870b) (w 0x5d22b7c7111935 0x16746348c511736 0x1e9625d84e70ad2 0x27fc6088007182d)) (q (w 0x1f8618b8b368f93 0x213e4f982a91895 0x30242ac4b118b5 0x200209dc0a30276) (w 0x20cc3f2813b049a 0x205209dc4450eee 0x2c4c49584a90ad2 0x230a254c4b909ce)))) (q (q (q (w 0xd6417d4815862e 0xacc65d80c091ab 0x240e2af88b291b7 0x148464f491b8e4e) (w 0x24e621384629257 0x135c4a9493f874a 0x261226bc2c311c2 0x1ed436649538f6a)) (q (w 0x1d442ab838692bb 0x1d4626b8792870f 0xb9417081c31875 0x25ee3da878892eb) (w 0x10b249cc3a91271 0x111461e46598cb2 0x141418e88f4930b 0x23a44638724863b))) (q (q (w 0x17040d285128e4b 0x117c21088608b83 0xe941a2486188c2 0x33f41588c7c91eb) (w 0x24da4e2c65f12ea 0x2e4444449378626 0x68c58249d7898a 0x275c5c88a510caa)) (q (w 0x275e67e89748cab 0xcf419b801f05e1 0x24e649c89c4803f 0x2716052809f0c39) (w 0x314230833307e1 0x280e48887668667 0x120a3b3c7670aa1 0xef4506c36d06d2))))) (q (q (q (q (w 0x238431a8332947f 0xcce15a8ca911be 0x33f2531c51719f9 0x9fc1704a65946e) (w 0x8e011833a94d3 0x275e0608a3713ad 0x225e18b8b63112d 0x29c628f8ca1196d)) (q (w 0x19443088a371409 0x24dc1f846518c9a 0x28160d7815a926f 0x1a840ba804111b2) (w 0x159c0fd81f905ee 0x29f620387f08acf 0x2a3e2fb85ff1079 0x2292550c3871075))) (q (q (w 0x2a9e4478aa3870e 0x26d2550caa11069 0xe1c3fa4ac784fe 0x1e6a564c7e90fde) (w 0x2c1613f8ad181ae 0x1dac583c0a31185 0x2b22586c7dd1662 0x1f7418b8b0d054e)) (q (w 0x1f943f887e90e8e 0x1b32153c7d914fa 0x322a586c45f1786 0x2ca61538a7d05b2) (w 0x3840c28c8f15ad 0x225a070c57707d2 0x16436688c70dca 0x25cc230818580ae)))) (q (q (q (w 0x1fbc1d58897862e 0x1d1c3ed846d01c2 0x1fc43f387df0f46 0x29f415387e905b2) (w 0x1982070c7e51652 0xae44b9c1c90c2e 0xb841728117055e 0x16e4268827308f2)) (q (w 0x148c64b4ad78b6a 0x5d40e985330aa6 0x166c2c587a303be 0x117c20e8ad70b3a) (w 0x1cc434186cd0db6 0x225c1ce83ad0dea 0x1f7c3a387f508da 0x1fc43f487eb0fce))) (q (q (w 0x3843f28ac90a62 0x3865948a7d054e 0x74e1f485f70811 0x77e3f885e31591) (w 0x1f640708a7d03a6 0x74e201875e81c3 0x2a5c07042a7880a 0x162e1c388ac81c3)) (q (w 0x1fd244bc75b0fe1 0x100410a412d825a 0xe1418b87e5025a 0x1fba070c0e10fe2) (w 0x38418b87e51306 0x3840ef896701c3 0x2d1c58a40e18fd2 0x18d44eb416f82de)))))) (q (q (q (q (q (w 0x10143af41df8d06 0x38654b80e0842b 0x209c1c2c4d70f35 0x25764ae846092cf) (w 0x8dc44b83330fb5 0x38425984070002 0x1f92199c7f10fca 0x101c0008333025a)) (q (w 0x4b607087f10bee 0x10744dc897b0d99 0x16e414a849c8667 0x1f6c19982958f66) (w 0x1fbc3fa82370b32 0x416c857907d2 0xa562cc82948667 0x38409683330fe1))) (q (q (w 0xa5409d881a8667 0xccc3aa8883046e 0x1fc42bc83e90002 0x101c09682d901c2) (w 0x101c000413b8fe2 0x73a199c02f052b 0x15c02c85170c3a 0xe0c38280d515b6)) (q (w 0x1b4c34688c711d2 0xeac23086d90d9a 0x1f7c3f788970ed6 0xccc09d87eb0fce) (w 0x1f9407087f1025a 0x9fc06b8788825b 0x1fc42c4812c8277 0x412487dc825b)))) (q (q (q (w 0x101c07087f1025a 0x3863f884030fe2 0x4b62cb82bd0b89 0x73e44c83fd10d1) (w 0xcce4038b09106d 0x2c221c1c51b14ad 0x17dc3ac449d91d6 0x1d664d285ac8b2f)) (q (w 0x141a44bc3fd1031 0x1bac59d8b91022e 0xfbc35c86bd0dba 0x16b460e85570b22) (w 0x1b6c26e831709a6 0xacc35b48eb8e2e 0x25ee02782308d6f 0xa76277829d0b79))) (q (q (w 0x1dfa277c40310dd 0x8e43f849a58806 0x62c1a94a578806 0x14242e3418b890a) (w 0xf3c2cf8a7686a7 0x14940a3846710b2 0x33e42378bb3094e 0x13f253bc57b0962)) (q (w 0x30443e8814719ee 0x63c4e54a7d93fe 0xf440fd82190aea 0x128c42c89350282) (w 0x15ec3e78393064e 0x61c0218afe926b 0x15d40fd856710b2 0x24d423383cf0b3e))))) (q (q (q (q (w 0x1f3c0918a77090a 0x15ec2588cf908de 0xdd42e6841a8acf 0x13f462d826904de) (w 0x120453e815b030e 0x10c19483070f9e 0xf3c2cf8575108a 0x15ec0a384a308ce)) (q (w 0x21fa240c46f0962 0x17ea49acb891306 0xf7c49a49838516 0x48462d826f079e) (w 0x21144528481090a 0x1f3c194814710de 0x167c2ba83110962 0x119c1e7857b08de))) (q (q (w 0x11441ef841a84df 0x9bc42c89ff012e 0x119c1e7859f0aea 0x15ec2588cf908de) (w 0x14941918bb2812f 0x2e405b82f684df 0x136c269811a8903 0x31400d80c0908b)) (q (w 0x4dc18f86248037 0x279400d861c863f 0x1a0c34388cb0c72 0x2c0c5b789fa926b) (w 0x18cc01ac035006e 0x18d4133801b018a 0x183253bc7b511b6 0x16f62de85bb0b32)))) (q (q (q (w 0x15e423784af0941 0x30bc0278baa8c1b 0x197437984e494fb 0xea61d4890889cb) (w 0x35a379c4af090d 0x141c29d49098502 0x23ae23688ea9593 0x24f446388ef1165)) (q (w 0x28c06086370c6a 0x2b5e25c8b9e91df 0x5ac0878c851459 0x2bfe20387ce95b7) (w 0x2c0e2bb85e31959 0x2c9a3a2caff0e89 0x445ef4aff89ce 0x317a593c113021e))) (q (q (w 0x14e400f4b2986c6 0x167c088453989a6 0x16642f28a408223 0x4342738488969f) (w 0xcb41fc410d8226 0xe261c4832c96a3 0x2162385c70b17ad 0x2d6600880150016)) (q (w 0x2c9a5b7c3fd0d8d 0xff45ac4b7b87fa 0x2e2618983f096b3 0x43c2bc8be10955) (w 0x21645c8c3ab0226 0x1c0435487c309aa 0xf2418883170626 0xfb41f887fd0dba)))))))))) (q (q (q (q (q (w 0x440058015126e 0x260226ac7c50f62 0x28643e747b1918e 0x44c087801101c2) (w 0x1c045c8411387d2 0x134c23b87cf0dba 0xc0c3e181130fa6 0x13542ad8311062e)) (q (w 0x11cc3d883ed07e2 0x28b453689fe8227 0x1356087801115b6 0x13543d8c8390dad) (w 0x4400580150a62 0x216408987bf07d2 0x2dbc008800b002a 0x1f3c00880150016))) (q (q (w 0x13561fe88588227 0xd2c08847bf8d8e 0xaf42e1411186a2 0x1f0e20f8ae88b87) (w 0x2b3a3e2c60f0bb1 0x46449e86dd0ce6 0x1f4e496821e8ce7 0x44e08984030f75)) (q (w 0x30a3ddc1c505c9 0x44c42c4adb806e 0x44e00880150016 0x2ba64ba82851875) (w 0x311239bc4b70e6d 0x2dbe50b8289022e 0x261a5c8c40317cd 0x17bc5c844bd897a)))) (q (q (q (w 0x93435549878d66 0x2cec10385ac9737 0x1b9c36e88d10ac2 0x11b4269858f14e6) (w 0x1c141978a44840f 0x19d433c86dd11a2 0x7b4280822113e2 0x12dc36581310942)) (q (w 0x2ab417c87371432 0x1c341aa834f09aa 0x12f435684d31736 0x44c17b83490b4e) (w 0x94c357853105fa 0x1b5c40488ea865f 0x2ab41778577065e 0x1ab41aa834f09aa))) (q (q (w 0xbdc1a485a7097a 0xa0429882fd0226 0x2e6c38682530d5e 0x1b5c2bc832e8ac3) (w 0x1ab42b086b3040e 0xbf429885a7097a 0xd3c26a8aad05ee 0x1c3408983550692)) (q (w 0x5b404842079736 0xaa43598b030b32 0x31544728b8b088a 0xfbc36088ef0cfa) (w 0x94c12086af0d96 0xbf429884070df2 0xc5c38682fb05ee 0x81c35882950dae))))) (q (q (q (w 0xd3c26a8aad1736 0xcbe08983550692 0x1b5c1978577130d 0x2ab410386b1052a) (w 0xd541a4834f09aa 0x2ab2103cb9b0226 0x100c5f384d51072 0x44c1aa8349069e)) (q (w 0x884664853a865f 0x14042018be70756 0x12dc36581310942 0x1b5c2bc87371432) (w 0x12f435684d3065e 0xbdc17e85310d62 0xd241a784d505f2 0x81c2af811306aa))) (q (w 0x81c14a87b0840f 0xd3c26a8aad1736 0x2e4408983550692 0x44c1a4834f06aa) (w 0x140c24842078d56 0x81e1038858865f 0x1f7c59f1095 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1139537711398584407),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(13,18790686725),(15,12102523333613684621382),(17,1477219162093846533),(21,98967322140813),(22,68916889231285583149793437),(23,140754468380829),(24,69217054412140212074381445),(26,292764214429294599),(32,9076843046387410083975),(35,13825794191),(42,153933305749511),(48,578524555094182224912445523076310490021892),(54,108313439240333),(72,5071211535724672334564730135298228),(75,631424381959787246838919766185),(76,75868175800576053846638739),(83,16644251744),(89,990907379897245829),(95,8117535719683770228744),(102,756683909819277361),(106,22951944211),(107,4685909879624235917343),(112,139103523110999),(114,66498963579883003948712076),(119,1288056434617212954),(123,5801467372029653294544076086067214),(124,4868332964280174423327107244474504),(130,51177428023221085793878941840464576518),(131,77078356160951919358484642),(132,1441221704109490207),(133,277332120402588641210264829996),(134,1139543212245418147),(136,140204243116195),(137,1335409),(141,6247229765882061438279230744051718),(142,1315106070263537668),(149,810742502202318980),(150,210015244214327),(151,1026919682631049348),(156,1324087980348203014),(157,6198678019249761853469),(166,819750800968704134),(174,122113314269304002955452469),(177,51510140682738183577860897397419638814),(180,391848905266143257),(183,572013783363887159),(185,28253675607),(186,102266259734690),(191,11363685274753373192237),(192,126034501461787381667758092),(194,874016801191287238682191536137),(197,71335183677961894102368397),(198,1067452079008948356),(205,114859759342597481028878381),(217,837769598330101906),(218,609136625549358428175966994566),(221,131957436235919),(231,876630),(233,15100739608),(237,1116998822943662096),(238,633901773564567400001813487778),(239,68457533957671618096152682156290940934),(244,8855301943827497287845),(257,1144052860663316666),(259,80273342496881),(265,586852495510501534785890320563),(266,16644841496),(270,11437445232199360462895),(274,14094708658021262041135),(277,8781695141206178652343),(293,1253428),(295,3121461),(298,1253440),(302,76473081297118850762317849),(305,1711436584052031547),(307,292764214429392915),(309,391858252255797268),(311,9408884439714182652111),(327,869298643609600157),(330,1139547610426015831),(334,9445872508950931841197),(336,1148554810351706214),(338,105565935550637),(339,1843224),(354,9408965508355497582782),(355,633902378470253114877692625053),(356,1148524020670759074),(357,77380144799411771899764896),(359,17614238568165740544017971682778382365),(372,20771337592410081520240230993746149422),(375,80273342496835),(376,1459221259950268420),(377,136902151045174),(378,119687825583426245512011807),(379,887298196832829572),(380,896305396087570564),(381,950348591616016516),(382,124804368744580),(386,12027736550504854511622),(391,125358017388676),(398,13208377720165559361615),(399,56630687752199),(400,13503584177088541343790),(405,9187550532977523703905),(406,126457663250566),(407,13208440776058034995287),(409,114855037223830736656498795),(412,99140034721629315506159624),(418,15053020595190753755202),(420,923326993851793540),(422,9445881521099197178046),(423,932334193106534532),(425,1720444884227842110),(426,986377388634980484),(427,1116978473051824149),(428,119860593524899),(435,9445881522749269713084),(442,9445881522749135503548),(448,77380661434351570652512413),(449,74357830281905344760897734),(450,136347965382711),(451,69826572509271),(452,126457864577158),(461,15385147558008279416877),(468,13577312605488041173069),(480,2213847999418284015624),(481,131956429430928),(482,1071984270166769830),(483,136901480054836),(485,22951944199),(489,1148538315932745878),(492,594278926303732231058777817224),(496,77380661420846272550281435),(501,270246217768968212),(503,1148553160078090418),(507,14966907031),(512,572004986130014263),(542,77380144799411770892746909),(547,76473450434700800018325649),(554,1153060609606557853),(556,1139532215585505332),(563,125908712800453),(564,1855518784631529503),(568,15436906723),(570,111225344823614089892069413),(573,1603338098971279396),(574,13134568224771730079753),(576,7932987261437885997188),(583,20736843796),(584,1612349146651181143),(585,1612345298024652847),(586,188024743452742),(589,616568497283720817802066059390),(590,14130768977492395434037),(594,1148557009912176828),(596,77380587629366377950445736),(612,270245118056013844),(613,806177322205126676),(614,3984951637365066612804),(615,279807395833728110513388732462),(618,118207298977924),(619,69824827285535),(622,1603350193599430733),(625,277331515939669825596911108140),(626,307042076882518952194490089516),(631,15101247574),(637,1080994217999302828),(638,1135039063399170220),(639,1135037413527748780),(643,279808000370424893023302664236),(649,13503521126143398363182),(650,13503584176538181550126),(651,1823994134176776196),(662,1080995317645164718),(663,1144046262788145326),(665,76473745654672370307825840),(667,1585329198691262513),(668,812186593374793230410742022193),(670,1657421977235603564),(671,15680241429891399680048),(672,13577312588992816218159),(689,446468079719961639672241948649216935002116),(691,77078171625950591051014313),(694,1130507972356915350),(695,77380587593326033643094178),(709,1144050652378095703),(715,9335174030110903541857),(721,9076816018191502762162),(722,100067639189659),(727,114859316620739711664037924),(731,292764215905853465),(734,626472622134718654160500687036),(736,945896811412547764048678731839),(737,1720444884026351671),(750,1153061708313116862),(751,1144046262788087982),(758,1724948482110242871),(759,572019281996030039),(765,270246217769000985),(768,43985162936328),(771,572017631654584375),(773,572025877991792695),(774,1121527164602982598),(776,1769950938648330244),(777,1787965337157812228),(778,633901471333153050184327233708),(779,1751958533056086060),(780,1769972931565568044),(781,3547417),(782,1842008532686258180),(783,7748447747163028619411),(784,15385147558008749203476),(785,9076816018191838306482),(786,463918595073040422),(787,3514697),(788,1445717610041311280),(789,8855256863844919197750),(790,3318029),(791,3350799),(792,3252501),(793,19949194611137382822494212),(796,3449113),(798,3514649),(799,572004985794388021),(802,544759510679549845812714553484),(803,3514655),(804,3547423),(807,3252519),(808,89168609670513698986409990),(809,262472305979671133941301526556),(810,487322567291523635773375323645597236953154),(811,1783483730447679532),(812,307041169708493860410606764060),(813,16711483478),(814,1842030525603495980),(815,14942340130748496445506),(818,11252991316006586122306),(820,1265544484197122068),(821,141295700901952),(824,3547445),(825,15385071001762416197637),(827,3449143),(830,3547447),(831,1117010917370028164),(832,80273342496875),(838,3547457),(839,1720444885033402430),(840,3252549),(841,3318085),(843,3318087),(846,3023177),(847,3481929),(848,1040433780048076967),(850,391846156487073817),(851,3318109),(852,14610298737421724516418),(855,864771401797632064),(856,1134987379439861884),(857,1143994578694602878),(858,1080944183911415920),(859,2398324453952106733576),(861,3449175),(863,3514711),(866,2515281262251981717995589676318748),(867,963850593599782998),(869,819735405523927094),(874,114852565098909483380736049),(875,1035908187637710950),(878,3416421),(879,3449189),(882,3383655),(884,3449191),(885,3481959),(888,4169428084752466501714),(889,9187519006130528878756),(890,27716804695),(892,684627416702812184),(898,3481969),(899,1008886589873487968),(901,4169459609948045951024),(903,657604719426961424),(904,1139516821281816738),(905,1134992872366907445),(906,1008928926910300366),(908,22079021064),(909,136354073264332),(914,15238595941778422685775),(915,1396151622304153631),(919,8560329705973257527462),(924,12618969110135272095799),(926,1143993478645227529),(927,72846488535441619373424808),(929,8781695141208258961583),(930,1335320),(934,77380587593330983257620649),(935,4685864846376405737503),(936,1008876141962518583),(940,1544803399852982332),(941,16711483416),(947,106394917944551474315264097),(948,1076422440597069904),(953,77380144857964065217847501),(960,1153061709319733421),(962,508960090381402120),(963,3210048756537197240351),(967,1491011),(976,1148557009173881015),(978,633901773933556344464017268898),(980,1148554810352263394),(981,123160269340877),(982,9445872508950931800237),(985,77380587633869427754893516),(986,1860034479222349855),(988,1139543210634780829),(989,1441214007528095761),(990,138554573168781),(991,80273342496854),(992,9408979014204631015586),(993,1711436585126076507),(994,42374254151909295790141008244739932350),(995,1035926876180766772),(996,38552236797052796731534861818641326246),(998,9408961006405741690977),(1000,139104865722574),(1001,292768064330940464),(1002,9224493560170953719986),(1003,1085495069048594558),(1008,60480052543575),(1014,1657386792527700016),(1022,1788117074393448452),(1028,227056064061522),(1034,56630687506452),(1035,1144014365272825887),(1041,126457663250575),(1047,1396151622304178207),(1052,62129319977047),(1058,51177813418727112107920468847133605894),(1060,279256165937225748),(1063,1022615853111018776673693253695),(1064,1477242806694608904),(1066,631419243951253386574278500514),(1068,136349240836228),(1070,9445881522749001294014),(1072,123323420617485105863606301),(1077,17614096554156082120614521895129235460),(1082,136904499298400),(1085,1720444884832018511),(1088,9445818464106941358256),(1093,13135667103081949831245),(1099,136901412175926),(1101,130307430326419),(1103,2271793298505211346584496205070345),(1105,123323420671532150286983234),(1112,1441187618913443871),(1113,188023401275474),(1114,76473782579684604398510133),(1115,508960090381033492),(1116,18858385500),(1117,210015244755006),(1118,1400689311489646623),(1119,34156213174253781957345348),(1120,27716673606),(1121,47833453633556),(1122,47833453633544),(1123,3383639),(1124,1544778657351016455),(1125,3383607),(1126,154485544902694),(1127,279253417023709204),(1128,3416445),(1129,563012082338471996),(1130,65894242622850078675615876),(1131,563017030409396301),(1132,1071984270166614182),(1133,3210026233039891406868),(1134,47834258939921),(1135,194072325636151),(1136,188574767497271),(1137,22951944243),(1138,170428463505461),(1139,1153061709319864540),(1140,3383679),(1142,11363464594523139842073),(1143,3800421128089433776153),(1144,12886155328),(1145,1148557009912430812),(1146,123314344747334449559617602),(1147,1148557007965921468),(1148,4612235516959917588540),(1149,2941271),(1150,2271904730338006202848682145497134),(1151,1148557009912299708),(1152,1148557007965921461),(1153,188023401275443),(1154,3137889),(1155,25703489616),(1156,4686035998006323879967),(1157,1603336998251692068),(1158,53332488708183),(1159,436899747228958790),(1160,3514721),(1161,2892097),(1162,4685909887870908629023),(1163,1445688469291941924),(1164,524312),(1165,103374595022295089096876063),(1166,4686022481711024578591),(1167,2892085),(1168,154485075099686),(1169,1720444884831707191),(1170,3137857),(1171,5838675975),(1172,1400655222267109407),(1173,631425893781198609268715413649),(1174,170978420703280),(1175,27649646672),(1176,262470492037476332793191841836),(1177,9408924976506190790818),(1178,123624508162562818603950086),(1179,881516675298209404272649977860),(1180,479170744036687511012086748975743252226077),(1181,29058342920),(1182,3416373),(1183,193520556679197),(1184,66497856748212035271245852),(1185,1148522920622260386),(1186,572025876515258399),(1187,210015244476478),(1188,9335052421375286984858),(1189,1819512527466643500),(1190,140204712927420),(1191,9445872513899069612189),(1192,77380144857964063808397509),(1193,3579082729298489434143),(1194,292768064666525749),(1195,311994441502579288907440308268),(1196,3121509),(1197,1391681012522254396),(1198,3579060207452061884447),(1199,226503757905980),(1200,1157562001888608368),(1201,4612235510912603635741),(1202,1108009767845454002),(1203,136351656697943),(1204,1711436585125765173),(1205,1441221704109391903),(1206,3449161),(1207,53331683213320),(1208,436899746759098376),(1209,33853833920188962826453008),(1210,122113314206249757130063927),(1211,136899398647832),(1212,9445881522749001547998),(1213,74356280566225577106915463),(1214,11806425149670295044141),(1215,1477242806694625348),(1216,27649777761),(1217,562980193548083225),(1218,626473226597592412882832957588),(1220,1139514621721690274),(1221,28790497360),(1222,1878069772278267964),(1223,563017030140919868),(1224,4612235510914415722556),(1225,20871651408),(1226,76171182117838041390874757),(1227,1387141674270367780),(1228,1441221704109449264),(1229,1396149973036736550),(1230,1139514621251829917),(1231,4685909891720206098463),(1232,9224412492627606724791),(1233,27918082140),(1234,15100772380),(1235,2810167),(1236,4686035974915572940831),(1237,23623245921),(1238,4612172460519632535612),(1239,194068164886588),(1240,436899745752399932),(1241,9445602257235134111805),(1242,2398355985748044693540),(1243,2398355985748044693524),(1244,193521630584924),(1245,114861087508179586625601596),(1246,9445818464106941382829),(1247,121502545141830),(1248,53332488675398),(1249,2398324448454548594696),(1250,15089733919008555704326),(1251,9408970004258610659534),(1252,633901471333153050184327495884),(1253,1148555905367113890),(1254,4612235516959917514800),(1255,391858251249369126),(1256,391851654179627046),(1257,15534018544541993476103),(1258,23690141766),(1259,435607954930828453739312737378324975919110),(1260,4169450602750603296816),(1261,292766964349345800),(1262,53332153073734),(1263,2531609),(1264,11806479219254303899693),(1265,1720444885033033759),(1266,170428463505427),(1267,360326454774497288),(1268,227057674494007),(1269,9335097462319832473764),(1270,4685765762786892619796),(1271,22952075351),(1273,1860047126156468294),(1274,1261037034399662085),(1275,21542150164),(1276,292768063860973588),(1277,1396151622304055327),(1278,9445881522749001547966),(1279,117661570228358),(1280,1108009767241474203),(1281,28791414881),(1282,72241877799447149084442760),(1283,153935184863237),(1284,1044961022799282309),(1285,188022327394355),(1286,1044961022799651021),(1287,62870636653085369849487502),(1288,1126035161940942995),(1289,1031432627436011654),(1290,138555176706172),(1291,14020088513050473570349),(1292,75264155684703894810968198),(1293,26297162157932335384117286),(1294,1477242804882251784),(1295,136905304703072),(1296,138555176222816),(1297,292768064330924070),(1298,32040297616812779986280454),(1299,8560320698774472663204),(1300,292766964349345812),(1301,1441220604597764125),(1302,1121523316177813670),(1303,1607853794636169276),(1304,1720444884831576111),(1305,77380661434360918649176254),(1306,227056064061478),(1307,14942159953224739758086),(1308,1153060608667295932),(1309,14020088513050473963580),(1310,9076870067985174544455),(1311,72544109497576526230200526),(1312,9445872513900143747260),(1313,1080981565830127687),(1315,9445881518900173889726),(1316,124809201172684),(1317,572017630178164784),(1318,15089914069593136472110),(1319,1612345298225864751),(1320,1612345298226176038),(1321,77078097884015240020369570),(1322,6494006103054195196039),(1323,15101075639),(1324,70126147164342885991891080),(1325,633902378211998707192077582498),(1326,1130533264211607716),(1327,9408956492909435797708),(1328,1860056472005304382),(1329,2150098845719558013830938960642052),(1330,2150098845719558013830939430526982),(1331,1720444884026318879),(1332,1441187619047645213),(1333,508967238280945744),(1334,1148554809681158351),(1335,136347965202495),(1336,348491518001453017728087931902485425717404),(1338,53199119357155448965939336),(1339,215421516510004265364960280601),(1340,238048428417050),(1341,208924121587772),(1342,1148550411634647175),(1343,9408979023553701462238),(1344,170427993694255),(1345,990910128676315293),(1346,14020088501504192159789),(1347,77380661380308928101482672),(1348,1603340847884836932),(1349,168797668150216573936684183442075429158916),(1350,77380587498732848476881044),(1351,141304224686144),(1352,157233451491359),(1353,14905541226988472623148),(1354,120960709066900),(1355,1843368),(1356,1441221708136063035),(1357,1477234009393643528),(1358,108312969494662),(1359,1441220604597854239),(1360,8855473088856519794752),(1361,1117024657506885719),(1362,1148557009375428796),(1363,1117024664419295319),(1364,6509764625),(1365,8892375605650314944687),(1366,981902380337037398),(1367,9408947493957323702462),(1368,1116978477883990077),(1369,1589806406280986655),(1370,1148557009912447198),(1371,1108007568553853078),(1372,292768064666279956),(1373,194072326029374),(1374,1139547059999326365),(1375,76473265944715673285705885),(1376,77078097884006443927306402),(1377,43985028718600),(1378,391846156487041044),(1379,2398355981899552555037),(1380,61146779985817524438604509915531132972),(1381,981897982156251301),(1382,572025878663102524),(1383,11363649242107861958661),(1384,9150157071043290169397),(1385,9408979015306290380975),(1386,2941239),(1387,616566985794377865346520776836),(1388,13577366650332836921392),(1389,1261029337818365959),(1390,235853633560605),(1391,9076798001593969721415),(1392,18858385488),(1393,292768064666525746),(1394,37782510824074426181738525),(1395,553978492455714871),(1396,1000352270420351415916228501559),(1397,69823350890544),(1398,77077913344508114605703313),(1399,210015244755054),(1400,66498484090639526938181777),(1401,1153061709319905485),(1402,572017630178050079),(1403,18790686727),(1404,108210667235642776568184879),(1405,136343804436535),(1406,130307430326404),(1407,1139543212379906212),(1408,812187196989031197201966596121),(1410,9150157071043290112029),(1411,391851654045212697),(1412,14020088513050138124341),(1413,23623114769),(1414,436899747228794935),(1415,77380661434355418943291554),(1416,9335178533710866424028),(1417,9445872513900143747292),(1418,22952239191),(1419,9408924972108614082722),(1420,563003285909954620),(1421,122106193763037305243148341),(1422,1612350795918622799),(1423,14093884491596093202463),(1424,563003285909987388),(1425,9335178527112722612397),(1426,8892375604550803300525),(1427,1108013067185864867),(1428,180326148710470),(1429,1121526065091354820),(1430,9187519006128649724039),(1431,27716968535),(1432,140204712665245),(1433,1121527164602982497),(1434,846783026726225685025485504516),(1435,495452590436966470),(1436,1148557009912316094),(1438,68725987041367),(1439,14020966716625669070893),(1440,9224480049372071608498),(1441,153935184896025),(1442,18790686737),(1443,188574767521847),(1444,227054990057510),(1445,9445881516150320775343),(1446,22951944259),(1447,1148557009375502524),(1448,609136020754357694537386868870),(1449,9445881521099398504670),(1450,9445881514501254799550),(1451,1153060608667033757),(1452,1761443),(1453,1139548160517439645),(1454,188022327394323),(1455,136905774579814),(1456,4685909894467978453023),(1457,188023401275411),(1458,1612356293946564646),(1459,1396185707164639263),(1460,77379554490089513994952861),(1461,1080994217999245484),(1462,1441187618577842207),(1463,114859316620751259287593005),(1464,292764215704543258),(1465,9335137996365948010660),(1466,71637304344289428509073540),(1467,77380144857964063808102545),(1468,1387141674270367764),(1469,1121531562716618915),(1470,279253416822431770),(1471,9445746397715199426717),(1472,77380661380311127192035536),(1473,77380144857966262831538351),(1474,4612194980717128286268),(1475,1040457421158686884),(1476,22951944271),(1478,1135039063399170237),(1479,2695489),(1481,572017632325795902),(1482,62871706577752443885592712),(1483,72845344589573134576918664),(1484,9445818463007429746864),(1489,7932955736241568268438),(1490,1148557009375502556),(1491,1148557009039925468),(1492,140204713017569),(1493,1148550411634647206),(1494,1441220604597878837),(1495,9408979012556504359090),(1498,9408924972660920205478),(1499,126457663250599),(1501,1396277519539691539),(1505,227054990114871),(1506,77380587633858430155210914),(1507,14094852773211485511735),(1509,563017030140698653),(1510,56630687506440),(1511,139103053660188),(1512,1387199398966370354),(1513,70126220951341721758015622),(1514,138003474841748),(1516,1585335794821365789),(1517,193520556802065),(1518,4990064567963310287404147288637574),(1521,11807060257823269552159),(1524,1657386790648406055),(1525,4686022496006085288016),(1527,153948272066585),(1528,124809335308436),(1529,23623114829),(1530,2150175605558518084890695901233196),(1531,16643702808),(1532,704536),(1533,136905304703000),(1535,30830043577577798159613956),(1536,77378373754336014173970577),(1541,77078245444448234050519202),(1542,193528878342224),(1546,9076870068535266394247),(1548,14020088513049668362285),(1549,309519165997544756919495245870),(1551,1612349146651090995),(1552,9408965514403885097150),(1553,13577312604387119996945),(1555,11363649248705133256724),(1556,1711436585125814331),(1557,74357498236005667501957255),(1558,123315119627687931564097602),(1559,1148550411634647238),(1560,9408695262138332397718),(1561,14610298723676822274079),(1562,66497561474192870334038068),(1563,1085497268072390852),(1564,11806335077677747380245),(1565,14905446628856175190060),(1567,1035947774888738918),(1569,14020088505352482988085),(1571,11806208975238779478053),(1572,14905446628856040955950),(1574,1040457421158785193),(1579,77380587552798587014054061),(1580,11363649248705133297709),(1582,1324114369768120326),(1585,628947897750361596845895303334),(1587,428359293447726618612752400430),(1588,9335097462319832473769),(1589,136349105725449),(1590,74357830281905344559308966),(1591,1117016417277452433),(1592,1139536611148849264),(1594,623994323909329235073576566948),(1595,1824032070549258244),(1596,5050929127934815293999836757803145),(1597,508942496181723153),(1599,508945242477723665),(1600,1148554259522642124),(1601,1441214007528095789),(1603,9445872513895646904477),(1604,5192928284428645743144262272819362),(1608,851279296895164548),(1617,77078356138405333248000157),(1618,810742502202318983),(1619,71335183677961894102442152),(1620,15238055566999756136503),(1623,2150098845719558045365482201071620),(1628,122113314206249757130080309),(1630,9408884439714383716527),(1631,22951977047),(1633,77380587593326032367927453),(1634,15101067328),(1637,391848905870336048),(1638,123616834497173789994262572),(1639,15089945617330784911409),(1640,1153060608063275196),(1641,1843230),(1643,238718270457454612),(1644,23689633812),(1645,53331682861076),(1646,16711483488),(1647,139103053660328),(1649,136901412257846),(1650,9408979015305954599074),(1654,1139536614974398628),(1656,71939646596769812619509894),(1658,1010193228122421061514877747227),(1660,1044962122512277637),(1663,631423775873356776761120276630),(1664,1396252228289224757),(1665,170982581944382),(1666,292766964819337247),(1667,860217768954503188)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720876,get4 s2720876 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720876 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25144568097090d 0x10c193815b037e 0x96c4558bd3028a 0x20f405d846f0002) (w 0x159c626409790de 0x96c26b88ac84b7 0x21bc04b8233104e 0x12c43f840978fe2)) (q (w 0x186c4eb4097812e 0x27c308425b8d1a 0x27944728632897b 0x2be22b0c21b0f1e) (w 0x16ba249c46d0926 0x20422b3c93d11a2 0x118a2d7c8ad049a 0xe0a308c3a5084a))) (q (q (w 0x16bc3fa43838646 0x2241c780808b5f 0xf0614583c0871f 0x1aae4dc85670d9d) (w 0x1ab64cb89df0189 0x12e4373c4e90905 0x1cde14089b48e1b 0x1ec6415881703da)) (q (w 0x335a425c4071159 0xe7c4ee48eb83da 0x4dc49080c4928b 0x67424b492180ae) (w 0x19e43e9855b0dd6 0x4d410e82b11436 0x27c0528cae843b 0xc5c4908cd7043a)))) (q (q (q (w 0x20e4441449783da 0x205c24b89548fa7 0x444982411056 0x217c45083fd10e6) (w 0x125e3b18205022a 0x22b424b82531081 0x125e3cf884b0fea 0x6c06a82bf17fd)) (q (w 0x1ec240bcbc31692 0x21043cf81150482 0x22b424b88af04a6 0x1cba24bc5af0fea) (w 0x25407145af88de 0x1054068479f811e 0x136c2d840d181da 0x1540e4428d851a))) (q (q (w 0x252c30c85170cc6 0x15617282e10332 0x1bca0ccc35d05e1 0x126c30642f188de) (w 0x26da1aec46f16be 0x2a1a20ac1ed0146 0x2b9c47c449b8be2 0x100c41c88008c1b)) (q (w 0x1bcc14a88048de7 0x11b459b46f3901e 0x101c00088050f8e 0x178c2bb89fd0a02) (w 0x200c1fe87ff101e 0x1fe446084688f63 0xb24139878b0fee 0x1e9c3c085b91286))))) (q (q (q (q (w 0x43e389bf0b32 0x178c20184071002 0x1ec440783fd0ffe 0x16fc3798c3488d3) (w 0xff43ff846908e6 0x12e45388a408f63 0x21743e086f31016 0x1e9c3d8844508b2)) (q (w 0x203c2f185990aee 0x116623483fd0ffe 0x1fe2234c9110dc1 0x1fdc402825302de) (w 0x203c3ec8241052a 0x1ffa14ac4591022 0xa5614a845987fa 0xcaa370c3af1585))) (q (q (w 0x2032379c577148e 0x17b445d47a784a6 0x1e9e3d387d88bdb 0x7460e8871103b9) (w 0x30da0eec5810705 0x118a1c1c46709d2 0x15c309471199b2 0x29f44ff47b180b2)) (q (w 0x17cc5a94803985e 0x7462ff81d0900b 0x1f062be87c110b9 0x212e2f4857d1911) (w 0x29fa3e0c5e90f81 0x79c60049878afa 0x147c2298986936b 0x77625681dc930f)))) (q (q (q (w 0x2bca2e0c5c10b89 0xe418245c58bca 0x2b0201cc337067e 0x17fc2b743058afa) (w 0xc361868a94866f 0xba219fc3c306f1 0x2a7c17182e5056e 0x2f140dc89788adf)) (q (w 0x11824dbc5990bb6 0x17944db49bf873e 0x24ce4998c0a93e3 0x26ea0dbc1b700f5) (w 0x1c044ddc6dd11a2 0x14ba380c4d30a76 0x12c46344a1b8372 0x95c3b04a4188de))) (q (q (w 0x29425e4a458fe6 0x28c1458ac4897b 0x1d4c0518774948f 0x1956246865494e3) (w 0x29ce15b82ad0c2d 0x187a1ebc3d70b45 0x6e4118422d845a 0x6e62c181490e86)) (q (w 0xe4c2d1c0b713fd 0x3c39784a30462 0x7dc1e8857504da 0x8b230fc58308de) (w 0xf44500861f015a 0x862116c46f0b06 0x12140c7861f815a 0x11bc0a48175024e)))))) (q (q (q (q (q (w 0x1d0e116801503ee 0x174c24284eb1435 0x8c42ba8175042e 0x7dc04780930372) (w 0x1cbc1c9822d002a 0x160c23787430946 0x12140c782188127 0x168c0dc418f824e)) (q (w 0xe4c049818f02ea 0x8b43a1872f0946 0x11bc2c1800f002a 0x1b9c009409383ee) (w 0x9b42ba83cf08ce 0x127c4ff804d0462 0x2aac592817503ee 0x146c2c18b2708de))) (q (q (w 0x52c0948858842f 0x121c50482f6845b 0x9b411b822c84db 0x24c10b84a70296) (w 0x85e2c18b2708de 0x52c17c812904d9 0x24c23784a30942 0x1ad2116c583164e)) (q (w 0x9b40948207840e 0x63c1ee8486893f 0x174c4a18575024e 0x1340dc82310bbe) (w 0x11bc24f814b0e5e 0x160c593809303ee 0x8dc42c4127845a 0x8b410b8126831f)))) (q (q (q (w 0x9b4094818e824f 0x1f3a049c46f0126 0x30aa049c093046e 0x24c094c5830652) (w 0x1f2a049c46f024e 0x12bc3f841278226 0x25c3cd418f8962 0x63c04940978ebe)) (q (w 0x80c1a8852e8127 0x7de22085ba8373 0x80e29283ef0025 0x29046768c9103ed) (w 0x11bc2c182311286 0x13cc2cc814b0126 0x8b62378cec842f 0x21520fbc59903ed))) (q (q (w 0x8b40fb8c910312 0x7f4279809308de 0x10220c4c013042e 0x2d405c8a2d1752) (w 0x52c2798189009a 0x63c25340b58026 0x6260a5846f0b06 0x203441e8ac70efd)) (q (w 0x62410341f78552 0x85e23384828313 0x1264293817509ee 0x15b411885d903fa) (w 0x11bc2c182cd0bea 0x48467f8174845b 0x160c2588b87197a 0x8b4049846704be))))) (q (q (q (q (w 0x100c0a58013009a 0x8b61038189024e 0x119c178818d1655 0x24c11684090482) (w 0x63610381890652 0x183c3d581f70bb9 0x1a142b388aa83ef 0x1db2116c71305c2)) (q (w 0x8b4407880112c6 0x17742ac82a9107a 0xde420e87ab03ee 0x8ec040860f0786) (w 0x32620284070192 0x32422180f9067d 0x60c27b84830932 0x11bc08a802b0256))) (q (q (w 0x49c05a80130126 0x62402480430652 0x6342028467040e 0x15b411d87c48057) (w 0x121c27b84991286 0x101c202802b0912 0x52c237858308ce 0x13409380b50026)) (q (w 0x8fc0c682070312 0x2dd4178402b831a 0x12bc2378467042e 0xddc1b98b2a816b) (w 0x3e6257835c8193 0x88a0c1c0fd15d9 0x18c430980a915b6 0x118420f8bf48153)))) (q (q (q (w 0x24c20c4cbf308be 0x317411041f78c22 0x11ac51e422d843e 0xb7c0be85ac8477) (w 0x694577425f850a 0x10dc38d41a59176 0x44c638426d885e 0xa8615081268227)) (q (w 0x49a166c7d7024d 0x12c467c410d821a 0x3e624680f885bf 0x1e9219fc43f088d) (w 0x130c27241138226 0xc6057803086a3 0x2512085c4c50215 0x2d343fe435d8626))) (q (q (w 0xf761af86c48787 0x24da1f7c05b0dc1 0x130c199442f969a 0x17c42cf83e08667) (w 0x15fc4a18a5a87c3 0x111e4a889c8887f 0x15a44e581a90945 0x17d45b441a98af6)) (q (w 0x128600682068933 0x12c661686fd0b81 0x13964f189250211 0x13c603584f106f1) (w 0x2d4227bc17908f1 0x159e2c2800f016e 0x14ea2d1c28b11d9 0x26745ad435186a2))))))) (q (q (q (q (q (q (w 0xcf40cc833a8b83 0xcee159879c8333 0x1bca0dac9ff0369 0x1e722e9c5eb0a32) (w 0x17cc54344d789ae 0x1ad620388aa8c63 0x13fa362c4451505 0x2a6a0c8c19106ee)) (q (w 0x7cc57144ff8626 0x24d445146e184f2 0x1a2c09986e79222 0x4ce0e082e31446) (w 0x2a2373c6e70d15 0x19f430d89e50036 0x197414388a30db2 0x1b844f082e10cae))) (q (q (w 0x1e9c3fc87f70266 0x2a640387fb052a 0x1a0c34389d30dcd 0xa543fd88070152) (w 0x231c39c40a98fee 0xb6c4ec41339196 0x26e436788d10b62 0xa1403046e78756)) (q (w 0x2ba42d8862d0cbe 0x1b4c346825b11a2 0xeac4dc86d90d9e 0x2d1415882ab1836) (w 0x18606280570036 0x18421480d50c65 0x304062801b00ae 0x1fec40386bb0c72)))) (q (q (q (w 0x200414a8b3d06ba 0x1863d387f90806 0x2ba44dc84250cbd 0x1c9212dc6870da2) (w 0x18b6341868b1222 0x197e36785571319 0x200a389c2b505c1 0x9043fb472f94da)) (q (w 0x10a45ae86328e73 0x314373833100ae 0x18e403080c10036 0xac412d8c1b0d76) (w 0x2a41ae8b3d0556 0xa543fd88070436 0x1e9c3fc84031002 0x1f641fe87ff0e72))) (q (q (w 0x1d9a030c4070e92 0x332c5e181bf0d9a 0x17ac28c85d30552 0xf1c3fb860b1022) (w 0x100c40082950ffe 0x202c25987a70ff2 0x243a030c06107fa 0x29dc3fb40a98792)) (q (w 0x27043ec84290482 0x100c40082950ff6 0x1d243c587a70ff2 0x116403084070f8e) (w 0x5d44e589a080c3 0xcc62cc860e852b 0x1c6038808d01e1 0x109422e83610b55))))) (q (q (q (q (w 0xf1e20f88fc86c3 0x208a030c0611019 0x101c4374395872a 0xb2e22782ca88b3) (w 0x1822d5cbd508a9 0x12b459242998532 0x167c2ed46e788de 0x231c21747398af6)) (q (w 0x238c57147438dba 0x26bc4dc4749968e 0x1db603180828ecf 0x81a3c5c45314bd) (w 0x329a3d2c0af0156 0x146407c45458a8a 0x1e9e45e8b6681f3 0x81a3e2c48f0b45))) (q (q (w 0x38a3e3c0b9016e 0x1912068c29b01a2 0x106413883e71136 0x199a071c0eb0ad6) (w 0x31d417842719182 0x4ac257846f0c8b 0x412687da8f97 0x1f5e20383fd1032)) (q (w 0xd7449380a510d5 0x26b420f87d999b6 0x1e3c41283ab11a6 0x204c03082811042) (w 0x2bba3fbc4d11052 0x1ea4415858f093a 0x20a440984d10fee 0x282c105449d80c2)))) (q (q (q (w 0x1cb439486710d76 0x3e431546bb95de 0x28b418886bb1056 0x12742428115029e) (w 0x204c12680610502 0xff43a5881904a6 0x14043eb8829080e 0x12bc2378ce30656)) (q (w 0xf7c4a040f98fb6 0x23e04780951796 0xf8c1ed80991421 0x163c484808f1596) (w 0x62c24b8a9d06d2 0x15e424285530e7e 0x1514030851b0f52 0x11bc19580930482))) (q (q (w 0xf5c00b408f895e 0x13ac27481751426 0x146c5558579011e 0x23e257846f0656) (w 0x125c07586bb0ee9 0x121439f818b022a 0x106447c896309a2 0xf6c2338b410b1a)) (q (w 0xc4415483e307be 0x4a4596804d0462 0x14042bc808f0296 0x904140851b0f52) (w 0x184257846f0656 0x5d2047c5890126 0x1c34275800d12ca 0x15e40478b2b15ae)))))) (q (q (q (q (q (w 0xcac120851b1556 0x23e04984af08de 0x4a435d89090f21 0x121454e8115092e) (w 0x28b427583110906 0x7fc0fe822702ea 0x2aac3d48501011e 0x12bc237832b0502)) (q (w 0x15e45bd809300c2 0x1f8a047ca15095e 0x256257846f0252 0x266106809f0235) (w 0xa0423987df04e2 0x4a6120875a81d7 0x167c53680b5002d 0x11bc2bc8a110372))) (q (q (w 0x24c3e5816702ca 0x7ac07587f28297 0x177c0c6834b0406 0x2cb419380950622) (w 0x5dc0a582070066 0x4a405d87cb02ca 0x24c03085790482 0x23c257846f0656)) (q (w 0xb942ac8916812b 0x3343f98281139a 0xbc4092811509a2 0xc2c595809300c2) (w 0xbc409287ef012a 0x33604a808f0616 0x7a406680470105 0xff44ff84a70292)))) (q (q (q (w 0x28fc1788125004e 0x15e41a380c90616 0xb6422d84af08de 0x9e04a8007011e) (w 0x2652023c38d0779 0x23c257846f004e 0x9043f14027812a 0xff404980270002)) (q (w 0x1f72013c0f9080e 0x3e411e80270482 0x23e2258738804f 0x218a013c02719b9) (w 0x13943c940958806 0x90401340c98502 0xa045c2402781f2 0x3341298812819b))) (q (q (w 0x3ae0308027103a 0x1d2c40c83ab0fb1 0x107c212840707fa 0x1e3c126806101d6) (w 0x209440d88291042 0x1a6c42840eb8482 0x16418180a50ce6 0x4a6203874a81f3)) (q (w 0x225c0a4c24d0001 0x100c12080eb080e 0x1bca0a5c7db01d7 0x3ac3f7418b8456) (w 0x6e627f8562831b 0x7c404f86690179 0xa041d587190372 0x33420f84d301f2))))) (q (q (q (q (w 0x150c66688a2817b 0x234438286d912d2 0x3e631b863b0c36 0x27c3d8835d0d51) (w 0x3e449e8c268373 0x2f40dc80c10c6e 0x134c06688d3083e 0xeac12e87f30502)) (q (w 0x1f9c3a387dd0fc6 0x3ac01387eb0fbe 0x18411e8243031a 0x2f61fe814b046e) (w 0x1f9207cc3e917f1 0x2f60758403017a 0x3ae40d82410fc9 0xd320a5c23700c1))) (q (q (w 0x6363d485190ad2 0x1f6a0f4c40301d5 0x247c0c441f184a6 0x27b415c82af020a) (w 0x18b45d641058502 0x187428b83451526 0x235c08280a5013e 0x2b3420f89270b1e)) (q (w 0x235c1e341058502 0x2bbc0d2872508be 0x244438b88e90b1e 0x4160828c190e42) (w 0x2444230839d1701 0x2eb447c868b09a2 0x20ac2f585d30552 0x12cc298848d020a)))) (q (q (q (w 0x2074410878f017a 0xa040f48129004e 0x204c3ed824d00c2 0x26fc59a41a583e2) (w 0x109408c88c71222 0x26c439b86830d16 0x20ac2e982a9175a 0x6942ac858f0b22)) (q (w 0x20843c780bd0966 0xa040f48027103a 0x204c3ed824d00c2 0x52208cc89703e2) (w 0x20a401380e1080e 0x90408cc8970232 0x8dc00087e28293 0x1fcc08c82430292))) (q (q (w 0x1f8a0d2c14907fa 0x1d1a0f8c3fd0292 0x8ae08c82430292 0x1f7c3f381050fb9) (w 0x14c4013848d0fd6 0x7c4115858f0292 0x8dc030823d034a 0x9e05e81e90232)) (q (w 0xc44082c39d13b9 0x174c4a1818b137a 0x2f408c84b30a32 0x5243fa81e903e2) (w 0x9c05e84b3059a 0x146c19183c4804f 0x9e2c48026817b 0x4665d689251175)))))))) (q (q (q (q (q (q (q (w 0x526668814118d9 0x276a0c5c1fb0c3d 0x6960df81e50e7a 0x28a445488d30371) (w 0x1e3c0df81a513b6 0x2cf414088a10436 0x27c0bc8054834b 0x2de4105801b05ca)) (q (w 0x24f431e868304b6 0x19d433d88cb0cee 0x2cf41ae821b0f1e 0x7b41408ae30556) (w 0x1b645f9893083d3 0x276c356861b02f2 0x4c40ad8053018a 0xaac0d281e90442))) (q (q (w 0xa0459e8ae30562 0x18400081ed115e 0x101c3b1835d049a 0x86c3c787f5096e) (w 0x210401384971142 0x100c44183fd10e6 0x1820d2c7f504a6 0x2e2459a41e98492)) (q (w 0x186c463881683e3 0x86c3c786d90d9a 0x17ac28c8b768457 0x12dc1ce83ab1076) (w 0x8de15286148463 0x249c115823108c1 0x9c24687350f1a 0x152115caa9034a)))) (q (q (q (w 0xb940bc865d1146 0x2444341820b14f6 0x232c49e88d10c7a 0x29404f86750cf6) (w 0xec46240558502 0x88401bcbff006e 0x255415882ab00aa 0x7b410d878f0502)) (q (w 0xda02ac0a5013e 0x29404f821b0f1e 0x145a01bc9550562 0x1a0c062897500ae) (w 0x88433d88cb0c7a 0x7b410d878f006e 0x15444e80a5013e 0x2ec102825d091a))) (q (q (w 0xaa42e988a7004e 0x8ac02a84b712aa 0x9742468027034a 0x239201bc0bb040a) (w 0x974013833b125a 0xf720bcc0bb040a 0x1e1c2308cbf06fa 0x1afc488879d12a6)) (q (w 0x5e416d88e50cf6 0x227410d878f006e 0x1234013822b00aa 0x2ec102825d0146) (w 0x81412e879c806f 0x30431a87b50176 0xa045bc4055804e 0x30431b893d00aa))))) (q (q (q (q (w 0xde1158027006e 0x18f4468868b0335 0x1b8202ac2850c6e 0x93403041798556) (w 0xde12980370337 0x1841408d050e81 0x9c126891904ae 0x29140008bf88457)) (q (w 0x3412115c24d0456 0x95c11542318502 0x90e1598ae28457 0x8062ce82010fa9) (w 0x1a840ba8a050945 0x95e2928b54849b 0x2d6101834b0169 0xbc2115c22b0eb5))) (q (q (w 0xeac4ae425b944e 0xc2e2f189b684e3 0x14da191c4450ee9 0x3446a432791be) (w 0x1b1c20082cc8657 0xb3618882f90d5e 0x128217cc1330c69 0x2e4a19dc0170026)) (q (w 0x11bc12d434d8a12 0x6340d2425b895e 0xdf601382a9056a 0xef6292845312f1) (w 0x275a1e3c19b19b9 0x1e3c342863715ee 0x1d0c31a43d78436 0x29dc3c444018c6e)))) (q (q (q (w 0x34c10d878f0fba 0x66c115802703d2 0x18220cc19b0cb6 0x4c19540b18162) (w 0x120e5e180268657 0x86c3c789390fdd 0x18f434587eb0fba 0xdf224ec61b0db2)) (q (w 0x31424e84830bd6 0x2eec5e387b1034a 0x123446588c711d2 0x8ac1e3821b0f1e) (w 0x1dac0f487dd004e 0x1ec21bec64f0832 0x18d406080c5013a 0x86c3c786a906fa))) (q (q (w 0x1dac3f580270456 0x1084486437d8832 0x1944471822c8907 0x304062809d00ae) (w 0x1b3433e861b118e 0x120c1be893f0db2 0x1e3c246876b06ba 0x8ac20c80270436)) (q (w 0x66c1fe87e3078e 0xf1e654898086fb 0x1aa420cc7b10189 0x5d429381a48907) (w 0x140401382610b86 0x127655d845e84c3 0x12942dc84130675 0x1e42209c5990bc6)))))) (q (q (q (q (q (w 0x9fc20a44a196ce 0x65c0d1870a882b 0x97425080268347 0x8ac05d837d040a) (w 0x81412e80948943 0x129611580bb06fa 0x17dc661814904b1 0x9c10d85790966)) (q (w 0xdf4102822b0176 0x19641b18b008293 0x5744dc83530d2e 0x11140a4886d0756) (w 0xb844a3877504e6 0x123441882b5082a 0x1edc2d3821b0f1e 0xdf4102825d10d2))) (q (q (w 0x52611580bb004e 0x5241a9c2530fc5 0x2444341872d094a 0x19ec465867d0d3e) (w 0x81412e84a10cf2 0x52611580bb06fa 0xdf4102825d06a5 0x1dd220ac22b0176)) (q (w 0x105441880270b6e 0x2ec1be820504ba 0xe443e444a18456 0x6c42598bb504b2) (w 0x1eac4fe87b30356 0x321c4db87810a4e 0x15e420184a1088a 0x9743db80270436)))) (q (q (q (w 0x8ac05d837d040a 0x5240d285990bc6 0x32940a64149882a 0xe4c2948a2d029e) (w 0xbc455684f50357 0xf7c21884411656 0x218c59980270436 0xdf4102825d0806)) (q (w 0xe460a4822b0176 0x814013821b0355 0xb7c0da41ab86fa 0x80a0dac46f000e) (w 0x26dc20984f304d2 0x15e40ba852f11e6 0x80e257846f18ae 0xb7e1e7859b1681))) (q (q (w 0xb7c10b84f31559 0x3c101816d0366 0x6d4095814f1432 0x86c2bc8c570356) (w 0x81412e87b7004e 0x11bc11580bb06fa 0x165c5998589095e 0x9740a4840310c6)) (q (w 0x8ac05d837d040a 0x51c3f1412b8722 0x28b40ba820105ee 0x2ccc3db83930a52) (w 0x81412e840310c6 0x282411580bb06fa 0xf6c23784af13d6 0x53e0a4812b05e2))))) (q (q (q (q (w 0xdf4102825d0fc5 0x14ba0d5c22b0176 0x6d60b682690826 0x6d43508c790499) (w 0xb7c2d289490356 0x27ac1ed814f155a 0xe44095825b05e2 0x100c4318b330b2e)) (q (w 0x1edc0a4846f095e 0x974013821b0af2 0x8ac05d837d040a 0x27d44ef8ace8257) (w 0x14445c9414980b2 0x4ae1fe812a829f 0xcea0a4c0a50291 0x33940d5c4310882))) (q (q (w 0x80646f8460836b 0x19f45b342038586 0x1e9c3c9424d8e5a 0x9c0f687c484b7) (w 0x976115837d0146 0x9a6062809f0f61 0x9c1be82310f21 0xb7e1fe812b10e2)) (q (w 0xb7c178c3531061 0x93c5bc42df87fa 0x6744a5424f8b5a 0x2dbc4b4853b0a86) (w 0x19e449e88d10e0a 0x20da1c8c4d30cea 0xf6e1be828104a6 0x186c1108af717fd)))) (q (q (q (w 0x93c391809f0cfa 0x5843f583db14f6 0x86c3c7848d098e 0xdf4013812b03da) (w 0xcd44dd41618456 0x193411686750722 0x30402b84bd0a2e 0x134c10d878f018a)) (q (w 0x28ea19ac1ed0292 0x18dc31a88d1165e 0x30404f833487bf 0x67c512433587be) (w 0x30431a88cb0442 0x7b4001809f119e 0x7b40a484008007 0xe4436e847c87bf))) (q (q (w 0x145c326822d0cea 0x30402b8209097a 0x9ec00183df018a 0x5240b083350512) (w 0x7b410d878f091a 0xdf4013822b05be 0xe4c05a400389a6 0x6cc0b28a2d18c6)) (q (w 0x4ac00387cb02ce 0x2f74007837d040a 0x11bc16f83e9095e 0x2d6013821b0af2) (w 0x12dc01b8ca9125d 0x59616f822b004e 0x3044dc84250371 0x19ec31e8911018a))))))) (q (q (q (q (q (q (w 0x2ccc05a81310442 0x2cf40b287e70fd6 0x7b410d878f0756 0xc298802706fa) (w 0x186205ac22b05be 0x23a45bc82610512 0x30431b8635127a 0x8b452c864d097a)) (q (w 0x286425180330082 0x23941108131033e 0x86c3c78579091a 0xb7c1f4837d03da) (w 0x11bc25b80270456 0xa04129883282cb 0x1912104c40306fa 0x46c4cb8177022a))) (q (q (w 0x30402b809f0412 0x19ec49e863d018a 0x86c3c781650cea 0x49c013812b03da) (w 0x337425b822b0a62 0x11bc1be8003016a 0xf6c052824e82cb 0x9c26184c702c2)) (q (w 0x21d20b0c22b06fa 0x2d466e816102ca 0x34143c940038006 0x1fcc26b8036816b) (w 0x288411582df004e 0x1fca001c12b0006 0x288416f85bf006e 0x1fca0b0c12b0456)))) (q (q (q (w 0x69431f883f04a6 0xb7c095837d02c2 0x12dc3f74161804e 0x8b20b2c0030966) (w 0x16402b83c3134e 0x14041bd8cf08413 0x274457784b10262 0x1afc01983190e56)) (q (w 0x197432b83c30c26 0xfa410d878f091a 0xd842f682c1057a 0x32a4366858f0e2e) (w 0x16b2116c0a5013e 0x30a0bfc28902fe 0x18d4246822d0412 0x5fc30c864d0cae))) (q (q (w 0x163c65487170cce 0x17b415e82c103da 0xdf412d87a70f2e 0xc01382df0456) (w 0x5fe2018161034a 0x5fc25987a70f31 0xc013837d034a 0xdc3f7417f82c2)) (q (w 0xb7c115817f0b7e 0x3a43b541a58006 0x29240c88715082e 0x1544440854b0716) (w 0x96452982e705d6 0x14643e685d30bd6 0xdc0d2872f0f52 0x86c2bc845b04ba))))) (q (q (q (q (w 0x9c1be82050176 0x16fc0b083e90256 0xb7c246817f0542 0x8da01bc1650456) (w 0x4ac10d825302a2 0x2ed428c83e90e5e 0x19ec35f83f10622 0xdf40c682a911ca)) (q (w 0x59416f80270bd6 0x64452a40e982fe 0x152c232838b077e 0x2c5c17585511102) (w 0x6c40748259029a 0x1afc1f88311176a 0x2d4c15488e50cf6 0x14642f58569031a))) (q (q (w 0x2ec10d872f0f52 0xfa4095837d040a 0x12340bf82a1004e 0x287c0b2822b05be) (w 0x2732001c003006e 0x33d424e40278b1e 0x3cc132865d1726 0x70c34686490212)) (q (w 0x2c7c57a872d0382 0x196a01bc5030576 0x1dc4e340e987d2 0x2b0429081bd1842) (w 0x4c44da829b051e 0x7b447282210552 0x7a40f385770c0a 0x19f430d8b450e62)))) (q (q (q (w 0xc5c3d183f10d82 0x1de3f180030fd2 0x1dac1248b0700c1 0xc3f4831700ee) (w 0x1d6c17984030fc6 0xc5c4e0407781d2 0x1fcc070865a81d3 0xe3466f410988e6)) (q (w 0x139c0e885530a96 0x4243f384b90952 0x42630287a30fe6 0x1f6c03087a70f11) (w 0x1dc3fa823d0492 0x5cc3f140778212 0x42600187e907fa 0x1fbc20189ab0fc9))) (q (q (w 0x1de08486d100ee 0x299a084c67d1335 0x79c5ca412b849a 0x2a042a0414d81f6) (w 0x204021838882a3 0x2061ca8065141e 0x1ec40608a9100e1 0x2e0c2ec407180ae)) (q (w 0x107c05441618a42 0x5960fd80608153 0x1fa20b9cb19121d 0x15ba074c00301d2) (w 0x186c324878900e2 0xeb4360862f0d1a 0x23141f883450d52 0xc5c1ae842513ba)))))) (q (q (q (q (q (w 0x101c3a38b3d01d2 0x1dc3ee87eb0fbe 0x2b12038c0030fd2 0x5cc21288c50372) (w 0xc5c0b9c0a901d3 0x164420f898e82ff 0x1f8c03887f2831b 0x29844af407187fa)) (q (w 0x6962ff829c8323 0x1820d8c24700c1 0x8140d9411f823e 0x6e610c80608367) (w 0x182056c0ad00c1 0x8cc03041d1848a 0x7a611a806083cf 0x1820fcc1f900c1))) (q (q (w 0x48c03041fb8526 0x4be102812e8247 0x182104c2a300c1 0x2a0c03042199312) (w 0xb601680608457 0x182116c90100c1 0x253c0304233951a 0xbe0178060846b)) (q (w 0x242059c0b300c1 0x8141094091840a 0x8de1028ad68427 0x182000c2050001) (w 0x81419940938126 0x8f624f8060840b 0x182122c6c500c1 0x1b9c030418b8316)))) (q (q (q (w 0x91e393879080c3 0x233a124c43910c5 0xcc42ee424d8586 0x2122127c57b0bc2) (w 0x140460542598146 0x16840fc857484b7 0x7e40fd81b884bb 0x9862be8ab683f7)) (q (w 0x1e6a132c5571795 0x5f427b429396ce 0x167c22885d6853b 0x76c53a42a18afa) (w 0x3420edc1670e76 0x9fc57140d182ce 0xc8c438416783da 0x1882151c28104fe))) (q (q (w 0xb3a15ec28b0852 0x139c10b42c18842 0xcaa167c4491492 0x25ea16fc3d1079e) (w 0x1594557404d809a 0xbae1c288ac85cf 0x2182179c2c90bb1 0x29a40a543198cba)) (q (w 0xc62191cb390552 0x5ec0e0891104ee 0xaec57a872b05c2 0xc8c3fa8503163e) (w 0xc3f487df0fd6 0xc663f880770fba 0x1e2418c82710fb5 0xc663f880770fba))))) (q (q (q (q (w 0x2e4a191c44315e1 0xff43f8432b8756 0xcce15981668663 0x26e436c868d0631) (w 0x107466f851f0fde 0x15dc2f18ab5136e 0x1c419887e30f46 0xc663f88a970fca)) (q (w 0x5bc3ed813b0295 0x1f743f180030fd2 0xc643fa87f100ee 0x4ee54b87e50662) (w 0xc2a18cc4a901c1 0xdc3c4430b8aee 0xc3f487df0fd6 0xc2c3fa80770fba))) (q (q (w 0x1c409d876b088a 0x2a5c3f287f10f46 0xdc18c87ee806f 0x1dac22283310fc6) (w 0x2a5c3f280710276 0x17bc3f740378fe2 0xc2c3fa80370bee 0x1c409d876b088a)) (q (w 0x1fa43d18a970fca 0xcc43f187f10006 0x1fa441c8cdc806f 0xcc43f187f10006) (w 0xe2c1cb854880ef 0x12e427384a919be 0x1dc3f785f7006e 0xcc43f180e10fe2)))) (q (q (q (w 0xdc0388cdc806f 0x17dc25440378fe2 0x1de1d0853a80e3 0xfe209dcbe916c9) (w 0x2de2c283d5016e 0x21ba18cc2eb10dd 0x94401b433193de 0x1c6c0018c3e84a3)) (q (w 0x25342018318866b 0x7b41ab84c886c3 0xd84201829f04e6 0x10141fd84030ebe) (w 0xd5c14c836086af 0x13cc19d429987f6 0xcc5408a6286af 0x26c42c89f91572))) (q (q (w 0xbfc119818b0166 0x11e423b8115004a 0x1e3c4f2821f0aba 0x22642dc856b0436) (w 0x2992059c02f0efe 0xb844cc8a3100ae 0x1a0c39680c1018a 0x19ec465867d0c7a)) (q (w 0x8ce15a821b0f1e 0x30457b822514c9 0x186c47482e11332 0x1e3c37186db0d1a) (w 0x8cc05982b50436 0x2214456877f056a 0x16340178899107a 0x28e44a684d10b72))))))))) (q (q (q (q (q (q (q (q (w 0xa9c20182990872 0x17e42f383188167 0x22c466940b38166 0x8ce20188a4844b) (w 0x2b4c3cd891b111d 0x231c46585c51902 0xa9c4f488ac854f 0x8cc20187cf0432)) (q (w 0x89613982250d06 0x231c31c801b085d 0x8ce44c86830d0e 0x8cc153c8b10f35) (w 0x226444283d70dba 0x49c10c81950806 0x26940e982250a62 0x3314059820904e6))) (q (q (w 0x2ce20284ef0532 0x9cc0e9cd050f35 0x100c1758225929a 0xa6466280b309de) (w 0x17c02e88588167 0x79c01b4233806e 0xd860cd803683cf 0x44e58981130e99)) (q (w 0x206433388cb048d 0x29c410680370482 0x20640f682a3048f 0xdc22284590482) (w 0x2b8a1bec0370336 0x1e429181bd0552 0xf4417d82df027e 0x1edc0b681cd0122)))) (q (q (q (w 0x20640f6800308e2 0x2bf4276819b0482 0x17dc2da80370b0e 0x2674123407986fa) (w 0x20640f684590f6e 0x16e401b819b0482 0x2b8a0dec37d0bee 0xc2c123c873056a)) (q (w 0xb7c29185330716 0x1e400481b30aea 0x13b40de816d039a 0xc23887b70b6a) (w 0x7b42fb84bf0b0e 0xdf40cd82411032 0x16641234009806e 0x20640cd81ed0012))) (q (q (w 0x233a004c0370482 0x6546248517013e 0x1dd44398cc3056a 0x524139827f11fe) (w 0x248408988650012 0x21a41be819b03da 0x219c2fb87b71086 0xdc12088190006)) (q (w 0x2617884590ea6 0x206203cc253006d 0x1e441882b30482 0x2062089c0370f22) (w 0x104c139824112aa 0xdc004885d1672 0x5b608985e30aee 0x24209827315c5))))) (q (q (q (q (w 0x6ce40c81ed0226 0x6cc22789ab10c5 0x19ec488800910da 0x6ce40c811311ca) (w 0xc2c20e89b90491 0x239433d89110366 0x2443687b71032 0xa8c4d741b38226)) (q (w 0x100c20e88631372 0x5b40d982d3178a 0x1664004886d0f6e 0x44e17881130bc6) (w 0x66a0b6c4d114d5 0xcaa089c0370226 0x20c443987910576 0x219c439850306a6))) (q (q (w 0x2443681130006 0xebc6114009812a 0x44e0918036812b 0x1b3a091c0030f29) (w 0x15a440241b3857a 0x22920dec45304de 0x2642123c8ad0656 0x340c47242498852)) (q (w 0xaf6203887e8547 0x1e6a169c0b101d9 0x16641b3414b8296 0x1144229833a8617) (w 0xd9e201885886a7 0xdf63638b5905ed 0xbda1c4c40710b1 0x16c38743918e8a)))) (q (q (q (w 0x2a74029815b03ca 0x81c25f8391021e 0x43e17b87cf006e 0x1b5c1c88bcd06f9) (w 0x43c17b87cf0006 0x43407086c6821f 0x1ac4086c4d5021e 0xd6416a885c85ef)) (q (w 0x5ac2bb85c50222 0x1aca088c5f702e2 0x1b5c365811102de 0x1b1c3e780030482) (w 0x81c3d782f716b2 0x94c42c41118d62 0x11142d541118222 0x1ac4088810c82d7))) (q (q (w 0x44603c8858821b 0x38403884b9059d 0x17dc01784030336 0xd241a783550e36) (w 0xbe3588207021a 0x242038c23701c1 0x16642bb8aa5052e 0x16dc3598019179e)) (q (w 0x1c412086cb02de 0x81c38d8335005e 0xd3c17d810f05fa 0x1ac4086834906aa) (w 0xe2437c81110d5e 0x2f3c1f340198f7e 0x6da017c09b0146 0x131c1024045808a)))))) (q (q (q (q (q (w 0x3862f882ca80e3 0xef2086c3470705 0xee40a6410f8af6 0x5c62cc884a829b) (w 0x255a0cdc3d50acd 0x130c27141b7898a 0x8de093823c840b 0x93a11ec2b50e91)) (q (w 0x67c0d1424f8006 0x84e2b982128347 0x25a129c4d90a71 0x12fc01b40978006) (w 0x7560ea80368597 0xda0ebc1d7006d 0x47c01b41d983b2 0x7860f08036823f))) (q (q (w 0xda0f1c1e3006d 0x12d401b42cf8976 0x906120803685ab 0xda11cc239006d) (w 0x79401b41d183a2 0x7360e6803683cb 0xda0e5c1cb006d 0x17401b405f80be)) (q (w 0x8fe11f803680bb 0xda0acc159006d 0x54c01b415782ae 0x4f609e803682a7) (w 0xda09fc13f006d 0x51c01b41418282 0x5160a28036828f 0xda090c121006d)))) (q (q (q (w 0x55401b4125824a 0x50e0a1803682ab 0x117a01bc15b006d 0x44c243415b883e) (w 0xbee0a284a685ef 0xbea17ec2cf05ed 0x44435742fb8b06 0x109427089ac8223)) (q (w 0x145c1a28c3b074a 0x27c490835d0c3a 0x2b8c1f58b3d014a 0xbbc12086cb03da) (w 0xa041c486f90d02 0x641b387070222 0x135436380030dae 0x6642c836110b2))) (q (q (w 0x2ffa088ca3112e5 0xee01d8317140e 0x294061801d041d 0xbbe2038756803b) (w 0x7340ba43358006 0x1794163434983b2 0xc2405783e6858f 0xd1c55e8309879a)) (q (w 0x4c0068018869f 0xc1c245400d802e 0x123c108401389d2 0x1d7c41e8281002f) (w 0xb3c2a942118136 0xbca1aac1e30c12 0xcbc24888ad0a02 0x8e441342f38f9e))))) (q (q (q (q (w 0x26c10781ed065f 0x21bc17986ef0ce2 0xd6623585690aca 0xd9e44785f50b15) (w 0xdf639d8c6b1439 0x2fc4090836706b1 0xd2c1a382170916 0xc1c1fd886f111e)) (q (w 0xdbc1aa88a5086e 0xf021c1c40306ee 0x1ac034877f18d6 0x16d404d88ab06b2) (w 0x10143af856917e2 0x229421b830707f6 0x100c1bb836f06aa 0x1ac0ab848880d7))) (q (q (w 0x100c1bb8307111e 0xd54551406b8706 0x21bc447837706de 0x1ac2fa88ad07f6) (w 0xebc4f3406b8806 0x1d7c034873b18d6 0x1afc19840698136 0x1a41b382f30dda)) (q (w 0x29742b2846b17e2 0x229403581150912 0x10141bb836f06aa 0xfec437888f062e) (w 0x1a62018437060e 0x1dfc14583eb065d 0xf441f3809b0156 0x17427980191156)))) (q (q (q (w 0xedc044837900be 0x10dc183810103c2 0x1ae20184050ebe 0xdf434c86f5111d) (w 0xd520abc88f062e 0x742179c3b509d2 0xc1c21b837900d2 0x1a4637815680d3)) (q (w 0x21bc202875f0696 0x100c17988a507f6 0xf4405683e680d3 0x22402f805d0032) (w 0x55c08081e100d6 0x1a41b684f30f7a 0xfec43782f3114a 0x10143af8437060e))) (q (q (w 0x84445540698806 0x2fc408a81131622 0xb3c10b848b0ad2 0x10141a5834709d2) (w 0x1a42018437060e 0x5e00b875e80d7 0x1cec1be8b8f0f75 0x5c051877f00ce)) (q (w 0x1d7c08a81130502 0x125436a4017862e 0x18d446888c713e6 0x27dc17280c10c6e) (w 0x1dfc143809b062e 0x26c63f873b00ce 0x1d7c00b848917e2 0x21bc4478317080a))))))) (q (q (q (q (q (q (w 0xfec03588a5107a 0x22ac0348437060e 0x31ac30040178806 0x162a056c39d18de) (w 0x2b41bc8017174e 0x223c18b806b114a 0xfec43784050ebe 0xd2c2018437060e)) (q (w 0x2b64608716802f 0x79c4134101862e 0x20f4155896902af 0x1a7400f42119156) (w 0x141c1d086930a76 0x70410889311296 0x11cc51582e10386 0x1dfc14388571132))) (q (q (w 0x1da108c8ab107a 0x2840cc40778a0a 0x1aa434887b1018e 0x18e43828b6300ee) (w 0x1a1c34488c712da 0x226423982110d06 0x108c3bf831710ae 0x1dfc14381010b62)) (q (w 0x1832080c8ab107a 0x9cc413821195f6 0xf9c2b981b903ce 0x100c58481130162) (w 0x231c65f42f38b22 0xfec43782f30e2e 0x8c0cc42f38806 0x1aa434887b1018e)))) (q (q (q (w 0x25b43828b6300ee 0x1c7438f861b118e 0x8e18b87230e2e 0x1aa434a83a1003d) (w 0x16402b87b10c3a 0x310c13982d2803f 0xe8432980c78b62 0xdf407e801f067a)) (q (w 0x34c42b889908b6 0x194c07e80c68333 0x116c04a80770e76 0x25606988571132) (w 0x231c4b68b630331 0x8c04a86ff0e06 0x2264239810105e6 0xc5c202875f10ae))) (q (q (w 0x22ac41e83fb10de 0x134427987bd0806 0x2294447835b002e 0x10dc183840300d6) (w 0x714013401780d2 0x20c015873b115a 0x27fc0218049001e 0x11bc1a5834705f6)) (q (w 0x74a007c18f114a 0x9e45580238502 0x9c4138155001d 0x13cc3de81251156) (w 0x283417b848709a2 0x11bc1a3818f042e 0x5c1a5810d07f6 0x212007c3070806))))) (q (q (q (q (w 0x392015c089007a 0xf9c3bf83d101fe 0x209c475809b0146 0x13cc3de81150472) (w 0x63c10b82f7090e 0xc1c1a3800f107a 0x100c202875f086e 0x5c237834b021a)) (q (w 0x71c26c87ec801f 0x185c36486610856 0x7fc00c40178cba 0x12613e897c807b) (w 0x63c23781251411 0x1ae08a803680d3 0x21615c850f0d1d 0x11e204acb630f61))) (q (q (w 0x137c51784df022e 0x119c54a40c78512 0x8641b5816081cb 0x1664276830b0b6a) (w 0x43619682608203 0x45e16a814118d9 0x6ac228835711cd 0x2420b0c7c102e2)) (q (w 0x239c2dc83710522 0x2462cc822d0f66 0x10fa087c10f0369 0xd242a741718f5a) (w 0xb3c089848a8333 0x6d625687728357 0x146424d89bd0351 0x149c0ea81748353)))) (q (q (q (w 0x176c2ee82ed0b42 0x35401d83f0838f 0x95c047833a8077 0x75607f843c811f) (w 0x220410bc3b10019 0xf8416a81e30c62 0x75c0c9422d8a32 0x32e20c9c12100ca)) (q (w 0x333c1a241d78a2e 0x19c03a833a8523 0xcea015c02b010e 0xae01583b70766) (w 0xb1203acb1d1835 0x16a456440878a02 0x118215cc41f084a 0x10d40b842d38746))) (q (q (w 0xb1c651800d08a2 0x64a0b8c5e5130e 0x166411a419389ea 0xb1e15e8754846b) (w 0x6a413783b50019 0x17c42268b530ad2 0x21c29d42f387c2 0xa840de800c810f)) (q (w 0x30520dec5190be6 0xa8400642fb8a4e 0x4064c385e50202 0x146416a88810379) (w 0x8ea0dec1e30be6 0xea4594888b0a02 0xf2c06a8bfe8477 0xdc45c642a1857e)))))) (q (q (q (q (q (w 0x13d412d853a8617 0xd4212dc59909a2 0x13cc5d3432d8a0e 0xd4612e81748697) (w 0x8d20fcc1f90c45 0x9ec13142358bce 0x404290821884c7 0x6221aac57d169e)) (q (w 0x6d40064357855a 0x6d628c85f107c2 0x227a1acc37b1261 0x17c103436780b6) (w 0x2b7c594405f80ba 0x34c05786590f8e 0x73e1f481cf079a 0x1f1c268853d0ed9))) (q (q (w 0x2dc1fc85c100be 0xf342be83930a56 0x2de2808599024e 0x17c03381af0105) (w 0x2dc0cd833b0a5a 0x12c1fc40b78376 0xb3c01b4127976e 0x12c01f819b8226)) (q (w 0x6201fc32507f2 0x2e00a800b0022 0xc2008c0fb07b1 0x17a40874015824a) (w 0x2ac54a40318016 0xca44bf801905fe 0xf343e383f90622 0x30c4194803c8097)))) (q (q (q (w 0x5142be87c707f2 0x1840a08350807b 0x43e0058bab08de 0x147c0fe8bb71745) (w 0x4960058c0b1266 0x4942b6813d1395 0xb5417941258016 0x11c4048413d8016)) (q (w 0x11042f4803102c2 0x2c1e6857d0b8a 0x2460a28bb48063 0xcaa018c2390061) (w 0x65c08441418a12 0x14442e38a4b0e5a 0x14345c94109856a 0x64c55f41af873e))) (q (q (w 0x64e005888509ce 0x320ddc8cd0181 0x152c2b48523141a 0x17143c542078aa6) (w 0xbce005857d13e2 0x7b42088b710f35 0x9f41338366864b 0x35c126891512de)) (q (w 0x118452689ae86a3 0x10b41cf81090d92 0xd42084c2b50cb2 0x1e6c0958915033a) (w 0xc940848363074a 0x215c44c80d30b4e 0x107417988ad0a62 0x53a084c3ff0ebe))))) (q (q (q (q (w 0x2b4413e8a4d1526 0x10b41cf86c90d4e 0x4ae42b88990cb2 0x2c2c13e827512e5) (w 0x1a3448882e105c6 0x53e4a3872d0e56 0x1cec63583ad017d 0x1ba42498192817f)) (q (w 0x1cb439481950d1a 0x14c444c8947029e 0x147416b856c829f 0x22d42a6867f0b3a) (w 0x1c6c27683b9069e 0x223c16a8145017a 0xaec06b8273029e 0x102c05f81e50f36))) (q (q (w 0x1d7c16c82f3115a 0x143c4b9414f87fe 0x2e4c13e827500fa 0x226406b8915017e) (w 0xffc3af879b0576 0x64e17988ad0a62 0x9f413a819d0215 0xaec06b89151726)) (q (w 0xd041d281930f36 0x424413814f0256 0x22b429880d30b4e 0x320a084c41d05e6) (w 0x32e415b8a73149a 0x1e6c16986d90d1a 0x229436186c90d4e 0x169c32c842d1132)))) (q (q (q (w 0x42442b889901a6 0x27c34181d68217 0x7b410f88cf1196 0x2b0c02b80590566) (w 0x1e6c45288571132 0x982095c3ff0ebe 0xc4454a830d0902 0x15f420e8b29039e)) (q (w 0x22d20a7c00b0682 0x1a3438482e104b6 0x169c0a786a30c4e 0x1e2c2cc88a510ae) (w 0x17820c9c00b06b6 0xc442808261045e 0x11b426688bf175e 0x15f41e6888508e2))) (q (q (w 0x21a0e7c88f0b32 0x64c31382a90e12 0x229442b85a7029e 0xd6c3c583650b32) (w 0x1c14488823a810f 0x1a2434586dd12da 0xea20a7c6850d0e 0xe40db86270e12)) (q (w 0x12434b82750382 0xeac65c82e105c6 0x1db408141938682 0xa40c3800700f6) (w 0x170454a898509f6 0x11c29380af133a 0xaa4162803d0a4a 0x12340a2814f0326)))))))) (q (q (q (q (q (q (w 0xfa40438885039e 0x226422d82d9083a 0x1e2c2cc857d079a 0xd8c1b2812b104e) (w 0x22941d5810b06b6 0x2c1ff8109115a 0x11e68088268053 0x2ebc113805f006d)) (q (w 0x1304238812f1422 0x22d40df84f309f2 0x1ee2cc82e105c6 0x1442e081ad006d) (w 0x11ec18884d1022a 0x21e005897f1512 0x83410782db08e9 0x89c04382ff005e))) (q (q (w 0x2ebc02f801903d6 0x221426084711422 0x223c45283ab0b32 0x1cc02e83d8805f) (w 0x17043d280df0396 0xbc27980e50b7a 0xd1c1a787c700f6 0x1d7c1e6845b05b2)) (q (w 0x2c2cc857d07fe 0x1ee1c680b6805f 0x1ec2f082a901e5 0xbc3c5833b0f36) (w 0x1a342cc857d008e 0x1b6433886490cfa 0x1b444b686cf0dba 0xeac23086d30e0a)))) (q (q (q (w 0xffc3af80bf114a 0x7040db816c805f 0xb8c0248275116a 0x1a34456859905c2) (w 0x12aa023c4610db2 0x17345d1857107e6 0x5142be803d0f8e 0xcec292824e8093)) (q (w 0xe04024834f0f16 0xaa43cd82b3104e 0xb64017848d008e 0x22b41d583cd08b6) (w 0x102c208800b114a 0x42420e80290686 0x223c281832a8053 0xad4100402f94de))) (q (q (w 0x1a5c4b68038808f 0x35c2308b1b0da2 0x19641b1879b0756 0x226406983e90282) (w 0x2294017848d10ae 0xa40848a6f0b4e 0x1441cc8456805f 0x2e4194805d0096)) (q (w 0xbfc54a87a5015e 0x1a5c4138039028a 0x25b42c0815d1246 0x1b44447868d11d2) (w 0x2fc5f586d90d9a 0xd0c205859508c2 0x10741f483ab005e 0xffc3af889908b6))))) (q (q (q (q (w 0xa42df8109114a 0x27dc389402987fa 0xbcc58288ac805f 0x262c33740398efe) (w 0x126051827f041a 0x28a2025c61b1685 0x12c36c89bf0522 0x215c44c804903de)) (q (w 0x2fe405183ab04fe 0xe4452877f07d2 0x10743bf84270842 0x1e6a014c3fd0052) (w 0x74c41340398486 0x12601488ab0502 0x2eb42788a030d15 0x12e00582a91286))) (q (q (w 0xb442e785d50331 0x54c22340518016 0x28445d185d10b96 0x2eb203dc57d03fe) (w 0x1aa461989bf1226 0x5dc264809f0c26 0x7ac0fe81750292 0x50c0418c3100e6)) (q (w 0x1ec00c803300ba 0x11c405f81e500a2 0xdc41b48373110a 0x215c44c8a9501ca) (w 0x11443c588ab0502 0x30c2019c00b08a6 0x12c00c81430996 0xcc04d83e30156)))) (q (q (q (w 0xa043c583f50612 0x2ae2019c79b1156 0x24444df86a904d2 0x2eb4343868b0c72) (w 0xdec633404b8502 0x146130810d024a 0x1762be82290ae9 0x167c06383590e35)) (q (w 0x11b4028805d0b1a 0xc34184888508e2 0x215c44c8007015e 0x2f42003c88f079a) (w 0x151c36c80370ce2 0x7ac2ed82c506ae 0x1342b6817703b2 0x14402781250086))) (q (q (w 0xab4003867f04c2 0xcc02582a9056e 0xa0442b88990f36 0x15f43bf841f084a) (w 0xa4455842901f2 0x1e4568049083a 0x236417383f71745 0x209c0a28bb50946)) (q (w 0x226402582a90566 0x146416a857d10ae 0x22b407c80070f36 0xa4455841f084a) (w 0x1c484879a800f 0x94a003c0291156 0x30cc18a80770d22 0x1c1417281c30522)))))) (q (q (q (q (w 0x1b44369868d12da 0x223c019c2ad0db2 0x31da024c8571132 0xc2400c8021013e) (w 0x7ac0ff820b041a 0x841fa8c308043 0x1c6a010c8570f16 0x8439c803d0612)) (q (w 0x252c1bd8049028a 0x19c417281c30522 0x209c23086d90d1a 0xaa415982b7055a) (w 0x226406b804b115a 0xeac1e6828110ae 0x1212010c0f9114a 0x843cd403d831e))) (q (q (w 0x107c3bf80070c1e 0x10744558429084a 0x1e014845b05b2 0xa04025803308c1) (w 0xff400340218756 0xa61fd887e800f 0x62003c3fd000e 0x3f41c7802b00c6)) (q (w 0x32019c05f0057 0x31bc019808900ce 0x3e2019c05f01fa 0x139c10340498176) (w 0xb0c151404b9626 0x13622a858d0f36 0x1dfc051824d0f35 0x14633e8292809f)))) (q (q (q (w 0x209a02ec2030f35 0x1c41e8239009a 0x1e941868018809b 0x19f45b3832e8033) (w 0x22941d584610db2 0x134547883d0f36 0x12a026c00710fe 0x2c4c167804b8b36)) (q (w 0x2c547833703c6 0x24f406c820c80cf 0x2d9c161867516fa 0xcbc3cd80a303da) (w 0x20f43af804d0efe 0x1eca026c00707fa 0x166417981610062 0x107402688ad0cd6))) (q (q (w 0x169c1fe8007107a 0x1e9c3cd40318016 0x22ac003883d065e 0x21ea026c3fd0062) (w 0x3c2039c39f120e 0x167c20d806f0196 0xdec3c5871b0022 0x271454a8345060e)) (q (w 0x14c02b809b03c2 0x2d1406280c10e76 0x118436c861b0c92 0xf343bf88571132) (w 0x21fc45283ab0f36 0xef 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1139537709519003701),(1,2040039),(2,1805979735667294212),(3,118203741642805),(4,139104932773974),(5,163),(6,14631420108),(7,15369773261),(8,4868332964280801698196205312524424),(9,1085495068914720932),(10,1031410636062523525),(11,33615931609010919349181038756687675212117240414224),(12,72543998776573635515793542),(13,18790686725),(14,11364455386441161318405),(15,446469242895894759199221553935214574714889),(16,1393950400152372483058350531899666872756592665),(17,1116961431427145781),(19,1135043449901735989),(20,16644759648),(21,4868335443788174236634706569470088),(22,68916889231285581740482612),(23,4685765761687045218324),(24,9335061425821265403957),(25,614090803336742208756073513105),(26,292764214429294599),(27,1044931881714614408),(28,1116928445742768178),(29,846835614888603867614244298777),(30,1062976521022226596),(31,40878649498144284453102837642296352820),(32,9076843046387410083975),(34,113262516691087),(35,572010484359241783),(36,1761433),(37,5192923332063693587372126399496367),(38,8265109702513171079221),(39,9150287691924487184409),(40,1950194986616545333),(42,1265580220942393389),(46,1116962533086462007),(47,131951194415241),(48,1085494519158644788),(51,9335137994716076318784),(52,15504023685),(53,1044931881714384933),(54,108313439240333),(56,1711473419906539573),(57,572024229798355023),(58,59485488392382837678799481556271841326),(59,23295447964075008995425555414326458783852566642713),(60,2040001),(64,69520577224711166858862737),(66,14093884498193162969135),(71,77380661375804778315612350),(72,9408924972660920205495),(73,127008962437172),(74,119998505633616957727252489),(75,69823915655410328364417176),(76,6247229765882061438279230744109062),(83,16644251744),(84,563003285842878534),(86,25569189958),(88,10537312308),(89,1139536065151549495),(90,8264573726324261576757),(94,8892375605649576943782),(95,9150575970685123567641),(100,8264713370900474896437),(102,37783101282034714921148469),(104,58337054090517623159799948),(106,22951944211),(107,4685909879624235917343),(112,9408924968811891384480),(113,621517536988779257672169062540),(116,20771337609744869253540783299666288665),(117,136904230830134),(119,1288056434617212954),(123,5801467372029653294544076086067214),(124,1761304),(128,631425893670518148125462642740),(130,114905475375174),(131,77078356160951919358484642),(135,77078097884011394145861684),(136,7748194942241286634869824764084240),(137,15369281588),(139,1108018014988288175),(140,572025876515373109),(141,6247229765882061438279230744051718),(142,1315106070263537668),(143,11611185204),(144,15369347237),(145,16710942750),(147,609136020754357694537387008135),(148,136901411913752),(150,210015244214327),(153,1860034479557951543),(156,1324087980348203014),(157,911232072313303401007386591279),(158,1148550411634614487),(159,11745419399),(162,15503646887),(163,15503515783),(164,454892702778204165),(165,12281348126),(166,8892253987565024190600),(168,111232612894822326581256239),(170,1450149),(171,16643440692),(172,1908873),(173,193522435891291),(174,122113314269304002955452469),(177,51510140682738183577860897397419638814),(178,12013690932),(179,292768064330965021),(180,391848905266143257),(181,9445872484210107981972),(183,572013783363887159),(184,77078356138419626899161245),(185,2535563673064448478023529800310809),(186,102266259734690),(188,68723839295543),(191,2535563674878206218888141418700825),(192,126034501461787381667758092),(193,77077913344508114605678737),(194,874016801191287238682191536137),(196,871547570499917299768749309996),(197,103365100068916),(198,68725987041340),(199,15638257893),(200,4685936913316963663932),(205,8892362064610836152372),(209,508960088569274407),(210,1139543211641413805),(212,5192928283823850728894325843427490),(213,1085497267937902644),(215,572013784035090494),(216,12953264180),(217,13023964319322235707412),(218,9408924972111030395086),(219,38085258954455229361668140),(220,846774597487591476),(221,279253416017076244),(222,1148550411634532545),(227,42540468488702562094593440484603216032),(229,11879702673),(230,16174686383),(232,1581108),(234,77380144799411770893017245),(237,614076596539639133972722679824),(238,1085494519158989007),(239,68457533957671618096152682156290940934),(240,12953460881),(241,16174817457),(242,16174686353),(243,1499188),(244,12282175540),(248,103367068692166221182287876),(251,58488567378209362966962027421277470764),(252,9076816018191838306356),(253,842263300809064500),(258,33853944789819433645621292),(260,139100905775156),(264,9150148069891349381175),(265,71637267518358574975049781),(266,16644841496),(267,1085491219885859020),(268,1139514621251829812),(270,31133049903833238445899823),(274,77078356169950313929170997),(277,990910128676118580),(278,9445881516150925041857),(280,562985691240636447),(281,136349240926345),(282,1148557008301170740),(283,72544109497576520995094580),(284,1581239),(286,572004985794428983),(287,1499289),(288,2039991),(289,292766964819312671),(290,1139528916379344948),(291,9372063014100818206782),(292,4612235510913610252317),(293,1253428),(294,4685720721840870203412),(296,1581209),(298,1253440),(299,9445881510652964102334),(300,2287666511357753401369),(302,9408947487359112798260),(303,114859759342613973703311405),(304,1148539965200187542),(305,1711436584052023349),(306,563003285305827357),(307,292764214429392915),(309,391858252255797268),(310,136354543149262),(311,9408884439714182652111),(312,4169401057655331938335),(326,14020088508101261893661),(327,869298643609600157),(328,2292174755704676234238833057022001),(330,631419243840500862888850063522),(332,139103321989175),(334,1603336999258169389),(336,6936836650513457333158969283436548),(338,105565935550637),(339,1441288224562970679),(348,500916415587222887709215670744273933254700),(350,15033639008),(352,2150175606465101724096830399414301),(355,15033171992),(356,1148524020670759074),(357,16712081641),(358,4706091021030211402338164739702839),(359,16175145189),(361,193521630584911),(362,16175145191),(367,14161658060),(372,20771337592410081520240230993746149422),(373,139654620438583),(375,136904633532440),(376,136903559659584),(377,9408979024653212942551),(378,119687825583426245512011807),(379,1044961022799544372),(380,1265559328745046071),(381,77078097843478997297913991),(382,1085493419445878836),(386,77077913330993465621053602),(389,1135039063399112893),(391,125358017388676),(396,139654621478967),(398,13208377720165559361615),(399,56630687752199),(400,13503584177088541343790),(401,7564011834922329342097),(403,38387564236878023768858673),(406,4103505915361062219786774462631271756716163116),(407,16644579382),(408,188033133101159),(409,292764215905869853),(410,16710942744),(412,99140034721629315506159624),(415,9335137992517186986129),(418,15053020595190753755202),(420,132503634845858),(421,9408979014206778736845),(422,4685981954811802279998),(425,1148549861341847756),(426,77078356138427325628039220),(430,6510272591),(432,2039860),(435,277318517883936931956115259401),(442,9445881522749135503548),(446,12102181084233474818073),(450,136347965382711),(451,69826572509271),(461,15385147558008279416877),(481,218276010057732),(482,1071984270166769830),(483,70126220505429827539099703),(489,1148538315932745878),(491,1030000268750843009832117837849),(494,307041169708493862060008423452),(496,1148550411634614491),(501,270246217768968212),(503,62126970576913),(524,1788082988123365394),(535,107607016027613452670001156),(554,1153060609606557853),(556,14362550358),(563,125908712800453),(564,2924897),(568,15436906723),(577,693278461854797997441164714002),(587,17047003262),(588,77077323035185856701276317),(590,572017632325894206),(606,14499438108649850052614),(612,270245118056013844),(615,279807395833728110513388732462),(622,1603350193599430733),(626,572025876515356703),(631,15101247574),(638,1135039063399170220),(643,279808000370424893023302664236),(649,13503521126143398363182),(650,13503584176538181550126),(651,1823994134176776196),(665,76473745654672370307825840),(670,1657421977235603564),(671,15680241429891399680048),(688,93694038664112275101630468),(721,11363757328498918924313),(727,8560329707622524969126),(738,140204713058509),(750,1153061708313116862),(759,572019281996030039),(765,270246217769000985),(768,43985162936328),(771,572017631654584375),(773,572025877991792695),(774,4612172442925433061431),(776,193522435891277),(777,1787965337157812228),(779,1751958533056086060),(781,3547417),(784,15385147558008749203476),(786,463918595073040422),(788,1445717610041311280),(793,19949194611137382822494212),(796,3449113),(798,3514649),(799,572004985794388021),(803,3514655),(804,3547423),(809,262472305979671133941301526556),(810,59485508672314747789346716269643661378),(811,1783483730447679532),(815,1589839394113216572),(818,11252991316006586122306),(821,141295700901952),(824,3547445),(830,3547447),(838,3547457),(847,3481929),(850,391846156487073817),(852,14610298737421724516418),(853,37783101264017565485015076),(858,16912687228),(859,2398324453952106733576),(863,3514711),(878,3416421),(879,3449189),(882,3383655),(885,3481959),(888,4169428084752466501714),(896,37783101322569309785456700),(898,3481969),(904,436899746758729748),(909,136354073264332),(915,1396151622304153631),(924,9445881510652762874046),(935,4685864846376405737503),(936,1008876141962518583),(940,1544803399852982332),(947,4169401060404111065148),(948,1076422440597069904),(960,1153061709319733421),(962,508960090381402120),(963,3210048756537197240351),(965,1148554259388358860),(967,1491011),(975,6936696433976968110220),(976,1148557009173881015),(979,572025875844210719),(984,1787965337627672585),(986,1860034479222349855),(988,1139543210634780829),(993,1711436585126076507),(994,4611924736697375596564),(1000,139104865722574),(1001,9371954865037799907415),(1008,60480052543575),(1028,227056064061522),(1034,56630687506452),(1047,1396151622304178207),(1052,62129319977047),(1058,51177813418727112107920468847133605894),(1060,279256165937225748),(1063,1022615853111018776673693253695),(1064,1477242806694608904),(1068,136349240836228),(1088,9445818464106941358256),(1112,1441187618913443871),(1113,188023401275474),(1115,508960090381033492),(1116,18858385500),(1121,47833453633556),(1122,47833453633544),(1123,3383639),(1124,1544778657351016455),(1125,3383607),(1127,279253417023709204),(1128,3416445),(1129,563012082338471996),(1133,3210026233039891406868),(1134,47834258939921),(1135,194072325636151),(1136,188574767497271),(1138,170428463505461),(1139,1153061709319864540),(1140,3383679),(1143,3800421128089433776153),(1144,12886155328),(1145,1148557009912430812),(1146,123314344747334449559617602),(1147,1148557007965921468),(1148,4612235516959917588540),(1149,2941271),(1151,1148557009912299708),(1153,188023401275443),(1154,3137889),(1157,1603336998251692068),(1159,436899747228958790),(1160,3514721),(1164,524312),(1166,4686022481711024578591),(1168,463901001544572935),(1169,1720444884831707191),(1171,5838675975),(1172,1400655222267109407),(1173,631425893781198609268715413649),(1176,262470492037476332793191841836),(1181,29058342920),(1182,3416373),(1183,193520556679197),(1187,210015244476478),(1189,1819512527466643500),(1190,140204712927420),(1193,3579082729298489434143),(1194,292768064666525749),(1196,3121509),(1197,1391681012522254396),(1199,226503757905980),(1200,1157562001888608368),(1201,4612235510912603635741),(1203,136351656697943),(1204,1711436585125765173),(1205,1441221704109391903),(1206,3449161),(1208,436899746759098376),(1209,33853833920188962826453008),(1211,136899398647832),(1217,562980193548083225),(1219,1148557009375387855),(1224,4612235510914415722556),(1225,20871651408),(1227,1387141674270367780),(1231,4685909891720206098463),(1233,27918082140),(1235,2810167),(1236,4686035974915572940831),(1238,4612172460519632535612),(1241,9445602257235134111805),(1242,77380144655278989489971345),(1243,77380661434359819607441570),(1244,193521630584924),(1245,15385147566807593812028),(1247,23623114831),(1248,53332488675398),(1249,2398324448454548594696),(1250,15089733919008555704326),(1254,4612235516959917514800),(1255,391858251249369126),(1256,391851654179627046),(1258,23690141766),(1262,53332153073734),(1264,11806479219254303899693),(1266,170428463505427),(1268,227057674494007),(1269,9335097462319832473764),(1272,77078356160951921304895650),(1273,1860047126156468294),(1276,292768063860973588),(1277,1396151622304055327),(1278,9445881522749001547966),(1283,153935184863237),(1291,14020088513050473570349),(1296,138555176222816),(1298,32040297616812779986280454),(1301,1441220604597764125),(1305,77380661434360918649176254),(1306,227056064061478),(1307,14942159953224739758086),(1309,14020088513050473963580),(1313,1080981565830127687),(1315,562997785734127641),(1319,1612345298225864751),(1320,1612345298226176038),(1323,15101075639),(1330,2150098845719558013830939430526982),(1336,7895909108658213396501),(1340,238048428417050),(1342,1148550411634647175),(1344,170427993694255),(1346,14020088501504192159789),(1349,168797668150216573936684183442075429158916),(1351,141304224686144),(1353,14905541226988472623148),(1356,1441221708136063035),(1358,108312969494662),(1360,8855473088856519794752),(1362,1148557009375428796),(1363,1117024664419295319),(1364,6509764625),(1368,1116978477883990077),(1369,1589806406280986655),(1377,43985028718600),(1378,391846156487041044),(1382,572025878663102524),(1385,9408979015306290380975),(1386,2941239),(1388,13577366650332836921392),(1390,235853633560605),(1392,18858385488),(1394,37782510824074426181738525),(1397,69823350890544),(1403,18790686727),(1405,136343804436535),(1407,1139543212379906212),(1411,391851654045212697),(1412,14020088513050138124341),(1414,436899747228794935),(1415,77380661434355418943291554),(1417,9445872513900143747292),(1418,22952239191),(1422,1612350795918622799),(1424,563003285909987388),(1425,9335178527112722612397),(1428,180326148710470),(1432,140204712665245),(1438,68725987041367),(1439,14020966716625669070893),(1440,9224480049372071608498),(1441,153935184896025),(1442,18790686737),(1444,227054990057510),(1445,9445881516150320775343),(1449,9445881521099398504670),(1451,1153060608667033757),(1453,1139548160517439645),(1455,136905774579814),(1456,4685909894467978453023),(1459,1396185707164639263),(1461,1080994217999245484),(1462,1441187618577842207),(1463,114859316620751259287593005),(1465,9335137996365948010660),(1468,1387141674270367764),(1470,279253416822431770),(1471,9445746397715199426717),(1483,72845344589573134576918664),(1484,9445818463007429746864),(1490,1148557009375502556),(1494,1441220604597878837),(1498,9408924972660920205478),(1505,227054990114871),(1516,1585335794821365789),(1517,193520556802065),(1521,11807060257823269552159),(1527,153948272066585),(1528,124809335308436),(1529,23623114829),(1531,16643702808),(1532,704536),(1533,136905304703000),(1535,30830043577577798159613956),(1542,193528878342224),(1549,309519165997544756919495245870),(1551,1612349146651090995),(1556,1711436585125814331),(1559,1148550411634647238),(1561,14610298723676822274079),(1564,11806335077677747380245),(1565,14905446628856175190060),(1571,11806208975238779478053),(1572,14905446628856040955950),(1580,11363649248705133297709),(1589,136349105725449),(1597,508942496181723153),(1600,1148554259522642124),(1601,1441214007528095789),(1603,9445872513895646904477),(1628,122113314206249757130080309),(1630,9408884439714383716527),(1631,22951977047),(1633,77380587593326032367927453),(1645,53331682861076),(1666,292766964819337247),(1667,860217768954503188)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720876 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2b6429d819d0311 0x1c1436c8b6f12d2 0x18ec30d893d11a2 0x1ee26983ab0c6e) (w 0x23440788969019d 0x1b64367806f0c92 0x190c1bd82d30022 0x7844e28005068a)) (q (w 0x1cec0298057013e 0x1ec5a280c50182 0x1dc44284d30292 0x22943bf88571132) (w 0x1e6c0f6887f1156 0x209c20f8425083a 0x134456875f0472 0x21fc01888ab0852))) (q (q (w 0x161fe8007107a 0x233c13d82bf1261 0x461a289c507d6 0x76c38d804507a5) (w 0x3ec0a68081136a 0x1804029805b18d6 0x441bd839f062a 0x8e441381ed1242)) (q (w 0x215c44c81770536 0x6f444781e30be6 0xa241f540458f36 0x461a28011138a) (w 0x1be029814d18d5 0x4418a839f0c01 0x1bc19781ed1242 0x226402283050f16)))) (q (q (q (w 0x1d7c20f842510ae 0x22ac214877f0f36 0x6f4447887f0062 0x20f402688ad000a) (w 0x1600583fd000e 0x1e14c8a57104d 0x1602483fb0009 0x1dfc45280a3116e)) (q (w 0x24c2018c87f0ebe 0x1c1458e85070276 0x16442c984db0dca 0x26b436686d30aaa) (w 0xeac4dc88d31322 0x1b62022c8571132 0x229400289b900a2 0xcbc43f8b31115a))) (q (q (w 0x68407a40318062 0x1ec432b82bf0446 0x23441cd80c504c6 0x27c33e861b0c92) (w 0x26e438886d90d9e 0x143cd81ed0756 0x1d7c45288571132 0xcbc43f80311156)) (q (w 0x139c5cc87d08063 0x2a3c0f18067059e 0x261c1ba404d85b2 0x13c456857d020e) (w 0x13e00582d9151e 0x28c02787c51155 0x1d7c19781ed0efe 0xaa4519404f8062))))) (q (q (q (q (w 0x14612688cf115a 0x38c187806300d9 0x2d5c026816b034a 0xa7c04d844508aa) (w 0x1363dc82d9151e 0x1e6c16c8a8f00a1 0xc4027804d0f72 0x2de2026c32f0ebe)) (q (w 0x10cc006405192b6 0x564440400d8886 0xa2432b4063829a 0x2f6c39d406784f6) (w 0xaa436c89b500db 0x30446782730c36 0x22b42f9800507d6 0x1b6403640778f4e))) (q (q (w 0x1b639d8b450c36 0x2d2c29080630f15 0x17cc0f189b5051e 0x1e7c13040638016) (w 0x20419180d10f16 0x18c164829b00ca 0x1dc04d806d01f6 0x22b40de81e3000a)) (q (w 0x1d7c005879b0f4e 0x22ac027803110fe 0x2292018c32f009a 0x136002887f116e) (w 0xadc6198c491905 0x145c3098cb90f36 0x134052809f15ee 0x26e436c868d0c36)))) (q (q (q (w 0x215c43f883d114a 0x1d7c01880051132 0x261c3e882f2809b 0x30400288b8809f) (w 0x1d7c3bf80a300c7 0x2d843cd406d90fe 0x11141794077800a 0x206002845e80f7)) (q (w 0x20436c868d054d 0x22b403d88ab0502 0x1de43f883d00ee 0x67403dc3670189) (w 0x1b64346861b12d6 0xaec22f827d093a 0x18c04f879b01ae 0x21fc41e8857000a))) (q (q (w 0x18844d140638a62 0x1ea040c0050502 0x2eb41728b3f056e 0x1b64367868d11a2) (w 0x20404f879b08be 0x5c445582811172 0x215c0028063115a 0x209c298887f107a)) (q (w 0x134036800b00ee 0x161fd875f0062 0x5d2018c00b0591 0x2c147404d8016) (w 0x1b6005821880c7 0x330a03bc00b161d 0x2c643407b8016 0x20e00589f08103)))))) (q (q (q (q (q (w 0xa52043c00b136d 0x2c0e340898016 0x2de0058348815f 0x40205cc00b0351) (w 0x2c1aa40c78016 0x1602480048017 0x922024c9a90f35 0xff400240cf8516)) (q (w 0x3466828798800b 0x35e00180791069 0x223a06fc0050631 0x37c19740e3870e) (w 0x38c43740e5907a 0x1443788ab0002 0x13943cd40e3915a 0x39407180f18502))) (q (q (w 0x1e82071c8a5115a 0x9cc2fd88270ed2 0x107447388f709a2 0x21fc1d58b310efe) (w 0x27544dc40e5800e 0x223c43f831701ca 0x22ac3358001000e 0x38c2df88a510de)) (q (w 0x3963af8005107a 0x2bc2ee852700c5 0x18e2bd85f501fe 0x3b431e806517dd) (w 0x212414d867b0136 0xc6154803111ca 0x1c1431e81510075 0x19bc46588c71692)))) (q (q (q (w 0x2de442486670cda 0x19622d84088077 0x17ec41340af800a 0xec46489c481e7) (w 0xc4c1d086c907e2 0x215c07986530856 0x1443788271132 0x1d7c45280af0077)) (q (w 0x16b435f8b1481e7 0x2f0c47287170cf6 0x21fc2fa808f0552 0x3cc1ad8365084a) (w 0x223c072883d01c6 0x3ce002886f104e 0x5a07ac1ed02c5 0xfbc29d8543033a))) (q (q (w 0x1afc00e81f0802f 0x19d433d893d0c7a 0xafc4938a24803b 0x7411088e501ea) (w 0xa2413d81ed084a 0x3d415f86168203 0x10ac00e86c311ca 0x1bfc00b401d83da)) (q (w 0xd7c04782a91786 0x17d400e835b06c6 0xa242d4810110fe 0x209c079828b04f6) (w 0x2294437889910ae 0x1441e80e30b7e 0x5e44780e50ebe 0x20f200ec00f1109))))) (q (q (q (q (w 0x5e00b80f38472 0x14f200eca3b0039 0x9ec2d482ed036e 0x67c047801d04e6) (w 0x1c144728a170552 0x1ae435e867d11a2 0x7b44e783ed0d82 0x2294002886f104e)) (q (w 0x3fc2fa888f0b7e 0x103443f877f01e6 0xd0c20f84230b22 0x38c072883d002e) (w 0x3fc0188062802f 0x21fa00ec5fb0efe 0x21bc00b80e51642 0xaa412c4031800a))) (q (q (w 0x9b421d82570efe 0x14435c8b148203 0x1b7c21740518c42 0x16c438b871d118e) (w 0x294007888509a6 0x40400e8c8100a2 0x229444c80310bea 0x223c072883d01c6)) (q (w 0x21bc3af8827002e 0x341c031401d800a 0x281c1504031904e 0x231c5e18b4901ea) (w 0x1b64366867d0c36 0xc4c00840518512 0x237449388c50792 0x226442b873b18d6)))) (q (q (q (w 0x1e6c002886f104e 0xca008cc8106b6 0x4419180ab03c2 0x38c3af844b1902) (w 0x2df43cd401181fe 0x32c1b7808f0552 0x126404d80e701da 0x10ec07f80110062)) (q (w 0x1444dc887f0bea 0x16fc452889910ae 0x5c447883d01c6 0x21bc3af882703da) (w 0xa2c3bf8273000a 0x1022008c0e5003a 0x8e40084017800a 0x103c01d4011907a))) (q (q (w 0x21142d885ad1652 0xbb41398b79013e 0x3ec41c887f0bea 0xdf4154877f03c2) (w 0x234434f88e50b46 0x1ae435e867d0ce2 0x38c42b83310d82 0x7b418b80e5107a)) (q (w 0x209c002886f063e 0x4645280110ebe 0x4200ec4290089 0x2714562401181e6) (w 0xc6493835d068a 0x21bc44c8857083e 0xa0445288d3000a 0xee237803c8067))))))) (q (q (q (q (q (q (w 0x26b4442811509a2 0xeac01980cd0d56 0x44558281114a 0x1d7c008800510de) (w 0x20e44374033911e 0xce01988a5000a 0x444138225004d 0x9e019887f01c6)) (q (w 0x11b400287e110dd 0x1404640834b110a 0x223c3c08077010e 0x21bc00085e70872) (w 0x15fc019887f000a 0x1a9201ec0e3004e 0x63c25140518502 0x222031c46f028a))) (q (q (w 0x149404b82df0242 0x63c03185af197a 0x5142bf846f001e 0x1ec449d8722801f) (w 0x18e32986a90b62 0x10ac18980ad0b61 0xb9203bc6c9068a 0x1c0434285150382)) (q (w 0xd041d383011376 0xbd447c408789a6 0x21c03b8591139a 0x3c37d888509a6) (w 0x27c28b89c50c26 0x1445628927014a 0x21bc44c88570f36 0x1d7c07185bf114a)))) (q (q (q (w 0xcc43f800505b2 0xf44558281004e 0x2022007c88f0022 0x30426486350abe) (w 0x9e002886f0502 0x23e203bc62905c9 0x70461986570b26 0x18043d880770386)) (q (w 0xcc42c8875880ef 0xa0403b83a700c6 0x144378051062e 0x9c04f88571132) (w 0x1a3461982e080a3 0xcc449386c10c26 0xa0444c885709b6 0x27c052800510de))) (q (q (w 0xe840284063804e 0x226442b806300ee 0x1443783170502 0x3c3cd8027013e) (w 0xcc008875f114a 0x2de2007c03d1156 0x18d449e81331366 0x1c5a008c0c30c6e)) (q (w 0x1a7c19c402793e6 0x314008863b0136 0x60c16f839d18d6 0x38430481d516fe) (w 0x1d3c456800f0876 0x260c3bf80ff062e 0x22ac3cd800510de 0x21fc41e875f000e))))) (q (q (q (q (w 0x1bc4624011815e 0x22b400780111902 0x260c3bf83170e9e 0x22ac3cd800510de) (w 0x20f4057887f000e 0x78c447832f0ebe 0x3da008c00f107a 0x1bdc289815f034e)) (q (w 0x3542e483c30c82 0x1afc3968a07197e 0x19ec33e86350c8e 0xb0c5b383131786) (w 0xcbc2c7874f1306 0x44246822d115a 0x14c43af800510de 0x22ac00786090f36))) (q (q (w 0x20f4057887f000e 0xce21280308023 0x6546408c4917c5 0x3f40f28b970a2e) (w 0x27c03d868d067e 0x1b040298c6b00b2 0x249c46288c30efe 0x215c3cd81690662)) (q (w 0x10e43af80111132 0xc5c00780170bfa 0x21bc4558001111e 0x240c1064001800a) (w 0x18dc31a893d118e 0x244413403d8186 0x232c447882f05aa 0x22b431a8311062e)))) (q (q (q (w 0x1e6c27280c5118a 0x1d7c002800f10de 0x14600880010502 0x4600880f10001) (w 0x144378a470efd 0x2dfa000c75f0002 0x407e8b971902 0x79400888ad0be2)) (q (w 0x1440298c6b0776 0x6007875f002e 0x20e4447400f84aa 0x117432f86f08023) (w 0x9c43cd40178756 0x209c11f800080a3 0x8fc413406381be 0x3c3cd833300df))) (q (q (w 0x99448740878002 0x14441340898852 0x1443788a500a3 0x23e000823f001e) (w 0x111455282730071 0x22ac011800e8073 0x1dfc04781ed0072 0x3c4138063010e)) (q (w 0x40538001047e 0x3e5a183348003 0x612011c4070001 0x3a01cc7850aaa) (w 0x3e1d5883915c2 0x22343ae8a43160d 0x40048003001e 0x20e43be400f800a)))))) (q (q (q (q (q (w 0x1400480030ef2 0x3e011800f0002 0xc43b8317160d 0x2400782c70eee) (w 0x2f62007c001000a 0x21c4011c3ab0366 0x14436845914e2 0x1d5c4c1889080c7)) (q (w 0xa2c2148016810f 0xc5c58380178ec2 0x42038003010e 0x2fea043c00f00c6) (w 0x3c04388a71306 0xe406740878002 0x10a418b83ab17b2 0x207c41481290073))) (q (q (w 0x1e3c0318087104a 0x18e00780010006 0x2c7460d85070275 0x164c26d86e50e0a) (w 0x1b3436985550b22 0x118c06789ad11a6 0x21c41d5828b0852 0x14436884310ce)) (q (w 0x8a043c0010006 0xc3ab88910146 0x20fc41680388047 0x5c10d807911de) (w 0x22441d40178046 0x22340028a4300f2 0x5c45380010006 0x3c04380630002)))) (q (q (q (w 0x1de200bc001080e 0x143ba80031072 0x5e00b877d0002 0x1ddc0078a471441) (w 0x400282c710c6 0x100c000400f802e 0x1d4a007c00f002f 0x34143b2402388b2)) (q (w 0x2600488708073 0x35c00487d3070e 0x2cc441c8a2080c7 0x21c41c8832810f) (w 0x2400780d700c6 0x20ea031c0050002 0x4031808780f2 0x354503851680c7))) (q (q (w 0x1a3430d88c702ba 0x249c23086d90d9a 0x1da44fe40898756 0x1b6434682e10552) (w 0x23cc13984d108c2 0x2d7c44985e311fe 0x222442683ab0112 0x224422282ef0006)) (q (w 0xe1c044c00310ee 0x2460e58036811f 0x3c044c8390111 0x18c00280010012) (w 0x240448062812f 0x2d2044c00f000a 0x90447f881b04e6 0x111404780971106))))) (q (q (q (q (w 0x4004800f00c6 0x224510408f800a 0x342044c001011e 0x5bc45488ff04e6) (w 0x23e4538003111a 0x111404782411049 0x24031800f114e 0x100c0008089000a)) (q (w 0x14178400f8002 0x20e406b40638002 0x20ca044c00100c6 0x226000808900f2) (w 0x234c0c680210f21 0xc421886910ce 0x22400782810002 0x48c0004021800a))) (q (q (w 0x21344448030811f 0x234c01080010006 0x3c0448281031a 0x7a010c0211072) (w 0x1a7c3758345063a 0x231435e809f138a 0x3c14083f1158a 0x21dc18b8879108e)) (q (w 0x218c49380010006 0x7e0108089000a 0x285c29a8c1f0131 0x1bac1728b091476) (w 0x1af4346867111a2 0xf2445986c10d72 0xc649382810b22 0x1e4c562809f00ed)))) (q (q (q (w 0xc400f83a709b2 0xc5c43c88470502 0x224000800310ee 0x840028863001e) (w 0x27744e288f4803f 0x7b4461892106ba 0x21c14081728043 0x2254429800f1486)) (q (w 0x21b40008003111a 0x3e00f887d000a 0x7e21283a512e1 0x8c00188390ead) (w 0x42038005058e 0x40078bfb001e 0x13140138070801f 0x4201800e804f))) (q (q (w 0x20646828790801f 0x2403182810482 0x2004c001000a 0x1e43c6403181ae) (w 0x2418b80010e9e 0x18c03c881280c7 0xc601880010482 0x18e2fb8605107d)) (q (w 0x1dc2038c0790001 0xe7466d40778bf6 0x1cd403b80811256 0x24007803d00b6) (w 0x16640008003106a 0x11145838770807b 0xb7a03bc317154a 0x11c429985750716)))))))) (q (q (q (q (q (q (q (w 0x23cc29081cd0426 0x20414b8ba50106 0xf40518771088a 0x15dc2cc807704e6) (w 0x20d440988410b8a 0x9040388833107e 0xc00482cb00c6 0x100c000800f0062)) (q (w 0x2cf401040318002 0x7940354021862e 0x19c439a8067132e 0x16c3d88131026a) (w 0x23144e886c100a6 0xc5c461809f07e2 0x1c441a88371026 0x2400182410f1e))) (q (q (w 0xc4000800f0596 0xc431f80088063 0x18e1598794807b 0x1de413984451549) (w 0x224c031816712aa 0x3c00080031122 0xc4004881500c7 0x2c4c2b48b7280cf)) (q (w 0x31644f9866680d7 0x255461d806b110e 0x145c37e8c490642 0x874490835d138a) (w 0x125c4418783088a 0xb2c29888af1142 0xc5c0f68001001e 0x294018800911de)))) (q (q (q (w 0x312401c4071813e 0x41429940398ef6 0xe40408521039a 0xb2c10e89210a2e) (w 0x24477831703da 0x3c2cc80010062 0xe43c387928073 0xe60188009062e)) (q (w 0x1c401c87870f39 0x1e3c03380a5013e 0x2401e8063062e 0xa041f540398062) (w 0xc5c0138020807b 0x1e3c16c8231011e 0x722010c0310012 0x2d1408d8a51026a))) (q (q (w 0x18d433386eb05ba 0x239409986790d06 0x7b449083171876 0x1a0c623820a80c7) (w 0xacc33a88cb127a 0x198c03187930e4e 0x14c449084bd0a2e 0x21e404f80a503da)) (q (w 0x3c01e802110ee 0x400180090f1e 0x8601c80310502 0x40018815103d) (w 0xa7417240398012 0x11b451a86830db6 0x20740258b12807b 0x4e40c88a93007a))))) (q (q (q (q (w 0x12f428b864d1892 0x73401c80a5013e 0x1dbc222807b032a 0x3c165892711de) (w 0x2084001881f0f1e 0xe600480010062 0x1ccc1ce892b0101 0x5a455489dd0ede)) (q (w 0xe44158599062e 0x207c00782cb1052 0x8440d80010006 0x5fa01cc0310012) (w 0x207c41080390502 0x1e3c01880211036 0x5c00080030012 0x247200bc0010482))) (q (q (w 0xf743ce83c90b2a 0x23bc1ae89c113ba 0x224444e885b062e 0x17dc01880031442) (w 0x4004800f002e 0x2b340c680328043 0xc426888910ee 0x5f408840338502)) (q (w 0x234439582e51612 0x1ae435f80270d1a 0xb641f88aa90d82 0xabc18b858f0502) (w 0x8401985310232 0xc400b800f0c06 0x180c06480090002 0xc4000800f002e)))) (q (q (q (w 0x217c07440218042 0xc5c05482811142 0x180c441853112c2 0xc01088930062) (w 0x400780170bd6 0x101c4bb40098012 0x8c3c38740801f 0x4ca00bc0050012)) (q (w 0x5c0074021909e 0x140118335062e 0x420380091232 0x16401288508003) (w 0xc6c02b833c800b 0x3e1da82168013 0xec422780b916a5 0x2d6a00bc5f1036a))) (q (q (w 0x209a011c0010412 0x4203838503d2 0x10744a9879a804b 0x22b40f48ba5104e) (w 0x960008025080e 0x9445281e900a1 0x96203800108b2 0x23c401284050579)) (q (w 0x40d886b507fe 0x13400081f8804b 0x77408b82fd08ce 0x42c0846f00c2) (w 0x43c1e882cc804f 0x30bc2bd82cf00d2 0xda018c00114fa 0x742019c1470082)))))) (q (q (q (q (q (w 0xf940dc40398002 0x62c2d98b40807b 0xf42dd404182ca 0x4020403d8002) (w 0x12e00081e68083 0x120a028c3fd1155 0x18e44888947127e 0x1a1c345809d11d2)) (q (w 0x9cc170802f0d06 0x6bc011803d0efe 0x2dcc44785690ae2 0x139c16780270356) (w 0x226441e88a5056a 0x4025878f0226 0x209c452800b115a 0x2e000804b07fa))) (q (q (w 0x20f40258047104d 0x14407c800b0756 0x14c048402f87fa 0xfbc09f8ac30e76) (w 0x2c8c17f847f009a 0x9140fd80230032 0x14c41fe84450162 0x6600081130316)) (q (w 0x1a0c0608c391371 0x19ec465863d1222 0x1e6c01ec2b30e4e 0x12c41381b903d6) (w 0x166400c877f0226 0xff441e800b0756 0x1c1419640478002 0x70421384210c76)))) (q (q (q (w 0x1c4406081f30386 0xeac159803d13f2 0x11c04d879b00c3 0x1e3c23980190efe) (w 0xeac41e804b104e 0x223c01788ad0b32 0xff402880f90016 0x2c740048a8a8033)) (q (w 0x109c21086e512da 0x157405086830d0e 0xf403088b10ece 0x1dfc3cd83ab0566) (w 0x223c00c82730412 0x209c44c878f08e6 0x20f407c800b0096 0x26000805107fa))) (q (q (w 0x10402682fb10b1 0xec034825d13d6 0x15f4004846f031e 0x1441e6802f115a) (w 0x74400083fd0226 0x261fe80290002 0x55a005c3ab00b9 0x229200cc00102de)) (q (w 0x2bfc0c78827078e 0x44c00c888f0126 0xb3c03540198002 0x2a9c00081130bfa) (w 0x24c4b3402f8872 0x21bc00c887f005e 0x6600088ab0012 0xbe004802500c9))))) (q (q (q (q (w 0xc5c18f802103bd 0x6544138ad3111e 0x79c3bf88a51902 0x8d45d2834b00da) (w 0x21fc21c894d0bce 0x226400c88ad005e 0x21bc012875f10ae 0x441e88ab0012)) (q (w 0x6400384088033 0x1e00480251156 0x1c004c00106c1 0xec1858486800f) (w 0x44c00385a7031e 0x412540198002 0x4c402440218ebe 0x15c319819b03ea))) (q (q (w 0x314060801b00a6 0x8410d878f000e 0x1dfc05881fb016e 0x7da012c0010226) (w 0x2144a38a9904be 0x2344474868b0db2 0x18dc31a863d0c36 0x226410d878f004a)) (q (w 0x223c2c78073056a 0xad44b18007004e 0x9643f80070b1e 0x94017c0391079) (w 0x216401f8126804b 0x18cc00a819b0116 0x6c029805718d6 0x86c3c780c50182)))) (q (q (q (w 0x2dc01383cd0042 0x44c3bf80b103f6 0x4d417440158002 0x27ec458815b137e) (w 0x1e6c308821b0f1e 0x186c465868b0db2 0x5401ec6350c7a 0x9c447889902f2)) (q (w 0xb3c009878b0afa 0x5600080070226 0x4c43cd892913f5 0x66a013c007050e) (w 0x40298c6b03ca 0x5401380c5007f 0x812013c021114a 0xb8430882ab0562))) (q (q (w 0x234434586d90b62 0x18dc31e861b00aa 0x542148287004e 0x56452800708e6) (w 0x54013c1d11079 0x21fc4528025115a 0x21fc00580158002 0x244415c89b88017)) (q (w 0x19e433d82850e0a 0x86c3c787270486 0x7d43cd80258756 0x30400d80570c66) (w 0x5e410d878f018a 0x1c43f80150042 0x5e401e8001111e 0x1c43f8899111e))))))) (q (q (q (q (q (q (w 0x13f41528738807b 0xbdc1b8846706a6 0x11bc0c7803b04de 0x408980070b4e) (w 0x10a414380448083 0x22b4020888f007a 0x169c16c860f0016 0x5400385310436)) (q (w 0xfec000802710fe 0x164319400b90de 0x231446d8267124e 0x1e6c000821b0f1e) (w 0x7c02a8930802b 0x4c409a803f018a 0x226410d878f0c4a 0xc5c1ae8b3d02f2))) (q (q (w 0x223c18b80150852 0xb641f488a50062 0x2c003860b115a 0x216200ac87f0042) (w 0x13f40c581870066 0x15ec00c82f706e2 0x11bc0c7803b00d2 0x22b400a85310022)) (q (w 0x44c00385a70c16 0x9c000887f0016 0xbe45a240118002 0x60c3cd873b0566) (w 0x10ec1c288ad1902 0x7e099895e802b 0x1c18b80151562 0x4c57d80210016)))) (q (q (q (w 0x400882cf0226 0x223c00b82ea8027 0x4400582cf0026 0x15844d380948023) (w 0x31400d80c10cae 0x4cc00f8635050a 0xc5c0bc821b0f1e 0x22640038afb0027)) (q (w 0xc5c3128135063e 0x56447800b0042 0xf2437280750b59 0x9ac31a85570ab6) (w 0x5e410d878f0182 0x60200bc287062e 0x70c14684db01b6 0x28dc325894b023a))) (q (q (w 0xf5c46880170142 0x189409a8015050e 0x11cc447831f062e 0x229444c821b0f1e) (w 0x2c003801102f2 0x14fa005c0010042 0x18ec1d781c50a02 0x10c062873b078a)) (q (w 0x51c01b805300be 0x13f40c58187046e 0x6417b84d106e2 0x2c237818f0076) (w 0x8408980070b4e 0xbc0008011114a 0x2e4e1879a800f 0xbfc36c8c0d0455))))) (q (q (q (q (w 0x40628ac30c36 0x400381568023 0x6e2003c00106c2 0x405840158002) (w 0x660008208802f 0x18ca013c0010059 0x4122402d8002 0xce000825c8063)) (q (w 0x47a01dc0010295 0x4063403d8002 0xfe0ca804c8003 0x37413380570059) (w 0x2d84062801b0182 0x27a434186351162 0x20f43c788270f36 0x106025887f17ee))) (q (q (w 0x1184171807f0189 0x27a446f86830c6a 0x24140964043856a 0x11a4308404588c2) (w 0xe4020404789ba 0x1c44240398012 0x32fc1bf86648083 0x238423081c917e6)) (q (w 0x10c0bd819d11be 0x2bac30382b5047a 0x86c3c78899107a 0x1d7a021c0390042) (w 0x1022021c04300de 0x10c01c83e90176 0xe1419740438012 0x10c03c80390086)))) (q (q (q (w 0x11dc18082908087 0x251c2aa84cf0a86 0x1b7447487051246 0x142c36786cd0da6) (w 0x91c1a68461008a 0x16fc02088990756 0x86c3c780430a62 0x181a022c83d056a)) (q (w 0x10c01c8aeb064e 0x12c4134049856a 0x1245504045808a 0xc02185310072) (w 0x2a8401c4049808a 0x267c01d404d8006 0x17bc001881f0756 0x1140248531009a))) (q (q (w 0x242a001c0390086 0x10bc1f680050606 0x1b4436e88c712da 0xeac23086cf0d9a) (w 0xe43af80411132 0x1e400182510086 0x299406040038006 0x7c18f8635026a)) (q (w 0x1618b81330c4a 0x3ac00187510071 0xfec001c00310fe 0x209c1c2800309de) (w 0xe00184030096 0x1c9a00fc0090041 0xeac413879b1326 0xc456804f114a)))))) (q (q (q (q (q (w 0x15d443f803983d6 0x123423883cd07f6 0x21bc2be88ab0b32 0xee0038003115a) (w 0x1ed446d86831871 0xb2021c2b3161a 0x236c31a82670036 0x1e6c021c0430f6a)) (q (w 0xfa4059831f10fe 0x8441388ab0076 0xb82010c0070f1e 0x4201dc2790556) (w 0x2a02022c05b075a 0x1144b98a4f15aa 0xec4588b6d050a 0x12620e80be808b))) (q (q (w 0x2f6c36c861b1689 0x1e6a024c07d0092 0x209c44c8021008a 0x1165fc804110de) (w 0x6c4f281370059 0x1e6c15989fb0182 0x1a0c34388cb0c72 0x2fe4413878f008a)) (q (w 0xfc32b404581a6 0x7d400a87b1007a 0x94139828503d6 0xacc00881790c1a) (w 0xcc3cd80170756 0x11c402284d3079a 0x2264010878f091a 0x22b4437857d104e)))) (q (q (q (w 0x1c0018bf90082 0xce1438ae4804b 0x25cc14e89591509 0x28ac01d80490562) (w 0x209c44c846d05c2 0x104143801d10de 0x943bf842917f2 0x2b74345401d8042)) (q (w 0x84012877f003a 0x183200ec86f0052 0x1952012c8a509a6 0xd74023833111f6) (w 0xfa42368839167a 0x104010878f0006 0xa63af80a7003a 0x4d418f80050025))) (q (q (w 0x1e3c15983170c4a 0x7401488990042 0x16025879b104e 0x15c077808d0059) (w 0x2c0dd864700b2 0x25cc54081970cf6 0xb8401d8b6d050a 0x209c3cd8aa90566)) (q (w 0x2a72005c78f1132 0x345f883290116 0x128c5da8037005a 0x4c457b8053017a) (w 0x88c06080c50036 0x1a0c34388cb0c72 0x2aa439d81e50016 0x209c3c7879b0566))))) (q (q (q (q (w 0x445582d50a62 0x5c069857b0a32 0x22b4437813d10fe 0xc5fc8005111e) (w 0x1dfc019879a8017 0x445588270016 0x4f443f857b0a32 0x1444788ad10de)) (q (w 0xe400a40018006 0x8c00c8b6b007a 0x21fc00b85990062 0x4456886f07f6) (w 0x2aca005c003000e 0x27840e08189144a 0x36159803b16da 0x2b6430889bf0521))) (q (q (w 0x1c144888c290f86 0x1a14344868b11a2 0xeac0088057001a 0x2c455879b09a6) (w 0x22643c783fb10fe 0x21bc0028827110a 0x1c00088a517f2 0xb4c53c86d88017)) (q (w 0x1062006c2c101b2 0x1c4436c809d0c36 0x70432b800d1372 0x22c45b6828304ee) (w 0x2ffa006c2b30756 0x6c57b81a3013a 0x232c31c89fb0182 0x1e6c00686830d0e)))) (q (q (q (w 0x22643c783fb10fe 0x1dfc4528005104e 0x21bc5fc80010016 0x18d401a80c48003) (w 0x7c3cd80430f6a 0x2e3c788270002 0x36005821510fd 0x6fc0f28c6b0d6d)) (q (w 0xf84007879b0aa2 0x209c16a85190be2 0x21fc4568005111e 0xe001800d0016) (w 0x5411981550055 0x15cc1e883cf05be 0x1cec07e8323004e 0x22140128c7b04e6))) (q (q (w 0x22ac0068003114a 0x209c00083e90166 0x2c43f843b002e 0x164138afb000e) (w 0x143bf82870421 0xfa405988ab09a6 0x209c005887f0002 0x1c4428003114a)) (w 0x2401780090096 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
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
  intro h11 h16 h20 h28 h36 h44 h47 h52 h58 h59 h64 h79 h92 h106 h108 h122 h188
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720876 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4041,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u121 Z1280 121),(R u108 Z2255 108),Z3306⟩,⟨⟨Z400,Z4139,Z400,Z400⟩,Z1513,Z2586,Z3613⟩,⟨Z823,(R u36 Z1724 36),Z2806,Z3827⟩,⟨Z1102,(R u37 Z1970 37),(R u121 Z3039 121),Z3959⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4059,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R (R Z1365 u11 11) u28 28) u59 59),Z2333,Z3331⟩,⟨⟨Z470,Z4160,Z470,Z470⟩,Z1544,Z2641,Z3658⟩,⟨Z922,Z1791,Z2841,Z3878⟩,⟨(R u21 Z1141 21),(R u36 Z2017 36),(R u121 Z3144 121),(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4078,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u92 Z1429 92),(R u106 Z2372 106),Z3445⟩,⟨(R (R (R (R Z588 u11 11) u16 16) u28 28) u44 44),Z1571,(R Z2694 u100 100),Z3724⟩,⟨Z969,(R u37 Z1873 37),(R (R Z2884 u52 52) u64 64),(R Z3919 u79 79)⟩,⟨Z1191,(R Z2060 u100 100),(R (R (R Z3232 u47 47) u59 59) u64 64),Z4003⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4102,(R Z268 u5 5),(R Z268 u5 5)⟩,Z1447,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3545⟩,⟨Z714,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2773,Z3782⟩,⟨(R u21 Z1052 21),(R u37 Z1908 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3938⟩,⟨Z1225,(R u108 (R u106 Z2156 106) 108),Z3263,(R Z4021 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4045,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1305,(R u108 (R Z2274 u100 100) 108),Z3310⟩,⟨⟨Z405,Z4148,Z405,Z405⟩,Z1518,(R Z2592 u122 122),Z3617⟩,⟨(R u21 (R u1 Z847 1) 21),(R u106 Z1756 106),Z2814,Z3831⟩,⟨(R u85 Z1107 85),(R u101 Z1985 101),(R u108 (R u92 Z3097 92) 108),(R (R Z3963 u20 20) u79 79)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4063,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u92 Z1370 92),Z2345,Z3339⟩,⟨⟨(R Z484 u42 42),Z4164,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1553,Z2645,Z3665⟩,⟨Z929,Z1811,Z2851,Z3883⟩,⟨(R u85 Z1156 85),Z2025,Z3178,Z3985⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4086,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u92 Z1433 92),Z2379,Z3467⟩,⟨(R u108 (R u92 Z610 92) 108),Z1583,(R u101 (R u85 Z2736 85) 101),Z3749⟩,⟨Z980,(R u101 Z1890 101),Z2906,Z3923⟩,⟨(R Z1205 u20 20),(R u57 Z2076 57),(R (R Z3237 u47 47) u59 59),Z4009⟩⟩,⟨⟨⟨Z289,Z4127,Z289,Z289⟩,(R u85 Z1478 85),Z2485,Z3564⟩,⟨Z721,(R u92 Z1637 92),Z2791,Z3787⟩,⟨(R u85 Z1064 85),(R u101 Z1932 101),(R u121 Z2939 121),Z3942⟩,⟨Z1230,Z2170,Z3294,(R Z4027 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4049,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1314 u28 28) u58 58),(R u37 Z2285 37),Z3319⟩,⟨⟨(R u65 Z440 65),Z4152,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1530,(R (R Z2615 u52 52) u59 59),Z3635⟩,⟨(R u85 (R u65 Z873 65) 85),Z1765,Z2826,Z3861⟩,⟨(R u85 Z1112 85),(R u101 Z1995 101),(R u57 Z3111 57),(R Z3971 u79 79)⟩⟩,⟨⟨⟨Z87,Z4069,Z87,Z87⟩,Z1393,(R u106 Z2361 106),Z3415⟩,⟨(R u106 Z504 106),Z1558,Z2677,Z3672⟩,⟨Z936,(R u36 Z1822 36),Z2859,(R Z3900 u20 20)⟩,⟨(R u85 Z1166 85),Z2045,(R (R Z3184 u58 58) u64 64),Z3991⟩⟩,⟨⟨⟨Z139,Z4093,Z139,Z139⟩,(R u92 Z1437 92),Z2420,Z3505⟩,⟨(R (R Z670 u69 69) u79 79),Z1592,Z2753,Z3760⟩,⟨(R u92 Z1020 92),(R u101 Z1895 101),Z2910,Z3927⟩,⟨Z1217,(R u121 (R u106 Z2100 106) 121),Z3251,Z4013⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4131,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1493 85),Z2537,Z3570⟩,⟨(R (R (R Z746 u11 11) u16 16) u47 47),(R u37 (R u1 Z1666 1) 37),Z2795,Z3810⟩,⟨(R u85 Z1069 85),(R u101 Z1937 101),(R u121 Z2943 121),Z3946⟩,⟨(R u57 Z1245 57),(R (R (R (R Z2195 u11 11) u44 44) u47 47) u59 59),Z3298,(R (R Z4031 u20 20) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4055,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1339 u122 122),(R u101 Z2322 101),Z3325⟩,⟨⟨Z455,(R Z4156 u60 60),Z455,Z455⟩,Z1539,Z2626,Z3652⟩,⟨Z903,(R u36 Z1774 36),Z2837,Z3874⟩,⟨(R u21 Z1131 21),(R u101 Z1999 101),(R u121 Z3132 121),(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4074,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u92 Z1425 92),(R u106 Z2367 106),Z3434⟩,⟨Z558,Z1562,Z2684,Z3718⟩,⟨(R Z957 u20 20),(R (R u36 Z1840 36) u44 44),Z2875,Z3913⟩,⟨(R u85 Z1170 85),Z2053,(R Z3207 u122 122),Z3999⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4098 u60 60),(R u36 Z156 36),(R u36 Z156 36)⟩,(R u92 Z1441 92),(R Z2434 u79 79),Z3522⟩,⟨Z681,Z1606,Z2767,Z3764⟩,⟨(R u92 Z1035 92),(R u101 (R Z1904 u69 69) 101),(R u57 Z2925 57),Z3934⟩,⟨Z1221,(R u108 (R u106 Z2144 106) 108),Z3259,(R Z4017 u20 20)⟩⟩,⟨⟨⟨Z345,Z4135,Z345,Z345⟩,Z1504,(R (R Z2563 u52 52) u58 58),Z3577⟩,⟨Z814,(R u101 (R u65 Z1698 65) 101),Z2799,Z3823⟩,⟨(R u21 Z1077 21),Z1957,(R u121 Z3027 121),Z3954⟩,⟨(R u121 Z1268 121),Z2222,Z3302,Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4042,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1282,(R u108 (R u106 Z2261 106) 108),Z3307⟩,⟨⟨Z402,Z4140,Z402,Z402⟩,Z1514,(R Z2588 u122 122),Z3614⟩,⟨(R Z828 u79 79),(R u36 Z1728 36),Z2811,Z3828⟩,⟨(R u85 Z1103 85),(R u37 Z1971 37),(R u121 Z3040 121),Z3960⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4060,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R Z1366 u11 11) u28 28) u59 59),Z2339,Z3333⟩,⟨⟨Z471,Z4161,Z471,Z471⟩,Z1545,Z2642,Z3660⟩,⟨Z924,Z1808,Z2842,Z3879⟩,⟨(R u21 Z1142 21),Z2019,(R u121 Z3150 121),(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4083,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u92 Z1430 92),(R u106 Z2373 106),Z3446⟩,⟨(R (R (R Z589 u11 11) u28 28) u44 44),Z1572,(R u37 (R u21 Z2710 21) 37),Z3742⟩,⟨Z970,(R u37 Z1879 37),(R (R Z2885 u52 52) u64 64),Z3920⟩,⟨Z1197,(R Z2062 u100 100),(R (R Z3233 u59 59) u64 64),Z4004⟩⟩,⟨⟨⟨Z284,Z4124,Z284,Z284⟩,(R u21 Z1449 21),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3546⟩,⟨Z718,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2776,Z3783⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1910 37),(R u121 Z2935 121),Z3939⟩,⟨Z1226,(R u108 (R u106 Z2158 106) 108),Z3291,(R Z4024 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4046,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1310 u28 28) u58 58),Z2276,Z3314⟩,⟨⟨Z406,Z4149,Z406,Z406⟩,Z1519,(R Z2593 u122 122),Z3618⟩,⟨(R u21 (R u1 Z849 1) 21),Z1757,Z2815,Z3832⟩,⟨(R u85 Z1108 85),(R u101 Z1986 101),(R u108 (R u92 Z3098 92) 108),(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4064,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u92 Z1372 92),(R Z2351 u42 42),Z3341⟩,⟨⟨(R u106 Z492 106),(R Z4165 u60 60),(R u106 Z492 106),(R u106 Z492 106)⟩,Z1554,Z2646,Z3666⟩,⟨Z930,(R Z1813 u100 100),Z2852,Z3885⟩,⟨(R u85 Z1157 85),(R u36 Z2028 36),(R (R Z3179 u58 58) u64 64),Z3986⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4088,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u92 Z1434 92),Z2411,Z3495⟩,⟨Z618,Z1584,(R u101 (R u85 Z2742 85) 101),Z3756⟩,⟨Z982,(R u101 Z1891 101),Z2907,Z3924⟩,⟨Z1214,(R u57 Z2080 57),Z3240,Z4010⟩⟩,⟨⟨⟨Z293,Z4128,Z293,Z293⟩,(R u85 Z1481 85),Z2488,Z3566⟩,⟨Z722,(R u92 Z1638 92),Z2792,Z3789⟩,⟨(R u85 Z1065 85),(R u101 Z1933 101),(R u121 Z2940 121),(R Z3943 u20 20)⟩,⟨Z1235,(R (R (R Z2191 u44 44) u47 47) u59 59),Z3295,(R Z4028 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4050,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u92 Z1317 92),(R u101 Z2304 101),Z3321⟩,⟨⟨(R u65 Z441 65),Z4153,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1532,(R (R Z2616 u52 52) u59 59),Z3639⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1770 36),Z2829,Z3866⟩,⟨Z1128,(R u101 Z1996 101),(R u57 Z3112 57),(R Z3972 u79 79)⟩⟩,⟨⟨⟨Z88,Z4070,Z88,Z88⟩,(R u92 Z1422 92),(R u106 Z2362 106),Z3417⟩,⟨(R u106 Z505 106),Z1559,Z2678,Z3675⟩,⟨Z953,(R u36 Z1825 36),Z2862,Z3902⟩,⟨(R u85 Z1167 85),Z2046,Z3193,Z3992⟩⟩,⟨⟨⟨Z141,Z4095,Z141,Z141⟩,(R u92 Z1438 92),Z2425,Z3517⟩,⟨Z671,Z1597,Z2764,Z3761⟩,⟨(R u92 Z1024 92),(R u101 Z1896 101),Z2911,Z3930⟩,⟨Z1218,(R u121 Z2102 121),Z3252,Z4014⟩⟩,⟨⟨⟨Z332,Z4132,Z332,Z332⟩,Z1500,Z2541,Z3572⟩,⟨(R (R (R Z747 u11 11) u16 16) u47 47),(R u37 (R u1 Z1672 1) 37),Z2796,Z3817⟩,⟨(R u85 Z1073 85),(R u101 Z1938 101),(R u121 Z2944 121),Z3948⟩,⟨(R u57 Z1248 57),(R u108 Z2201 108),Z3299,(R Z4032 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4056,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1341,Z2325,Z3326⟩,⟨⟨Z459,(R Z4157 u60 60),Z459,Z459⟩,Z1540,Z2630,Z3653⟩,⟨(R Z906 u20 20),(R u36 Z1775 36),Z2838,Z3875⟩,⟨(R u21 Z1132 21),(R u101 Z2000 101),(R u121 Z3137 121),(R (R Z3978 u60 60) u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4075,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u92 Z1426 92),(R u106 Z2368 106),Z3436⟩,⟨Z565,Z1563,Z2686,Z3719⟩,⟨(R Z959 u20 20),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R Z2880 u52 52) u64 64),(R Z3915 u60 60)⟩,⟨(R u85 Z1171 85),Z2057,(R Z3209 u122 122),Z4000⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4099,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u92 Z1443 92),Z2435,Z3524⟩,⟨Z689,Z1608,Z2768,Z3775⟩,⟨Z1038,Z1905,(R u57 Z2926 57),Z3935⟩,⟨Z1222,(R u108 (R u106 Z2145 106) 108),Z3260,(R Z4018 u20 20)⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u79 79),Z4136,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1507,(R (R Z2565 u52 52) u58 58),Z3578⟩,⟨Z817,(R u101 (R u65 Z1703 65) 101),Z2802,Z3824⟩,⟨(R u21 Z1078 21),Z1958,(R u121 Z3036 121),Z3955⟩,⟨(R u121 Z1271 121),(R u108 (R u106 Z2250 106) 108),Z3303,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4043,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1288,(R u108 (R u106 Z2262 106) 108),Z3308⟩,⟨⟨Z403,(R Z4145 u60 60),Z403,Z403⟩,Z1515,(R Z2589 u122 122),Z3615⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1737 u42 42),Z2812,Z3829⟩,⟨(R u85 Z1104 85),(R u37 Z1974 37),(R u121 Z3041 121),(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4061,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1367 u11 11) u59 59),Z2343,Z3335⟩,⟨⟨Z473,(R Z4162 u60 60),Z473,Z473⟩,Z1546,Z2643,Z3661⟩,⟨Z925,Z1809,Z2849,Z3880⟩,⟨(R u21 Z1144 21),(R u36 Z2022 36),Z3155,Z3983⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4084,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u92 Z1431 92),(R u106 Z2374 106),Z3460⟩,⟨(R (R (R (R Z590 u11 11) u16 16) u28 28) u44 44),Z1577,(R u37 (R u21 Z2716 21) 37),Z3746⟩,⟨Z971,(R u37 (R Z1888 u5 5) 37),Z2889,Z3921⟩,⟨Z1202,(R Z2063 u100 100),(R (R (R Z3234 u47 47) u59 59) u64 64),Z4007⟩⟩,⟨⟨⟨Z287,Z4125,Z287,Z287⟩,(R u21 Z1455 21),(R u108 Z2466 108),Z3551⟩,⟨Z719,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2778,Z3784⟩,⟨(R u85 Z1060 85),(R u37 Z1913 37),(R u121 Z2936 121),(R Z3940 u79 79)⟩,⟨Z1227,(R u106 Z2161 106),Z3292,(R Z4025 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4047 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1311 u28 28) u58 58),(R u37 Z2281 37),Z3315⟩,⟨⟨(R u1 Z411 1),Z4150,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1520,Z2594,Z3619⟩,⟨(R u85 (R u65 Z862 65) 85),(R u106 Z1758 106),Z2823,Z3835⟩,⟨(R u85 Z1109 85),(R u101 Z1987 101),Z3105,(R Z3966 u79 79)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4065,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u92 Z1375 92),(R Z2354 u42 42),Z3378⟩,⟨⟨(R u106 Z495 106),(R Z4166 u60 60),(R u106 Z495 106),(R u106 Z495 106)⟩,Z1556,Z2674,Z3668⟩,⟨Z932,(R Z1814 u100 100),Z2855,Z3886⟩,⟨(R u85 Z1158 85),(R u36 Z2029 36),(R (R Z3180 u58 58) u64 64),Z3987⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4089,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u92 Z1435 92),Z2414,Z3500⟩,⟨Z622,Z1586,(R u101 (R u85 Z2745 85) 101),Z3758⟩,⟨Z983,(R u101 Z1892 101),Z2908,Z3925⟩,⟨Z1215,(R u121 (R u106 Z2093 106) 121),Z3245,(R Z4011 u60 60)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4129,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1488 85),(R u57 Z2490 57),Z3568⟩,⟨Z723,Z1656,Z2793,Z3791⟩,⟨(R u85 Z1066 85),(R u101 Z1934 101),(R u121 Z2941 121),Z3944⟩,⟨(R u57 Z1239 57),(R (R (R (R Z2193 u11 11) u44 44) u47 47) u59 59),Z3296,(R Z4029 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4051,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u92 Z1325 92),(R u101 Z2311 101),Z3322⟩,⟨⟨(R u65 Z443 65),Z4154,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1533,(R (R Z2618 u52 52) u59 59),Z3641⟩,⟨Z883,(R u36 Z1771 36),Z2830,Z3868⟩,⟨Z1129,(R u101 Z1997 101),(R u57 Z3117 57),(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4072,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u92 Z1423 92),Z2365,Z3432⟩,⟨Z546,Z1560,Z2680,Z3680⟩,⟨Z954,(R u36 Z1831 36),Z2863,Z3903⟩,⟨(R u85 Z1168 85),Z2051,(R Z3205 u122 122),Z3997⟩⟩,⟨⟨⟨Z146,Z4096,Z146,Z146⟩,(R u92 Z1439 92),(R Z2430 u79 79),Z3519⟩,⟨Z676,(R Z1600 u79 79),Z2765,Z3762⟩,⟨(R u92 Z1026 92),(R u101 Z1898 101),(R u57 Z2923 57),Z3931⟩,⟨Z1219,(R u121 Z2106 121),Z3257,Z4015⟩⟩,⟨⟨⟨Z333,Z4133,Z333,Z333⟩,Z1501,Z2560,Z3574⟩,⟨(R (R (R Z749 u11 11) u16 16) u47 47),(R u37 (R u1 Z1677 1) 37),Z2797,Z3820⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1939 101),(R (R u121 Z2945 121) u122 122),Z3951⟩,⟨(R u57 Z1251 57),(R u108 Z2203 108),Z3300,(R Z4033 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4057,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1363 u28 28) u59 59),Z2329,Z3327⟩,⟨⟨Z460,Z4158,Z460,Z460⟩,Z1541,Z2636,Z3654⟩,⟨(R Z907 u20 20),Z1782,Z2839,Z3876⟩,⟨(R u21 Z1133 21),Z2011,(R u121 Z3138 121),(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4076 u60 60),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u92 Z1427 92),Z2370,Z3437⟩,⟨(R (R (R Z586 u11 11) u16 16) u28 28),Z1566,Z2688,Z3721⟩,⟨Z967,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R Z2881 u52 52) u64 64),Z3917⟩,⟨Z1180,(R Z2058 u100 100),(R Z3210 u122 122),Z4001⟩⟩,⟨⟨⟨Z173,Z4100,Z173,Z173⟩,(R u92 Z1444 92),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3525⟩,⟨Z690,(R (R Z1627 u16 16) u28 28),Z2770,Z3776⟩,⟨(R u21 Z1044 21),(R u37 Z1906 37),(R u57 Z2927 57),Z3936⟩,⟨Z1223,(R u106 Z2152 106),Z3261,(R Z4019 u20 20)⟩⟩,⟨⟨⟨Z353,Z4137,Z353,Z353⟩,Z1511,(R (R Z2567 u52 52) u58 58),Z3579⟩,⟨Z818,(R u101 (R u65 Z1704 65) 101),Z2803,Z3825⟩,⟨(R u21 Z1080 21),(R u37 Z1959 37),(R u121 Z3037 121),Z3957⟩,⟨(R u121 Z1274 121),(R u108 (R u106 Z2252 106) 108),Z3304,Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4044,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1293,(R u108 (R u106 Z2265 106) 108),Z3309⟩,⟨⟨Z404,Z4147,Z404,Z404⟩,Z1516,(R Z2591 u122 122),Z3616⟩,⟨(R u21 (R u1 Z842 1) 21),(R u106 Z1755 106),Z2813,Z3830⟩,⟨(R u85 Z1106 85),(R Z1983 u47 47),(R u108 (R u92 Z3088 92) 108),(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4062 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u92 Z1369 92),Z2344,Z3337⟩,⟨⟨Z476,Z4163,Z476,Z476⟩,Z1547,Z2644,Z3663⟩,⟨Z927,Z1810,Z2850,Z3881⟩,⟨(R u21 Z1145 21),(R u36 Z2023 36),Z3158,Z3984⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4085,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u92 Z1432 92),Z2375,Z3465⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1580,(R u37 (R u21 Z2720 21) 37),Z3747⟩,⟨Z972,(R u101 Z1889 101),Z2890,(R Z3922 u20 20)⟩,⟨(R Z1203 u20 20),Z2064,(R (R (R Z3236 u47 47) u59 59) u64 64),Z4008⟩⟩,⟨⟨⟨Z288,Z4126,Z288,Z288⟩,(R u85 Z1475 85),(R u108 Z2468 108),Z3563⟩,⟨Z720,(R u92 Z1633 92),Z2790,Z3786⟩,⟨(R u85 Z1062 85),Z1931,(R u121 Z2938 121),Z3941⟩,⟨Z1228,(R (R u106 Z2168 106) u122 122),Z3293,(R Z4026 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4048,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1312 u28 28) u58 58),(R u37 Z2284 37),Z3316⟩,⟨⟨(R u65 Z434 65),(R Z4151 u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1529,Z2613,Z3620⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1761 u100 100),Z2824,Z3854⟩,⟨(R u85 Z1111 85),(R u101 Z1988 101),(R u57 Z3106 57),(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4066,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1379,(R u106 Z2356 106),Z3390⟩,⟨⟨(R u106 Z503 106),Z4167,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1557,Z2675,Z3670⟩,⟨Z934,(R u36 Z1819 36),Z2856,Z3899⟩,⟨(R u85 Z1159 85),(R u36 Z2030 36),(R (R Z3181 u58 58) u64 64),Z3988⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4090,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u92 Z1436 92),Z2416,Z3501⟩,⟨(R Z643 u5 5),Z1588,(R u101 (R u85 Z2746 85) 101),Z3759⟩,⟨(R u92 Z1017 92),(R u101 Z1894 101),Z2909,Z3926⟩,⟨Z1216,(R u121 (R u106 Z2096 106) 121),Z3247,(R Z4012 u60 60)⟩⟩,⟨⟨⟨Z300,(R Z4130 u60 60),Z300,Z300⟩,(R u85 Z1490 85),(R u121 Z2516 121),Z3569⟩,⟨(R (R Z745 u11 11) u16 16),Z1659,Z2794,Z3792⟩,⟨(R u85 Z1068 85),(R u101 Z1935 101),(R u121 Z2942 121),Z3945⟩,⟨(R u57 Z1242 57),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3297,(R Z4030 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4052,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u92 Z1328 92),(R u101 Z2317 101),Z3323⟩,⟨⟨(R u65 Z449 65),Z4155,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1536,(R Z2620 u59 59),Z3649⟩,⟨Z901,(R u36 Z1773 36),Z2832,Z3873⟩,⟨(R u21 Z1130 21),(R u101 Z1998 101),(R u57 Z3118 57),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4073,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u92 Z1424 92),(R u106 Z2366 106),Z3433⟩,⟨Z554,Z1561,Z2682,Z3716⟩,⟨Z956,(R (R (R u36 Z1839 36) u44 44) u52 52),Z2869,Z3905⟩,⟨(R u85 Z1169 85),Z2052,(R Z3206 u122 122),Z3998⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4097 u60 60),(R u36 Z150 36),(R u36 Z150 36)⟩,(R u92 Z1440 92),(R Z2432 u79 79),Z3521⟩,⟨Z678,(R Z1603 u79 79),Z2766,Z3763⟩,⟨(R u92 Z1030 92),(R u101 Z1901 101),(R u57 Z2924 57),Z3933⟩,⟨Z1220,(R u121 Z2109 121),Z3258,Z4016⟩⟩,⟨⟨⟨Z336,Z4134,Z336,Z336⟩,Z1503,(R (R Z2562 u52 52) u58 58),Z3575⟩,⟨(R (R Z750 u11 11) u47 47),(R u101 (R u65 Z1692 65) 101),Z2798,Z3821⟩,⟨Z1076,(R u101 Z1941 101),(R u121 Z3026 121),Z3952⟩,⟨(R u121 Z1265 121),Z2214,Z3301,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4058,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R Z1364 u11 11) u28 28) u59 59),Z2332,Z3328⟩,⟨⟨Z462,Z4159,Z462,Z462⟩,Z1542,Z2639,Z3656⟩,⟨Z920,Z1785,Z2840,Z3877⟩,⟨(R u21 Z1140 21),(R u36 Z2016 36),(R u121 Z3143 121),(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4077,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u92 Z1428 92),Z2371,Z3439⟩,⟨(R (R (R Z587 u11 11) u16 16) u44 44),Z1570,Z2691,Z3722⟩,⟨Z968,(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z2883 u64 64),Z3918⟩,⟨Z1182,(R Z2059 u100 100),Z3211,Z4002⟩⟩,⟨⟨⟨Z179,Z4101,Z179,Z179⟩,(R u92 Z1446 92),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3528⟩,⟨Z709,(R (R Z1628 u28 28) u64 64),Z2771,Z3778⟩,⟨(R u21 Z1050 21),(R u37 Z1907 37),(R u57 Z2928 57),(R Z3937 u60 60)⟩,⟨Z1224,(R u108 (R u106 Z2154 106) 108),Z3262,(R Z4020 u20 20)⟩⟩,⟨⟨⟨Z372,(R Z4138 u60 60),Z372,Z372⟩,Z1512,Z2579,Z3610⟩,⟨Z819,Z1712,Z2804,Z3826⟩,⟨(R u21 Z1083 21),(R u37 Z1961 37),(R u121 Z3038 121),(R Z3958 u60 60)⟩,⟨(R u121 Z1277 121),(R u108 (R u106 Z2253 106) 108),Z3305,Z4040⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
