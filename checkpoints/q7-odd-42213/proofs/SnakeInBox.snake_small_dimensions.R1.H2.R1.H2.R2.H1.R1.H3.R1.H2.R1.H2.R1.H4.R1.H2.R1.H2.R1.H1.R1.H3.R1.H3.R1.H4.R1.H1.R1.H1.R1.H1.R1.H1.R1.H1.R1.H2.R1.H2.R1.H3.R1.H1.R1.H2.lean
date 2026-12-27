import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2737702 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98966247473176) (lf 57349) (lf 57349)) (lf 8486322024707295297670) (lf 1679437) (lf 9298240007368015970476)) (node (node (lf 84122371432583) (lf 1925155) (lf 84122371432583) (lf 84122371432583)) (lf 4228243471) (lf 1728661) (lf 1728691)) (node (node (lf 10537312403) (lf 123159664394326) (lf 10537312403) (lf 10537312403)) (lf 34088551858198) (lf 139103322218653) (lf 141304224751857)) (node (lf 52231030431767) (lf 69823216672815) (lf 60480052543558) (lf 3293509))) (node (node (node (lf 1089541) (lf 92369446043676) (lf 1089541) (lf 1089541)) (lf 97318121808009) (lf 5436465223) (lf 140203907735759)) (node (node (lf 86321394720901) (lf 126455112319016) (lf 86321394720901) (lf 86321394720901)) (lf 3288719377) (lf 14430036119) (lf 8389615707)) (node (node (lf 17044108140551) (lf 15772450916) (lf 17044108140551) (lf 17044108140551)) (lf 101717107974313) (lf 69825364451415) (lf 3350935)) (node (lf 1368227) (lf 13758963909) (lf 128108608659657) (lf 3293521))) (node (node (node (lf 13221601413) (lf 11274616862) (lf 13221601413) (lf 13221601413)) (lf 1433773) (lf 16040845519) (lf 62129789599792)) (node (node (lf 7674638247921714299016) (lf 138550545711156) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030833321) (lf 1646745) (lf 141304224768237)) (node (node (lf 100615582834823) (lf 139654083887216) (lf 100615582834823) (lf 100615582834823)) (lf 1007675) (lf 1843297) (lf 3277083)) (node (lf 125905692598437) (lf 127008023060679) (lf 132506789159081) (lf 3211631))) (node (node (node (lf 13355786375) (lf 12080021539) (lf 13355786375) (lf 13355786375)) (lf 368653) (lf 132505178595473) (lf 1007715)) (node (node (lf 14161191059) (lf 15302418532) (lf 14161191059) (lf 14161191059)) (lf 12282388627) (lf 9224371956933029675162) (lf 141304358756543)) (node (lf 10404369013426366930962) (lf 3557138461) (lf 59380406698020) (lf 3260715)) (node (lf 56628540203047) (lf 14027399305) (lf 62129722466349) (lf 100065222246416)))) (node (node (node (node (lf 286727) (lf 117657945423896) (lf 286727) (lf 286727)) (lf 26940786663433) (lf 5436448781) (lf 62129856897071)) (node (node (lf 110512261111943) (lf 16644333688) (lf 110512261111943) (lf 110512261111943)) (lf 12819243183) (lf 1613973) (lf 16712130743)) (node (node (lf 99516071190661) (lf 131955757547606) (lf 99516071190661) (lf 99516071190661)) (lf 101717107957927) (lf 139103053652125) (lf 1157564759124345056)) (node (lf 423372451913875470) (lf 140200551833775) (lf 128108608413863) (lf 3227975))) (node (node (node (lf 4630585349) (lf 13423050780) (lf 4630585349) (lf 4630585349)) (lf 101716705222793) (lf 6375989319) (lf 140203773452463)) (node (node (lf 918828891648401540) (lf 138549740404776) (lf 918828891648401540) (lf 918828891648401540)) (lf 62125695672361) (lf 9076798001593970114710) (lf 13946306041455445753914)) (node (node (lf 47830433718279) (lf 139653278580836) (lf 47830433718279) (lf 47830433718279)) (lf 136901614297257) (lf 52232641437727) (lf 3293449)) (node (lf 29140078370853) (lf 125907571875973) (lf 132506789404841) (lf 3277149))) (node (node (node (lf 1105927) (lf 1638430) (lf 1105927) (lf 1105927)) (lf 1433763) (lf 1712209) (lf 132507192107217)) (node (node (lf 1204243) (lf 117659958689846) (lf 1204243) (lf 1204243)) (lf 1080961229026328720) (lf 1117015867253129368) (lf 140754468946140)) (node (lf 963853893275631750) (lf 16845856923) (lf 6510329936) (lf 3227941)) (node (lf 125906229502117) (lf 7896134315035445444742) (lf 9150666052579047833768) (lf 3342703))) (node (node (node (lf 11208417415) (lf 1597475) (lf 11208417415) (lf 11208417415)) (lf 15906250925) (lf 132505178546321) (lf 811059)) (node (node (lf 1220629) (lf 16644595832) (lf 1220629) (lf 1220629)) (lf 3557072917) (lf 68725987057741) (lf 9445881521099734106334)) (node (lf 119859250954395) (lf 4228341815) (lf 130307766132901) (lf 3227955)) (node (lf 88859811120685952352403462) (lf 745549) (lf 13429788193594314162220) (lf 123154966773776)))) (node (node (node (node (lf 1335429) (lf 15771828248) (lf 1335429) (lf 1335429)) (lf 26391030841352) (lf 6241755149) (lf 69826438291503)) (node (node (lf 92919001325701) (lf 17046986878) (lf 92919001325701) (lf 92919001325701)) (lf 11745419407) (lf 47834326425623) (lf 16577781975)) (node (node (lf 10537312389) (lf 125359358771296) (lf 10537312389) (lf 10537312389)) (lf 100617327796375) (lf 69825498701915) (lf 3187075)) (node (lf 123156108116120) (lf 507952) (lf 9076870068535266394310) (lf 3195211))) (node (node (node (lf 4630683653) (lf 126454307012636) (lf 4630683653) (lf 4630683653)) (lf 8560081976655523119240) (lf 7449731087) (lf 9372022478413690945710)) (node (node (lf 9961593105864873598982) (lf 13423247412) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 3288670225) (lf 1761433) (lf 17114816731)) (node (node (lf 47832446984211) (lf 138553901154406) (lf 47832446984211) (lf 47832446984211)) (lf 833265998702641304) (lf 140202833862875) (lf 3293455)) (node (lf 55528088969221) (lf 8412634141899923931268) (lf 136905372803301) (lf 3211615))) (node (node (node (lf 4764803079) (lf 15435874334) (lf 4764803079) (lf 4764803079)) (lf 1925307) (lf 62128917192781) (lf 132507057660081)) (node (node (lf 5570207763) (lf 15772074038) (lf 5570207763) (lf 5570207763)) (lf 3557187603) (lf 8255152219) (lf 69827243663423)) (node (lf 13745371906056) (lf 1024059) (lf 17248821409) (lf 3211559)) (node (lf 8412490009117514285188) (lf 110514274869385) (lf 1925347) (lf 3277179))) (node (node (node (lf 1122313) (lf 14362001443) (lf 1122313) (lf 1122313)) (lf 1062946280693858444) (lf 6107619411) (lf 2023651)) (node (node (lf 29139004497941) (lf 15034024032) (lf 29139004497941) (lf 29139004497941)) (lf 101167217918116) (lf 12839492372788972978204) (lf 9445881518900173848766)) (node (lf 1946329101) (lf 4228309023) (lf 1062977070778040484) (lf 3309885)) (node (lf 100616656707719) (lf 1679555) (lf 132507057823917) (lf 136349106503696)))) (node (node (node (node (lf 1597575) (lf 139648178307096) (lf 1597575) (lf 1597575)) (lf 101716705222823) (lf 13758931085) (lf 13503584176538181550126)) (node (node (lf 110512261243017) (lf 13423149096) (lf 110512261243017) (lf 110512261243017)) (lf 8781505959783715618958) (lf 47834259308566) (lf 17249018041)) (node (node (lf 1237015) (lf 136354475212896) (lf 1237015) (lf 1237015)) (lf 9076653869361651925142) (lf 53332690001951) (lf 3260675)) (node (lf 319523) (lf 1859779) (lf 9076870068535266164902) (lf 3342667))) (node (node (node (lf 10000343173) (lf 138548935098396) (lf 10000343173) (lf 10000343173)) (lf 385069) (lf 16040730831) (lf 62129856716849)) (node (node (lf 216182128902242312) (lf 126455917625396) (lf 216182128902242312) (lf 216182128902242312)) (lf 91882494582086001678942224) (lf 1843401) (lf 2072701)) (node (node (lf 47832446984199) (lf 16913358972) (lf 47832446984199) (lf 47832446984199)) (lf 1531963) (lf 140202699579599) (lf 3326229)) (node (lf 88255274378863047984037892) (lf 1468220762757849094) (lf 136904835899561) (lf 3260781))) (node (node (node (lf 4765048839) (lf 16912449566) (lf 4765048839) (lf 4765048839)) (lf 401453) (lf 12396644407632502292496) (lf 8892402629997261095088)) (node (node (lf 3025491222364862709779) (lf 139650191573046) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12282405043) (lf 14967087323) (lf 69827176415294)) (node (lf 10268893321) (lf 1024053) (lf 8634112179769926238370) (lf 3326247)) (node (lf 56628003282983) (lf 14027399365) (lf 62129722662989) (lf 9663922192))) (node (node (node (lf 22541666164741) (lf 15301640227) (lf 22541666164741) (lf 22541666164741)) (lf 7449485359) (lf 1728659) (lf 2056403)) (node (node (lf 10182836931262867980292) (lf 16107765872) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 101167217803412) (lf 139103053766813) (lf 141304359002337)) (node (lf 88521223397517) (lf 8523341855) (lf 1892455) (lf 3350935)) (node (lf 127005875298439) (lf 1925327) (lf 139104127590573) (lf 10200793112))))) (node (node (node (node (node (lf 155653) (lf 100065759117336) (lf 155653) (lf 155653)) (lf 1384489) (lf 5436448837) (lf 1957999)) (node (node (lf 92918464454791) (lf 1925283) (lf 92918464454791) (lf 92918464454791)) (lf 7449600047) (lf 14161584277) (lf 1126035161941164210)) (node (node (lf 12147925139) (lf 125358687682646) (lf 12147925139) (lf 12147925139)) (lf 30239925518358) (lf 16980353229) (lf 141304224751841)) (node (lf 279240221072211982) (lf 69823216672799) (lf 60480052543526) (lf 3342661))) (node (node (node (lf 872488965) (lf 98966515908636) (lf 872488965) (lf 872488965)) (lf 128104984289445) (lf 6376005711) (lf 140203907735727)) (node (node (lf 95117487743109) (lf 15771959336) (lf 95117487743109) (lf 95117487743109)) (lf 7583703087) (lf 122609976631447) (lf 8389615675)) (node (node (lf 30238650343447) (lf 131956697071716) (lf 30238650343447) (lf 30238650343447)) (lf 101717107974297) (lf 52232909938719) (lf 3178761)) (node (lf 1466531) (lf 125907840344261) (lf 128108608659625) (lf 3342673))) (node (node (node (lf 11074183301) (lf 12080021534) (lf 11074183301) (lf 11074183301)) (lf 1417379) (lf 14966972559) (lf 62129655382064)) (node (node (lf 7674638256168252850316) (lf 139650057355316) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030833297) (lf 2039961) (lf 141304224653533)) (node (node (lf 118209782161559) (lf 138555109113976) (lf 118209782161559) (lf 118209782161559)) (lf 4228341811) (lf 53332690051153) (lf 3293467)) (node (lf 99517145063557) (lf 127007083520135) (lf 9150666052579048063176) (lf 3244399))) (node (node (node (lf 10134610055) (lf 12080930868) (lf 10134610055) (lf 10134610055)) (lf 892973) (lf 132505178579145) (lf 1007699)) (node (node (lf 10403111059) (lf 15436636262) (lf 10403111059) (lf 10403111059)) (lf 12550824083) (lf 1810525) (lf 140204578824415)) (node (lf 10404369013426501148690) (lf 8389042221) (lf 55531914428452) (lf 3309867)) (node (lf 56628540137479) (lf 15638012041) (lf 68726792429645) (lf 13087408144)))) (node (node (node (node (lf 1161947396767268868) (lf 123155503644696) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 26940786647049) (lf 6241755205) (lf 69826572574799)) (node (node (lf 84122371432581) (lf 16912449571) (lf 84122371432581) (lf 84122371432581)) (lf 11879702671) (lf 120960373522580) (lf 17114783975)) (node (node (lf 10268876933) (lf 136353804124246) (lf 10268876933) (lf 10268876933)) (lf 105015777091751) (lf 9298167940976811278492) (lf 1157564758855909600)) (node (lf 423372451913842702) (lf 105015844192430) (lf 127008828350631) (lf 3293511))) (node (node (node (lf 1409392645) (lf 117658213859356) (lf 1409392645) (lf 1409392645)) (lf 128105521225897) (lf 7449731143) (lf 131407143362735)) (node (node (lf 918828892453707908) (lf 139649252048936) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288702993) (lf 1843415) (lf 17114833147)) (node (node (lf 47832447000599) (lf 15772467302) (lf 47832447000599) (lf 47832447000599)) (lf 136901614297241) (lf 69825364418591) (lf 3326217)) (node (lf 55528357437477) (lf 15369609413) (lf 136904835915977) (lf 3293533))) (node (node (node (lf 1006706695) (lf 14362001438) (lf 1006706695) (lf 1006706695)) (lf 1532079) (lf 62128917192783) (lf 141303419347177)) (node (node (lf 1543675923) (lf 123157516910646) (lf 1543675923) (lf 1543675923)) (lf 1466419) (lf 1794139) (lf 139105000063196)) (node (lf 1253401) (lf 1126004372998078618) (lf 6510313552) (lf 3309861)) (node (lf 125905692565637) (lf 8486430125394151096454) (lf 9150666052578913616040) (lf 3252619))) (node (node (node (lf 13355901063) (lf 1597603) (lf 13355901063) (lf 13355901063)) (lf 11611185293) (lf 132506252353681) (lf 679987)) (node (node (lf 15944596496403) (lf 16913031292) (lf 15944596496403) (lf 15944596496403)) (lf 29140413874196) (lf 53332555702301) (lf 9445881521099734106302)) (node (lf 119859250946194) (lf 4228341791) (lf 128108474179749) (lf 3309875)) (node (lf 100617059377319) (lf 745551) (lf 13429788191944442740780) (lf 125353990062096)))) (node (node (node (node (lf 1597573) (lf 131951596797976) (lf 1597573) (lf 1597573)) (lf 26391030824968) (lf 3984911095072614285324) (lf 69826438094895)) (node (node (lf 110512261111941) (lf 98967321215016) (lf 110512261111941) (lf 110512261111941)) (lf 16040452263) (lf 52232641372183) (lf 16577781943)) (node (node (lf 12147990677) (lf 126458870415456) (lf 12147990677) (lf 12147990677)) (lf 105015642742935) (lf 53332690034719) (lf 3195139)) (node (lf 123156108083344) (lf 1614019) (lf 9076870068535266394278) (lf 3244363))) (node (node (node (lf 4630814725) (lf 15771861020) (lf 4630814725) (lf 4630814725)) (lf 8560118005452542083208) (lf 4058707078566841466894) (lf 1974385)) (node (node (lf 113261375774854) (lf 117659824472116) (lf 113261375774854) (lf 113261375774854)) (lf 7583703081) (lf 15101255881) (lf 17114816699)) (node (node (lf 30238650327047) (lf 139653412798566) (lf 30238650327047) (lf 30238650327047)) (lf 1116994424628740248) (lf 140202833862871) (lf 3178773)) (node (lf 55528357404677) (lf 1630279) (lf 132506789388489) (lf 3318163))) (node (node (node (lf 2617368583) (lf 1925150) (lf 2617368583) (lf 2617368583)) (lf 1053944579064430754) (lf 53331750395921) (lf 141303419314353)) (node (node (lf 1812127763) (lf 131953610063926) (lf 1812127763) (lf 1812127763)) (lf 3959873587) (lf 6241869851) (lf 69826438225983)) (node (lf 1677901832) (lf 8389091381) (lf 1859683) (lf 3227943)) (node (lf 8412526040113556504708) (lf 15638012103) (lf 2056427) (lf 3309947))) (node (node (node (lf 13745036271623) (lf 14362632278) (lf 13745036271623) (lf 13745036271623)) (lf 1433647) (lf 5839151123) (lf 2023635)) (node (node (lf 29138736029701) (lf 15302459492) (lf 29138736029701) (lf 29138736029701)) (lf 101167217918100) (lf 12839492374438441746460) (lf 9408965512754617893054)) (node (lf 6241361941) (lf 8523341879) (lf 1044961022799544484) (lf 3211583)) (node (lf 127005875314855) (lf 1794253) (lf 139104396091597) (lf 138548129792016)))) (node (node (node (node (lf 1335443) (lf 10469228572) (lf 1335443) (lf 1335443)) (lf 128104984289447) (lf 15906611405) (lf 140203907735783)) (node (node (lf 7379382255801213173892) (lf 117659019165736) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1450033) (lf 51682885550102) (lf 1153058410315186360)) (node (node (lf 17044108140563) (lf 138553498501216) (lf 17044108140563) (lf 17044108140563)) (lf 9076626847213796245654) (lf 69825498701903) (lf 3293443)) (node (lf 417827) (lf 1613893) (lf 9076870067985174806694) (lf 3178833))) (node (node (node (lf 11074084997) (lf 139648446742556) (lf 11074084997) (lf 11074084997)) (lf 368675) (lf 14966972615) (lf 62129722499121)) (node (node (lf 360314359609671688) (lf 15772057652) (lf 360314359609671688) (lf 360314359609671688)) (lf 132503030849705) (lf 2040033) (lf 8389615709)) (node (node (lf 84022336846697872777953286) (lf 17047576702) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 516155) (lf 1008928926708973774) (lf 3227927)) (node (lf 88255274414894044026257412) (lf 1468229558850871302) (lf 128108474212521) (lf 3309933))) (node (node (node (lf 9597689991) (lf 17046683678) (lf 9597689991) (lf 9597689991)) (lf 7315267629) (lf 12396716465226540220432) (lf 9445818464107209818288)) (node (node (lf 10134659219) (lf 1638595) (lf 10134659219) (lf 10134659219)) (lf 12550840499) (lf 16846135515) (lf 69826371108926)) (node (lf 6789122479188201341064) (lf 368669) (lf 1876069) (lf 3162411)) (node (lf 30239321546759) (lf 15638012101) (lf 62129722662957) (lf 9663963152))) (node (node (node (lf 22541666230281) (lf 15302156388) (lf 22541666230281) (lf 22541666230281)) (lf 4228243495) (lf 14430134419) (lf 2056371)) (node (node (lf 99516071190675) (lf 16644636792) (lf 99516071190675) (lf 99516071190675)) (lf 1499191) (lf 15101305037) (lf 141304358969585)) (node (lf 88521223348365) (lf 69823216705591) (lf 61029808365639) (lf 3178821)) (node (lf 6715398561535624495238) (lf 1794243) (lf 130307497500845) (lf 10200834072))))) (node (node (node (node (node (lf 286725) (lf 13087473688) (lf 286725) (lf 286725)) (lf 26940786663461) (lf 6241787981) (lf 69826572574823)) (node (node (lf 110510650499207) (lf 16107044899) (lf 110510650499207) (lf 110510650499207)) (lf 4058562945784431820814) (lf 1810629) (lf 17114800375)) (node (node (lf 99516339658901) (lf 126458199326806) (lf 99516339658901) (lf 99516339658901)) (lf 34088551759894) (lf 14832738461) (lf 141304224686305)) (node (lf 423355409148067854) (lf 96114251522628260181950494) (lf 56631426072614) (lf 3162439))) (node (node (node (lf 1409359877) (lf 100066027552796) (lf 1409359877) (lf 1409359877)) (lf 101716168319113) (lf 7449747535) (lf 132507191861423)) (node (node (lf 95118293082253) (lf 131952670539816) (lf 95118293082253) (lf 95118293082253)) (lf 62125695688721) (lf 118211661586583) (lf 8523833435)) (node (node (lf 47830836387863) (lf 136354743648356) (lf 47830836387863) (lf 47830836387863)) (lf 136901614297269) (lf 69825364451359) (lf 3211529)) (node (lf 1859747) (lf 15369576645) (lf 136905372803303) (lf 3178845))) (node (node (node (lf 13221798021) (lf 12214255646) (lf 13221798021) (lf 13221798021)) (lf 1532077) (lf 16040714383) (lf 132507192107241)) (node (node (lf 7674638256168252850312) (lf 13087719478) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 797232803100295312) (lf 16711950537) (lf 1153060609606910172)) (node (node (lf 118209782145171) (lf 139654620758136) (lf 118209782145171) (lf 118209782145171)) (lf 16845889723) (lf 53332622934096) (lf 3326235)) (node (lf 125906229469349) (lf 127008023109831) (lf 8855486620552901755048) (lf 3285391))) (node (node (node (lf 11208351879) (lf 12214255651) (lf 11208351879) (lf 11208351879)) (lf 11879686309) (lf 114912724066449) (lf 1007667)) (node (node (lf 14161207443) (lf 1925315) (lf 14161207443) (lf 14161207443)) (lf 1482805) (lf 68725987057755) (lf 140204578824383)) (node (lf 120407060603027) (lf 11658900732827557789724) (lf 59380406452260) (lf 3326251)) (node (lf 88858040197222780681601030) (lf 8560226109437932765320) (lf 59930162339885) (lf 13422952464)))) (node (node (node (node (lf 1106053) (lf 125354526933016) (lf 1106053) (lf 1106053)) (lf 26391030841380) (lf 7315497029) (lf 69826572574767)) (node (node (lf 92918464454789) (lf 16912769148) (lf 92918464454789) (lf 92918464454789)) (lf 16040468655) (lf 1761367) (lf 17114783959)) (node (node (lf 12147957909) (lf 138552827412566) (lf 12147957909) (lf 12147957909)) (lf 105015777091735) (lf 1826911) (lf 1157563659344281824)) (node (lf 88521223381137) (lf 139650796044462) (lf 131407143297191) (lf 3342663))) (node (node (node (lf 4630618117) (lf 123155772080156) (lf 4630618117) (lf 4630618117)) (lf 6789194545579406164104) (lf 5302181903) (lf 8855513644349823500462)) (node (node (lf 1171471) (lf 100067638165556) (lf 1171471) (lf 1171471)) (lf 7583703085) (lf 1761481) (lf 16980599003)) (node (node (lf 30238650327059) (lf 131956831289446) (lf 30238650327059) (lf 30238650327059)) (lf 101716973658265) (lf 105785658228184424664121374) (lf 3293453)) (node (lf 29139809902597) (lf 13758931077) (lf 136904835915945) (lf 3342685))) (node (node (node (lf 1543577607) (lf 15033171998) (lf 1543577607) (lf 1543577607)) (lf 1925295) (lf 53331750412305) (lf 141303419347153)) (node (node (lf 1812111379) (lf 125356540198966) (lf 1812111379) (lf 1812111379)) (lf 3691421747) (lf 6376104027) (lf 140754468831452)) (node (lf 13745439023113) (lf 483381) (lf 15101305041) (lf 3326245)) (node (lf 125906229436549) (lf 8486466157489704943750) (lf 1941739) (lf 3187075))) (node (node (node (lf 13356032135) (lf 1638435) (lf 13356032135) (lf 13356032135)) (lf 15906218149) (lf 8855446076609906966728) (lf 67076786634802)) (node (node (lf 29138736029715) (lf 17047249022) (lf 29138736029715) (lf 29138736029715)) (lf 99517816152213) (lf 68725987057693) (lf 9445881521099733975230)) (node (lf 1286173) (lf 8523341883) (lf 130307497435301) (lf 3178813)) (node (lf 96218610196615) (lf 181425459019852) (lf 139104396091621) (lf 15771762704)))) (node (node (node (node (lf 1204359) (lf 136349643374616) (lf 1204359) (lf 1204359)) (lf 97318121824421) (lf 15906513101) (lf 13503521126143398363182)) (node (node (lf 92919001391241) (lf 100066832859176) (lf 92919001391241) (lf 92919001391241)) (lf 16040583343) (lf 51682885648454) (lf 16577650871)) (node (node (lf 12147925125) (lf 15772418144) (lf 12147925125) (lf 12147925125)) (lf 7010591510958326464662) (lf 53332690001999) (lf 3227907)) (node (lf 1335331) (lf 1630403) (lf 8781695141208057757862) (lf 3260747))) (node (node (node (lf 2508919334607006007301) (lf 131951865233436) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 8560118009301034123400) (lf 14027448519) (lf 62129856946257)) (node (node (lf 1187857) (lf 123157382692916) (lf 1187857) (lf 1187857)) (lf 62125695639569) (lf 16711950551) (lf 16846119099)) (node (node (lf 47830836371463) (lf 16108052592) (lf 47830836371463) (lf 47830836371463)) (lf 1116994424628641944) (lf 140202833862863) (lf 3277077)) (node (lf 55528894275589) (lf 56630687948871) (lf 132506789388457) (lf 3178861))) (node (node (node (lf 2617434119) (lf 16107044894) (lf 2617434119) (lf 2617434119)) (lf 1417261) (lf 62127843418129) (lf 9445818464107210014928)) (node (node (lf 3422740499) (lf 136351656640566) (lf 3422740499) (lf 3422740499)) (lf 3691405331) (lf 6376087579) (lf 69827176546398)) (node (lf 1677885448) (lf 434221) (lf 6913040483) (lf 3260711)) (node (lf 1368103) (lf 13490512009) (lf 1941613) (lf 83572547584016))) (node (node (node (lf 22541666164743) (lf 15033172003) (lf 22541666164743) (lf 22541666164743)) (lf 3288719399) (lf 1761491) (lf 2023603)) (node (node (lf 10182728842672787832836) (lf 15436677222) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 828761849185206420) (lf 16980353243) (lf 141304359002361)) (node (lf 6241361933) (lf 4228243487) (lf 1062975421309026468) (lf 3277119)) (node (lf 127004935774343) (lf 1695939) (lf 139104396091565) (lf 139647641436176)))) (node (node (node (node (lf 1597587) (lf 10469269532) (lf 1597587) (lf 1597587)) (lf 101716168335497) (lf 15906480269) (lf 132507192058063)) (node (node (lf 7379454317793297612932) (lf 123156577386536) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 3288719401) (lf 14967038151) (lf 2056315)) (node (node (lf 30238247673875) (lf 139653010145376) (lf 30238247673875) (lf 30238247673875)) (lf 9076653869361651826838) (lf 53332689936415) (lf 3318163)) (node (lf 811043) (lf 178127595208773) (lf 132506789404901) (lf 3211601))) (node (node (node (lf 13221568645) (lf 286750) (lf 13221568645) (lf 13221568645)) (lf 385059) (lf 16040714439) (lf 62129789829200)) (node (node (lf 360314359609655304) (lf 131953475846196) (lf 360314359609655304) (lf 360314359609655304)) (lf 132503030849681) (lf 1843353) (lf 8389501021)) (node (node (lf 84023517546408279781031942) (lf 136355548954736) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 483379) (lf 1144037465621479638) (lf 3277079)) (node (lf 99517413531813) (lf 127007486189767) (lf 136905372803273) (lf 3342701))) (node (node (node (lf 10134560903) (lf 11274616867) (lf 10134560903) (lf 10134560903)) (lf 368677) (lf 132505178595529) (lf 9445818464106941382832)) (node (node (lf 10403094675) (lf 14362894422) (lf 10403094675) (lf 10403094675)) (lf 12148170899) (lf 14832853147) (lf 141304358887647)) (node (lf 1269787) (lf 1024045) (lf 59930162520101) (lf 3195179)) (node (lf 56628540153895) (lf 13490495625) (lf 68727060930637) (lf 10939924496))) (node (node (node (lf 9739988966106397196292) (lf 15435874339) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 3154436111) (lf 14698569875) (lf 1859795)) (node (node (lf 10268876947) (lf 16913072252) (lf 10268876947) (lf 10268876947)) (lf 34638307581975) (lf 16980386013) (lf 141304358969569)) (node (lf 990878240020267148) (lf 69823216705567) (lf 56631493189671) (lf 3195205)) (node (lf 8486322024707362447522) (lf 1925339) (lf 139104127393965) (lf 10939990040))))) (node (node (node (node (node (lf 155655) (lf 13423018008) (lf 155655) (lf 155655)) (lf 22542605918217) (lf 7315529805) (lf 62129856897103)) (node (node (lf 92919001325703) (lf 16107462768) (lf 92919001325703) (lf 92919001325703)) (lf 11879702695) (lf 1810581) (lf 16712130791)) (node (node (lf 10537345173) (lf 15772336214) (lf 10537345173) (lf 10537345173)) (lf 279253416822489110) (lf 16980353181) (lf 1157564759124410592)) (node (lf 423372451913875478) (lf 140200551866551) (lf 60480052314150) (lf 3211591))) (node (node (node (lf 2483101701) (lf 13087506460) (lf 2483101701) (lf 2483101701)) (lf 128105521160357) (lf 5436465167) (lf 140203773452495)) (node (node (lf 112710479126669) (lf 136350717116456) (lf 112710479126669) (lf 112710479126669)) (lf 3288703017) (lf 122609976533143) (lf 8523833403)) (node (node (lf 30238247673863) (lf 138553766936676) (lf 30238247673863) (lf 30238247673863)) (lf 101717107875993) (lf 69825364418639) (lf 3227913)) (node (lf 1351717) (lf 13490495621) (lf 132506789404873) (lf 3244381))) (node (node (node (lf 7231862348606289805445) (lf 1597470) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1925293) (lf 8781650092566125265038) (lf 141303419363565)) (node (node (lf 7674638256168252833928) (lf 13423263798) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1080961229026328744) (lf 15101141145) (lf 140754468946156)) (node (node (lf 118209782145159) (lf 139654889193596) (lf 118209782145159) (lf 118209782145159)) (lf 12550824091) (lf 6510329948) (lf 3178789)) (node (lf 125905424130181) (lf 127008023044231) (lf 9150634525732254580904) (lf 3309935))) (node (node (node (lf 13355835527) (lf 12215148598) (lf 13355835527) (lf 13355835527)) (lf 11879686285) (lf 132506252353737) (lf 811091)) (node (node (lf 7748434236364146507923) (lf 16107724912) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3557187621) (lf 53332555816989) (lf 140203773386943)) (node (lf 119857237680274) (lf 1564735) (lf 130307497681061) (lf 3178801)) (node (lf 88859811084653856798556166) (lf 647245) (lf 13429734148748914294828) (lf 117657408552976)))) (node (node (node (node (lf 1204357) (lf 126454038577176) (lf 1204357) (lf 1204357)) (lf 22542538801160) (lf 7315628109) (lf 69826438291535)) (node (node (lf 110510650499205) (lf 17046683683) (lf 110510650499205) (lf 110510650499205)) (lf 12819226791) (lf 52232641470535) (lf 17114783927)) (node (node (lf 99516339626117) (lf 139652339056726) (lf 99516339626117) (lf 99516339626117)) (lf 101717107859607) (lf 53332690034775) (lf 3162371)) (node (lf 123705863938193) (lf 516145) (lf 135805189808295) (lf 3162443))) (node (node (node (lf 2483200005) (lf 125354795368476) (lf 2483200005) (lf 2483200005)) (lf 8560118009301034123428) (lf 7449862223) (lf 9372026984762365821102)) (node (node (lf 9961593105863934074886) (lf 13087703092) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 62125695672337) (lf 2040023) (lf 16980598971)) (node (node (lf 47830836371475) (lf 136354877866086) (lf 47830836371475) (lf 47830836371475)) (lf 136901614280873) (lf 105785658223678075989245982) (lf 3326221)) (node (lf 55528894308389) (lf 15369543813) (lf 128108608430249) (lf 3162463))) (node (node (node (lf 2617319431) (lf 15301640222) (lf 2617319431) (lf 2617319431)) (lf 1532067) (lf 62127843434513) (lf 141303419347121)) (node (node (lf 3422724115) (lf 126456051843126) (lf 3422724115) (lf 3422724115)) (lf 3959857203) (lf 6241869907) (lf 2089087)) (node (lf 1677901844) (lf 483357) (lf 15101304993) (lf 3162407)) (node (lf 6641602578041397330052) (lf 13490512069) (lf 1958123) (lf 3219847))) (node (node (node (lf 7305658333200028598407) (lf 1638563) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218125) (lf 1728595) (lf 2056439)) (node (node (lf 15944596496389) (lf 14362935382) (lf 15944596496389) (lf 15944596496389)) (lf 101716973625493) (lf 12839492374438441861148) (lf 9445881521099197104318)) (node (lf 6241361947) (lf 4228309039) (lf 1062977070778040516) (lf 3277117)) (node (lf 127005338443943) (lf 1695949) (lf 132507057823949) (lf 131951059927056)))) (node (node (node (node (lf 1335431) (lf 138548666662936) (lf 1335431) (lf 1335431)) (lf 101716168335525) (lf 15906480325) (lf 13503584177088541343790)) (node (node (lf 110512261177481) (lf 13087604776) (lf 110512261177481) (lf 110512261177481)) (lf 16040452239) (lf 51682885648406) (lf 2039929)) (node (node (lf 6641530511650192507012) (lf 131956428636256) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 9076653869361651925158) (lf 69825498701911) (lf 3252619)) (node (lf 303139) (lf 1728707) (lf 9076843046387410583718) (lf 3293515))) (node (node (node (lf 9463472261) (lf 136349911810076) (lf 9463472261) (lf 9463472261)) (lf 8560118009301034107016) (lf 14966989007) (lf 62129856946225)) (node (node (lf 26939175854089) (lf 125356405981236) (lf 26939175854089) (lf 26939175854089)) (lf 7583703057) (lf 16711868617) (lf 9372081034554964132026)) (node (node (lf 47832447049751) (lf 16644923512) (lf 47832447049751) (lf 47832447049751)) (lf 1116994424494424216) (lf 140202699612375) (lf 3293461)) (node (lf 88253503491431971867082756) (lf 56630687883271) (lf 136904835899593) (lf 3195245))) (node (node (node (lf 4764917767) (lf 16643981342) (lf 4764917767) (lf 4764917767)) (lf 3288703013) (lf 62128917192721) (lf 9445818464107210014896)) (node (node (lf 5570224147) (lf 138550679928886) (lf 5570224147) (lf 5570224147)) (lf 92484965266054652776169490) (lf 4501428942933745877018) (lf 69827176546366)) (node (lf 10805780631) (lf 434205) (lf 15504023779) (lf 3309863)) (node (lf 30239724216359) (lf 128106595147913) (lf 68727060930661) (lf 85771570872336))) (node (node (node (lf 13745036271621) (lf 15033720928) (lf 13745036271621) (lf 13745036271621)) (lf 4228259887) (lf 1794259) (lf 2056419)) (node (node (lf 10182836929063844724740) (lf 1925320) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 99517749035156) (lf 14832853149) (lf 141304359002353)) (node (lf 414347110381682700) (lf 8523341871) (lf 1062977070777794724) (lf 3326271)) (node (lf 127005875364007) (lf 1794255) (lf 139104127590605) (lf 85772107743256)))) (node (node (node (node (lf 873787397950718084) (lf 10940022812) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716705222821) (lf 1695823) (lf 132507192058031)) (node (node (lf 9887797121270329483268) (lf 125355600674856) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 62125695688745) (lf 14967038103) (lf 8523849851)) (node (node (lf 47830433718291) (lf 126459138850916) (lf 47830433718291) (lf 47830433718291)) (lf 9076653868811560468630) (lf 69825498701855) (lf 3326211)) (node (lf 1351843) (lf 178125984538628) (lf 136904835916005) (lf 3260753))) (node (node (node (lf 11074117765) (lf 1335326) (lf 11074117765) (lf 11074117765)) (lf 1342104577880981538) (lf 13893165199) (lf 62129789829168)) (node (node (lf 7674566190327676371080) (lf 136351522422836) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318390276241) (lf 2040009) (lf 68727664902236)) (node (node (lf 100615582834835) (lf 138554572243056) (lf 100615582834835) (lf 100615582834835)) (lf 483355) (lf 1144037465621446862) (lf 3293463)) (node (lf 95119098552453) (lf 113812943986823) (lf 136905372803241) (lf 3162479))) (node (node (node (lf 11208302727) (lf 11275624488) (lf 11208302727) (lf 11208302727)) (lf 7315234853) (lf 114912858284177) (lf 9445818463007429755056)) (node (node (lf 12013707411) (lf 15033983072) (lf 12013707411) (lf 12013707411)) (lf 12550856883) (lf 16846119067) (lf 141304358887615)) (node (lf 50029725442067) (lf 1024029) (lf 59380406698052) (lf 3244331)) (node (lf 56627600613383) (lf 15638077641) (lf 68727060930605) (lf 98965710602256))) (node (node (node (lf 9740061023700435124228) (lf 15436374118) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7449468967) (lf 1810643) (lf 1859763)) (node (node (lf 99516339626131) (lf 17047289982) (lf 99516339626131) (lf 99516339626131)) (lf 34088551858214) (lf 15101304989) (lf 141304358904033)) (node (lf 990879889489035404) (lf 34638307647519) (lf 61029808136231) (lf 3227973)) (node (lf 8486285992611741450374) (lf 1053962173398220994) (lf 8855504637150434525356) (lf 92369177608216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12524a4c3df08d9 0x20da4a5c3b50a2a 0x25361ab86cb0a0e 0xc5618a86750639) (w 0x1b6218ec2d90631 0x25461c1894f8d3e 0xf924a9c6630db1 0x106405449558b5e)) (q (w 0x255e28c849a8833 0x25662c286690605 0x151a4a8c51f12a1 0x1e4005495b89d2) (w 0x19fc2c9495d80ea 0x181436b495f8cea 0x258e332830092c3 0x19ac24b49658db2))) (q (q (w 0x25a6166830092cf 0x1aac362496b826e 0xbdc11282f292db 0x255e092895692df) (w 0x16023aac7c50ea9 0x12fc45849718aaa 0x23ea4bac8bf12e7 0x25e626189778982)) (q (w 0x20544bdc4bf100d 0x22c24bfc97912fb 0x1f3c3c849818982 0x1ee63e287b89307) (w 0x23c24c2c6ab0d91 0x262625e89878982 0x165a4c5c5ed0add 0x26361e0869103e6)))) (q (q (q (w 0x12544c7c6630da9 0x264e35586c69323 0x1b624cac4c1118d 0x1be44c2499786e6) (w 0x266e08688229333 0xa06140827d05fd 0x1b2a4cec2cd05d5 0x2686271899f8baa)) (q (w 0x22b24d1c10d1161 0x17b436649a5821a 0x1c7638e873e934f 0xfb43b187b30f2d) (w 0x188c129473f847e 0x7c418d49a98b9e 0x26b616e82f29357 0x40c00f49af8206))) (q (q (w 0x10b421889909363 0x10c627186c8885b 0x1c843b2499182ee 0x1a3c18c4765847e) (w 0x26d64a984949367 0x1ba4dbc1f10629 0xd9c1c8406f83e2 0x1cee3e5873a9373)) (q (w 0x22b24cdc1071335 0x22524ddc893064e 0x26ee4dd832d0646 0x23a644488e9003d) (w 0x7a4dec5170a91 0x1a4c2cc49bf85c2 0x7ac18a49c183e6 0x27161c382529387))))) (q (q (q (q (w 0x271e17b86810915 0x1a6a4e4c1c5074a 0x1a6a4e5c6850dea 0x68411949cd865e) (w 0x175436649cf833e 0x274e35286d893a3 0x275633986810635 0x8fa4ebc68f0635)) (q (w 0x181436d47638ec6 0x16bc0fa823493b3 0x277621e863093b7 0x1a4c1e189bf0635) (w 0x59427049bf83e6 0x1994175416588fa 0x277e4a9849688fb 0x211e41f8847003d))) (q (q (w 0xbca4f0c6950635 0xef447749e385b2 0x4544d849e5878a 0x279e15983909363) (w 0xdcc1c849e986e6 0x27b61b982fe93d7 0x12524f7c3a50ae5 0x14643fc49f18a2e)) (q (w 0xfb44c187c093e7 0x27de1bb89f58c2a 0x27e64f68665132d 0xde41c849fb8a2e) (w 0x27fe15987f913fb 0xb3417f4a019026 0x281635586e89407 0x1fe2503c1370ff1)))) (q (q (q (w 0x1f2c38a4a0992a2 0x1802505c00b0ebe 0x28362b7857304da 0x1804134826d046d) (w 0x28460d7820c941f 0xc1a509c5d50c85 0x175c321430786e2 0x285e3e58792942b)) (q (w 0x190a50cc2d905e9 0x17dc2b74a1b8566 0xb8c3578682943b 0x287e0d7856285c7) (w 0x39a38fc7210e3d 0xb7c34140e785ba 0x26b607f89ac8e43 0x94a510c69d0db1))) (q (q (w 0xdcc5014a2385be 0x289e3568682944b 0x28a632e82690ca9 0x23ba515c6b304a5) (w 0x4ac24d4a2d897e 0x28c625f88c6945f 0x28ba519c2cd0605 0x27ec5184a2f8a2e)) (q (w 0x12fc44c4a3583aa 0x28e60928152946f 0x23fa51dc4bf0791 0x27ec4634a3d897e) (w 0x290622b8548947f 0x290e38b87150015 0x291647985d711f1 0x1f22523c07b02a5)))))) (q (q (q (q (q (w 0x4640a74a498eca 0x293620686be9497 0x6840fb8a230631 0x294616c82f0949f) (w 0x293c16f83450d05 0x294e0fb81a104a6 0x94a52ac2dd003d 0x282c11f4a5783de)) (q (w 0x29662ea86be9417 0xbfa52dc75f047d 0xd9c3794a5d8cd2 0x22640f988c694bf) (w 0x298e330855e94c3 0x21223c9c79307d9 0x70c52a495192a2 0xbda52ac2f905e6))) (q (q (w 0xacc5084a658cf6 0x29a602182f294cf 0x9c2535c03b0139 0xc945284a6d814a) (w 0x1c5c38a895c94df 0x29ce192831c94e3 0x1b6253ac5f90ae1 0x29e64f68a778cca)) (q (w 0x1c3e388870f0015 0x126a388c12b0931 0x174c5154a7b8232 0x29f609381529457) (w 0x53a53fc2df0695 0xdc41824a8181d2 0x2a1635586ea9507 0xc12543c95710b5)))) (q (q (q (w 0x4944224a8986ce 0x2a361ca8a3a9517 0x1b44f28a8f895e 0x12fc51a88fe9523) (w 0xa3c0fb8a851522 0x292251ac6870b1a 0x1b64141861506da 0x3cc0aa4a498daa)) (q (w 0x1c54005895d1523 0x21b411f875f0e2e 0xef444c871592ea 0x1abc1298255151a) (w 0x1a0c1b683770ba6 0x11bc23989530252 0x1a5c28b84950936 0xc94246858b0766))) (q (q (w 0x1b40d081fb0612 0x25ec2c486870d36 0x7ec1858a85147a 0x1a6c03681a1146a) (w 0xc2e343858d0b12 0x4ac166830710b5 0x281451f88d91186 0x12341ca83c90876)) (q (w 0xc2c0f9832f097e 0x25ec2c6806d03aa 0xc1e2c486870d36 0x12fc185c4af11dd) (w 0x212a183c3070e2f 0x1d7e257851f0a2e 0x254c1b683770e29 0x1c56094811f13e2))))) (q (q (q (q (w 0x11bc38a825514a5 0x162c1d989f10936 0x29ec0f9889907f2 0x1b41ca83c90766) (w 0x1a6425784bf11de 0xc1c3af86870d2e 0x27ec477458b92f6 0x162c25784bf118e)) (q (w 0xc1c37a8a3d03aa 0x1c561978a548b17 0x1bd451e475f8342 0xe5425783c892bb) (w 0x28d6271854693f7 0x278c0fd4a558a2e 0x7dc51f4a938342 0xf1447786991526))) (q (q (w 0x26c40ea84bf13f6 0x25741ca81a100da 0xc1e10183070b16 0x28da4aec4bf11ed) (w 0x162c4d883070ebe 0xc1e03681a1072a 0x68403689b10e29 0x19ac181458b872a)) (q (w 0x1d7e09587158932 0x23ba4fdc3af0ae5 0x25ec0ea83b30ebe 0x12fc0fb88c7097e) (w 0xc944f1497b895e 0x26c42c5897b03f6 0x162e03681a1072a 0x30a4bdc06d1519)))) (q (q (q (w 0x14644224a3f814a 0xa4614880b2951b 0x206a4bdc4af12f5 0x146442c4a9586e2) (w 0x2a660928848952f 0x55254dc66b13e1 0xef447e4a9d81e2 0x1b41ca8a3b060e)) (q (w 0xc1c1e2897a860f 0x145c455430786b2 0xb84341497b9136 0xc1c4584a3b88f2) (w 0x1b454783bd0b16 0x22c05f43078986 0x162e380865c8117 0xe4254fc37110b5))) (q (q (w 0xdc45014aa186e2 0x2a962eb86be9547 0xd1e1a483470d05 0x1a7c1a4c3790db1) (w 0xfb44c187b0954f 0xe1c37949838a5e 0x68412586b303f6 0x2aae09b849a9553)) (q (w 0x15c2556c3250d35 0x18fa557c573082e 0x4944264ab18baa 0xd2629583489567) (w 0xbac55ac6690ac1 0x197420a8656956f 0x2aee33385809573 0x181436a4abd8932))))))) (q (q (q (q (q (q (w 0x904122838c957f 0x3c00681489583 0x2b1631482529587 0x29a616c8a6914dd) (w 0x160a563c07b0fc9 0x1f3c3be4ac98aaa 0xc6a565c79d0efb 0x18ba566c06b00da)) (q (w 0x184439f4acf887a 0x199c2c24ad18c1e 0x26c61ca89b095a7 0x161a56ac5570b25) (w 0x18142c14ad783ba 0x2b6e08682f495b3 0x1b5256ec5d50d8d 0xecc2cd4adf8d3e))) (q (q (w 0x2b8e08682f295c3 0x1262572c3b30b2d 0x13f43664ad395a6 0x2ba61cd856295cf) (w 0x165a575c5ed0d8d 0x181456f4aed80c2 0x2bc633b86ea95df 0x165a579c67f05e1)) (q (w 0x1c7c0054af58d16 0x2bde34585928e3f 0xc6a57cc69f0d7d 0x186c0ff4afb83f2) (w 0x1a3c37583170c46 0x27161c489c495fb 0xc5a57fc1cd05e9 0xa3c18d4b018526)))) (q (q (q (w 0x94c581c2d9063a 0xc52582c66f0d5e 0x18fa583c1d506ce 0xac43f74b098c0a) (w 0x271418e47ef8566 0x2c362aa85849617 0x1fc2587c69f0691 0x1a3c5854b118562)) (q (w 0x2c4e03483169617 0x2c562f783a30add 0x28aa58bc69f0dad 0x2c6637886ed0c46) (w 0x2c6e498835f1061 0x1bb258ec35f1051 0x199434e830106ce 0xfb450b877e963f))) (q (q (w 0x1bbc33786f0942f 0xfc13581d08ddf 0x106602084188de3 0x1bc2032c0650521) (w 0x6840fe4291833e 0x1ade2e986b683fb 0xf32318c5cf0c61 0x173c31643cd872a)) (q (w 0xf2e1ca83ca8c5b 0xf222acc3990ab1 0xe4c1d843c9872a 0x7ee0d081fa8763) (w 0x7fa100c1a10401 0x173c31741ff8342 0x17fe2e685fe8c5f 0x742300c5cd0c01))))) (q (q (q (q (w 0x67c0e741d1833e 0x74e0cf81d2839f 0x29ca378c5cf13b9 0x1a2455649dd8d12) (w 0x2ab62e78ace94e7 0x7a20f2c19903c9 0x6640f341e98332 0xb5e0cd82d683cf)) (q (w 0x6e20dbc197036d 0x65c0dd41b9832e 0x276e04489da8377 0x2a0a534c32514d1) (w 0x1a4c5274a83826e 0x283e2e68a0e949f 0x10b24dfc395137d 0x1a4c529442d8a4e))) (q (q (w 0x1c6e38d800a94a7 0x2a389c7130015 0x1d6c11f400b8e32 0x1d6e3ae823e8e33) (w 0xb5a11fc761047d 0x1dac16b475d8ed2 0x1d863c783ec85af 0xfb23b4c79107d9)) (q (w 0x1e5c1f6476b8f2a 0xfb63cc83ec8f1f 0x1aa23c8c7d10d51 0x1f343a746a98fa6) (w 0x1e163e687848e9f 0x1efa3cac7cd0f5d 0x1f3438c47978f9a 0x1d863e687608e33)))) (q (q (q (w 0x1c4a3ccc7cf0f6d 0x1f3c3ad47138f9e 0x1da63e787688eb7 0x1d22393c7cb0e4d) (w 0x1f2c3a947498f96 0x1dfe3e5877e8ea7 0x1d723c4c7cb0f11 0x1f143cf475d8f96)) (q (w 0x2e3e2800a8f3f 0x1daa11fc7c5047d 0x1ecc394476b8f8a 0x1cb63d9872c8e53) (w 0x1cda398c7b30e61 0x1ecc3a147378f66 0x1e063d987808e87 0x1e823c5c7b30f15))) (q (q (w 0x1ecc3d547a18f66 0x1c6e3d9871a8f57 0x1dda3c7c7b30f1d 0x1de43a647778ef2) (w 0x1d163bc87448e9b 0x1caa3acc7790eb1 0x1de439c472b8ef2 0x1cbe3bc872e8e73)) (q (w 0x7a3bcc8e5003d 0xe5c00f43f587ea 0xe4e1c9801e872f 0x7a3d7c869003d) (w 0xe6400f4395872a 0xfc61f8801e8733 0x7a1fdc3fb003d 0x238400f47b3912e)))))) (q (q (q (q (q (w 0x1efe46d801e8f6f 0x7a3e2c8eb003d 0x239c00f47cb91da 0x1f3e46e801e8f9b) (w 0x7a3e8c8c5003d 0x201400f47d391c6 0x21a646f801e900b 0x7a44bc8af003d)) (q (w 0x209c00f47e38fc6 0x7600e83fe803f 0xffa413c86b07fd 0x641ff40138026) (w 0xffe44188268033 0x15623bcc8830ef1 0x6543d74559834a 0xe660d283988f5f))) (q (q (w 0x1eda3d9c85f0f65 0x21bc3df47b790f6 0x1f1644687c48f7f 0x1f323e5c8910f95) (w 0x21cc3e747cd910e 0x1f4643387d08f9f 0x20123e9c87f0fa5 0x21dc43448058ffa)) (q (w 0x21a64318896904f 0x7a3eec7dd0fc5 0x293c18a401f903e 0x207e33482ea8fc7) (w 0x15d2435c1af156d 0x6bc2b248978baa 0xd5c1ac8838915f 0x6400e88e8918b)))) (q (q (q (w 0xc0246dc9370026 0x165a46ec371026e 0x23860f988df8d26 0x74a144c2890591) (w 0x16bc4ed823304ca 0xe0c4b548e383ea 0x239e33d82f291cb 0x1cfa475c9c51365)) (q (w 0x15842b1825b081a 0x26ce15b839091db 0x208a4edc1c305e9 0xe5a527c35906be) (w 0x231a55bc9d503e2 0x157a567c84906e2 0x4fc4344b218736 0x7cc2c94b238282))) (q (q (w 0x84a593c61b164b 0xad615a8b2980f6 0x1b22595c5070d99 0xe6c2454b2d8a0e) (w 0x166c30186d6965f 0xbc2598c6770d3a 0x1dec1cf4b338086 0x15842af87610362)) (q (w 0x158433086be966b 0x2ce608982f8966f 0x17fa59dc4510a95 0xbc420d8b3d84da) (w 0x19bc33a86c70d92 0x7640ef8a0a967f 0x2d0e35586ec9683 0x2d162ea86030c7d))))) (q (q (q (q (w 0xbcc021826d03a1 0x1b34364867b05e2 0x69c0ea820c968f 0x2d2e08e8a429693) (w 0xfb25a6c51113a5 0x1c7c5a7c44b08a2 0x1a9436a4b51969a 0x19ec3654b53969e)) (q (w 0x29405382f70bfe 0x18f25aac17f0522 0x3bc0aa4b578bb2 0x2d6e0ee8ac896b3) (w 0x26862a589a10c85 0x139c5aec5130a8d 0x1db43b98365070a 0x1d9438c875b169e))) (q (q (w 0x128c3414b5f8676 0x7542a986f3063e 0x18fc10685610c06 0x128e34a85db0356) (w 0x2d860a982fd0421 0x2d8e0cc81970419 0x1cf609e800b0e79 0x17aa5b2c7c70c31)) (q (w 0xc025b3c78f0f76 0x2dae08e8b6985aa 0x8325b6c5110a8d 0x138c4e84b6f83d2) (w 0x53a5b8c54b0c86 0x19ac1804b738236 0x2dde038821296eb 0x1dba5bcc6af0d91)))) (q (q (q (w 0x10625bdc365047e 0x5fc2458b5504de 0x106628381130d96 0x44c0bf829105ed) (w 0x44c5aa4b7d8a0e 0x1fac4178b558a0e 0x20ec5aa87f496ff 0x1f845aa88249703)) (q (w 0x2df433d841896ab 0x1cd600587348833 0x2dac01780f9024e 0x2d840aa81530426) (w 0x2db62738b6c96fb 0x157c2b081b1073d 0x5da5c2c6611707 0x139c04f815f01d6))) (q (q (w 0x1d45a7872d0e36 0xd6c3b2876300f2 0xe441b4836f16c2 0x57e228845716c6) (w 0x1cb61b98b6b16a1 0x1d43968a9f0721 0xb940af8b7d00f2 0x27f440d415f96c6)) (q (w 0x80c23a84191702 0xcec1bb87648e5b 0x2db45a78b6306b6 0x216a54fcb710722) (w 0xe441ad8b5f06ea 0x18cc172872d153e 0x57c22b8b630d72 0x1141d8415f96e2)))))))) (q (q (q (q (q (q (q (w 0x12b420b82f70e5b 0x1b24366848b0cf6 0x64423a85070226 0x15040a5870b02be) (w 0x2a541c8415f8c66 0x2d7c1ba881a952b 0x2a545aa82d90946 0xb945bf839106ce)) (q (w 0x115c3678b630d72 0x11d420c86ab1342 0x53a20cc2030c66 0x296a251c11d01d6) (w 0xda41b78b6114e2 0x128c5b1835b0722 0x29c625688488947 0xb945af8a9586ea))) (q (q (w 0x2a7e4d08b630d72 0x1064251835b0722 0x10660af86ab0d9e 0x1cb25a8c26316f5) (w 0x122c17c84ad082e 0x64428381130d96 0x1aac23a82fb066a 0x105c12a85fe8e5b)) (q (w 0xe44365848b153e 0x1cb40c885070226 0x18cc10185410296 0x1cb635586cf08ea) (w 0x106254fc1dd0b09 0x212a0afc15f0e5a 0x212a20cc39106e2 0x1cb60af890f13fa)))) (q (q (q (w 0x175417b84870d95 0xa0c106863f034e 0xf0c2cd4b5584f6 0x28ec482831f0292) (w 0x180c2a9855503aa 0x97431f8561041a 0x23bc5aa8b5f04c6 0x1b3c355868f1342)) (q (w 0xb641c883670e5a 0x57c48184191192 0x1ae4172814b16c6 0x106620d86c882bf) (w 0x1c6a396c37910ad 0x18142c04b5581d6 0x199417f4b5f8aaa 0x4c00c87ca96e3))) (q (q (w 0xdf436c4b7d9276 0x1d4090815286fb 0x6742b0887896ff 0x49c5a54b81832e) (w 0x2e1e09183009697 0x157a0afc2b302bd 0x10bc2a44b898bae 0x2e2e5a783ed0c82)) (q (w 0x2cd633086a11669 0xe7a5c6c4ad11f9 0x2e3e109856500f2 0x18643b2833b129d) (w 0x2e4e14183909723 0x15545c781ab1722 0x1da43bd87c11706 0x13942a18b8b0ec2))))) (q (q (q (q (w 0x112c2288b350d7e 0x2d8c2eb86430c7e 0x2e2e34686f2966b 0x2cd45c8c4ad11e5) (w 0x2e560af82b3171a 0x240c48682b31669 0x160a0afc15f172a 0x1b5a59ac60903b2)) (q (w 0x1b6a5cac27704f2 0x5525cbc27704f2 0xb6419a4b9981d2 0x83a5cdc2f905ee) (w 0x2e7603a815300aa 0x2e7e3b087b50bd1 0x83a5d0c25b080e 0x96c5cf4ba380f2))) (q (q (w 0x9d45b88b94973f 0xc42b24b7184ee 0x116c3b0879a974b 0x19a410282fe974f) (w 0x17a25d4c55f0aca 0x1c7c3c14bab84b6 0x2ebe0188bad873e 0x186c5d8c6f71409)) (q (w 0x234c46788d90d22 0x54c10483029767 0x2ede0188154976b 0x1c4c0d880790aca) (w 0x19a45da811d024e 0x1e645d58b811706 0x2ee622d879d0efa 0x15625ddc51f1091)))) (q (q (q (w 0x281416c86830c36 0x11d4355868d0dee 0x23e447b88ff118e 0xd0c3ae8a5a977b) (w 0x14340af8bbc977f 0xd9c5d44bbd9776 0x1a3420184070dda 0x23fc5dc86f70d56)) (q (w 0xac45dd8bbd11f2 0x108c286815f095a 0x1b5a5d4c54b0a8e 0x19a42c24bbb8c2a) (w 0x2f060918858977b 0xc125c6cba91719 0xbfa5d4c27704ea 0x221439f4bc384ee))) (q (q (w 0x1c1c36b86030cb6 0x1ae414d838f06a2 0x96434f8b950d9e 0x144435f85d50bc6) (w 0x11240af85410d3e 0x1afa5e2c54b0846 0x298e2f1840314c6 0x108c3b187a108b5)) (q (w 0x2f1e1a8854b14c6 0xe7c565cacb08b5 0x140cb819d0ac6 0x108c12c829d178e) (w 0x19b25e4c54b14c6 0x1cd407c455d8aba 0x57c1588bc88e6b 0x69c5cd4b8d971a)))))) (q (q (q (q (q (w 0x2e365c685469793 0x16125d9cbb311ad 0x9d45644bcb80ae 0x15542b04bcd84f2) (w 0x10a42178580979f 0x2f4e3c1839e97a3 0x1c7a5dbc079176d 0x6c40aa81530196)) (q (w 0x1545e54bd58416 0x6c401885629797 0x2f66201839e97af 0x2e925edc5550abd) (w 0x2f545d14ba58362 0x2e8e3da87bd0e1e 0x2f561f583e908b5 0x2f76205840f0ac9))) (q (q (w 0x1ea45efc0eb09e1 0x2f863c9876b1486 0x2f8e17b867b0d91 0x2e6a5f2c40f173d) (w 0x69c105815501d2 0x2fa6101814b17cf 0x1da41b687c11775 0x15845e786610e7e)) (q (w 0x2f945c08be917ba 0x2e340af84cd0a36 0x1ef25ddc2a7053a 0x2d325f5cbab0eca) (w 0x2f965f58be506da 0x15845e786611491 0x2fac2b04be597ca 0x1b6c36a836d0cc2)))) (q (q (q (w 0x2f962028be5084a 0x2eac3dd8781073d 0x140ce8b810ac6 0x15242028be917ca) (w 0xa745c6815f1776 0x15545c14bbb854e 0xdb435386d70c2a 0x1e4c39f87c10efe)) (q (w 0x1a9c36c4b838ed2 0x2fa45f24bed86da 0x2dcc38f4be58a92 0x13344c183ed17c2) (w 0x1dfc3d384f09307 0x1e9e5d7839f01d6 0x19a416a8baf0ac5 0x2f745ce8bb5029e))) (q (q (w 0x169c2348658976b 0x1fcc49888fd0c36 0x16425f7c93f128e 0x186c2d38bf18782) (w 0x2fd637b885497e7 0x122a5fbc5551795 0xcfc0c44bf988ea 0x2dfc5218a5b06d6)) (q (w 0x260e5ee898297f7 0x1e641cf8bab0ac9 0x1e6622d879d0efa 0x2f745ce89830a92) (w 0x2f7a5fec15300f2 0x2eac3dd8ba30f56 0x2ff41f587a70aca 0x54c0a780790412))))) (q (q (q (q (w 0x1e625d1cbdd173a 0x2f3c0f4479997ba 0x1ef43a88bab17bf 0x554065871f0e26) (w 0x1e642a44bfd841e 0x11a41f247999306 0x24cc3fa85a70782 0x13c23fac94111fe)) (q (w 0x2fac3dd87ab069e 0x2fd43fa49839756 0x260e4c185650736 0x154c2b04bf597ba) (w 0x169c1e085d50b22 0x24c447e8bef0c36 0x1a545fa893f128e 0x1fd25d9c29b1766))) (q (q (w 0x17542b2839b130a 0x2ecc3fac8590d9a 0x143428e8429161a 0x1cf25d9c3eb09c6) (w 0x260c42c4bef97f6 0x2fbc08d87f517ba 0x15242108427161a 0x8243cc83eb1766)) (q (w 0xa9c2718bfd00e2 0xa745d18bdd173a 0x1d3c0f447998562 0x158c5d585550f6a) (w 0x1e45db820f0aca 0x2fa45ce8bdd0f32 0xa745dd8b8d02be 0x55407482f88e9f)))) (q (q (q (w 0x15923ccc1a70416 0x1c7c3de8bab175a 0x2ee42a447f597ba 0x1eac27883eb099a) (w 0x15940778bab0f76 0x1fd403c8bb702aa 0x2e745ee8ba3023a 0x1d3c17d83350f32)) (q (w 0x2e340af82030296 0x1b123a7c2b11776 0x2e0437b86ab0baa 0x1d3c445888f110a) (w 0x2e34271815f1776 0x152421286d48e9f 0x44c59747998a36 0x67440e856308ea))) (q (q (w 0xd4438c47f5832e 0x138c27687f51307 0x55406580f90e66 0x82c0d8829d02a6) (w 0x2e8e27682e504ae 0x15225d5c0cb0e69 0xfb428e8bfb084e 0xe4a39ec71f0e7a)) (q (w 0x46c5384bb3808a 0x1fd427284e90e7a 0x1cf65ce84e309da 0x2ede5db86bd0ac9) (w 0x109c0c2473d8e7a 0xd4439f851d0a92 0x1cd40668a711773 0x1cf40a9814f00f2))))))) (q (q (q (q (q (q (w 0x1fd427284e905ca 0x1cf65ce84e309da 0x824334836905fd 0x1c6c0aa85630ec6) (w 0xa9c14e8bab175a 0x1cf45da8bb7023a 0xb9414e82a7173a 0x138c27687f509d2)) (q (w 0x2e445c6874f1746 0x1d3e2fa81d08e7b 0x83a3fac07514f9 0x643db4a7d805e) (w 0xe125c6c013003a 0x2fea5d1c51b0302 0x6c43cc83850236 0x2e8c2a48427171e))) (q (q (w 0x1c643ad877b0ee6 0xe4419d8b630e7e 0xe1254ac391152a 0x1d6c5dc87730f32) (w 0x2f241064ba38e7e 0x3345d18bad84f6 0x1e403a80e90e6a 0x52c54a8153029e)) (q (w 0xcec5b1820305ca 0x1af435d835d0722 0x2a5627484e509da 0x98c1068b9d17bd) (w 0x1dd43ad87550356 0x1e623aacb630ee6 0x13ac3c785e9170a 0x1dec3da836509ce)))) (q (q (q (w 0x2d8c38c87630eda 0xe4419d8755070a 0x7a43ac87828eab 0x2e745c2cbcf171e) (w 0x6ac131820d17ba 0x1e410947558eaa 0x3ac5b94b9d8362 0x1d8c3b6871b06ca)) (q (w 0x2f745c24b738e32 0x2dcc0d58263041a 0xcec5b1875516fe 0x15223aacb9d0722) (w 0x15225b9c4cd17aa 0x13c41f384050a5e 0x1e543cf87ab16e6 0xd943b6876f0ee2))) (q (q (w 0x1aac37b89908ee3 0x2e1625688fe9323 0x5cc0b788591322 0x1ec3b8817510aa) (w 0xddc1ba827b0422 0xe4419d82e50472 0x5be1728a950eaa 0x4740bac2070605)) (q (w 0x1dec38d8b8f05aa 0x2e745b187190ec6 0x264627486bd06ba 0x53c3ce8b730f4d) (w 0x2f745c782fd0efa 0x6ac131820d0aca 0xbf63fa8b9d16c6 0x264417e84a30ee1))))) (q (q (q (q (w 0xdbc1b9837100f6 0xb940b787f516c2 0x1cf40af83910676 0xbf608a87c482df) (w 0x2f223b8c1a70425 0x1e9e0aa821301d2 0x264623a81130915 0x2eca54ac3670db1)) (q (w 0x52c3d34b73833e 0x69c2b247a78406 0x2c605880b8971f 0xe4205cc51b0db1) (w 0x144c5d34ba386ea 0x108c0af807b14e2 0x5bc2a58a630a8e 0x296c39d813c9767))) (q (q (w 0xe441a88b6104f6 0x32c108805516c6 0xe4239dc15302aa 0x84c0d5873b0302) (w 0x2ecc39dc54702a6 0x2b2a5b0c16f0e7a 0x2d42565cbd90806 0x2d8c106856504f6)) (q (w 0xddc5bd4b518676 0x1e543cf8bd50a5e 0x6ac1b2876d0ede 0xcec2118b6316a2) (w 0x1d4c25181e88a5f 0x158c13d8a5b0aaa 0x128e1c88b63041a 0x27c22d872f0f45)))) (q (q (q (w 0x2c3a044098812 0x5dc06984d502c6 0x2e6c074814f0812 0x14bc1ad84a3034e) (w 0x1e9c03a807b1596 0xb940a583910676 0x108c5ce8b630406 0x128a005c54b0a8e)) (q (w 0x69c2b28b5104c6 0x1ec0748acb1736 0xdac0c087a7029e 0x80c172814b0722) (w 0x2c5bf8423173a 0x151c2a5873d02be 0x1b5a0b7cb6102de 0x48c18141818d4e))) (q (q (w 0x128e283881a8813 0x264a297c6211409 0x1bdc4c2473d8bea 0x5be0b78b908e83) (w 0x179e3c787bb0bcd 0x13223cac7c90c29 0x1e7e0b785410296 0x19f42a98b210915)) (q (w 0xe7c4c1877a8f4f 0xa7403c820b0aca 0x2f241074983854e 0x1e9c2c981d51306) (w 0x169c30d86590baa 0x44c43882030296 0x1f9c234829b1056 0x6c42b149838562)))))) (q (q (q (q (q (w 0x2f2c0658bab175e 0x2b2e2aa815302aa 0x2b241cf842b142d 0x82c1048563161a) (w 0x24142aa8acb00f2 0x82e43882e51306 0x260e2d3861b0b25 0x2f3c106890503aa)) (q (w 0x1af45cd87a7034e 0x139441581130416 0x80c0a584ed09d2 0x82c3a0890c8417) (w 0x185c14e8b928417 0x10ac1dc87890f86 0x1fd40ee8b5b161a 0x1a2c34789051192))) (q (q (w 0xa9c5e347a78d9e 0x285e2a382b1053a 0x20ac5e381131759 0x1cec1af835d00f6) (w 0x243439dca170722 0x1e9c10585470e82 0x21c448482030296 0xa7415387628417)) (q (w 0xd741bb873e942f 0xd4450b8acb8722 0x13a427287990f1e 0xa745f24b218d3e) (w 0x2e7c5c14b51854e 0x2e6a5b0c2a7053a 0x20ac0d38b7f8226 0x2d825c1c4eb17ba)))) (q (q (q (w 0x2c845a884cd0a36 0xdcc1bb875496a3 0x2c845c18b510722 0x21c410182e50296) (w 0x2c861bb83908eab 0xd445318bc51595 0x14442a5842310e2 0x2b2e0b789030a8e)) (q (w 0x2d4630f81f70b25 0x2e9c2018be70ac9 0x2c5b0c2b11742 0x108c288851f1596) (w 0x243c3aa85470a96 0x57c101814b0416 0x82e3cf816f1206 0x21c4101814b0e75))) (q (q (w 0x2d6c482473b8a8e 0x2714301861b1192 0x21cc4838b43140a 0x1bdc39e87a70dee) (w 0x57c484873b121a 0x82c27185470a1a 0x1cf239dc16f1206 0x52c5b047558dee)) (q (w 0x14442a584230406 0x147c00584e30a8e 0x243c56584e30a8e 0x57c10584e30e76) (w 0x1f3a005c16f1206 0x241c00e80130032 0x5be05980c082bf 0xe42105c7750709))))) (q (q (q (q (w 0x19dc379473b86de 0x1cf44e286ec8eeb 0x1cfa3cfc6ab0dee 0x48c0a747a797da) (w 0x2d862aa85629597 0x18525c1c50311b5 0x180c36a4b918f8e 0x16441498252975b)) (q (w 0x17d433b86af0b2e 0x236a5d9c6cd0d92 0x2e9a5dac45d08c6 0x12bc0054bb7884a) (w 0x294453481d09773 0x17d43634bbb864a 0x6ac2b24bc584a6 0x2f2628f8546978f))) (q (q (w 0x151a5efc01916e5 0x4c1d84be589da 0x1ba433b859297cf 0x2fa62d286fb0c36) (w 0xc1c37486770b21 0x1bec2d28be90c36 0x146c288878e97d3 0x1cee14e873a97df)) (q (w 0x2fd628d85110f25 0x2fee30e89e50b31 0x2df649d801d16f9 0xe425fec6f51325) (w 0x2ffe15982fb159e 0x24ea600c4530a95 0xbc2601c5d30dd2 0x300a602c1a3033e)))) (q (q (q (w 0x19f42cb4c038b9e 0x45400f4c078952 0x147c4b24c098226 0x1afa605c3830246) (w 0x40c6044c0d8d42 0x68c51383fe9813 0x2592513c399072a 0xa4c0fd496586e6)) (q (w 0x1562149c5970b22 0x115c32145598ba2 0x2cce59982f2981f 0x69c608c1dd0419) (w 0x106620c8bfc9827 0x18fa60ac4db0d6d 0x305e2b08ac9040a 0x30662f9850312d9))) (q (q (w 0x23ba60dc11305e5 0x2ee600584bf1772 0x2eec363826d14dd 0x212a60ec6f50d56) (w 0x1d3c1784c1f8246 0x19bc33a86c71666 0x15543028c168e9f 0x10e621c862e982f)) (q (w 0x227e44f83211199 0xe42610c2a11745 0x2f341c84ba99752 0x48c1b883009847) (w 0x309e20b83b0984b 0xee25e8cbd10a91 0x78417f4c2980b2 0x78c1814c2b86de))))))))) (q (q (q (q (q (q (q (q (w 0x296c38d8b4b185b 0x10842c04c2f8ec6 0x2f465e88c31884a 0x8d2619c2cb0cd9) (w 0x14742a44c358536 0x30e612f81b6986f 0x2c9a5f9c68d17e5 0x180c2c14b278b52)) (q (w 0x10ec25383c89877 0x14642a34c3d80d6 0x310628c8840987f 0x2aa621c56d0915) (w 0xde06180c5006e 0x18fa061c43b0799 0x1a3c5424c458bae 0x31262868494988f))) (q (q (w 0x2bea625c5ed0d89 0x17c5764afb8d26 0x31362ea855e95db 0x2cfa627c4570a95) (w 0x17e4365474f8e9e 0x314e23b848a98a3 0x15c262ac50d0dd9 0x2be262bc5f10392)) (q (w 0x169434d4c598bae 0xc1c2c94c5b8d0e 0x14642a443078b22 0x317e2d8869a98bb) (w 0x31862cf85570add 0x2772580c2951601 0x2c4e16c86891626 0x7fa62fc70118bd)))) (q (q (q (w 0xa6c31f41ff80d2 0x319630586d498c7 0x2e22216c42d0865 0x1a145a144338aaa) (w 0x1394287854698cf 0x6640cd82fe98d3 0x31b62ab868298d7 0xbe417982dd16e5)) (q (w 0x31c6078814e98df 0x1642637cc6f0915 0x1a2c3138c73877a 0x3de07b817698eb) (w 0x5de19681c505f1 0x31de345861b0dd1 0x2d8263cc69117e1 0x9b40e74c7b835e))) (q (q (w 0x31fe28386ca98fb 0x15da640c55713dd 0xb345c34c83874a 0x319e37a8c66990b) (w 0x1602643c2b10721 0x1a7c4cb4c898c06 0x323620b85fe9917 0x15c2647c37312c1)) (q (w 0x1a7c6474c918bda 0x324e1d2856e991f 0x322a64ac1dd1449 0xb2c3414c978a2e) (w 0xbcc11382f69933 0x155c0fa8af49937 0x175463f4af58786 0x1a441e08598993b))))) (q (q (q (q (w 0x32861b98300993f 0x1902651c12b059a 0x138c2a54ca58566 0x32a63128656994f) (w 0x31f62b98c7d0add 0x7cc1194cab8cfa 0x32be4dc86f2995b 0x1b12658c695063d)) (q (w 0x32ce35585ed0dee 0x1a6a65ac27f0c2d 0x1be44b64cb78e02 0x7cc18d4cb989fa) (w 0x32f62d28cb69977 0x14ba65fc5330dd1 0x1d4c0f4452f8a6a 0xc840e28a189983))) (q (q (w 0x331624485729987 0x331e2d780930465 0x18ba664c9670605 0xb6c1784ccb851a) (w 0x1a4c18b4ccd838a 0x33463458590999f 0x1662390c6930e41 0x1cfa669c61b0d16)) (q (w 0x73a66ac37b0702 0x1c044d34cd7808a 0x161413f81e499b3 0x155c4704cdb8b02) (w 0x6400e880499bb 0x39a66fc8110026 0x311a670c4790206 0x259c1804c47938a)))) (q (q (q (w 0x15d2672c12b19c7 0x168c66e45fb8bf6 0xa5c222862c99bb 0xc0c02c849899cf) (w 0x10841dd4ce98272 0xdcc28b89de99d7 0x33be095830299db 0x2182678c2b316c5)) (q (w 0x13044364cf386b2 0x14ac1bc89de99eb 0x33e625f886c99ef 0x5ee062817b0181) (w 0x21f267dc29b0721 0x16844428ad995b2 0x21b40ce81990b66 0x1d8423883b899fb))) (q (q (w 0x21f42c185850c1e 0x22143bd85a70f0a 0x158c2f185d7073e 0x33f433688791702) (w 0x24002819b0332 0x2634f819d032e 0x26aa67fc11513b5 0x2443649ab828e)) (q (w 0x340619089e28013 0x1ebc0f88a4b0635 0x3a408681030ff6 0xb641908d039a02) (w 0x3416004888f0d1e 0xed43bd87970c2d 0x178c5868ac9073e 0x21e45c0887d0ac6)))))) (q (q (q (q (q (w 0xacc44285b30b4e 0x140cc8b6310da 0x1611e819d032e 0x8f643884ad10d9) (w 0x24682885d000a 0x12b400288708f2f 0x1e5c08a8d0110ba 0x2b62002c86d0012)) (q (w 0x21b2004c86d0b5e 0x66400447978b82 0x340a004c885033a 0xb641908cff0d1e) (w 0x2b64004888e95b3 0xb6457140098f2e 0x2b663fd87978646 0x1cf46238c3b10f9))) (q (q (w 0xacc44286f70b4e 0x6540cc8b6310da 0x14445819d1102 0x116a681c00910ba) (w 0x1eec43e87a117a2 0x152444285e90b4e 0x2d8c11d819d0566 0x664107807b10da)) (q (w 0x158428b840d032e 0x33f443c800b0ac6 0x217456c8d03111e 0x33e40ce81970012) (w 0x30ec32d400b800a 0x15842d385d510fa 0x66467e887910da 0x311a11dc19d032e)))) (q (q (q (w 0x223c2c1873d0c06 0x169c382823b10fa 0xacc436888508ce 0x6540cc8b630536) (w 0x14445819d1102 0x2172002c00b10ea 0x1eba002c0050012 0x21d2004c141027e)) (q (w 0xf942638449137a 0xe6c43683b30132 0x65c0cc85630b0a 0x1a3c4478005033a) (w 0x1a4c43e869510e2 0x2e0868cc310f2 0xb64004810913b5 0x4243d740098642))) (q (q (w 0xc6c0f88d0101f6 0xc8416c800b0012 0x2e67f87ae8013 0xb6418d81f10206) (w 0xe4119423b8642 0x33dc44744c78386 0x8cc41e81bd138a 0x1ebc0a3805d10e2)) (q (w 0x22040ca8313098e 0x36c08c8321000a 0xc5c034800a8627 0xb6411d80db0626) (w 0x49467b400b8642 0x21c411dc83d00d3 0x2c3478695111e 0x122a004c0090ff6))))) (q (q (q (q (w 0x24680400b95d2 0xc8416c8cfe8013 0x131e67a87fa8627 0x1ebe379850d092d) (w 0x15823ddc1f715a9 0x1eec32c88790baa 0x22143ed861f08d2 0xa6c15982b110da)) (q (w 0x1a4c0ce819716c6 0x1e243e1487190fa 0x2f3c1d2887893b7 0x11a432c83e50baa) (w 0xecc30188850fb6 0xa6c15982b100e2 0x2d8c10785850b06 0x21e60ce81970332))) (q (q (w 0x2442e800510da 0x2442e800510e2 0x15bc2718a5890e3 0x145c25c887495ab) (w 0x186c447869f0daa 0x263c24b4ad98c06 0x186c11d888e931f 0x221443e84690cb2)) (q (w 0xa6c00282b310f2 0x1ec3ed886d16c6 0x66410787970ff6 0x2ba6004885d032e) (w 0x185422d87a10f8d 0x151c20286d50f32 0x1c1a61dc5170a92 0x11bc25c86831456)))) (q (q (q (w 0x2aa44474cf5832a 0x19b424a869f0a1a 0x164c1d983c319ea 0x222c56c865d0b22) (w 0x17c42f6855704a6 0x21f423486931702 0x17541598879110a 0x22040ca819b15d2)) (q (w 0x21c400282d9033a 0x1f6c4368b630536 0x83c3cb87fb00f6 0x21740cb819919f2) (w 0x552002c23d0012 0x664677400980f6 0x1a2c54247fb8336 0xdc441e48718c36))) (q (q (w 0x16002886518d6 0x21e615b84571341 0x1bba554c55717e1 0x1a6a56cc6030a1a) (w 0x2afa574c6850dfa 0x1b525b1c69f0a2e 0x152a5f8c69f0a2e 0x10f41e44c6b89da)) (q (w 0x146794cf58b26 0x33e61d2848a99e7 0x165a67eccf511c1 0x332267fc1f50786) (w 0x9bc2ff4d038256 0x12146304d05883a 0x318633c848a890b 0x13c2683c5170a8d))))))) (q (q (q (q (q (q (w 0x8ec2634d09880a 0x108433189f08477 0x1a4c3dd4d0b8f32 0x343627e89988f77) (w 0x8ec4478cf31116 0xecc4ab883c9a1f 0x11242a4483d99ba 0x1bcc1f2850d1a23)) (q (w 0xecc1d285bb012e 0x160c2c2886d0c06 0x21e43ed883d10fa 0x1a3c5c085f9138a) (w 0x33c43fd885d10ca 0x175436486f7110a 0x3c440e8c7f0a0e 0x1aac687887505d6))) (q (q (w 0x664263823b111e 0x65c44081950336 0x2184679888b033a 0x155c4c64005800a) (w 0x16002823c832b 0x21c20cbc3251625 0x1a2c5f441998dee 0x67634383068337)) (q (w 0x26aa11dc68b164d 0x168c0ca423d8d2a 0xc1e31d8ba0832b 0x238a20cc6ab0831) (w 0x1a3c3cf44c7801a 0x1e7e3378b308c77 0x14f629e83f70a7d 0x14fe2ca86710b31)))) (q (q (q (w 0x131a20cc6f50831 0x101453144c78112 0x229c04488e88b2b 0x1f6e0d7899c8b33) (w 0x1fee00280ef16a9 0x1b345f186791885 0x207608985070d92 0x1974312801d17bd)) (q (w 0xec4113821f07b2 0x11420b81d10bfe 0x9b424582f304a6 0x19ec35786ad033e) (w 0x2f8c36685d30cf2 0x189628381130d92 0x5fa41ecac7100d 0x2f2c505485d9a0a))) (q (q (w 0xbac13b833b0196 0xb345018303041a 0x832430c00503ba 0x21860ee886104b2) (w 0xb34430802505d5 0x6bc2aa81dd041e 0x1e4c3bf839e90c3 0x21b60da82ea90cb)) (q (w 0x21c60ef8075041d 0x21d634483290d35 0x5aa43ec1dd0605 0xa440e8817d001e) (w 0x1ab427c86c89103 0x2d1c24382f2910b 0x223e0ee8cc89117 0x238e239811f0931))))) (q (q (q (q (w 0xbfa4c6c5bf10e9 0x160a4d5c33b067a 0x9de13c827714ba 0x2e32505c12b02a1) (w 0x1a3c3414a5d9242 0x1b32563c6ab14c7 0x32c5d74b138bea 0x2c9e002815502a6)) (q (w 0x11c4598c11f092d 0x1dec3b0870f0a1e 0x8ca5aac005073e 0x14b2043c08703e2) (w 0x122a5c0c7690f62 0xc0a5c6c9b1079e 0x18625d0c13105aa 0x14644874bdf84fe))) (q (q (w 0x145c42d4be98a3e 0x14fa5f4cbe91096 0x175c5e74c438c52 0x1f5c27687f299e3) (w 0x33ce28c88528faf 0x277a687cbe90a8d 0x277e09b852b0706 0x2b12689c5d70ac9)) (q (w 0x2b16345859b0b9e 0x158c2af825f0bd1 0x140436545e98cce 0x31963318c649a2b) (w 0x158420685db0e7d 0xc1268bc0050ac6 0x1b521c1c383026e 0x263a68cc6a50a42)))) (q (q (q (w 0x125a68dc1250a56 0x1b5a291c1250a46 0x1e341dd4d1d92c6 0x1484293873e9a3f) (w 0x19f42454d21800a 0x152420285469a47 0x29260028a489a4b 0x2d02568c00515a1)) (q (w 0x144764b41800a 0x1c3e002870e91db 0x1c7a389c0050e25 0x14521471f800a) (w 0x1c6e002871a9487 0x1d923b1c0050ec5 0x1452d4765800a 0x1c66002871894b7))) (q (q (w 0x8fa3adc0050eb5 0x143d3423f800a 0x1cfe002873e8f4f 0x285a5dfc005177d) (w 0x145bd4a17800a 0x2ebe0028bae96f7 0x1cd25f0c00517c1 0x145d54735800a)) (q (w 0x2fae0028bea9757 0x30ba5a5c0051695 0x1466a4c2f800a 0x2054258890a800b) (w 0x12bc261880899ab 0x204a694ccd51a4f 0x1c044c64d2b8986 0x1c6c3ab81e6931b)))))) (q (q (q (q (q (w 0x1dae3b587a89a5b 0x320448247a99a12 0x2aa2640c8ef1206 0x1c6c3b14aa98b42) (w 0x1c6c3ab81e49a5f 0x32c06681869a63 0x2e9c155873e830f 0x205c3448cb68557)) (q (w 0x257c18d4d339006 0x7cc2d185929a6b 0x3742704d378aae 0x196422280c081bb) (w 0x196269cc5f504d6 0x1c8a69dc26d04ca 0x34fe03f8d3d8e1e 0x350652d875303c9))) (q (q (w 0x209a6a1c5270db5 0x245400e80130032 0x351e38f83ec9a8b 0x352618186690b05) (w 0x352e0f083811405 0x353611a803b045d 0x295a137c26f02fd 0x72c2bb4a578342)) (q (w 0x1b54211863c8397 0xc845284d4f8c16 0x145428787929aa3 0x355613c86149aa7) (w 0xc5447581eb1445 0x4241918afe9447 0x35664e286f29aaf 0x122a65dc6931975)))) (q (q (q (w 0x1a7c4b04d5b822a 0xb3409583009abb 0x14ac09284969abf 0x358e0f9859a9ac3) (w 0x35962e685d30d8d 0xf226b3cbe9129d 0x15dc490406180c2 0xf3c10681a7035e)) (q (w 0x173c2c9859103aa 0x2c926b4c5d10b9a 0x16742c94b258d26 0x35b624086829ad7) (w 0x173c2c9806d0b21 0x1e241dd4d6f8ba2 0x14ec6014d718f26 0x24e2601c3fd07f2))) (q (q (w 0x147c4294d739aca 0x17442e68c929aeb 0x35de0ee82109927 0x214a2e4c3a50b91) (w 0x15d268dc6051a36 0x17442e685710b92 0x25b627e896c8b93 0x28ca6bcc5df0e7d)) (q (w 0x7746814d7b83ba 0xc5c0ff83189afb 0x35fe369830483ff 0x324a1c1c38310a5) (w 0x1bca6c0c8f70b76 0x360e468868f0a76 0x174c23a86950d05 0x214a6c2c2d90ba2))))) (q (q (q (q (w 0x1a2c3754d8793be 0x241c6c388d09b13 0x362e1d9853e9b0f 0x1a444688383120d) (w 0x14fc2c881d50d26 0x36365dc88ba8707 0x29ea68fc71f1a3d 0x166c53dc31f0766)) (q (w 0x31fc4194d8f8d26 0x19ac3884d919272 0x1d7c4684d938606 0x16440ea81f30766) (w 0x174463c89070b26 0x174c3624d958b9e 0x335c2b74d978b9a 0xebc0234cd78ae2))) (q (q (w 0xebc2ba4d998142 0x367609884969b37 0x91c2d385af058d 0xde44294d9f849a) (w 0x174c23786829b43 0x1a446c34da38ba2 0x17441c14d878d26 0x11ac32a86ff1276)) (q (w 0xb1416385cf0b9a 0x24ea1c1c24d048e 0x12e41e44d879b0e 0x23da6d2c3f9091a) (w 0x36944838da78782 0x1bfc1c18d871ade 0x17342e7846b0caa 0x93412382c5058e)))) (q (q (q (w 0x254c1bb8c3a8707 0x241c28b89f10cc6 0x15e449d8da70766 0xe0c48a8633016a) (w 0x93412382c5058e 0xf2424e8cae9877 0xa6c1fc85cf0ba6 0x22ec16c8da29b0f)) (q (w 0x31e448384951ad2 0x241c67985cf0ba2 0x7ec61d8d8718f2 0x17442e785931ade) (w 0x245412688a30536 0x214a61dc3b30706 0x234448385171556 0x1a2c34986911276))) (q (q (w 0xe0c48a83b31876 0x145c09b89649557 0x24ec468890710a6 0x164466886930d22) (w 0xe0c48a85d10b9e 0x145c09589648707 0x31e64fe88529877 0x2aac1c14d698536)) (q (w 0x2aae6cf88f68707 0xc8c56d43838706 0x28e44294d6f85b2 0x35ce1ac8d729b0f) (w 0x23426d1c36719f5 0x173c5924da593d6 0x24ec6d28b258ba2 0x2aae1c1829b1556)))))))) (q (q (q (q (q (q (q (w 0x174c555868b195d 0x1c42555c29b0b9e 0x1bca5bac12b16ea 0xd9c1b9893b0d16) (w 0x36426d2c5cf0ba6 0x17342e9835906ae 0x24ec3708d729b23 0xb641b388bb0db2)) (q (w 0x14341c18cbb062a 0x23744294d739556 0x198c6b988d11b4f 0xe0c11584950cd6) (w 0x2aac61e83b30a1a 0x35ce1e3890700da 0x1a2c49d83731369 0x2c942c988d1136b))) (q (q (w 0x1b41e389071ae6 0x14341c185d10b9e 0x1d6a6b9c3b31556 0x79c68b875104ba) (w 0x182c30686610d4a 0x2fb436d899700aa 0x15e41b98a7912ca 0x2484555850d0406)) (q (w 0xe0c2d489350b46 0x36a6550885292cb 0xf224fcc9f91275 0x2aac1fc8d73093a) (w 0x173c3498d629ae7 0x259449d4d638ba2 0x173c123853f158a 0x23442e882511106)))) (q (q (q (w 0x27e24b2c3831ac6 0x25940ea821b19a2 0x17442e78d6311a2 0x2596555850d0706) (w 0x163c6ca84c11021 0xe0c4b28d731b3e 0x163c4da85928b1f 0xf04592890711a2)) (q (w 0x25941d98d731b3e 0x173c1c18aab0a1a 0xcb457143838ba2 0xbcc10f82f68b1f) (w 0x2044095814f01d2 0xdc4429458f8b1e 0x1a3c4dac8d112cb 0xe446b4893b13f3))) (q (q (w 0x14cc3794aab8536 0x24ea6b9c5cf0ba6 0x36866b98d9f9b42 0xc123bcc1c30ef1) (w 0x36b65868dab8926 0x174c16c8d6d1a01 0xb2c6d34d6d8ba2 0x241c6b688d10b1e)) (q (w 0x163e6c888bb1556 0x35b612e82630ac1 0x8ca6d3c29b1b51 0xc8416c823d0ef2) (w 0xc8416c831b028a 0x22ec5558da711a2 0x20423bcc58f1b22 0xc6c08c814302a6))))) (q (q (q (q (w 0x36a44684daf85b2 0x1de403882291b5e 0x2aac6c888bb0b1e 0x1a3465f42298536) (w 0x1cfa2c7c5cf0ba6 0x12ec49b47798506 0x2aae5868920926f 0x2ef60ee8bbd13d9)) (q (w 0x195265fc35d0e7d 0x17342e7846b0dfe 0x34f669e807c9b53 0x2b4e1db813915a5) (w 0x2e9c64983b51555 0x151c2a48d2509ca 0x2aae47b83831256 0x2aac6d7c4ad120d))) (q (q (w 0x1a3c6d186f30a1a 0x2d42e98da711a2 0x195437b89390c66 0x23dc2e785cd08d2) (w 0x35a449d8da9122a 0x91c11482c5058e 0x15544904aab849a 0x13945d38c931862)) (q (w 0x24ac2a485471a4a 0x14346d3c8f70706 0x23443478da30de6 0x1bdc49c8aab03ba) (w 0x174c47b84690caa 0xe0c49585cd0b9e 0x245431980b51146 0xb1c6b4893b1b52)))) (q (q (q (w 0x9341238229058a 0x1bbc346853a8453 0x173c2e98da30dd6 0x2aae2a083fd07f2) (w 0xb646d4cd911175 0x33ec1b3868f062e 0x91c12682c70456 0x26d41148aab0ca6)) (q (w 0x1d2452d4aab99f6 0x1e743be8bd899f7 0xcc2018c3108b2 0xa6c2b0855f0c86) (w 0x175c1c1892b0aaa 0x24e405a85bb1242 0xb2c61288529863 0x36c666182f511a2))) (q (q (w 0x36ce089835f1065 0x24e425e88111b62 0xd6445d4db58df2 0x30c42e18db51b6f) (w 0xb1c49c82230456 0x194c37c89350592 0xe0c12682470dfa 0xb2655589150452)) (q (w 0x17442e684890ae9 0x12246d88db68913 0x12f44088d651272 0xb2411482230456) (w 0x1baa244caab122a 0x173c2e9836713f2 0xb1c2d988f68b87 0x8a412682470912)))))) (q (q (q (q (q (w 0xe0c25c85c68913 0x2ce441945c78d2e 0x24e46c8835f1176 0x88c11585cd12da) (w 0x245416482290b8e 0x245449b84891556 0x35a449d42239556 0x1a442942238446)) (q (w 0x8ae5a0820c8453 0xdcc5de8dab14f1 0x369c49c42c983ba 0x368c37586f70ca6) (w 0x18cc2e785d319e6 0x12e447b44898d1e 0x171c24489148b8f 0x7f41638d691276))) (q (q (w 0x241c12382c5016a 0xe0c11188f7095a 0x1d943e440b5849a 0x23441658cee83fb) (w 0x364445d8d5105e2 0x13042568811120e 0x85410c88f703aa 0x15da05ac223016a)) (q (w 0x1cfa10ac21b042a 0x6bc5e742198c12 0x88e13d873e8437 0x3042126c03316a9) (w 0xe0e0d382c58566 0x2b42244ccf30a91 0xd9c6ae45c789ca 0x176c2ec873e8ca7)))) (q (q (q (w 0x3cc0768c2e8dfb 0x196c1ef8656926f 0xf7e05a85cd0b9e 0x53a4fcc043039d) (w 0x46424b4aab823a 0x146c30786d49673 0x304624684c896ab 0x30c645d8d871771)) (q (w 0x2dac30882591a5d 0xd441b98b170722 0x6ac153821299df 0x124c0958cda854f) (w 0x30e26b2c55517ee 0x1c7c2b1855f01da 0x53c0128073073e 0x12b44838d6502a6))) (q (q (w 0x1e4c3a587570efe 0x15545e8878f07da 0x13942748c931242 0x1d2e47b854b0a92) (w 0x1d2c495868b1b29 0x11a448a87070fda 0x170432c844908ce 0x2d42e685cf0406)) (q (w 0x1d2e47b895d0d72 0x23dc2568489120d 0x2fdc5938c7a9873 0x30c64908c3102a6) (w 0x151c28783591b19 0x30c403d8ba709ca 0x24842aa859517a2 0x30e422486590b66))))) (q (q (q (q (w 0x24d405a85cd0b9e 0x11242444c3191ee 0x169c5f98659120e 0x15043838c311256) (w 0x2d42e885cd0b9e 0x228c47b895d0d72 0x842244c9350e96 0x2f5c38d8b41142e)) (q (w 0x5541538bf70196 0x36da5ebc55502a6 0x33bc4688bf39b0a 0xd445eb807500f2) (w 0x2f5e408892b1146 0x20445eb8229120d 0x77c1db8b0c97af 0x169c5eb892083bf))) (q (q (w 0x1bfc32c893b0b66 0x1d2c244891508ce 0x2d42e685cf11ee 0x23da244c811126a) (w 0x170447b43df87be 0x24d424483de8e97 0x8a45dc8da887bf 0x17342e786590b66)) (q (w 0x1bdc49d88a3016a 0x24e4382891511ee 0x8a6408893507be 0x14c015841117c1) (w 0x2ec05e821102aa 0x133428d82b100f6 0x11a42a585490fda 0x24ec45182290892)))) (q (q (q (w 0x24e438289150dee 0x23dc408893507be 0xba40b88b7a8057 0x2f419d825d06ee) (w 0xac41c881550426 0x14c4b6893a80a7 0x119c23587ed107a 0x112445183df1272)) (q (w 0x17342e7802b0cb6 0x14e4088935016a 0x24542a584e31b2d 0xac32d844900a6) (w 0x24d405a85cd0b9e 0x23da015c3df1272 0x145c6d74053895a 0x170432c84490a92))) (q (q (w 0x2d42e685cf11ee 0x1c1448a86f71276 0x195a05dc9351272 0xf7c01580bb0e96) (w 0x2d42e685cf126a 0x2d61b681808057 0x2ee2108c650929 0x2f62e685d31a29)) (q (w 0x31e20b8c1d5062d 0x8a601588a30566 0xf7e5648205179d 0x554208c0790e35) (w 0x2f605e88328913 0x1d2e52d81db1485 0x1fb649d85cd1971 0x11cc52148338452))))))) (q (q (q (q (q (q (w 0x1d452d87af126b 0x28e41a8812500f2 0x173c2e9885306ea 0x35f4495496d86ce) (w 0x25b4347868b11a2 0x241c3468d7292db 0xe444b6c36712da 0x8a449d88111146)) (q (w 0xac41989390bbe 0x24ac60985c88bbf 0x2574347868b11a2 0x177c2868caf1146) (w 0x248431985cf0ba6 0x24e4114893b0bae 0x228c159802b1066 0xd744b645c98056))) (q (q (w 0x228c40882291276 0xe4448a88331272 0x177e01588a30566 0x2e84521835d14b5) (w 0x35dc0ee807900ea 0x241c468892b06d2 0x1bcc346868f0d16 0x173c2e983670506)) (q (w 0x177c28682291276 0x172445188110c7e 0xac48a88331272 0x1a8426686be8b93) (w 0xacc2e483908bbf 0x2d3a2e4c8a30056 0x20ce2a3854909ca 0x7540ee8ac51255)))) (q (q (q (w 0x4ac24d8cc90766 0x17441288883048e 0x173c2e9848d1b06 0x8a449d83fd07f2) (w 0x172445188110a82 0x14c48343f986ce 0x1c7a1fcc3f900a7 0xe421fec11f0252)) (q (w 0x32645c343f987f2 0x17442e9885308ea 0x97c3b1496d8d1a 0x2d3c2c186430506) (w 0x1c6c38f866905a6 0x1d41068ba10606 0x4ac6bb81dd00f2 0x241c468892b0a1e))) (q (q (w 0x1bcc346868f0d16 0x24ec2e785d306ce 0x172445188110452 0xe441fc850d0056) (w 0x97e1b386ee8453 0xac45182b30451 0x24ac1d98d628453 0x11c455f83f9892a)) (q (w 0x1726114802b0d4a 0x23dc49585af1649 0x2c962038b091147 0x17643498d371241) (w 0x1814305873f1256 0x173c321864104c6 0x2f25c3c2290056 0x2c9439f40bd86b6))))) (q (q (q (q (w 0x17245c380bb017a 0xddc48a82290056 0x2f61b988d106da 0x24ec2e1c6f90b85) (w 0xfe205ec915017a 0x1b6c4a988d10c0a 0x2044114802b19ca 0x172465c893a8b93)) (q (w 0x24e448a85cd017a 0x172620385ea817b 0x259446886951b41 0x2f4483839106ce) (w 0x35042c140bd922a 0x2afc4c786610252 0x16bc47b49658c0a 0xdb44b288a2964b))) (q (q (w 0x204411482030056 0x24ec1b988d105f6 0x25941fc4b878b86 0x80c0158bed12a6) (w 0x20441148ce511a2 0xab41518b870fda 0x367a1fcc9390056 0x181445145c38b86)) (q (w 0x1fb601582290db6 0x79a2c7c6f90b1d 0x234453c896300aa 0x18143ad87510fda) (w 0x80c36c86db17da 0xac15182ad0452 0x163e2c7893b0b86 0x241a2e1c2590e7d)))) (q (q (q (w 0x245405e83f90b1e 0x9439a40bd9272 0xd7c028847307f3 0x126c24b814f06b2) (w 0x2f44298a39024a 0x2c9429f40bd9022 0xac2e78abf1256 0x163e33181d50452)) (q (w 0x24523f6c5af1b29 0x2f448388538956 0x1fb63f688f6817b 0x228e40882290d26) (w 0x20444518d1b1255 0x1fb411448a38056 0x96c31e47ed9022 0x7943ac8b4f0c82))) (q (q (w 0x160413d80591a82 0x198435286a70b06 0x1fb44958abf0c0a 0x80c45189070d2a) (w 0xac05e82fb0452 0x160402c824c8fdb 0x2f3c2aa8ac90abe 0x17342e986ca849b)) (q (w 0x24e405e854709c6 0x25963938a5a9147 0x24ec347870d0dd5 0x173c2e983670fda) (w 0x228c35c85410c66 0x1fb6015895d017a 0x1c3449d868f1805 0x253c35c85410c66)))))) (q (q (q (q (q (w 0x228c01580bd0fda 0x1fb64518bf312ba 0x175c35f84e90499 0x36042bf83b51242) (w 0x163c49d8ac51256 0x125c0ea83b30cc6 0x91c0958cc90936 0x8a42e882511106)) (q (w 0xac05e88111146 0x26d205ec7ed11a2 0x25b449d42478fda 0x2f44838247129e) (w 0x228c40887ed11a2 0x174c27e86ca817b 0x91e48a89390b9a 0x364a126c2a30ec5))) (q (q (w 0x9460958051009e 0x91c2c7ccf30179 0x3404114405380a6 0x17363ad8750848f) (w 0x183402c81e705a6 0x357458b83050602 0x80c1b9835d16ea 0x204401580530452)) (q (w 0x14c6d982468ba3 0x175c6c08920848f 0x14c05e82290bbe 0x10bc55e42298056) (w 0x36945c0892b0852 0x1cd23f6c50d06e2 0x1d6a441cb6b06be 0xf9c29687b106ba)))) (q (q (q (w 0xdc41b4836f0fda 0x9412882291106 0x4ac2e8814f02a6 0x204405e824711a2) (w 0x8a648388bb00a6 0x177435f84050c79 0x8a41ac8052848f 0x17340f3422990a6)) (q (w 0x8a46ba80bc87cf 0x163e2c782288b9b 0x241c346870d0dd1 0x174c2e6893b0b1e) (w 0x2f428686330b9e 0x14c11485410d72 0x1d8a015c95d0056 0x15da029c37706da))) (q (q (w 0xc1205ec3d707a2 0x1304015422983aa 0x19842c1402b91ee 0xf5e3028abf07a3) (w 0x23722c7c4250e7d 0x173628c813712ce 0x30022e7c50f0e7d 0x4e452145d189d2)) (q (w 0x1c3c39980f48ba7 0x1fb60f18ad281eb 0x204613d82830b05 0x214e610844d0e7d) (w 0x542441c2630c85 0x842451c0750252 0x22ee1dd805100b2 0x234621784230c81))))) (q (q (q (q (w 0x126247bc125029d 0xff438f8907876e 0x2c342158616922b 0x24ae268866c9243) (w 0x83249cc42b15bd 0x9d40f4493b84f6 0x83a13ac20f0426 0x1a7436a495d80b2)) (q (w 0x15f4336496d8d96 0x34742bf8304936b 0x1ec4296837315a7 0x14b621487131a3e) (w 0x24ca3d8c57f1421 0x2c9618d86930d1e 0x337a16bc71b05ad 0xc8c4f14b818a62))) (q (q (w 0x275a082c105170f 0x6ec1064bd78646 0xed40ec873e97e7 0x300e6608a5a9803) (w 0x2c1e1eb8b0713b1 0x165a582c02b1609 0x2a5418c4c1383f2 0x2e3a618c66f0d3a)) (q (w 0x2e3e3668be30baa 0x84a53ec02514f9 0x2f5a61cc025005e 0x169c6694bd785b2) (w 0x1084215863c98cb 0xdf6353837c98f3 0x167430d855719a1 0x3266347831e9927)))) (q (q (q (w 0xaa6154829f14b5 0x32be2f685b30aed 0x8ae1aa834d0455 0x33be1b5837514b5) (w 0x9f613d827d0311 0x24c2679c6650d7d 0x1bdc48b4d1b98ca 0x1aac5754d378df2)) (q (w 0x2576028895c9ac7 0x126402a804d041d 0xb9c336495d92ba 0x68c0d083169acb) (w 0x35ce0ec85869ad3 0x1a2c2ab861b1ad5 0x35d615989a09ad7 0x15ba6bec6770add))) (q (q (w 0x4c45b44d818b3a 0x360e0ee83ba96d3 0x94a6c0c5571b01 0xac3f142538056) (w 0x294e0158a528fc7 0x2712506c02b1419 0xac58549c58056 0x23ae01588ea9617)) (q (w 0x62009c02b0025 0xac00e40198056 0x18ee015863a803b 0x2f125d9c02b1765) (w 0xac5f34bc58056 0x311e0158c4697cf 0x295a6acc02b1ab1 0xac5114a578056)))))))))) (q (q (w 0x288e12e8b6e8057 0x232a5b7c32305e5 0xdbc3b14d85970e 0x363608288449b0f) (w 0x1b2c20e826f0bfd 0x10760bf874104df 0x5fa6c8c01d0f89 0x1aac20e426f84de)) (w 0x180c12f8dac883b 0x15c212fcb5b03ba 0x2d6e2da81c10be2 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,38386715538020300621275180),(4,22541666254865),(5,8117513229724589768740),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(21,631406850801201707510618407062),(27,515044718053547161499015979150),(41,222109872152620),(48,963883583378350217),(50,13825794191),(52,69824827088921),(55,59848580340445931772117127),(67,70124486763719268796407943),(69,62870046267194771252543621),(88,5476443726140886604736308961148934),(90,8523726907),(92,572024229395554366),(93,4685981953163004616783),(94,8707894637619850805385),(97,1035950524204638342),(110,75566055071195379098886291),(115,7748447747163028619411),(122,1033125766064871882756),(123,5598172847292195230233262878195716),(130,100617461932185),(175,981902380337037398),(178,9224371956933029240979),(183,515045322516465967765447049350),(184,9076653869361651925031),(186,2029367050631890780169),(187,1031423831812808852),(189,62870636581021727692275848),(192,69826370846779),(195,423372451913834515),(202,8523427204579471057065),(203,1121500773102297223),(204,1148557009375518910),(205,9408961006405741690977),(206,9187550532977523703905),(219,10773132750418941878276),(220,10773348923201055662084),(221,10773348927599370608644),(229,8707908163811694452869),(231,810742502202318980),(232,1026915284316102788),(233,1026919682631049348),(239,463926292795170823),(242,10846928735012546469894),(243,10847144907794660253702),(244,10847144912193109417990),(253,819750800968704134),(254,201764276387884),(255,609136019573626447386241253544),(256,1035927981531652230),(261,120897230824728158263427102),(266,8707894634869595381927),(268,279808000370424894123485380652),(269,486445391383273513),(273,27203708975712865310048295),(276,91813382119446),(277,31131795426143838979375108),(285,9408924972110828724393),(286,7932928714643804070023),(287,220455974060076),(291,563017031214809165),(294,1819516375757365292),(296,391843405828792327),(297,102266259734690),(303,5192928275054046645277593252061225),(311,626473226597592430475019002004),(314,88859811120683203371794438),(315,463901001477644326),(318,423364206113579034),(320,30239925592079),(324,1080968925809049744),(328,125355601207437),(329,609136625549358428175966994566),(339,55528357437448),(340,1783487578738401321),(341,277325772619590373231051546670),(346,508929300297359377),(354,508963386433019940),(356,572013783363805225),(363,17531416866987303042596868),(369,9335160511064274591891),(382,9297974246605583335548),(387,4575283472122811891761),(389,16711745622),(393,100617462030469),(394,855785096552431766),(398,9076653869361651949718),(419,1108009767241474203),(420,69827176357919),(446,69825297080351),(449,743156067835764777),(457,887298196832829572),(458,896305396087570564),(459,950348591616016516),(460,124804368744580),(472,1026932878649892996),(484,963883583378350214),(485,1035941177416278150),(486,1035945575865442438),(488,67627347927078),(491,572019281996005414),(495,4058770141607484596265),(499,30829748429675369062522886),(502,224306412503116),(504,923326993851793540),(506,932334193106534532),(508,1918587496001439866886),(509,986377388634980484),(510,1842020078028251140),(511,119860593524899),(516,247725469846462489),(520,14942047361034562379782),(524,140204713124045),(526,77078356079875578978869396),(534,38387453479846891496267846),(536,140754468946013),(537,563012082741321796),(540,1144046262788169902),(574,67623522172948),(578,1121526065091354845),(580,14942047361034696671238),(593,139103052218396),(611,69823878703367138647023751),(657,409875400349704217),(662,15952663001182004917479537054637408260),(663,77380661434359820882550991),(670,139653010940118),(671,1071984270166769830),(684,15436906723),(686,4501496501875354517541),(709,76473745654672370307825840),(711,33551012273072582468943916),(714,68726255394893),(716,74960817064825511073480744),(737,3320765255823988760622),(739,2576175538225075449395465706487852),(740,13429788191944442781740),(742,53332152868895),(743,240189082819664412155060797484),(744,68725986926609),(745,14647106637931078631428),(751,68726725271643),(755,33853944789827131569438764),(756,110016824881920224040419396),(765,8449626711987856973988),(767,1080994217999302828),(768,1135039063399170220),(786,1153060608130064541),(790,1080995317645164718),(791,1144046262788145326),(792,1144045712428351662),(797,9408979020803646873762),(809,860257356205662311),(852,14905536733288342437946),(859,1144052860663316666),(887,1153061708313116862),(888,1144045712428294318),(894,34156176249234388490338350),(903,213856219611140),(904,391858252256043033),(905,216055242866692),(906,391851654179504150),(907,2039894),(908,213858904293420),(909,222652312633348),(910,3318039),(911,224851335888900),(912,9224412492627606724791),(915,3252489),(916,3318025),(917,3350793),(918,136347965653055),(919,3350797),(920,3318031),(922,1918587496001439842308),(923,3318037),(924,3350805),(925,3691372585),(926,1153061709319905453),(927,3320765255823988736044),(928,140204713058524),(929,3318043),(930,3350811),(932,3252517),(933,143617668984422448746939432964),(934,3350821),(935,77380587620352028849905832),(937,3252519),(938,140204713058477),(940,3350823),(941,216057927548972),(942,14646976032994075500562),(943,391851654179504153),(944,213861052039244),(945,222105241501740),(946,224854020571180),(948,216060075294796),(949,191870819483724),(952,90712930852872),(954,9408947493957323702462),(955,3350847),(956,33551012259561783922475052),(958,3219781),(959,3252549),(960,3318085),(962,3187015),(964,3252551),(965,3318087),(967,222657145061452),(968,14757962780698666025018),(969,217709342736460),(970,15053047628335000698926),(971,12282405017),(972,69827176439887),(975,9261305965378909757502),(976,3318097),(979,38386863166017186210103340),(980,37480131907819716311875612),(981,3318109),(983,631424986976139899957829845014),(984,33551491978487742350098473),(985,756685010740740136),(987,1026900988382969956),(988,3285357),(989,8781695141208258961583),(991,109960961769604),(994,1134987379439861884),(997,1143994578694602878),(998,1080944183911415920),(999,963850593599782998),(1000,819735405523927094),(1001,1035908187637710950),(1003,9297861653862831333392),(1005,454893802491289620),(1006,657604719426961424),(1009,8523251547150365327510),(1014,56630687752199),(1015,131951059410985),(1018,30239321432071),(1021,1823973793681547270),(1026,684627416702812184),(1032,56631426015279),(1038,1153060608197173405),(1039,54429382639636),(1043,1008886589873487968),(1049,1837537375027994718),(1054,900803498021822473),(1059,80273342496798),(1065,240187571441019947888278757393),(1070,72544293960510360868069524),(1072,463926290647785513),(1074,405366852517666820),(1076,810728206269186100),(1077,486444288650321940),(1078,454892702778163205),(1080,463893304023654407),(1082,1153058409375260841),(1084,1139548152262303761),(1086,463901001544704022),(1088,4624934149143186556485144841265300),(1089,62127776071725),(1090,140754468692125),(1093,77380587534759446472704168),(1095,3800452665381587591190),(1099,1031448572636463213),(1103,8412548563055132721192),(1105,391835709247488007),(1111,486444289657053225),(1117,12027736546106338050089),(1122,16912711733),(1128,62128782958640),(1133,1117012568181407864),(1134,47832447205407),(1135,8560329705973257527462),(1136,8560329705973257527465),(1137,47833453633555),(1138,572004985123282975),(1139,138001058799764),(1140,1116972980930379896),(1141,77075810226508334890238102),(1142,250093509938992619872183500836),(1147,47830836387860),(1155,463918595878076423),(1162,123616465476733266517180420),(1168,906210194052786850746367066150),(1173,441403896880578610),(1178,1787976886391980036),(1179,2089231806845364757556692634509333),(1180,572025878461669447),(1181,283753167957860388),(1188,8855486617253091852492),(1189,463924093772251215),(1190,9335178537559156260917),(1191,69827377741886),(1192,900789752851865655),(1193,69825297276990),(1194,69823140833611887920095368),(1195,436896997308620825),(1196,463909248217432086),(1197,68725987065933),(1198,391858250309730311),(1199,1071984270166614182),(1200,572024230469492798),(1201,67624126308374),(1202,145689183371308),(1203,51682885394454),(1204,34088551882774),(1205,391847256133115935),(1206,9335115471763895337054),(1207,815249400431542409),(1208,60480052568134),(1209,16711581748),(1210,12080578612),(1211,16644251768),(1212,1253496),(1213,9371909852130196578344),(1214,10201530392),(1215,983064),(1216,12080848948),(1217,77078097884011393944461478),(1218,140754603188444),(1219,15033639008),(1220,1253472),(1221,9335137996365948010692),(1222,1139547611097129129),(1223,572017632124526614),(1224,990910128676315293),(1225,140754603188460),(1226,12215066678),(1227,69827176415287),(1228,140204712927452),(1229,84122639171612),(1230,30240126828564),(1231,139104999932013),(1232,9335178463332792926256),(1233,109961431654452),(1234,819739254820618292),(1235,1153060609002873052),(1236,9408924976506190790818),(1237,3959873574),(1238,101167217746067),(1239,12349513875),(1240,896315842521899142),(1241,7583809553),(1242,4501469469831491633191),(1243,7010591510957722353799),(1244,1564720),(1245,833250047327371304),(1246,69825498636368),(1247,4685734330490177342700902465847428),(1248,8781695141206178586793),(1249,7010591510958125162646),(1250,1148522920622260386),(1251,990899682309079188),(1252,8449599688190062829716),(1253,1148557009912398008),(1254,9445854497302006636713),(1255,1044936279962443912),(1256,140754468700269),(1257,69825297342526),(1258,950360688727212182),(1259,9408668240540568174742),(1260,572019281996005438),(1261,3006791),(1262,1121500773102297238),(1263,69824827285535),(1264,7932928714643804045462),(1265,101167352160404),(1266,127007486173270),(1267,7583809577),(1268,69826572116009),(1269,8523276336),(1270,69822679760934),(1271,1044961022799585444),(1272,572010484829143110),(1273,684600476050317336),(1274,33854018585810625662386222),(1275,314470623997072400450039939135),(1276,810742502202318997),(1277,1044961022799282309),(1278,8523218975),(1279,684616969932316696),(1280,1080947481975791640),(1281,34088551882790),(1282,9445881522749001547998),(1283,684594975807307799),(1284,5608382224286366490648),(1285,391843405828882440),(1286,76171182117838041390874820),(1287,623994324093810174514053849224),(1288,454892702644117542),(1289,130299711848496),(1290,563012082606932016),(1291,222105241526313),(1292,828762948898160788),(1293,62129655382057),(1294,9335097462319832735940),(1295,454917442998018089),(1296,137997232881726),(1297,727939572700668332719173083142),(1298,69822679785510),(1299,5132058759699407531524040141357188),(1300,9445818464106941382829),(1301,1148555905367113890),(1302,16711860310),(1303,4685909891719534927897),(1304,16711598134),(1305,30240126844950),(1306,14831853662),(1307,16711483432),(1308,47830836387848),(1309,1126035161940942995),(1310,17047691390),(1311,62870636653085369849487502),(1312,62128917299217),(1313,218254266122244),(1314,1080989268317282413),(1315,22541666271249),(1316,38387896282777701094899756),(1317,10133643284),(1318,563017029805252677),(1319,12080873597),(1320,101167352160420),(1321,571996610207115187458072174742),(1322,121504558489687),(1323,1040433780048076967),(1324,130300517498972),(1325,217707194990636),(1326,1026940575633997924),(1327,9408965512754617892927),(1328,1040441476292984872),(1329,9408965501757622247602),(1330,138000857333908),(1331,508962286787174438),(1332,136901480063109),(1333,7379454324941129851014),(1334,8707655931444088512657),(1335,136901480063140),(1336,1761310),(1337,1153058409375260853),(1338,9335097462319832473764),(1339,69825297104947),(1340,572008833883758630),(1341,609126650398519927660924878935),(1342,22542538678277),(1343,1126004372998119578),(1344,9999425558),(1345,47832447107103),(1346,9445881522749001547966),(1347,9371513496329653895193),(1348,105007051751446),(1349,819702964561322007),(1350,819708464871432246),(1351,136903023714438),(1352,29138735923205),(1353,55617266207346330241761414),(1354,105011884277854),(1355,1134975282328625239),(1356,109957001453591),(1357,572010484829044787),(1358,29139004497928),(1359,463924642386993193),(1360,3691380767),(1361,30240126844959),(1362,563017031214735452),(1363,69827377741855),(1364,9076870067985376272585),(1365,30238247649299),(1366,1144046262788087982),(1367,1044961022799618212),(1368,130299712094256),(1369,1008859098927800343),(1370,59380406312996),(1371,522466313918402277334697787524),(1372,9445818464106941358256),(1373,60480052420678),(1374,495452589698629654),(1375,572024230469492830),(1376,17047216301),(1377,117657945956485),(1378,631419243840446821342454792354),(1379,9408979012556504359090),(1380,60480052568102),(1381,30238650343444),(1382,9076694401758298259591),(1383,13423263807),(1384,38387490413869084560539692),(1385,4685936904520669257750),(1386,70126147164369276082561146),(1387,495452588557656105),(1388,1153061705090981983),(1389,828761849185206425),(1390,140754468946029),(1391,69827377872990),(1392,9076870067985174544455),(1393,101167217918105),(1394,9076843046387410321479),(1395,140754468831457),(1396,1148554809748234424),(1397,1153060609606951141),(1398,9076843046387410083975),(1399,572025879736934494),(1400,9445881518900173889726),(1401,124806919266468),(1402,77077581330140232613699719),(1403,9408911461862038323366),(1404,69827377856604),(1405,8523224525002509566087),(1406,348491517940605776222563223910101816721542),(1407,8449437547608159715461),(1408,9076874545743393079471),(1409,9076626847213997645974),(1410,626473526762809314453939830934),(1411,55617339886213690410459230),(1412,572019282331623472),(1413,77075810226509984157679766),(1414,56631627399206),(1415,69827377684511),(1416,1116971880478548009),(1417,1153060609002799277),(1418,8892375604550803497161),(1419,69827377872958),(1420,633902378211998707192077582498),(1421,138553901416550),(1422,13423050877),(1423,77380661402821421431185430),(1424,8523218991),(1425,6752319063033396625460),(1426,55617340012335922936791142),(1427,342311506509103110),(1428,216195324518277137),(1429,140754468831389),(1430,140754468946077),(1431,120960373129285),(1432,423386199231766547),(1433,101167217918085),(1434,508963389318750249),(1435,563009333827960868),(1436,83019436843090),(1437,62128917282893),(1438,1080994217999302821),(1439,77380587620358628872487093),(1440,31131979875570177766735876),(1441,9445881522749001416894),(1442,131407545245744),(1443,77380587534779237883355304),(1444,91820294275113),(1445,1787959290313760772),(1446,69825498669118),(1447,1837530776884428881),(1448,74357830281905344559374511),(1449,123315119582654135588864081),(1450,572024229798355023),(1451,508967237811044429),(1452,15944596389893),(1453,1085493419445690537),(1454,53332488708127),(1455,572019281996062790),(1456,56631627382820),(1457,4686036006804967399511),(1458,14905536726140107472942),(1459,37480722248671019093557292),(1460,47832917008403),(1461,34088551653395),(1462,69825498669085),(1463,824258249557745812),(1464,69822679752751),(1465,108312969494662),(1466,391851654649405465),(1467,75319768064036),(1468,140754468700347),(1469,4575053767648745979932),(1470,1144034165945630846),(1471,9150400304462475534488),(1472,77077323039681759478480920),(1473,9335169515515287289976),(1474,17047412862),(1475,100617461899412),(1476,563012082607079492),(1477,9408965508355497582782),(1478,66498668616648501276983430),(1479,77380587498728997971075140),(1480,14905473675745324285998),(1481,7449477167),(1482,69827176046639),(1483,69825296998447),(1484,9999425544),(1485,9150400304462475493524),(1486,454889953395154949),(1487,37480832969667857997201457),(1488,47832447107091),(1489,3221610527),(1490,486444287844851717),(1491,4132476041012858945552),(1492,34088551833622),(1493,1918587497101152796676),(1494,131400163344478),(1495,342311506240749574),(1496,9408979023553701462238),(1497,5192923330552536312854939442921634),(1498,9150670547930928717944),(1499,4132570621553037377552),(1500,8412530502476195242009),(1501,9187505470039859232936),(1502,572013782222954537),(1503,19042574141505591390339090),(1504,1134975279509479447),(1505,247725470584791078),(1506,77380587633869974691758242),(1507,486444289656987689),(1508,69825498677279),(1509,56631425687559),(1510,56631627227183),(1511,59380540940324),(1512,56631426293839),(1513,224305472905220),(1514,1513271053555212304),(1515,9408663735840623763606),(1516,178126320082948),(1517,59380540940356),(1518,55531578957860),(1519,13503584176538181550119),(1520,2515249074903823188992562502352900),(1521,9445872497403442266260),(1522,68725987065885),(1523,8412697195593711812805),(1524,139652338819167),(1525,307042983687456031321362907180),(1526,8523595835),(1527,1824027674583752780),(1528,572025879535558743),(1529,722987208006830026910370938884),(1530,1783495277937418316),(1531,56631627014151),(1532,120960709066900),(1533,74357830281905343284166742),(1534,140204713124076),(1535,109958746529833),(1536,2089311044680134223620899460161575),(1537,30829748465705265861550086),(1538,12349513891),(1539,609136625549340423124380074134),(1540,99515802632220),(1541,572010482681241625),(1542,68726725247067),(1543,508966138030718993),(1544,1117015866313211991),(1545,74357498236005667501957255),(1546,1144052860663341242),(1547,4685981960860659916841),(1548,1153061709319905485),(1549,101167217918109),(1550,77078356174455570743861416),(1551,963817602948472855),(1552,3154370577),(1553,56631627333679),(1554,30239925461017),(1555,1067478469435760772),(1556,1468220762757849127),(1557,56628540227631),(1558,463901001544548359),(1559,2089231806845254059076751080964100),(1560,75866884406893704238850142),(1561,98414478770258),(1562,8560118005452541853745),(1563,53331683303455),(1564,26391030702085),(1565,572010484828921881),(1566,122608969900183),(1567,53332488675359),(1568,756658070088245288),(1569,9408884439712303276198),(1570,563012083211083824),(1571,77380661434355418943291554),(1572,122601385640006),(1573,9445872513900143747292),(1574,130298906689604),(1575,62128917282833),(1576,1139548160047939757),(1577,120960977502356),(1578,9445881521099733712991),(1579,8892375604550803300525),(1580,572025879736918108),(1581,1153058409979633848),(1582,53332153073695),(1583,9335174032860353700024),(1584,138003474841748),(1585,97314363261036),(1586,9408924972109151125670),(1587,1148557009912316094),(1588,68725987041367),(1589,68725986951197),(1590,9224480049372071608498),(1591,8117513249521168187526),(1592,29139004497942),(1593,74357719601440902302261449),(1594,9408884439714182586569),(1595,9445881521099398504670),(1596,62129655373895),(1597,463926291520200745),(1598,70126147164355531113824388),(1599,139105000063133),(1600,8560253110688288637014),(1601,1062977070777835684),(1602,279253417023758361),(1603,4161085457),(1604,131398552535110),(1605,69827377741879),(1606,1080994217999245484),(1607,572025879736934455),(1608,9335137996365948010660),(1609,1148550411634647238),(1610,572013781216305193),(1611,572025878663061559),(1612,9408695262138332397718),(1613,1049438230926401684),(1614,139104999415917),(1615,8781695141207319584934),(1616,69822679760918),(1617,572004985123282969),(1618,62129789599785),(1619,14831853648),(1620,77380144848956864486310063),(1621,70126147096801536703266948),(1622,70126220762173494038659208),(1623,9335137994714801275044),(1624,7932955736241568268438),(1625,1148557009375502556),(1626,13503584177088541343783),(1627,9335174032860353724600),(1628,140204713017569),(1629,8523224525002509721750),(1630,9335174032860353716408),(1631,4612091385279905480750),(1632,14647174191377277050886),(1633,1031424932129874068),(1634,1044961022799282325),(1635,69822882502617717389164677),(1636,423386197419933718),(1637,1144046262788145329),(1638,1031427131354554537),(1639,8523251547150365376678),(1640,9408911461862038323398),(1641,9408924972660920205478),(1642,136347495612440),(1643,71335183677961894102401192),(1644,1139547611097506012),(1645,88859848212345678522023942),(1646,1040457421293019305),(1647,981897982155882520),(1648,99516138307731),(1649,423386197889835030),(1650,423386197889835033),(1651,131957436235919),(1652,391858251249369095),(1653,1468229559052197894),(1654,572010484828921878),(1655,217707530518559),(1656,563012082741321764),(1657,68726725247027),(1658,4990047236500344315685013342699654),(1659,69824827088918),(1660,1031445275041407124),(1661,161082346160172),(1662,40878466961410820634091620507504132230),(1663,74357498236005667703169159),(1664,100617462030484),(1665,423386197419933721),(1666,131957302001805),(1667,69825498677335),(1668,12839492372788973019164),(1669,572010484829134927),(1670,17114833121),(1671,139652338819164),(1672,14026547294),(1673,563012082606833700),(1674,1139548160517742749),(1675,279804977871408416812245041188),(1676,69826371084375),(1677,631425591254415637752457429094),(1678,572017629976780822),(1679,3763487110841554223108),(1680,38386900045993434027507756),(1681,124809335308436),(1682,6510329933),(1683,16710811672),(1684,8053768216),(1685,136905304703000),(1686,30829305680793252013326340),(1687,2140029502323630850052),(1688,16322195845417701916852228),(1689,616566985904869154411413684248),(1690,609138438975003848568770707606),(1691,1157565308946219104),(1692,42041724001879494541936253008205717640),(1693,8892402627796626940069),(1694,885524789128048197636),(1695,1475820599486753849348),(1696,17531416839961858464342022),(1697,572017631654699070),(1698,1008926177124515936),(1699,3320765255821304053764),(1700,495452587550883862),(1701,572013781216305199),(1702,8560118009301034123397),(1703,572024230469533775),(1704,100617462030500),(1705,1783478785128718412),(1706,13503521126143398363185),(1707,8449433044008532385925),(1708,631424986976139917556459077794),(1709,990907379897245829),(1710,572025879736934462),(1711,391847256133115929),(1712,572004986935042073),(1713,1153061709319905509),(1714,549493036112322597),(1715,9371909829592087273534),(1716,1107989974287311011),(1717,1148550411634647206),(1718,6778798125),(1719,100617461989529),(1720,3763541157889266212870),(1721,495452588557590569),(1722,9335178463332792926249),(1723,463901001410486280),(1724,309519165997544756920166334510),(1725,463901001746030614),(1726,1130533264413204676),(1727,4685972946511357853718),(1728,1085497268072390852),(1729,98530332310453589293457414),(1730,8264956580677005606966),(1731,1819488887966720044),(1732,9445881521099197178046),(1733,1071984270166507591),(1734,815237854484938782),(1735,4827785482278566801817606686490711),(1736,76170370343991457789018236),(1740,69217054412140212074381445),(1741,1062975421308764293),(1742,423386199232012307)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2737702,get4 s2737702 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2737702 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16d40e085f10aed 0xb6c4d486f29b27 0x2f2c66d4d958cf6 0x4c00c8d909797) (w 0xd341aa87629b23 0x367e37b8d629b2f 0x368640d818d0fb1 0x26da6d1c3550e7d)) (q (w 0xb0412949b78282 0x17041188da58576 0x36a60928c709b4f 0x1ba26d5c1c51aa1) (w 0x36b61e6843b087a 0x2d0c54284410a75 0xae4e2802a9b5f 0x4c00e8019003d))) (q (q (w 0x22d46618910803f 0x6844eb88669b63 0x10541f249d78346 0x3fc08788049b67) (w 0xb8465d40ff8fee 0x186c1608656821f 0x182432046578b52 0x36de16c8cba9b6b)) (q (w 0xdbc6dcc2a30721 0x32ec33f88e09b77 0x9ec0f34dbd8b5e 0x37065d08b691b7f) (w 0x370e3e985af11c1 0x8d26e2c1f3199d 0x370c3df4dc79b4a 0x36c44654dc38732)))) (q (q (q (w 0xf5416f8dc69b63 0x17040f98dbd1976 0x371e306863e87ab 0x21fe0d18cbb10fd) (w 0x312c2da85ed1af9 0x7cc564880e9afb 0x26fc6de4dc983aa 0x33d667a8596937f)) (q (w 0x146442b4dbd8b5a 0x3736094871a9b97 0x26126e7c1bd1389 0x18411a4dd18dea) (w 0x10f412982c107aa 0x257c4708295155a 0xb7c33f83150b5a 0x29d2030c6890636))) (q (q (w 0x187c2c943d58382 0xaec0f682349ba7 0x3756095814e83db 0x15c26ebc7051895) (w 0x94a6ecc5ed0b6a 0xa1c6668af314ea 0x354a143c233046e 0x180c2c94a759486)) (q (w 0x273c1434ccd8dae 0x2e546e34287838a 0x1a1437a89cc939f 0xb6c0de8252939b) (w 0x126a6edc2f305f2 0x377e28a8ddd876a 0x378630481e10b05 0x345a2eec5dd1af1))))) (q (q (q (q (w 0x109431f4d178cc2 0x13c6964d798c86 0xed429384949bc7 0x17bc1d185769bcb) (w 0x37a61518dc69bcf 0x14fa6f5c3b30929 0x149c6ee4ded8c06 0x71c1d485769bbb)) (q (w 0x7cc6de4def8b76 0x37c633885729b7b 0x32ec18a86df12bd 0x2b341ca4df383e6) (w 0x37d62d68df2959b 0x33ba6fbc5a31959 0x1a246de4df99486 0x1c41d983e49b7b))) (q (q (w 0x37f609f831a9bf7 0x37fe09f81410f7d 0x351e1db83b51a8d 0x2bd26f6c3b31bd9) (w 0xd540dc4af58b76 0x33ec0dc4e0185d6 0xa8615083908373 0x361a607c2b7181d)) (q (w 0x14044cc4cfb86d2 0x380e1bc89d89b0f 0x2a42702c9c51b5d 0xedc55e4e0780ee) (w 0xab46a04e098252 0x67c6ec88869c17 0x1b342ea88ae9bb3 0x125c08c8b069c1b)))) (q (q (q (w 0x383e139862c960f 0x1aac37584411685 0x4de09b84969687 0x9d410987530551) (w 0xaa64e8886a84eb 0x29924e8c45f07c9 0x112c5f042918522 0x384630e853e94cb)) (q (w 0x1972709c5f51389 0x182c68b4e158c3a 0xdf436d86d90c1a 0xea40e685729a2f) (w 0x385e31485928753 0x1b2a70cc12510ad 0x198455f4e1b8bfe 0x4c00c87be9c3b))) (q (q (w 0x4ac5454e1f803a 0x38461de8e109c43 0x385a32bc5f50cad 0x295e345825314ae) (w 0x385250ec3a31439 0x18745be4e1588ba 0x17d41294b7d8c36 0x1abc5a886cd1c2f)) (q (w 0x23ea711c6c90cee 0x34d2712c5a50b4e 0x18746394d358d26 0x389e3118c4698e7) (w 0x15c2322c645188d 0x1b2a66bccd704ca 0x37b2714c6ad09f2 0x17d43224ded83aa)))))) (q (q (q (q (q (w 0x1abc5a882528c8b 0xce450b4e2b8cee 0x2fc14582c69c5b 0x1c6c6cb428b818e) (w 0x38c628c88549c5f 0x54a719c40716cd 0x47c38d4e3580ea 0x2e065a18b809c6f)) (q (w 0x56a71cc69d0d91 0xa8c6cb4e3b831a 0x38fe31487ba9c7b 0x33061ba8cc119dd) (w 0x181c10c4e4186e2 0xd540278cc08433 0xacc1c88a670426 0xba41154cc1835e))) (q (q (w 0x2aa63488aa88457 0x26da6abc2d91aad 0xc846db49b7864e 0x379e2d98de69b6f) (w 0x21a708c5a71c21 0x1be42974087864e 0x37660d28dd88a5f 0x31ca5a8c69316a1)) (q (w 0x96c5f54c738b4e 0x148e238852297d7 0x301a6acc68f1ab1 0xca46fa4c078d22) (w 0x376e6028dda9beb 0x3652322c64b0c89 0x78413b4d958cea 0x34e61618d3884ef)))) (q (q (q (w 0x3702618c67b1861 0x108c05d4dc1800e 0x2ece2d48bb28177 0x17fa115cc390455) (w 0xec41ee83db03da 0x301416d8253082e 0x31bc006826d03a2 0x1b2c340848b0ada)) (q (w 0xbe428382f30cf6 0x207431241ed8226 0x18960d18d948adb 0x32f2230c4611a71) (w 0x16f465b481d8d0e 0x31be71986408b7b 0x1b2436686af1c2d 0x34e61df83e4997b))) (q (q (w 0xc7a6cac52b1c05 0x1b2a701c66f0cf6 0x16cc4c54e178cee 0x182c3028d1e9317) (w 0x390e131863e9c67 0x29424edc9db0c29 0x7f430c4e45837a 0x54c03883e49c8f)) (q (w 0x7400c88469c93 0x1a1450286210026 0x392e28685190dea 0x2f8c357826d1101) (w 0x140436488850d9a 0x5fc1488d149103 0x2204382850110ba 0x217612881528523))))) (q (q (q (q (w 0x1d92440c9cb11fd 0x662442c2ad0546 0x1b6a5f1c755138a 0x145c4f88a791bda) (w 0x19c433f831894f3 0x66432b89c49a2b 0x69411d41998dee 0xd9c36d41998332)) (q (w 0x14fc33f8603063e 0x125c1d981190b2e 0x8ee28b869313e2 0x2bda32bcb7904a5) (w 0x6840d288910c36 0x74009839895ef 0x19dc3644b798032 0x19fc16f8a569c9b))) (q (q (w 0x7cc4e28ccf1c9f 0x394e3c583ba9ca3 0x2e9a72acceb0a91 0x12fc42b4e578842) (w 0x215a72cc97f11ee 0x141c7114e5b91ee 0xd5c4144e5d8d26 0x27da72ec8b11cba)) (q (w 0x27de4a986d50f32 0x397672e870111f5 0x397e47d84bb11e1 0x3972730c4fd0551) (w 0x39644378e591c4a 0x2354198881c9c4b 0x141c1544e259c4a 0x22fc1ab88371cb3)))) (q (q (q (w 0x397625f88a7124a 0xbaa731c8f710b5 0x14c1c84e6585a2 0xd54734ca171ccf) (w 0x1d42084e6b869a 0x6bc73281551cd6 0x1c6c1aa80528823 0x1e403a8e650722)) (q (w 0x39b608f814e9cd7 0x39ac0d4871b1ccd 0x39b4159807500f2 0x39be1aa8e668353) (w 0x248c0d4c1a902a9 0x53a738ce630822 0x23dc4204e738252 0x33ac26784949ceb))) (q (q (w 0x39ba73bc78b0f1e 0x4a424b4e6f9c7a 0x39e63c78e77099e 0x39c637a8e711ce9) (w 0x1aac4a685d510d5 0x39c445389250e16 0xde4421494d8a82 0x230c45e82b30722)) (q (w 0x39ee2258e789ce3 0x22fc44986f51ce1 0x25367128e5d129a 0x20a2208c41111e5) (w 0xd5c72ec6c90a0e 0x39f628c884e9ce3 0x23ea73fc6ab1ce1 0x104447f8e7f0dea))))))) (q (q (q (q (q (q (w 0x10464a688b11132 0x253649e84c5122d 0x2474740c71b1cdd 0x131474089449d07) (w 0x55403a80791d06 0x2442741c1af1cca 0x2462262c925098a 0x1be47304e858972)) (q (w 0x131474184bf1232 0x12ec48844c5929a 0x131472f494d924a 0x229c25d889c898b) (w 0x22fc25d88b49cbf 0x38942088e5f098a 0x7a602781e88823 0x1d6c3a88a670426))) (q (q (w 0xd341aa839106ee 0x7a2262c2b3035e 0x206272fc75b0ea2 0x1fdc28384c51ba2) (w 0x397c10944c586ae 0x204c2bc84c49cbf 0x205440087ff101a 0x3362208ce250822)) (q (w 0x39c2242c5ed090a 0x6a447f86ab0dea 0x104425f848511f2 0x1c8423b88da898b) (w 0x1aac71f8c7504a6 0x17b449e81a9128a 0xe944f7856f04da 0x22242ab85a1143a)))) (q (q (q (w 0x104426288d511f6 0x104451b88a68823 0x31743fc441192ea 0x1046208897c898b) (w 0x1a4c5be8a0510b5 0x143427a85031c62 0x25d62718d070a8e 0x388c63985f307fd)) (q (w 0x1b3472686930b4e 0x30c24bec6c90d5a 0x25f44a04b7d8a2e 0x1b243558b7d11fe) (w 0x23dc0a7811912ea 0x30c647b884292eb 0x18fc2a382830b9d 0x114422585d509c6))) (q (q (w 0x19ec4d086c70d92 0x4643f1831904aa 0xe440a783670676 0x25d634989750566) (w 0xddc283898511b1 0x285c6cb88250722 0x47c38d834d06ae 0x228c0aa814f00f2)) (q (w 0xcdc73a8975115a 0x27c24bac4110d2e 0xd3450b4e2588e2 0x22f443589229c63) (w 0x1b2c55888549cc3 0xc6442d867b0dee 0xe441b380530506 0x365c40d829d0a0e))))) (q (q (q (q (w 0x210c1aa871b06ae 0x53c03c8119023e 0x23dc4ba88a302aa 0x104434b83370d26) (w 0x15224bac8f71082 0x25d44224e759a16 0x10ac68f497591ee 0x3a1e2fa86ca9d07)) (q (w 0x1b6c14e84250f4d 0x1f8c1b38391169a 0x138c364870b1d0e 0x2df42a385491a4a) (w 0x150434b88190a2e 0x28d44c247a786aa 0x3a1e3558c770a1a 0x3a261ab8b2d0fed))) (q (q (w 0x21ac4064e8b8d56 0x31fc3f185d50bf2 0xd5c1c887f706ce 0x3a2c37b88130566) (w 0x1e9e3ff87a70d56 0x11c44a9842b0ef1 0x349424b849b131e 0x1cfa3bcc51717da)) (q (w 0x180c14187af08e2 0x114422585d50c7e 0x1fdc1b389a118fe 0xacc1ab8391069a) (w 0x1aac74586f71026 0x1a4c3ff87791032 0xcdc1aa87a70232 0x94a3d3c6971002)))) (q (q (q (w 0x18d44b647af83ee 0xa0c38c47e38baa 0x25d43d388029d17 0xd5c41647a78822) (w 0x3a3627e89758a0e 0x17d42fc82b31cc1 0xc6c1b38a530722 0x19e433d85d50632)) (q (w 0x1a4c72686c90d9a 0x1c1437b891c9cc3 0x216c4cc884c9d1f 0xd347344e8d9d1a) (w 0x3a34734c3550e36 0x4a408f812500f2 0x38f41c84e8d82aa 0x2102748c0531c7b))) (q (q (w 0x210c09287a71d1a 0x347a746c14f024a 0x12e44144e938852 0x3a5e25c88489d2b) (w 0x27ba74cc4b9118d 0x31274dc5570b42 0xeac2ba4e9d886e 0x4944214e9f8bee)) (q (w 0x3a8e09288409d43 0x3a963828a011031 0x1a5c19b8e610ffd 0x1ffc08c89991d4a) (w 0x1e9c40584fd1006 0x1fe2208c4111d1a 0x3a9634e8e618692 0x2064753ccf70ff1)))))) (q (q (q (q (q (w 0x202c27e84111332 0x151a208ce8d0f4e 0x16b443a47a79b96 0x182754c7a71d1b) (w 0x15e41948df510fe 0x3aa442b887f83e6 0x138c2468119024a 0xca442b4df5829e)) (q (w 0x19ec08c81251976 0x2382754c6c9029e 0x36f62d68dbd00d6 0x8bc6a6826d03a5) (w 0x1234525887e9d57 0x82e11f820a9d5b 0x37d47548ead1cb5 0x13d45c14df58822))) (q (q (w 0x332e66582309707 0xca44e58a4b00c1 0x37d448c88770b5a 0x18620881f3091a) (w 0x184545ca8b029d 0x1c0e3818e8c80c3 0x33f60f9869319f9 0x2352381c7031cb5)) (q (w 0x104403087030976 0x1e641bb8da280c3 0x3494331847112a6 0x1c0e28b823b17da) (w 0x368e27a8503003d 0x25f47088df58a0e 0x20b4683883a9d53 0x33f2756c4e30a0e)))) (q (q (q (w 0x33f67118e4d002e 0x12341ab8ea91d5a 0x3abe0cc81f30d26 0x22d44618a551c45) (w 0x664757869310c6 0xa545258e0294ab 0x39342c988e1155a 0x7cc3498ead0d92)) (q (w 0x3abe25186c89c47 0xd5c7118eb18d56 0x295652a8c3111ee 0x23dc0f9870310b5) (w 0x1c0e37b88f7109a 0x8ec331847113ed 0x22d446185171a4a 0x15e431986f70e06))) (q (q (w 0x31fc6d1470383e6 0x69c11882690d96 0x257c1758a570c4e 0xb2c0d1867f05be) (w 0x8c24fbc6ab03e6 0x31fc6d1c26d04d2 0xc7c40d883f138a 0x1aac0f9869313ee)) (q (w 0x53c0aa811900e2 0x27ea4fbc8f706ae 0x30c2711c557038e 0x1a5c381870b13ee) (w 0x186208806114aa 0x180c29f895f14f5 0x198c4a986d506ce 0x8ee34985170476))))) (q (q (q (q (w 0x1a4c27e8ea919f9 0x238414a8aad03e6 0x1b247268e030b26 0x1c0e27e81f30d26) (w 0x23840d3843d1995 0xb2c33f895f05d6 0x13bc20949f783e6 0xa401186390c6e)) (q (w 0x1c6c36b8d210a42 0xa8c3328a770f56 0x215442d82eb1d22 0xe4414d8231034e) (w 0x1c144fb831f06ce 0x1c41aa834d0e06 0x55408c811f0252 0x150435c848d029e))) (q (q (w 0x1a4c0f9835711ee 0xe641ca88e08047 0x13f44cc80228827 0x8e03084111862) (w 0x3732030c8f71091 0x18de436814f023e 0xd3c1ad824d0721 0x53c08c831f06ce)) (q (w 0xd3c1ad8762849b 0x10442d780608c73 0xa42b140238046 0x39bc2258e768e07) (w 0x8c54547ab8a2e 0x27de25c88068047 0x16bc4034a558046 0x342253dc1f30476)))) (q (q (q (w 0x11c43b083570f4a 0x151c692844b1517 0x1fe428c8c5d092e 0x29ec40c81991026) (w 0x332e40588030d72 0x39dc6cb83751b71 0x31742a38d250896 0x204c3fc81350a32)) (q (w 0x332c53d88190332 0x10442bc8a551016 0x8e01188011006 0xd9c2cd867f199d) (w 0x263c4a983b30c06 0x66634984970936 0x2b8424a44118a56 0x295636d89530c06))) (q (q (w 0x34743018d8b16e9 0x8a609582290256 0xf9a53dc4731a59 0x9ec128825d0676) (w 0x26746af83031416 0x263a570c12b059a 0x332e5178cc91bda 0xb344ce817515c1)) (q (w 0x15e45058c310256 0xe0453d41758046 0x4ac6728cc9092e 0x145c0958cca94f7) (w 0x33f61b88d5e9997 0x1fe26c5c4bf11e1 0x8c6dcc2cd11ba 0x1fe2011c1751002)))))))) (q (q (q (q (q (q (q (w 0x254c53c417591ca 0x16424d4a798a2e 0x6840f78cbc9b9b 0x19dc34e8ccc9bdb) (w 0x19e40054ccd8cde 0x1a745d68d8e9c07 0x1a7454a86770cf6 0x2eb62378496952b)) (q (w 0x1a474b4e918916 0x3aa6034884c9d2f 0xba41094eb39d2e 0x3ade08c81989d6b) (w 0xffc00c801d0725 0x212275cc3af0756 0xe5c2454ebb80d2 0x640098be7003a))) (q (q (w 0x7dc65e4be787fe 0x349473d8e6e9d7b 0x3afe68385491cf7 0x2cb2760c517106a) (w 0x3b0e28b81f3152a 0x3b047618ebf11a5 0x8ea760c5170af2 0xaec7554ec383e6)) (q (w 0x1b3465e8ded0bda 0x219c41283330a0e 0x3b042d48ec30b52 0xcce759802301e2) (w 0x152442a85171cf5 0x145c2bc80691a0e 0x39ee28b8ebe9bdb 0x1322755c06910ad)))) (q (q (q (w 0x12344128ead12fa 0x3af24bec5410d9e 0x2a543644ead8342 0x3af628b8a959d5a) (w 0x23343f081af1651 0x19742f6829b057a 0x112426485a70caa 0x225465e85490c3e)) (q (w 0x25f42838ebd10ce 0x37b428b8541091a 0x3acc01180f10666 0x1f862d48ec28667) (w 0x3b407981291d01 0x1b3c74b870a92fb 0x27f442b4b298666 0x1c147544ded8566))) (q (q (w 0x347a199c3331652 0x263c2158b2980a2 0x3b4079814d0936 0x38946844e818a2e) (w 0xff43c687ad19d6 0x33ae74081530252 0x341a712c5411821 0x15e435c854919d6)) (q (w 0xccc28b80f301e2 0x30fc40d43338046 0x1d47414ceb89c6 0x3a060a9849b131e) (w 0x210a71ac1291c69 0xcce1998e8380d2 0x215a54ac5071529 0xdcc53c4e9799ee))))) (q (q (q (q (w 0x29e425c88b494f3 0x224a53cc8b10b5e 0xdcc45e8a7913ce 0x3ace2d4822894f3) (w 0x29e411485a71161 0xcce1998ca306e6 0x332453d8059145d 0x29ea53cc5170256)) (q (w 0x29ee0958cc91b9a 0x373625d8cf71099 0x180c29f84bf14c1 0x145c24d898f0766) (w 0x29862d682031b9a 0x21fe2d6887f10e9 0x298408c8125108a 0x2a3a530c333091a))) (q (q (w 0x348c21a83b1001a 0x374c2f985ed0b16 0x2b9424c458b8576 0x8a547c46f0cfa) (w 0x12ec48b8dcd12fa 0xe6c626497d8666 0x38ac2a98d230d8a 0x32f44a6824116a2)) (q (w 0x20b443b84850a0e 0x1c042d284bb0662 0x1a5c074897d103a 0x8c07883330d0e) (w 0x3cc740448594c2 0x12fc44c851701da 0x12fc54c86c58af2 0x121453083330046)))) (q (q (q (w 0x25364ef884c890b 0x3cc2bc820314f1 0x298409586c494c3 0x1214011833312fa) (w 0x2ecc0f7858a8d8b 0x12fc2d286870d9a 0x1c042838cbd0c3e 0x207441688770662)) (q (w 0x1b142d28ccb0976 0x8c078833301d2 0x399a242c48505f6 0x1b16159858b86b6) (w 0xcce24289730665 0x23fa242ce951059 0x361c199881d8972 0x29861418ab092fb))) (q (q (w 0x3c4242897d1099 0x1aac5964a798046 0x34fc6108d9695cb 0x59400e4b2d8e36) (w 0xe8429f8dc30c4e 0x143424583cf074e 0x14424c849b08de 0x7cc2d78b2d0092)) (q (w 0x1aac28385790406 0x290c1aa8cee9767 0x227415980750722 0x3cc0a98a791766) (w 0x247447888cb01da 0x3c4199848512fa 0x25f4559802301d2 0x121601180f1090a)))))) (q (q (q (q (q (w 0x12e44becacf1abd 0x30944264a7985f6 0x9447174ab3859a 0x121453c8ab29767) (w 0x245c25c88f8890b 0x7a242c48514f3 0x31dc29785f30a62 0x20b4355868b1972)) (q (w 0x247200fce8f1076 0x12e45f34ab395ca 0x14bc65985f30a62 0x1aac3458cb918ee) (w 0x7c2838ab3103a 0x3a3c01180f101d2 0x333a00fc333090a 0x1b24106867b03aa))) (q (q (w 0xacc1c882e906ce 0x1c2c4a083371156 0x14459644858a82 0x2ace51c89570a63) (w 0x3cc242820310b6 0x3c441d850701da 0x121600f83330046 0x357c0a9836f1765)) (q (w 0x3cc24288d90256 0x1216199802301da 0x38ba5d9c44b1a3d 0x84c106807504f6) (w 0x2084159839105d2 0x3c441a80ed01e6 0x80c559881a97cf 0x3c407680f317ce)))) (q (q (q (w 0xba449d8d9697cf 0xacc03a83910e36 0x126428a8b289277 0x2acc4244b29892e) (w 0x31fc6d185fe9567 0x1aac2458cf90742 0x2a3c610c5af0a0e 0x54c0388ab30b5e)) (q (w 0x2eca547c2030d16 0xf746104ab380a2 0x164a5d9c5070916 0x1a0433e8c990dbe) (w 0x49442485af1766 0x2b940f9868b0232 0x255a547c1f3151e 0x2102559cc5d1566))) (q (q (w 0x3cc0a98ab31276 0xacc75a493b81da 0x24ec092814d1082 0x24ee6928e56829b) (w 0x31742918957148e 0x229442a81250a32 0x3a42bc8a8f029a 0x7c5f380ed01e6)) (q (w 0x34fa0a6c4850046 0x2682547c89504a2 0xacc03a871f169e 0x248a547c879151e) (w 0x33e454788a5143e 0x11c4245839b0992 0x54c594846f0cce 0x287e2838541091a))))) (q (q (q (q (w 0x2112547c3a10915 0x75418188d31566 0x2ca4335846f1766 0x287c710857902a6) (w 0x15e40a68e211c4a 0x1aac07680f301d2 0x1214011801f17ce 0x1b7c5618c98829b)) (q (w 0x23842c983c3072a 0x2ecc340867d08f2 0x2b9434581f30b5e 0x287e15a87f0890b) (w 0x215a559cab31471 0x1445324b29984a 0x30fc0a985491a4a 0x49428c89570a46))) (q (q (w 0x1442108be094cb 0x30fc0a985491a4a 0x216c09289570a46 0x30fa5d9c48d17d2) (w 0x33ac3644be789c6 0x2ecc35586f715ca 0x3cc07883330d72 0x7e0a6801f0046)) (q (w 0xccc35c8bb31239 0x8c00f84bb01e6 0xfbc1f9853a829b 0x1bd425f8e5c8a77) (w 0x8c078814d0d56 0x3434461401f803e 0x29920a6c01f0666 0x1ae444982b31872)))) (q (q (q (w 0xdc46724ae5917a 0x3ac0778ab29843 0x308445684851046 0x15e424688b115ca) (w 0x230c431802301d2 0x53445a85190666 0x1d0400f88bd1086 0x2f9c199801f1186)) (q (w 0x7c421814d116a 0xcce2388496829b 0x33743ff48238a42 0x9468b8275101a) (w 0x12541d980f5005e 0x198c35280cb026a 0xd241ab837919ee 0x200c295837d0af2))) (q (q (w 0x204c011880111ca 0x1a74744402f829a 0xbc38288010692 0x53440c880b0ff2) (w 0x6bc74d880c84eb 0x11cc6ce452b834e 0x1fe4017881891cb 0x2d345db402f829a)) (q (w 0x31746928c870db6 0x1f843ff87f906f2 0x2ace3198517029a 0xbc55981751005) (w 0x534400881904ea 0x5d64ef87f8805f 0x25fa13acead0475 0x34340174ab38d2e))))))) (q (q (q (q (q (q (w 0x1216246848495cb 0x3a424283570fed 0xeea242c8070ffa 0x1e1424b84990a2a) (w 0x34f439184730196 0x834109804f00fa 0x1c8e43c82b31872 0x201c24287ff0a56)) (q (w 0x1aac01185791026 0xbc572880b1002 0x1bdc7434023829a 0x2b94405802f0046) (w 0x36e44014023829a 0x8e0a688010046 0xbe193813f021d 0x43e15989fd1099))) (q (q (w 0xa22242c4bd1169 0x12f401142899582 0x2b961ab88208a57 0x8a597c0e9165d) (w 0x1d943ca4bb79312 0x2f9e4ab88568f2b 0xf2211fc23f0f21 0x2bdc2cd85a70876)) (q (w 0x1e4600b81a1034a 0x2a597cb2f115d 0xd2a005c46f0cce 0x173442b4c2182ce) (w 0x1a0a626c8d5184b 0x6941ff8ceb88ee 0x357c3e84d3d8346 0x6466f8367138a)))) (q (q (q (w 0x13d46d7801d0026 0x34f45fe86c90bea 0x1a143558541091a 0x20926cec4c31832) (w 0x13d43644da386ae 0x86a6d7c6ab1b5e 0x1ab475c4add95ba 0x2122625cc4b1afa)) (q (w 0x36e625f8d7d8b9a 0x358c6dc8c1d118d 0x2a246334dc3897e 0x2cf43634a8983ba) (w 0x244a59ec2f90cf6 0x22d444e89110436 0x122c1cd88ae98cf 0x1b34457c6790baa))) (q (q (w 0xaa40748dcd8d92 0x2b9c45786c89ba7 0x22be27e82a901d2 0x38962ba89f90915) (w 0x21dc34789c51b5d 0x397627e86c89caf 0x23fa733c4bd1031 0x3a1e27e84b91966)) (q (w 0x28141b3850d19c9 0x202c19a874f150a 0x188462388cb130e 0x1d543a084f51a8a) (w 0x195a3a7c8771832 0x1aac72e46579c4e 0x14bc69e8656940b 0x1aac27e8b130d1e))))) (q (q (q (q (w 0x3a4731452f9832 0x2076502881c8caf 0x232a39ec73d1cad 0x1cf40788a059baa) (w 0x18e2542c48d116a 0x10dc63b4ce584e6 0x87c5e7865d1226 0x175417b81a7044e)) (q (w 0x376c5e2899305b6 0x54c12887fb19ca 0x4ac355814f01d2 0x21dc3aa8c471196) (w 0x140c6a242278c42 0x32a4129443789ea 0x19dc35783d51b4a 0x1c6a1eac5b50bda))) (q (q (w 0x2f1607680f304a2 0x23da654cd0d11fd 0x2f143b14da581d2 0x53c0a9836f06d2) (w 0x2f160958d5f06aa 0x312a713c4b91951 0x7743af43d587aa 0x395e09581529897)) (q (w 0x39763f7883d0425 0x22d2731c3ff072d 0x17544c9474f8e9e 0x23cc44c81af179e) (w 0x1b2428388309d13 0xd5c7574e9586ae 0x3ab616688dd0d56 0x368a74ac6ab1d29)))) (q (q (q (w 0x1b242fa8507188e 0x186c3c886ab1326 0x123474a868b18ee 0x3a2475686ab0d9e) (w 0x368e2e6884e8f23 0x10c628c84310a8d 0x1a5c3a788490d56 0x218444c47918f22)) (q (w 0x3a265db891290c3 0x373207acba501e9 0x3a41ab883b0a0e 0x1e526e6c8ab0fb6) (w 0x1b6c4f8842b04fe 0xdcc5128bed12a6 0x21841aa8dcd0a2e 0x2d345e8830690c3))) (q (q (w 0x21241bc8c5d13fa 0x155444c81af179e 0x2b92183c6b911fe 0x228444a8517152a) (w 0x2e5c5f580f49b9b 0x27f415481351a4a 0x141c0348cf7025e 0x2fb435c883110a2)) (q (w 0x206a07ac3570a2e 0x39c254ac845152a 0x3d454a83490d3a 0x37341ab85170c66) (w 0x18cc430830711fe 0x3d647988f10f22 0xe42183c4eb0a95 0x1cec31c4861853a)))))) (q (q (q (q (q (w 0x1e3c50b858a8e77 0x1524685858b96da 0x2fb44148d25152b 0x22c447f856d0a2e) (w 0x3d607a87911132 0x1a4405810d16dd 0x232c3c8c84d05b2 0x3d607a88f096df)) (q (w 0xfb45d380770e3d 0x5547368e7317d7 0x15246928b6d01e2 0x138c7064cf78a2e) (w 0x32c6928547175e 0x3a4005849712ba 0x6bc2a384e30552 0x200408987f68017))) (q (q (w 0x1aac21888409b9b 0x2fa2706c8ab0863 0x2c24685191d62 0x216a738ce0d06ae) (w 0x97c4284e738e82 0x138c2a3850d18ee 0x173442d86ab1ce6 0x2f4212fc5cd1082)) (q (w 0x1d547024c778aaa 0x30fc422883f0d1e 0x12344c284e309ea 0x23dc0778bb29c0b) (w 0x15b441d84c11032 0x1ae4702885b1186 0x97e73880f504be 0x2e9c64388110c71)))) (q (q (q (w 0x276c1dd4bb38f1e 0x27c42bf827f0856 0x254c36d8a7705fe 0x145c67683730272) (w 0xd242838e388273 0x145c005884115ca 0x9d62d382748857 0x276e685835b0e7d)) (q (w 0x34942718cbd04e6 0x20845b685490a8e 0x2fb442f88930ada 0x1e41534ae58a2e) (w 0x38165df82d719db 0xb5c0d58703054d 0x155433680d5177e 0x15b445682751172))) (q (q (w 0xd241bb80571036 0x1a945a689f1092e 0x342c2c587a908e2 0x15242a38d2509c6) (w 0x2b9428b8bed0d72 0x9d631981390856 0x97a153c4c10fed 0x233212fc0f504ea)) (q (w 0x188c13acc471b46 0xb5e3aa887b197a 0x13d452e862104e9 0x21ec60c875505ae) (w 0xd24427427584be 0xd5c3d486a505af 0x151c2a48d251a16 0x276a215c5170d72))))) (q (q (q (q (w 0x2fb42a48d2516da 0x32f413989db8a2e 0x22dc2b6882f10f6 0x24a428b8a350856) (w 0x232a12fc25f04ea 0x12343a78ead0e7a 0x351213ac25f0d2e 0x1b2470a8ab90d5a)) (q (w 0x244c14d85a70c3e 0x10ae1b982c90722 0x12263fd8e6d0911 0x77c30fc1291d01) (w 0x18e424480070002 0x124c1038b0c8e7b 0x17540a78155179e 0x77c31c86cd0ff6))) (q (q (w 0xe9c6ad474f8e7a 0x32f42158b6e9573 0x21dc07a8dd3116a 0x9d448e8911113a) (w 0x169c70a442b84be 0xb241c889130536 0xddc4304ae586e6 0x22d45728b6e9b47)) (q (w 0x141c21b882d06ae 0x247444e80f50856 0x216a07ac25f04ea 0x138c61f85ed1326) (w 0x269c2718d07134e 0x358c07a425f81ea 0xaf615e825284eb 0x10ae34e83491099)))) (q (q (q (w 0x97c13a891d15d6 0x7a410640f581ea 0x2cbc154425f8426 0x269e26088f884eb) (w 0x2b9626081071051 0x20d2575cd190f1d 0x15c4f84b2f8ada 0x14c39f8e7708e2)) (q (w 0x7dc12982550ef2 0x180c45088951b1e 0x1b5455f899706ce 0x19ec34e86af0db2) (w 0x342c3648e4d1bd2 0x152469284e30fc6 0x1de65f6885f0a8e 0x229421888ab12f6))) (q (q (w 0x30fc42a4431891a 0x250435586c909c6 0x139c3c7863890bf 0x2c461856d1076) (w 0x1aac31f89290506 0x112c36686c90baa 0x151c2a48d2509c6 0x20ea005c2b30722)) (q (w 0x1e3c46186390ada 0x24a4228828304ea 0x19e43558a1b0c7e 0xacc36686c90baa) (w 0x17544c98be89ac7 0x123439f82830c7e 0x145428784510566 0x3856141863e9b1f))))))))) (q (q (q (q (q (q (q (q (w 0x363a71ccb670e7e 0x1bba6c7c33b06b6 0x363c41d8993168a 0x358c27185070a96) (w 0x2c28685150a1e 0x217c159839106ce 0x2cbc45e400b8862 0x9d649182750b16)) (q (w 0x34943628b6d0f1d 0x2dec3ab8a228b17 0x125c02b87ab1cee 0x1ea4362c47113e2) (w 0xe3c13a8abf0b16 0x19e434e86d9132e 0x342c36686c90baa 0x151c2a48d2509c6))) (q (q (w 0x2fb421886b91b46 0x2e07a800b0a2e 0x3a426088f71031 0xe9436486790916) (w 0x14642a388ff09c6 0x198c583427590b6 0x3bc5324431957e 0x130444c40ef91ee)) (q (w 0x3be07788408f57 0x181458485c90c81 0x1a741a488549447 0x145c2a384e30d92) (w 0x151a42fc0f510be 0x1754271863f15b2 0x299635589930d92 0x9d256cc2830415)))) (q (q (q (w 0xacc1c8836714ca 0x2e42f800b1c1a 0x1b1213ac5170ef1 0x1f8c2c587a91612) (w 0x15241b984e30896 0x368c1c885471a4a 0x145c5f682b30d72 0x2e42f800b04ea)) (q (w 0x1904203836116cd 0x9d63028b091a32 0x247435589750d91 0x43419a43618016) (w 0x19d43478b3f05ee 0xacc1c883671686 0x227434b85ff04da 0x264c20d80f5122e))) (q (q (w 0x22d435586c9086e 0x9c0dd46758016 0x35dc52d820d0e92 0x3622362c60903ba) (w 0xd3c36289131372 0x180c62388cb06b6 0xacc35588770c7e 0xd8433a855b0bf2)) (q (w 0x175407a8917113a 0x1b24283882d1326 0xd86005891d0d56 0x374a33ac00b176d) (w 0x22741ab882d0a0e 0x100c5c746c58016 0x265c19a8d21021a 0x1de6364869d05f6))))) (q (q (q (q (w 0x202c1c886d30e79 0x18fc3bc88cb0646 0xd6c1a78de91436 0x1a5c3668b470baa) (w 0x227448b82b306c2 0x22d42b6882d01ea 0x1de600589110d8a 0x1f8e44e89e9122d)) (q (w 0x1b4c191873d1015 0x18fc136839114a2 0xacc2ea85ff1bd2 0x1b1a39ec911122e) (w 0x232c39e842b8856 0x20b43bc85030fc6 0x244436288b50ada 0x2c44e80f506c2))) (q (q (w 0x17545848e888d8b 0x227448b82b306c2 0x1b1e07a800b05ca 0x107c33a82751225) (w 0xb9436386cd086e 0x245c15983610d72 0x156c005889d01ea 0x4346c242758d8a)) (q (w 0x1c000861e8ceb 0x2c2431c86d30912 0x202c1c88da30c7e 0xacc2ea89e90cea) (w 0x19d6754880a8c3f 0x9d445a861f0855 0x227407a891706c2 0x1b1c45a40f58016)))) (q (q (q (w 0x20b4283856d0d9a 0x263a005c00b01ea 0x18145af8b070922 0x9d62e6884081eb) (w 0x276c1bb8b970721 0x1bdc455897b06c3 0x2984365442b891a 0x1b161c8861f8c72)) (q (w 0x1b143c784511341 0x1cf622883068d8f 0x1ffc21580ef1149 0x150400586b90f56) (w 0x1a941a4884081df 0x151c2a48d0b0f52 0x25ec45586b91a4a 0x12342a0800b0dee))) (q (q (w 0x381c5ea477981de 0xddc6cb87a10e36 0x11c424b811f169a 0x1ea429188408f43) (w 0x34942a385490896 0x31043f1c8a50d72 0x3bc3bc87ab0ffe 0x13c63b584f081df)) (q (w 0x2040ad476b97ba 0x56e0fb8c428103 0xff2137c50704dd 0x1d45f0477980f2) (w 0x1eae1fe814f02a6 0x2a4242fc07916b1 0xed44b8497580f2 0x13c42a3497b8c0e)))))) (q (q (q (q (q (w 0x276e26088fe9327 0x3494532cbed1529 0x2c1e37b89da952b 0x3bc54a85410016) (w 0x298439f4b2f934e 0xd3c1c886ab0d96 0xacc225870b06b6 0x138c2738b2f0c66)) (q (w 0x1a5c69285470a92 0x298607785410016 0x2984597c6b91325 0xe3c3d88e76967f) (w 0x15242a383771b2e 0x363415388288f63 0xd244cb87b11086 0x2c1c3528b4d1a32))) (q (q (w 0x11c424a849700ae 0x3bc2a0800b167e 0xa9e6928a610296 0x2c37b8e7513b5) (w 0x20a2153c2a70a82 0x266c20e89978982 0x21ac2bf8722883b 0xacc31f8a67035e)) (q (w 0x265e13789968e47 0x6ac5e78e7716c9 0x18fc141872316f6 0x125c36580570baa) (w 0xe44238833b092a 0xacc35c84e30f52 0x1754074886a8e47 0x1aac20e86cb132e)))) (q (q (q (w 0x1c8c61f8da10946 0x1b3c0a589a708ae 0x1a5c38585490d56 0x298415385410016) (w 0x269a20ecd2501de 0xa9c20e85490896 0x123437b8be8854f 0xa9c2a0800b083b)) (q (w 0x1aac6ba88548947 0x1c0b180f694c3 0x8440d8807d013e 0xd3c31c827b041a) (w 0x1cac39c872f06b6 0x2d3c1c8878f0e8a 0x2154159845708a2 0x128c3858a610a86))) (q (q (w 0x1504005869706ae 0x143c28a814b01de 0x152a003c2a70a32 0x143c28a86b909e2) (w 0x286a04fc2a7000e 0x27c42a80f78bb2 0x3bc153841d0a32 0x365a04fc5410016)) (q (w 0x265a0b1ca6704f6 0xe446d081631336 0x1e3c42a82b308ae 0x1aac28c850f0a2a) (w 0x3bc003841d0e16 0x27c2a0800b0d2e 0x114442a4007854e 0x146420e809f000e))))) (q (q (q (q (w 0x1e2a0800b054e 0x17a204fc7ab07d9 0xff43c187bd17b2 0xa9e21084950936) (w 0x2064273885f013e 0x2a5469285470a92 0x152c523845a883b 0xfb404f879b07fa)) (q (w 0x2fa420e409f8ec2 0x123435c86330dee 0x1c07785410016 0x217c153809e883b) (w 0x187a153cd251026 0xacc22583910f1e 0x152427184e7054e 0xa9e35c8d250a8e))) (q (q (w 0x128e409885f013d 0xff438f84730931 0x22ec3fc80750bd3 0x8341088ac90362) (w 0x1cfc3c4827b0506 0x143c28a8d5307da 0xd3c1ad83910a32 0x145435c84a30566)) (q (w 0x128e35582a70a1e 0x1464251873d10a9 0x107438586ab054e 0x3bc2a0800b0d2e) (w 0x107659782a7800e 0x2c37b8e611031 0x151c26880070a82 0x39e45c844a3883a)))) (q (q (q (w 0x1ec4702866d0aaa 0x2fb45a68d191b46 0x148c095811f10b6 0x15c2a384d10946) (w 0x15242388495092e 0x150400586f7083a 0x206220ec0ef0c66 0x15246858421150e)) (q (w 0x150400586f7000e 0x2e9220ecd25083a 0x1e45ce8155173e 0x2dfc461409f813e) (w 0x1592251c1a7035e 0x187e2a584070806 0x20ec04f84a30ed6 0x145c28a850f1032))) (q (q (w 0x1ae431986f7083a 0x3bc2a0800b0d2e 0x215220ec2a7000e 0x204c4c984a38a46) (w 0x107415380070d72 0x347c5ec8bda8e5f 0x175402b811f0f06 0x1b2c24a849707fa)) (q (w 0x13c43918471173a 0x1ae42a3854909c6 0x3bc153872f0566 0x107438586ab0d9e) (w 0x1c8e2a0800b0d2e 0x1cbe210895710a9 0x152239cc8130a92 0x3da39cc7390896))))))) (q (q (q (q (q (q (w 0x349439140f788a2 0x1c8e20e80070e72 0x2f1a04fc09f1025 0x2f641b287398bb6) (w 0x1e3c3bf876d02c6 0x143c28a8d530ec2 0x152c3fc8b9d0676 0x27c27882b30722)) (q (w 0x107428a8519000e 0x1c8c28782a701de 0x2dfc45e409f8d72 0x187a0b1c1a7035e) (w 0x3dc41a816317ba 0x1c153841d013e 0x2992003c0ef0d2e 0x24a4077809f8a2e))) (q (q (w 0x1c2a0800b0dee 0x13c426882d681ef 0x145c35c8e750a8e 0x150400586f71252) (w 0x39d207bc00701ee 0x1a442741638a2e 0x145c69280f6854f 0x150400586f71252)) (q (w 0x139c36340f7800e 0x143c71c42d789c6 0x268422582d70a8e 0x1ae41c8835b069e) (w 0x2c34b870b0d56 0x1c49182b30a82 0x9ba16bc0f701de 0x213a083c107031a)))) (q (q (q (w 0x1ae42a384f10a46 0x112c083880d1cfa 0x21e43f582b31342 0xb5c41786ab1246) (w 0x2c34b870b01de 0x41e00380f70a82 0x41c2288c5d109d 0x1e00380f71246)) (q (w 0x335c4b686030cb1 0x3de2f6859d0aae 0x41e36a82830c29 0x3ac03a89151a3d) (w 0xff424c814f02a6 0xb5e1f6826f90be 0x16840d38b7707c9 0x4ea20ec3a51d36))) (q (q (w 0x76430b461f85a2 0x1c8e14e86388d8f 0x1d1628784e70a8d 0xd3c3b28b671c29) (w 0x2d3c225839106b6 0x1d8669285490566 0x27c3b5c6f711fd 0x1ae4692876111f2)) (q (w 0x146442447618e8a 0x2c44c87610edb 0x1304003855b0a82 0x2c37b88f88f37) (w 0x359410647ab8a82 0x23d41c7857f0af6 0x41424a88b101ee 0x11c42688b4d1a32))))) (q (q (q (q (w 0x58c09c87a9118e 0x112444c89db1052 0x151c2a48d2509c6 0x1c2c3cd80070d72) (w 0x150400586970f56 0x3de24687ab17d2 0x1c6c2bf81ad0419 0x4144588d971cee)) (q (w 0xa0c02b812f159e 0x12542ea863f1092 0xe442388c7f092e 0x226441482b30f52) (w 0x151c2a48d250896 0x1c2c355879b0d72 0x150400586970c66 0x3de260876d01ee))) (q (q (w 0x41647c87610855 0x10840288d471a3d 0x23dc4ab8a3901d6 0x204c42f88550e8a) (w 0x6b66928549114a 0x155c4998bd11765 0x10ac2b7809f0aa6 0x6b437b85ed0b66)) (q (w 0x15246928105074a 0x1c2ad85410016 0x1daa04fc74501ee 0x354a082c8f90a2e) (w 0x217c28a82d7126a 0x16143e486c6835b 0x11cc247871f0b02 0xecc2498e4885af)))) (q (q (q (w 0x160436385848ec3 0xb5c13787c90ec2 0x6b4275854b0892 0x154c2ab893310e2) (w 0x20642b781a710be 0x17b42d98caf0856 0x145428b87450dee 0x4141d28855020a)) (q (w 0x1504005809f0a32 0x18e204fc0f7000e 0x1d143c786c50546 0x112c2a384e30e7a) (w 0xd3c71c41058a92 0x2104159839106b6 0x1aac08285150a32 0x27c319873d0e16))) (q (q (w 0x2c34b86b90e8a 0x27e003855b0a82 0x3042082c0691081 0x15ba0d6c5410d2e) (w 0xe942d982d79c2e 0x151c27185ed035a 0x1cbc25187a88857 0x1c35c842b1026)) (q (w 0x151c692809f01ee 0x1f8c3ff442b8a92 0x10ac319809f01ee 0x9744b2807c8947) (w 0x15fc108820d004e 0xecc403841d101e 0x1e461c803480fb 0x1c4c1ce826104ba)))))) (q (q (q (q (q (w 0xe143b9877d0eb6 0x1f4291811f0256 0x175402b863f0506 0x11c43658497092a) (w 0xacc1c887a90676 0x1c2c36786ab0946 0x10ac31984570896 0x152469284e30892)) (q (w 0x2c34b86b90a8e 0x3dc003855b0a82 0x19dc63f4035813e 0x6b41d285b30ade) (w 0x145c37b85ed1076 0x2f7a03ec51910aa 0xe14106863f03ba 0x97413187770f8e))) (q (q (w 0x38e45a7878f0472 0x1aac4d084510676 0x18cc159870b0722 0x143c28c80ef00fa) (w 0x27c01a85170a2a 0x2c34b86b901ee 0x1e003855b0a82 0x33e201ac4c11091)) (q (w 0x2d3a03ec68305da 0x27e2a4854709ce 0xd2077c6051a31 0x173442d40f78b9a) (w 0x21143478dae835b 0x141c65e426190b6 0x2114130881b0712 0x18e2130c6f7107e)))) (q (q (q (w 0x276a176c9fd172e 0xe762a384e30e82 0xd5c1bc8b4d09e1 0x107669285471cea) (w 0x2922215c71d1b2d 0x3541aa866d0af6 0xddc02b842b0276 0x2d3468c8497092a)) (q (w 0xd5c27884710d4a 0x39d4319814b083a 0xaaa06acd250a8e 0xde44fe8b4d172e) (w 0x33946ed413b86fa 0x1e3c4c0810d0557 0x26ec6928e7516da 0x3dc35c80d50406))) (q (q (w 0x270a20ec39d000e 0x125c1b388250232 0x11c45a681ed1bb6 0x10744cd84f11086) (w 0x349406a89bb0276 0x1ae473a85490a8e 0x3dc31980070406 0x1e3c15540d5873a)) (q (w 0x210c225810d065a 0x36ec31c42ab90aa 0x1d14155439d8f1e 0xaae6928549000e) (w 0x9046ff88eb11fd 0x376c18982d905da 0x231c43788b10f1e 0x112c26082031376))))) (q (q (q (q (w 0x34943a28357134e 0x152400380d501ee 0xe445e6863885db 0x26dc26383671172) (w 0x268c45b88690f1e 0x43408580fd134a 0x26ec4d3844b05da 0x3494101874506ae)) (q (w 0x1c06a854901ee 0xc9c04a8e3a81fb 0x130446387e51052 0x13c423884970232) (w 0x269c225845715ca 0x151c6928549012b 0x42c07e80348217 0x35400386b901ee))) (q (q (w 0x32cc09c88fe81ab 0xd5c15540fd8c66 0x138c26085cd01fa 0x3f2085c0d50a8e) (w 0x4dc42440fd8982 0x269c22587a908e2 0x349427184c101fa 0x42c35c85490a8e)) (q (w 0xd5c4d140fd81aa 0x330c1ab88b08217 0x3f426088c70216 0x4ea085c00701aa) (w 0x18cc65989db1cea 0x151c2718d250a92 0x130408580951092 0x1ae42a485471a4a)))) (q (q (q (w 0x25607e80d5000e 0x174a06accc3118d 0x12345f440fd8262 0x25428c80348217) (w 0x25639e839c806b 0x4c631e840f09e1 0x4de07980ed0e3d 0x126c21084e717c1)) (q (w 0x4e62a485471a4a 0x4e46a98453060d 0x290c389872500fe 0x1fe209cc02501d6) (w 0xbb601a82ab8b9a 0x151c24b84711a11 0x123c4da43078a92 0x34fc43c8617157a))) (q (q (w 0xc1c28a850f0d52 0x1c3c38d87c10f4a 0xda41288d2d0e26 0xc0c07980ed06de) (w 0x4ac0a78d5f02a6 0x1c10186b905da 0xd5c16686ab0d9e 0x151c0b98734860f)) (q (w 0x4e220ec02511ca 0x54c00382030d72 0x206c37b856c88a7 0x1734229884310aa) (w 0x4ac0a7815304a2 0x34fa229c30705da 0x2682251c02501d6 0x1cac3ad8b4f055a)))))))) (q (q (q (q (q (q (w 0x174e101807f0e4a 0x174a098c1310a95 0x2e845b5827b06d2 0x114c43c84a30e6a) (w 0x944012841d0a1e 0xbb4095814f02a6 0xc1c35580070406 0x10763c58756860f)) (q (w 0x17341768c3b10b5 0x30cc64c42ed860e 0xf92183c1d50afa 0x2f3a229c5bb074a) (w 0x3502173c63505ce 0x1fe44e2827d04aa 0xb9c6e485831932 0x155433682cb059e))) (q (q (w 0x15c1d98453101a 0x134424b84950232 0xd5c3d4847109a6 0x112c3ea8807012e) (w 0x1aac3a0881310f2 0x1ff400382030d72 0x8c40782ed1006 0x1124692803505ca)) (q (w 0x9f62a384e30a92 0x15c215861f0cd9 0x125c24a83770af6 0x11c42688b4d1a32) (w 0x152409d83570f52 0x15e73a8d250a8e 0x15c737860515d5 0x349413e88191cea)))) (q (q (q (w 0x1ae41728023101e 0xa1a02bc03505da 0x2ce455b413b8b76 0x156451d8ac708de) (w 0x1a3c35587fd000e 0x9f617680351006 0x6f40f989c5199d 0x1ff46d58d5104fa)) (q (w 0xb6400383130642 0x9f617680351006 0x2012143c4eb0a8d 0x270c0f88ddb0206) (w 0x10ae1898321062a 0x10ae21581191d4d 0x1b6c692835b15a1 0x2fb42158367169a))) (q (q (w 0x1c19081ed0fee 0x9f440c82ed1006 0x10ae01a80571002 0x204c21587e1101d) (w 0x20641768803000e 0xd402b880104fa 0x4ec07a880c8857 0x201c52087d5012e)) (q (w 0x7cc75b40f58642 0x10ac07a880f1b6e 0x2004190827d1032 0xd4401800700ae) (w 0x123c2c0405785da 0x27cc02b40f58cce 0xc840f64057806a 0x11cc0798d3e84fb))))) (q (q (q (q (w 0xedc24b814f02a6 0x3cc5f0442b8936 0x151c24b814f08e2 0xed43d4448f9a4a) (w 0x128e6d4852312ae 0x21446d485230f51 0x1134028848e8ba7 0x152421581530936)) (q (w 0x2e9c03b8d46889b 0xed4078874502aa 0xd5c5e887a8891f 0x215230fc66708e2) (w 0x138c69287410946 0x1ae402b85490a8e 0x1aa654584948c6b 0x3502362ce2100ad))) (q (q (w 0x27141c882550546 0xb9c2c1830706ce 0x1ea4268866d059e 0x114c427855506ae) (w 0x20fc42487d9012e 0xecc22584490406 0xbb400386b90922 0x4a408c86ab10f2)) (q (w 0x34943548057024a 0x21e421586c50896 0x80c02b85490a8e 0x18d435586b9000e) (w 0x4e42398734859f 0x125c24d802500a2 0x3a8409cc153029e 0x1c16786b90406)))) (q (q (q (w 0x1e8442d42cf80ae 0x2a440da870285cf 0x128c1738548860f 0x47c24787a90252) (w 0x34940038203089a 0xed402b85470a92 0x2afc42d42e78d72 0xb9c1ab87a909a2)) (q (w 0x128c30f894b092a 0x151c2a48d250d72 0x35b45df42e780ae 0x3a0c461442b8cda) (w 0x15c16782e7089b 0x24b422585d2859f 0x152469286b90e82 0x22e402b854709c6))) (q (q (w 0xb9e01a8023059e 0x2d3468c83770c29 0x39e467b87c70f52 0xb9c49981631cf6) (w 0x151c69282cf1172 0x8c02b86b90a92 0x207c5e542cf806a 0x55424983fd004e)) (q (w 0x1d4c07882e7829e 0x14546a983ed09e2 0x4c439e848f8a1e 0x4c628785150a96) (w 0x2452173c75905cd 0xb9e17380f301da 0xb9c2878b4f0261 0x98442a40f581ea)))))) (q (q (q (q (q (w 0xbb42a0848d06ae 0x2fa416785190a2e 0x15da098c2cf091a 0x16ec1d281c10bf2) (w 0x20fc424884f1ab2 0x103c5ed86ab108a 0x14342a5848f0816 0x4c407a86030a32)) (q (w 0x80c1768057059e 0x365a130c6b9000e 0x182413084510f1e 0x1c10186b901ea) (w 0xb3c287851505da 0xb3c085813100ae 0x214416785191086 0xd401182cf0a32))) (q (q (w 0xb947108138806b 0x1ae40038203006a 0x391458540f580ae 0x46407a832113ae) (w 0xb9410186b90272 0x15c00382ed006a 0x15ec21588cc8217 0x34644e4849506ee)) (q (w 0x44c23884d1169a 0xd8446388250f52 0x152417688d902c6 0x47c2a384e31a4a) (w 0xd4172810b0272 0x15c35c80070406 0x7c46d587b68263 0x192c3278bcf046a)))) (q (q (q (w 0x1b2c038870b0baa 0x6f458281550d92 0x30140748103034e 0xc841898d0114a2) (w 0x46409885410d2e 0x42c2a3813909c6 0x15c00382030d72 0x271a085c03505ca)) (q (w 0x2f3c2af81a70736 0x4c62aa86cb0baa 0x9861768a8d0215 0x23aa167c5bb13dd) (w 0x301407481bd1496 0xc8416c8d0114a2 0x1c01a826105cf 0x12340858be900ae))) (q (q (w 0x9c01485648217 0xbb454680f484c3 0x36dc08c813881eb 0xbb61728203125a) (w 0x36dc41883611265 0xbb43a081390232 0x138c17282030d72 0x2df436442ed8a8e)) (q (w 0x4e408c8db71266 0xbb431982e70e16 0x1a5c35c854709c6 0xb9402b82030a82) (w 0x3d413e83210216 0x2fa2085c007006a 0x123407a810b05ce 0x1e01a8057000e))))) (q (q (q (w 0x19c468a8217063d 0x71401140358cfe 0x23ca02bce9b0982 0x22c43828899115e) (w 0x42e00388f081eb 0x1c00586751d1d 0x4c40d38e028273 0xb9e2aa86971736)) (q (w 0x4e608584c10271 0x4e2176c36d1681 0xd2442440f581ea 0xd266eb8e870d3a) (w 0x3d609c84fd01ea 0xd8609c84bd100d 0x20a465e82730e9d 0x207447a88f310de))) (q (q (w 0x15b427e889906c2 0xd2409c80f50e0a 0x4e425c813909fa 0x4e651c884c81eb) (w 0x2062115c0ed0455 0x13f425e83499332 0x10ae1318b6686c3 0x23fa247c3fd0f05)) (q (w 0x2b9c4cc85d51612 0x3d444c88f90566 0x3002248c10b09fa 0x2d7c2c18d19016a) (w 0x181460b85db0bb2 0x23e447988ff0aaa 0x124437c80f51132 0x4a38216))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,38386715538020300621275180),(3,139096341880919),(4,22541666254865),(5,9445872499601592754263),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,76473081297118850762317849),(17,1139537711398584407),(21,77075810226505036154028182),(23,1040432130579177619),(26,8375677594009993519254),(27,515044718053547161499015979150),(41,222109872152620),(43,9335092958718527348823),(48,109957001453588),(50,13825794191),(52,69824827088921),(55,59848580340445931772117127),(62,5071211536631588105248280392671397),(64,55616491349509745386070151),(67,8560113501852780404871),(69,62870046267194771252543621),(74,4169401059305471795229),(79,1837530776884461597),(88,5476443726140886604736308961148934),(90,8523726907),(92,572024229395554366),(93,572019280922157135),(94,8707894637619850805385),(97,1035950524204638342),(106,8449509605201593663542),(110,75566055071195379098886291),(115,7748447747163028619411),(119,572019281995980887),(122,9335137995262341881943),(123,84119149797431),(126,1787976884513071108),(127,6678405983748827086872),(130,756674562225405977),(131,906210496653181138927253831743),(133,1139533864449810519),(135,1008876143103442985),(152,76473782453553583832752229),(155,1842001386330562566),(156,1008859098927800328),(157,76473007604735746594119816),(166,9335092931777203462169),(173,9408884439712303341743),(175,981902380337037398),(177,69825498636367),(178,9224371956933029240979),(183,515045322516465967765447049350),(184,9076653869361651925031),(186,684616968187600920),(187,1031423831812808852),(189,62870636581021727692275848),(192,69826370846779),(195,423372451913834515),(202,8523427204579471057065),(203,1121500773102297223),(204,571983915489803958286568579094),(205,9408961006405741690977),(206,9187550532977523703905),(212,38387564128767442046623764),(214,1143983581094928439),(219,10773132750418941878276),(220,30225285519868054475153412),(221,10773348927599370608644),(229,8707908163811694452869),(231,810742502202318980),(232,1026915284316102788),(233,1026919682631049348),(239,463926292795170823),(242,10846928735012546469894),(243,10847144907794660253702),(244,10847144912193109417993),(246,139100570427549),(253,819750800968704134),(254,201764276387884),(255,609136019573626447386241253544),(256,1035927981531652230),(261,38083487868852574695555102),(266,8707894634869595381927),(268,34156250045217882449068076),(269,486445391383273513),(273,27203708975712865310048295),(275,23386869886713062206844561847513735262448579223577),(276,70126220505415531538866201),(277,3800267996355449004053),(285,70126220757660545743331415),(286,7932928714643804070023),(287,38085738664383335054557228),(291,563017031214809165),(294,8194702601689527294289127728685076),(296,391843405828792327),(297,102266259734690),(303,88859811120687052333850660),(304,59380405968901),(311,123615875158402711725252633),(314,756658069551112232),(315,56628540219439),(318,1139511323186765981),(320,30239925592079),(323,53332622811165),(324,1144046259566682256),(325,594274089346039146732810502280),(328,626466576951970530033482834068),(329,609136625549358428175966994566),(336,4161134609),(339,1026890540740435993),(340,77380587498685011130130452),(341,684600475513184280),(346,508929300297359377),(350,8892168410377017901201),(354,508963386433019940),(356,572013783363805225),(359,1031448572972048548),(363,9335115478367811109060),(369,9335160511064274591891),(371,5131994378051250312778862096605285),(374,314467902142829600739239804932),(382,9297974246605583335548),(387,454917441991155717),(389,16711745622),(393,100617462030469),(394,855785096552431766),(398,9076653869361651949718),(409,51683154124822),(419,1108009767241474203),(420,9335065932169672114200),(432,139103321440280),(446,69825297080351),(449,743156067835764777),(457,887298196832829572),(458,896305396087570564),(459,950348591616016516),(460,124804368744580),(462,4169369527510876217373),(468,8560320698774204096645),(472,1026932878649892996),(484,963883583378350214),(485,1035941177416278150),(486,1035945575865442438),(488,67627347927078),(490,633901773933556344464889684130),(491,572019281996005414),(495,4058770141607484596265),(499,30829748429675369062522886),(502,224306412503116),(504,923326993851793540),(506,932334193106534532),(508,1918587496001439866886),(509,986377388634980484),(510,1842020078028251140),(511,119860593524899),(516,247725469846462489),(520,571983915489803958286098358294),(521,574474000446768720772995268740),(524,140204713124045),(526,2679079),(533,4575283477620974010444),(534,38387453479846891496267846),(536,55617339782623201728381015),(537,563012082741321796),(539,1139533865859792992),(540,1144046262788169902),(550,1144013267237503001),(553,8449545644995675234440),(560,626470506219255790949660500104),(574,67623522172948),(578,98966314942516),(580,14942254535414252773382),(583,1463717709329129476),(584,633901773158608412242617360471),(593,626467181525646370180629848151),(610,684600475513389080),(611,69823878703367138647023751),(632,4575211414528572620828),(657,50033617788953),(661,1139537714418712663),(662,15952663001182004917479537054637408260),(663,9445881522748665897143),(664,21460388833192509796589572),(669,123160269340877),(670,139653010940118),(671,1071984270166769830),(684,15436906723),(686,4501496501875354517541),(694,140754468380829),(709,38387564173825980791857181),(711,33551012273072582468943916),(714,68726255394893),(716,74960817064825511073480744),(734,9335174032860353470648),(737,3320765255823988760622),(739,2576175538225075449395465706487852),(740,13429788191944442781740),(742,53332152868895),(743,240189082819664412155060797484),(744,68725986926609),(750,37783101318059662709833774),(751,68726725271643),(755,33853944789827131569438764),(756,15089828503946579197956),(765,8449626711987856973988),(767,1080994217999302828),(768,1135039063399170220),(786,77077913330979720920457388),(790,1080995317645164718),(791,1144046262788145326),(792,1144045712428351662),(795,122407465870126401263443988),(796,27112357917),(797,9408979020803646873762),(802,77078356138431724882682018),(809,860257356205662311),(811,1143996227424804889),(826,1008889887938314327),(859,1144052860663316666),(887,1153061708313116862),(888,1144045712428294318),(894,34156176249234388490338350),(897,454917440850173957),(904,391858252256043033),(905,216055242866692),(906,391851654179504150),(907,2039894),(908,213858904293420),(909,222652312633348),(910,3318039),(911,224851335888900),(912,9224412492627606724791),(913,222104637480989),(915,3252489),(916,3318025),(918,136347965653055),(920,3318031),(922,1918587496001439842308),(923,3318037),(924,508962287793840169),(925,222105040134173),(926,62128917159965),(927,3320765255823988736044),(928,140204713058524),(929,3318043),(930,53332421566493),(932,3252517),(933,143617668984422448746939432964),(934,3350821),(937,3252519),(938,140204713058477),(940,3350823),(941,216057927548972),(942,14646976032994075500562),(943,391851654179504153),(944,574467049787510283661124100121),(945,222105241501740),(946,224854020571180),(948,216060075294796),(950,109957673115735),(952,90712930852872),(954,9408947493957323702462),(956,15089828488003660734473),(959,3252549),(960,3318085),(962,3187015),(964,3252551),(965,3318087),(967,222657145061452),(968,8264965603268013850711),(969,217709342736460),(970,33854018585804027250196524),(971,12282405017),(972,69827176439887),(975,9261305965378909757502),(979,1116958684795863127),(980,37480131907819716311875612),(983,8523233532201361793186),(985,756685010740740136),(987,1026900988382969956),(988,3285357),(989,8781695141208258961583),(991,109960961769604),(994,1134987379439861884),(997,1143994578694602878),(998,1080944183911415920),(999,963850593599782998),(1000,819735405523927094),(1001,1035908187637710950),(1003,9297861653862831333392),(1005,454893802491289620),(1006,657604719426961424),(1008,72846303851795110653861975),(1014,56630687752199),(1015,131951059410985),(1018,30239321432071),(1021,1823973793681547270),(1026,684627416702812184),(1032,56631426015279),(1038,140754468741246),(1039,54429382639636),(1041,69825095983126),(1043,1008886589873487968),(1049,1837537375027994718),(1054,900803498021822473),(1059,80273342496798),(1065,240187571441019947888278757393),(1070,391843405828898823),(1071,22541934731269),(1072,4161134633),(1074,405366852517666820),(1076,810728206269186100),(1077,486444288650321940),(1078,454892702778163205),(1080,463893304023654407),(1082,1153058409375260841),(1084,1139548152262303761),(1086,463901001544704022),(1087,9187518997881305768086),(1088,9335174025161020473470),(1089,62127776071725),(1090,224857711657009),(1093,77380587534759446472704168),(1095,3800452665381587591190),(1099,1031448572636463213),(1103,8412548563055132721192),(1105,391835709247488007),(1122,16912711733),(1128,62128782958640),(1133,1117012568181407864),(1134,47832447205407),(1135,8560329705973257527462),(1136,8560329705973257527465),(1137,47833453633555),(1138,51682885427219),(1139,138001058799764),(1140,1116972980930379896),(1141,77075810226508334890238102),(1142,250093509938992619872183500836),(1147,47830836387860),(1155,463918595878076423),(1162,123616465476733266517180420),(1168,906210194052786850746367066150),(1173,441403896880578610),(1179,2089231806845364757556692634509333),(1180,572025878461669447),(1181,33853502040947764977262608),(1188,8855486617253091852492),(1189,463924093772251215),(1190,1008876141962518583),(1191,69827377741886),(1192,900789752851865655),(1193,69825297276990),(1194,69823140833611887920095368),(1195,436896997308620825),(1196,463909248217432086),(1197,68725987065933),(1198,391858250309730311),(1199,1071984270166614182),(1200,572024230469492798),(1201,67624126308374),(1203,51682885394454),(1204,34088551882774),(1205,391847256133115935),(1207,815249400431542409),(1208,60480052568134),(1209,16711581748),(1210,29139809804293),(1211,16644251768),(1212,1253496),(1213,508963389520404559),(1214,7379517332448449306649),(1215,983064),(1216,12080848948),(1217,77078097884011393944461478),(1218,140754603188444),(1219,15033639008),(1220,1253472),(1221,9335137994716479037636),(1222,1139547611097129129),(1223,572017632124526614),(1224,990910128676315293),(1226,12215066678),(1228,140204712927452),(1229,84122639171612),(1230,30240126828564),(1231,139104999932013),(1232,9335178463332792926256),(1236,9408924976506190790818),(1237,3959873574),(1238,101167217746067),(1239,12349513875),(1240,896315842521899142),(1241,7583809553),(1244,1564720),(1245,833250047327371304),(1246,69825498636368),(1247,571989053461507392895953584260),(1248,8781695141206178586793),(1249,7010591510958125162646),(1250,1148522920622260386),(1252,8449599688190062829716),(1253,1148557009912398008),(1254,9408979025202364457129),(1255,572024230469533743),(1256,70125335395027397794472072),(1257,69825297342526),(1258,950360688727212182),(1259,1148519070989205558),(1260,572019281996005438),(1261,17046904958),(1262,1121500773102297238),(1263,69824827285535),(1264,7932928714643804045462),(1265,101167352160404),(1266,127007486173270),(1267,7583809577),(1268,69826572116009),(1269,8523276336),(1270,69822679760934),(1271,1044961022799585444),(1272,572010484829143110),(1274,33854018585810625662386222),(1275,15100739608),(1276,810742502202318997),(1277,1044961022799282309),(1278,8523218975),(1279,684616969932316696),(1280,1080947481975791640),(1281,34088551882790),(1282,8264961052936457363476),(1283,684594975807307799),(1284,5608382224286366490648),(1285,391843405828882440),(1286,76171182117838041390874820),(1287,623994324093810174514053849224),(1288,454892702644117542),(1289,130299711848496),(1290,563012082606932016),(1291,222105241526313),(1292,828762948898160788),(1293,62129655382057),(1294,9335097462319832735945),(1295,74958714018894317625835545),(1296,137997232881726),(1297,901258736569831098272281133100),(1298,69822679785510),(1299,5132058759699407531524040141357188),(1300,9445818464106941382829),(1301,1148555905367113890),(1302,16711860310),(1303,4685909891719534927897),(1304,16711598134),(1305,30240126844950),(1306,14831853662),(1307,16711483432),(1308,47830836387848),(1309,1126035161940942995),(1310,17047691390),(1311,62870636653085369849487502),(1313,218254266122244),(1314,1080989268317282413),(1315,22541666271249),(1317,10133643284),(1318,563017029805252677),(1319,12080873597),(1320,101167352160420),(1321,571996610207115187458072174742),(1322,609136323133165828765366542398),(1323,631419546256495266526410383522),(1324,130300517498972),(1325,217707194990636),(1326,1026940575633997924),(1327,9408965512754617892927),(1329,9408965501757622247602),(1332,136901480063109),(1333,7379454324941129851014),(1334,8707655931444088512657),(1335,136901480063140),(1336,1761310),(1337,1153058409375260853),(1338,29319956398883712532529156),(1339,69825297104947),(1340,16107044960),(1341,314467601055266492132563820548),(1342,22542538678277),(1343,1126004372998119578),(1344,9999425558),(1345,47832447107103),(1346,42540468506036745032866178721984520217),(1348,631425893781112969947026628630),(1351,990907380501389460),(1352,29138735923205),(1353,55617266207346330241761414),(1355,1134975282328625239),(1356,109957001453591),(1357,572010484829044787),(1358,29139004497928),(1359,463924642386993193),(1360,3691380767),(1361,30240126844959),(1362,563017031214735452),(1363,69827377741855),(1364,1071983720276877513),(1365,30238247649299),(1366,1144046262788087982),(1367,1044961022799618212),(1368,130299712094256),(1369,2039832),(1370,59380406312996),(1372,990907380232790149),(1373,60480052420678),(1376,17047216301),(1377,117657945956485),(1378,631419243840446821342454792354),(1379,9408979012556504359090),(1380,60480052568102),(1381,30238650343444),(1382,609126650177158998776142250116),(1383,13423263807),(1384,38387490413869084560539692),(1385,4685936904520669257750),(1386,70126147164369276082561146),(1387,495452588557656105),(1388,38085258778803848509489182),(1389,828761849185206425),(1390,77380587633794102684196905),(1391,69827377872990),(1392,30830818381368988665061396),(1393,101167217918105),(1395,140754468831457),(1396,1148554809748234424),(1398,9076843046387410083975),(1399,572025879736934494),(1400,9445881518900173889726),(1401,124806919266468),(1402,9408879935013365555335),(1403,1085495069048594558),(1404,69827377856604),(1405,8523224525002509566087),(1406,348491517940605776222563223910101816721542),(1407,8449437547608159715461),(1408,9076874545743393079471),(1409,9076626847213997645974),(1410,626473526762809314453939830934),(1412,572019282331623472),(1414,56631627399206),(1415,69827377684511),(1416,1116971880478548009),(1417,1153060609002799277),(1418,8892375604550803497161),(1419,69827377872958),(1420,633902378211998707192077582498),(1421,138553901416550),(1422,13423050877),(1423,77380661402821421431185430),(1424,8523218991),(1425,6752319063033396625460),(1426,55617340012335922936791142),(1427,342311506509103110),(1428,1116958681976946713),(1429,140754468831389),(1430,16019742989041217986150404),(1432,423386199231766547),(1433,101167217918085),(1434,508963389318750249),(1435,563009333827960868),(1437,62128917282893),(1438,5192923328738667841960448525492372),(1440,31131979875570177766735876),(1441,9445881522749001294014),(1442,131407545245744),(1443,77380587534779237883355304),(1444,91820294275113),(1445,1787959290313760772),(1446,69825498669118),(1447,1837530776884428881),(1448,8892375605650314944687),(1449,123315119582654135588864081),(1450,572024229798355023),(1451,508967237811044429),(1453,1085493419445690537),(1454,53332488708127),(1455,572019281996062790),(1456,56631627382820),(1457,4686036006804967399511),(1459,37480722248671019093557292),(1460,47832917008403),(1461,34088551653395),(1462,69825498669085),(1463,8264956566379864711222),(1464,69822679752751),(1465,108312969494662),(1466,391851654649405465),(1468,124809201172684),(1469,4575053767648745979932),(1471,9150400304462475534488),(1472,42540468506038256227227899320390058008),(1473,1139547059999326328),(1474,17047412862),(1475,100617461899412),(1476,563012082607079492),(1477,9408965508355497582782),(1478,66498668616648501276983430),(1481,7449477167),(1482,69827176046639),(1483,69825296998447),(1484,9999425544),(1485,9150400304462475493524),(1486,454889953395154949),(1488,47832447107091),(1489,3221610527),(1491,4132476041012858945552),(1492,34088551833622),(1493,1918587497101152796676),(1494,116004785676310),(1495,342311506240749574),(1496,9408979023553701462238),(1498,9150670547930928717944),(1499,1139537711398125655),(1500,8412530502476195242009),(1501,9187505470039859232936),(1502,572013782222954537),(1503,19042574141505591390339090),(1504,1134975279509479447),(1505,247725470584791078),(1506,47832447229977),(1508,69825498677279),(1510,56631627227183),(1511,59380540940324),(1512,56631426293839),(1513,224305472905220),(1515,9408663735840623763606),(1516,178126320082948),(1517,59380540940356),(1518,55531578957860),(1521,9408979020804250853538),(1522,68725987065885),(1523,9150125545847375052825),(1524,139652338819167),(1525,2271852729299684337490630247784454),(1526,8523595835),(1527,1824027674583752780),(1528,572025879535558743),(1529,722987208006830026910370938884),(1530,1783495277937418316),(1531,56631627014151),(1532,120960709066900),(1533,74357830281905343284166742),(1534,140204713124076),(1535,109958746529833),(1537,30829748465705265861550086),(1539,70126220933327874010955926),(1540,99515802632220),(1541,572010482681241625),(1542,68726725247067),(1543,62129655521297),(1545,74357498236005667501957255),(1546,1144052860663341242),(1547,4685981960860659916841),(1548,1153061709319905485),(1549,101167217918109),(1550,77078356174455570743861416),(1551,963817602948472855),(1552,75565907362117206267887762),(1553,56631627333679),(1554,1116958684795822135),(1555,1067478469435760772),(1556,1468220762757849127),(1557,56628540227631),(1558,463901001544548359),(1559,2089231806845254059076751080964100),(1560,810695765172363284),(1562,8560118005452541853745),(1563,53331683303455),(1564,26391030702085),(1565,572010484828921881),(1566,122608969900183),(1567,53332488675359),(1568,756658070088245288),(1570,563012083211083824),(1572,122601385640006),(1573,3800421130838347161625),(1574,1116992771199869015),(1575,62128917282833),(1576,1139548160047939757),(1577,120960977502356),(1578,9445881521099733712991),(1579,8892375604550803300525),(1580,572025879736918108),(1581,1153058409979633848),(1582,53332153073695),(1583,9335174032860353700024),(1584,138003474841748),(1585,97314363261036),(1586,9408924972109151125670),(1587,69521647352044072953806944),(1588,68725987041367),(1589,68725986951197),(1590,9224480049372071608498),(1591,2515298598551167508531403343396908),(1592,29139004497942),(1593,9076883578784056991945),(1594,9408884439714182586569),(1595,56631627620431),(1596,62129655373895),(1597,463926291520200745),(1598,70126147164355531113824388),(1599,139105000063133),(1600,8560253110688288637014),(1601,1062977070777835684),(1602,279253417023758361),(1603,4161085457),(1604,131398552535110),(1605,69827377741879),(1606,1080994217999245484),(1607,572025879736934455),(1608,9335137996365948010660),(1609,1148550411634647238),(1610,572013781216305193),(1611,572025878663061559),(1612,9408695262138332397718),(1613,1049438230926401684),(1614,139104999415917),(1615,8781695141207319584934),(1616,69822679760918),(1617,572004985123282969),(1618,62129789599785),(1619,14831853648),(1620,139103322046590),(1621,70126147096801536703266948),(1622,70126220762173494038659208),(1623,9335137994714801275044),(1624,7932955736241568268438),(1626,13503584177088541343783),(1627,9335174032860353724600),(1628,140204713017569),(1629,8523224525002509721750),(1630,9445872508950931685538),(1631,4612091385279905480750),(1632,34155917994797563669454879),(1633,1031424932129874068),(1634,1044961022799282325),(1635,69822882502617717389164677),(1636,423386197419933718),(1637,70126220505421030774726681),(1638,9261310487120478986302),(1639,8523251547150365376678),(1640,9408911461862038323398),(1641,9408924972660920205478),(1642,136347495612440),(1644,1139547611097506012),(1645,88859848212345678522023942),(1646,1040457421293019305),(1647,981897982155882520),(1648,99516138307731),(1649,423386197889835030),(1651,131957436235919),(1652,391858251249369095),(1653,1126035161941237938),(1654,454888304127713285),(1655,217707530518559),(1656,563012082741321764),(1657,68726725247027),(1658,609136625549358436973267959942),(1660,1031445275041407124),(1661,222105577119788),(1662,391843407708020761),(1663,74357498236005667703169159),(1664,100617462030484),(1665,423386197419933721),(1666,131957302001805),(1667,69825498677335),(1670,17114833121),(1671,139652338819164),(1672,14026547294),(1673,563012082606833700),(1674,1022421581367271574),(1675,314470925859556393835049549855),(1676,69826371084375),(1677,631425591254415637752457429094),(1678,572017629976780822),(1679,3763487110841554223108),(1680,38386900045993434027507756),(1681,124809335308436),(1682,6510329933),(1683,16710811672),(1684,8053768216),(1685,136905304703000),(1686,30829305680793252013326340),(1687,2140029502323630850052),(1688,16322195845417701916852228),(1689,616566985904869154411413684248),(1690,71939646596753318401589398),(1691,1157565308946219104),(1692,70125372315538792245166215),(1693,8892402627796626940069),(1694,1126035160598937763),(1695,1475820599486753849348),(1696,17531416839961858464342022),(1697,572017631654699070),(1698,1008926177124515936),(1699,31133160660864922755940356),(1700,495452587550883862),(1701,572013781216305199),(1702,8560118009301034123397),(1703,572024230469533775),(1704,100617462030500),(1705,1783478785128718412),(1706,13503521126143398363185),(1707,1031424932129742981),(1708,77078245444448234050519202),(1709,990907379897245829),(1710,572025879736934462),(1711,391847256133115929),(1712,572004986935042073),(1715,9371909829592087273534),(1716,1107989974287311011),(1717,1148550411634647206),(1718,6778798125),(1719,100617461989529),(1720,3763541157889266212870),(1721,495452588557590569),(1723,463901001410486280),(1724,62129655373872),(1725,463901001746030614),(1726,109957673050167),(1727,4685972946511357853718),(1728,1085497268072390852),(1729,98530332310453589293457414),(1731,140204712927389),(1733,16711942240),(1736,1135026966690889852),(1737,1085493417432424617),(1738,572019281995948063),(1739,27112415278),(1740,69217054412140212074381445),(1741,1062975421308764293),(1742,5192928284428608827125463943667765),(1743,140204713058533),(1745,8523210793),(1746,81919454994457),(1747,596747854320938922644857962632),(1749,125906363785385),(1750,633902378359595182179548192902),(1751,77380661434359819741610174),(1752,67706081564503874487107636),(1753,71637415024765417651994760),(1754,508963388110798895),(1755,1040432131384615062),(1756,136895707930679),(1757,7583752239),(1758,616563963369094323335022846103),(1759,10847144917140509089798),(1760,10847144930335655264275),(1761,5192928284428608827111724813131863),(1762,8523251547150365376681),(1763,572019282331172911),(1765,1116958684795887703),(1766,684629060466475032),(1767,77076068480927015890100386),(1768,140204713124060),(1770,47832447000596),(1771,9335178533710396661980),(1772,1139536611148849264),(1773,828761848916811924),(1774,572013783364001814),(1775,463924093772226582),(1776,508963389318815791),(1777,30829305680793252013350916),(1778,572013783364026447),(1779,1085493418036633764),(1780,69826572550191),(1781,109407715909714),(1782,1116962534630236201),(1783,1062975419631083653),(1784,1112516666678870180),(1785,636378257774015576790543966358),(1786,139103053660188),(1787,69823915520293541906776200),(1788,2324487928714646044676),(1789,8560226109437797523465),(1790,74355727132375418844422291),(1792,88255274419400942389723140),(1796,495452589698260999),(1797,279791980295349415884060155910),(1799,1080995317645164591),(1800,1085494517682479270),(1801,77078356138431722064109730),(1803,139104060465372),(1804,1116958684124225559),(1805,76473782543651419736080556),(1806,572019281996046430),(1807,119860593524936),(1808,100061396803607),(1809,1044962122512277637),(1810,4787215711312213245700121644335272),(1811,16980385918),(1812,139104060399773),(1813,5132071149981424160061995609325730),(1814,222113898569769),(1815,238716070226083844),(1816,222104905981993),(1817,38387564236863727164506116),(1818,47831507476487),(1819,14942254526617756942340),(1822,222108932620341),(1823,9408884439714383716527),(1824,3763419542005146181638),(1825,62129789337645),(1827,38085258954455229361668140),(1828,70125372288515545212592150),(1829,5172640921855578944076717627269207),(1831,631419546256301607894142754978),(1832,631419546256306113692793381026),(1833,1824013929413140486),(1834,12027736556553242206214),(1835,47832447000584),(1836,77380587214958234605789204),(1837,1116958684124225556),(1838,8855337958878606598180),(1839,2068949396939297146772852771708964),(1841,65894242622850078675615876),(1842,29139474219027),(1843,139653077254168),(1844,4685711708043673124868),(1845,314452790016668582114668740617),(1846,47830433693715),(1847,222109872562229),(1855,1153061709319569461),(1858,136352931709024),(1861,1751961282170798124),(1862,1153058409308151977),(1863,1157564208629399648),(1864,8117450179329336729622),(1865,3763563672035219521540),(1867,1116962534630023190),(1868,15100985398),(1869,127008962584740),(1870,67405252188283597323616392),(1871,1139536614974398628),(1872,810695765172363287),(1873,756652568838610967),(1874,1130487077877243928),(1876,1008876141962518553),(1877,1116962534630023193),(1881,596756920637207539235638665241),(1882,238717171281338376),(1884,125908712800453),(1885,109959686316057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2737702 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x329420380bb0855 0x18141598d191612 0x156c44c88f911fe 0x1ae424886f90946) (w 0x24ca05dc10b01ea 0x42a215c4fd1332 0x1a44284491897a 0x2ec2158491101e)) (q (w 0x1fec31c40bb8216 0x1c25c889c8857 0x26cc22c44918176 0x1e3c3b480530f3a) (w 0x18fc32085db0bb2 0x2ec260880a8947 0x267c63344d1800e 0x53c2478bd88af7))) (q (q (w 0x3a42ea8bdb1436 0x52c2bd82e70d96 0x1c2c35582b3173a 0x124448b84d11222) (w 0x2c34b80f5000e 0x1fec736871a85cf 0xd3c1ad88110ec6 0xb9c283882d0722)) (q (w 0x15540ef82b3173a 0x134400389171222 0x23da0efc0f50922 0xacc003884d0456) (w 0x6ec43884888457 0x182431c8a5b0e92 0x1b2c2ea863f05cf 0x156c42f834f06b6)))) (q (q (q (w 0x34e2244c6ab0566 0x286c6a280710892 0x11e423b83970426 0x7342b485d50bee) (w 0x2dfc3658cf9034e 0x22d4244882d0226 0xacc38586ab0456 0x245c00588770d2e)) (q (w 0x8ae1d2814b000e 0x17ac238826f0f79 0x329431f840716ce 0xd6c17382b306b6) (w 0x107c1ab885f069e 0x8ac2838437105a 0x245c26881df0ab6 0x3d405d80070d72))) (q (q (w 0x3d605d84b90922 0x3d448984b90175 0x1c4a640bb800e 0x77e003898881eb) (w 0x202c115c4c10215 0x262440542e7800e 0x1c6c07e8c2c8913 0x3f61b48cfb14b6)) (q (w 0x123e33084930b01 0x2012248c4bd05cd 0x12f44fb44d1822a 0x1fe22e9c2e70af7) (w 0xab4584461f9b2a 0x34641db8d410dfa 0x18145af897b1592 0x204a31ac37706da))))) (q (q (q (q (w 0x89c542461f8c3e 0x26142838437105a 0x1c4888e8f123a 0xdcc5698b74844f) (w 0x3b473644378256 0x117423180128d53 0x1c75482268d8b 0x174c05d8e270d8f)) (q (w 0x1b1c25c85d31d76 0x14c2363c5d30176 0x28e4183849b01da 0x34c2298c12511ee) (w 0x1c3e5648971076e 0x1c9609483b70935 0x2132395c4731661 0x1cbe2aa85318a62))) (q (q (w 0x18de16880ed0c6d 0x1d5c31b83070e1d 0x2b244b883b703ca 0x1cba31bc5551022) (w 0x18dc30186f30a1a 0x1aac5e288cb0d1e 0x53a31bc367123a 0x44c098470f8856)) (q (w 0x1fb438741318a0e 0x7c4413472f8256 0xb641898a3b062e 0x1cbc465868f0642) (w 0x18dc45a8131105a 0x155410183671022 0xc4e003891d0d56 0x1cbc45a81311059)))) (q (q (q (w 0x1c2aa8de11abe 0x155410185308263 0x18de69f81388a63 0x19b419f84d5047d) (w 0xb4407680d906aa 0x14c431b8473023e 0x26cc2aa82030d72 0x3662aa8307122e)) (q (w 0xedc586804f0271 0x327431f40d981b2 0x20b406c82a30c12 0x245c48e86ab06ae) (w 0x369417940d9800e 0x22d419082d9109a 0xc4c09888cb01b2 0x1c48b891d0d56))) (q (q (w 0x4c632b8d0081b3 0x156405d8e2701b1 0x24a206cc6c70ba6 0x1c06c89111a1a) (w 0x80c31a885481b3 0x382a11fc43700d2 0x6041db84a3179a 0x25ec5af8d191592)) (q (w 0x1c11f88550c0a 0x213c21b80690406 0x174c36380d900d2 0xf546eb40d98176) (w 0x6063198dd909fa 0xdc411fc4bd0ff1 0x1a3c5c086ec8627 0x1be42fb84bd1006)))))) (q (q (q (q (q (w 0x399c19fc6ab1972 0xb9c06c83670626 0xf564b5823e8627 0xf5419f89c51005) (w 0x32e425e85f90ffa 0x36417383131cce 0x60638281808627 0x18144b0848f13b1)) (q (w 0x1da42f08b08867f 0x7946a08751055a 0x604248861e83cb 0xc4c06c80bb05ce) (w 0x43419682f885cf 0xb9c40588b5038a 0xb9e00380bb01b2 0x13f41a44313897a))) (q (q (w 0xb9c18989f68693 0x2cb4237890685cf 0x3a407680f30916 0xc4e09288f71472) (w 0x141c47883a5109a 0x1c1018357105a 0x123e754891c87ab 0x20b428381131a45)) (q (w 0xb3c2a98de10e1e 0x4ac3f688f1074a 0x367c48b8dab1196 0x1c1ea88b5038a) (w 0x34341eac007091e 0x123e06c80bb05ce 0x23fc1d2831310b5 0x3641ea84fd091e)))) (q (q (q (w 0xc4e05d820305ce 0x1c643da838f1445 0x19844b08355069a 0x18141a681e50b06) (w 0xa8c6378de8891f 0xed424784918472 0x792247c6051a32 0x258429384a386ee)) (q (w 0x161c2c086611c3a 0x382468c834d091e 0x1a465188550c0a 0x156c10186b90626) (w 0x2ec06c83d50302 0x389c1ea431385ce 0x12e406a88b0891f 0xf5c5f681e481ab))) (q (q (w 0x34641da84930922 0xdb425141e58c0a 0x198470e89610a4e 0x2a040f285870b02) (w 0x18147048d1901aa 0x123c034843710aa 0x156c10186b90626 0x2ec06c83d50302)) (q (w 0x12e447a40bb85ce 0x2ee00380bb1226 0x3561598aa11099 0x2274005891d1a6e) (w 0x330448840d9800e 0x1e5c45a4181909a 0x202c06c88cb0302 0x247469b80bb0af2))))) (q (q (q (q (w 0x366003889d0016 0x53c39d87f50ff5 0x4ac19a81ed105a 0x1c44e869705f6) (w 0x60605d814b029a 0xc7c12a8ac303a1 0x69c10681d51c82 0x1d407483671736)) (q (w 0x123451c88f70722 0x232c42682d90296 0x3640a5814d0302 0x24743458d370566) (w 0x2c05d85790d2e 0x253406cc007113a 0x1c5db414d800e 0x232c3c881818176))) (q (q (w 0x36606c8007029a 0x53605d822b0045 0x213446e82cb05e5 0x796003810d065a) (w 0x54c6dd82510e1d 0x202c113812b122e 0x1c0a680d903ca 0xbc46e78cce83cb)) (q (w 0x232c19081f305b2 0x21dc05d891d03ca 0x7960a680d9000e 0x1c0f280f516dd) (w 0x31e472940f5829a 0x11cc6e087110eae 0x54c12880250e6a 0x34dc36585d51baa)))) (q (q (q (w 0x2ec2bc891d0d56 0x15b428382e50406 0x7b4196880b0256 0x3d4416827d1196) (w 0x79600380d9029a 0x1b3c1b98eb30e15 0x232c196880b03ca 0x20b413e81ed0ada)) (q (w 0x2ec34b814d01ea 0x8a206cc0d9000e 0x14ac05d40f586e6 0x12f406c414d81b2) (w 0x19cc2d78cfe83cb 0x1c1440e42278cfa 0x3a94364422981b2 0x36427e870503ca))) (q (q (w 0xd22114c2291d76 0x3643ff881313d2 0x32a2115c1e50452 0x36405d822b01ea) (w 0x8ae34b82290b96 0x1ffc40989ff06c1 0x9f611480d903ca 0x832173cca901b1)) (q (w 0xd6c1a78da31cbe 0xc4e41488f90566 0x3974189818f0521 0xb9c0828b9b034e) (w 0x15e434b822b04fa 0x3640f2814d0176 0x1841b041058452 0x8ae50087fe80c3))))))) (q (q (q (q (q (q (w 0x53c126885f1c6d 0x1efc34982d903f2 0x3754463882911f2 0x18411588991146) (w 0x3a408181150226 0x53405d8229020a 0x36425c80d903ca 0x4161b080d880c3)) (q (w 0x4144ef823f01b1 0x1fe408c841083cb 0x200c19081f31b6e 0x53406c80bb097a) (w 0x4160f2810500c2 0xdcc18082cb1935 0x2ec09582e701ea 0x7960828061029a))) (q (q (w 0x8a64cc8d0111b1 0x8a40348d011089 0x53406c84fd03ca 0x231a0f2c10500c2) (w 0x37540a781191b6e 0x2ec08281e501d2 0x36425c8061029a 0x3660e68d9a80c3)) (q (w 0x23fa082c9e71025 0x12f440389991d76 0x42e085814d89fa 0x2bb46a283c313a1) (w 0x19cc23c8477072e 0x3a43498a0483cb 0x1fa40f28cf900fa 0x202c36186c1056a)))) (q (q (q (w 0x1c005889d122e 0x287402b81a7033e 0x16841d2856f0bda 0x3a6c0c081cd0aae) (w 0x77c03080bb0216 0x23ec003c10b0972 0x226456e88b08017 0x23fa02bc8f511e6)) (q (w 0x23d444c88b1192a 0x2ee261800a80fb 0x15c1b985171441 0x151a02bc8f111fe) (w 0xfdc3a084e31c96 0x17144788c191b3a 0x2c17d83311396 0x1f202bc0570176))) (q (q (w 0x1c02b88fb0dea 0x384c5fe40579162 0x1f6342848d1b5e 0x9cc07680f31c5d) (w 0x20a42838cbd0552 0x365a085c86f153a 0x1c6c2838cbd04e6 0x21bc07880ed1052)) (q (w 0x399414e8e2e8303 0x42c03c81811cd6 0x38d447f8807035e 0x21bc00388fb00fa) (w 0x176c176407d900e 0xe4450880ed01e6 0x23fc085c1a9179e 0x1f447c82b31cfe))))) (q (q (q (q (w 0x23d40d78057118e 0x2ec40388f31132 0x23e4159810a80af 0x15c37a870111fe) (w 0x23cc44c8807035e 0x2ec00388fb11ea 0x12ec49740579162 0x2ee25d88fa80fb)) (q (w 0x32f202bc14d00ad 0x42e58189e3090e 0x15246928ddd174d 0x4640a9807b16da) (w 0x231c19286890216 0x370c47f85171876 0x20a444c886f0c66 0x23ec26188070ada))) (q (q (w 0x3322085c8f1000e 0x30ec47f8a890a1a 0x29cc46381dd0256 0x130c403810b0b8a) (w 0x23c400388fb00ae 0x10c2085c89911ea 0x201c61d88c7064a 0x23fc47c85170986)) (q (w 0x23c408586f50e02 0x15c00388fb11ea 0x332c4634057829a 0x130c0118a73100e) (w 0x362c38080570b4a 0x370c47f410b8016 0x130c011810b1b16 0x42e02b800b0e02)))) (q (q (q (w 0x140c70f89b91685 0x23e4159898509ea 0x2c343889911fe 0x8a0a6c0570216) (w 0x60602b800b0986 0x201c0d4cc3b118d 0x140c2438b3c83bf 0x77a0f2cb471116)) (q (w 0x60426181e5064a 0x362c005810b029a 0x274c68b414d8016 0x247408789168303) (w 0x53437a810b113a 0x40c3df410f8016 0xc5c0fb8a9314d2 0x1a1c19282d9032e))) (q (q (w 0x1a640f641e58046 0x7940ef88fe8453 0x23e202bc05706ce 0x1bd402b889913ce) (w 0x534085810f0986 0x1c47d84bb0016 0x1a9c1bd86d88017 0xf042d7859680af)) (q (w 0x301c373853e8217 0x53608a8afe821f 0x15a413686450bfd 0x29cc5378bfd0832) (w 0x7961bc86da83bf 0xfbc23186311a75 0x75c3a5422b8482 0x164403681fa847f)))))) (q (q (q (q (q (w 0x69434141fb8b26 0x1b418f424d8346 0x9f6003887284e7 0xa466a6809b0469) (w 0x1eba154c3d10dad 0xad62ab859b0342 0x1b6a173c83d1131 0x53a176c51b0c16)) (q (w 0x1d7a012c153004a 0x15820f1c1e3076e 0xd4469041b38366 0xd4452d431386ba) (w 0x1aac385433186ba 0x35aa1a4c6cd0d96 0x8321b0cc9300da 0x24ec62e43d184ba))) (q (q (w 0xf5628c852312ae 0x34941ebc4e507d9 0x1a7c3cc85171a0e 0x1d943ad8773070a) (w 0x13c02885848823 0x34ba20ccbf702a6 0x940a982d3009e 0x2dac5d48301060a)) (q (w 0x2ee42588804886f 0x3a46ea448f8f9e 0x138c2a18e908923 0x258c11183028927) (w 0x33cc12e86a30d42 0x112c2498b370d7e 0x1843e28a1b0b2a 0x17aa030c48f0f6e)))) (q (q (q (w 0x2d5a111c7650f7a 0x266c179448f88a2 0x2f92249c2e506be 0x36c0a444a38a32) (w 0xca42d68cac8293 0x21c048841289ab 0xbc19381f30466 0x24600388b2810f)) (q (w 0x296a119c5b118f9 0x832193c3b90f12 0x96e0d58bcf04b6 0x93227ec3730dad) (w 0x1afa126c6ab08ea 0x5c67a452b89d2 0x3472298c1a50342 0x1ac469e45c586e6))) (q (q (w 0x4400d87be8ba7 0xacc62245e1802e 0x178626085e08bef 0x1ff230fc4c10f7d) (w 0x1a3412645e18bc2 0x67c2f68574849b 0x16cc4f74631834a 0x12a231ac1a5033e)) (q (w 0x302417b43cb8796 0x67c557463790c6 0x19162b88601034a 0x1f3a32bcbef00a5) (w 0x90c322424d849a 0x174a322c1a5033e 0x21ba2e9c3f707e6 0x23a400387cf095a))))) (q (q (q (q (w 0x1a6600b801b0022 0x1a9e2c18c290b01 0x67c0d182f710c5 0x125a361c0e90d83) (w 0x1dfc43983fd1aa6 0x199c1cf84ad0f06 0x2cdc2b2856109d2 0x1b0c07982e910de)) (q (w 0x178434c888d0bae 0x1b1e2728c0c8d87 0x11bc4a5891507da 0x1804200841b19f2) (w 0x21cc3e985750baa 0x3b42568e9b074a 0x4400d824301e6 0x22340d2819f002e))) (q (q (w 0x68c17b424381d2 0x90c36046cd833e 0x3a42f086c310f6 0x90e34c886f0c66) (w 0x112c5a7826f10e5 0x152c33186a1095a 0x30242ea84ed0d7e 0x1ecc1d286cd0aea)) (q (w 0x67c31986450b76 0x1a64446886f034a 0x69600b801b0022 0x1a64137c3591119) (w 0x6c00881a510d2 0x6962f0887b002e 0xd441ae82830821 0xacc6ea8391188a)))) (q (q (q (w 0x21ac4318bb911ee 0x175c2f0855b0f66 0x1a644468243034a 0x191600b801b0022) (w 0x275c18a86531121 0x1f446db83210fa6 0x68400b80110036 0x6841ac88688343)) (q (w 0x9846078d3f023a 0x53c0aa8119009a 0x90c0d285d70bc2 0x6c0088699111a) (w 0x6863228203002e 0x6960da8ab510d9 0x6860d084bf10dd 0x90e1ac835f0c6d))) (q (q (w 0x9860d084bb10ed 0x67c00b81a30485 0x68425588768487 0x23dc41f41a18f9e) (w 0xbdc074810d100a 0x6c008819f0346 0x6c00b81a1002e 0x1a4408541a38022)) (q (w 0x21a4003826e8217 0x4413088e90346 0x5c0d080170036 0x1efa0d0c01b0022) (w 0x12b470f41a3895a 0x9be16c8ac684c3 0x283231bc5ab0525 0x175c43545b78b6e)))))))) (q (q (q (q (q (q (q (w 0x138c61f88468c8b 0x296c59a87d28ca7 0x25745068a430b42 0x198c52e80f301da) (w 0x2cdc1b182eb0cc2 0x18cc2718cf30d7e 0x130440283930732 0x57c00387c506a6)) (q (w 0xfec1f883f50346 0x1a6625f88e90342 0x3b4333895d175d 0x191459b85610816) (w 0x1a6467c87b71a26 0x57c00387c5072e 0x201425f88e90346 0xfd41fd8e1f0982))) (q (q (w 0x33e234cc1a107e2 0x6bc329ca5d0ca6 0x57c25c8d45072e 0xfec1f883f50346) (w 0x175c32946a18342 0x35141cb86a10d32 0x57c00387c50972 0x387c25f88e90346)) (q (w 0x6841f883f507f6 0x5ee059817a8ca7 0x38942ba824104ca 0x9a4120817a8aeb) (w 0x25241f185750c02 0x19143ee8a5d141a 0x3a424381170012 0x1f1426088050ca6)))) (q (q (q (w 0x12e425f88e9000e 0xe4c1cc86330406 0x387c0d1815f072e 0x6841f883f507f6) (w 0x1c474411785ca 0xe642dd8a0d097e 0x106408f8d3e82f7 0x15d62aa8155029e)) (q (w 0xabc322c5150e7d 0x190c2a484e5054a 0xa9622b8c4f0ba2 0x9e427484e50c89) (w 0x18f4321854b0a92 0x34fc0768574855f 0x2f6c20c8307164e 0x11444aa87d30aaa))) (q (q (w 0x25c1ca83930892 0x175c1a982a50fba 0x68c0af80070f8a 0xfc41fa83fb1c3e) (w 0xa9608b87b30342 0xa943218259055d 0x1c3e285d706a6 0xfc41fa81a302be)) (q (w 0x351440281a107f6 0x12fc25c84c111d2 0xfc41fa83fb1c3e 0x18cc0bd87b70342) (w 0x387c0d1815f0726 0x6841f883f507f6 0x387a08bc1170f66 0xfc41fa83fb097e))))) (q (q (q (q (w 0x3024245417b8342 0x1d1a152c4e309da 0x6dc180863d1d16 0xf94019812b0892) (w 0x19846a88b890fa2 0x33cc0d3834104ba 0x1edc2eb8b37154a 0x80c1ca8633141a)) (q (w 0xa9462787dd012e 0x201425c8d45072e 0xe4c08b88690982 0x57c00387c50732) (w 0x387c0bd88e90346 0x6841f883f507f6 0x1d1c6f08718855f 0x35b46a881b70fa2))) (q (q (w 0x15540d386a30066 0x175c59b8aa517b6 0x16ec2d787b70fa6 0x12e46a282a5055e) (w 0x1f141018e1f072e 0xe4c0bd88e9000e 0xfc41fa81a302be 0x45c43481a107f6)) (q (w 0x104470786ee82f7 0xe443e5850d06ce 0x341c1a8854706ba 0x351461f870d0566) (w 0x68c0af86330972 0xfc41fa83fb1c3e 0x1ae40bd87b30342 0xe4c50685a10d2e)))) (q (q (q (w 0x387c31983990d72 0x6841f883f507f6 0x33cc30485dc855f 0xc0c6a4850f05a6) (w 0x312c0958d03076a 0x12e42608d45100a 0x16843e982af03ba 0x387c1cc8633141a)) (q (w 0x57c0bd87b30d72 0xe4c1fa83f10346 0x182157c1a107f6 0x1edc2eb84910256) (w 0x1ecc25c8d45055e 0x387c260880502f6 0x68c0af811710d2 0xfec1c983f507e2))) (q (q (w 0xb6453140618342 0xc1c03087d0860f 0x2a9457c869d0f96 0xe6415787b70bae) (w 0x45c43481a1072e 0x1f4c2d5859680c3 0xabe1cc81d503ba 0x15840d581b101f9)) (q (w 0x57c5d082ff06de 0x1f4c3d982af0346 0x5ec17d86850c6e 0xfc41fa83fb1c3e) (w 0x19841cc81a1072a 0x16dc3db85d70cca 0x236c31983930d72 0xfd41fd8e1f00c2)))))) (q (q (q (q (q (w 0x2a941cc81a107e2 0x18446d85b70f6e 0xe641c98e1f0d72 0xfec1f883f50c66) (w 0x31643e540fd8342 0x236c2db87b701fa 0xfec70f86b900c2 0x6841c983f107ea)) (q (w 0x2a9207ec6330732 0x1a2416c86830d3a 0x16dc3db80fd0fa2 0xe64319806111b6) (w 0xfec70f83970726 0x21a40d083f107ea 0x3512030c6b9022e 0xe4c03082a50972))) (q (q (w 0xfd41fd8e1f072e 0x45c43481a107e2 0x1c25f88da80c3 0x68c0af80610f8a) (w 0xfc41fa83fb1c3e 0xd9c62a40618342 0x16440f985ca81fb 0x198c24c41178b36)) (q (w 0x1a0c26f801c82f7 0x2e6a157c557078a 0xd1a22bccc3039a 0x23ea248cce108f2) (w 0x1ac467545758b42 0x4fc0a087ce8b57 0x172e07687128b6f 0x18de5b48d5f0e69)))) (q (q (q (w 0x19162aa88111845 0x152a329ca3d1289 0x17bc2b7469989d2 0x1b0646e885a8d43) (w 0x2062361c7070ca9 0x155c46f46cd8962 0x1bb66a389568dcf 0x243a37cc4291ae1)) (q (w 0x24720d6cb85035a 0x23fc0d6872f8972 0x1d2e1af883a835b 0x1dcc06788f70709) (w 0x9ec3b1875b0e36 0x83403c83910686 0x19ac0d3895d0426 0x1d3e39788fe8687))) (q (q (w 0x1d7408f80cf029d 0x22ac1a1829d14b6 0x230c41d81131a02 0xd641ae835106be) (w 0x2e144878007128e 0xd0e0d688d90ca6 0x19b4720857d12ad 0x9ec48e846f0822)) (q (w 0x1d41c884b919f2 0xd74109820d11fe 0x44c68088ab06a2 0x230c46c835f1076) (w 0x1c4a381a706b2 0x1dec13d87188ebf 0x8342b2839f0722 0x1d7c4948b9d17ba))))) (q (q (q (q (w 0xd441ae86bf09c6 0x20ec0898d011156 0x230c0d688d906be 0x251c0d3834306b2) (w 0x194c5c2890f000e 0xe1461f872e8687 0xe4413d875b0ee6 0x22ac0d3820d11fe)) (q (w 0x44c68083430d76 0xd741a8835f1076 0xd6446181ad11b2 0x2e144878007128e) (w 0x30fc20843438ca6 0x98c48e83510d7a 0xe44106827b0972 0x4c40d388ab11fe))) (q (q (w 0x243c003894711b2 0xd6446181ad0686 0x2e144878007128e 0x108c22d41318ca6) (w 0x1cba1a1c54b0a8e 0xacc42d88ff07aa 0x2e1448788ab0562 0x230c0898d010262)) (q (w 0x243c003894706b2 0x6b446c8653170a 0x20ec1af89468263 0x2e1448780070262) (w 0x276c40c41318ca6 0xe52098c131035b 0x22c206fc04301be 0xfdc28543858972)))) (q (q (q (w 0x25c3ef43d587de 0x104625688b087ef 0x2ca22dcb0f1085 0xdc46434297852e) (w 0x194e25f800a8acb 0x176c5848257179d 0x1a14578819c8d77 0x1cbe169823e833b)) (q (w 0x36023afc517129d 0x2a9c421476b8bde 0xa5e22282968ee7 0x1bca167c1c7059d) (w 0x152c45a47779912 0x1dee27184490a9a 0x1df645685cd1085 0x1b223bfc5f11b01))) (q (q (w 0x792323c6cb0c8e 0x12b404841e58a3e 0x2ec23c8c973117e 0x1e5e31085390d1a) (w 0x3062083c1070db1 0xefc229479b8dee 0x40424544538112 0x32fa3cec3a508f2)) (q (w 0x2b7c14187a197da 0xe423d2c69f0db2 0xdcc3d5c43704b2 0xfe61fc81528f5f) (w 0xebc5fc47b1829e 0xe441ba8cbe875f 0x1e4445847b386a2 0x26a46ac47bd9182))))))) (q (q (q (q (q (q (w 0x3040bc80c48fbb 0xaa630282a882f3 0x34ba3f1c2950c5d 0x1fae2aa8bcd0832) (w 0x26722e5c0f30b95 0x204654880f3004e 0x37e240ec029073d 0x290a41ec11b0242)) (q (w 0x1c62435c11b0242 0x13ba1b5c37506d6 0x304a1f4c4f307d2 0x3642277c6930786) (w 0x106c30084db18e6 0x28ec2b781c90916 0xe9474d84790206 0x13bc1d487c50d26))) (q (q (w 0x39a279c5a10aae 0x39e16c82f3061e 0x1eec187c295063d 0xf22300c69303ee) (w 0x2ab40a2801d162a 0x237c2c9831f087a 0x28ac1a286b5002a 0x155c16c84790d06)) (q (w 0x914125801b0d26 0x21cc08180e690e7 0x155c3498479068e 0xd1e08182f681cf) (w 0xb640fb82530392 0x1f8a439c0e70036 0xbbc37285710be2 0xc7c18d868304a6)))) (q (q (q (w 0xb6406d80e10c02 0x237c21e80e70036 0x1a4c2ab88730b26 0x21de0e482f681c3) (w 0x21ee50e86ad0039 0x1a0c43d8c151719 0x18040a280e50792 0x38443b82531c7e)) (q (w 0x21cc46f8593087a 0x1a4c00a801b01ce 0x14c2070c2d90aae 0x39e0d088870c6a) (w 0x11dc75c86a10031 0x1ac18f83450d06 0x94c16c858d0792 0x39c2ab8b5118ae))) (q (q (w 0x1efa1a2c61d0d26 0x16360fc8531839a 0x1a862b989fb0725 0xd142cb81f90b1a) (w 0x1a4c073855701c2 0xe540e686a0868b 0x155c2c9859103f2 0x163634980e701c2)) (q (w 0x7342c8c0610f99 0x15ca3e6c6a10b2f 0x1a0c0e488770906 0xc7c55686e5138a) (w 0x7e446f806b0c02 0x38416c85570f9a 0x39e2c6869301ce 0x13cc25c8bf1104d))))) (q (q (q (q (w 0x4c43e7856f0bda 0x13bc1d483a51d36 0x180c07383450c36 0x39e07085570b1a) (w 0x14c43504345895a 0x21bc1a2855701c2 0xf1c60940e1868a 0x155c07380e10d26)) (q (w 0x39e0d0888681c3 0x355c1918dfd1599 0x167c2ba41a185b2 0x16842ce88f8868b) (w 0xacc44c448381c2 0x120c07085a30b42 0x153c055828a8907 0x132472e848b09fe))) (q (q (w 0x69c2b581c914d6 0xfbc21a82f708ae 0x12641e489b108de 0x167c16c811900d6) (w 0x16240d088990766 0x16842d1859d01ce 0xc7a0d0c69301c2 0x162416c81a11372)) (q (w 0x23bc241869301c2 0x4a0d0c0e10b42 0xebc06c84db0836 0x122c282816881b3) (w 0xabc26f83af8756 0xe540a28ce10922 0x11d44d8868301b2 0x1a4c0d083c7078a)))) (q (q (q (w 0x167407382d90aae 0x11d41d740d981c2 0x141c1a441a189be 0xad435b81690bf2) (w 0x68400e84410a72 0x124425484df0956 0x167c2ce814519c2 0x11d434180d901c2)) (q (w 0x5a6349855705b2 0x1f8a0d0c1cd05ed 0x166c65884410dc6 0x1a4c0a381f90952) (w 0x68608a81a0855f 0x6840d1810302d1 0x1a4c23a8683055e 0x3842ce82d90aae))) (q (q (w 0x7dc187416981b2 0xb643498253056a 0x364070859d01ce 0xb6424888770343) (w 0xabe2ab86930206 0xa2c40382e702a5 0x13ec27f854d0156 0x72424584c90a9e)) (q (w 0x167416c82f70ad6 0x46423c81690b3e 0x168c157813f013a 0x3c07085a1002a) (w 0x1acc562409d8206 0xabe16c88768517 0x23bc4248b0f11fd 0x3840b485a111fa)))))) (q (q (q (q (q (w 0x3842ce80e70516 0x155c16c868301b2 0x165c17b428b8d26 0x1674157828b03f2) (w 0xa2e16c809d01c2 0x3ae40af85030915 0x1c15a82530c56 0xa2c35686af10ee)) (q (w 0x364070859d01ce 0x155c16c868302d2 0x2c3c42b428b8d26 0xd12173c945055f) (w 0x1b2a145c0e10516 0x1a440b430f8a06 0xebe1bc8b17121a 0xe5c00c830f1092))) (q (q (w 0xbdc0e685690262 0x18a4580862b0646 0x1a4c15a82530c06 0x167407385a105b2) (w 0x2740b480d901c2 0xad614584770cf2 0x23f2187c1a705ed 0x1d40038e4106ba)) (q (w 0xe44109820d11de 0x201c47c88990566 0x168416c8579061e 0x5a4070859d0b46) (w 0xd1407085a11092 0x7242fd430f81c2 0x32640a0830e868b 0x7e42cd862f138a)))) (q (q (q (w 0x167407382d90d26 0x92c1f780d901c2 0x155c1d58345056a 0xe5c6ab830e856b) (w 0x1674073828b056a 0x3082145c09d01c2 0x92c31786b3138a 0x206215ac0e705b2)) (q (w 0x3a7c0a787f9075e 0x94c08c8b0105de 0x180c15a8ac50342 0x44c1f881f90b36) (w 0xa2c0748115021a 0x167407382d90d26 0x2740b480d901c2 0xeac1a283f307de))) (q (q (w 0x2c5c47e41a18aae 0x1c477428b91fe 0x2512145c28b056b 0xc3e453893d1bda) (w 0x23fc14583791091 0x168c2ce8603061e 0x5a406c85570b36 0x7e407085a10b3e)) (q (w 0x16ac00c41698d26 0x7e42cd81690c4e 0x155c16c81a101b2 0x50457d40d98d26) (w 0x4546ab845682d3 0x167c2ce80d90b22 0x15ba04ec09d01c2 0x40c26840d99d72))))) (q (q (q (q (w 0x6861d2877e81c3 0x13e028804f0e29 0xa2e1dd841d1b7d 0x22dc45e8b891181) (w 0x217c71a8a42861f 0x19dc3598a56868b 0x6c003824c8757 0x25c2126c0170022)) (q (w 0x22321d7cb0d196a 0x18da121c24d0486 0x3754182802500b2 0x1dda126c12b16ea) (w 0x7f220ec69d0cc2 0x22ca0fecd5516e2 0x110604888c108b6 0x115e4a7828315bd))) (q (q (w 0x39a22dcaf701cd 0x18d407344838c62 0x13462d18e228923 0x37a0a1c1430b6d) (w 0x43407040df833e 0x67e37b852e81c3 0x36620efc6f503bd 0x16414544df8222)) (q (w 0x13ce3378e2a8517 0x1ea227dc0ed1cc9 0xdbc5d4452f880a 0x45e34981168a63) (w 0x10da2a6c3a30ed5 0x271458c454f86ba 0x90c4e2456b8d1e 0x15d600985908ae7)))) (q (q (q (w 0x1a5400a81450795 0x162615684368797 0xc022c6cbc30419 0x2b9a19ec33d0676) (w 0x1be424b45978e0a 0x1f22cdc12b0e22 0x1f62558905000e 0x2b7a2cfc4291271)) (q (w 0x94a2d5c4250846 0x16de68a89c316b6 0x16da2fdc1471961 0x22a22dbc31905be) (w 0xa0c2c34601800e 0xdc442c458784f6 0x18be09288588c57 0x2562318c8f710b1))) (q (q (w 0x15fc4c7463583ba 0x4ac31587aa8d43 0x1abe03488588c57 0x1ace0958517111d) (w 0x67637d861b0339 0x251a027c04d009d 0xb74636868b145e 0x314c46b87c509b6)) (q (w 0x223404e83a91362 0x11dc1d983a50aae 0x1ad423b8c6c8d6f 0x31cc1298d9105be) (w 0x155c446869316a2 0x246a35ac54d0342 0x130440b84b91996 0x1ad446b84ad121a))))))))) (q (q (q (q (q (q (q (q (w 0x33e2371cc93128e 0x10c41c86e589ee 0x1adc46081cf18e2 0x4ac25c84771236) (w 0x153440b88d71b22 0x3a6c0d084c10d6a 0xf041de83c3121a 0x2e344fc46b58dc6)) (q (w 0x36cc2b746b799f2 0x354c04f46e38746 0x1bd626088fc813f 0x2aaa37cc2d913c1) (w 0x217c39d871b0ff6 0xae417680948e2b 0x1fec3b3815500ee 0x2dc431c87190e36))) (q (q (w 0x49c08e89eb169a 0xdcc3d7834f06b6 0xbb64088e2e812b 0x1eba04ac7150129) (w 0x49c04a46399782 0x6451340958f5e 0x1ab43cf89e5003a 0x138c364866f0cf2)) (q (w 0x18cc5a7870b0a96 0x1da43e484011aaa 0x79c01087510eb2 0x2d405c81d51a5a) (w 0x18e45bd83411356 0x30ec36786970a82 0x49c1768259169a 0x2dac4f58b710f5e)))) (q (q (q (w 0x79e2bc809506e6 0x7f439f85dd0a55 0x1a7c58b83510172 0x2d345b8857903ce) (w 0x2e64f5825906e6 0x2e43d7812310a1 0x53c3bc81548173 0xfb45a7869883cf)) (q (w 0x7f641985150a1e 0xbb627f8c3f1169 0x151a1a0c51708ad 0xebc2f344578a1a) (w 0x164a1d7c78f0f8e 0x16842ab8e9b1692 0x1f1c5c9861889ff 0xacc2eb86c70f1e))) (q (q (w 0x179e3de8595084a 0x1b3c2f383851169 0x175c50d82b3188a 0x177c3b945e78f7a) (w 0x286c6e385950e7e 0x1a7c1ae83511a9e 0x1ef42eb85e71186 0xf7c62245e78566)) (q (w 0x1b1c24246198bae 0x286c30c85950432 0x179c2eb835106ba 0x1e045ec42198f7a) (w 0xd7450d84858ec6 0x18242eb8bdb06a2 0x86440082b3173a 0x1ef462287bd0bce))))) (q (q (q (q (w 0x104445942198566 0xaf616182bc8bcf 0x331a161c669153d 0x257c18f4619837e) (w 0x113622685e68d33 0x25cc45f84b10881 0x110622688011186 0x11362d181c1010d)) (q (w 0x22c40f98619137d 0xae22088630056 0x2f404d803d0395 0x8bc6fb82bf04d2) (w 0x1ac72881c1089a 0x2f60f98cdd0b46 0x54c1c880711869 0x20041708dc506ce))) (q (q (w 0x394430c8b2310d2 0x2f445885af098e 0x1104431802b0232 0x138c176402b83e6) (w 0x293c05ec8b302fa 0x1c42d7823104d6 0x72e3c888c102a6 0x1f7c67780731485)) (q (w 0x72c14d82bf0722 0x38c4218153004a 0x7cc08c814501b6 0x80c17d89bb1002) (w 0x38e06482550056 0x60c05b804b1a7d 0x9ac07480bd02ba 0x8c45278025029e)))) (q (q (q (w 0x54c1c880710536 0x16bc10188b31d42 0x2de1b387911182 0x2dc05ec3c1021d) (w 0xb840718c991086 0x20040f984410192 0x80c17d802b1376 0x3340c140e38b5e)) (q (w 0x22cc750814f016e 0x210c1b380bd015a 0x26ec4008c9900de 0x224015820305f6) (w 0xf0c2d784ef0cfe 0x2552037c44103e6 0x3a41cd848b0ef6 0x22cc42188f7061e))) (q (q (w 0x31942a9806f028e 0xf0c2778089044e 0x20040f9844115ea 0xac10182fb1376) (w 0x11a037c7910b5e 0x11e0a780e9074e 0x18fc1b386030d31 0x175c02381190722)) (q (w 0x9a445e8def116e 0x8c46d3829b04ce 0x1bc43481bf0126 0x1a4c431824501c6) (w 0x1e4446085af03e6 0xbec01589bb1002 0x126c45940478406 0xecc1e0850d00df)))))) (q (q (q (q (q (w 0x218c314815b1ab2 0xecc03740ad8882 0x35644e0850d094e 0x393c64c81190756) (w 0x11c4e281f30b5e 0x1212037c44110c6 0x18f42af82ad0546 0x154c45b85d70c7e)) (q (w 0x22f4561810b032a 0xce403786030c36 0x1e4446080ad04a6 0x80c17d802b1376) (w 0x393c64c81190756 0x11c4e281f30b5e 0xae010844110c6 0x2b6220861b00dd))) (q (q (w 0x134443480e518d9 0x32641d5869315ea 0x27140f985af1c9e 0x2de2208863008e) (w 0xa6c15b83f70461 0x175c015863f03a6 0x1bc30180b7116e 0x1e4446085af03e6)) (q (w 0x22c405688bd008e 0x2f9471a87b08057 0x1bfc28688b50e56 0x19fc57e86f31d42) (w 0x319466881f90cee 0x169c19b861b10c6 0x230445988011162 0x11044b988bf0122)))) (q (q (q (w 0x224c10c88bd0d26 0x1cd461840478056 0x244460835f1166 0x5c2037c973117e) (w 0x6c4434820f05c2 0x38d4037802100f2 0x11c1d983c311c6 0x1a4c40083371162)) (q (w 0xac4b988b31126 0x312437940478982 0x22c2037c67908de 0x28ac3904047808e) (w 0x68445840ad84a6 0x1eec1d9806f015a 0x218c30d859d1926 0x22cc2ab84410d26))) (q (q (w 0x15ba05bc047116e 0x16841d284ff168a 0x2dc45e82b31162 0x155c01588930d26) (w 0x2832023c047116e 0x1aac38640b78836 0x11e2088046817b 0x62c0c4812f02c1)) (q (w 0x13943a18ba7084e 0x31745f28d250ec6 0xac414e83510a8e 0x22d428c83910566) (w 0x22cc04888c1070a 0x22fc44982550822 0xd9c2b9884312e6 0x22fc220802b008e))))) (q (q (q (q (w 0x2604400402b92e6 0x1cac5f283f8808f 0x146409288f7076e 0x1e4446085e712ae) (w 0xac42188b91162 0xae1c288b5008e 0x1afa023c0251a8d 0x2462748545080e)) (q (w 0x255c092872b008d 0xdbc38c40478a32 0x39628885dc81c7 0x179c45a802b0ef9) (w 0x42e091854e8057 0x340a015c3850055 0x163a087c12b1afe 0xdf4692854904b2))) (q (q (w 0xe440f28b97169a 0x75c2c6415d86f2 0x155c2ce81fa82e3 0x29320c4c68b0c36) (w 0x40c17e418b8816 0x72e61f8858832b 0x1cd20f2c11d185d 0x167429f41f994fa)) (q (w 0x7540ee86031262 0x28bc681898f0766 0x331417c41fb8256 0x284060421995e6) (w 0x89e1bf8de28143 0x1cba122c8e70055 0x4ac43e426985aa 0x806147820084d7)))) (q (q (q (w 0x18440f082770509 0x24f2140c3810502 0x2d5439f42ad800e 0x11c68f42818502) (w 0x1524692842100a2 0x54c28c8c6912ae 0x1c49f42ed804a 0x51c0a2859085fb)) (q (w 0xce657c8858861f 0xdf628d861315bd 0x13c21bfc6f5102d 0x1c48243859a4a) (w 0xe9e00389008737 0x240a1d5c13d02a1 0x103440e43b7800e 0x2eba1fbcbcf16c2))) (q (q (w 0x13a42e343f9881a 0x10462618816881b 0x23f2220cdbd10fd 0x274015844d86b2) (w 0x129e71f80ac890b 0x23ba242c4bf0909 0x27424284c78046 0x28c426184bf095e)) (q (w 0x134658787f8890b 0x1102277cb0f1099 0x110633f88e10942 0x1a1c6f986df062e) (w 0x16b443a81f30652 0xc5c220831489ff 0x16b40f983290d0e 0x151626387088883))))))) (q (q (q (q (q (q (w 0xbc424382651c35 0x12ec38485451bb6 0x1f8c1f788750652 0x2ab4470867f0cee) (w 0x12fc27f8441052a 0x151625785ad090a 0x36c5608ddb03a5 0x8bc11a805d0826)) (q (w 0x7cc07385451a9a 0x2ab4470867f1976 0x12fc27f8441052a 0x151619485ad090a) (w 0x104c144803f0115 0x55c0ac8141046a 0x32ec2a28087005e 0x10e422288e10cfe))) (q (q (w 0x13fc14a87e3155a 0x16b40f9832901ce 0xa22045c4bf0882 0x2b3411a803f017e) (w 0x21c017815702b2 0x110201fc1f301ce 0x55e25f829b1372 0xde19489ad006d)) (q (w 0xdc2a889ad0321 0xa441ca8ac103a6 0xfc0ab8d4d045e 0x7cc19480e70d0e) (w 0x10d41f7844110ea 0x16b425083c9087e 0x26a01bc06b097e 0x16b426a822f057e)))) (q (q (q (w 0x202a01fc1f30652 0x30fc424409b82a6 0x8d4038809b11de 0x122c271803f04ca) (w 0x39c1ca83b1005e 0xfbc2d681f30652 0x21a017c4bf0792 0xba01fcac3037e)) (q (w 0x2ba401f839501b6 0x19f408c80371ab2 0x30f403584a10cee 0x27042c98d3512be) (w 0xca40f984bf0116 0x16b407384850d0e 0x2fbc737402f9462 0xfe1ae8764806f))) (q (q (w 0x2eea043cb0f109d 0x2152045c1971582 0x12fc47c409b961e 0xac263844c82af) (w 0x28c4192832b02b3 0x8be1fe81fc83a7 0x7f20e9c4bf03a5 0x79c0fe42898e3e)) (q (w 0x74e25781d28523 0x56214acbb90055 0x56617284af0296 0x10421e4c00b1a4d) (w 0x121401783c906b2 0x1820acc4bf02b2 0xb6417981030116 0x18408a89e280c3))))) (q (q (q (q (w 0x306c58e40618056 0x23f2045c2d9097e 0x307404583c9897e 0x74c0ac802b00c2) (w 0x55c518802f090a 0x18625d8d8a805f 0x23f2045ce8d1461 0x29cc2578159898e)) (q (w 0xbc62d832b0b4a 0x1e520e9c4bf1462 0x2fc41ae83530f32 0xcae015869f1b46) (w 0x74c38b86330af2 0x16940308a3114e6 0x22c51b41d3805e 0x74e51e808b83a6))) (q (q (w 0x27142868d111451 0x74c0cd861b033a 0x1842d2808b08b6 0x14fa045ca31005e) (w 0x278a0cdc61d078a 0x1f84185419d8226 0x74e030802f1462 0xbc045870111f9)) (q (w 0x74c195889887fb 0x184319857905ca 0x74e1fe830b005e 0x20a451883250339) (w 0xc2c030851717ca 0x12fc0e9802b07fa 0xbc04586fb147a 0x22e16e8346805f)))) (q (q (q (w 0xc120cec50f0665 0xaa0e9c30104d2 0x141c415410d821a 0xc2e0958c1e84d3) (w 0x20b2195c0131cc5 0xd7c415433386be 0x2fc13380aa868f 0x642ba40ab818a)) (q (w 0x44c01540c5803a 0x99e00c832a8227 0xbc38b8db900c1 0x13d428180c4805f) (w 0xff674984968657 0x160028b4b12d1 0x38a197c32f0055 0x1a7452c40e386d2))) (q (q (w 0x104e374865b0823 0xbb2152c2a50055 0x1cac42082ed824a 0xbb639582ec886b) (w 0x132221ccb330055 0x169c64f443f951e 0x57628f815c8883 0x42a176c51905d9)) (q (w 0x2774015410b86e2 0xb7616e802a888b 0x126a22dc4e50a8d 0x17cc2cb44859a8e) (w 0x6f60de802a8943 0xaa178c2f10055 0xc7401542f585ea 0xbce179802a863b)))))) (q (q (q (q (q (w 0xaa192c3250055 0xbe401542f785ee 0x3ee07d802a85f3 0xaa081c1030055) (w 0x45401541098212 0xbbe177802a822b 0xaa196c32d0055 0x25bc01541c38386)) (q (w 0xc86190802a898f 0xaa191c3230055 0xb6c01542d985b2 0x7160e2802a85b7) (w 0xaa0e4c1c90055 0xb9419b41cd839a 0x73e17281ce866f 0xaa26ac9c90055))) (q (q (w 0x29bc01544ff94a2 0x1516539802a8a3f 0xaa2a7c9e30055 0x264401545519606) (w 0x16365cd802a8aeb 0xaa2c7cc1b0055 0x65c01545979812 0x167644f802a832f)) (q (w 0xaa0bbc1770055 0xb9465545a595b6 0x171e661802a8b5b 0xaa2f3ca190055) (w 0x34040154613971a 0x15b62b6802a8c33 0xaa30ec9b10055 0x2c14015465b9ab6)))) (q (q (q (w 0x1a665eb802a8d0f 0xaa312c6250055 0x36dc01540ff81fe 0x1bee6d5802a8dd3) (w 0xaa384c9cd0055 0x2e1c01541ed83da 0xea61d4802a8e2b 0xaa00fc2e5003d)) (q (w 0x124c015413b8276 0x77e0ef802a8927 0x8a119c2e50465 0x8a4015402385ca) (w 0x1c86571802a8453 0xaa183c3070055 0x9bc015472f935e 0x27604e802a84df))) (q (q (w 0xaa3acc7cd0055 0x53401540e181c2 0x1be637c802a829b 0xaa3b4cd6f0055) (w 0x22c01542198432 0x1dae55c802a8117 0x562015c1950055 0x69c17b415985ca)) (q (w 0xcec5ca85c2832b 0x2c5c6a7863f0bbe 0xb9634f824715be 0x1a2c37980bd0ddd) (w 0x10942ca873e817b 0x175c2fb8a1b0506 0x1bbe16d82f68bbf 0x6e201fc351007d))))) (q (q (q (q (w 0xc0c17581e1004e 0x5cc00441b9859a 0xd140758e6c83c3 0x1dde08c8e968ee7) (w 0x238c1b7842b0e69 0xee4161442b96ea 0xb0e0ee87f505fe 0xbfe5218d250f25)) (q (w 0x1c42c477981e6 0x1df604e82948ef7 0x4ce0ed81330605 0xe8c2f785b30add) (w 0x1dfe13681ce8747 0xd641ab82691219 0x16ec0e2857684d3 0x1e46261890a8f03))) (q (q (w 0x24020bbc10d02ed 0x464040479f897a 0xdc464383010fce 0xb2c16c87cf1192) (w 0xbe4179872f039a 0x20608681771136 0x6360c685650fcd 0xe446cf82b31211)) (q (w 0x12f4480815d121e 0xdc40c68347121a 0x226c17982d91192 0x434425808102ee) (w 0x5de605884a8103 0x3620c6c29f1b69 0x3662858b790bda 0xf3214fc3591219)))) (q (q (q (w 0x114a285c3ef0a9a 0x99c2d6839708ba 0x16cc1d2849108f2 0x15966ea88d488a7) (w 0x1fc445380091029 0x1b9608986e48b5b 0x22a2262c4c51011 0xd643f987a98012)) (q (w 0x138c23b8cf901d2 0x1124234854b098a 0x15ba3d7c4c1095a 0x1b145bc89ef0efe) (w 0x118c2d983a50f5e 0xe5c152477f88ba 0x1b1400c801d1b22 0x2082152c45d08c6))) (q (q (w 0xdfa362c7f70012 0x1f5c36284ed0f52 0xa9462980e90226 0x12442a584e30efe) (w 0x11a422484c1074a 0x13d45cc8cf8854b 0x57c3f3867d00f6 0x1c2b788091136)) (q (w 0x13041d282a50bda 0x118c23484ad0b66 0x44c415415f88ba 0x10c2a481cf0a2e) (w 0x152c27184ed19f2 0xd640e242a5895a 0x20923bfc15f0d8b 0x13b4262882b1baa)))))))) (q (q (q (q (q (q (w 0x33e407481130a96 0xc8465384ad0982 0x15dc328823706b2 0xf8422485b30efe) (w 0xb5a0afc3a502be 0x16cc1d282d78bda 0x131454b890c898b 0x11242a5854909c6)) (q (w 0x99a0afc4ad02be 0x20b23bfc47908ee 0x3a40788cf909ee 0x246a3d4c4c11016) (w 0x57c3d7c3a706b2 0x12b4231845d0efe 0x14b421547b18972 0x37540a98025009e))) (q (q (w 0x2a0c5d08d030256 0x8c419081d51196 0x7143c08651046e 0xf842d983a50f62) (w 0x132c48084c11016 0x1dfc0af84ad1a8a 0xf8625c846308ba 0xd7c215c6e51059)) (q (w 0x12b41d3891b1a8a 0x118c22e877f02be 0x1ea40aa44cb8972 0x202c44e807b0996) (w 0x11a43f48d450982 0x118c22e877f02be 0x40467c407b8972 0xf8403d415f89ee)))) (q (q (q (w 0xf8625687ae80f7 0xd7c48d44cb8972 0x10ac25c84ad074e 0x2132215c4b90996) (w 0x156c0898db10216 0xe9c48d84c11016 0x34e2296c4b9095a 0x1b961fa86518112)) (q (w 0xf5467c865b0206 0x7146f38d450a5a 0x1ec2d983a50922 0x10ac25c84ad074e) (w 0x7121eac4b907c2 0x27bc1d182cf08a6 0x16cc1ea867d08ee 0x17c02e831e859f))) (q (q (w 0xe8c6a243d587ca 0x4e21f0c6770d62 0x2404260880b00e2 0x9ca09cc4b9095a) (w 0x19dc56a427380d6 0x107403786f30c26 0x9cc1e680c30c42 0x244c09c83e50766)) (q (w 0x124404e82d9138a 0x240403d85b3074a 0x12e425683a71236 0x18d4489406f8996) (w 0xe9472483b3077a 0xb3c44e807b0b66 0x240403788cb0256 0x130425c880b095a))))) (q (q (q (q (w 0x143452f83048273 0x7746a48d030c06 0xef6095889d1226 0x1dfc1ca82dd0d05) (w 0x15341b08c930752 0x4e41f083bd0aae 0x16cc248806f1196 0x12b448084c11016)) (q (w 0x1be26582cf0972 0x4e62f881c90aed 0x77431a8dfb041d 0x69c46589130256) (w 0x1bc6f8868f0d16 0x2274256890100f6 0x130425c880b059e 0xe942d984cb0272))) (q (q (w 0x2404260867480df 0x12e4037891d095a 0x167c2bf89f480df 0x13946818a2f131e) (w 0x1d7c57c838109d2 0x22a2167c12b0a2e 0x175431982cf03f6 0xf420fdc5170bda)) (q (w 0xef60ee8ad104b2 0x7ec1e8cc97102d 0x7ee26085ed00de 0x33e4074899d0225) (w 0x27d40d3841f0efe 0x16cc319855b1902 0xe041de83e1895a 0x15e02b8adf129e)))) (q (q (q (w 0xee456b86d30585 0x31cc3bf42c38fea 0x32042ab82a50ce6 0x1bc2d9855b120a) (w 0x17b448685f10bde 0x2fd43c482c3095a 0x20ac02b85430a36 0x138c27684e909ca)) (q (w 0x2024486889b15f2 0x1bc25684c103f6 0x15e2f685ef0baa 0xb341b183530501) (w 0x2be427284e90d3e 0xa0608984d483f7 0x146c5fa88110009 0x2b7c1be83e0800b))) (q (q (w 0xd8c0fd80050f4a 0x13a4272882b0502 0x243457c84e309da 0x1bc25684c11012) (w 0x15c2f685ef0baa 0x277c16787f8800b 0x142ea86330982 0x15fc498405780de)) (q (w 0x332c6818a2f131e 0x145c02b88170256 0x16cc26085ed000a 0x1a8453d400580de) (w 0x145c0958d03145e 0x1c40b80f300af 0x30ba0fdc20304d2 0x3cc02b89051a96)))))) (q (q (q (q (w 0x2443d24057859a 0x145c2388b550503 0x34402b8809101e 0x1a7c1b183530cda) (w 0x26740748cf903f6 0x13041018781059a 0x19f46c0806f095a 0x15dc0d3856f0aa6)) (q (w 0x15e2d983a5000a 0x7741078dfb0b09 0x7ee44d890501a3 0x7ec0038c3b07a1) (w 0x15dc2a981a700ae 0xe94002856f1b02 0x1ec25685b30982 0x344407400580de))) (q (q (w 0xbb442840578ffe 0x16cc1d280d11262 0x346003806f00f6 0x1cd4395876111c5) (w 0x940f1835f06b2 0x34445088a9029e 0x1ec02b812b000e 0x15e1d284c10b66)) (q (w 0x15f42cd852b1261 0x4ac3888303033a 0x34633386610cd2 0x13a427289ab0b85) (w 0x252c0b886bf041a 0x1ffc407881703ba 0x33a42b785d501a2 0x19a433086670aa6)))) (q (q (q (w 0x1bc2d983a500ae 0x1d6a02bc0070982 0x95c30b87c106a2 0xf94038821104ee) (w 0x2a7c2c183b3076a 0x1ffc407881703ba 0x1d8438840d18c66 0x4ac68183030cd6)) (q (w 0x21040ee885082e3 0x344315817105da 0x15c0d389ef0aa6 0x1ec2d984c1074a) (w 0x15e003800500de 0x1a7426c86250d05 0x5c435f8cdf06b2 0x1adc0ea828f09c6))) (q (q (w 0x6243458d6b0efe 0x175463a83611926 0x36040d086b50262 0x15c2ab8e9b0a9a) (w 0x1ec2d983a50922 0x1c26082fb000a 0x346338877480af 0x367c486810b1095)) (w 0x15c0b8c809121e 0x15e00284ad0982 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,8892362078352114130999),(3,16979533911),(4,22541666254865),(5,1139536063473451095),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,9335092916379678318617),(17,1139537709519003701),(18,1677901829),(21,1134989028707237940),(23,2040039),(26,8375677594009993519254),(27,4685981954812808888373),(31,27448549422),(35,31133418928798801221378073),(39,47832446869511),(41,222109872152620),(43,8892362078354865594423),(48,2039904),(50,13825794191),(52,69824827088921),(55,1085493417767542880),(61,1085493418305069177),(62,139103657795686),(64,8449572657244570042420),(67,1026890542418264151),(69,11007057972),(72,563017030140936269),(74,572010482681225241),(77,1080933737946808407),(78,127008962437172),(79,123325043930958643830816797),(80,62870636581019528467644549),(85,515044717463179285298995593348),(86,631419243840500862888850063522),(88,5476443726140886604736308961148934),(90,8523726907),(91,623994324093810188260768194756),(92,38387859344250806005465113),(93,15101132920),(94,631424382291869186307911303358),(97,1035950524204638342),(98,131956026753228),(104,1148548762098712766),(106,1008868445380861993),(108,4888635187877549298316761127026844),(110,75566055071195379098886291),(111,896314743211597958),(112,81922609283096),(113,213859239911468),(114,2576175538829759720132764454305838),(115,1966243),(119,572019281995980887),(122,8560329651539981819929),(123,84119149797431),(125,84122639949876),(126,9445881521099732934719),(127,5608481308422950846488),(129,10000425012),(130,1080947477613715480),(131,110621398517234025747955790),(132,84122639835188),(133,68723167977497),(134,10268876852),(135,4685972942113311342617),(137,10537312308),(138,10000310324),(139,5030631864864080937448332884230327),(152,17047003262),(153,247725470047789063),(155,1842001386330562566),(156,8892375604548789968948),(157,76473007604735745788543028),(161,824242854582845526),(164,963853893275656326),(166,1031425481684066356),(171,16712073328),(172,8523359642335434473525),(173,9408884439712303341743),(174,8523620383),(175,8449595189539579863187),(177,69825498636367),(178,9224371956933029240979),(180,8523224525002509590663),(183,515045322516465967765447049350),(184,72846230204421058348105783),(186,684616968187600920),(187,7895778474032449904665),(188,62870636581025026227159176),(189,67625804152854),(192,38387564191840378227556383),(195,423372451913834515),(197,68727664648261),(198,508963388110790697),(202,97866467409957),(203,1121500773101920308),(204,571983915489803958286568579094),(205,8892375605649576943782),(206,53332421566486),(207,1148557009375469751),(208,1085494519158874285),(209,118207298977924),(210,486444288650149893),(212,7379517354441500712985),(214,17046683672),(217,486444291670253573),(219,10773132750418941878276),(220,17115838830308826273355775854214545417),(221,10773348927599370608644),(222,95119098552372),(225,92919806599220),(226,125905424130100),(228,125905692565556),(229,1134975282328600663),(230,125905155432500),(231,774711505958502453),(232,1026915284316102788),(233,2287643987311497232388),(239,9408979025199075967028),(240,418857307280187409),(241,463918594066161671),(242,2089231806845254059076751081005060),(243,1842020079102009364),(244,10847144912193109417993),(246,139100570230836),(252,15717548459156403866714118),(254,1837537375027994711),(255,609136019573626447386241253544),(256,1035932929870848134),(261,38083487868852574695555102),(266,8707894634869595381927),(268,1044961019980709940),(269,486445391383273513),(273,37480722248663321169739820),(275,2068961776641626276041733942878212),(276,1157564209166524468),(277,628946386297930151885490462885),(279,37783101264014814356889604),(281,616566985794377865345715175477),(285,70126220757660545743331415),(286,7932928714643804070023),(287,17531453724441157293981700),(289,17114095737),(290,138001058529332),(291,563017031214809165),(294,391847256132911129),(296,391843405828792327),(297,102266259734690),(301,463926289976598566),(303,88859811120687052333850660),(304,119861197521100),(307,981900731069595794),(308,121510396870709),(309,3800421122591674408985),(311,9408979012556504358964),(313,9076694405056833142919),(314,756658069551112232),(318,139102583545977),(320,38388007008275390846943310),(323,53332622811165),(324,37783101264014813886988292),(325,3763487110844574400551),(328,37783101264014815430647828),(329,609136625549358428175966994566),(330,8412152194057900466201),(331,16040190086),(335,138552827101237),(336,4161134609),(339,1026890540740435993),(340,572019281995743270),(341,684600475513184280),(342,1139547061273624663),(343,1116962534965837911),(346,139102583849081),(350,1085469776657268881),(354,508963386433019940),(356,572013783363805225),(363,9335137996365947961540),(364,12282388532),(365,12550823988),(366,12013690932),(369,9335160511064274591891),(370,572025879736991852),(371,1144050653183541335),(374,563003285573984281),(375,101715899752500),(376,101167016476724),(377,101167016345652),(378,828760198978109492),(379,97867541938228),(380,101166076821556),(382,1080932088410931287),(383,29319919518907463507165188),(387,9408965501757622247476),(389,117651435364375),(391,1080982120351064196),(393,4686035996908288835630),(394,855785096552431766),(398,9076653869361651695668),(400,101717107875892),(401,101717107744820),(402,136901614297140),(403,25994783133577488414113798),(405,139104328851662),(406,101716168220724),(407,136901614182452),(408,26576134190),(409,123155772317792),(411,1116994423688986677),(412,1134976932334239774),(414,3959873558),(415,4685981958110806786071),(416,572025878663061551),(417,12396716474023572766736),(418,14647106630234899947538),(419,117658214178902),(420,9335169525961855860956),(437,213859239821343),(447,16912449560),(449,743156067835764777),(450,37480279499793302372859932),(457,887298196832829572),(458,896305396087570564),(459,950348591616016516),(460,124804368744580),(461,1139537163924217958),(462,4169369527510876217373),(465,1085493419445952713),(467,1139533865389334624),(468,8560320698774203703348),(469,5638722811823526945307521947074566),(471,2555860941575939417743612761915436),(472,1026932878649892996),(475,1139536064412590180),(484,16913473660),(485,569519521387309359252769267859),(486,1035945575865442438),(490,40878466904458022450277715521817690247),(491,15053106167432971141196),(495,4058770141607484596265),(499,30829748429675369062522886),(500,1567320846489067548),(502,224306412503116),(504,923326993851793540),(506,932334193106534532),(507,1459222910895161353),(508,490930293943975942),(509,986377388634980484),(510,252566065176379990021716885508),(511,119860593524899),(516,247725469846462489),(518,314474553005990655443782287404),(520,138004615110748),(521,42540468488705584999568901700238418012),(524,463926293533237255),(526,77078097798420454123036742),(534,38387453479846891496267846),(536,55617339782623201728381015),(537,563012082741321796),(538,50779496546733699465805849),(539,279253416419729430),(540,101167016222772),(543,614085967448978313798688637076),(544,8892402627247341117606),(546,1121500773102043188),(550,16913072181),(553,596756317982457017844045479989),(555,14966071388),(557,68725987065947),(560,626470506219255790949660500104),(574,67623522172948),(577,139103590449315),(578,255044061170355068633044107268),(580,15033171992),(583,508967237811183693),(584,15369576611),(585,828760198239723572),(592,139104395993293),(593,563003285573984285),(595,5172588922933320084013672874475682),(610,1139543212245614793),(611,801733652337729588),(616,684616970737999896),(623,8449347462419258081413),(631,1008876143908749399),(632,4575211414528572620828),(633,626473528865958842727098843298),(637,29139474259987),(638,69827176546359),(639,101167352021044),(645,72846230204450200440332422),(655,136901479923764),(657,50033617788953),(663,4575211414528773963804),(664,3691372566),(669,123160269340877),(670,139653010940118),(671,1071984270166769830),(674,1153058409375260724),(679,101167351889972),(680,9076626847213594787892),(684,15436906723),(686,4501496501875354517541),(690,9150404781668655374356),(693,77380661380303427321823394),(694,140754468184116),(697,1148522920622260345),(698,990910128676118580),(701,1843224),(707,56629546967087),(708,4169243414075113938966),(709,38387564173825980791857181),(710,9150341755467491082292),(711,101167016419380),(712,131951194325124),(714,68726255394893),(715,81922609283100),(716,74960817064825511073480744),(718,8412548518521824772136),(719,69827377619015),(722,828760198978150452),(725,69827377635407),(726,9150341748869884215316),(731,4990069518815260242032003168616598),(734,9335174032860353470648),(738,69826370789398),(739,1031424931324395572),(740,13429788191944442781740),(741,1769943792292634630),(742,53332152868895),(743,240189082819664412155060797484),(744,68725986926609),(745,140204243116195),(750,37783101318059662709833774),(751,309519165702396843493268226089),(752,1335320),(755,828762947757178932),(756,15089828503946579197956),(763,563012083211083817),(765,7932955736241568268423),(767,1080994217999302828),(768,756672915240050728),(777,66498668616648500001685556),(780,100616656551988),(782,896305396288897076),(783,84122438516868),(790,1080995317645164718),(791,1134975281656963095),(792,1134975281656963092),(795,215420307215128157227577294852),(796,1134976933407678489),(797,9408979020803646873762),(802,6913040431),(803,1139548160853401820),(808,70125372315538792245436551),(809,1139547610224590935),(811,4685909896117984157740),(835,626473526762809309505466318900),(844,9408663727593414115380),(851,12027772588649064611918),(852,47832312782867),(855,1134976933407940633),(857,38387195238940656766623769),(861,572019281996062765),(864,1143983580423577650),(865,5152356036069617338078157078266064),(866,125905424130173),(867,68726725288027),(870,139652406165528),(881,70126147164360480325681288),(882,4706034073672857895523257934823556),(883,8560329707622524969126),(884,1040432130579152948),(886,2089328376747784434528494993686532),(887,102815344263220),(888,1144045712428294318),(890,16912687228),(892,7932928714642998607924),(893,125906363686964),(894,34156176249234388490338350),(897,454917440850173957),(900,9408979025202364358708),(903,207181527455547398),(904,391858252256043033),(905,216055242866692),(906,100615582810164),(907,2039894),(908,213858904293420),(909,222652312633348),(910,3318039),(911,224851335888900),(912,101167016386612),(913,222104637480989),(914,463922444504342535),(915,3252489),(916,3318025),(917,51682885181459),(918,136347965653055),(919,12349235252),(920,3318031),(922,1918587496001439842308),(923,3318037),(924,508962287793840169),(925,222105040134173),(926,62128917159965),(927,3320765255823988736044),(928,140204713058524),(929,3318043),(930,53332421566493),(932,3252517),(933,139648446742653),(934,3350821),(935,17046683744),(937,3252519),(938,140204713058477),(940,594281345004146868788713799732),(941,216057927548972),(942,14646976032994075500562),(944,574467049787510283661124100121),(945,222105241501740),(946,224854020571180),(948,100616321048628),(949,990907380232396852),(950,109957673115735),(952,90712930852872),(953,1787976883573596185),(955,1116975729239588951),(956,1967626491485306554723745086455814),(957,68177841807390),(958,69822218027972258880102425),(959,14161658060),(960,8707894637619649519668),(962,3187015),(964,3252551),(965,3318087),(967,222657145061452),(968,117658012811350),(969,217709342736460),(970,33854018585804027250196524),(971,1148557009375387855),(972,69827176439887),(973,140204713058509),(974,1031445274437066899),(975,117658012614742),(976,38388006882170751916015662),(979,1116958684795863127),(981,34088551653398),(985,4612091385279905398815),(987,1026900988382969956),(988,3285357),(991,109960961769604),(994,1134987379439861884),(997,1143994578694602878),(999,963850593599782998),(1000,819735405523927094),(1001,1035908187637710950),(1005,454893802491289620),(1006,631424986791600399434116333730),(1013,255046175609776619138863742980),(1014,56630687752199),(1015,131951059410985),(1018,30239321432071),(1021,1823973793681547270),(1026,684627416702812184),(1032,30240126738437),(1038,178125984538633),(1039,54429382639636),(1041,69825095983126),(1043,1008886589873487968),(1054,2324487928715115945988),(1059,80273342496798),(1065,240187571441019947888278757393),(1070,391843405828898823),(1071,22541934731269),(1072,4161134633),(1074,405366852517666820),(1077,1787946096174227460),(1078,454892702778163205),(1080,463893304023654407),(1084,1139548152262303761),(1088,9335174025161020473470),(1089,62127776071725),(1090,224857711657009),(1099,1031448572636463213),(1122,16912711733),(1128,62128782958640),(1133,1117012568181407864),(1137,47833453633555),(1138,51682885427219),(1140,1116972980930379896),(1141,77075810226508334890238102),(1142,250093509938992619872183500836),(1147,47830836387860),(1168,906210194052786850746367066150),(1173,441403896880578610),(1179,2089231806845364757556692634509333),(1191,69827377741886),(1192,900789752851865655),(1193,69825297276990),(1195,436896997308620825),(1197,68725987065933),(1203,51682885394454),(1204,34088551882774),(1210,29139809804293),(1211,16644251768),(1212,1253496),(1213,508963389520404559),(1214,7379517332448449306649),(1215,983064),(1217,77078097884011393944461478),(1218,140754603188444),(1219,15033639008),(1220,1253472),(1221,9335137994716479037636),(1222,1139547611097129129),(1223,572017632124526614),(1226,12215066678),(1230,30240126828564),(1232,9335178463332792926256),(1241,7583809553),(1244,1564720),(1245,833250047327371304),(1246,69825498636368),(1250,1148522920622260386),(1255,572024230469533743),(1258,950360688727212182),(1263,69824827285535),(1267,7583809577),(1269,8523276336),(1270,69822679760934),(1271,1044961022799585444),(1272,572010484829143110),(1274,33854018585810625662386222),(1275,15100739608),(1277,1044961022799282309),(1278,8523218975),(1281,34088551882790),(1283,684594975807307799),(1284,5608382224286366490648),(1285,391843405828882440),(1286,76171182117838041390874820),(1287,623994324093810174514053849224),(1288,454892702644117542),(1289,130299711848496),(1290,563012082606932016),(1291,222105241526313),(1293,62129655382057),(1295,74958714018894317625835545),(1298,69822679785510),(1302,16711860310),(1304,16711598134),(1305,30240126844950),(1306,14831853662),(1308,47830836387848),(1309,1126035161940942995),(1310,17047691390),(1311,62870636653085369849487502),(1313,218254266122244),(1314,1080989268317282413),(1315,22541666271249),(1317,10133643284),(1321,571996610207115187458072174742),(1322,609136323133165828765366542398),(1325,217707194990636),(1334,8707655931444088512657),(1336,1761310),(1338,29319956398883712532529156),(1339,69825297104947),(1340,16107044960),(1342,22542538678277),(1343,1126004372998119578),(1344,9999425558),(1348,631425893781112969947026628630),(1356,109957001453591),(1357,572010484829044787),(1358,29139004497928),(1360,3691380767),(1361,30240126844959),(1364,1071983720276877513),(1368,130299712094256),(1369,2039832),(1373,60480052420678),(1377,117657945956485),(1380,60480052568102),(1381,30238650343444),(1382,609126650177158998776142250116),(1383,13423263807),(1388,38085258778803848509489182),(1391,69827377872990),(1392,30830818381368988665061396),(1399,572025879736934494),(1404,69827377856604),(1412,572019282331623472),(1415,69827377684511),(1416,1116971880478548009),(1417,1153060609002799277),(1419,69827377872958),(1421,138553901416550),(1422,13423050877),(1423,77380661402821421431185430),(1424,8523218991),(1426,55617340012335922936791142),(1428,1116958681976946713),(1429,140754468831389),(1434,508963389318750249),(1437,62128917282893),(1440,31131979875570177766735876),(1441,9445881522749001294014),(1445,1787959290313760772),(1446,69825498669118),(1447,1837530776884428881),(1449,123315119582654135588864081),(1450,572024229798355023),(1454,53332488708127),(1456,56631627382820),(1457,4686036006804967399511),(1460,47832917008403),(1461,34088551653395),(1462,69825498669085),(1464,69822679752751),(1465,108312969494662),(1466,391851654649405465),(1468,124809201172684),(1469,4575053767648745979932),(1473,1139547059999326328),(1474,17047412862),(1477,9408965508355497582782),(1482,69827176046639),(1486,454889953395154949),(1488,47832447107091),(1489,3221610527),(1491,4132476041012858945552),(1493,1918587497101152796676),(1494,116004785676310),(1498,9150670547930928717944),(1502,572013782222954537),(1503,19042574141505591390339090),(1508,69825498677279),(1511,59380540940324),(1512,56631426293839),(1513,224305472905220),(1516,178126320082948),(1517,59380540940356),(1518,55531578957860),(1521,9408979020804250853538),(1522,68725987065885),(1523,9150125545847375052825),(1524,139652338819167),(1525,2271852729299684337490630247784454),(1526,8523595835),(1527,1824027674583752780),(1529,722987208006830026910370938884),(1530,1783495277937418316),(1532,120960709066900),(1533,74357830281905343284166742),(1535,109958746529833),(1537,30829748465705265861550086),(1541,572010482681241625),(1547,4685981960860659916841),(1554,1116958684795822135),(1555,1067478469435760772),(1557,56628540227631),(1559,2089231806845254059076751080964100),(1563,53331683303455),(1564,26391030702085),(1565,572010484828921881),(1567,53332488675359),(1568,756658070088245288),(1570,563012083211083824),(1573,3800421130838347161625),(1574,1116992771199869015),(1575,62128917282833),(1576,1139548160047939757),(1577,120960977502356),(1582,53332153073695),(1583,9335174032860353700024),(1584,138003474841748),(1585,97314363261036),(1586,9408924972109151125670),(1588,68725987041367),(1589,68725986951197),(1590,9224480049372071608498),(1592,29139004497942),(1593,9076883578784056991945),(1594,9408884439714182586569),(1595,56631627620431),(1597,463926291520200745),(1599,139105000063133),(1600,8560253110688288637014),(1601,1062977070777835684),(1602,279253417023758361),(1603,4161085457),(1605,69827377741879),(1606,1080994217999245484),(1607,572025879736934455),(1608,9335137996365948010660),(1611,572025878663061559),(1612,9408695262138332397718),(1615,8781695141207319584934),(1616,69822679760918),(1618,62129789599785),(1619,14831853648),(1623,9335137994714801275044),(1624,7932955736241568268438),(1627,9335174032860353724600),(1630,9445872508950931685538),(1638,9261310487120478986302),(1639,8523251547150365376678),(1641,9408924972660920205478),(1642,136347495612440),(1644,1139547611097506012),(1645,88859848212345678522023942),(1649,423386197889835030),(1651,131957436235919),(1654,454888304127713285),(1655,217707530518559),(1656,563012082741321764),(1660,1031445275041407124),(1661,222105577119788),(1662,391843407708020761),(1666,131957302001805),(1667,69825498677335),(1671,139652338819164),(1673,563012082606833700),(1674,1022421581367271574),(1676,69826371084375),(1677,631425591254415637752457429094),(1678,572017629976780822),(1680,38386900045993434027507756),(1681,124809335308436),(1682,6510329933),(1684,8053768216),(1685,136905304703000),(1686,30829305680793252013326340),(1689,616566985904869154411413684248),(1693,8892402627796626940069),(1695,1475820599486753849348),(1696,17531416839961858464342022),(1697,572017631654699070),(1699,31133160660864922755940356),(1703,572024230469533775),(1705,1783478785128718412),(1708,77078245444448234050519202),(1710,572025879736934462),(1711,391847256133115929),(1712,572004986935042073),(1715,9371909829592087273534),(1716,1107989974287311011),(1717,1148550411634647206),(1718,6778798125),(1720,3763541157889266212870),(1721,495452588557590569),(1723,463901001410486280),(1724,62129655373872),(1725,463901001746030614),(1726,109957673050167),(1728,1085497268072390852),(1729,98530332310453589293457414),(1731,140204712927389),(1733,16711942240),(1736,1135026966690889852),(1737,1085493417432424617),(1743,140204713058533),(1745,8523210793),(1746,81919454994457),(1750,633902378359595182179548192902),(1757,7583752239),(1765,1116958684795887703),(1766,684629060466475032),(1768,140204713124060),(1775,463924093772226582),(1778,572013783364026447),(1779,1085493418036633764),(1781,109407715909714),(1784,1112516666678870180),(1786,139103053660188),(1792,88255274419400942389723140),(1800,1085494517682479270),(1803,139104060465372),(1804,1116958684124225559),(1808,100061396803607),(1812,139104060399773),(1814,222113898569769),(1815,238716070226083844),(1816,222104905981993),(1817,38387564236863727164506116),(1818,47831507476487),(1822,222108932620341),(1823,9408884439714383716527),(1825,62129789337645),(1827,38085258954455229361668140),(1834,12027736556553242206214),(1835,47832447000584),(1836,77380587214958234605789204),(1837,1116958684124225556),(1844,4685711708043673124868),(1847,222109872562229),(1858,136352931709024),(1868,15100985398),(1869,127008962584740),(1870,67405252188283597323616392),(1873,756652568838610967),(1877,1116962534630023193),(1882,238717171281338376),(1884,125908712800453),(1885,109959686316057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2737702 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1425684c102e1 0x62672b87f882e3 0x30c1f280710b9a 0x1bc25684c101a2) (w 0x15c328855702e2 0x18841d285b300f6 0x1bc2e6817083f7 0x5c426080710312)) (q (w 0x8c43278dac8313 0x7ec100818907ca 0xbec03d84ad0ca2 0x155c33b867100ae) (w 0x6262d983a50aee 0x348a0fdc30b140d 0xfea100c0e909c6 0xecc08883e50112))) (q (q (w 0x13dc0af849b1a46 0x124440b84a30fee 0x1ec2d984c1074a 0x146433e800700ae) (w 0x53a0afc06f02e2 0x7ec0af85470402 0x379c0c48b79074a 0x5c428c84c1095a)) (q (w 0xd7c40d415f80de 0x2a0469184f70403 0x7ec0af87f910b2 0x1c6f3818916f2) (w 0xe9426084ad02e2 0x1734362885882bf 0x1c02b806f02be 0x1d8424b415f82e2)))) (q (q (q (w 0x1ec35f866302f6 0x175426088190256 0x16cc1d281310aee 0x5c40038005128e) (w 0xd4c1b181b882f7 0x20ec074811302a2 0x5ec27184ed1a46 0x251c49988190256)) (q (w 0xe942ad855702be 0x80c002806f0982 0x5460b8800700ae 0x30ba0afc47708a5) (w 0x35ac362893106aa 0x28cc13d833b03aa 0x267407680f31abe 0x1409881a7000e))) (q (q (w 0x16cc4f781c5059a 0x5c4095815100ae 0x5ec362881682f7 0x5c4003815113de) (w 0x15e2d984c100ae 0x136426e8a7f0fb9 0x205a0a8c9c50d62 0x5ee003817186b2)) (q (w 0x62626084ad1012 0x9a20dcc2ed10b5 0x95e25681fb800e 0x88415d86f107c9) (w 0x886383865f0caa 0xc5a13bc35911ad 0x29d210ac215043e 0x151c2118ba700e6))))) (q (q (q (q (w 0x13ec2a58153004a 0x2de4200829f033a 0xd432c81190c42 0x9dc4e28151042a) (w 0x19c433f81a70442 0x12442b78d810aee 0x12e425685b30c66 0x364c271805700f6)) (q (w 0x1bc12b8189074a 0x72c4864189897e 0x138c34e86bf042b 0x8861ac8d90843f) (w 0x1b9411084f71189 0x87c2b384911476 0x17bc0e3805704ee 0x1bc12b81890baa))) (q (q (w 0xe942d984ad00f6 0x886683890c843f 0x87c347813115f2 0x138c02b84ad04ee) (w 0x6242ea806f04ae 0x188422b8d58843f 0x19dc271815116f2 0x9dc27184ad1a1e)) (q (w 0x6242f7821f13de 0xe942488d9304ae 0x62602b806f0b66 0x200c10fc2ed1089) (w 0x12b41ac821484af 0x1bc1d28caf09c6 0x1b0c2ea8338842b 0x73c01d83e5087a)))) (q (q (q (w 0x2f2403d85b3074a 0x4c427184bf0312 0x9de25c806f042a 0x31b4184831114a5) (w 0xa7c2ab823b0d26 0x9dc00983cd09b6 0x142c23f806f0262 0x16cc1d2803b07ca)) (q (w 0x73c00684ad00f6 0xc6211dc189042a 0x1bcc19b867b1586 0x544009843d0876) (w 0x142c11d89c50d1e 0x73c006803b07ca 0x12b42d983a50922 0x85425f84c100f6))) (q (q (w 0xcdc0ff41518312 0x19fc38381ff8dbe 0x34ec2b7865f0ce2 0x9040d085f104ca) (w 0x12e42d983a502a2 0x85425f84c100f6 0x54625681fb0312 0x200c003821f11ad)) (q (w 0x12b426081511192 0x23620a8c05700de 0x1bc25688c91a0e 0x2b7a0c4c4e300ae) (w 0x175432a860317d2 0x138c11084e315f2 0x7ec098858c83f7 0x57442541fb8e0e)))))) (q (q (q (q (q (w 0x32bc0038131042b 0x13040c485c703f6 0x1ec25c84bf095a 0x16cc0a8848700de) (w 0x1e241984189874a 0x180c2c186a703b2 0xc1a0ecc55301a2 0x14340ec856f0822)) (q (w 0x24142a585470846 0x76604e889b121a 0xc1c34e86bf10b1 0x367c0a8847f09c6) (w 0x16320fdc5d50312 0x30fc0fd82218ace 0x4e44e284bf03b2 0x367c24385c70922))) (q (q (w 0x138c23f81510312 0x13042d984ad00de 0x1d8420e41fb874a 0x1fdc58d85470a1a) (w 0x151c28680d08477 0x141427b8b790c42 0x138c35f835f0476 0x143c3b083ae8477)) (q (w 0x151c1ae8bd1080e 0x30fc3fc88510a96 0x8ec27185530d9e 0x7ec2b781cb0c66) (w 0x271423f84e303b2 0x12441d285b30272 0x171c256809d0d1e 0x1bc0a884c1090e)))) (q (q (q (w 0x54603d81891b3e 0x23246cf825711ad 0x1bc02b8151095a 0x95a0a8c1890982) (w 0x232400388d70982 0x15e0378057095a 0x346061862101a1 0x99469d81ff0cbd)) (q (w 0x17c42b785770cfe 0xe941208d930342 0x1ec25f85b30982 0xf520c4c0570d1e) (w 0x19c1f241a184e6 0xaec0f580890532 0x27bc12981cf0c46 0xe940d0867f05be))) (q (q (w 0x2714347807b0b66 0x19e02b84910312 0x85c1f280df063d 0xe940e785b7044a) (w 0x2714347807b0b66 0x52402b84910312 0x37e26084ad00ce 0xcda068c0d10799)) (q (w 0xc7c06883e5043a 0x37c4f7867f1a2a 0x13041d280670292 0x1ec25f84ad0b66) (w 0x12440c489c50d1e 0x3441f2406780ae 0x34021803913de 0x12b42d983a500ce))))) (q (q (q (q (w 0x12440c489c500f6 0x155c253406780ae 0x16cc248818900ce 0x2012033c48100ae) (w 0x2f943fb40d182aa 0x2a6c17540df902e 0x37a0c4c29f0766 0x6241f2807102aa)) (q (w 0x1304080829f0a2e 0x69c25680e900f6 0x1bc03381310bda 0x16cc4f783a50ade) (w 0xf9403880d081bf 0x130424880df072a 0x10c1d280e900f6 0xf92068c5b313de))) (q (q (w 0x73c06880890312 0x10c09885ed0be2 0xe944f7856f034e 0x3a4037807b0b66) (w 0xa7a068c4ad00ce 0x159c0a884ad1c2e 0xd40e740df81a2 0x180c1b381191a76)) (q (w 0x145c36a86d912ce 0x16cc175866501be 0x344074805700f6 0x19c0988043034e) (w 0x32bc0b8403580de 0x10e26083a5006a 0x145c5b6872505fd 0xd644a389311072)))) (q (q (q (w 0xecc1e688e3083e 0xe408883e5053e 0x152201cc00d0042 0x5540b18d2517d6) (w 0x37e28b872b16da 0xd9c4a98d6110b1 0x20e408083990342 0x24c428b872501be)) (q (w 0x19c4074890d128e 0x10c01c83590cfe 0x3442ab8035195e 0x16cc31983a500ce) (w 0x15c037807b095a 0x10346b98764806b 0x1394274836307da 0x241444d835315f2))) (q (q (w 0x356409889f1121a 0xf941d980c3087a 0x107c639800d0076 0x71c2ea85ed0be2) (w 0x19e4237877f02be 0x27bc2b783a30ce6 0x124401a8d2319f2 0x1ec25685b3074a)) (q (w 0xd602b815100de 0x22a43f981e11071 0x180c58b8547102e 0x2a40c9844702fe) (w 0x2fa429e808500b6 0xd9c4e283e50262 0x17b41cb81a1077e 0xea433984790efe))))))) (q (q (q (q (q (q (w 0x171c4f7856f0746 0x13042488d2319f2 0x544037807b0972 0xb641d285b30272) (w 0xe62568057006a 0x251c34789c50341 0x2434015885900d2 0x12b42608491102e)) (q (w 0xe942d9813900f6 0xe402b803505b2 0x19e0a884c48087 0xd9c4e28d670261) (w 0x145c5aa87a08153 0x13a41a388310682 0x1a7c57c84e509da 0x1a3c2b781310baa))) (q (q (w 0x292c07040c38ce2 0x2a406181a1063a 0x4e403d849105de 0x27416c83a50b66) (w 0xe408980e9095a 0x10c02b803500de 0x2f9441d40a980ce 0xd9c4e28be9129e)) (q (w 0x37c44f783990342 0x45403380430152 0xb6401c81130206 0x1bc02b80350272) (w 0x16cc1d2849100f6 0x359c4a24035895a 0x12440d08367138a 0x37c409c84b91232)))) (q (q (q (w 0x12fc2568035074a 0xe62d989ef0cfe 0x235425c8c251231 0xd425684bf1216) (w 0x246401c8c4c8087 0x12fc01a890b0972 0x22c4744039895a 0x15c08a82f680af)) (q (w 0x12fc01a80390cfe 0x251201cc5b313de 0x271437540579a0e 0x19c4de894480cf) (w 0x1124324864d0086 0x27bc2bb86770072 0x12e448c84911be2 0x12b425f80351216))) (q (q (w 0xe61d285b30272 0x33e2021c0e90b59 0x11743bf8043194e 0x1304224846908c6) (w 0x12fc01a84b91232 0x1e9a021c039038a 0x19e25c891909c6 0x12b425f806f9216)) (q (w 0x12b43d3890a80f7 0x12e425f80351232 0x6844e282e68153 0x33e4339847911d2) (w 0x2a427688370226 0x1ec16c84b91232 0x12fc256890b0086 0xd409c8039039a))))) (q (q (q (q (w 0xe624883a50b66 0x12b4021cdcb1215 0xd403dc4b91232 0x2eb467c40a9897e) (w 0x44c095854709c6 0x23540548be5106e 0x2464256890b0072 0x12fc01a897f0972)) (q (w 0x138c6cf80568073 0x17b42b786770d96 0x16cc1d280391286 0xd448584b91232) (w 0x1ba01cc4ad097e 0x15e25684bf006a 0x250a01cc3590071 0x16cc1d2803905ae))) (q (q (w 0xd602b84bf006a 0xe60d388970c7d 0xcdc18d8d7711a9 0x22402f85990fde) (w 0x1c400a808500ba 0x1761ac894280af 0x15c474405f8a0e 0x17c3ce8d230222)) (q (w 0x19c401a84c1074a 0x15e2ab892f0cfe 0x1e7428285071419 0x9b40e782030b32) (w 0xf8c4f7856f0076 0x15e01a83a500ae 0xacc11087710aed 0x283402fc4c7114e)))) (q (q (q (w 0x1e7416e85050a0e 0x130401a893d074a 0xf8c02b811300e2 0x283433f805e80df) (w 0x24f41d285050a0e 0x44c03884c1006a 0x166202fc3e300ae 0xea404281a7143e)) (q (w 0x17c691875913de 0xe9424883e300de 0x44c2608815127a 0x2a7202bc03500ae) (w 0x205402b883700e2 0x22c2cc405f8982 0x1be4538093038a 0x24e0aa8173189d))) (q (q (w 0x23a415987710115 0x24c3f8808f010a 0x15c41b807100de 0xd449e84c1102a) (w 0x10c202bce8500be 0x11bc388405f8a2e 0x1bc5408cf880df 0x2054256890b0256)) (q (w 0xd7c4a1406f8982 0x44c3648837010b 0x19bc3478cf90e16 0x235416c8acd13aa) (w 0x34035806d00de 0x12e401a8491002a 0xf4c3ac40158766 0x18743098d2308f2)))))) (q (q (q (q (q (w 0xd41d28491002a 0x1a0424082f2802b 0x15a41a4808480d7 0x2354165826a80db) (w 0x1b603684ff05e2 0x229a037c73d013d 0x16842dd892f00da 0x12e4256890b006a)) (q (w 0x44c41b84c1102a 0x284c1a4406d99f2 0x24f41598c6b1286 0x21608988371232) (w 0x1e0409d8415141d 0x229a045c035074a 0xf94224808b010a 0xe940358cf900da))) (q (q (w 0x5425c8057006a 0x1ae1c182f8802b 0x31d42b7832b016d 0x24bc4a285570b42) (w 0x153c46a806b1876 0xd449e8015074a 0x130440a84b91232 0x242a035c015090e)) (q (w 0x1ae035806d895a 0x1e0409d841b141d 0x5403588a70b76 0x5602b8035074a) (w 0x1ae1a280eb03cd 0x2052033c06700d9 0xd1403740858aca 0x229c0a781e7023e)))) (q (q (q (w 0x44c41b80850642 0x130440a801501d2 0xd449e84ad1216 0x11bc6e58496802b) (w 0x5467c84ad1216 0x12b44858e1900ce 0x5674284c1102a 0x19e0f38e35026d)) (q (w 0x2f9a023c523008d 0x168450686e30766 0xd402b83a50aae 0x205474284ad1216) (w 0x2aec24a40578982 0x1be28a8607076a 0x21639280250511 0x250c42b81250a32))) (q (q (w 0x12b44858035127a 0x24bc26088151d0a 0x205400a86a900ae 0x15e256890b0982) (w 0x205400a80f3029d 0x130440a8e190982 0x23e03c81548117 0x263a045c08b00d9)) (q (w 0x3172049c5170c0a 0x255c3958d4708a2 0x22c0ce88570a32 0x24bc01a893d1d0a) (w 0x12b44858057003e 0x38642608815002a 0x130440a84ad1216 0x1aac37086c8803f))))) (q (q (q (q (w 0x22e25c889880af 0x227430085150869 0x14438f409f8116 0x3a8c24d802502a6) (w 0x151c69284e507da 0x22c44e86010e56 0x72417b4051813e 0x22746208050813f)) (q (w 0xb6439040518116 0x225402887ff1376 0x146045889d04ea 0x14602883590c01) (w 0x226402884ad1135 0x22e288845a80a3 0x226402884bf114d 0x2a602c8d4080a3))) (q (q (w 0x12a205bcb730ae1 0x30e34a847b028a 0x156501805512d1 0xf9a068c0e905ed) (w 0x15469640df80aa 0x176438f8bd280ab 0x4de2b185610052 0x23aa09cc9751cd1)) (q (w 0x13fc21c81bd061e 0xddc690413b85b2 0x35745778247016a 0x54634f835d0c0a) (w 0x10b20afc4d1102d 0x5c62d5860f0a4e 0x57e003815f1031 0x201a0c4c2bd14d9)))) (q (q (q (w 0x72e4048193895a 0x202a0afc6cf02be 0x279c02841cf8956 0x1fdc1ac81130c32) (w 0x1420ecc36706be 0x6243ea41eb8df6 0x72437d8051190e 0x1fdc1ac85f10ffa)) (q (w 0x138c209418986be 0x2cc14b817f0a6a 0x28fc063805b01fe 0x294235818f0dfe) (w 0x16541a1405b8fee 0x1af41ef40c78a96 0x15545e880c70c2e 0x1d9c15c805b1016))) (q (q (w 0xfc38c87a30f92 0x9543ea86450722 0xe1c0c4880d06be 0x204c407835906a2) (w 0xe243fe89c503b2 0xd9c0af88190d1e 0x1fdc190858e80b7 0xaf402d40c785b2)) (q (w 0x31c0288c870faa 0xe1c1b3835f06b2 0x204c0af88190ffa 0x11a469d405b83b2) (w 0x44c17b88070b4e 0x31c0288c870faa 0x27141b3835f0fee 0x57c40c861b0ffa)))))))) (q (q (q (q (q (q (q (w 0x16c16c81d91026 0x129464c405b86b2 0x3fe4388138818f 0x5260cb81490889) (w 0x57e09e800300fd 0x23220bfc4b911dd 0x2c820c4c0810646 0x22c1f6803f172a)) (q (w 0x142045c69f0ba2 0x714028418f846e 0x7261598aa0838b 0x2474465800511e1) (w 0x5a616c8168800b 0x76627e842f0f29 0x88a0fdc66514ee 0xe3c5848641080e))) (q (q (w 0x18141548ac906ee 0xc8416c843883ff 0x87656c85f6842f 0x1c415422186a2) (w 0x178c0c58bda844b 0x85c18786e8846f 0x12343be823b80a2 0x7541b382a884af)) (q (w 0x216c18786f9063a 0x18cc41f813b042e 0xc3c18e413b8d2a 0xacc1c8843906ce) (w 0x95c428813b00a2 0x4ee34a863305b2 0x161c3c2844b0771 0x6ec1058747031a)))) (q (q (q (w 0x9c12e807503fe 0xa542ad820d0422 0x63615983910676 0xc3c0a781cd01a1) (w 0x6340ea8cb10232 0x1df4428839106ce 0xc8402882b3052a 0x1234255884d0276)) (q (w 0x34631982d905f6 0x216c4268be90861 0xc940ef84bb10a2 0x212c0038857005e) (w 0x34641f885901a2 0xa5442584b51099 0x263462f80510016 0x4ee34483250b7a))) (q (q (w 0x213414a80351091 0x144003884b0956 0x34442a813b10ae 0xb8c129418d90b2) (w 0x13fc37d81bd0ab2 0x51423d85510dd2 0xc8411e8217108e 0x1c4258695031a)) (q (w 0x34442a813b10ae 0x34616c8859107e 0x9246b482430719 0x63625688f08277) (w 0x7fe08c81d51961 0x1bcc39f86031c85 0x11442a3850d0a26 0x232210bc54b0896))))) (q (q (q (q (w 0x1ac1f6423d800e 0x49c1fc406b9aa6 0x35ec63d899d023a 0x47614a81af0436) (w 0x1f4c08e84b3104d 0x1443db8805091a 0x1a441e08292823b 0xe6417d811d0b4e)) (q (w 0x2dc4c5411d8b22 0x164408e85ed0b66 0xe843df40b78732 0x47425c83b0823b) (w 0x47424887be823b 0x103c2a5411d8726 0x86e0d187ce824f 0x20fa121c5e10725))) (q (q (w 0x86c00387c505da 0x90c1c9811d104e 0x86e25f8888823b 0x4763df8393023a) (w 0x23a419b86950275 0x21bc05b84b710ce 0x12342558827052a 0x1442f0814b049e)) (q (w 0x2a05bc11d0906 0x120c3e7827d0436 0x2de3e280b7023a 0x174c1ff838b1685) (w 0x93c12486850f36 0x12ec413413b8e02 0x1f4409d87cb1876 0x1f3c13e8889131a)))) (q (q (q (w 0x16442f080b70346 0x130c46d40b78f8a 0xfd425887cf000e 0x1f1405b83f107f6) (w 0x1f4461d87ca8277 0x16442df898d0e12 0x33642d880d88437 0x12fc413821b0016)) (q (w 0x15b409d88050976 0xfec00388db0e02 0x164405b83f107ea 0x8cc329400b8f8a) (w 0x1f2c6fa874081b3 0x12ec4138c3b18e2 0x3644c687d10256 0x164400388db0016))) (q (q (w 0xfec1fa811d0732 0x20143e280b707e2 0x37d4245400b8276 0x1f3a06cc0e901e2) (w 0xfec1fa800b04c2 0x142005c0b707e2 0x7413340b78b82 0x4ee1918168823b)) (q (w 0xf2a0b4c2290ad9 0xd64249421b88f6 0x45e01781168453 0x5c205ec02f0179) (w 0x155420c4171876a 0x90e2df80508467 0x142124c2bf00a1 0x6fc028424f8582)))))) (q (q (q (q (q (w 0x6f60de8050837f 0x14212ec5b900a1 0x168c02842618b6a 0x99e2dd805084cb) (w 0x142135c5a900a1 0xca402842738b5e 0x9de15d805084eb 0x14204bc09700a1)) (q (w 0x23402840998132 0x20e0418050811b 0x142044c08900a1 0xc8402841c38386) (w 0x7be0f7805084fb 0x1420fac1f500a1 0x70402841f383e6 0x71e0e380508383))) (q (q (w 0x1420f8c1f100a1 0xcbc0284289865a 0x8b61168050851f 0x14211ac23500a1) (w 0x80c0e840518462 0x8c6101833483a3 0x2d72101c203058d 0xc8c390429389ca)) (q (w 0x12e43df429785b2 0x201417688468533 0x68c3e7800b0c3e 0x7ea005c299104e) (w 0xc0418282d304fe 0x1a7c1b984fd06ba 0x93c13b82528347 0xa6654c880683f7)))) (q (q (q (w 0x295214fc007102d 0xc5418d83670cfe 0x1a4c0f981990232 0x8f458788d68333) (w 0x444080800a854b 0x50409f800a8203 0xf0c0fa853e827f 0x7d60e187688283)) (q (w 0x9942ab81c713f5 0x4b60968e2e8553 0x42608481c305f1 0x246a0c7c24f031d) (w 0x2464127c3a709de 0x179a15cc48d0986 0x123412742bb838a 0x7cc1358234849f))) (q (q (w 0x12642148496857b 0xc8c16c8228857f 0xb06081800a8453 0x2c5a161c243196d) (w 0x2fe2163c3770c22 0x186c0a042cf9d72 0x4c0054141816e 0x2a009c01d0032)) (q (w 0x4600d8011002e 0x704052824904e1 0x17e40e08570802f 0x6e0de84fe8033) (w 0xbd200ec0fb0a9d 0x1c6c71e40a58386 0x51c37c40fb907a 0x6a0e0c27d03e2))))) (q (q (q (q (w 0x22141f6401b84fa 0x96444142718f66 0xdc409187aa85af 0xdc4091858885bb) (w 0xd540f242df9542 0xb8e267892a83cb 0x30da040c2890101 0x207c66d42e78896)) (q (w 0x1e2401383b905df 0x484677883d0ea6 0xee43a982ee85ff 0x34fc3c58a5b004e) (w 0xe444d98e3d0546 0x53c08d812105fe 0xb9c1a6835502aa 0x616269818485df))) (q (q (w 0x11a00bc5f9002d 0xbfe62e8c3f080a 0x155411983b919b5 0x23ac21c830e8603) (w 0xc1e16c827d0036 0x10da0c7c1bd031d 0x1fb4387823906de 0x349402342398256)) (q (w 0x2b434080c6808f 0x38fc2ab80190ae6 0x2b60f982650dce 0x9ac13b81ef0469) (w 0x112c28a8548818f 0x7be3a2873d073a 0x940a980ed044d 0x2b2c64281230812)))) (q (q (q (w 0x2d2c3874227859a 0x1cac39a430994b6 0xc4671883908617 0xc5640b82dd10b1) (w 0x1ed465285c90c7d 0x4b44b443198c06 0x4cc551837103ae 0x33bc188412d859a)) (q (w 0x1e4521871b06aa 0x53c0aa811b0242 0x38c18c8b8a8267 0xacc1c8835b06ce) (w 0x1dbc3dc85ea81c7 0x98c5bd83650c8a 0x180c320863f080e 0xe441b3833b1716))) (q (q (w 0xdd410b42638566 0x85e1c883670676 0x1fda18cc35d19dd 0xe42190c81706be) (w 0x1d452143198632 0x33bc0768eb500eb 0xd544ba83910266 0x85c0b9814e8267)) (q (w 0x2cea0b9c391107a 0x17dc5f9421789d2 0xfc61c828304f6 0x7f4148835d0e9a) (w 0x17a2148c2b30722 0x112c2288b4f1ae2 0x15fc2ee863e8653 0x238c106825f0a52))))))) (q (q (q (q (q (q (w 0x1d4c52181bb0e56 0xdd401285df0e92 0x38d409285230632 0xd441ae82b30722) (w 0x1e461c8a0a8633 0x238c46883ba865b 0x7740ed823f11ca 0x33ec3c583690566)) (q (w 0x13c38d41db86ba 0x33ec0ed8ba10422 0x74c159832d06ba 0x4ac159835d065a) (w 0x84c13d81e883a7 0xc0a0edc1af1422 0x54a065c2d50196 0x7a641e8cef00ea))) (q (q (w 0x5540a780791079 0x2c0ea85fa8423 0x6ec0e680c9041a 0xb6461c82f701f2) (w 0x8441c780e90ab6 0xa541b587330e8e 0x1e443540c9891a 0x2ba0ddc155029e)) (q (w 0x61c06681830a3a 0x92057c0f910d6 0x21c40578a7d03fe 0x6ec07482f7034e) (w 0x3b40f440af85b2 0xd9c064821112ea 0x30e441e40c986ba 0xac46438009148e)))) (q (q (q (w 0x30ac0f2814e819b 0xb7442a40f9859a 0x6ee16f8848830f 0x21320c3c1871025) (w 0x2342c841e585ba 0x61c46940838106 0x201c16e8848811b 0x9c20c3c4b1118e)) (q (w 0x232a0f4c3510526 0x12b40c341ff83ca 0x8462588806830f 0x180c4798c511ab1) (w 0x102c207863d17b6 0x15242a584cd09e2 0x20a428386ab0d72 0x175463180a08427))) (q (q (w 0x12a463f8083061e 0x11d4346843d0186 0x302050c6030d56 0x18b404180a7051a) (w 0x339c050821b018a 0x23cc1a687ea814f 0xd9c12a8c510722 0x141c3558b8b1ab2)) (q (w 0x5e2061c3571052 0x13843168083051a 0x339c05380a102ca 0xbbc07680f30186) (w 0x20a428382130892 0xb9c47a87e506ae 0xc1c24682fb08ea 0x2124355887901ce))))) (q (q (q (q (w 0x20e108818711f2 0xbcc2cb835f0055 0x113416c827d0382 0xb8a041c1870106) (w 0x23cc34185550596 0x3642978eb90ab2 0x23d442482ef01e2 0x123423a868d0896)) (q (w 0x151c2a485370a72 0x23e435586b90a1a 0x28617d80e7060e 0x112c42481e911f9) (w 0x29e28685491a4a 0x20d413e81130a9d 0x29c49f8be506b2 0x61c041850d0142))) (q (q (w 0x46c07d40838422 0x153a053c355029e 0x20c47840c38b2e 0x13d40094083895a) (w 0x3663cd87970e82 0x39e408834d01f1 0x3e60e2826100a1 0x212207dc4ab0105)) (q (w 0x231c47e811b8216 0x5e60e384de82cb 0x15e446382271091 0x12c440380fb095a) (w 0xb8400541c7895a 0xc3c2548c99078e 0x64a0f4c1f30d1a 0x37406242138962)))) (q (q (q (w 0xd2461385fd17f2 0x12a44e283c70016 0x1a3434b830f03d2 0x2b435584ad08ea) (w 0x316008832b01f6 0x3234120824902dd 0xf423687e50692 0x4445fc83ad0082)) (q (w 0x21e407d80ad095a 0x71c062800d0d56 0x20a400886970656 0x12b447884ad06ae) (w 0x12b447c84ad11fa 0xa6c038822c801b 0xc3c0df839102a6 0xd9c4e2830d0232))) (q (q (w 0x189c1e280bd0952 0x1a341098359001a 0x71c07d81f308ea 0x231a006c4ab0022) (w 0x23425682130376 0x3411d82130296 0x36447e400d81f6 0x12b41ac800d007b)) (q (w 0x153c30e84a8801b 0x292020c01108ea 0x1040a2800b022a 0x3416c827d0382) (w 0x2122006c68d030e 0x3410882b30266 0xd6401e84ad11f2 0x156c071403d895a)))))) (q (q (q (q (q (w 0x201c0f682951052 0x36447c84b10462 0x1a5c46388fd0d56 0x10601e800d091a) (w 0x217c1ad81730415 0xe4459a82630676 0x23e42a988f50566 0x1aac31d826f04ae)) (q (w 0xbec25888fd100e 0x11d434686cf0082 0x12b4008803d001a 0x201c35c81648083) (w 0x1eca046c0410962 0xa4c159821705ce 0x1cc439b80ae814b 0xe4414e8a1714b6))) (q (q (w 0xd7c1a880cd0192 0x201c3be88f506ba 0x15cc424848d0962 0xd7c4148113013e) (w 0x201c246829505b2 0x12b404684b1001a 0x12ac0c6803d0082 0x45c36e8984801b)) (q (w 0x127424f8cb10cfe 0x4c28180570f36 0x7cc05685390a6e 0x2fe420b86ca807b) (w 0x1aac091814f01d2 0x14e429b80130a06 0x4843bc4041801a 0x15e0aa815301da)))) (q (q (q (w 0x34299823b0105 0x1e6c01e80a08107 0xb74463835911fa 0x84c29c85370026) (w 0xf6008800d1092 0xf2046c1f319a5 0x1e6c47c403d895a 0x4cc1ac82b311fa)) (q (w 0x14e429b80131092 0xf4256800d0426 0x59402088c6807b 0x2124109803d0106) (w 0x7041af80c28083 0xf447e816504fa 0x4c020879b0426 0x10600685390a6e))) (q (q (w 0x1e4c3cd844b11f1 0x217c273886b11fa 0x3a4414814f17ca 0x152427182cf0aea) (w 0x4c200850d0a8e 0x10414a8eb91092 0x14dc109803d091a 0x634256800d0a72)) (q (w 0x4a006c00d0a66 0x9e43ca403d8a12 0x20e25688fa8083 0x1d43c940a1895e) (w 0x3a7202bc2e700ae 0x114439f40758886 0x141427b8012815b 0x30e0088252815f))))) (q (q (q (q (w 0x184a062c0111389 0x4434340c98022 0x36600884f2819b 0x77a06ec0111979) (w 0x442b540e38022 0x4460088be281f7 0x245a008c01103f5 0xd143c941178966)) (q (w 0x10e05080428243 0x2160a780ed0109 0x172091c19d09e1 0x284485892f0046) (w 0x31c46ef812280bb 0x242c0218d250a8e 0x2844858e190142 0x242c02180848247))) (q (q (w 0x33c40da822f0142 0x23ec00f89250246 0x174050890b127a 0x9942c9401f902a) (w 0x23ea021c55703e6 0x7e00f89190972 0x215c05088f71215 0x17640a883701e2)) (q (w 0xa8203dc07b11f5 0x290c38d8a5b00a6 0x396c40a40f180ee 0x3c2091c0a11216) (w 0x6bc07f407380e6 0x1c9469f40f181da 0x54c1aa834d00e6 0x24bc0788857024a)))) (q (q (q (w 0x3b4079807b0046 0x23ec0918035124a 0x2844858945003e 0xabc4a14073902a) (w 0x284485894500e6 0x3fe283874080e7 0x176039805d003e 0x31942c983cf1a45)) (q (w 0x2dc347861b03e6 0x24bc4ad8d4682df 0x126c22d83b3011a 0x1cc07680f3016e) (w 0x7c47d812300f6 0x215c67e88d5024a 0x242c02e8943102a 0x10844ab401f8142))) (q (q (w 0x13a403383ed0a92 0x116c42b801f0a8e 0x205403d80a11216 0x23ec742805d1286) (w 0x1760cc892e803f 0x261200fc979003d 0x1bdc3478b431706 0x19c3aa80c480cf)) (q (w 0x1ce21888f880cf 0x31c203dcbe51051 0x28b440388290532 0x7c261801f0142) (w 0x48e3b68be4811b 0x23604684bf003d 0xbc0c3c4bf11e9 0x6fe6e888fe8377))))))))) (q (q (q (q (q (q (q (q (w 0x4a0e3c6a50f1d 0x12fc0df41df88be 0x24e0dd85070126 0x23404984bf0531) (w 0x52c00f80a1145a 0x2341e4801e811b 0x2346c5801e811b 0xe142a3408d92fe)) (q (w 0x7c04681568127 0x23ba046c01f0976 0x7a63b681bf8142 0x7ee00f802f11e9) (w 0x7a40fd82990109 0x12fc046814b037e 0x7c25f88f1003e 0x25fc00f84bf11f2))) (q (q (w 0x2364ca8802810b 0x21600f84bb0109 0x2860508a2d003d 0x6fe34482750d35) (w 0x28400f84bf12f9 0x7a4518801e83d3 0x7c0428243037e 0x6fc38083c8837f)) (q (w 0x12120dfc01f010a 0x116c0a780f301da 0x7a628b8d0709d2 0x7a0dfc359037d) (w 0x1c0459541fb8376 0x84604285ed003e 0x4e608f81290271 0x12fc47982111051)))) (q (q (q (w 0x4e40f44211803e 0x20a40788e588273 0x21438084bf0422 0x6fc1ab81fb003e) (w 0x6fc00f81390792 0x7a078c0a103f6 0x28f4078806180c2 0x13a437640f1803e)) (q (w 0x23f42a3897518d2 0x31c4354882901fe 0x12fc42482990a32 0x2840dd81bf0296) (w 0x18400f808501e2 0x201c01a880c803f 0x7e00f897e80c3 0x1b52042c2591c85))) (q (q (w 0x10a050c60b0a36 0x5743fc40f18d26 0x4e61cd893081ff 0x160a0dfc2251071) (w 0x251a054c5810152 0x57442241e9800e 0x1f449841fb9196 0x232400688d880fb)) (q (w 0x84e0ae88588423 0x86e499800d1209 0x8964a3800d1219 0x41a03ec07d1225) (w 0x216a083c7c317ea 0x2472113c84b001a 0x24da116c901001a 0x9a43a0422f859a))))) (q (q (q (q (w 0x906003891a8477 0x202a11ec23d11ad 0x92625580ff81fe 0x94e404800d1032) (w 0x233c4648aa91199 0x10c4274255918e 0x15450140438d26 0x4dc29283aa80ab)) (q (w 0x6d43348a770dfa 0xc000886d034a 0x13602681548007 0x53a09bc55d05d5) (w 0x9cc64f404d809a 0x60c0258152834b 0x2e14487418390d6 0x554026815e836b))) (q (q (w 0x12b409c415f829e 0x180c12a804311ea 0x95e3528b4e8087 0x88c01b8b530c79) (w 0x18f212cc0b50eca 0x10c12c8451024e 0x7cc4224043803e 0x212c0d28848824f)) (q (w 0x6963018851024e 0xdc36a82570a91 0x69405a848f0eca 0x7c05c815d0086) (w 0xdcc06f8a24806f 0x23cc25989108087 0x37e12a80f11206 0xfa422a84d70f1d)))) (q (q (q (w 0x1b4c36881370c86 0x26cc16880d701a6 0xd5c0af813d056e 0x53c305871d0e52) (w 0xc43540d3809a 0x53c06f80d306f2 0x180c38e834d00fa 0x12ac47840038c16)) (q (w 0xf04093853e81a7 0x3c642580d304e6 0x176409b844f038d 0x35c31f86411c02) (w 0x4f415b807705a2 0x53c38e872902be 0x11f203bc04d02aa 0xde443586d7004e))) (q (q (w 0x1d240a7815500ee 0x35e25680d280ef 0xc03b41279096 0x1d8c52d87ad0086) (w 0xe01b834d0eca 0x58202ac37300a9 0x60403bc1830a4a 0xde41a682e914b6)) (q (w 0x1d0c38d80f101be 0xd5c01b807d1cde 0xc07980ed00aa 0xde403b86da80ab) (w 0x1c6c30180b5024e 0x2d43b18a5b0e86 0x3cc07680550c06 0xe1ab80370006)))))) (q (q (q (q (q (w 0x7c01bc2dd044d 0x82c4d9815e80ab 0x1de3b1871d0e52 0x37e494800d1205) (w 0x14400c80c50261 0xa6c06f82650aae 0xb2c18f83670722 0xa4175881f0ac6)) (q (w 0x1c403b80a7004e 0x53c0aa804d0232 0xd34108869303e6 0x7c10d8055003e) (w 0x6600f8003044a 0x146154879d0015 0x1e3c28981850a8d 0x12c0288903091e))) (q (q (w 0x1c6c435804902a6 0xb9c3b18a5b1c8e 0x361c4808227069a 0x34477882b0a0e) (w 0x6407980ed036a 0xc10d822506ae 0xa8c5904003803e 0x645d182268033)) (q (w 0xe00f80030546 0x660ae8a711095 0x12647c81171211 0xd340218b710721) (w 0x12cc426404386e6 0x191c27c803c8097 0x7cc0cd8441199a 0xde425988cb105a)))) (q (q (q (w 0x246a01ec26b0096 0xd5c069803d0966 0x191c32e403d8092 0x1ab442589fd0536) (w 0x1c145fd84a10026 0x14040f9869308ce 0x243441588c91202 0x9ac021803d11de)) (q (w 0xd5c00c807d0092 0x344a0403d8006 0x345c240439212 0x8ec4874049803e) (w 0xf411280430092 0x902001c003003e 0x2174696403d8972 0x3cc0768a3306de))) (q (q (w 0x12e570812b1abe 0x148c28c82e70125 0x1461ab893f10b2 0x504057810102dd) (w 0xf202ac1f31c22 0x12c11e805500a2 0x1abc4a38357037e 0x1234003813902b2)) (q (w 0xe1aa801f0006 0x2122025cc0b1091 0x156069805182ba 0x15203bc46503bd) (w 0x345c28055895a 0x69c74d407d803e 0x34e3ed899d1206 0x56410a84b91201))))) (q (q (q (q (w 0x7c03e81390046 0x3cc096822681e3 0x34e00f802301a6 0x7c1598133044d) (w 0x34c46481111212 0xc0788023121e 0x7c03e813902b2 0x34e318890c8047)) (q (w 0x15a078c6af1219 0x216429185191a4a 0xc06980f301da 0x15e03e8023121a) (w 0xda40768355047d 0x4ac6af814f1466 0xe3c0ed40d392ea 0x13ec38d87570622))) (q (q (w 0x24fc01a8927035e 0x38d44ba80d300ae 0x243409c81590006 0xf400f807d0046) (w 0x4e40ac8023121a 0xc02001c01f00fa 0x57453840238f0e 0xf600f800d170a)) (q (w 0xf400f80070429 0xd541a6822e80af 0x1f607382cd1856 0x2c06281f11931) (w 0x37c165879d18a2 0x9c0148b6105d6 0x46442580a70042 0x23bc0a78155009a)))) (q (q (q (w 0x1c48786ab0a0e 0x1dc0d04021803e 0x314005868108ee 0x1e7400b817919f2) (w 0x1a3c2838267074a 0x1d440114017812e 0x5c48182330b96 0x84074822705ce)) (q (w 0x23bc03e88790fce 0x7c003890f0d56 0x243c28387411212 0x1f411e8007037e) (w 0xf402b801f06ae 0x2ac41a440178006 0xd541a6820b0506 0x242415981330722))) (q (q (w 0x6fc283890f0e82 0x12403e8357000e 0x15c00f85410d2e 0x35c00bc003002e) (w 0x8e0bf83a68043 0x8400f8007003e 0x861098017802e 0x3c2013c04710b1)) (q (w 0x8448d88fd0966 0x14640134021802e 0x894014c859004f 0x7c00180170042) (w 0xc25c891a8007 0xe1ac801711fa 0x5e477800d11fd 0xf5a010c2671905))))))) (q (q (q (q (q (q (w 0x4a41dd403d89d2 0x14842388823092a 0xbb4424404787d6 0xc25988068093) (w 0x340ae8818809b 0xc026880b003e 0x13600188090ff2 0x5ea02bc4d1053d)) (q (w 0xe026801f0006 0xa026c4c111dd 0x130400140779312 0x25e258821480fb) (w 0x7c03e80170006 0x48c414407780ee 0x2144345898280fb 0x1bd2053c85b1092))) (q (q (w 0xc00f8077000e 0xad437a400386b2 0x313200fc4b10982 0xc08684c30e2a) (w 0x12c400f89890f22 0x7c31c8816803f 0x5740684077844a 0x205c03b88d701a7)) (q (w 0x1de0018225003e 0x346413e858b0125 0x24fc302806f0862 0x27409c88fd006a) (w 0x205c28b8c3b047a 0xc03b848d003e 0x3b601a88fc81cf 0x8f404e80290271)))) (q (q (q (w 0x37c433b80fc8053 0x99c4f786370126 0x9411c819d074a 0x78c6ef814f11fa) (w 0x3b438680e7128e 0x1dc09585410d2e 0xc0e2801f102e 0x4e474d84c881cf)) (q (w 0x150434b81c501ce 0xc00f8077091a 0xb1419482d681cf 0x7bc0d3836f16f6) (w 0xcf401287f5033a 0x53c07482f90722 0x4ac07382b30462 0x7c40b869705f6))) (q (q (w 0xc076893f00ee 0x205c03b848d0052 0x38ca014c003003e 0x2dd45b5830500b2) (w 0xcb409583730b8a 0x12e447e40778566 0x72a014c0291236 0x39e00f8029000e)) (q (w 0x31fc04ac0951051 0x98464880050cee 0x39c0e284ab0bda 0x1c00b82fb001a) (w 0x1600184ad0052 0x23c4385856d0129 0x1c00b800d0d2e 0x142558003095a))))) (q (q (q (q (w 0xb02002c0e70052 0x9f40e082bb029a 0x14463800305b2 0xb744254005895a) (w 0xa400280e7000e 0x39e00181ea812b 0x1404a81eb0479 0x7c0c940058006)) (q (w 0x12b40258016812b 0xa404a80d7000e 0x1c06980168097 0x12b425588c711e2) (w 0xa4025801f0326 0x214111404b8006 0x32946d18b0908a2 0x21630282b3016a))) (q (q (w 0x132204ac1771011 0x7c34b804b006a 0x12c04a40d38a82 0x25600f8029000e) (w 0x156c04e80850271 0x12c00280d31212 0x2160018029000e 0x12c04280950479)) (q (w 0xdbc42f8308810b 0xe44415833b06b6 0x8c415981ed0fea 0xbec00388090d2e) (w 0x34c48480958006 0xa4003801f000a 0x68400540d78096 0x31fc17b81cd0ad2)))) (q (q (q (w 0xb6428381130f3a 0x832076c003074a 0x9ec30485530072 0x5cc01cc20b166a) (w 0x3b4415835b10be 0x268422482b5074a 0xacc1c8833b06ce 0x1c487868f0d56)) (q (w 0x35c11e809d0272 0x140698909010a 0x7c01480071012 0x12c01180030096) (w 0x23ea002c029000e 0xc0028015802a 0x1e4a011c4af003f 0x7a014c7730e8a))) (q (q (w 0x144bf404b8792 0x2160d488f0800b 0x28b400284bf01ce 0x34e00f84bb0046) (w 0x1c042d885450109 0x35e00184bb006a 0x28c419284bf00e5 0x61c00186b30a2e)) (q (w 0x35c25d8d8b005e 0x8c516800501a6 0x23fa002c04b003e 0x2202011c0351b3e) (w 0xc147825d097e 0x12fc5ff88f880e7 0x231a011c0730046 0xc25f88ff01c6)))))) (q (q (q (q (q (w 0x7c02580050046 0xc0408808800b 0x7c2588248803f 0x8e64b8004803f) (w 0x12f40ba404b803e 0x7e00f804b0912 0x12e04b84b10f3d 0x27b410682cb0329)) (q (w 0xd44020879503ae 0xdcc58b82c906ba 0x12f415c40418006 0x73a011c04b0046) (w 0x12e40480051412 0x149c1af8dcd0081 0xdcc0028633129e 0xdcc08280030096))) (q (q (w 0x5a00fc01f0046 0x7c07b80238982 0x17344c340419312 0x1046948857097a) (w 0x2024155880a8083 0x205400f8819001a 0x7e02089f70082 0xd400b895111e1)) (q (w 0x12b447c4041800a 0x106020804b9212 0x23c417280a101c9 0x175417240738d3e) (w 0xdec1c080730042 0x146ae860515de 0x23c2010c003038a 0x3202039c4ad0172)))) (q (q (q (w 0x8403988ef04ce 0xc02081c50ab6 0x8416f82268043 0x79400f40218082) (w 0x1ce08582268083 0x2132010c021003d 0x20600289df192e 0x71407c86ef0021)) (q (w 0x37c458f40118006 0x250438683a504ce 0x15f4336801111f2 0xafc0ea850d0516) (w 0x11cc5d0872b11c6 0x1c4128873505aa 0x54c012824d01d2 0x71435c835f029e))) (q (q (w 0x84040812b000a 0x122008c003003e 0xfc0fe4081806a 0x4401080051b76) (w 0x12ac47740118082 0x1061b8824c8043 0x12e408d409786be 0x5400f8011000a)) (q (w 0x167c19340118006 0x23d45de8da306a2 0x2863fa835d002e 0x368c1a881d91915) (w 0xd7400b80b98d3e 0x1401a80a10af2 0x12b42bc80a081a7 0x10c484835d0172))))) (q (q (q (q (w 0x89a050c00501a6 0x28415981c913d6 0x8601088f08143 0x28600f80a10021) (w 0x2e8447182bf1b05 0x4ac3c48a4308e6 0x9471a835d14b6 0x2e6095853106a2)) (q (w 0x4400f80a1000a 0x7e00181f88023 0x4600180110029 0x2022050c0e70119) (w 0x842069c0030312 0x3fc40c40d783f6 0x35c069800d0646 0xc14b40e58006))) (q (q (w 0x5140a3880481db 0x534076805b063a 0x35c16c869501ca 0x12ac00180d3000a) (w 0x232069c01101a6 0x65410640e58022 0xc840ea82b30226 0xb6405086b91932)) (q (w 0x3c6001800500b6 0xd4439f83750ff1 0xacc1ae8391042e 0x4640ce80050142) (w 0x2d8c037881901e2 0x3b4030880f1026 0xc002809d0ab6 0x34c00880e50912)))) (q (q (q (w 0x1be2a0898880c3 0x35a030c57b00c1 0x87c00240a18022 0x4403088cb0142) (w 0x2840088e988143 0x5c02880208143 0x85c32b4051806a 0x24146ae8aef06ba)) (q (w 0x1425c84ad1202 0x2fba069c003013a 0x2bbc1ae8053048e 0x23d40108d5d0c0a) (w 0x274002869f01a6 0x29442540218006 0x5c25c84ad1202 0x14028804b0042))) (q (q (w 0x12010c0a101ce 0x12e03080210102 0x12c176829110a9 0x2840738021000a) (w 0xc2a025c00300c2 0xa6428688f7004a 0x23fc37f80fb1092 0x52c01a88f11d76)) (q (w 0x44c16c809f02da 0x2152028c0031c6a 0x206034885102a2 0x83413d83190415) (w 0xe441a882f7034e 0x1440408a790566 0xb6404e835d0096 0x18400880a101ce)))))))) (q (q (q (q (q (q (w 0xc08980050042 0x1401a8b1c8097 0x1441af883480a3 0xe9401c4051800a) (w 0x20c41a881510632 0xacc1af83911052 0x39c04e835d00a2 0x2840258003000a)) (q (w 0x5401080610022 0x5638b80118006 0x862010cab30021 0x44147825d038a) (w 0x2b3c18240398006 0x8401a81dd0256 0x440dd80150072 0x12e01f803c806b))) (q (q (w 0x12c2a5803f169d 0xed44f38c6906de 0x12fc47c88f11896 0xe400880050976) (w 0x5601a80150042 0xe41598aa110a1 0x440178015125a 0x28c40084015806a)) (q (w 0x12fc0084015802a 0xb642c78b1c8043 0x5400883250042 0xbc2002c003000a) (w 0xc17a40118006 0x8600182f2802b 0xbe201ac00305ed 0xc08940398006)))) (q (q (q (w 0x186001810280a3 0x6da040c0030229 0xc16c409d8006 0x28600182da813f) (w 0x147a052c00309fd 0xc12240d38006 0x396001875c81af 0x1cd2073c003177d)) (q (w 0xc5d540f18006 0x3e6001829481e7 0x65a07dc0030b1d 0xc2ce40fd8006) (w 0x406001843881ff 0x322081c0030b49 0xc2b640c98006 0x33600180cc820b))) (q (q (w 0x153a088c0030d31 0xc07141138006 0x456001816881c7 0x9ba08bc0030e5d) (w 0xc070411b8006 0x48e001876881c3 0xaa093c0030ed5 0xc086402b8006)) (q (w 0x4a60018322821b 0xa3a096c0030649 0xc14441338006 0x4f60018148826f) (w 0x4ea068c00301a1 0xc0e1413b8006 0x516001827c8283 0x4220a3c0030379))))) (q (q (q (q (w 0xc11441098006 0x76001801c8293 0x63a00dc0030035 0xc0e0414d8006) (w 0x57600181f482b3 0xa420afc0030631 0x28406140038006 0x45c080800a8143)) (q (w 0x184040800a82c3 0x2040a0801482d3 0x2c030811282df 0x27c0a2815902de) (w 0x5660c6890080c3 0x50401c40198032 0xe608b800b0102 0x205400c800712ed))) (q (q (w 0x45e00c837f000e 0x30ec08b8c970031 0x28407d41418032 0x28613580c7029a) (w 0x2052063c00706fd 0x3ea0a6c0c712f2 0x4dc4668173813e 0x10342a34175800a)) (q (w 0x253c56f836d1ada 0x20320bbc5170aaa 0x2f940bb882f02ea 0x2a0bac0050a2e) (w 0x7609d815d003a 0x1409b891f119a 0x28404c88c682bb 0x4dc0b98137119e)))) (q (q (q (w 0x28608988248133 0x264496801d11a5 0x145c5f2810d0142 0x16c18b401d826e) (w 0x7cc349809f028a 0x5d400e880f1006 0x23540768814803b 0x50400c8117003a)) (q (w 0x26603480d0803b 0x8d2050c48d047a 0xe436580890c9e 0xe206ec0b701ba) (w 0x37413b82350112 0x12340a584c9016e 0x2260a2801b019a 0xe60a281f10071))) (q (q (w 0xe468384e30111 0x235400c87770032 0x504050893d1286 0x2e9a00ec019003a) (w 0x341c2a4808b09ca 0x6428b80910f32 0x7600e80898d3e 0x30ec00c408b9566)) (q (w 0x6461d808a8123 0x90c2618d328117 0x212050cd2b0266 0xf241618689097e) (w 0x2840ab80190266 0x231a050c01d0116 0x12fc09980fb013e 0x6428b84bf00f6)))))) (q (q (q (q (w 0x7604580a1003a 0x12542bf825b01cd 0x11c45a68d1905c6 0x24a03dc5550a2e) (w 0x290a045cd250242 0x1ec083879519da 0x349404586a51a32 0x1cac5f681631a0e)) (q (w 0x145c4938da31c6a 0x2c441c8407b800a 0x4c63083dd08c2 0x17d41158e2918fe) (w 0xf92049c5070d9e 0x314c2378bb51bd6 0x744022803b024e 0x141c00385170126))) (q (q (w 0x1c2bc872d000a 0x31fa049c09f006a 0x24c32583db18c2 0x1fc2049c1050a0e) (w 0x4c1ee81e108c2 0x1b2c3568c610a8e 0x145c36785f50456 0xa1c01440a1800e)) (q (w 0x744093846f1bca 0x142bc85170142 0x2861ed8c608053 0x284365864b0d91) (w 0xa628b8a350052 0x2861bb836d14b5 0x24c41b80290069 0x296a014c09f000e)))) (q (q (q (w 0x2841ad834f10c2 0x20dc049c77306b6 0xa6003802900a2 0x314c2f98c730239) (w 0x1140938c7f1a46 0x169c34981d101b2 0x1404f80350a0e 0x31cc21f8012808b)) (q (w 0x38a463f86770cf2 0x1a4c28380450bea 0x52c2468029125e 0x1c049883700a2) (w 0x1c46a84c90032 0x640a5848d00f6 0x45c61d807b055a 0xa6044801d0032))) (q (w 0xbec04240459566 0x4b4089407b8032 0x2c4c0e880d2810b 0x231c0428081090e) (w 0x23f447c80050e02 0x7402284bf00f6 0xec0890052 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,4612194978517433524249),(2,229),(3,16979533911),(4,22541666254865),(5,9798992004),(6,17114521721),(8,12349489316),(9,14631420108),(10,101167016476820),(11,109959619485782),(12,15033426006),(13,12282339368),(14,123153826054241),(15,1512804166224595533830),(16,12349489300),(17,84121096233046),(18,1677901829),(19,76166901892176011747123225),(21,138548465418364),(23,2040039),(26,11946721428),(27,567520079273975833),(28,12282290216),(30,1837537373954220110),(31,27448549422),(32,391843406231601177),(33,1080933187922559062),(35,12027849149292504342553),(36,900788651461107737),(37,563003285977022510),(38,14362550358),(39,47832446869511),(40,1286293),(41,222109872152620),(42,1761407),(43,684616970469564440),(45,7047480478460130828312),(46,5030493198953113545932124851986472),(47,55617339782623201728405591),(48,14429904936),(50,13825794191),(51,9408979024653212639352),(52,69824827088921),(53,1967628967365717279495651229671449),(54,136352931709014),(55,1843353),(57,4649142523054453612569),(58,8228180198765087563912),(59,4685981949312566108185),(62,900805695770468439),(65,16644759672),(66,16711606420),(67,1026890542418264151),(69,2515258979633506063075894200836114),(70,12214255640),(71,22541666254853),(72,1008876142029365273),(74,76472453981702514385805353),(75,562997785868361753),(76,824228559119376409),(77,1080933737946808407),(78,1315075283132653572),(79,1499315),(82,12349530276),(83,8892348548311711268894),(84,272377942098461814094416937000),(85,515044717463179285298995593348),(86,279803768650400364607071174700),(87,14832746653),(88,5476443726140886604736308961148934),(90,8523726907),(92,562997785868443673),(93,15101132920),(94,77077876509571710413684926),(97,12483674284),(98,140200551833772),(99,68177841807384),(100,990907380232937606),(101,30239120072723),(104,100613635686425),(105,16711606436),(106,1008868445380861993),(107,16845832340),(111,1026889992394014806),(112,10000318488),(113,140204713124023),(114,1787960941527588882),(118,1499289),(119,572019281995980887),(120,126112335646474244),(121,126113435359428612),(122,8560329651539981819929),(123,84119149797431),(124,1026874047126118425),(126,136901949841543),(127,1026922426577371176),(128,12349489285),(129,101167016476825),(132,101165338501160),(133,68723167977497),(134,1253525),(135,4685972942113311342617),(136,1148518521434742934),(137,12349530260),(138,16980582557),(141,1148557008368713911),(145,12282265753),(147,120960373563525),(148,12416639129),(150,16711622839),(152,17047003262),(153,16711622696),(155,12416393256),(156,1035945570361876582),(157,127005875183751),(158,9187442423493500797077),(159,100615582834820),(160,1117015861413814327),(161,824242854582845526),(162,12416639016),(163,11611185192),(164,12282175613),(166,136347764056088),(168,572025879736934487),(172,15033172054),(173,9408884439712303341743),(174,689106824792031272),(175,37783101218960677215133721),(176,12349489286),(177,69825498636367),(178,138551888363545),(180,1220742),(183,101167016222760),(184,572025879065714767),(185,12349530269),(191,15101247574),(197,68727664648261),(204,69822255308792517060386856),(207,1148557009375469751),(209,4686036006255144132630),(214,17046683672),(217,486444291670253573),(220,9371513511723487911961),(221,2039910),(232,1026915284114505769),(233,4612194973017727901721),(241,463918594066161671),(243,1842020079102009364),(244,1143983582907146327),(248,100616522227752),(249,127005875298344),(255,123157516910617),(256,10470006814),(257,1080961229026328617),(261,38083487868852574695555102),(264,819724409534857270),(270,20937876514617858037030157875247652894),(271,6715177846115850960921),(272,2555893129225812748658708249387038),(278,1008875593884500054),(283,563017030543646797),(286,963870384137904182),(288,1008874494372872279),(294,391847256132911129),(295,1008876143640313943),(297,83571004588056),(303,88859811120687052333850660),(309,132506789404712),(320,38388007008275390846943310),(325,3763487110844574400551),(329,68725987041311),(335,684615321202122776),(338,64684246536249170092015647),(339,1026890540740435993),(341,684600475513184280),(346,139102583849081),(350,72846303856306410151280680),(351,47834259382294),(355,69827377815599),(356,572013783363805225),(374,563003285573984281),(382,1080932088410931287),(383,463924093771833369),(393,4686035996908288835630),(394,138548666662967),(405,139104328851662),(408,26576134190),(409,123155772317792),(415,4685981958110806786071),(418,14647106630234899947538),(420,9335169525961855860956),(447,16912449560),(462,4169369527510876217373),(475,1139536064412590180),(499,30829748429675369062522886),(507,1459222910895161353),(510,252566065176379990021716885508),(536,55617339782623201728381015),(537,563012082741321796),(543,614085967448978313798688637076),(580,15033171992),(664,3691372566),(669,123160269340877),(684,15436906723),(697,1148522920622260345),(701,1843224),(714,68726255394893),(738,69826370789398),(742,53332152868895),(743,240189082819664412155060797484),(744,68725986926609),(767,1080994217999302828),(791,1134975281656963095),(802,6913040431),(861,572019281996062765),(864,1143983580423577650),(867,68726725288027),(870,139652406165528),(894,34156176249234388490338350),(897,454917440850173957),(904,391858252256043033),(905,216055242866692),(907,2039894),(908,213858904293420),(909,222652312633348),(911,224851335888900),(913,222104637480989),(915,3252489),(917,51682885181459),(920,3318031),(924,508962287793840169),(925,222105040134173),(927,3320765255823988736044),(930,53332421566493),(933,139648446742653),(935,17046683744),(937,3252519),(941,216057927548972),(945,222105241501740),(946,224854020571180),(957,68177841807390),(959,14161658060),(970,33854018585804027250196524),(979,1116958684795863127),(985,4612091385279905398815),(1021,1823973793681547270),(1038,178125984538633),(1041,69825095983126),(1065,240187571441019947888278757393),(1071,22541934731269),(1074,405366852517666820),(1137,47833453633555),(1142,250093509938992619872183500836),(1147,47830836387860),(1168,906210194052786850746367066150),(1191,69827377741886),(1195,436896997308620825),(1213,508963389520404559),(1215,983064),(1244,1564720),(1255,572024230469533743),(1267,7583809577),(1270,69822679760934),(1274,33854018585810625662386222),(1275,15100739608),(1290,563012082606932016),(1293,62129655382057),(1308,47830836387848),(1309,1126035161940942995),(1313,218254266122244),(1314,1080989268317282413),(1315,22541666271249),(1325,217707194990636),(1344,9999425558),(1348,631425893781112969947026628630),(1360,3691380767),(1369,2039832),(1377,117657945956485),(1380,60480052568102),(1404,69827377856604),(1415,69827377684511),(1419,69827377872958),(1422,13423050877),(1426,55617340012335922936791142),(1428,1116958681976946713),(1440,31131979875570177766735876),(1456,56631627382820),(1460,47832917008403),(1461,34088551653395),(1466,391851654649405465),(1486,454889953395154949),(1488,47832447107091),(1489,3221610527),(1491,4132476041012858945552),(1494,116004785676310),(1511,59380540940324),(1512,56631426293839),(1516,178126320082948),(1518,55531578957860),(1522,68725987065885),(1537,30829748465705265861550086),(1547,4685981960860659916841),(1554,1116958684795822135),(1564,26391030702085),(1570,563012083211083824),(1574,1116992771199869015),(1577,120960977502356),(1582,53332153073695),(1586,9408924972109151125670),(1588,68725987041367),(1589,68725986951197),(1595,56631627620431),(1599,139105000063133),(1607,572025879736934455),(1612,9408695262138332397718),(1616,69822679760918),(1639,8523251547150365376678),(1642,136347495612440),(1649,423386197889835030),(1655,217707530518559),(1666,131957302001805),(1673,563012082606833700),(1677,631425591254415637752457429094),(1678,572017629976780822),(1680,38386900045993434027507756),(1682,6510329933),(1684,8053768216),(1686,30829305680793252013326340),(1693,8892402627796626940069),(1697,572017631654699070),(1703,572024230469533775),(1720,3763541157889266212870),(1724,62129655373872),(1726,109957673050167),(1733,16711942240),(1745,8523210793),(1746,81919454994457),(1775,463924093772226582),(1800,1085494517682479270),(1808,100061396803607),(1814,222113898569769),(1818,47831507476487),(1827,38085258954455229361668140),(1834,12027736556553242206214),(1858,136352931709024),(1868,15100985398),(1877,1116962534630023193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2737702 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2352014c29f1029 0xbf449e4045847a 0x206003897e80f7 0x226048801906fe) (w 0x1449283b7124d 0x10c40cc81388127 0x2860a2848d1286 0x1c02e814500bd)) (q (w 0x7428b81450142 0x642468089008a 0x1e1c077804680bb 0x1cac0b187130116) (w 0x12340498e35173a 0x1740a685170566 0x10c2023c019003a 0x20340ae88cd01fe))) (q (q (w 0xa0202ec0050a2e 0x1a7c28b8d4f0d8e 0x6402e805f8bae 0x1760a08047003a) (w 0x17402f8005054d 0x176023801d0032 0x1440681491199 0x504001805f0113)) (q (w 0x11c00e801900ba 0x1760488ab3008f 0x6ec25f8431118d 0x11c02e85170266) (w 0x4f202fc019003a 0x231c042839106ce 0x52c02f84bf0566 0x64246805d1566)))) (q (q (q (w 0x93c00ec047003a 0x11c447640198032 0x3940d88b9d0cda 0xafc1dd40478e36) (w 0x38d408f847311c6 0x246400e8d8a80bb 0x240a00cc01d0032 0x24a00ec00500aa)) (q (w 0x6400e848d0976 0x74002808680bf 0x6202fc05f003b 0xaf202ac05502fe) (w 0x54c1c880710536 0xc5c1b3831b0232 0x27c0a2869303e6 0x22e25d8018810f))) (q (q (w 0x2112048c4bd0031 0x15a050c48d054a 0x205202bc0550122 0x15e02b80b78122) (w 0x43c0d1857f16e9 0x284066c5c506e6 0x1a43bd80551c42 0x9ac07a40d980aa)) (q (w 0xc145ba857f0272 0x8f409583731a3a 0x4ac06640dd891a 0x34406e40cd80aa) (w 0x19b206ec05500d2 0x296c238872b01ca 0xb1c0b8873f1a42 0xd444288555046e))))) (q (q (q (q (w 0x33403480d9010e 0x17c02a869f06ba 0x15c755805701ba 0x31c02a405780aa) (w 0x36602a8099010f 0x1f042f281b30e25 0xb4c4fa86150f2a 0x10a402c827f0cd2)) (q (w 0x338c6508823060a 0xdcc5b58b750b8a 0x36411e812b0592 0x15402f848d010e) (w 0x2c3c04887f881b3 0x37602a805701b2 0x5c4690872b008d 0x1a7c02f8555046e))) (q (q (w 0x11e3b18a5b00aa 0x1e40aa8345003d 0x11c02e8c031486 0x38d43b28a5b0f1a) (w 0x7c047404780aa 0x300c3c6805d1486 0x17671a876514b6 0xd746d18351008d)) (q (w 0x15c06c80dd019a 0x6c4381820e808f 0x15e3b1871b1806 0x15202fc047016d) (w 0x12ec02f80471d56 0x26c03d40478032 0x6425d804700aa 0x27c07e8160808f)))) (q (q (q (w 0x2d4054405f825a 0x18142aa86450d76 0x1d1c04e408f808e 0xdcc19f409b8e32) (w 0x11c30280550b8a 0x2d437e8c16813b 0x1914047897b01de 0x11c30286970126)) (q (w 0x23e02a848d013a 0x154023860b1a85 0x34b437e81b2813b 0x183433482d307ce) (w 0x1714650830500b2 0x21c0958b751046 0x11c04e8b69011e 0x1a5c02a848d0126))) (q (q (w 0x1dc043405986e6 0x166023805500b2 0x2c09d80990051 0xc6c010810101b6) (w 0x27c34b814503e6 0x4e402c823d0d26 0x16602a848d011e 0x296c3c18bd90e71)) (q (w 0x1b4c3958a430e3e 0xcec6d18a1b0c7e 0xe440638e35173a 0x123404980470566) (w 0x1de02c869700aa 0x14c690872b0e35 0x38d403b85db0bb2 0xe4419d80c7173a)))))) (q (q (q (q (q (w 0x24c0238da30566 0x16434b8055091a 0x27b200ec01d00a7 0x26c334800107ce) (w 0x34840c58bdd0abe 0x253c1a8835d0c1a 0x1542eb8af9162e 0x14c0238c8f0d3e)) (q (w 0xdcc4f3801d06e6 0x16602a80a1008e 0x2074000802d0161 0xe3c3218459073e) (w 0x1e0c3d18731129e 0x2f7401f87630626 0xd4400c85411a26 0x1a7c4e78b0f06ba))) (q (q (w 0x11c02a80530bae 0x40d380a48003 0x742eb8af91a9e 0x14c34f8047028a) (w 0x14401a400180b2 0x69c05281290fee 0x296c02e875304be 0xd7c1a88da302a2)) (q (w 0x27c00082b306ba 0x154023805905f6 0x1a4014400180a6 0x15400088570122) (w 0x6458780548033 0x6045800110ae 0x37c2e684bd1221 0x20344278001000a)))) (q (q (q (w 0x213a00cc005124a 0x24c00c80050216 0x24944668929001a 0x2b2200cc001000a) (w 0x243a00ec0011242 0x2022016c0010d9a 0xb6016800d0982 0x335401fc001002e)) (q (w 0x842023c37f0102 0x112029c001006e 0x14c2468007062a 0x100c43240558296) (w 0x15602a804680b3 0x1a0c1658b2911a9 0x11c2bc855908ea 0x242c34689430d56))) (q (q (w 0x140008055128a 0x3a1402a88d5184a 0x11e02a88fb00aa 0x84201fc03f1a51) (w 0x401f804700e6 0x23ea02ac06d007f 0x216a01fc055007e 0xd742e740558002)) (q (w 0x2f442e8804b0a8e 0x1a62aa83510c8a 0x1ce2e684c10ff1 0x1ce03984b90911) (w 0x35f42444077807e 0xfc03b8807097a 0x12f42444077811a 0x1fc39383308103))))) (q (q (q (q (w 0x19140a9802500d2 0x7fa034c1e30256 0x10442480690972 0x25c100404182da) (w 0xbfc42240418082 0x3a6446540698082 0x11c03b804100d2 0x44200cc03f0032)) (q (w 0xe40b7890f0286 0x40a2809f00c2 0xfe1bf800704a6 0x2e00580d71475) (w 0x1a3c18b81f101c2 0x5140b7805b1032 0x44a020c001013e 0x1060a28041021a))) (q (q (w 0x642bc8559007e 0x31418b4047800a 0x243c00d80390d1e 0xe60008145013e) (w 0xc6c08981f10055 0x251c3478145013e 0x3a4010402b8002 0xac034c119029e)) (q (w 0x1840238039000e 0xae00c809f028a 0x1d2a005c1690015 0x27c098801500a2) (w 0x2a00ac001028a 0x1a418d400b8d1e 0x54347800b03e2 0x15e42ac816f0056)))) (q (q (q (w 0x11c00c8145013e 0x51c0524015800a 0x2c0f88317018a 0x1a3c0a2809f02de) (w 0x6400a89450017 0x1400085790ab2 0x660008036802b 0x412984b1121d)) (q (w 0x6600088d90032 0x4c408182cb0d81 0xae0008819026e 0x1c4a3810b10b5) (w 0x446c80190056 0x3401188088033 0x322011c0010032 0xae6328e11015e))) (q (q (w 0xde01180730119 0x20401185cd1092 0xdc4638037100e 0xa2a01bc0530047) (w 0x11cc4718ba1057e 0x94126804f01e2 0xe6095814f02a6 0xc0c33583fd0e21)) (q (w 0x94075804f1a5a 0xe40a781530a62 0x87c46540398256 0x5401c80450972) (w 0x8c00c8037001a 0x6400381648033 0x1b400cc023006e 0xe72011c01911f6))))))) (q (q (q (q (q (q (w 0x13ac3a285490896 0xdc28a839c806f 0x8a01bc74509d6 0x3a1400c88d5184a) (w 0x6600c88fb0032 0x8e00285590081 0x333c02d8109027d 0xfc01181f3164a)) (q (w 0x8e0008145013e 0x42ac800b1265 0x3a401a4039800a 0x2c9408c814f0262) (w 0xe40a2809f03e6 0x400c80150046 0x15cc0a380108047 0xe40f98ccf0046))) (q (q (w 0x640a2809f002a 0x8e0a280a48023 0x7cc667801b0189 0x5140088945125e) (w 0x400a8019013e 0x23c46be87168023 0x4425f88c70976 0x540988022802b)) (q (w 0xbc2ac800b0002 0x2e00280150022 0x20a008c0010359 0x3dc0268015801a) (w 0x6415588088033 0x94c40a4015802a 0x122400a80108033 0x31741498852802b)))) (q (q (q (w 0x2e9a00dc3510ba2 0x8e62e82931a4a 0x5655980150119 0x5200cc0ed0031) (w 0x6c011403981da 0xdd4142401b8a32 0xc7c02b81d5053a 0x46409a812f0cce)) (q (w 0x1094210849b092a 0x317400d8c77084e 0x27c17d851906a2 0x16c1ae87f90016) (w 0xe440a880d0052 0x5434784890032 0x4655980050022 0x4600889f700de))) (q (q (w 0x1400580b901f1 0x1c0dc89468033 0x14005800101f2 0x6c25f89448037) (w 0x1d3c00088ff0022 0x6468d401b8002 0x32c1d981d503ba 0x38d401280f111c6)) (q (w 0x2c07c812b029e 0x3e40038023800a 0xa6002800b02da 0x291c1588c3901e5) (w 0x112004c00b0012 0x3e434b8029043e 0xa6002800b001a 0x8c71a87fb0e75))))) (q (q (q (q (w 0x2c07c812b029e 0x39544ab4023800a 0x2c71a8519004e 0x3e40038022804f) (w 0x1400580110036 0x108c287806a8047 0x20946358be50b2a 0xa401188cd008a)) (q (w 0x34008869701f2 0x7fc002800b0036 0x6403d40238022 0x8c48b88d30086) (w 0x6600080110d2e 0x8e005800501f1 0x4401184bf1849 0x8e00c84bf11aa))) (q (q (w 0x8c014c4bf1231 0x1cac07840198032 0x49428c88f7004a 0xe600580239c6a) (w 0x3e401fc16d01a2 0x2d82020c0050016 0x8145a081550062 0xd9c1c883510412)) (q (w 0xd7404f81d51932 0x2c07c811f0232 0x79c3e44031800a 0x1914018801f003a) (w 0xe4427811f1c6a 0xc6002800b01f2 0x319433e83c30055 0xae0008851014e)))) (q (q (q (w 0x1c6c1068e2d0185 0xd403c81a71a76 0x7540fb801f02aa 0x214430d85a70056) (w 0x243ec84690062 0xe40288e35013e 0x47c00d804102da 0x14005801101f2)) (q (w 0x7e2ca854a8013 0x1a8c3b2873f007a 0xd742aa86450cda 0x35c4274801e8057) (w 0x238c15f884f0056 0x940788473019e 0x1040048c69029e 0x4407c8e350072))) (q (q (w 0x26005800502da 0x3e200ec6450039 0x1400580110c5e 0x7410383f6803f) (w 0x9c068401d8016 0x53c075871f0f1a 0x38d441c885f003e 0x4400480f9000e)) (q (w 0x7e002800b0032 0xd7c00480391035 0x14005801101f2 0x2152004c019003e) (w 0x3e4004807b05da 0x1400580110d2e 0x1f043c1801c8013 0x76322875b0eca)))))) (q (q (q (q (q (w 0x7402e829d1745 0x441ae8a3906a2 0x5b4426801d8016 0x64488824105f6) (w 0x140008009045a 0x2411682410666 0x19c4a140098002 0x38c49f401f897e)) (q (w 0x3e200fc01f127a 0x1400580110046 0x8e25f816d10ae 0x8c41b84ed0f4d) (w 0x7c00880f9097e 0x24002800b0036 0x2600480290032 0xad400b804911f9))) (q (q (w 0x23c400d8011001a 0x3e200cc0010012 0x231c002800b1afa 0x7e00488f10022) (w 0x23f403e812d02e5 0x23ec07c801f01c6 0x4400488f10032 0x26002800b0036)) (q (w 0x1c8c1c840198972 0x3ac3fd834519de 0x20e4068835b11ee 0x20ba00fc00b1c6a) (w 0x8e1af8005003a 0x76011816d0039 0x2ec00682b502c9 0x64004801b0022)))) (q (q (q (w 0x5c00e88488023 0x12ec0cf88fb11fa 0x23e4479801105f6 0x1400d80090032) (w 0x313407c40098002 0x2062008c0050016 0x6600081310246 0x241598aa100a9)) (q (w 0x6e00088d90016 0x3e404a80030629 0x2c002814b001a 0x8b40e98240803b) (w 0x76000800b003a 0x232c11e80030421 0x4005800d003a 0x460048011003b))) (q (q (w 0x42011c0ad0a95 0x4600a801b097e 0x20a428680370a8d 0x4ac47e81151512) (w 0x2c01788f501f2 0x6ac0114025800a 0x29146348bcf0096 0xe441b78369004a)) (q (w 0x23ec01788f51bbe 0xacc319801111e6 0x4ac004801b003a 0x14005801501f2) (w 0x1c01682b48047 0x162006c019001a 0x2f3c50a86c70066 0x94c4bd85d70866))))) (q (q (q (q (w 0x341bf80ed101a 0x2c00280090566 0x36006837e8033 0x18fc6bc82831c8d) (w 0xd741c885d706a2 0x122400c800d0112 0x5417d80090566 0x15ec4bf800b0002)) (q (w 0x3e400181e8801b 0x56002800b0002 0x6c00a80d31289 0x340048131123a) (w 0x3e411640158002 0x66000800b000a 0x90401f8007003d 0x2400c8015003a))) (q (q (w 0x8744884007801a 0xbec001815f06ba 0x6415983910676 0x1c00280010016) (w 0x540068009003a 0x1407c81588007 0x8c46b40078016 0x369401040199236)) (q (w 0x6404f812d10b2 0x3400380031286 0x8c25f80448033 0xa40068007091a) (w 0x2eb408d401b8006 0x7600285790ab2 0x7e00589e70011 0x92c03282030181)))) (q (q (q (w 0xfcc232816b063e 0x3c561803b07de 0x9b40be81d10bfe 0x141c63f80351a0a) (w 0x14005809f00a2 0x2cc031831e801f 0xf64055815b00ca 0x314c09383db079e)) (q (w 0x1a3c04f80130efe 0xd2413680c28027 0x18a40b3834b006a 0x14ec21f80bd08f2) (w 0x27c195801307e6 0x1a3c007819101c6 0x7dc10140138d56 0x2fc56180a3063e))) (q (q (w 0x2f422180750156 0x27c1f7862708be 0x8600581910d1e 0x1c40108a810025) (w 0x7c1b3800f1472 0x291c3f8801d125e 0x12340a58519024a 0x38c48c868f0d56)) (q (w 0x18cc00380190036 0x2400680150006 0x6c07188570016 0x1e00a80030032) (w 0x23f401280e3118d 0x2400388f111f6 0x1e0018015001a 0x2400880d51195)))))))) (q (q (q (w 0x11443d9400f8016 0x285400582b30896 0x2407c8c690566 0x3112008c0050016) (w 0xcec1ae820b0506 0xacc49280110722 0xbec00480070006 0x14000800b001a)) (q (w 0x444dc805e8023 0x2c00780090566 0x4b40b983328023 0xc00780111232) (w 0x8c463400f800e 0x144042800f11e2 0x1c00788fb163a 0x1e25c80038006))) (q (q (w 0x23f447d84ab0569 0x3e00184bb000e 0xd741c8815f0441 0x12ec47d801703a6) (w 0xc007800711e6 0x400680090566 0x50016 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h30 h32 h33 h36 h44 h52 h53 h58 h59 h64 h79 h96 h106 h108 h122 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2737702 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3923,(R u1 Z3 1),(R u1 Z3 1)⟩,Z988,Z1905,Z2803⟩,⟨⟨Z172,Z4006,Z172,Z172⟩,(R u21 Z1143 21),(R u108 (R u106 Z2147 106) 108),(R u121 Z2944 121)⟩,⟨⟨(R u106 Z492 106),Z4124,(R u106 Z492 106),(R u106 Z492 106)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2371,Z3301⟩,⟨Z743,Z1571,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3639⟩⟩,⟨⟨⟨Z35,Z3943,Z35,Z35⟩,Z1027,(R u37 Z1959 37),Z2840⟩,⟨⟨Z284,Z4027,Z284,Z284⟩,(R u32 Z1190 32),(R u108 Z2205 108),(R u57 Z3111 57)⟩,⟨⟨Z517,Z4143,Z517,Z517⟩,Z1422,Z2394,Z3328⟩,⟨(R u85 (R u65 Z868 65) 85),(R u106 Z1749 106),Z2676,Z3694⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3963 u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1060 85),(R u101 Z1998 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z402,Z4048,Z402,Z402⟩,Z1221,(R u108 (R u106 Z2264 106) 108),Z3186⟩,⟨⟨Z546,Z4164,Z546,Z546⟩,(R u30 (R u21 Z1456 21) 30),Z2435,Z3446⟩,⟨Z922,Z1799,Z2692,Z3820⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3983,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u30 (R u21 Z1084 21) 30),Z2047,(R u57 Z2923 57)⟩,⟨⟨(R u65 Z441 65),Z4088,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1277 121),Z2325,Z3247⟩,⟨(R Z643 u5 5),(R u30 Z1517 30),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3522⟩,⟨Z954,(R u108 Z1862 108),Z2769,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3930,(R u1 Z10 1),(R u1 Z10 1)⟩,Z995,(R u37 Z1909 37),Z2813⟩,⟨⟨Z177,Z4012,Z177,Z177⟩,(R u85 Z1157 85),(R u108 (R u106 Z2158 106) 108),(R u121 Z3029 121)⟩,⟨⟨Z499,Z4129,Z499,Z499⟩,Z1369,Z2375,(R Z3314 u96 96)⟩,⟨(R (R Z748 u16 16) u143 143),Z1597,Z2630,Z3645⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3949 u36 36),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1032,(R u37 Z1969 37),Z2850⟩,⟨⟨(R Z296 u69 69),Z4032,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1195,Z2222,(R Z3129 u53 53)⟩,⟨⟨Z521,Z4147,Z521,Z521⟩,Z1429,Z2400,Z3357⟩,⟨Z894,Z1754,Z2680,Z3746⟩⟩,⟨⟨⟨Z88,(R (R Z3969 u36 36) u79 79),Z88,Z88⟩,(R u85 Z1065 85),Z2011,Z2888⟩,⟨⟨Z406,Z4055,Z406,Z406⟩,(R Z1232 u96 96),(R u108 Z2274 108),(R (R Z3207 u94 94) u122 122)⟩,⟨(R Z560 u79 79),(R u85 Z1493 85),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3491⟩,⟨Z927,Z1813,Z2698,Z3825⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3990,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1106 85),Z2056,(R u57 Z2927 57)⟩,⟨⟨Z459,Z4098,Z459,Z459⟩,(R u30 Z1305 30),Z2343,Z3258⟩,⟨(R (R Z668 u69 69) u79 79),(R u32 Z1554 32),Z2580,Z3557⟩,⟨Z962,(R u37 Z1875 37),(R Z2777 u53 53),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3935,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1914 37),Z2824⟩,⟨⟨Z181,Z4016,Z181,Z181⟩,(R u85 Z1167 85),Z2185,(R u121 Z3039 121)⟩,⟨⟨(R u106 Z503 106),Z4133,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1381,Z2385,Z3318⟩,⟨(R (R Z826 u79 79) u96 96),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),Z2641,Z3663⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3954,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1038,(R u37 Z1974 37),Z2858⟩,⟨⟨(R Z326 u5 5),(R Z4038 u36 36),(R Z326 u5 5),(R Z326 u5 5)⟩,(R u32 Z1199 32),(R u108 (R u106 Z2253 106) 108),(R u121 Z3143 121)⟩,⟨⟨Z528,Z4152,Z528,Z528⟩,(R Z1441 u96 96),Z2411,Z3388⟩,⟨Z899,Z1761,Z2684,Z3752⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3974 u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1073 85),Z2025,Z2901⟩,⟨⟨(R u1 Z415 1),Z4060,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u57 Z1245 57),(R u37 Z2284 37),Z3226⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u32 (R u30 Z1504 30) 32),(R u108 Z2480 108),Z3500⟩,⟨Z932,Z1848,(R u101 (R u85 Z2745 85) 101),Z3870⟩⟩,⟨⟨⟨Z141,Z3997,Z141,Z141⟩,(R Z1128 u94 94),(R u57 Z2076 57),(R u121 Z2936 121)⟩,⟨⟨Z471,(R Z4105 u36 36),Z471,Z471⟩,(R (R Z1336 u94 94) u122 122),(R Z2354 u42 42),Z3262⟩,⟨(R u30 Z688 30),(R u32 Z1559 32),(R Z2589 u122 122),Z3603⟩,⟨Z970,(R u101 Z1890 101),Z2792,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3939,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1020,(R u101 Z1938 101),(R Z2832 u53 53)⟩,⟨⟨Z187,(R Z4022 u36 36),Z187,Z187⟩,Z1180,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u108 Z3097 108)⟩,⟨⟨Z512,Z4138,Z512,Z512⟩,Z1390,Z2389,Z3323⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1704 65) 101),Z2645,Z3670⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3959,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1044 21),(R u101 Z1987 101),Z2869⟩,⟨⟨(R (R Z374 u16 16) u136 136),Z4043,(R (R Z374 u16 16) u136 136),(R (R Z374 u16 16) u136 136)⟩,Z1205,(R u108 (R u106 Z2260 106) 108),Z3158⟩,⟨⟨Z532,Z4159,Z532,Z532⟩,Z1447,Z2425,Z3420⟩,⟨Z906,(R (R Z1787 u33 33) u36 36),Z2688,Z3814⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3979 u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u30 (R u21 Z1078 21) 30),(R Z2033 u36 36),Z2908⟩,⟨⟨(R Z429 u137 137),Z4064,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u121 Z1265 121),(R u101 Z2304 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u108 Z600 108),(R u32 (R u30 Z1513 30) 32),Z2537,Z3506⟩,⟨Z943,(R u108 Z1855 108),Z2765,(R Z3897 u79 79)⟩⟩,⟨⟨⟨Z155,Z4001,Z155,Z155⟩,(R u21 Z1133 21),(R u121 (R u106 Z2100 106) 121),(R u121 Z2940 121)⟩,⟨⟨(R Z484 u42 42),(R Z4110 u36 36),(R Z484 u42 42),(R Z484 u42 42)⟩,(R (R Z1340 u94 94) u122 122),Z2365,Z3293⟩,⟨Z699,(R u32 Z1563 32),Z2594,Z3613⟩,⟨Z982,(R u101 Z1896 101),Z2797,(R Z3919 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3924,(R u1 Z5 1),(R u1 Z5 1)⟩,Z989,(R u37 Z1906 37),Z2806⟩,⟨⟨Z173,Z4008,Z173,Z173⟩,(R u21 Z1144 21),(R u106 Z2152 106),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u106 Z495 106),Z4125,(R u106 Z495 106),(R u106 Z495 106)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u106 Z2372 106),Z3302⟩,⟨(R (R Z745 u16 16) u143 143),Z1572,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3641⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3944,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1028,(R u37 Z1960 37),Z2841⟩,⟨⟨Z285,Z4029,Z285,Z285⟩,(R u32 Z1191 32),Z2209,(R u57 Z3112 57)⟩,⟨⟨Z518,Z4144,Z518,Z518⟩,Z1423,Z2395,Z3351⟩,⟨(R u85 (R u65 Z873 65) 85),Z1750,Z2677,Z3696⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3964 u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1061 85),(R u101 Z1999 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z403,Z4049,Z403,Z403⟩,Z1224,(R u108 (R u106 Z2265 106) 108),Z3198⟩,⟨⟨Z548,Z4165,Z548,Z548⟩,(R u21 Z1458 21),Z2437,Z3447⟩,⟨Z923,Z1801,Z2694,Z3821⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3984,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u30 (R u21 Z1085 21) 30),Z2049,(R u57 Z2924 57)⟩,⟨⟨(R u65 Z443 65),Z4090,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1280 121),Z2329,Z3251⟩,⟨(R Z644 u5 5),(R u30 Z1518 30),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3524⟩,⟨Z956,(R u108 Z1864 108),Z2770,Z3905⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3931,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z1001,(R u37 Z1910 37),Z2814⟩,⟨⟨Z178,Z4013,Z178,Z178⟩,(R u85 Z1158 85),(R (R u106 Z2168 106) u122 122),(R u121 Z3036 121)⟩,⟨⟨(R u106 Z500 106),Z4130,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1372,Z2379,(R Z3315 u96 96)⟩,⟨(R (R Z749 u16 16) u143 143),(R (R Z1600 u79 79) u96 96),Z2636,Z3649⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3951,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1033,(R u37 Z1970 37),Z2851⟩,⟨⟨(R Z298 u69 69),Z4033,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u32 Z1196 32),(R u108 (R u106 Z2250 106) 108),(R u121 Z3132 121)⟩,⟨⟨Z522,Z4149,Z522,Z522⟩,Z1430,Z2401,Z3359⟩,⟨Z896,(R u106 Z1755 106),Z2681,Z3747⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3971 u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1066 85),Z2019,Z2896⟩,⟨⟨(R u1 Z408 1),Z4056,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1235,Z2276,(R (R Z3209 u94 94) u122 122)⟩,⟨Z565,(R Z1496 u94 94),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3495⟩,⟨Z928,Z1814,Z2699,Z3854⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3992,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1108 85),Z2057,(R u57 Z2928 57)⟩,⟨⟨Z460,Z4100,Z460,Z460⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2344,Z3259⟩,⟨(R (R Z670 u69 69) u79 79),(R u32 Z1556 32),Z2583,Z3560⟩,⟨Z967,(R u37 Z1879 37),(R Z2778 u53 53),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3936,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R Z1931 u166 166),Z2826⟩,⟨⟨Z183,Z4017,Z183,Z183⟩,(R u85 Z1168 85),Z2188,(R u121 Z3040 121)⟩,⟨⟨(R u106 Z504 106),Z4134,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1384,Z2386,Z3319⟩,⟨(R (R Z828 u79 79) u96 96),(R u101 (R u65 Z1692 65) 101),Z2642,Z3665⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3956,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1039,(R Z1983 u167 167),Z2859⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4040,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u32 Z1200 32),(R u108 Z2254 108),(R u121 Z3144 121)⟩,⟨⟨Z529,Z4153,Z529,Z529⟩,(R Z1443 u96 96),Z2414,Z3412⟩,⟨Z902,Z1765,Z2685,Z3756⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3976 u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2026,Z2903⟩,⟨⟨(R u1 Z417 1),Z4061,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u57 Z1248 57),(R u37 Z2285 37),Z3231⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R u30 Z1507 30),Z2488,Z3501⟩,⟨Z934,(R u108 Z1852 108),(R u101 (R u85 Z2746 85) 101),Z3871⟩⟩,⟨⟨⟨Z146,Z3998,Z146,Z146⟩,Z1129,(R u57 Z2080 57),(R u121 Z2937 121)⟩,⟨⟨Z473,(R Z4106 u36 36),Z473,Z473⟩,(R (R Z1337 u94 94) u122 122),(R Z2355 u42 42),Z3263⟩,⟨(R u30 Z690 30),(R u32 Z1560 32),(R Z2591 u122 122),Z3608⟩,⟨Z971,(R u101 Z1891 101),Z2793,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3940 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1022,(R u101 Z1939 101),Z2837⟩,⟨⟨Z189,Z4024,Z189,Z189⟩,Z1182,(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3100 u122 122)⟩,⟨⟨Z513,Z4139,Z513,Z513⟩,Z1391,Z2390,Z3325⟩,⟨(R u21 (R u1 Z847 1) 21),Z1712,Z2646,Z3689⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3960,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1045 21),(R u101 Z1995 101),Z2875⟩,⟨⟨(R (R Z378 u16 16) u136 136),Z4045,(R (R Z378 u16 16) u136 136),(R (R Z378 u16 16) u136 136)⟩,Z1215,(R u108 (R u106 Z2261 106) 108),(R u30 Z3168 30)⟩,⟨⟨Z533,Z4161,Z533,Z533⟩,(R u30 (R u21 Z1449 21) 30),(R Z2430 u79 79),Z3425⟩,⟨Z908,(R (R Z1788 u33 33) u36 36),Z2689,Z3816⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3980 u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1080 21),(R Z2034 u36 36),Z2909⟩,⟨⟨(R u65 Z434 65),(R Z4080 u36 36),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1268 121),(R u101 Z2310 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z612,(R u32 (R u30 Z1514 30) 32),Z2541,Z3517⟩,⟨Z944,(R u108 Z1858 108),Z2766,Z3898⟩⟩,⟨⟨⟨Z158,Z4002,Z158,Z158⟩,(R u21 Z1140 21),(R u121 Z2106 121),(R u121 Z2941 121)⟩,⟨⟨Z488,(R Z4111 u36 36),Z488,Z488⟩,Z1341,(R u106 Z2366 106),Z3295⟩,⟨Z708,Z1566,Z2606,Z3632⟩,⟨Z983,(R u101 Z1898 101),Z2798,Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3927,(R u1 Z6 1),(R u1 Z6 1)⟩,Z990,(R u37 Z1907 37),Z2811⟩,⟨⟨Z174,Z4009,Z174,Z174⟩,(R Z1154 u151 151),(R u108 (R u106 Z2154 106) 108),(R u121 Z3026 121)⟩,⟨⟨Z497,Z4126,Z497,Z497⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u106 Z2373 106),Z3304⟩,⟨(R (R Z746 u16 16) u143 143),Z1579,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3642⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3945,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1029,(R u37 Z1961 37),Z2842⟩,⟨⟨Z287,Z4030,Z287,Z287⟩,Z1192,Z2211,(R u57 Z3117 57)⟩,⟨⟨Z519,Z4145,Z519,Z519⟩,Z1424,Z2398,Z3352⟩,⟨(R u85 (R u65 Z875 65) 85),(R u106 Z1752 106),Z2678,Z3742⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3965 u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1062 85),(R u101 Z2000 101),Z2886⟩,⟨⟨Z404,Z4052,Z404,Z404⟩,(R Z1229 u96 96),(R u108 Z2266 108),(R Z3205 u122 122)⟩,⟨⟨Z554,Z4166,Z554,Z554⟩,(R u85 Z1488 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3449⟩,⟨Z924,Z1808,Z2696,Z3823⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3985,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1103 85),Z2050,(R u57 Z2925 57)⟩,⟨⟨(R u65 Z447 65),Z4094,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1288,Z2332,Z3252⟩,⟨Z651,(R u30 Z1525 30),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3525⟩,⟨Z957,Z1867,Z2772,(R Z3906 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3932,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1911 37),Z2815⟩,⟨⟨Z179,Z4014,Z179,Z179⟩,(R u85 Z1159 85),Z2170,(R u121 Z3037 121)⟩,⟨⟨(R u106 Z501 106),Z4131,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1373,Z2382,(R Z3316 u96 96)⟩,⟨Z814,(R (R Z1603 u79 79) u96 96),Z2639,Z3651⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3952,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1036,(R u37 Z1971 37),Z2855⟩,⟨⟨Z300,Z4034,Z300,Z300⟩,(R u32 Z1197 32),(R u108 (R u106 Z2251 106) 108),(R u121 Z3137 121)⟩,⟨⟨Z524,Z4150,Z524,Z524⟩,Z1434,Z2406,Z3378⟩,⟨Z897,(R u106 Z1756 106),Z2682,Z3749⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3972 u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1068 85),Z2020,Z2899⟩,⟨⟨(R u1 Z411 1),Z4057,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u57 Z1239 57),(R u37 Z2278 37),(R (R Z3210 u94 94) u122 122)⟩,⟨Z567,(R u32 (R u30 Z1501 30) 32),(R u108 Z2472 108),Z3496⟩,⟨Z929,Z1817,(R u101 (R u85 Z2736 85) 101),Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3993 u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1109 85),Z2058,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z462,Z4102,Z462,Z462⟩,Z1322,Z2345,Z3260⟩,⟨Z671,(R u32 Z1557 32),Z2586,Z3598⟩,⟨Z968,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2790,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3937,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1016,(R u101 Z1934 101),(R Z2829 u53 53)⟩,⟨⟨Z184,Z4018,Z184,Z184⟩,(R u85 Z1170 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3041 121)⟩,⟨⟨(R u106 Z505 106),Z4136,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1388,Z2387,Z3321⟩,⟨Z830,(R u101 (R u65 Z1698 65) 101),Z2643,Z3666⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3957,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1040,(R u101 Z1985 101),Z2862⟩,⟨⟨Z353,Z4041,Z353,Z353⟩,Z1201,(R u108 Z2255 108),(R u121 Z3150 121)⟩,⟨⟨Z530,Z4155,Z530,Z530⟩,(R Z1445 u96 96),Z2416,Z3417⟩,⟨Z903,Z1782,Z2686,Z3810⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3977 u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1076,Z2027,Z2906⟩,⟨⟨(R u1 Z420 1),Z4062,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u57 Z1251 57),(R u37 Z2291 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),(R u32 (R u30 Z1511 30) 32),(R u57 Z2490 57),Z3503⟩,⟨Z936,(R u108 Z1853 108),Z2753,Z3895⟩⟩,⟨⟨⟨Z149,Z3999,Z149,Z149⟩,(R u21 Z1130 21),(R u121 (R u106 Z2093 106) 121),(R u121 Z2938 121)⟩,⟨⟨(R Z481 u42 42),(R Z4107 u36 36),(R Z481 u42 42),(R Z481 u42 42)⟩,(R Z1338 u122 122),(R u106 Z2361 106),Z3291⟩,⟨(R u30 Z691 30),(R u32 Z1561 32),(R Z2592 u122 122),Z3610⟩,⟨Z972,(R u101 Z1894 101),Z2794,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3941,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1023,(R u101 Z1941 101),Z2838⟩,⟨⟨Z191,Z4025,Z191,Z191⟩,(R u32 Z1187 32),(R u108 Z2201 108),Z3105⟩,⟨⟨Z515,Z4140,Z515,Z515⟩,Z1392,Z2391,Z3326⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R Z1733 u33 33) u36 36) u42 42),Z2674,Z3690⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3961 u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1049 21),(R u101 Z1996 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R (R Z379 u16 16) u136 136),Z4046,(R (R Z379 u16 16) u136 136),(R (R Z379 u16 16) u136 136)⟩,Z1218,(R u108 (R u106 Z2262 106) 108),(R u30 Z3178 30)⟩,⟨⟨Z538,Z4162,Z538,Z538⟩,(R u30 (R u21 Z1452 21) 30),(R Z2431 u79 79),Z3427⟩,⟨Z920,Z1797,Z2690,Z3817⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3981,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u30 (R u21 Z1081 21) 30),Z2043,Z2910⟩,⟨⟨(R u65 Z437 65),Z4084,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1271 121),(R u101 Z2311 101),Z3245⟩,⟨Z618,(R u32 (R u30 Z1515 30) 32),Z2548,Z3519⟩,⟨Z945,(R u108 Z1859 108),Z2767,Z3899⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4003,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u21 Z1141 21),(R u121 Z2109 121),(R u121 Z2942 121)⟩,⟨⟨(R u106 Z489 106),(R Z4112 u36 36),(R u106 Z489 106),(R u106 Z489 106)⟩,Z1358,(R u106 Z2367 106),Z3296⟩,⟨(R Z722 u94 94),Z1569,Z2610,Z3633⟩,⟨Z984,(R u101 Z1901 101),Z2799,Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3928 u36 36),(R u1 Z9 1),(R u1 Z9 1)⟩,Z992,(R u37 Z1908 37),Z2812⟩,⟨⟨Z175,Z4010,Z175,Z175⟩,(R u85 Z1156 85),(R u108 (R u106 Z2156 106) 108),(R u121 Z3027 121)⟩,⟨⟨(R u106 Z498 106),Z4128,(R u106 Z498 106),(R u106 Z498 106)⟩,(R (R Z1367 u59 59) u155 155),(R u106 Z2374 106),(R Z3313 u96 96)⟩,⟨(R (R Z747 u16 16) u143 143),Z1592,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3644⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3948,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1030,(R u37 Z1962 37),Z2849⟩,⟨⟨Z288,Z4031,Z288,Z288⟩,(R u32 Z1193 32),Z2214,(R u57 Z3118 57)⟩,⟨⟨Z520,Z4146,Z520,Z520⟩,Z1428,Z2399,Z3353⟩,⟨Z883,(R u106 Z1753 106),Z2679,Z3745⟩⟩,⟨⟨⟨Z87,(R Z3968 u79 79),Z87,Z87⟩,(R u85 Z1064 85),Z2009,Z2887⟩,⟨⟨Z405,(R Z4053 u36 36),Z405,Z405⟩,(R Z1230 u96 96),(R u108 Z2267 108),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z558,Z4167,Z558,Z558⟩,(R u85 Z1490 85),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3488⟩,⟨Z925,Z1811,Z2697,Z3824⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3986,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1105 85),Z2054,(R u57 Z2926 57)⟩,⟨⟨Z455,Z4096,Z455,Z455⟩,(R u30 Z1293 30),Z2333,Z3257⟩,⟨(R (R Z666 u69 69) u79 79),Z1553,Z2574,Z3545⟩,⟨Z959,(R u37 Z1873 37),(R Z2776 u53 53),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3933,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1913 37),Z2823⟩,⟨⟨Z180,Z4015,Z180,Z180⟩,(R u85 Z1166 85),Z2181,(R u121 Z3038 121)⟩,⟨⟨Z502,Z4132,Z502,Z502⟩,Z1375,Z2383,Z3317⟩,⟨Z818,(R u32 (R u30 Z1608 30) 32),Z2640,Z3661⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3953,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1037,(R u37 Z1972 37),Z2856⟩,⟨⟨(R Z323 u5 5),Z4037,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1198,(R u108 (R u106 Z2252 106) 108),(R u121 Z3138 121)⟩,⟨⟨Z525,Z4151,Z525,Z525⟩,Z1435,Z2408,Z3380⟩,⟨Z898,(R u106 Z1758 106),Z2683,Z3750⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3973 u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1069 85),Z2021,Z2900⟩,⟨⟨(R u1 Z414 1),Z4058,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u57 Z1242 57),(R u37 Z2281 37),Z3211⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),(R u32 (R u30 Z1503 30) 32),(R u108 Z2474 108),Z3498⟩,⟨Z930,(R u108 Z1846 108),(R u101 (R u85 Z2742 85) 101),Z3868⟩⟩,⟨⟨⟨Z139,(R Z3994 u36 36),Z139,Z139⟩,(R u85 Z1112 85),Z2064,(R u121 Z2935 121)⟩,⟨⟨Z470,(R Z4104 u36 36),Z470,Z470⟩,Z1328,(R Z2352 u42 42),Z3261⟩,⟨(R u30 Z681 30),(R u32 Z1558 32),(R Z2588 u122 122),Z3602⟩,⟨Z969,(R u101 Z1889 101),Z2791,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3938,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1017,(R u101 Z1937 101),(R Z2830 u53 53)⟩,⟨⟨Z186,Z4021,Z186,Z186⟩,(R u85 Z1171 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3052⟩,⟨⟨Z506,Z4137,Z506,Z506⟩,Z1389,Z2388,Z3322⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1703 65) 101),Z2644,Z3668⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3958,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1041,(R u101 Z1986 101),Z2863⟩,⟨⟨Z359,Z4042,Z359,Z359⟩,(R u32 Z1202 32),(R u108 Z2257 108),Z3155⟩,⟨⟨Z531,Z4157,Z531,Z531⟩,(R Z1446 u96 96),Z2420,Z3418⟩,⟨Z904,Z1785,Z2687,Z3811⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3978 u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1077 21),Z2031,Z2907⟩,⟨⟨(R u1 Z421 1),Z4063,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1256,(R Z2299 u173 173),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u108 Z598 108),(R u32 (R u30 Z1512 30) 32),(R u121 Z2516 121),Z3505⟩,⟨Z941,Z1854,Z2764,Z3896⟩⟩,⟨⟨⟨Z152,Z4000,Z152,Z152⟩,(R u21 Z1131 21),(R u121 (R u106 Z2096 106) 121),(R u121 Z2939 121)⟩,⟨⟨(R Z483 u42 42),(R Z4109 u36 36),(R Z483 u42 42),(R Z483 u42 42)⟩,(R (R Z1339 u94 94) u122 122),(R u106 Z2362 106),Z3292⟩,⟨(R (R Z693 u16 16) u142 142),(R u32 Z1562 32),(R Z2593 u122 122),Z3612⟩,⟨Z980,(R u101 Z1895 101),Z2796,Z3918⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3942,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1026,Z1958,Z2839⟩,⟨⟨(R Z270 u5 5),Z4026,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1189,(R u108 Z2203 108),(R u57 Z3106 57)⟩,⟨⟨Z516,Z4141,Z516,Z516⟩,Z1393,Z2392,Z3327⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R Z1734 u33 33) u36 36) u42 42),Z2675,Z3692⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3962 u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R u21 (R Z1059 u5 5) 21) u53 53),(R u101 Z1997 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z401,Z4047,Z401,Z401⟩,Z1220,(R u108 (R u106 Z2263 106) 108),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z541,Z4163,Z541,Z541⟩,(R u30 (R u21 Z1455 21) 30),(R Z2433 u79 79),Z3428⟩,⟨Z921,Z1798,Z2691,Z3818⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3982,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1083 21),Z2044,Z2911⟩,⟨⟨(R u65 Z440 65),Z4086,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1274 121),(R u101 Z2322 101),Z3246⟩,⟨Z625,(R u32 (R u30 Z1516 30) 32),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3521⟩,⟨Z946,(R u108 Z1861 108),Z2768,Z3901⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4004,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1142 21),(R u108 (R u106 Z2144 106) 108),(R u121 Z2943 121)⟩,⟨⟨Z491,(R Z4113 u36 36),Z491,Z491⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u106 Z2368 106),Z3298⟩,⟨(R Z723 u94 94),Z1570,Z2613,Z3635⟩,⟨Z985,(R u101 (R Z1904 u69 69) 101),Z2802,Z3922⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
