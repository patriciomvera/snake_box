import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2743045 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 83572547584016) (lf 57349) (lf 57349)) (lf 125906229469349) (lf 1794255) (lf 7449976881)) (node (node (lf 2751668233) (lf 15302156388) (lf 2751668233) (lf 2751668233)) (lf 1532067) (lf 1794259) (lf 1153061709118554334)) (node (node (lf 99516071190675) (lf 17047249022) (lf 99516071190675) (lf 99516071190675)) (lf 1482805) (lf 14832738461) (lf 3424553)) (node (lf 12550627475) (lf 139100905971869) (lf 1062977070777794724) (lf 3277149))) (node (node (node (lf 1409359877) (lf 139647641436176) (lf 1409359877) (lf 1409359877)) (lf 56628540137479) (lf 14027432077) (lf 2056403)) (node (node (lf 112710479093893) (lf 117659019165736) (lf 112710479093893) (lf 112710479093893)) (lf 15906218149) (lf 47834326425623) (lf 3162371)) (node (node (lf 30238247673875) (lf 126459138850916) (lf 30238247673875) (lf 30238247673875)) (lf 1499191) (lf 15101321435) (lf 3424565)) (node (lf 121508719730843) (lf 680003) (lf 128108608659625) (lf 3391845))) (node (node (node (lf 13221798021) (lf 138548666662936) (lf 13221798021) (lf 13221798021)) (lf 8486285992611741450374) (lf 14027448519) (lf 8523833403)) (node (node (lf 82209907429028706310520840) (lf 12080472116) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 16040468655) (lf 8255135771) (lf 3293455)) (node (node (lf 118209782161559) (lf 17047576702) (lf 118209782161559) (lf 118209782161559)) (lf 4228341787) (lf 53332690051153) (lf 3350935)) (node (lf 18143888220177) (lf 5839118407) (lf 2056427) (lf 3309935))) (node (node (node (lf 11208417415) (lf 138548935098396) (lf 11208417415) (lf 11208417415)) (lf 128104447385737) (lf 663629) (lf 141304224653501)) (node (node (lf 12013707411) (lf 14362001475) (lf 12013707411) (lf 12013707411)) (lf 11879686289) (lf 68725718491165) (lf 3277083)) (node (lf 1261021641035644936) (lf 68723570745373) (lf 15504023779) (lf 3260747)) (node (lf 29140078370853) (lf 5436383241) (lf 1957999) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 92368640737296) (lf 1106053) (lf 1106053)) (lf 125906229436549) (lf 1053962173398220994) (lf 202317522370608)) (node (node (lf 84122371432581) (lf 1335403) (lf 84122371432581) (lf 84122371432581)) (lf 4094042157) (lf 14832787653) (lf 140204511707358)) (node (node (lf 12147925139) (lf 14362173526) (lf 12147925139) (lf 12147925139)) (lf 1387141674136125460) (lf 1826911) (lf 3162411)) (node (lf 18143888236565) (lf 69823216672815) (lf 1612349146651181094) (lf 3318163))) (node (node (node (lf 4630683653) (lf 92369177608216) (lf 4630683653) (lf 4630683653)) (lf 100617059377319) (lf 15906611405) (lf 1728691)) (node (node (lf 1216014783430647814) (lf 11275165736) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 8707709976289488437388) (lf 1540278906820018198) (lf 3252619)) (node (node (lf 47832447000599) (lf 138553766936676) (lf 47832447000599) (lf 47832447000599)) (lf 1396149973036711958) (lf 140202833862863) (lf 3359031)) (node (lf 990878240020267148) (lf 1728707) (lf 128108541542568) (lf 3539301))) (node (node (node (lf 2617319431) (lf 92369446043676) (lf 2617319431) (lf 2617319431)) (lf 22542605918217) (lf 14966972615) (lf 17114816731)) (node (node (lf 97316511015049) (lf 139650057355316) (lf 97316511015049) (lf 97316511015049)) (lf 1071953480082833550) (lf 16846135515) (lf 3391763)) (node (lf 12282159239) (lf 12685107355) (lf 1585320401457250336) (lf 3342661)) (node (lf 1297054836503805968) (lf 6912794631) (lf 7315693613) (lf 3441009))) (node (node (node (lf 1122313) (lf 12080021539) (lf 1122313) (lf 1122313)) (lf 1044928033423917192) (lf 663569) (lf 1153060609606779068)) (node (node (lf 7748434236364146507923) (lf 15301640259) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3691421747) (lf 139103322218715) (lf 3490077)) (node (lf 10268885140) (lf 12685107357) (lf 1603340847750594628) (lf 3359055)) (node (lf 55528088969221) (lf 180325276237832) (lf 8523735119) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 117657408552976) (lf 1204359) (lf 1204359)) (lf 8412526040113556504708) (lf 7315529805) (lf 1007715)) (node (node (lf 756683911430455428) (lf 16912449571) (lf 756683911430455428) (lf 756683911430455428)) (lf 7315234853) (lf 14765670596) (lf 141304358969569)) (node (node (lf 10268876933) (lf 139652339056726) (lf 10268876933) (lf 10268876933)) (lf 103915996995749) (lf 69825498701911) (lf 3309867)) (node (lf 51131384602653) (lf 1540272) (lf 131407277777063) (lf 3473761))) (node (node (node (lf 10000343173) (lf 13087473688) (lf 10000343173) (lf 10000343173)) (lf 127005875314855) (lf 1695823) (lf 2097401)) (node (node (lf 11745239183) (lf 139649252048936) (lf 11745239183) (lf 11745239183)) (lf 7449485359) (lf 118211594469526) (lf 3350935)) (node (node (lf 10268893331) (lf 16644882534) (lf 10268893331) (lf 10268893331)) (lf 12282380438) (lf 14967070935) (lf 3506487)) (node (lf 10403111055) (lf 5167947781) (lf 1925227) (lf 3457383))) (node (node (node (lf 4764917767) (lf 13087506460) (lf 4764917767) (lf 4764917767)) (lf 1333091880732508196) (lf 14966972559) (lf 68727732019261)) (node (node (lf 936845489248256140) (lf 123157516910646) (lf 936845489248256140) (lf 936845489248256140)) (lf 3288702993) (lf 9224371956933029675162) (lf 3277079)) (node (lf 7896026202252887867526) (lf 1126003273486450842) (lf 123709958095056) (lf 3408201)) (node (lf 319523) (lf 127008023109831) (lf 68726792429645) (lf 3539313))) (node (node (node (lf 2751537159) (lf 1597475) (lf 2751537159) (lf 2751537159)) (lf 876591) (lf 123159329751244) (lf 69827243663455)) (node (node (lf 29139004465171) (lf 1925187) (lf 29139004465171) (lf 29139004465171)) (lf 3691405331) (lf 139103053766813) (lf 3227941)) (node (lf 1269787) (lf 139100906021021) (lf 128108474425509) (lf 3424599)) (node (lf 55528894275589) (lf 745551) (lf 69826438094895) (lf 3539325)))) (node (node (node (node (lf 1597587) (lf 9664552976) (lf 1597587) (lf 1597587)) (lf 30239321546759) (lf 100344827939109294114897932) (lf 811059)) (node (node (lf 86321394720901) (lf 98967321215016) (lf 86321394720901) (lf 86321394720901)) (lf 11879686285) (lf 14765555860) (lf 17249050873)) (node (node (lf 12147990677) (lf 15772418144) (lf 12147990677) (lf 12147990677)) (lf 103366241173652) (lf 12913288357932669026382) (lf 3211569)) (node (lf 86322065875085) (lf 2097328) (lf 1044962122311188646) (lf 3162467))) (node (node (node (lf 11074117765) (lf 126454038577176) (lf 11074117765) (lf 11074117765)) (lf 127005338427527) (lf 5302181903) (lf 8523849851)) (node (node (lf 927837190414786694) (lf 117659824472116) (lf 927837190414786694) (lf 927837190414786694)) (lf 4228243471) (lf 6376104027) (lf 3514795)) (node (node (lf 12282175639) (lf 2031851) (lf 12282175639) (lf 12282175639)) (lf 1531963) (lf 17114587351) (lf 3277117)) (node (lf 14899429526) (lf 13758931077) (lf 1007723) (lf 3342701))) (node (node (node (lf 13355786375) (lf 126454307012636) (lf 13355786375) (lf 13355786375)) (lf 1333091880732491784) (lf 6510223439) (lf 1711436586065559612)) (node (node (lf 1543675923) (lf 15772074038) (lf 1543675923) (lf 1543675923)) (lf 97318524493969) (lf 68725718605853) (lf 3473689)) (node (lf 18143619751945) (lf 68723570860061) (lf 140752589652176) (lf 3539273)) (node (lf 1368227) (lf 963883583311200390) (lf 139104127590573) (lf 3473779))) (node (node (node (lf 2751537157) (lf 14362632278) (lf 2751537157) (lf 2751537157)) (lf 1532077) (lf 1728595) (lf 1720444884831944766)) (node (node (lf 29139004465157) (lf 2031811) (lf 29139004465157) (lf 29139004465157)) (lf 12550856883) (lf 139103322218701) (lf 3309863)) (node (lf 1270064576834265106) (lf 12684992669) (lf 1062977070778040516) (lf 3359067)) (node (lf 99517413531813) (lf 1679555) (lf 131407143362735) (lf 3441023))))) (node (node (node (node (node (lf 548869) (lf 85771570872336) (lf 548869) (lf 548869)) (lf 125905424130181) (lf 1925327) (lf 7449747505)) (node (node (lf 84122371432583) (lf 15435874339) (lf 84122371432583) (lf 84122371432583)) (lf 1053944579064430754) (lf 1728659) (lf 140754603163886)) (node (node (lf 10268876947) (lf 123159664394326) (lf 10268876947) (lf 10268876947)) (lf 33538661834789) (lf 16980353181) (lf 3457321)) (node (lf 14698111123) (lf 139100905906333) (lf 1892455) (lf 3293533))) (node (node (node (lf 2483101701) (lf 85772107743256) (lf 2483101701) (lf 2483101701)) (lf 88858040197222780681601030) (lf 14832738501) (lf 2056371)) (node (node (lf 112711552966797) (lf 123156577386536) (lf 112711552966797) (lf 112711552966797)) (lf 12684992653) (lf 52232641372183) (lf 3187075)) (node (node (lf 47830433718291) (lf 15301697636) (lf 47830433718291) (lf 47830433718291)) (lf 34638307680295) (lf 123710025162959) (lf 3473717)) (node (lf 103914386137229) (lf 811075) (lf 136904835915945) (lf 3424613))) (node (node (node (lf 7231862348606289805445) (lf 139648178307096) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8486322024707295297670) (lf 14966989007) (lf 17114833147)) (node (node (lf 82209907429036952849072136) (lf 15772057652) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11745419407) (lf 104576584825608357357961242) (lf 3490065)) (node (node (lf 12282159251) (lf 16913465468) (lf 12282159251) (lf 12282159251)) (lf 8254873627) (lf 53332690051105) (lf 3547567)) (node (lf 53328528777241) (lf 6912860231) (lf 1941613) (lf 3342703))) (node (node (node (lf 13355901063) (lf 139648446742556) (lf 13355901063) (lf 13355901063)) (lf 792726454291169416) (lf 6510223437) (lf 141304224522429)) (node (node (lf 10403111059) (lf 14362894422) (lf 10403111059) (lf 10403111059)) (lf 11879653521) (lf 12839366271999406604316) (lf 3293467)) (node (lf 1261025489527685128) (lf 11658617006051033448476) (lf 8634112179769926238370) (lf 3293515)) (node (lf 55528357437477) (lf 180325276237892) (lf 8523735143) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 98965710602256) (lf 1204357) (lf 1204357)) (lf 6641602578041397330052) (lf 1679437) (lf 1657385143260282928)) (node (node (lf 92918464454789) (lf 1925283) (lf 92918464454789) (lf 92918464454789)) (lf 3288702989) (lf 14832787605) (lf 141304359002361)) (node (node (lf 86321931657349) (lf 15772336214) (lf 86321931657349) (lf 86321931657349)) (lf 1387137825643986964) (lf 53332690034775) (lf 3195179)) (node (lf 18143888187405) (lf 1432179320012849198) (lf 1612345298024710182) (lf 3375457))) (node (node (node (lf 4630814725) (lf 98966247473176) (lf 4630814725) (lf 4630814725)) (lf 96218610196615) (lf 14832738445) (lf 137454121795762)) (node (node (lf 9731956871) (lf 15771959336) (lf 9731956871) (lf 9731956871)) (lf 1433647) (lf 1540282755446259734) (lf 3260675)) (node (node (lf 47832446984211) (lf 139653278580836) (lf 47832446984211) (lf 47832446984211)) (lf 1396146124410372118) (lf 15101321423) (lf 3408183)) (node (lf 990895282651873428) (lf 1859779) (lf 1117020816129425576) (lf 3359079))) (node (node (node (lf 4764803079) (lf 98966515908636) (lf 4764803079) (lf 4764803079)) (lf 26940786663433) (lf 16040714439) (lf 17114816699)) (node (node (lf 792713258540826760) (lf 12214362166) (lf 792713258540826760) (lf 792713258540826760)) (lf 1450033) (lf 14832853147) (lf 3490067)) (node (lf 14429642887) (lf 16845873339) (lf 1585320401323032608) (lf 3211591)) (node (lf 1297089471455658000) (lf 56630687948871) (lf 8389501005) (lf 3457393))) (node (node (node (lf 1140924423) (lf 12080930868) (lf 1140924423) (lf 1140924423)) (lf 1044931881915957384) (lf 6510223377) (lf 1139548160517701820)) (node (node (lf 1220629) (lf 15302418532) (lf 1220629) (lf 1220629)) (lf 3959857203) (lf 123709890977949) (lf 3211553)) (node (lf 84122707067016) (lf 16980091067) (lf 1603340847750594596) (lf 3457359)) (node (lf 29140078338053) (lf 180325276221448) (lf 8523735087) (lf 3441021)))) (node (node (node (node (lf 1335431) (lf 123154966773776) (lf 1335431) (lf 1335431)) (lf 1368103) (lf 6241755205) (lf 1007699)) (node (node (lf 756688309476966532) (lf 16912769148) (lf 756688309476966532) (lf 756688309476966532)) (lf 7315365933) (lf 14765670548) (lf 17249067257)) (node (node (lf 12147957909) (lf 125359358771296) (lf 12147957909) (lf 12147957909)) (lf 99517816152213) (lf 69825498701903) (lf 3326251)) (node (lf 33537050976269) (lf 17181409456) (lf 128108608413863) (lf 3490145))) (node (node (node (lf 11074084997) (lf 117657945423896) (lf 11074084997) (lf 11074084997)) (lf 127004935774343) (lf 6376005711) (lf 2040040)) (node (node (lf 13892722831) (lf 100067638165556) (lf 13892722831) (lf 13892722831)) (lf 4228243495) (lf 122060220711062) (lf 3391749)) (node (node (lf 100615582834835) (lf 138553901154406) (lf 100615582834835) (lf 100615582834835)) (lf 100617260679318) (lf 17114587355) (lf 3522871)) (node (lf 14966546583) (lf 6778560517) (lf 893035) (lf 3506535))) (node (node (node (lf 4765048839) (lf 117658213859356) (lf 4765048839) (lf 4765048839)) (lf 10920688686960707141640) (lf 16040714383) (lf 68726792364093)) (node (node (lf 936845489248256136) (lf 125356540198966) (lf 936845489248256136) (lf 936845489248256136)) (lf 3288670225) (lf 1810525) (lf 3375385)) (node (lf 1253401) (lf 1548349) (lf 140752589668572) (lf 3424585)) (node (lf 417827) (lf 118211393151111) (lf 68726792429613) (lf 3359091))) (node (node (node (lf 1140924421) (lf 1335363) (lf 1140924421) (lf 1140924421)) (lf 10994736881380318609442) (lf 114912791199888) (lf 69826438225983)) (node (node (lf 15944596496389) (lf 1597547) (lf 15944596496389) (lf 15944596496389)) (lf 12282405043) (lf 15101305037) (lf 3309861)) (node (lf 1270046982634954770) (lf 12685058221) (lf 130307766132933) (lf 3473751)) (node (lf 88253503491431971867082756) (lf 876635) (lf 110621361574202983892762670) (lf 3359103)))) (node (node (node (node (lf 873787397950718084) (lf 15771762704) (lf 873787397950718084) (lf 873787397950718084)) (lf 56628540153895) (lf 14027432133) (lf 679987)) (node (node (lf 95118293082253) (lf 100066832859176) (lf 95118293082253) (lf 95118293082253)) (lf 15906250925) (lf 1761367) (lf 17249050849)) (node (node (lf 12147925125) (lf 16644833376) (lf 12147925125) (lf 12147925125)) (lf 99517749035156) (lf 12913288357382577635406) (lf 3326257)) (node (lf 103914386186389) (lf 1597507) (lf 1071984270166769830) (lf 3228003))) (node (node (node (lf 13221601413) (lf 10201423896) (lf 13221601413) (lf 13221601413)) (lf 127005875298439) (lf 7449862223) (lf 8389615707)) (node (node (lf 1187857) (lf 123157382692916) (lf 1187857) (lf 1187857)) (lf 7449600047) (lf 6241869907) (lf 3547567)) (node (node (lf 14429659287) (lf 16912449643) (lf 14429659287) (lf 14429659287)) (lf 4228358203) (lf 17114587343) (lf 3211583)) (node (lf 14899429518) (lf 15369543813) (lf 1941739) (lf 3211631))) (node (node (node (lf 10134610055) (lf 10469859356) (lf 10134610055) (lf 10134610055)) (lf 92919941079177) (lf 663631) (lf 14020088513050138345532)) (node (node (lf 1812127763) (lf 16644489270) (lf 1812127763) (lf 1812127763)) (lf 11879702673) (lf 68725987057741) (lf 3490073)) (node (lf 10330320810210796666888) (lf 33538661785629) (lf 1859683) (lf 3162443)) (node (lf 1466531) (lf 1035941177349128326) (lf 130307497500845) (lf 3506547))) (node (node (node (lf 22541666230281) (lf 15033172003) (lf 22541666230281) (lf 22541666230281)) (lf 1433763) (lf 6107619411) (lf 1720444884026638398)) (node (node (lf 10182728842672787832836) (lf 16912449603) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12282388627) (lf 123709890863261) (lf 3326247)) (node (lf 10537361555) (lf 16980091053) (lf 1062977070778040484) (lf 3440987)) (node (lf 95119098552453) (lf 1794253) (lf 1144045712696983758) (lf 3473791))))) (node (node (node (node (node (lf 155655) (lf 9663963152) (lf 155655) (lf 155655)) (lf 125906229502117) (lf 1794243) (lf 7315529777)) (node (node (lf 92918464454791) (lf 15436374118) (lf 92918464454791) (lf 92918464454791)) (lf 1417261) (lf 14698602707) (lf 140754603163870)) (node (node (lf 99516339626131) (lf 125358687682646) (lf 99516339626131) (lf 99516339626131)) (lf 33538661720085) (lf 139103053652125) (lf 3506473)) (node (lf 981886983818403986) (lf 9298010295745849426076) (lf 61029808136231) (lf 3342685))) (node (node (node (lf 4630585349) (lf 10200834072) (lf 4630585349) (lf 4630585349)) (lf 88859811084653856798556166) (lf 15906480325) (lf 1859795)) (node (node (lf 918828891648401540) (lf 125355600674856) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906349229) (lf 1540282755446358086) (lf 3195139)) (node (node (lf 30238247673863) (lf 15772450916) (lf 30238247673863) (lf 30238247673863)) (lf 34638307581975) (lf 140202833862871) (lf 3506485)) (node (lf 121508719730829) (lf 1614019) (lf 136904835899561) (lf 3457381))) (node (node (node (lf 1105927) (lf 10469269532) (lf 1105927) (lf 1105927)) (lf 1384489) (lf 16040730831) (lf 16980599003)) (node (node (lf 82209907429036952849055752) (lf 16644472884) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16040452263) (lf 14967087323) (lf 3522833)) (node (node (lf 14429642899) (lf 17047683198) (lf 14429642899) (lf 14429642899)) (lf 94905178124558541550665754) (lf 1585320401457348688) (lf 3178821)) (node (lf 53328528777233) (lf 6912925767) (lf 8389501029) (lf 3375473))) (node (node (node (lf 13356032135) (lf 11274616867) (lf 13356032135) (lf 13356032135)) (lf 1044931881915957412) (lf 794705) (lf 1153060609606910172)) (node (node (lf 12013723795) (lf 15033172035) (lf 12013723795) (lf 12013723795)) (lf 797232803100295312) (lf 12839492372788972978204) (lf 3326235)) (node (lf 1261025489527668744) (lf 11658900734477227884572) (lf 1876069) (lf 3342667)) (node (lf 29139809902597) (lf 1477224662940811272) (lf 7449927759) (lf 3375485)))) (node (node (node (node (lf 1335429) (lf 100065222246416) (lf 1335429) (lf 1335429)) (lf 8412490009117514285188) (lf 5436448837) (lf 202317522141232)) (node (node (lf 92919001325701) (lf 2031651) (lf 92919001325701) (lf 92919001325701)) (lf 7315267629) (lf 14161584277) (lf 141304359002337)) (node (node (lf 10537345173) (lf 16644751446) (lf 10537345173) (lf 10537345173)) (lf 11363464594523139899412) (lf 69825498701915) (lf 3244331)) (node (lf 33537319477269) (lf 1432213954964701230) (lf 1612349146650951718) (lf 3408225))) (node (node (node (lf 78582687194285503361908741) (lf 100065759117336) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 127005338443943) (lf 15906480269) (lf 17181909224)) (node (node (lf 96216999387271) (lf 16644374568) (lf 96216999387271) (lf 96216999387271)) (lf 3288719399) (lf 122060220809414) (lf 3293443)) (node (node (lf 47832446984199) (lf 15435915366) (lf 47832446984199) (lf 47832446984199)) (lf 1396149973036613654) (lf 17114603743) (lf 3424567)) (node (lf 990895282651873420) (lf 1613893) (lf 136355080093864) (lf 3408231))) (node (node (node (lf 2617368583) (lf 100066027552796) (lf 2617368583) (lf 2617368583)) (lf 26940786647049) (lf 13893165199) (lf 9372081034554964132026)) (node (node (lf 936828446616682632) (lf 13087719478) (lf 936828446616682632) (lf 936828446616682632)) (lf 3288719401) (lf 16846151899) (lf 3178773)) (node (lf 14429905047) (lf 12550824091) (lf 141302345490653) (lf 3227975)) (node (lf 1335331) (lf 56630687883271) (lf 8389500973) (lf 3482023))) (node (node (node (lf 22541666164743) (lf 12214255651) (lf 22541666164743) (lf 22541666164743)) (lf 1044931881915941000) (lf 123709085573265) (lf 1153060608667254972)) (node (node (lf 15944596496403) (lf 15435874371) (lf 15944596496403) (lf 15944596496403)) (lf 3557187603) (lf 16980353243) (lf 3277089)) (node (lf 10268885128) (lf 103916399665309) (lf 1603336999258325028) (lf 3359063)) (node (lf 55528894341157) (lf 647245) (lf 69826438291535) (lf 3473789)))) (node (node (node (node (lf 1597575) (lf 125353990062096) (lf 1597575) (lf 1597575)) (lf 30239724216359) (lf 7315497029) (lf 1007667)) (node (node (lf 1155085) (lf 17046683683) (lf 1155085) (lf 1155085)) (lf 11879686309) (lf 14094467220) (lf 17249067233)) (node (node (lf 99516339626117) (lf 126458870415456) (lf 99516339626117) (lf 99516339626117)) (lf 103915996881045) (lf 69825364451415) (lf 3506479)) (node (lf 85837127663781805736280084) (lf 2097340) (lf 1071984270166999238) (lf 3514795))) (node (node (node (lf 13221568645) (lf 123155503644696) (lf 13221568645) (lf 13221568645)) (lf 100617059360903) (lf 6375989319) (lf 17181909224)) (node (node (lf 11745222791) (lf 12080144436) (lf 11745222791) (lf 11745222791)) (lf 3154436111) (lf 999917328870719638) (lf 3416479)) (node (node (lf 118207768879251) (lf 139653412798566) (lf 118207768879251) (lf 118207768879251)) (lf 12282282134) (lf 140202699579599) (lf 3391803)) (node (lf 14966513807) (lf 11953940561512599404548) (lf 909419) (lf 3539303))) (node (node (node (lf 10134560903) (lf 123155772080156) (lf 10134560903) (lf 10134560903)) (lf 1333088032240467976) (lf 8781650092566125265038) (lf 1711436586065690716)) (node (node (lf 936845489248239752) (lf 126456051843126) (lf 936845489248239752) (lf 936845489248239752)) (lf 11215841098488869093392) (lf 68725987057755) (lf 3408153)) (node (lf 18143619768341) (lf 33539064504349) (lf 1153045214564942032) (lf 3457353)) (node (lf 811043) (lf 127007486173319) (lf 110016824868412175078228012) (lf 3391859))) (node (node (node (lf 22541666164741) (lf 1597603) (lf 22541666164741) (lf 22541666164741)) (lf 1433773) (lf 123159329751184) (lf 1720444884832075870)) (node (node (lf 29139004497941) (lf 1925315) (lf 29139004497941) (lf 29139004497941)) (lf 12550840499) (lf 16980386013) (lf 3211559)) (node (lf 1270064574820999186) (lf 12685058205) (lf 128108474179749) (lf 3490135)) (node (lf 88255274378863047984037892) (lf 12175328519692063703106) (lf 140203773452495) (lf 3383707)))) (node (node (node (node (lf 1089541) (lf 16644177936) (lf 1089541) (lf 1089541)) (lf 56627600613383) (lf 14832771277) (lf 1666398938913718322)) (node (node (lf 112710479126669) (lf 11274838056) (lf 112710479126669) (lf 112710479126669)) (lf 12684992677) (lf 52232641470535) (lf 17249018081)) (node (node (lf 6641530511650192507012) (lf 138553498501216) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 846776247694688404) (lf 123710025195735) (lf 3375413)) (node (lf 103914386186381) (lf 565315) (lf 1071983720075411622) (lf 3309923))) (node (node (node (lf 11074183301) (lf 15771828248) (lf 11074183301) (lf 11074183301)) (lf 6715398561535624495238) (lf 7449731087) (lf 8389615675)) (node (node (lf 26939175854089) (lf 125356405981236) (lf 26939175854089) (lf 26939175854089)) (lf 91277957943850287122137102) (lf 8255152219) (lf 3383707)) (node (node (lf 100615582834823) (lf 16913358972) (lf 100615582834823) (lf 100615582834823)) (lf 4094124083) (lf 9371954918371161194702) (lf 3277119)) (node (lf 14899396750) (lf 1026932878448541828) (lf 1958123) (lf 3244399))) (node (node (node (lf 11208351879) (lf 15771861020) (lf 11208351879) (lf 11208351879)) (lf 128104447402149) (lf 6510223439) (lf 1711436585126035516)) (node (node (lf 82814444134824463330082835) (lf 138550679928886) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879686313) (lf 53332555702301) (lf 3522841)) (node (lf 10330320810210796666888) (lf 68723570810925) (lf 6913040483) (lf 3195211)) (node (lf 1859747) (lf 5436399685) (lf 1067481769849749676) (lf 3252619))) (node (node (node (lf 1677860873) (lf 15033720928) (lf 1677860873) (lf 1677860873)) (lf 1532079) (lf 5839151123) (lf 141304358985967)) (node (node (lf 10182836931262867980292) (lf 16913031292) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12550824083) (lf 139103322218653) (lf 3375401)) (node (lf 12550643867) (lf 16980091037) (lf 1044961022799544484) (lf 3178845)) (node (lf 125905692598437) (lf 1925325) (lf 1076488969238724782) (lf 3506559))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10939924496) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905692565637) (lf 1925339) (lf 202317522370640)) (node (node (lf 92919001325703) (lf 1925155) (lf 92919001325703) (lf 92919001325703)) (lf 3288703013) (lf 14430134419) (lf 140754603065566)) (node (node (lf 10537312403) (lf 126458199326806) (lf 10537312403) (lf 10537312403)) (lf 1387141674136125476) (lf 9298167940976811278492) (lf 3522857)) (node (lf 1286173) (lf 69823216705591) (lf 1612349146651181126) (lf 3211615))) (node (node (node (lf 2483200005) (lf 10939990040) (lf 2483200005) (lf 2483200005)) (lf 88859811120685952352403462) (lf 13758931085) (lf 1859763)) (node (node (lf 918828892453707908) (lf 126455112319016) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906218125) (lf 1540282755446358038) (lf 3227907)) (node (node (lf 47830433718279) (lf 16644866148) (lf 47830433718279) (lf 47830433718279)) (lf 1396149973036711974) (lf 15101321431) (lf 3522869)) (node (lf 846763051944411276) (lf 1630403) (lf 136355080093924) (lf 3506533))) (node (node (node (lf 1543577607) (lf 10940022812) (lf 1543577607) (lf 1543577607)) (lf 26940786663461) (lf 14027448463) (lf 16980598971)) (node (node (lf 97316511015053) (lf 138550545711156) (lf 97316511015053) (lf 97316511015053)) (lf 16040452239) (lf 14832853203) (lf 3358995)) (node (node (lf 118209782145171) (lf 139654889193596) (lf 118209782145171) (lf 118209782145171)) (lf 12685107379) (lf 1585320401457348640) (lf 3227973)) (node (lf 53328528744465) (lf 5839052807) (lf 7315693645) (lf 3408241))) (node (node (node (lf 7305658333200028598407) (lf 11275624488) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8560081976655523119240) (lf 6510223377) (lf 1153060609606910140)) (node (node (lf 12013756563) (lf 15033983072) (lf 12013756563) (lf 12013756563)) (lf 1466419) (lf 15101305051) (lf 3391773)) (node (lf 84122707067016) (lf 12685107381) (lf 59930162274341) (lf 3490125)) (node (lf 55528894308389) (lf 180324605132808) (lf 7449927727) (lf 3391869)))) (node (node (node (node (lf 1597573) (lf 13087408144) (lf 1597573) (lf 1597573)) (lf 8412526037914533249156) (lf 6241787981) (lf 202317387923504)) (node (node (lf 92919001391241) (lf 2031779) (lf 92919001391241) (lf 92919001391241)) (lf 4094009381) (lf 14832672917) (lf 17249067261)) (node (node (lf 99516071190661) (lf 138552827412566) (lf 99516071190661) (lf 99516071190661)) (lf 1387141674136010772) (lf 53332690001999) (lf 3260715)) (node (lf 51129505521685) (lf 17248526513) (lf 131407277777095) (lf 3440993))) (node (node (node (lf 9463472261) (lf 10201096216) (lf 9463472261) (lf 9463472261)) (lf 100616656707719) (lf 8707854109071898083468) (lf 17181909224)) (node (node (lf 113809185431687) (lf 138549740404776) (lf 113809185431687) (lf 113809185431687)) (lf 4228259887) (lf 122060220809366) (lf 3326211)) (node (node (lf 10256777044238822162438) (lf 15772467302) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 12282380454) (lf 140202699612375) (lf 3473719)) (node (lf 990895282651824268) (lf 6778626117) (lf 136355080077480) (lf 3424615))) (node (node (node (lf 2617434119) (lf 10469531676) (lf 2617434119) (lf 2617434119)) (lf 10920688686960707141640) (lf 16040845519) (lf 2072701)) (node (node (lf 7674638247921714299016) (lf 117659958689846) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3288703017) (lf 14967070875) (lf 3277077)) (node (lf 118209782145159) (lf 16845856923) (lf 141302345474257) (lf 3375433)) (node (lf 303139) (lf 98531217821735768159698950) (lf 7315497005) (lf 3506545))) (node (node (node (lf 1677795335) (lf 12215148598) (lf 1677795335) (lf 1677795335)) (lf 483375) (lf 123709085556881) (lf 2089087)) (node (node (lf 29138736029715) (lf 15436636262) (lf 29138736029715) (lf 29138736029715)) (lf 3959873587) (lf 14832853149) (lf 3178789)) (node (lf 10268868744) (lf 139100906021045) (lf 1603340847750348836) (lf 3408215)) (node (lf 55528357404677) (lf 876621) (lf 69826438291503) (lf 3506557)))) (node (node (node (node (lf 1335443) (lf 126453501706256) (lf 1335443) (lf 1335443)) (lf 56628003282983) (lf 7315628109) (lf 811091)) (node (node (lf 15944059559941) (lf 17046986878) (lf 15944059559941) (lf 15944059559941)) (lf 12685025453) (lf 120960373522580) (lf 141304224751841)) (node (node (lf 10537312389) (lf 15033262176) (lf 10537312389) (lf 10537312389)) (lf 103366241173668) (lf 69825364418639) (lf 3178801)) (node (lf 85837127663781805736230924) (lf 17181409456) (lf 1071984270166999206) (lf 3539297))) (node (node (node (lf 10000375941) (lf 125354526933016) (lf 10000375941) (lf 10000375941)) (lf 127005875364007) (lf 7449731143) (lf 2056315)) (node (node (lf 13892968591) (lf 13087703092) (lf 13892968591) (lf 13892968591)) (lf 7449468967) (lf 1794139) (lf 3449251)) (node (node (lf 10268893319) (lf 2031723) (lf 10268893319) (lf 10268893319)) (lf 100617260679318) (lf 14967038159) (lf 3178813)) (node (lf 10335993998) (lf 15369609413) (lf 876643) (lf 3309933))) (node (node (node (lf 11208302727) (lf 125354795368476) (lf 11208302727) (lf 11208302727)) (lf 1333091880732508168) (lf 1712209) (lf 1711436586065690684)) (node (node (lf 1204243) (lf 12214689846) (lf 1204243) (lf 1204243)) (lf 11879702697) (lf 53332555816989) (lf 3424537)) (node (lf 13745439023113) (lf 68723570860085) (lf 140752589668560) (lf 3490121)) (node (lf 1351843) (lf 127008023044231) (lf 139104127590605) (lf 3424627))) (node (node (node (lf 1677795333) (lf 14362001443) (lf 1677795333) (lf 1677795333)) (lf 1417379) (lf 123159329734800) (lf 1720444884832075838)) (node (node (lf 29138736029701) (lf 2031683) (lf 29138736029701) (lf 29138736029701)) (lf 12148170899) (lf 15101304989) (lf 3227943)) (node (lf 1270064576834273307) (lf 16980091061) (lf 130307497435301) (lf 3539287)) (node (lf 88255274414894044026257412) (lf 1695949) (lf 140203773452463) (lf 3408255)))) (node (node (node (node (lf 872488965) (lf 138548129792016) (lf 872488965) (lf 872488965)) (lf 56628540203047) (lf 15906513101) (lf 2056419)) (node (node (lf 95118293049477) (lf 13087604776) (lf 95118293049477) (lf 95118293049477)) (lf 11611185293) (lf 52232641470487) (lf 1157564759124410592)) (node (node (lf 1237015) (lf 139653010145376) (lf 1237015) (lf 1237015)) (lf 103366241058964) (lf 140202833862875) (lf 3391797)) (node (lf 121506572230797) (lf 581699) (lf 136904835916005) (lf 3375461))) (node (node (node (lf 13221666949) (lf 16644243480) (lf 13221666949) (lf 13221666949)) (lf 8486322024707362447522) (lf 100949364644900102929432590) (lf 8523833435)) (node (node (lf 26940249612297) (lf 126455917625396) (lf 26940249612297) (lf 26940249612297)) (lf 11879702695) (lf 6376087579) (lf 3211535)) (node (node (lf 118207768879239) (lf 17046683755) (lf 118207768879239) (lf 118207768879239)) (lf 8254890043) (lf 1843297) (lf 3309887)) (node (lf 122056126677134) (lf 1630279) (lf 1925347) (lf 3285391))) (node (node (node (lf 13355835527) (lf 16644276252) (lf 13355835527) (lf 13355835527)) (lf 128104984289445) (lf 6510223437) (lf 139105067049149)) (node (node (lf 10134659219) (lf 139650191573046) (lf 10134659219) (lf 10134659219)) (lf 97318390276241) (lf 68725987057693) (lf 3195163)) (node (lf 1261025489527685140) (lf 68723570810909) (lf 106993846205060452603936802) (lf 3244363)) (node (lf 1351717) (lf 4765294601) (lf 1135037413930401964) (lf 3449251))) (node (node (node (lf 2751602697) (lf 15301640227) (lf 2751602697) (lf 2751602697)) (lf 1925295) (lf 1761491) (lf 141304358887647)) (node (node (lf 86321931657363) (lf 17046683715) (lf 86321931657363) (lf 86321931657363)) (lf 6863008549520194945170) (lf 16980353229) (lf 3408169)) (node (lf 14698127515) (lf 103915996946589) (lf 1062975421309026468) (lf 3244381)) (node (lf 99517145063557) (lf 1695939) (lf 1144045712696787118) (lf 3539327))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e3a4a4c3c50949 0x253636b894b8fbe 0x19e24a7c2f30661 0xa7c0d349518c72) (w 0x184c33c4953853a 0x1e863f487a092ab 0x1db425549578f8e 0x58c4acc6d30d7a)) (q (w 0x257621380a492b7 0x1db24afc5350959 0x258e3a789618fea 0x1fd439449658956) (w 0xca44b4c6d312cf 0x1f9a4b5c2e902be 0x25be3c6896d8fd2 0x25ce2a389718caa))) (q (q (w 0x1a4bac5d109b6 0xc9a4bbc06d00ea 0x7d41398389042a 0x1a8c35486ef0e1a) (w 0x25e600386a10d4e 0x165a4bdc2c70171 0x178c33b497d8c4e 0x2606310868092ff)) (q (w 0x260e33c86150651 0x1adc35c87f90e62 0x10224c2c7710eea 0x129a4c3c52b0a42) (w 0x188424949898c36 0xca24c6c6651317 0x190c332498f85d2 0x264e09d84ae9323)))) (q (q (q (w 0x1f944cac7f50fe5 0x4c409b801a932f 0x266e4b687c69333 0xc224cec6070caa) (w 0xbe40c2499f81ea 0x1a2c4c849a185f6 0x268e46288c71192 0x269634c869d1239)) (q (w 0x1b9a4d3c55d0b0d 0x19a2373c78d0fd2 0x251a4d4c6430d1e 0x1d724d5c6930d32) (w 0xfd435f89ad8fc6 0xe00180010152 0x1e2a35fc3771351 0x26c63f989af8fea))) (q (q (w 0x1f4c30e49b38a92 0x1f7c39047d38d7a 0x11fc29c84ae8e43 0x250c3478944936b) (w 0x1f343b949b79356 0x259c38e49b98f62 0x26f630b856c9377 0x12944d7c9af0ed9)) (q (w 0x1e4e3ca8792937f 0x5e6260834302f1 0x19d21a1c527095d 0x270625284c18c26) (w 0x1b7a4e1c6430ccd 0x1fd43f246df8fc6 0x271e089884a938b 0xc9a4e4c2dd0505))))) (q (q (q (q (w 0xc9a15cc2b9056a 0x1fd43e249cb8e52 0x273e08988b2939b 0x1ba24e8c1131189) (w 0x44c46446b98d72 0x274e3f487c68dd3 0x1d8a4eac78b0a91 0x9cc1fa87110f12)) (q (w 0x2766117833293af 0x4244edc2f70631 0x277e084801a93bb 0x10f621c843d1381) (w 0x1c4a4e0c3770cd1 0x124a389c2730d62 0x8bc19a49e188fe 0x279617d833093c7))) (q (q (w 0x19a24f3c6190ad9 0x191c14149e98702 0x264e29c899293d7 0x124a4e3c10d138d) (w 0x1fa438f49ed8a06 0x223c47c801a93df 0x27c63ca872491f3 0x1eaa4f9c5c30cd9)) (q (w 0x27de3cf89f58fea 0xcca4fcc63f0cf1 0x191426849fb8c52 0x1c46388827293fb) (w 0x18344e6c9cd0fe5 0x19da500c67b13ff 0x14b40de4a03939a 0x281e4aa84a6940b)))) (q (q (q (w 0x1db635e876d0fe6 0x4ec43c88e31331 0x65e26f81969333 0x7640ed833310dd) (w 0x1af4394832a9413 0x1c8639087ea9417 0x137c1af86590612 0x1f7c3f54a0d81ea)) (q (w 0x28463908658941f 0x46c4ef4a13861e 0x285626f865893bf 0x12ba50bc7c70c1d) (w 0xafc1c84a1988fe 0x1c7c3f486fe9437 0x287e085816e943b 0x14f2510c4250bbd))) (q (q (w 0x6dc2248a23899e 0x28441834a25837a 0x18b2513c35f09be 0x134c2484a298d32) (w 0x1dc63ef87709457 0x1d4a516c4a50ff2 0x28c63c78a2f8fbe 0x1a02519c54907d2)) (q (w 0x1f7c39646818c86 0x19e4193872d8ff2 0x1adc3a983e8946b 0x28de03f88008d6f) (w 0x1c38687dd0d4d 0x15f415085de9473 0xa841364a3b8af2 0x1c0251ec5df0536)))))) (q (q (q (q (q (w 0x29063e48a3f8fbe 0x125a521c60f04a2 0x1e4c2a44a4589a6 0x25c64b88544948f) (w 0x292e2e58a4989b6 0x1962526c6230d11 0x1962527c6b50fce 0x294e2a58a5192de)) (q (w 0xc1a52ac3bb1475 0x1f743af4a5785d2 0x296e308856a94b3 0x129252ec2f30635) (w 0x13c42684a5f8a22 0xba41934a6182fe 0xdc41c1828294c7 0xe0e0f3856c86e3))) (q (q (w 0x3a2357c6b10d5d 0xa6c51046b185ee 0x8042bd826d0afa 0x2996324862a9443) (w 0x299e3fe87930a89 0x1f92534c3ad0af1 0x1e543ba4a6b92c2 0x276a536c7310eeb)) (q (w 0x79c12849db820a 0x29c617c828294df 0x151a539c96f0a95 0xd4c1cb49bf937e) (w 0x29de232854a94eb 0x151a53cca510a8d 0x192c1414a7b935e 0x29b6536832a94fb)))) (q (q (q (w 0x1c1453fc7950ead 0x1b7635d86dc9503 0x11ac2a44a8382ca 0x1aa43538006950b) (w 0x1af635e89ca950f 0x6e24e5c2bf0725 0x1ec0b14a8982fa 0x2a3604083e69517)) (q (w 0x1952547c11f02bd 0x29c41984a91882a 0xc5a549c1d9046e 0x252c3804a9585e6) (w 0x1c1e35d87068e03 0xa0a399c6bb0e65 0x171445e494b845a 0x2a662e288a4952f))) (q (q (w 0x20454dc46507d1 0x2a7e0be81ac953b 0x9ca35dc6bb0e4d 0x28c42a54a399472) (w 0x2a8e23283e29543 0xc9a386c70d04e5 0x18442b44aa58c32 0x1d7e3af83f4954f)) (q (w 0xa0a554c3670505 0x1f2a1b6c37f06da 0x2aae3c887cb8f9a 0x2a6a556c54b0c1e) (w 0x2ac62328aaf9542 0x1342559ca3107c5 0x192429984d182fe 0x1c7c3f486d4956b))))) (q (q (q (q (w 0x2ae63d08750956f 0xc6255dc03d0631 0x1f343aa4abd853a 0xbfa55fc6d90eab) (w 0x2640d740e781ce 0x2b0e23880d49583 0x2b16040807d1011 0x2b1e0b2894d0a95)) (q (w 0x2b2635486a712ed 0x1a565c5d90af5 0x6e2350c6a30d42 0x1f3438146a382f6) (w 0x12a2566c6d90e07 0x47c2554acf94da 0x29f62e08a7c95a3 0x1c569c12502c5))) (q (q (w 0x1a9e35486a712ee 0x1a0a354c7df0dad 0x2adc18546d78c86 0xcaa56ac16512ef) (w 0x134c2494ad785d2 0x2acc2a44ad981d6 0xeec2be4ab388ca 0x2b7630d84a895b7)) (q (w 0x59256fc08102c5 0x79c12a4ae181ee 0x2b960bd81aa95c7 0x342573c06901a5) (w 0x185432c4ae98136 0x1ad438f87e70612 0xc2238fc78d0d6b 0x15224f8c6db13e2)))) (q (q (q (w 0x58a575c4ab135e 0xeec24c4aed957e 0x2bc60408ae295df 0x2bce45085111161) (w 0x2bd6083817b01d1 0x3ac541ca830f2d 0x18ca57cc54715ef 0x258c54d4afb8b26)) (q (w 0x2bfe08f816695fb 0x34c065842108e1 0x2c0e3fa86fc9603 0x120c4f647298e52) (w 0x2c1e0bf81aa960b 0x18aa584c5c50ca9 0x195a1a7c34f069a 0x1512585c5cd06ba))) (q (q (w 0x26b43c34b0d935e 0x1a2228dc51b07ea 0xb0c05c49ad8c96 0x2aa61b98aa88173) (w 0x1822587c4df12e1 0xb34588c675139a 0x26ec1844b138bd6 0x2c5629385509377)) (q (w 0x15ea58bc5271431 0x126258cc57d084a 0x290412b4b1b875a 0x2c7e23f8494963b) (w 0xcc2590c7f50f3d 0x18642b54b238272 0x1e8c593c30b164b 0x1fac3a187df0e4e))))))) (q (q (q (q (q (q (w 0x2b340b247278fe2 0x2cae04082569653 0x22e2501ca030c11 0x185c2c34b2d895a) (w 0x2aa2598c4a9165f 0x2cce1cc839505b6 0x6ea59ac46907d1 0x2c40694b37816e)) (q (w 0x2cee2f186749673 0x19d23f9cb210fe5 0x1f7c3fc49ff93fe 0x2cf634e86309643) (w 0x2cfe2cf85610b31 0xe54160829705c9 0x283c3d14b418732 0x2d0e29184ac941f))) (q (q (w 0x2aee1798abb1529 0x2d16242851d0959 0x12c25a3c4870961 0x51c47c4b4988fe) (w 0x2d363ca87b29697 0x2d3e1b483790505 0x1eaa5a8c52d0d09 0x17142c48657138a)) (q (w 0x26e425449c58aba 0x2d343ab4b538b1a 0xbd410683168eaf 0x2afc0ae4b4d84f2) (w 0x1a7431a4b5587d2 0x18c032833296af 0x2d6e22585fe96b3 0x162a5aec29f035d)))) (q (q (q (w 0xe9c4ef4b5f8c2e 0x2d863ef87c893bf 0x275a5b1c7af0c12 0x17341c383890a2a) (w 0x19dc33a84330822 0x1f143fc860d0c12 0x1eac3d787f50fbe 0x178c31c821b0b1a)) (q (w 0x2d9e3e2860c96cb 0x2d8e2e28b630b11 0x27125b4c05702d9 0x2d8a5b5c6390bc6) (w 0xc6a5b1c55d0bc6 0x2db6087816f0066 0x18224fbc9f70ad5 0x18442c34b6f92ae))) (q (q (w 0x2dce089831a96e3 0x1eba3d1c7df0f45 0x18e44ff4b219642 0x22dc461898693ff) (w 0x1ec63e687b0930f 0x1eaa5bac5270aad 0x171432b47ab9606 0x2dde1df859c9607)) (q (w 0x2de63418591065d 0x1e925bdc3e10add 0xc40b447a58f9a 0xd424a4b7d82da) (w 0x12625c0c16f16ff 0xd424c4b8389a6 0x2e1e2cf8632970b 0x1d4a5c4c1130631))))) (q (q (q (q (w 0xfac307875396c2 0xe625b0c07f08d2 0x2c41644b8b857e 0x84c1df8598971b) (w 0x2e4611b832e971f 0x19b25c9c17d06a1 0xcc18f4b9589ea 0x5f40d54b978062)) (q (w 0x2e6e02c85989733 0x183a5cec1130929 0x2ce25cfc6551336 0x187c3414b39871e) (w 0x189c18b4ba18b3a 0x2e961d683ea9747 0x1a0a5d3c46907d5 0x107c2ac4ba98582))) (q (q (w 0x1abe35780069757 0x15fa5d6c639173d 0x1fc1f54baf8536 0x2ece1a983949763) (w 0xcca5c5cb8b065d 0xb4c4104bb58476 0x2ee61698810976f 0x6f25ddc3c50b19)) (q (w 0x82418d4bbd8162 0x2f06162832e977f 0xfa25e1c6430d06 0x11a42f1860d0ea6) (w 0x2f1e2ae8588978b 0x182255ecabd0635 0x1a223f3c7e713a6 0xb0c0de49d38bc2)))) (q (q (q (w 0xafc19a4bc9866a 0x2f3601c81ae9797 0x2f3e1e2855d0b15 0x2f462e186370cd5) (w 0x207a5e9c2d31001 0x1740654bd585a6 0xb4c40a4bd780ae 0x2f6e030832e97b3)) (q (w 0x124a3d7c7df0f5d 0xb0453e4bdd89ea 0xdec1b5828297bf 0x9d413e838497c3) (w 0x2f8416086d697c7 0x2f9e311868297cb 0xfa25e5cbcb0731 0xa6c2bd4be992c6))) (q (q (w 0x2fb609c816897d7 0x1a125f7c6390ced 0x29643a34bf18c6e 0xbcc5914a5987ea) (w 0x2fd630f857e97e7 0x29f43424bf78cca 0x2fee1bb839497f3 0x2ff601c829f0419)) (q (w 0x25724bdc45312f5 0x17405c495d8076 0x2ff60eb8bfc8173 0xbfa11fc1d9047d) (w 0x170432642ff83b6 0x17ee2de85fa8c9b 0xf6a2fec5bd0bf9 0xeac2b143db874e)))))) (q (q (q (q (q (w 0xf661d383d88ac7 0x8f21dec3a50779 0x764121423d83b2 0x9060ec82408487) (w 0x17722ffc5bd0bfd 0x16ec2ef45dd8b76 0x8360eb820c8bbf 0x83a105c1d70415)) (q (w 0x75c108420f83ae 0x39e1a680e68423 0x17521a6c5bd16b5 0x74411145bd8b66) (w 0x89e0e882268447 0xed2112c1d10449 0xe7c1e743b5873a 0x7ce0e781f2879f))) (q (q (w 0x157a2eac5b50be5 0x73c0fa455f8b6e 0x7de0e781f683eb 0x18c22f9c14913c5) (w 0x16ec51e49e38d2e 0x28f61408b4c8b77 0x2d8221ec5170879 0xe3c5f24b4d85a6)) (q (w 0x25e60e7897896b7 0x1a356c6ad000d 0x1aac00346a58d4a 0xb6359802c800f) (w 0x372355c6c701b9 0x1b2c06e46b38d92 0x1b1e384827281bb 0x9ca364c70b04e5)))) (q (q (q (w 0x1c5415e42738e1e 0xd1639a8344857b 0xfd2365c75b07e9 0x1d841fa47098eba) (w 0x1c3e3b183f48e17 0x10621fac76507e9 0x1da421f44198ece 0x10fe3b5843e8e2b)) (q (w 0x130a39ac7790985 0x1e6c2af44c38ef6 0x1d763ce855e8eb7 0x18722afc7990abd) (w 0x1f5c30e47618faa 0x1d963ed861c8ec7 0x1aaa30ec7d90c39 0x1fd438a46ab8fea))) (q (q (w 0x1cd63fa87348e2b 0x1aca016c7e90059 0x1fa41a246b38fd2 0x1d863f48760868b) (w 0x1d8a21fc7cd087d 0x1e5436147638fbe 0x1b6e3ca86da8d87 0x106206ec79501b9)) (q (w 0x1d0c36244198f2a 0x1b1e3f086c68d8b 0x157a365c7e10d95 0x1f8c352455f8fc2) (w 0x1b263f186c88d4b 0x1bc2384c7e30e11 0x1f7437b46f18fba 0x1d0e3ee87468def))))) (q (q (q (q (w 0x1d6a3a3c7dd0e99 0x1efc003474d8fba 0x9ce3df8272800f 0x1b02385c7bf0e15) (w 0x1e2437146c18f12 0x1d6e3c487828dc7 0x1c3a356c7890d59 0x1d04372470f8f12)) (q (w 0x1bee3a086fa8dcb 0x6a38dc7410e35 0xffc00d474191ea 0xea61d4801a87ff) (w 0x6a1d2c3a50035 0x23cc00d476790e2 0xe6e1cd801a8ed3 0x6a1d3c3a70035))) (q (q (w 0xfe400d43ab8756 0x1016202801a87f3 0x6a3b5c89f0035 0x23f400d477991d6) (w 0x1e0e480801a8ef7 0x6a3c4c8e30035 0x23bc00d4795919a 0x1e6e418801a8f33)) (q (w 0x6a3cec8e70035 0x203c00d47bf916e 0x6e428801a8f9b 0x102200cc0190811) (w 0x3c20447d590ea 0x5600a8408801f 0x1d02204c88b0fa9 0x7742b147419116)))) (q (q (q (w 0x39e0ed80e68ac7 0x1da23b3c1cd0ecd 0x21cc1cd47699112 0xeae0ee83aa8737) (w 0x157a3aec1d50eb9 0x7543a6455f83aa 0x1dae433876a8e9b 0x1dea3bcc8810ef1)) (q (w 0x225c3c1477b9126 0x1e2643c87888f07 0x1e623cac86f0f29 0x209c3cd4799910a) (w 0x1e7643e879c8f37 0x1f323dfc86b0f7d 0x211c00d47cd900e 0x1f5654983348037))) (q (q (w 0x2c9a3ebc5a51441 0x170c2bf47d983ce 0x1f760f3856e8fb7 0x1f7e0f389e7060d) (w 0x1f8617682eb1471 0x1f8e187830903ca 0x1f7e4f787a10fbd 0x3c00a801911f1)) (q (w 0x4cc1d247e99272 0x4cc47c47f5827a 0x2c941834807827a 0x1fac35d87a3101f) (w 0x79c2e286570fe2 0x1ffc39983289063 0x21c6152866890a3 0x109431088758bba)))))))) (q (q (q (q (q (q (q (w 0x263424984991117 0xbdc18d489f89ea 0x4443b548b78402 0xf1c54348cd8206) (w 0x238e25384ab08fa 0x1992473c5e3117d 0x1244212887590ea 0x23be520860e91d7)) (q (w 0x23ce03d846b04b2 0x1a1c47ac29717bd 0x14e41cc83950d0a 0x23ce16988f291fb) (w 0x184439187a50ad5 0x17140f38831060e 0x28865ad83989203 0xe545f082db0731))) (q (q (w 0x2c9e1d684969527 0x2402510ca210729 0x12c2418c8310c2a 0xefc54e4901823e) (w 0x2d8601e831696b7 0x6ba51eca3d05ea 0x19525efc31f17fa 0x1e844b6856b0c22)) (q (w 0x2ffe23283ea97cb 0x1772550caa107d5 0xa6c4f54c018542 0x28e24f5c66d0cd2) (w 0x1a12601c217043a 0xa841064c058c86 0x188c18b8319007a 0xc62603c66d0cd2)))) (q (q (q (w 0xa0a51ec2f5147a 0x2a1a604c2e105b6 0x86c2c44c0b8242 0x27e2606c55d0bc6) (w 0x118c1fa49f98a1a 0x36c0ba445d88ba 0x5d631f867481b7 0x1774607c6230cd5)) (q (w 0x2ff404d809d063a 0x14340ba4c11835e 0x1c4a0bac60308ba 0x180c22e86770c82) (w 0x86c5e3460393f2 0x305617a8b929827 0x305e0b1832504ad 0x15ac2ad85af0b2d))) (q (q (w 0x18041228213048e 0x19cc2a44c198bc2 0x12145304c1b8c1a 0x1f42530c6450a62) (w 0x5140744c1d8dba 0x4140bd82f7090e 0x24e4604881c820b 0x1b7460b4c1f911e)) (q (w 0x28f46044c178e0e 0x1e5c3e88c1a9843 0x4bc00386d09847 0x1c3c3db85bc825f) (w 0x1ede09286ae8da3 0x309603a806d0d5d 0xca2613c9b10a8d 0x1c4c35782ef0242))))) (q (q (q (q (w 0x7a40f18219042a 0xca2614c25904ae 0x30b60908c2b85e2 0x30966168c251851) (w 0xbcc614c14d0661 0x151a618c8db185f 0x10a42ee4c338a1a 0x14bc3f44c358cce)) (q (w 0x1b5c602844f186f 0x30ee05980d09873 0x257261ec0ab0379 0x6bc24b8c11054e) (w 0x304628181190cd6 0x4640d78bfd0639 0x188c6084bfd8a06 0x1c3674bfd97fa))) (q (q (w 0x304626b8c328d9f 0x124a619c427014d 0x31062818c3f8232 0x57a621c5390959) (w 0x1c32622c12101da 0x162a564cc171592 0x2ff442f4c178436 0x1c1c6124c478386)) (q (w 0x2d6c2564c258e66 0x142461287591893 0x30442a48c1b07ea 0x11fc47b8937111a) (w 0x17a4493860f0b8e 0xe1c5644c1b8c1a 0x27e461283f49593 0x1b744ca8c451592)))) (q (q (q (w 0x17a460d87970f16 0x18342e485c70bd6 0x23dc49b888d0c1e 0x14246244ac9924e) (w 0x1f3c51787930a92 0x311c2328ac90f92 0x217a564c24508fe 0x2514564847f1882)) (q (w 0x306e21486689593 0x309632189c31872 0x19a421484ed0fd1 0x309261cc6431386) (w 0x2b24337864f136e 0x309608d84929593 0x312e29b85310fd1 0x2b264868ac91861))) (q (q (w 0x161a626c0ed0d59 0x31462ae8c4f8bc6 0x2b22629cc1d0c15 0x2f4433a4ac986ee) (w 0xc9a5e8c5e90c0e 0x8641954c558c2a 0x3c00a878298af 0x1a3c6024c599282)) (q (w 0x317604d80ca98b7 0x15ac43f4c5f8156 0x302a630c1cf03aa 0x3ac5224c0b824a) (w 0xfac0b2854b075a 0x1c4a522c08108ca 0x5d60ba8603070e 0x12c2301cc191261)))))) (q (q (q (q (q (w 0x46c47c814f16b2 0xddc17983190212 0x3cc3db4b5988fe 0x1ede0b28c4502c6) (w 0x303454e8219079d 0x259c4fa8755064e 0x2043db86d30db2 0x1d1c38882ef070e)) (q (w 0x144c3af870f07ea 0x22342a5854909ba 0x306660888f7126e 0xe1c193824b0f6d) (w 0x1c4c39986dd05de 0xb340ba845d0ffe 0xb346088c19059e 0x23dc49b888d059e))) (q (q (w 0x12d427f8c4a8f6f 0xeb4075811f092e 0x2041f5816502c6 0x28bc0ba8b5b08fe) (w 0x1e2c3c786dd132a 0x223416782cd0f2e 0x2ff20bac8f7126e 0x5d43db4bfd86ee)) (q (w 0x26544c14175921a 0x1ede3cb878b0e66 0xddc6238175124d 0x2ff442f8b5911b6) (w 0x914564890d08fe 0x1545cb809282eb 0x112c22984b5019e 0x14d41538681088a)))) (q (q (q (w 0x270c61c84ff0bba 0x5d44a289b71352 0x243440e837708fe 0x193c56482cb05a6) (w 0x15a2049c24502a6 0x23a447d81758b8a 0x24ea4c1c39d0746 0x2b262d985b90cae)) (q (w 0xd8a5acc6391605 0xcfc36383638e6e 0xe34139873c867f 0x16e419f47378676) (w 0xef219fc65d0caa 0x6bc24b84270076 0x16e432a4b978232 0x306623f8c3e97fb))) (q (q (w 0xd64622c63d0cb1 0x9542ae8602988f 0x56418e81df0ad6 0x582301c92701d6) (w 0xf3c61680fd024a 0x303433986cd0e96 0x1ccc28d86cb0e12 0x1f944fa87f10dba)) (q (w 0x180c0b04c638876 0x12d4344811f0c46 0xebc631850d128a 0x2a741f583bf0766) (w 0x181c28485e10102 0x11fc47b89370a8a 0x217c1ba890d1862 0x28bc3f887070dba))))) (q (q (q (q (w 0x1fb43e587eb0f46 0x223419f87ef0f26 0x70c2e282cf059a 0xc040498943124e) (w 0x217c2328c1909a6 0x2912301c90d0386 0x1fbc36e8a2f0f26 0xc0419f87f10fd6)) (q (w 0xb3449385c5111a 0x1252522c47f059e 0x49446d4c6381d6 0x3b408f8a87129e) (w 0x7a4386816502c6 0x25b45f28c47049a 0x29dc3cb878d0dba 0x23dc49b888d148a))) (q (q (w 0x250c49385c5121a 0x180c16782cd0126 0x137c60c885e8c07 0x24343018a4589a6) (w 0xcfa301c0931286 0x2f9412b81e3042a 0x1f443e380810e0e 0x14e434485e10c12)) (q (w 0x195431b8639128a 0x249c2e2888d0602 0x1f2c232860e867f 0x70c618833f0fda) (w 0x180c4a185c5121a 0x2ab219fc093124e 0x52c47c4c6588ca 0x53c5a54c67828a)))) (q (q (q (w 0x171419f8c649697 0x180c0498943124e 0x24c4868943148a 0xabc15886768127) (w 0x180e34789c2867f 0x12c2522c0eb02c9 0x315419f4c65829a 0xc6262ac2af055a)) (q (w 0x53450c4c6985e6 0x31b62db856a98d7 0x31be0a781470ef5 0x31c615782ad0659) (w 0x2ff2639c2af064d 0x73c12a4bfd8b66 0x1b3c07e4c7583a2 0x146028858a81fb))) (q (q (w 0x1b3e15882ad178d 0x31de1bb837510c1 0x14263cc37718d1 0x15742b44051809e) (w 0x31f6040825498f7 0x2a5263fc4590ebd 0x105c2b74c8186ee 0x16d433a4c838826)) (q (w 0x11fc24b4c858b72 0xfa2644c3ad190f 0x16cc6364c8b8102 0x174c144865698db) (w 0x323e5538656991b 0xe92648c45907d1 0x2040b24c938082 0x174c52d8c8c992b))))))) (q (q (q (q (q (q (w 0x2b4e0368ad28ba7 0x3c00c80150ef1 0x326608d877a992f 0x59464dcacd04b1) (w 0x32260758c88993b 0x327e23f8119092d 0x1a22649c1d71925 0x190433b4ca18c6e)) (q (w 0x125421185069947 0x67e0cf80d0994b 0x329e4018503103d 0x1e22654c94d02c5) (w 0x242c00c800f002a 0x32b651883ea9957 0x187c3444caf8a92 0x2d2e5a584ae9963))) (q (q (w 0x321a659c47f0969 0x1e5c1d686dd148a 0x32d62a48caf148b 0x1b743af8c2d0d4d) (w 0x1e5c1d983af0e66 0x1a9e040854b1542 0x12ca616c6470cd5 0xfaa65bcc671896)) (q (w 0x196a65cc6d90eaa 0xa2465dc56b0c22 0x25b43d0828d050e 0x32fe1d983e6997b) (w 0x31a61ba811918d1 0x304c3a38ad3079d 0x19cc3af86dd13ea 0x1a9c1d787970f16)))) (q (q (q (w 0x2045578aa10a96 0x1fa2353c50d0a26 0xb2c1cb4cc189fe 0x331610d82549987) (w 0x19d2663c40b0fd1 0xd2c51e4cc98bc2 0x108c1de4ccb8c9a 0x424666c493092a)) (q (w 0x309c4a8400b8016 0x2a5455d820c984f 0x12542698af8999f 0x3c1de4af98922) (w 0x124c24a842319a3 0x335639987b499a7 0x335e289850d0e1d 0x3366289850d0ebd))) (q (q (w 0x316235ec6bd0df9 0x2be262cc9410032 0xefc4804af988fe 0x1b643aa8a9c99b7) (w 0x12bc1df811f02c6 0x58a66ec47f095a 0x337e12b8acd959a 0x2be657c83ad195d)) (q (w 0x11c2670c5c50c1d 0x75c18b4ce38882 0x20466e4ce583b6 0x1d2e3a583ce99bb) (w 0x594673c94d0a91 0x18e4353897099d3 0x33ae1eb84b08d4f 0x119457c4ced8296))))) (q (q (q (q (w 0x2be666e85090102 0x6a656ccad0a89 0x200a66ec1190236 0xe3c01d803501aa) (w 0xc7c1de8ce306ea 0x12544f08c930846 0x11fc00583d719ba 0x33be0a58cdc99c7)) (q (w 0x104678c375063d 0x108c26283bd0a0e 0x12c4677849513c2 0x2c2d48ce3095a) (w 0x14fc34c847f0c66 0x71c0e18093048a 0xdd46724af995f2 0x2be43184ce3908e))) (q (q (w 0x18ec32a4af98126 0x33760848cdc99df 0x16642ca82c50479 0x158e2df856299e7) (w 0x19325b0cb610631 0x91c3044cf58992 0x33de3e5856b178e 0x19d267cc4870751)) (q (w 0x1e0a67dc5471362 0x18e433a4cfd8296 0x340604e81ae99ff 0xc62681c0b101a1) (w 0x32a682c11906da 0x1ca412a4d078156 0xdd461083909a13 0x70c0e388531022)))) (q (q (q (w 0x342e43c890b1843 0x343626f8c6910a5 0x343e3f7879314ed 0x244431c8d0b0caa) (w 0x24142e282450d26 0x18c40498af91a1a 0x1a643184d0b8126 0x342c688c90f1a1b)) (q (w 0x2e5a685caf90126 0xdd408c83190c52 0x1a9c26984df10a6 0x2424470887708ca) (w 0x342c46789050b8a 0x11142ff46a795f2 0x244461086a69a17 0x21e448582450d26))) (q (q (w 0x24c3188af90126 0x24e0498af91a22 0x15a2353c06f02c5 0xef22e8c3af0ba2) (w 0xe741f14af9884a 0xbc0684c21873e 0x5143bc4d1381a6 0x165457d85969a2b)) (q (w 0x346622583da9a2f 0x3c1d3458f8b1e 0x125427984e701be 0x25ca68dc0630922) (w 0x347e0e18d1d89be 0x29a690c1c71509 0xbe06880d3005e 0x84c691c11f0669)))))) (q (q (q (q (q (w 0x178c31c899c9a4b 0x178c31c8b109a4f 0x34a634886309623 0x280a695c10302d1) (w 0x2e72501c5c50c72 0x2db401a8d2d8c52 0x2f161e28bc49a5f 0xd0a698c05907b5)) (q (w 0x15c5cd43438276 0x34ce01a876a9737 0x129a69ac6930c61 0x26bc2534d378c26) (w 0x15a269cc547135f 0x1a3c5104d3b8b86 0x34f634786d69443 0x6da69fc08902dd))) (q (q (w 0x27ec2584d418162 0x11241ed4d438282 0x121c6a2c4b1095e 0x4dc044876a890f) (w 0x351e0b4816f0262 0x20c6a4c13702d9 0x17941e185869a97 0x1834555854a9a9b)) (q (w 0x1042ba820c9a9f 0x5a402a816e9aa3 0x355601a816e9aa7 0x355e53c86131a71) (w 0x832539ca730cb9 0x356e18d8d59957a 0x19aa6aec5d90cd5 0x120424b4d5f8536)))) (q (q (q (w 0x358e17083909ac3 0x59a5afcb5f1291 0x15e26b2c10b0112 0x170c6b3c59f0ac2) (w 0x50c0a4876a9ad3 0xbcc5ed894e9ad7 0x35b61e284aa97b7 0x8dc2fb8be7065d)) (q (w 0x35c603082409adf 0x35ce1b48c090731 0x35d61be85031351 0x345a6bbc2cb0c11) (w 0x18ba6bcc59f0ac2 0x17a433a4d7b8b3e 0x48c09386ae9afb 0x35fe3af83f511c6))) (q (q (w 0x1c526c0c29b0725 0x25842f483c1087a 0x26e42c3443d932a 0x5d26c1c4ab0e2b) (w 0x26e42c541758aba 0x27364e686069b0b 0x12426c3c5e31676 0x11fc2484d89875a)) (q (w 0x35ce6b983949b17 0xe5434382c1169d 0x30241c84d8d8732 0x364634986849b1f) (w 0x2e9a6c9c07d1789 0x27d45984d9580fa 0x1d3c1f44b3192c2 0x366659086769b2f))))) (q (q (q (q (w 0x15aa6cdc14f1691 0x6cc0d44d9d8aba 0x34e623d8d389b3f 0x19726d0c4d50a16) (w 0x136c2e58a7712de 0x369609484a89b47 0x369e248803f0925 0x152a50fc08d143d)) (q (w 0xbdc6494da98386 0x57a6d5c31f0632 0x36ac24b4dad81ea 0x36c62f08d789b5f) (w 0x36ce34382c70379 0x1a1a4c9c47f1325 0xdd40c24db58a52 0xdf433643498692))) (q (q (w 0x36e62fa859c9b6f 0x36ee1d1839f182d 0x1a1a6dec37d0cd1 0x140c3354dbf8a5a) (w 0x190c1bd86669b83 0x1aec3d44dc38bb2 0x12bc22484b09b8b 0x372638e83089b8f)) (q (w 0x1a2c6024dcb8fa6 0x373e37f82589b9b 0x374624984230929 0x15b2652cca50925) (w 0x22726e9c7230f4a 0x154a6ddc8ed1b76 0x11fc1a14dd589ee 0x375e59085868687)))) (q (q (q (w 0x2a326eccb3d11ed 0x1d92546c7b314fe 0x13cc24c47658eea 0x3776348862c9bb7) (w 0x12ba6efc47f0959 0x12ca6f0c4ad00c6 0x37826f1c14b07a6 0x113c2ff4de588fe)) (q (w 0x379e2cc85950472 0x12c26f4c14b0969 0x2045194deb80c2 0x15a44ab86069bdb) (w 0x176e2ed820a9bdf 0x260a6f8c61f1a2d 0xe741cf83e31572 0x37ce59e88e4873b))) (q (q (w 0x23ea6fac07d02c5 0xba41844df78d32 0x37ee07583089bf3 0x27b21e9c3d30969) (w 0x18846f04dfd821a 0x38065d5866c9bff 0x6aa701c4f70925 0x14b42aa4e0586ea)) (q (w 0x382624183a89c0f 0x177a705c4830925 0x11143434e0d854e 0x18843324e0f8886) (w 0x106c20f84911c23 0x385615285de9c27 0x18ca70bc1030735 0x29fc6104e198b46))))))))) (q (q (q (q (q (q (q (q (w 0x384a70dc5870f66 0x258c6104e13883a 0xe8423289491c3b 0x16942cf8dba9c3f) (w 0x1d3c3d089f51306 0x232c3198c210ea2 0x376447284650c9e 0x386a465c6311bee)) (q (w 0x36ee1d1839f0bc6 0x385a6ecc9b30cf5 0x4ec50c4df78222 0x386e08689e09c2f) (w 0x12b2465c8cb11ed 0x44c4f04e2187b6 0x389624284ae9c47 0x5b2713c1411431))) (q (q (w 0x38a609e8d9b00b2 0x18c2715c4570aa9 0x38742524e2d8d16 0x34d447f851108ca) (w 0x387647b83a1073e 0x37da6ddc4651b75 0x232c23f84951c52 0x37ce6f98e1d11c2)) (q (w 0x23da70ec4f50921 0xfc0b54df39be6 0x36ec472416b806a 0x34d4476869d11fe) (w 0x36ee47b8b870c62 0xe6c6fb84831ba1 0x162c476823b077a 0x232c1d1839f0426)))) (q (q (q (w 0x1e7c4fa83351be6 0x37cc465816b1306 0x31e26ddcdbb0c9e 0x36044e14e2f8226) (w 0x36ec68688fa9c63 0x37dc6aa4dbb91ee 0x21cc6dd813d0fea 0x313a6ddcdf31196)) (q (w 0x89a627c3a3073e 0x6041a84df38dee 0x37de4c4832a8303 0x12cc25783d719f1) (w 0x13ec04e81a899f3 0x38d616085fe9c67 0xfd24e4c2d71391 0x275a71bc4170972))) (q (q (w 0x82a71cc3870712 0xadc1114e3b8082 0xc6a111c5870b16 0x23f271ec2f30232) (w 0xdc461648fd8d2a 0x643cd4c2d8506 0x38fe41e800f002a 0x1ac624181090d61)) (q (w 0x259c09489890651 0x1abc71b4e4192c2 0x19641848657004e 0xc41314e37860e) (w 0x1f841844e43807a 0x391634c8bfa8fc3 0x285631c835f1429 0x7d2723c35d0cb1))))) (q (q (q (q (w 0x1ab4378812d18ae 0x1972724c7110e1a 0x114c2fe4e4b8522 0x392c1834e4d858e) (w 0x392e4b689ef06ba 0x281a727c6231715 0x17142b54e518a22 0x1c0c169824e9ca7)) (q (w 0x234397880510ca 0x1d9c034832b0112 0x4c409b816f10da 0x73c0e981d10272) (w 0xfaa127c169023e 0x26e425548059502 0x2daa4dcc3c5179e 0x37c3b34e5583a2))) (q (q (w 0x1d9a72bcabb0632 0x1d9a72cc0df0236 0x1eac2c44e5b8286 0x225434983989cbb) (w 0x3434448887f1caa 0x8dc44182bf06a6 0x7360e688871552 0x1840e682091cb5)) (q (w 0x395c0308e5914ba 0xbcc19782f300c2 0xf142c541cd929e 0x21fa443c1d503a2) (w 0x221c441859f1ca6 0x39563d089f514bb 0x17146308a0f0ca9 0x5042584a0f90fe)))) (q (q (q (w 0x220c2f185889caf 0x2dcc2ba8b9c9cb3 0x73c0e88c7c9cb7 0x27660a789d898fb) (w 0x129a0e6c1cd1119 0x13042534e5f8a12 0x398603d81648983 0x18d2731c6290635)) (q (w 0x18c44464e658b4a 0x39a663e88649ccf 0x399e73386991119 0x1832735c1c51509) (w 0x14243434e6d9482 0x1cb433b4e6f8bc2 0x39ce2d286329ce3 0x2042f18e5d18e9))) (q (q (w 0x16942cf88651106 0x211263ac1d503a2 0x134c26f89e10232 0x2cea72ece671122) (w 0x1d9c3fd8de50a12 0x16246aa82f70f62 0x178c0898b9d1cb6 0x167c63a8883104a)) (q (w 0x74423f8e5d141e 0x34d444a863903aa 0x1d9e3198e671122 0x1d9e3b38b3d10f5) (w 0x297263acd351129 0x1cac39787a10f62 0x5b252ec1d5039e 0xcac0948825023e)))))) (q (q (q (q (q (w 0x73443681d303a2 0x1bf20e6c76710ee 0x1a412a86ff1caa 0x73c0e88a5d039a) (w 0x21dc733889103aa 0x27dc44341cd8ece 0x168c43f88830b8a 0x73c0e688650b4a)) (q (w 0x21dc733889103aa 0x36c444141cd8ece 0x18ca3b3c6751676 0x144433a41cd839a) (w 0x137c2a5486d8c72 0x7360e6888c93ef 0x211252ec4671465 0x17146304e558386))) (q (q (w 0x7040b24c6190fe 0xc341af88449cb7 0x73c0e980eb021a 0xf6272ec1cd10d2) (w 0x39d62cb8e678896 0x27bc127ce5d049d 0x1d9c2328a669cef 0x21ec2b6851110fe)) (q (w 0x134c27b83ad112a 0x73c24984951a6a 0x1784303476783aa 0x3d43b388449cf3) (w 0x27bc0e7830b01d6 0x21a43b084790f42 0x1d9e0e981d5039a 0x223273dc5a518c1)))) (q (q (q (w 0x1d9e73b88250ece 0x1d9c446863918e9 0x31d620f85788ecf 0x134c73bc4790925) (w 0x225431c8a0f0fa6 0x1e7c35d86931cba 0x220c2cf8c610f52 0x74c3188633110e)) (q (w 0x22343b387ad03aa 0x3976319888c941f 0x221c44185a31cd1 0x1bfc50788251cba) (w 0x1d9e44687670f5a 0x27ca443c2f9065d 0xa9c2ee49f386a6 0x1a5c3164a0f885a))) (q (q (w 0x39a631084969cbb 0x1d9e3b38d0d1121 0x223273ec4430ab1 0x201463e47678ece) (w 0x13dc43d84650102 0x12542498845075a 0x73443480eb01ea 0xc2c3b3887708fe)) (q (w 0x73443481cf03a6 0x1c8c3818c7c839b 0x395453b41cd839a 0x3874269850310f6) (w 0x15b444883ad0922 0x1ecc3d087931cf6 0x22542f185890f5a 0x168c43f88831a6a))))) (q (q (q (q (w 0x73443286330b4a 0x11fc0ea81cf03a2 0x39620e6c76710ee 0x27d43d28c610b3e) (w 0x7540e8871d0e46 0x224469a8895049e 0x18cc0e688251a1a 0x73e046816e839b)) (q (w 0x2f720e8c4f91c01 0x193431541d388fe 0x7561a780e702fe 0x369a127cb211675) (w 0x73444644f989a6 0x1d9e6dd882e839b 0x1d323aec3a30eb9 0xe8c2af474d8746))) (q (q (w 0x20162168e0c8abf 0x121a412c68f1b85 0x16cc36844878022 0xfe01f8d548da3) (w 0x174a417c69b1525 0x145c21e45d3850e 0x11dc1fb8474887b 0x2e241800a88eb)) (q (w 0x2d1a21ec45b0879 0x3cc626447781be 0x262c4f44845839a 0x28da432c5030232) (w 0x283c0d748698102 0x28e243dc66d10ef 0xabc19d80d900a2 0xcac128830b060e)))) (q (q (q (w 0x1ccc38386bb14c6 0x21fe0e6821b05d2 0x21fc1288289060d 0x86c17487070d76) (w 0xaec35e825090ff 0x1af6609821b0d9e 0xa402880d90d59 0x259c185856d0656)) (q (w 0x1bfc37e89ef0f42 0x157419088cb05d2 0x1b3e0e6821b03ce 0x1aec43f80210615) (w 0x21fe19088cb05d2 0x21fc3d483df0ad9 0x1c44367825510ff 0x1af42ae821b0b16))) (q (q (w 0x304c2da81e705d2 0x16d443f46bd839a 0x86c2c582551826 0x7c418546cf8aba) (w 0x874036825490ff 0x2236212866c9107 0x22464b389611bed 0xf1423e81230951)) (q (w 0x27a66e9830a912b 0xc9a51bc5a504c9 0x162251cc33b067a 0xac41578a93954a) (w 0x1042ba83bc954b 0x11942e28a72968f 0x31361e285869827 0x4a40b04c618aba))))))) (q (q (q (q (q (q (w 0x325e4928c9698fb 0x129a6aac6430c55 0x2f943c64dbb8246 0x1e0a6e1c5c514ee) (w 0x14626e9c13f026a 0x12a228cc7090f0e 0x171c2b44787878a 0x12d2700c617075e)) (q (w 0xbc41954e0d890a 0xadc2ea4e558256 0x7de14381f69cb3 0x5a2087c10f1a7d) (w 0x2dca080c1350202 0x26e209ac1131ab2 0x71440e49b9823e 0x14ec29987e89a7f))) (q (q (w 0x19f633e862a9ab3 0x2c0a73dc5f70d11 0x9840b74a5b94b6 0x39f673e855284c3) (w 0x183273fc68b0d01 0x35f2740c2ad056e 0x1e843ec4d7d8c26 0x183414686d09d07)) (q (w 0x26cc59d46d18c0e 0x42445b800a9367 0x10542e489d6916f 0x3a160e6856d0ad6) (w 0x3a1e31f85150ce9 0x73428a851713ad 0x11bc236800e9d13 0x1a363468c049d17)))) (q (q (q (w 0x3a3643a85d90cc9 0x151a747c625092d 0x2d92748c549081e 0x7343f14b65839a) (w 0x300e0e68c028fc7 0x1a350c1cd0d41 0x7343524007839a 0x1abe0e686ae8d4b)) (q (w 0x1ab2543c1cd150d 0x73438846ad839a 0x1c4e0e687128e23 0x1b1a386c1cd0e19) (w 0x73436446c7839a 0x9ce0e682728d93 0x4ba471c1cd11c5 0x7344eb412f839a))) (q (q (w 0x3f60e680fc93af 0x302a39bc1cd0e6d 0x7346bf4c0b839a 0x38e60e68e389aff) (w 0x38da3f0c1cd0fc1 0x7347244e37839a 0x275c1d78568839b 0x3fc08588f89c93)) (q (w 0x3a4e403833281ff 0x3a5635686f90449 0x1c423c0c70b0f01 0xf242c54e978d5a) (w 0x24140f388a09d33 0x7d435686f29d37 0x3a7628b867a83eb 0x1832500c4651401))))) (q (q (q (q (w 0x543ce4e9f88ca 0x3a8648c8019001e 0xf8a751c6af07e9 0x298a752c4590782) (w 0x87c2f783891ce2 0x2236211888c9ce3 0x992753c1e70615 0x6ba754c26b0066)) (q (w 0x252a755c2a7054a 0x1df4271494b83b2 0x9c0fa4ead8d96 0x36020fac3070612) (w 0x10cc3034d81854a 0x143c285875e8867 0xcc41148a709d5f 0x107c2a84a71866a))) (q (q (w 0x189c1a84eb18852 0x84c5bb43518c3e 0x3ace0498ea096ef 0x3ad617481290651) (w 0x96275bc35713ad 0x36ac6964eb983ce 0x34b60898d530632 0x36ae2cb80650b29)) (q (w 0x5ba6f4c3d71bd1 0x298a75dc16d01be 0x18e44bf4ebd8436 0x5b409f874092ff) (w 0x11fc7104ebf9d76 0x17344eb4e219bca 0x3b0e30c8c4c9d83 0x3afa762c6930d05)))) (q (q (q (w 0x1af2763c16f0222 0x3af418383870526 0x27d44b389ef05d2 0x1bfc3d0856b0dfa) (w 0xcc235ec55d03ce 0xcd26b8c32f1ae2 0x4440b74ec9829a 0x3b3635e82509d97)) (q (w 0xf8a767c10d02cd 0x287412c4ed1878a 0x96450e83069da7 0x224276ac1e705d2) (w 0x4a42554ed78252 0x3b6e0408ba49db3 0x2b4619b83bf15a1 0x15ea76ec5c50c11))) (q (q (w 0x186c6d24edf83be 0xd41de4ee18656 0x43424c816f1dc7 0x25c426984df10ba) (w 0x101c64b85c50c72 0x15e2203c40307fa 0x1d82772c57b1c76 0x1d343b04ee788fa)) (q (w 0x3bae1df8a9a9dd3 0x129a776c3bb0afd 0x1845b44eef8256 0x3bc623f8e1c96d3) (w 0x13d4779c47f1b4d 0xa3c149856a9deb 0x3be615d89d69def 0xde0d680370355)))))) (q (q (q (q (q (w 0x3b3610d81e71d99 0x12625afc3c516bd 0x1bc43864efb8232 0x20412c46f183e6) (w 0x8fc0328d9a9dfb 0x1946f5423f8482 0x25844fa8b5e9b37 0x37ae29384ac96bf)) (q (w 0xf6a77fc7130f85 0x179c4eb4f0180ca 0x18444fa8c4c9e07 0x11942a489b30f16) (w 0x1be2782c5110bc6 0x3c261118f078d5a 0x28bc6bf83b307d5 0x1f943f58961087a))) (q (q (w 0x101a785c8f10b62 0x101e23285650a22 0x43c3a080831d7d 0x134c71141018202) (w 0x40440d82d3175a 0x3b1c77184948203 0xd7c23f885d021a 0x242c08088c31062)) (q (w 0x17142b283fd080e 0x4062328d0d127a 0xc64203c6290925 0x2a7240dc1190e83) (w 0x275c21e83c10e9e 0x206c461835d06ae 0x21747858b0306a6 0x134c26a84df09b6)))) (q (q (q (w 0x16c42888b1312e2 0x18e423285c511e2 0x1d4462445b18102 0x17144b88be50a12) (w 0xef4248481b88ca 0x206c2698da710bb 0x24c46181e708fe 0x40441e85b11216)) (q (w 0x18c434989410c72 0x18cc1fe85a31156 0x4062b28d0d127a 0x1ebc6ce82470b11) (w 0x142471043fd8f42 0x24bc20184651b0e 0x33da2d8c5c50c72 0x1fac3f689f50f46))) (q (q (w 0x242a40dc55d0fca 0x11946c345b18b62 0x25042e286390a22 0x1a4c4a085b10d26) (w 0x24f4080892f0c62 0x2cf448c41019a1a 0x185c62641018202 0x1fe43b887af1292)) (q (w 0xcaa2d8c51110da 0x20f610d858d19b6 0x1ebc41e8ec911b1 0x2cec3ff87f90e66) (w 0x3884315850905ce 0x9fc2e0847f047e 0x169445585bf0806 0x178c2d8890b0c72))))) (q (q (q (q (w 0x1a4c4a0869d1232 0x24942cf892f0c62 0x18cc686893d0202 0x8fe1a983908203) (w 0x119413fc5110a89 0x15a455c83e28807 0x125408685068b7f 0x4340b445c18922)) (q (w 0x17242e389d69157 0x236659886d29187 0x21464c2898910a1 0x3132478ca2d1675) (w 0x23c43fc86170f5e 0x23c61e285e31676 0x2e0a485c08302d9 0x79c1834919875a))) (q (q (w 0x24be5418a76924b 0x394a49ec05f07b5 0x1c324a0c55d03ce 0xd4c1844a2d9816) (w 0x2e0e2888ed89507 0xc1a624c0ef1d45 0x17b433a4c4d85d6 0x174c74b45ed8a26)) (q (w 0x388e601858a99ef 0x120c17d814315e9 0xfac209854a95eb 0x84c1974e5388be) (w 0x3afe04083ea9d2f 0x3b1e3868219150d 0x3b6631d84b90ca9 0x151c2a484d508b9)))) (q (q (q (w 0x48c09386ae9dc7 0x3c3603a8a869e17 0x195a787c21b0659 0x275c788c63d06ae) (w 0x3c562f5870c9e27 0x2cea58bc14d162d 0xa343034f178c72 0x105c3034f198c1a)) (q (w 0x3c761e38a869e37 0x4a402580491dc1 0x3c7e36486f49dc3 0x3c8632a840f0c0d) (w 0x892791c6950d0d 0x40449c4f259e3e 0x1a6c27e8db68203 0x24e608b8aee89fb))) (q (q (w 0x1622793c03b035d 0x178c59d8f298c22 0x3cb610d8b5e9e57 0x2a1a797c2bb0c19) (w 0x1b3407d4f31825a 0xaec2c440fb8d42 0xa4c30746cd8566 0x3cce23285448527)) (q (w 0x58279ac0590969 0x1a3279bc06d024e 0x4b4357468d8a5a 0x96415682269e73) (w 0x1ec12c4f3b84aa 0x3cfe02982549e7b 0x301a1c6c73b0719 0x195a7a0c3770d36)))))))) (q (q (q (q (q (q (q (w 0x7dc12b4f438c7a 0x5f40db41f784aa 0xd9413987389e8b 0xd961e083f484e7) (w 0x2f7a39cc2ef0e21 0x85c4eb4bdf86ea 0x37cc3864f478796 0x2ac04180669be7)) (q (w 0x16e42db87d29e93 0x10dc31f83f49e97 0x25e27a6c67b0cf2 0x15fa4bcc2e903c2) (w 0x79c4bc4f4f8bb2 0x19e055806692f3 0x3d46320833b0cf1 0xb3412b82b70c15))) (q (q (w 0xf14387875c9ea7 0x1d743e94f558782 0x3d661be884c9eaf 0x3d6e16782cd0e19) (w 0x89a626c3571899 0xf041e283f50df6 0x3d7630a86548df7 0x3d7e0de84530d11)) (q (w 0x95279fc04b1e7d 0x3cfc254804f008e 0x76c0ec832e9e7f 0x7841ad830e9ec3) (w 0x37609580dc9ec7 0x3d961e3807107cd 0x3d5a7b3c21b0b19 0x30aa338c6710bc6)))) (q (q (q (w 0x17641054c2b8256 0xa0e08082829eaf 0x1f5252ac10114a9 0x4043eb47d58202) (w 0xdc608083708faf 0x28ea1b6c10106d9 0x4045544a3b8202 0x2d3e0808b4e9553)) (q (w 0x2cca5f0c10117c1 0x4040074b338202 0x27ae08089ea801f 0x52604c1011811) (w 0x40400c40158202 0x334e0808cd28033 0x3412668c10119a1 0x40468d4d058202))) (q (q (w 0x28860808a209a37 0x35ca6c7c1011b1d 0x4046c64d738202 0x20be080882e9b1b) (w 0x30b24e4c1011391 0x4047454c2d8202 0x29c60808a709d17 0x1f4a080c1011295)) (q (w 0x316c464494b85de 0x3dae19187d29ed3 0x181c2ea82cd0c1d 0x3dbe098877a9edb) (w 0xe424a5c63d1295 0x3c3df4f718596 0x3dd60a483349ee7 0x14621b1c6c706c5))))) (q (q (q (q (w 0x3aac2ee45199c72 0x3dde0d7866b085a 0x3c00c80150f31 0x3dee31e83629ef3) (w 0x3dce00c80151ee5 0x1a12035c06b07d1 0xe427bec3310c46 0x643b54f7f9392)) (q (w 0x27241cc4f81801e 0x3e1620a86069f07 0x3e1e1ca836b1f05 0xc1a028c0510445) (w 0x185632c82238c2a 0x6f27c4c3c70951 0x36cc5fc4f8b9c9a 0x3e260968f889b67))) (q (q (w 0xcc27c6c5c50add 0xda47c14f8f823e 0x32a7c1c695072a 0x5f41414f918162) (w 0x6bc0d5809b1f27 0x80454a4f9586e2 0x6400a801a9f2f 0xa743364f99801e)) (q (w 0x3e760ef856a9f37 0x18327c0c0151f01 0xacc1124f9f8bce 0x395672a8c2b1f43) (w 0xcba7bfc17d1efd 0x3dfc0d54fa38c4e 0x10ac17180a49f4b 0x3dfc7d281a70722)))) (q (q (q (w 0x75c64088929eff 0x3e9e34d8f869f4b 0xc1a7d4c5eb0ced 0x2a241414fab8522) (w 0x3ebe2f586089f5b 0xe527d8cbe10729 0x103c1f14fb386fa 0x5240a188f89f6b)) (q (w 0x168c73a85989f6f 0x3ee61a685969ceb 0x2ffa7ddcaab0c19 0x2c842c64fbd8052) (w 0x3f0672681ba9f7f 0x1dd43d887fd1e55 0x168c3174fc38ee6 0x19d46d888be9f8b))) (q (q (w 0x266c5814db19676 0x3f2609b88f89f8f 0x11bc3f44fcb8262 0x29f460a4fcd88da) (w 0x36146d24fcf8506 0x3f46094815e9b0b 0x20727e9c52b0fd1 0x21462f4fd5838e)) (q (w 0x10f41e08d9698bf 0x2dc62f18b709faf 0x2c227ecc5d90505 0x21c3c14aa7954e) (w 0x3f76599881e9fb7 0x177a7efc1310ef1 0x19927f0c57b084a 0x16fa5d5c8751756)))))) (q (q (q (q (q (w 0x3eba7f1c4650b8a 0xa1c3044faf867e 0xb7e16f8c5e9fcb 0x162262fc6931269) (w 0x3b027f3c5e7043e 0x13ec00c4ec18b96 0xadc33b4fe989d6 0x3fae2cd8930856f)) (q (w 0xfa265cccb902c5 0x1bc5f44fed8eaa 0x147c29487e89fdf 0x3fc62848d908a3f) (w 0x166a7b7c1371edd 0xf146284ff38bc2 0x29367268a4c9feb 0x6f27fbc5f507b1))) (q (q (w 0x2fac1334a4d949a 0xf1c751426783fa 0x4dc098878297d7 0x3e763d18f9c9ff3) (w 0x2f1a7fdcab702bd 0x77c6ce4d999b32 0x90e15f82429ffb 0x1dea7ffc2130655)) (q (w 0x1cda800c1430292 0x3ad419590038566 0x11945868948a00b 0x181c1d68d68a00f) (w 0x252430887149ad3 0x144438ac8f1078a 0x11ac2a550098bc6 0x19245a8500b838e)))) (q (q (q (w 0x107470787e9201b 0x403e29685530aae 0x6a2808c52d0aa5 0xd74801501382fe) (w 0x405e37b8eaea02b 0x3fca754cea90421 0x1d4c3034ff3877e 0x1a6c288891aa033)) (q (w 0x167280dc64f136e 0x17dc36b501d87b2 0x1a062fa8680a03f 0x2512810c2d713d5) (w 0x408e2848511180a 0x35e2812c28f04e5 0x1f143035027869a 0x178c38a5029887a))) (q (q (w 0x181c55585488e2b 0x33266648d16a057 0x25e2816c9f50d9d 0x29b4253497983ca) (w 0x8641e38ace94db 0x40c602f83d8a05f 0x40ce46a859f11a5 0x40b281ac07f174d)) (q (w 0x15ac3d4879f0e0e 0x26a2816c55d03ce 0x1fc54d503786fa 0x1a0c2278c04a073) (w 0x399c679503b8c86 0x2a2e0e38a8a9ccf 0xb843238c3513d5 0x30d61cb8c0905b6))))) (q (q (q (q (w 0x2534730c1c71cc1 0x215a81ec1c7150a 0x40fe44088151ae6 0x3c7e11281ed1e3d) (w 0x3cec12c86f71eb5 0xe641b58c08a083 0x582822c3952087 0x3d847d84c9b9936)) (q (w 0x411e7b187e29f63 0x1f62824c17b12a5 0x17f23ecc30f13e6 0x25e418549f3858a) (w 0x413655b8160a097 0x26a421484c50fd1 0x40ec2fb8be11386 0x29b2602cc051a7a))) (q (q (w 0x29a2827c12d0432 0x17ac4eb4a698b86 0x15e47ab857ca0a3 0x414e03085989eaf) (w 0x94a82ac5f71a79 0xe4419a82cb0426 0x27d44ca8f2aa0af 0x416e09c8bcaa0b3)) (q (w 0x2f827dccfb90b31 0x40841cb5055a0aa 0x417655b830ea043 0x1fa2278c4f10cd1) (w 0x6ac0d7817f0146 0x3b9414a857a8147 0x3fce1098ff2a0bf 0x388e17682eb1c45)))) (q (q (q (w 0x69a830c6451f01 0x18dc6645063854e 0x17f436b4cc98c3e 0x2dbe5b78d9ca0cb) (w 0x31b2830d06110e9 0x5b23f9cc850fe6 0x191c7ec50678272 0x175c28286649fb3)) (q (w 0x178c6bc88388a0b 0x187c77250698bc2 0x1b40b14ee58cca 0x17846bc88bca0d7) (w 0x41be7838226a0db 0x41c6334901f06e1 0x19b2839c41f10e9 0x3f661b886691fb2))) (q (q (w 0x1992832d03b20c9 0x8dc19b5073a0e6 0x165411d83d8a0eb 0x2b2a83bc5ff0b2e) (w 0x344a7cdc5d91f36 0x12fc0bb4e8b9d16 0x10f42f48b66897f 0xeb47ab4b6788b6)) (q (w 0x2a065408bfe9eaf 0x1a22781c5e51e05 0xc1a7c5c1391f16 0x42c560507983c2) (w 0x6ac09b80fe8217 0x41ee04188f89583 0x4072817c12d205d 0x2de05b80b5058e))))))) (q (q (q (q (q (q (w 0x3832619c03b1865 0x14ec59b4e0d8a5e 0x2d4634a8b50a03b 0x3f3a06ec2f101b9) (w 0xe8c7aa436d86da 0x3b062d98ec08747 0x403a461c5b31185 0x16d47814f558d2a)) (q (w 0x2de16180b69e07 0xcc2552c21f1549 0x1472a4fcf8c46 0x3f5e22d8fd69cab) (w 0x1bea367c1e70d9d 0xe7c7a646fb878e 0x3d1e1cf8f469e9b 0x1d02742cc6d1d09))) (q (q (w 0x1d061c081190a06 0xe8a06ec47d01b9 0xe7c37d43a38b6e 0x1bee6428f4c8b6f) (w 0x35c263ec08118f9 0x2f0e179868b1786 0x2eaa7a6c4410b29 0x1b3a807c64509d2)) (q (w 0xcda367c9f50e06 0x14847e9507d8c46 0x325664a88ac9fa7 0x162a5decbbd1f59) (w 0x306c4e14cd599aa 0x306e50586d29387 0xc2a77fceff0ba9 0x189c5c5507f83ca)))) (q (q (q (w 0x361430c8acea103 0xdbc51e4d858252 0x420e540825886df 0x15842cf85f51a2d) (w 0x31642fc8d16a10b 0x42267e98554a10f 0x6ba845c7cb0e5d 0x14842a9508d92ba)) (q (w 0x189c198508f89d2 0x16643138336a123 0x297c25383bf023e 0x1e0a849c51112c2) (w 0x187c33450958292 0x2040f38ad4a12f 0x228c48988bb15ab 0x27bc3d087d8a133))) (q (q (w 0x3fec18547d983ce 0x57a84dc2ed0246 0x3a1c4eb495992b2 0x427e09384a6a13b) (w 0x228a741c9ef1d05 0x325a850c8ad1cba 0x156473e8e13211e 0x384c8478f80a147)) (q (w 0x261a852c5591cfa 0x261e2ac85531c26 0x15426c4c6211b11 0x3eec2a450a788da) (w 0x2c160838b049f77 0x1f643cb84d314ed 0x2040b286d50dba 0x48c1d98f06a153))))) (q (q (q (q (w 0x3cdc0b08bff1e76 0x20436a86ff0ea2 0x144462d892a9e0f 0x1b743cb85490a12) (w 0x42a4040846502ca 0x36241c150a98d32 0x329c42390448707 0x3c1a6c4c64f0a06)) (q (w 0x36243ec87511842 0x1a6481f81e708ca 0x362685481c70386 0x3da628485111ed1) (w 0x33a40e390451015 0x1a6404084651ed2 0x36262c18d8910d6 0x25843818f3f2081))) (q (q (w 0x186c17586d30db2 0x79c040909902ca 0x3cfe4f18913122e 0x21f40e090451025) (w 0x42a67d98854a133 0x269479f89e32132 0x278c45d4f3f8c9e 0x36262c18d891e7e)) (q (w 0x2bca79fc94d02bd 0x202284cc50918b6 0x33a403e90aba08a 0x426624d909910ce) (w 0x119484c81c72155 0x219c34c89e31146 0x342c82f8c3aa133 0x9d42ec809b20ee)))) (q (q (q (w 0x167c5144c3b8ac2 0x3f3a6c4d0991b12 0xd4c4c48667023e 0x2584187830b0b86) (w 0x1e343c586bb1d06 0x3f3e0f385490f2e 0x14242888c5b1085 0xdf40e28822a0bf)) (q (w 0x209c82283951002 0x2a436086f8a0ef 0x13415a8439044e 0x2f4c061903904a6) (w 0x209c822880110d2 0x36da026d07708ca 0x41544d440a98a06 0x417c83b8fce8187))) (q (q (w 0x20d4232859f106e 0x20b434c89e30c5e 0x89e6c4882b1052 0x94e040846519d1) (w 0xad6811883f115a 0x19a41cb8647183d 0x70c42f850306fa 0xad641f82b5038e)) (q (w 0xad4456901b04a5 0x19aa21cc227107e 0xc2c2e186190706 0x3c1c4f787a11d06) (w 0x23dc2c1892703ce 0xe0e1be8503107e 0x2b6c360c03d0931 0x30ec2cb48698776)))))) (q (q (q (q (q (w 0x3edc47c87d50476 0x2c142b0850310d2 0x18a42b984909877 0x8ec83e83370cd6) (w 0x30ec49c8fb711f2 0x140c1be8383160a 0x207421c81c310be 0xad480d868f207a)) (q (w 0x22b441f88c50936 0x249a15ac22711b6 0xb6c4f543838fb2 0x170c5fb4439872e) (w 0x327430783ad03be 0x2041698469206a 0x223c417891a93d7 0x1d544f5881d17ef))) (q (q (w 0x1b541c186d90f96 0x325448d84f50d36 0x1f7261dc8ad118a 0xecc3d283eb0c0a) (w 0x1bd418586a50e46 0x410479d812305d6 0x1d4479b816104b2 0xe0c0f386d50dfe)) (q (w 0x20447b8937124e 0x167422087e8992b 0x8dc16086452112 0x3f641cb86690bae) (w 0x70442f837d09fa 0x13d44478bf7103a 0x32542b0891b0d36 0x1a6c27a88db0b06)))) (q (q (q (w 0x22b415a8c3b1236 0x89e11388c5107e 0xad632188711321 0xcca438c5f50d11) (w 0xed25fbc1db03b2 0xe8452f4c3b8826 0x10dc77c4c95873e 0x36de23d89d69b13)) (q (w 0x38fa77cc2370505 0x6ba783c4ed09fe 0x6f27e7c099022e 0x4226295905f8166) (w 0x2cc0de844301a5 0x175c1db857ea133 0xa44143860ea157 0x39467288944a15b))) (q (q (w 0x181a660c4ed1981 0x3fb436c50af88c2 0x42c634c8fc49fdb 0x125401a8c9304c5) (w 0x18a417c89c91c86 0xcd419781431f6e 0x324e44782310be6 0x42c446d4e43a162)) (q (w 0x3e62113c2271c86 0x2b42721c4ed09fe 0x19d42f0859b12fa 0x258428890930c26) (w 0x118420c497d932a 0x130a568c5c7075e 0x130e28a847b0c7e 0x3a1c1fa85c7215d))))) (q (q (q (q (w 0xd541ad8710a127 0x21fc1d989e6a15f 0x38043af49e783e2 0x42ce25388e308f6) (w 0x42d64b08511087a 0xc2285bc41b0779 0x3e8c2ce50b985d6 0x12ac26083bf0bc2)) (q (w 0x3a527d1c961132a 0x3fcc26050bb88fa 0x42f65c188911fe7 0x42ea572c10715c9) (w 0x390444884a70712 0x4a419088cb12c2 0x18c02f8a24a177 0x41c62819070a17f))) (q (q (w 0x4a44b089952179 0x1a6c21c50bd8a22 0x19e2860c4f5111e 0x372861c7330ffe) (w 0x2c474a81bb02e2 0x259c85d832b0a12 0x2a0c155871d0e4a 0x223c40e90c117c2)) (q (w 0x91419088cb0b06 0x1dc03e812905d2 0x3f14094816100de 0x2a0c81040dd8d36) (w 0xba406e86d513de 0x1a6c7e284f5111e 0xb247c981ba81bb 0x39e2541c4450886)))) (q (q (q (w 0x2a0c2384f938f8a 0x2ac06580d3013a 0xb8c47c823305be 0xdf42818fcf15ca) (w 0x70c0e3885f103a 0x4a40b0815f00d2 0x408606e891b111e 0x14c493887f2175)) (q (w 0x42f44488b830b42 0x1b5436989ef12c2 0x160c48d85112042 0x37417482450252) (w 0x408681d8cc081bb 0x43064db8c051289 0x193c858888f01ba 0x42c446240dd844e))) (q (q (w 0x1f2c4f540dd81ba 0x1b5436c83830eaa 0x307c03d81c102c2 0xe641be836b10be) (w 0x1a6c4568129072a 0x11f4825438389ea 0x232c2888387094e 0xba419582190642)) (q (w 0x258475a90c113d7 0x1b5436989ef12ce 0x223c49b81290c9e 0x22b41c1891b18fa) (w 0x41821c1c22701ba 0x167c2ac8e7d08de 0x1f4850880909ea 0x14fc094816118fa)))))))))) (q (q (q (q (q (q (w 0x1a6427a90a4a097 0x35ec3ec90a2a0c3 0xe0c830869909ea 0x89c82580dd0daa) (w 0x412e1c1869901ba 0x21241be85030871 0x57c03e81c31012 0x4186433812902c2)) (q (w 0x14c45289e72175 0x42f44488b830b3e 0x1b4c4f787a112c2 0x160c28890610daa) (w 0x29da4f3c6990252 0x134c0e1815f129a 0x22c46ba80c31092 0x4a443388a313ce))) (q (q (w 0xf9c0048f5693cf 0x165c1df844b07b2 0x244c2b0859f167e 0x144464289ea9eaf) (w 0x24ac7758b3ea0c3 0x248c471870c9dd7 0x2cfc19d81e103ca 0x12ac1df83090616)) (q (w 0x41847758dcd0a12 0xcac10982b31eae 0x26543aa8ea71d6a 0x1b644f7896712c2) (w 0x31f404086d50da6 0xc84465849b13ce 0x89c17480dd0252 0x261a1c1d04b0706)))) (q (q (q (w 0x42d24c3c69909ea 0xc844658bff0766 0x94a4f3c8c10252 0x23246ba884b0386) (w 0xefc59f88bd13ce 0x3da444884ab0426 0x25843aa89871176 0x1b5436986d90f42)) (q (w 0x231444c8c7d0102 0x89c09480dd0706 0x30c81d8f0681bb 0x261e02984aa8707) (w 0x38fa4f3c0dd107d 0x423c73e85591c26 0x1bea775c69709ea 0xebc1d984a50d5e))) (q (q (w 0x20dc38e89e912c2 0x17844bc8d790616 0x30ac3088641209e 0x232c33c89550cf6) (w 0x1444174883b0642 0x3a9c6bd88369e0f 0x185c1d989e89eaf 0x258428884a7216a)) (q (w 0x3da639187a50e3a 0x2b8c7ad8079150d 0x4b4095832514de 0xba419088cb1ed2) (w 0x79c1c387230e06 0x42c44148f571076 0x1b427b4c2e90d32 0x119421e84031e36))))) (q (q (q (q (w 0x20dc6bc85e11d0e 0x1c7419088cb0c9e 0x1c943c987230f96 0x1a6485888291eae) (w 0xba44f38eeb106a 0x3c6e11380dd1056 0x3c6c4b38f691e0d 0x20d41748f570e3a)) (q (w 0x89c85888291dd6 0x3744f386991056 0x170c7cd8ee49e0f 0x1194201860709a6) (w 0x15842cf8d790bc2 0x1f2c3c98ea7106e 0x1ffc3fd87fd0d76 0x42c434c88291e0e))) (q (q (w 0x3bac41a882b05d2 0x89e06e822713ce 0x1e326e6c5091b99 0x42142a288371d06) (w 0x199c71f85c308ca 0x20a426984ed09fe 0x373485880c320aa 0x89c42186430d16)) (q (w 0x209c4f38eeb106a 0xf6206ec0dd1056 0x16642cb844b002a 0x191424b8101076e) (w 0x16842b086210c8e 0x1264445898c8203 0x402113c50313da 0x3d442f410189ea)))) (q (q (q (w 0x203e0f3880e9117 0x102400a80190749 0x125a4c6c3bb076e 0x3c66880190752) (w 0x2faa4f3c409002a 0x2fae1f583e9075e 0xe7e1cf83a10949 0xe8603783c712b5)) (q (w 0x4024adc1e71e75 0x13f4334887b0bb2 0x125c2308eda8203 0x238c23c847b0ebe) (w 0x38ac5f544fd894e 0x38ae28485150a2e 0x140c334862113d9 0x3d4075885f06fa))) (q (q (w 0x5641f54e3f81ba 0x3b963a283b49db7 0x2584253847913d9 0x119458d8cae9dd7) (w 0x374075815702aa 0x2ffa783c91b0a06 0x3bac3a780811636 0x140c64988ad1e0e)) (q (w 0x236c42f901b1236 0x3ac07a8e3f0d36 0x49c8354b1b81ba 0xe8609383a09927) (w 0x73258dcb1b1189 0x21240e6c1e703c2 0xd4c1be830710b6 0x38fe17483211196)))))) (q (q (q (q (q (w 0x140c1be869b0201 0x42ec0298b828203 0x144409489611122 0x1ccc3ff8e509e0f) (w 0x4a43378eb5130a 0x3f3c7ea4e518a22 0x11402488f902c6 0x39dc5364f1b9d2a)) (q (w 0x39441c48ae51e36 0x232c0948f070da6 0x246c28882e90642 0x160c24d82450202) (w 0xe52080c50306fa 0x3c1e1be8e518d36 0x20741c882db1f29 0x246c1be81291516))) (q (q (w 0x1b4c44785031e0e 0x3c1c48d85111dd6 0x3ac42f8101115a 0x3dc07a8b1b0252) (w 0x42ea080c0dd01de 0x25840948891130e 0x40608088c4930f 0x40258dce77094d)) (q (w 0x35ec44f4e77a162 0x256c1da4eeb8d2e 0x1a8435287450dea 0x2ffc20183c70826) (w 0x1d3c37e8081153a 0x1a648544f1b8f16 0x8dc7d84f579dd6 0x3da628886991f46)))) (q (q (q (w 0x140c27e8ab92169 0x3da4426889b11a6 0x12ac21b8c85192a 0x144426085e11af2) (w 0x3da67ab899512c2 0x3e6e24b86290661 0x140c424895b10ad 0x167c65783ad1f36)) (q (w 0x1c1c34c85830c5e 0x3e6e28885490f2e 0x256c33490331991 0x213444d8f590a06) (w 0x15243cb87071f36 0x144434c858308ca 0x55c0aa86a50dea 0x32547b4811f024e))) (q (q (w 0x3bc07b8961132a 0x256e07580f51eae 0xdf46108f1b1091 0x1d3c34c8583072a) (w 0x3ac7ab895b08ca 0x40407780f701ea 0x25724adce7701ba 0x21f40d78eab0872)) (q (w 0x188424b885506fa 0x26941be80a90cd2 0x215428180eb0c9e 0x3bac06e810101ea) (w 0x308606e80eb0202 0xe1c4bc8f5b04b1 0x2a1c3bb89850e66 0x38fa64ac3c709fa))))) (q (q (q (q (w 0xe1c3ac8c350d76 0x390427e859f0712 0x4a44b38961217a 0x1a6428883211196) (w 0x2047eb885b108e 0x30d60e388031092 0x1bf43a78c951539 0x144419088cb0252)) (q (w 0x2b7a64ac0811fae 0x258461a84fd157e 0xc844658129192a 0x2047eb885b0a22) (w 0x167c42b44fd9092 0x1e2c3d090bd216a 0x13f426984030f1a 0xc84465812910b6))) (q (q (w 0x42f42cf887a89fb 0x2ffa61ac37d0d32 0x1d3c3c5854902b2 0x188424b83ad186a) (w 0x13f4281837d0cd2 0x3dc07a80eb08ca 0x1a64858851101de 0x256c06e81011842)) (q (w 0x256e34c8fb289fb 0x41b42604c219096 0x144445a88c1216a 0x2caa61ac99512c2) (w 0x202c1098c9585a6 0x226434c9045066a 0x1e8461a811f1c32 0x1e5c3c6878b0e0e)))) (q (w 0x144443584650a92 0x22ec61081c301e6 0x30d271fc0eb1dd6 0x15243c6878b0f42) (w 0x3cc0e1851108ca 0x38fc45981291842 0x4040758eeb1176 0x80c4fd01ba))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,32039854985043496312889349),(3,1805979735667294212),(5,15302303891),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(22,126033025614159698469126149),(23,62871669684270893469147278),(27,990895282651873413),(31,13221699717),(38,3657725152080401366341875761727945944168955928),(40,886453927976544622506294968343),(51,7305658333200229924999),(53,1477224662940393479),(73,8412530502476195242009),(81,74961518311344329976946836),(84,140754468831389),(91,1040455773099253903),(92,113260906021007),(97,1148557008704340130),(109,1270064574820999191),(110,9335092931777203462164),(115,100067639189659),(125,19948309149407446254534660),(126,19949194611137382822494212),(127,1116979029519540358),(128,76473081297118853446950937),(130,118209647976595),(133,8117414155484079988869),(135,99516071157893),(151,25994340335139282386731012),(154,8412530547011920011396),(181,108312164221061),(186,1603350193733673028),(188,155039394127890),(192,1126003273486450835),(203,703187724824897537175839735820),(207,66800826171962781559038094),(230,28317776281210997159190652304382521572008489271300),(231,92919001415813),(232,1153060607928934588),(233,139103322169492),(234,628949710622483078592865738907),(249,10773132750418941878276),(250,51177306242105847302383458256748167174),(251,732948758531360015135107252228),(261,810742502202318980),(262,1026915284316102788),(263,1026919682362613892),(264,1026919682631049348),(273,1387176309222187044),(274,10847144907794660253702),(275,1153060608129867924),(286,819750800968704134),(287,1441853),(288,1035923583082487942),(289,1035927981732978822),(295,1616862093402497118),(297,3579091711206761898004),(304,1049431632984088724),(307,70126147164342885991891080),(313,37480611392548597035008028),(319,12987079838376689066064),(321,102266259734690),(329,1657368647431487533),(346,1153061709319733421),(347,14093884496541143916583),(348,1396146124410445839),(350,129359121261711106125381646),(367,779215654804922503),(383,837769598330101906),(415,1720444884831576111),(417,15101255833),(418,126035017979635242799349786),(420,981888634763567250),(422,139654017376430),(423,124258908332187),(424,124807187751066),(433,32038784983802034472189980),(434,123314344715807602564980802),(438,9408654724793481052317),(439,1139536062601142440),(440,1139514621251829917),(449,77380661434351569243144216),(454,1765480327390117934),(461,80273342496835),(462,138553766576195),(463,188022797295683),(464,423386195876323335),(465,3689794720588882346055),(466,887298196832829572),(467,896305396087570564),(468,950348591616016516),(469,124804368744580),(474,1459221259950268420),(478,125358017388676),(487,12027736550504854511622),(489,8191322758109539254407),(492,117661570228358),(493,126457663250566),(506,15053020595190753755202),(508,923326993851793540),(510,8539926918379562255679575762018345),(511,932334193106534532),(513,1585336894333091927),(514,986377388634980484),(515,14765416596),(516,119860593524899),(524,129661279064764051601522700),(537,1657385143260405839),(540,9445872497403912011921),(542,227057674674255),(543,128452427041132916653998094),(558,15053020599039849799746),(570,15034097808),(571,118210788761747),(579,126458266828947),(607,1270067325613342747),(608,115465033918161135642271766),(609,15495837029652341907482),(616,9224371956933029675165),(632,9445872513898667016349),(636,14093951069),(642,9445872513899338244253),(652,17614218290707897049534109230584750124),(653,311992929939422362203222278210),(655,1148554259522642124),(687,213861857525859),(689,15436906723),(711,131407277514886),(728,4686036005155699957847),(731,262470492369517728868474404903),(733,9298226493818341236872),(734,13429788191944442740780),(735,3984951637365066612804),(736,76170591758966841065111705),(744,1603350193599430733),(745,14021128846212858257453),(746,13503584176538181550126),(749,71637304344289428509073540),(750,130307430383788),(751,138554371571884),(758,14093884496543895789647),(761,12282306695),(765,139654017630414),(766,131407076245678),(767,139654017433774),(769,140204713017532),(778,114859316620739711664037924),(782,1909593318791725106),(806,1144052860663316666),(824,1022660578643478133876143570994),(830,9482775003198496850098),(832,9445881522747994783951),(838,17114833121),(848,1751936540138848260),(849,122056328003731),(850,1769950938648330244),(851,1261025489527685127),(852,3449113),(853,124824616366432827151122451),(854,1823994134176776196),(855,1842008532686258180),(856,99516138307731),(857,126033542186047456325828627),(858,15385147558008749203476),(859,231452566929416),(860,3514653),(861,3547445),(862,89767428043307229095829545),(863,140204712886453),(864,120959433744517),(865,3514641),(866,3547409),(867,1751958533056086060),(868,1769972931565568044),(869,14352044320389790793794),(870,1612345298024652847),(871,128463605808585524549951529),(872,7464233776522707283905759834374210),(875,140754603188462),(877,3514649),(878,3547417),(879,3219739),(881,3318043),(882,3350811),(883,2892061),(884,1143998427991883828),(888,262460819671553603842240454660),(891,3252519),(893,123324527485173324740878398),(896,2892073),(897,3481897),(899,3547433),(900,14499618272979467206722),(901,14794766178158820032578),(902,1783483730447679532),(903,14942340130748496445506),(904,1819512527466643500),(905,1842030525603495980),(906,572013783833829458),(909,3350833),(911,13023964316573926596628),(912,3121461),(915,14056905428455328612372),(916,2548009),(918,3137847),(921,3547447),(922,124826092304153396034289690),(923,4649056922774018572332),(924,14905446623357811671084),(928,16980025501),(929,3252549),(931,3252551),(933,14462706768234515324934),(934,218259904036963),(937,3023177),(938,3481929),(939,2941257),(941,3318109),(942,222108194734179),(943,14610298737421724516418),(944,1878068121400131634),(945,1896082519909613618),(946,1544801748974714930),(947,548888),(948,80273342496875),(949,756685010740740136),(950,15237582613719651172374),(952,3449175),(954,3514711),(956,1026900988382969956),(957,1134987379439861884),(960,12876304794493026664514),(961,1143994578694602878),(963,1540287703248683030),(964,963850593599782998),(969,3514721),(970,819735405523927094),(972,1035908187637710950),(973,684627416702812184),(974,1008886589873487968),(976,3416421),(977,3449189),(978,3481957),(981,2941225),(983,3449191),(984,3481959),(987,13023973324872827199510),(991,810728206269186100),(997,3481969),(998,657604719426961424),(1001,1860053722890649650),(1002,127005875339414),(1003,76171514145718916993065096),(1004,1032519373351505834276999733268),(1005,1031448572636463213),(1006,13134568224770857803817),(1007,15385039458423552778281),(1008,51177427936563469212387987540404125700),(1009,51177427936563469212387987541813526534),(1011,209464347951152),(1012,136354073264332),(1017,572015983326904356),(1018,7268841412844082880644),(1026,16913375373),(1027,1116993323170717828),(1031,107605761626495690752827433),(1037,14056914439506230026281),(1042,140204712960173),(1047,139103321735313),(1048,563005482785480745),(1054,7261870225919165879793417120530473),(1058,14942159953224739758086),(1064,115759333124481663594061846),(1070,1026941675414061188),(1074,140754468380829),(1076,1044961022799741061),(1078,14093884498193632993367),(1080,1148555359436914895),(1082,9445872513899271258316),(1083,8744783632612264747156),(1085,77380587534779238151594132),(1087,11363649242107861958661),(1089,10920936384940078211079),(1091,12550856870),(1093,1116978473051824149),(1094,1153060606586691772),(1096,15237433991081509568534),(1098,1540287703248216083),(1103,1153060608130424980),(1109,10537345174),(1115,12148088979),(1121,32946955232168386186657838),(1125,1491011),(1126,756688860038086696),(1132,10367565622014466637846),(1137,119998505593084561080893444),(1139,1035926878865449012),(1141,77380587633867778487451858),(1143,163284725137456),(1144,572024229798330455),(1145,3984933591627522580497),(1146,9408970012502665863330),(1148,136349240836228),(1150,140202833797282),(1152,118211594469399),(1157,84122707042439),(1164,9932873797),(1170,11363649245956354228265),(1175,3579082699059235029000),(1180,125908846616709),(1182,126457663250575),(1184,13134644787066249322537),(1188,1540287703718486098),(1189,15237573608719084118071),(1190,2892057),(1191,12282405014),(1192,1720444885033271358),(1193,779213455781740692),(1194,1720444882952806462),(1195,3023205),(1196,28412966809682178847457300),(1197,16980582557),(1198,108313439240333),(1199,1148536116574019782),(1200,3383639),(1201,2810185),(1202,1481735960290443286),(1203,3383607),(1204,2547993),(1205,18740379584583234373206036),(1206,3416445),(1207,3121505),(1208,37783433354953239219109968),(1209,37783433354953239219109920),(1210,37783433323428041827393568),(1211,1265540635704983572),(1212,421971238626495623837783361260723659489286),(1213,131401304367238),(1214,1022608598670481767612419940439),(1215,1720444885033345086),(1216,1153061708313116883),(1217,195729983045699),(1218,12655038443398636167190),(1219,8376949633909195151582347344945156),(1220,1540282755446104086),(1221,16846127252),(1222,125908712800453),(1223,1396149973036736534),(1224,1153061709319864540),(1225,17114521753),(1226,3383679),(1227,3137917),(1228,84122774044758),(1229,3121521),(1230,4612235518062315143248),(1231,11363464594523139842073),(1232,981885336094474395),(1233,8707854093673433104436),(1234,141303955292256),(1235,1612349146651205702),(1236,140204712886460),(1237,141303955308668),(1238,140203706269883),(1239,1589822351347433494),(1240,3137889),(1241,38387896242242555669512224),(1242,17114521750),(1243,17248010364),(1244,5571380636553549897766),(1245,1400652473018236948),(1246,1603336998251692068),(1247,29319919527919614859722784),(1248,1153060609606779061),(1249,9445881522749269713084),(1250,37783433363963737478234150),(1251,84122639171612),(1252,102266461036706),(1253,140750106255527),(1254,210563859578960),(1255,819739254820618292),(1256,136349710721076),(1257,140204511576175),(1258,1855536379099480096),(1259,262470492037476332793191841836),(1260,968374537145360519),(1261,103366241001619),(1262,12617949331),(1263,896315842521899142),(1264,14765711508),(1265,16980582625),(1266,12282151059),(1267,8412706209390170570900),(1268,30528992813381748808515604),(1269,31243054532702801814395578513162217144529706991636),(1270,139102315061396),(1271,3416373),(1272,1265544484197122068),(1273,131407076245671),(1274,3383655),(1275,12987070831176628568093),(1276,1720444883154198590),(1277,116010759012502),(1278,9335052421375286984858),(1279,4686036005155095838768),(1280,4685968444013859553328),(1281,4686036005155565453360),(1282,140202833264782),(1283,115465033918152339079282710),(1284,10939973686),(1285,1860016886029533206),(1286,37783433305389451108917273),(1287,15906668685),(1288,1391681012522254396),(1289,37783433282875301464145940),(1290,14020097521897922011165),(1291,228705666990128),(1292,14899929238),(1293,12617900199),(1294,2531625),(1295,92919269892229),(1296,17114833058),(1297,9371954918370892693659),(1298,9371954913422083276942),(1299,37783433305389451108974621),(1300,16980582632),(1301,14094467165),(1302,2150098843603716468584700197396484),(1303,3449161),(1304,2892105),(1305,3579091732649788833800),(1306,38387896201690914952200230),(1307,9187509969790390550692),(1308,1396149423549374502),(1309,9298203974172413624516),(1310,1026924081684324520),(1311,3449129),(1312,3023145),(1313,3984857034282483630116),(1314,106695821116695312054034440),(1315,1932097572764778528),(1316,37783433354953239219011661),(1317,4612235510914549940301),(1318,1148544363716305046),(1319,1878069772278267964),(1320,1589839396126556220),(1321,37783433305410893599178784),(1322,9298203974172413624453),(1323,1387141674270367780),(1324,11990861078954968186946),(1325,114861087508179586625536036),(1326,3579091727149680435208),(1327,12618144956902162448454),(1328,139102919516317),(1329,1396149973036736550),(1330,1148542164491976882),(1331,1724931989905834064),(1332,1044961022798831685),(1333,3121495),(1334,28412966863738020437475350),(1335,10920927384338698674214),(1336,824253301151514774),(1337,37782916796576829731733536),(1338,17181311037),(1339,193520556802080),(1340,37783433305411993916112928),(1341,1544788004811014176),(1342,1148555905367113890),(1343,3514697),(1344,163283986841608),(1345,517521504826482636319632892046),(1346,1585320401456857105),(1347,1787965337157812228),(1348,122058341326998),(1349,10330613552982870114321),(1350,1616830753696718873),(1351,1261090910939324436),(1352,14020088513049064480837),(1353,108210298332287599078989862),(1354,103366375415972),(1355,1026919679476473908),(1356,1026913082406707240),(1357,180326417088520),(1358,1477234008789426201),(1359,990895284665163916),(1360,3579082725450399875080),(1361,180326417088580),(1362,13209264929289064030255),(1363,114861087508179586625798212),(1364,103915996954786),(1365,3023201),(1366,3984933619668022067232),(1367,3579082725450534092808),(1368,436899746087698440),(1369,436900845599621152),(1370,1148538865957093533),(1371,2531609),(1372,2924873),(1373,103366375415941),(1374,99517749108884),(1375,2695449),(1376,74961518230262492978946199),(1377,67707446875808692857569416),(1378,92368640614409),(1379,29319845686869884097691656),(1380,208924121587772),(1381,9335097462319832473764),(1382,1337586683192983560),(1383,26297162157928486757777430),(1384,1932099771653791756),(1385,10330424401798990340103),(1386,30527332525343723378384916),(1387,1396146124611698710),(1388,14093623317),(1389,1044961022799282309),(1390,1540278906014556182),(1391,1261030437799796758),(1392,10330415389651463372805),(1393,10920927384338228887560),(1394,120958896808083),(1395,936845489248256009),(1396,7674638263315883761806),(1397,29319919505397767626555414),(1398,1481701871268839432),(1399,125908846542981),(1400,10920927384338228887577),(1401,9371909852130196578344),(1402,12282208403),(1403,1589852584225742856),(1404,130307430326404),(1405,136904701436071),(1406,188572754296840),(1407,84122572750871),(1408,8265069183311872639112),(1409,1711436586065633340),(1410,16979828883),(1411,990912327162503316),(1412,1711436586065633372),(1413,1711436586065240109),(1414,1544788004811014224),(1415,37783433354953239219011613),(1416,4686036004056188305456),(1417,4686022493256701829161),(1418,123709823836368),(1419,15101255863),(1420,1044961022799618212),(1421,12618563819705524215830),(1422,1661854653530554376),(1423,14430011540),(1424,3137895),(1425,12282380441),(1426,1603340847750209572),(1427,120960373129285),(1428,1337586683192967176),(1429,1333091880732508185),(1430,8191300233512520171572),(1431,1612349146651058246),(1432,15237506057473788264470),(1433,140749636386961),(1434,180324604715016),(1435,122059683651738),(1436,9482563306524796657800),(1437,1720444884832018526),(1438,2040033),(1439,1121523316177813670),(1440,140753528750224),(1441,1013428127752904902),(1442,123709756727494),(1443,128106796458149),(1444,14430027926),(1445,9150584977888808198276),(1446,59378191638545),(1447,103915527094429),(1448,17114808545),(1449,33249260460539738727956502),(1450,24181099080591836279111688),(1451,16712007905),(1452,1711437685778587708),(1453,1477290085694382105),(1454,8117414164280978415764),(1455,1860043277261791270),(1456,103366241173637),(1457,4686036001307274641446),(1458,21104029996760417319555382555177254953),(1459,69824827482160),(1460,11208433799),(1461,4686036001307274739750),(1462,99517748945029),(1463,4058770141607484588068),(1464,1612358493842235462),(1465,99517749035161),(1466,140752589611216),(1467,1071983720074371111),(1468,77380661420841874503426226),(1469,13134568224771730079753),(1470,10268885125),(1471,115458654150789),(1472,115458989785221),(1473,103367843486942513972305945),(1474,120956212289669),(1475,16711999717),(1476,103366241173657),(1477,140749770735791),(1478,1071953480082833553),(1479,1044962122310148135),(1480,127005875388591),(1481,1126003273486450845),(1482,1153060608667295932),(1483,8412706204990915911837),(1484,990895284665163924),(1485,1044962122310688903),(1486,115461875736729),(1487,4612235516961729675312),(1488,9445881514501657378982),(1489,124807187701924),(1490,180333128056840),(1491,180324470497288),(1492,1153061709118054575),(1493,9445872513899271299292),(1494,4686036004055449993264),(1495,8449626707038779580580),(1496,1477224662806372369),(1497,2097213),(1498,1040432131183132807),(1499,1143993478645424169),(1500,963849490866249769),(1501,1612349146651090982),(1502,8191129076933927813265),(1503,1031423832416747653),(1504,131403921899695),(1505,77078356174456670255489192),(1506,4685936913315822444552),(1507,1612349146651205670),(1508,122058073038998),(1509,140749770711190),(1510,8117414159882394960005),(1511,1612345298226176038),(1512,7748791668936527646594458492469327),(1513,684626311486185496),(1514,1134986279256465449),(1515,792725353370058887),(1516,1026899886588960809),(1517,12282404999),(1518,139103322128532),(1519,8412706189046654935188),(1520,139100905914530),(1521,1135011022027219100),(1522,15385147566807594008612),(1523,140754603065523),(1524,188571613446152),(1525,446468079719961639672241948649216935002116),(1526,12282175636),(1527,1720444885033402430),(1528,140754602934395),(1529,12282405017),(1530,1130533264211607716),(1531,12282257558),(1532,9445881505701738938530),(1533,17181941941),(1534,208915598762076),(1535,180326417072136),(1536,130307430383781),(1537,2150190453584585897409895756611588),(1538,9445881522749135708322),(1539,77380587534779238151790760),(1540,102266460979345),(1541,14647012062339038109700),(1542,13208440770560342286377),(1543,1139540462862303411),(1544,12987079838376621506589),(1545,4612140935322240778272),(1546,1126003273486475421),(1547,13208332681418425950249),(1548,120960708944029),(1549,1265541735216627734),(1550,3023129),(1551,136351925542928),(1553,130568674428267821642678304),(1554,120960373399685),(1555,38388006895683750760792096),(1556,14429905074),(1557,1396163717401862163),(1558,76473265944715673285705885),(1559,14429905077),(1560,136353871732790),(1561,108313439338637),(1563,9408956492909435797708),(1564,9445881522749135503548),(1565,1459221261091119108),(1566,122055858200711),(1567,120960373399709),(1568,139102315258013),(1569,140202162667718),(1570,1711436584052031547),(1571,1711436584052023325),(1572,17614096554156082120614521895129235460),(1573,136354408882380),(1574,1387177408666705956),(1575,196821105041475),(1576,1612358492500041798),(1577,1265571975679049776),(1578,14094708658021262041135),(1579,11437229051169969717255),(1580,1144034165945630846),(1581,17114833118),(1582,6494033123002691993736),(1583,1157562008867946598),(1584,1612349146651205719),(1585,14094467093),(1586,118211594469559),(1587,136353871487108),(1588,12282405021),(1589,14899929271),(1590,195720251220004),(1591,9298127387684947132540),(1592,1396146124343336982),(1593,11437229051170506792998),(1594,8560320698774741164228),(1595,103915996545052),(1596,139100503318676),(1597,1603340847884836932),(1598,10330568524684251570196),(1599,119687567288490562035482690),(1600,139100503318692),(1601,1603336998922854436),(1602,210015244607582),(1603,120960709066900),(1604,120960708026389),(1605,1477224662940590105),(1606,14020088513049668231213),(1607,114861087508179586625601596),(1608,1477234009393643528),(1609,10330568516987066195975),(1610,1333088032240377873),(1611,1026940575633997924),(1612,9297974246605583335548),(1613,14508622630532926236950536),(1614,14508622630536774728974344),(1615,990910128676315293),(1616,140203706269819),(1617,1720444884026376251),(1618,9298167939327006572692),(1619,995374690807808016),(1620,1589788262325731336),(1621,981902380337037398),(1622,3579091739247529984008),(1623,3579091732649654616072),(1624,140203706310878),(1626,544758600627463339920993755144),(1627,1117010918779699332),(1628,2951785314162053398536),(1629,940942028867007173638538887204),(1630,15385147562958698979373),(1631,1477236207812411397),(1632,139104865722574),(1633,17181409329),(1634,10920936392636995239944),(1635,136354073264205),(1636,115461677160245954446614622),(1637,76776087835070967634632872),(1638,125358419640452),(1639,8412562074958963245224),(1640,1026940575633998021),(1641,1026940575902449812),(1642,1400676115538296870),(1643,122408425186410819356295234),(1644,119688342092277903713206338),(1645,118211593429015),(1646,99515802632220),(1647,14508622639543973983731720),(1648,1657393389127729200),(1649,12148039708),(1650,12617949347),(1651,1265564827913945120),(1652,29319919473846178935898120),(1653,1040449725516660871),(1654,127008023134343),(1655,1711436585126035547),(1656,99516809453716),(1657,70126220951332925597876358),(1658,1144052860663341242),(1659,4237626170582651432904893260144566382616428548),(1660,8523395679379461947524),(1661,38387896273767753061204000),(1662,9371914346387263750270),(1663,1720444885033402462),(1664,8117490733720443977873),(1665,936845491261546636),(1666,815249400767201437),(1667,792713258406576263),(1668,1400642026651025416),(1669,139654017458350),(1670,2072825),(1671,209463475404832),(1672,136903559970902),(1673,936845489248256133),(1674,8412683654553561759844),(1675,1121527164670107874),(1676,131407076188294),(1677,68009825913684786888851607),(1678,37783433354953239218618397),(1679,37783433354953239218593817),(1680,1585320401456799761),(1681,12282282007),(1682,12281241623),(1683,4686036004056188289104),(1684,17114800353),(1685,10268885139),(1686,12617949337),(1687,99516071092357),(1688,126457663250569),(1689,7268773850052505419816),(1690,2089209),(1691,1540298698834763798),(1692,29319919527921814218211350),(1693,1603411766250586180),(1694,17114833134),(1695,1116971878934913053),(1696,96217603424401),(1697,968382783818088601),(1698,1035946125889290374),(1699,756688859971067944),(1700,10268770439),(1701,10268844167),(1702,196819494387791),(1703,4058720595962860273696),(1704,1049447026616762533),(1705,10268868743),(1706,1148557008368713906),(1707,309514329740872988338164072470),(1708,140204377366732),(1709,8412530547011919970436),(1710,9335178527112722612397),(1711,9335178522162772713645),(1712,120960977502356),(1713,12617883793),(1714,707149264204210309),(1715,1121526065091354820),(1716,111230362923552006816268357),(1717,824251100920053800),(1718,1540287703718486038),(1719,1153061707843035311),(1720,1035928531555958952),(1721,140748361277585),(1722,17114833053),(1723,202322018680940),(1724,136905171460325),(1725,140754200355045),(1726,1720444882952806479),(1727,56826646987983072070380302455355416580),(1728,17181810861),(1729,33249260510085932839911446),(1730,31133049957879182753316889),(1731,4686022493257306194000),(1732,2251609936497299083896645445173292),(1733,14765711556),(1734,1153061707238883485),(1735,103366576586897),(1736,140204511797470),(1737,4685936913315822510097),(1738,180324470562833),(1739,226504764604424),(1740,38387896273771052065603622),(1741,118211594215559),(1742,1603340847884836900),(1743,8228238735114278961292),(1744,4612122917624860639254),(1745,563003284903133216),(1746,12617964804669589348377),(1747,14765670533),(1748,12986944727638283100185),(1749,1071984270166999175),(1750,10330415389651731947542),(1751,8117513251720191443078),(1752,945861454095721044208134111284),(1753,9445881505701604638870),(1754,1153061708313141455),(1755,2150150844642001512495154605703212),(1756,9408879933364501004454),(1757,12617996332616565071891),(1758,1153060609606779037),(1759,140754603065569),(1760,1139548160517439645),(1761,4612140935322240581664),(1762,2924853),(1763,118211594543254),(1764,1855516035382657044),(1765,36875853429412795251048468),(1766,140204713123935),(1767,1873523836016951304),(1768,14094540948),(1769,9371914347487110922366),(1770,140752589668509),(1771,1724939137335443526),(1772,38387453493361538668937248),(1773,123708817047700),(1774,140204444549345),(1775,14899929286),(1776,122060220809351),(1777,122060220784775),(1778,14899929223),(1779,76775349875234927529214087),(1780,1040453574143393927),(1781,123709488251078),(1782,29319919473867070730666009),(1783,4058770140507771895876),(1784,1130540411641463015),(1785,262474118076966323544475885574),(1786,1261025489527685137),(1787,103374594981762691779313686),(1788,1387141674270367764),(1789,1387190602873348146),(1790,139102315061401),(1791,138003609215111),(1792,195719848419405),(1793,123709152272532),(1794,990891434361176212),(1795,1153061707440685264),(1796,116009349464196),(1797,14765162643),(1798,1148538315932745878),(1799,140754602827983),(1800,1153060608667254995),(1801,140754468610253),(1802,138554371571901),(1803,14899929241),(1804,16711999657),(1805,120960708747417),(1806,139103322128580),(1807,463924094242054211),(1808,126458737123534),(1809,487301963791058876397327453678848872620036),(1810,122060489285782),(1811,122060220588185),(1812,118209782161543),(1813,29963638366959608317794851427137565228392159182852),(1814,17114833145),(1815,139100503318681),(1816,1153061709319471277),(1817,8301958157414907936913),(1818,139654017433777),(1819,34714098371530974360876913147404806476809793323014),(1820,2576128490155799620174094440783916),(1821,887308094182588581),(1822,100617461989533),(1824,15237433991081979469849),(1825,1139532215585308700),(1826,16980582581),(1827,14020088513049064284205),(1828,484580037223544979833145699940831188074540),(1829,15385147558008279416877),(1830,16040902799),(1831,140754334179503),(1832,16980385980),(1833,12987985061900783452168),(1834,93702598165064096694992915),(1835,968389381894627481),(1836,13503584176538181550119),(1837,10330307299411780313096),(1838,139104932921569),(1839,1540353673946349590),(1840,10330613552982870097937),(1841,116010624778388),(1842,140754200338601),(1843,591805464999363113123472277638),(1844,138003474841748),(1845,1585320401456832529),(1846,163284859355184),(1847,140754602025055),(1848,4686022490505305563183),(1849,16711983273),(1850,75264155684703894810968198),(1852,202326179414096),(1853,1148555359436914863),(1854,140752589652175),(1855,1148557009912447198),(1856,202315508604967),(1857,15385071001762416369684),(1858,7220787912409933663549492291813412),(1859,1720444884026613847),(1860,2576128491667288936085707345477676),(1861,8302016714654820188293),(1862,9445872513898734256301),(1863,124809335308436),(1864,1585320401457225760),(1865,9150409317159422599300),(1866,252559716987521837668862312452),(1867,12282380327),(1868,1612345298024448007),(1869,8412679160296561352741),(1870,14093884489945752133694),(1871,202317522280496),(1872,1008926177124515936),(1873,262470492037476332790507159556),(1874,1477234009930588228),(1875,11363649242107862130708),(1876,574473093641755076055350427813),(1877,1067474069576982676),(1878,262472305979671133941301526556),(1879,119687567288493311217205314),(1880,130307229204685),(1881,4624944052664238853412622015209497),(1882,11437373172956055117849),(1883,20771337592410081520240228794185924652),(1884,10920927384338698674184),(1885,10268860552),(1886,11437445230550093045801),(1887,1477224662806372377),(1888,37782953658532082238308398),(1889,1612349146651090995),(1890,140204511797486),(1891,17613609726801645310645872814238875652),(1892,14429905062),(1893,10268770437),(1894,38387195256937462955900969),(1895,86321931665544),(1896,1477237308465479748),(1897,1391638675888308232),(1898,30527590802285351592599560),(1899,15237433991081509568537),(1900,1711436585126060123),(1901,12101424437709265641493),(1902,1657393389731881008),(1903,1062977070778040357),(1904,103374594950219900188172295),(1905,1010265462141159845005571407904),(1906,1747451636101980164),(1907,15385134050510213890067),(1908,126045163959114853190877234),(1909,1139547610426384532),(1910,1062975421308764293),(1911,12617996332616565317651),(1912,139103322169540),(1913,14765711493),(1914,139103322169477),(1915,1603336999258267693),(1916,8523233532201361793186),(1917,120959433875613),(1918,1333091880732491801),(1919,311994441502579288907440308268),(1920,126457663250599),(1921,33551491928950896100589612),(1922,572013784035156000),(1923,16980385949),(1924,59485042142221567771490256506192969732),(1925,15089828501747556081668),(1926,119988322751631005075972102),(1927,11437445230550092947478),(1928,1711436585125765173),(1929,517249969098023311461261407400700556984364),(1930,14610393324560650289196),(1931,1720444885033345118),(1932,202317522141229),(1934,14647106646730057334788),(1935,17614340000011127101951973209923690502),(1936,114861530230045052840542285),(1937,140203706294494),(1938,262474118076930293647676858374),(1939,8117454704923425013893),(1940,1612356293946564646),(1941,14094924830806597419046),(1942,15237474527328594223145),(1943,1657368647565705263),(1944,119989097627488584571437060),(1945,193520556818524),(1946,8191322758105713942663),(1947,10330568516986596392967),(1948,123615875086332472095555588),(1949,732949363068065805943653335046),(1950,10920688686960572833809),(1951,1589788262325731348),(1952,9335079445721897148584),(1953,1711436585125773371),(1954,102814874517646),(1955,17614360255194815450199064448174727207),(1956,7305658334849832984711),(1957,227056332455986),(1958,8781695141208057848015),(1959,9335083949869669654692),(1960,1720444882952626235),(1961,111232096363470263503101960),(1962,17114792161),(1965,1783483730447704105),(1966,1711436585126035507),(1967,1148555358832812182),(1968,1499299),(1969,11363433064927097757716),(1970,1477228511097069575),(1971,13208364209364596613161),(1973,124826092322162295106363431),(1974,911234490275600572310266429481),(1975,1134991228871409788),(1976,1540145),(1977,981897982156111924),(1978,12282282119),(1979,76473782489603824013254804),(1980,1035947774888738918),(1981,309522188201282710365987504156),(1982,1153061707239055510),(1983,56825859963046335301714052),(1984,981897982156013608),(1985,1148541611380326557),(1986,1657385141381210181),(1987,140754468282530),(1988,1540278906819895303),(1989,9408965503957450809497),(1990,1603350193599184932),(1991,12282380311),(1992,792729751416569992),(1993,226515435225168),(1994,76472675441733133644497041),(1995,1031427681043259561),(1996,981897982155915292),(1998,1896106160080855138),(1999,1657381293090275375),(2000,10847144917140509089798),(2001,1022608294668062850242652594198),(2002,100617461981308),(2003,139103321792674),(2004,1720444884831682607),(2005,11363685274753373192237),(2006,8191138089631076294806),(2007,14094969866804146307119),(2009,17181941917),(2010,1477231810236170308),(2011,136351724003460),(2012,9371990951566763212966),(2013,4058720597062371901472),(2014,1477234005500821509),(2015,1724939137335214118),(2016,131407076376730),(2017,1544804498089426982),(2018,140754200354985),(2019,1661896990164557884),(2020,1116976830362042500),(2021,136349710737540),(2022,1117016417277452433),(2023,990895282651799685),(2024,10330568524683647590420),(2025,136354543165644),(2027,69824827482120),(2028,77380587539282836839481501),(2029,76773025234156882953797758),(2030,9445867972362062757904),(2031,8412404431376664789092),(2032,76170886956420411942076580),(2033,4612140935872332218436),(2034,1657385143259996197),(2035,1612345298024587311),(2036,1013431426018943123),(2037,9150657044827889516646),(2038,154486752985096),(2039,1544778657351016455),(2040,140204511797343),(2041,63477573957288180182837350397078986774),(2042,1612358492500041815),(2043,9408915964910768808070),(2044,1143998428126150782),(2045,1391629878721429524),(2046,1603372184301789285),(2047,1396207697397170198),(2048,1135007721545826428),(2049,4649056922774018555943),(2050,421971072473048145111643598972307040837654),(2051,3800466180031243804754),(2052,572013784035156050),(2053,1585320401322582033),(2054,140754602959067),(2055,1153060608130425051),(2056,140754602959068),(2057,990912325082054796),(2058,38085775481295445602770983),(2059,89162190343223924555874370),(2060,180877045629008),(2061,1157564209098907735),(2062,140201625510042),(2063,1153061709319823535),(2064,1153061709319962845),(2065,9445872512790967345239),(2066,37480611392548597034950684),(2067,9372067512760630042798),(2068,4685968450060703891535),(2069,4058770138308480204832),(2070,3984960646211910934569),(2071,3210102794234831904775),(2072,117661570228367),(2074,180324470693905),(2075,140204712886429),(2076,1477234008789426193),(2077,140754603188431),(2078,3579091711206292094993),(2079,1153046855643529232),(2080,6003855716798971411809181540352006),(2081,1153060605512663185),(2082,140754468225169),(2083,51177427936563469212387985891740778502),(2084,779213455781691539),(2086,1391626030229389320),(2088,2576140874392338483305826174320684),(2089,8560329705973257265287),(2090,1148557008704086178),(2091,89467447451495471652306952),(2092,1860056472005361702),(2093,140749770711193),(2094,1265544484197007380),(2095,122059683446929),(2097,8744603462786566275220),(2098,1153061709319815342),(2099,12282175624),(2100,9187509956593431994392),(2103,252559717282696764445979361284),(2104,77380661434362019234201757),(2105,9445872513899271258321),(2106,1040432131183337622),(2107,9445872460014408704024),(2108,11363464594523139973161),(2109,9150274191577006022788),(2110,138000991568022),(2111,11363433067675876753413),(2112,140752723566767),(2113,3578974621465345032200),(2114,1148554809681158351),(2115,5152348603593309358403423781118078),(2116,123708950888593),(2117,3023159),(2118,66498188942740944655122576),(2119,140754468741339),(2120,15235211414),(2121,67798376576661560823769888034120122434),(2122,9371770231199187894398),(2123,1153060608063275196),(2124,932341889956454536),(2125,26296092093637178211598355),(2126,519972560380954583698545606348842729848876),(2127,12617996332616565071879),(2128,1139538260348633128),(2131,1013431976714690705),(2133,1139536614974398628),(2134,202315508588581),(2135,14905446626656480772125),(2136,139104932913321),(2137,59157582658987022389330033718050603012),(2138,68628616134683992172715542092307415044),(2139,125358352932996),(2140,1387141674538803220),(2142,1022608598670229528097451335705),(2143,1144037465017344135),(2145,1400689311288639550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743045,get4 s2743045 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743045 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc8446582e90399 0x13f63219070839b 0x222a610c1011289 0x308661080dd1aea) (w 0x10b42cf90871fb1 0x425c0d7887b0c8a 0x26ac1be80a90cd2 0x308428188970c9e)) (q (w 0x37407a886301d6 0x339c0b14c358202 0x17d429d8e7e9c7f 0x211c72180c29cef) (w 0x30d473b8d7501ea 0x3dca061cc2101ba 0x30c462484789fe 0x14242f0902a9843))) (q (q (w 0x170c5fc86d7186b 0x21ac32789a3056a 0x211a15ac4651192 0x212c0e182b509da) (w 0x21ac73b901f09fa 0x3bac45d88c90d16 0x3ac08080c31842 0x11a4035410181ba)) (q (w 0xad623d84a680d7 0x1d9c07d44fd8a2a 0x18342e78f1481f7 0x1d7c7ad84610c1e) (w 0x211e23e8eee8b9f 0x3a442a48c1118fd 0x2fe60f6870c9347 0x132608c101107d)))) (q (q (q (w 0x79c38386c5145e 0x152441b87970f1e 0x1a6431790770b3e 0x14442c18e191052) (w 0x3ac775883508ca 0x3044421882b0642 0x3322026c10101ba 0xdf4334887b0b3e)) (q (w 0x173a362c6990a06 0x41a4743867b070e 0x1f2c4928c21906e 0x100c3cb87910d76) (w 0x20ec3b3818d031e 0x42ba63fc2e90a22 0x308484989250bd6 0x1e5c3c886bb0f96))) (q (q (w 0x1ab45438c7f0a92 0x144441d87670d5e 0x308607c82e908ca 0x308409682191121) (w 0x10f442386c51046 0x20d42888961132a 0x181a362c0eb1dd6 0x2a443d85c320d2)) (q (w 0x134c0c7882306fa 0x1e2c3e284030a92 0x42c441486990d8a 0x20d423288430a22) (w 0x13441680eb1dd6 0x3044080882b01ba 0xe2410a8a62809b 0x209c347838281bb))))) (q (q (q (q (w 0x1e72026c101009a 0x332080c1030222 0x2b406543838156 0x40c0888fc8815b) (w 0x106c22280148d8b 0x30860968c569823 0x19c262bc4c30b9d 0x328c1948679093e)) (q (w 0x25e435683870c82 0x19c61748c21132a 0x31fe07880f90d59 0xc3a664c3bd1c39) (w 0x1a40758259143a 0x40d2721c16d02d2 0x31fc8574e77875a 0x39fe174892498ff))) (q (q (w 0x30e2743cc7f1d4d 0x223c6024e91a076 0x13b42408490980b 0x33042eb89909dd7) (w 0x57a777c53b1ab2 0x2adc6fc4f159836 0x27c40af4f1b82be 0xba409481c301ea)) (q (w 0x25844c4830893e3 0x3d5e36a86d313de 0x12aa7accd250955 0x3d5c0af4be997d2) (w 0x3da6314832e9eaf 0x47c36b82c50669 0x70c4f88f5711b6 0xd4c42f883f01ea)))) (q (q (q (w 0x6f236bc88f17c2 0x2c484c81b71446 0x3dce0948a8a9447 0x20720fcc1f9062d) (w 0x12043154f9b80fa 0xea408e84969f63 0x102400c800f002a 0x297a7e4c5d7131a)) (q (w 0x84c4dc4fd58c36 0x3a9a4dcc32f0662 0x3f6607a81c31ff6 0x259c4b089eb1c81) (w 0x27ae36a86d313de 0x21ba7f6cfed02c9 0x1eac571486f9ec2 0x41740b247ab979e))) (q (q (w 0x36f62818dbc9ec3 0x3352576caed07d1 0x2b3e567832b0c2e 0x4a428889eb18f9) (w 0x361430d8ace93d7 0x188c600866699ab 0x3cdc8234d85863e 0x407e1d687dc9ff7)) (q (w 0x3fea819cc2118fd 0x86c5e74ffb81ea 0x7a41d9856c979f 0x15b60948f1a83d3) (w 0x3322825c1c11be9 0x3352664c4f51b4e 0x413e10d8cd58252 0x417610d83c519a9)))))) (q (q (q (q (q (w 0x102400a83a50921 0x188408881031c26 0x2eac44f8559201e 0x20c056489f89ea) (w 0x16725d5c405015b 0x403e2fc823907aa 0x22546a6847b1d45 0x37c08e50618f0e)) (q (w 0x13d473e889ea0d3 0x7e42ee8b94913f 0x13d443a862306ee 0x26ee4dd8eb483f3) (w 0x40c16d80ad0749 0x124c6d38be11866 0x3bac3348e8d1b7a 0x11cc3f486450902))) (q (q (w 0x13d473e85591c26 0x25dc63e40ad911e 0x30ce71c832892ef 0x3872664c6211991) (w 0x384c6644e8d8c42 0x3a32664c4f520e6 0x13d45ca86690ae6 0x3f247088e1c8ae7)) (q (w 0xea25cac4f5131a 0x141400a8e118812 0x387458289390c42 0x141627a898d172a) (w 0x373a2b9c5731cb9 0x582582c2d300f6 0x17c0de4b9581d6 0x21640e188389b9f)))) (q (q (q (w 0x117c26e854a9d1b 0x3bae08c882288bf 0xba835c377180d 0x3f42836c0d10546) (w 0x36042ee4fd18386 0x41ce09c8334a0e3 0x1c5647886130e29 0x19b42e18cc30c1d)) (q (w 0x23c6232840309a6 0x21aa83bc21b20b1 0xbac84e4ce599ca 0x203c49285c70c02) (w 0x2e22407c2cf059a 0x37f26c2c1131b0a 0x43443b8dc10c42 0x13926fec37d0a06))) (q (q (w 0x63c18744e58f02 0x9e46c747818322 0x425e0418166a10f 0x427603c83b317fd) (w 0x3c2a7bbc5031eed 0x211c79c50a380ea 0x135c1fa90b5073e 0x100c21e909d09ba)) (q (w 0x26546428961073e 0x429603a8ae09e73 0x16b2843d0870fa9 0x77c2bf85810ac2) (w 0x183c12c83ad0b86 0x1606169807f1762 0x38225d8c2f31aa9 0xdec8434e098112))))) (q (q (q (q (w 0x98a854c1390faa 0xf0485950bb85c6 0x3cc60958f30a167 0x43062d985b50c0d) (w 0xfa41f180250769 0x36b60948daca18b 0x431e07b80ef0d5d 0x432630b849d0b0d)) (q (w 0x320284ac1432129 0x106c2bc50cb8402 0x433e23890cd883e 0x3a9a52fc95514bd) (w 0x43424950d181d6 0x2ad62408ab4a1a7 0x210a86ac69b113d 0x52419b50d78dd2))) (q (q (w 0x436e08d879aa1b3 0x32fa7edc1031fb5 0x11f46dd4cbf80ee 0xf1444a8f089b77) (w 0x2cc4192858c9e13 0x11340dd50dd93ea 0x437e0048cf30892 0x6ea79ec2d31e79)) (q (w 0x84c2ce8453089e 0xbdc17a832b030a 0xe42870c2e70c4e 0x1941ec50e385c6) (w 0x12aa872c5950b2e 0x300418e50b3a166 0x18845934c018cd6 0x436611d90d8964f)))) (q (q (q (w 0x3ea873c46916a9 0x15dc18e50e981b2 0x3bb61048eec8aef 0x249c498902d1189) (w 0x31fa514ca29115a 0x29bc7538925055e 0x1c1c35d80711d7a 0x1ed43d5885f0e66)) (q (w 0x2f3c10d82e90152 0x249c4568931118a 0x2a60a987670c5a 0x26dc498901b0e29) (w 0x2a2157c6990c9e 0xabc51485b30b86 0x25847ac8b5e8153 0xf146ce90230f3e))) (q (q (w 0x24c446288db03ce 0xabc48d8927115a 0x31fc49247ab8b86 0x40844c84a299d4e) (w 0x1eac8118715128a 0x2a431a891b1262 0x34342d540a9855e 0x16a431740a98152)) (q (w 0x40ec36b8c388b57 0x38b41578d752046 0x16ac48d40a98152 0x1c52054c2af0152) (w 0x1c5231ac9452046 0x16ac31a46d78a22 0x246a054c0a9055e 0x24c2054c0a91a1a))))))) (q (q (q (q (q (q (w 0x2a615780a90b56 0xabc05485ab1189 0x25844fa8f088153 0x1bc03b878b0b57) (w 0x18d61e28a330a92 0x2bb23d5c6c70e2d 0x397441f4b5f823e 0x31fe05485a921aa)) (q (w 0x38aa72ec53f2141 0x1f6453f81e901de 0x1c543d687b30f42 0x13d434689451fea) (w 0x157449b88f70102 0xabc72e862d124e 0x7a60548c7f0b52 0x2a40f489e31261))) (q (q (w 0x7a44f188c483d3 0x301a054cbfb0152 0x7a61bb8d8509fe 0x3d02054c2af0151) (w 0x37f402642af89ea 0x1e042a4468d90ca 0x1e0628884650806 0x1e2c4b0899514bd)) (q (w 0x84c2cd83bf0f02 0x79c38386bb14de 0x21962888a010bc2 0x27e430886411d09) (w 0x21943d487ff0cf2 0x2d9c2888a010bd6 0x410c40e486583ce 0x1f4461181c511e2)))) (q (q (q (w 0x297e232888f0f2e 0x1e8446d83252169 0x1e43c6878b12fa 0x29bc12c87810426) (w 0x219452f87070d76 0x24dc47b88c503ce 0x31e485e88da90cb 0x33a42a480eb0f16)) (q (w 0x7a441f80810386 0x22b4346885f08ca 0x29d440741e98a22 0x1aec3d08995087a) (w 0x23dc3cb878d0f16 0x2f82407c2cb126e 0x3ce447888db20b6 0x1c8c3aa87a50f96))) (q (q (w 0x79c40787810e3a 0x7a402688c510ca 0x217c493888f0a22 0x25120f4c8ad0d1a) (w 0x2a42d781e9180a 0x193c4db41e99236 0x427435790928d1b 0x28bc3e585e1108e)) (q (w 0x1e442ca8961132a 0x10c41ea878b0f1e 0x19ac2698cc10806 0x23e410680450542) (w 0x22b4493893711ee 0x61486f480f8a22 0x246d784ed1982 0x189c31482f7101e))))) (q (q (q (q (w 0x236c1b7831f0c46 0xc0471789d11712 0x253c46d436f86ee 0x1e8485a811f0252) (w 0x15241d9878d0f16 0x20fc04081c3195e 0x14443a0885f06de 0x249c49b88f70d1a)) (q (w 0xdbe48d8465115a 0xe4482b807f183d 0x42d408f87d504f2 0x28bc11b909d17c2) (w 0x1e3c38387a112fa 0x23dc3cb878d0f16 0x2072346c88f126e 0x1a342a481c52152))) (q (q (w 0x1a362888465111e 0x1d543d287931e71 0x144438e87230e4a 0x1ccc06e9032901f) (w 0x1e044928ea70f2e 0x1a3446d82e9101e 0x23dc48d8dfd10be 0x23140f3804d126e)) (q (w 0x16bc1b789b7124e 0x7a445680a90c9e 0xdbe4e3816e83d3 0x18a46e084251801) (w 0xe0462084990c42 0x34ca346c5030232 0x7a23c0c16f1aa6 0x7a60f486310d32)))) (q (q (q (w 0x3d04026480f93c6 0x227c0f484f50152 0x21960f4869b03d2 0x3e404b80730059) (w 0x19e2016c1f10766 0x4302039c641070e 0x46c5df409788ca 0x23c67808334913f)) (q (w 0x366c224859307b5 0x18a431984af0962 0x50419a81410662 0x24224bec8d7126e) (w 0x242429388d718d6 0x297e3d08c6c93a3 0x26ca600c47f18c9 0x14246354c0788ca))) (q (q (w 0x152455580969847 0x344a555cc2308ca 0x1da4604844d0882 0xbe457d80651e02) (w 0x534198833505f6 0x300455581c71032 0x274448b89371112 0x235c484897d1076)) (q (w 0x137c1af8a7880cb 0x3b1a4e8c1c312fb 0x139c2a84a79842a 0x14ac8534aab8a42) (w 0x31ae4b6865c9803 0x31e6258853707b5 0x3c0a63fc4df1825 0x1ec46ce8c6103da)))))) (q (q (q (q (q (w 0x12a43b787730f42 0x195c7a186130c76 0x1e7c2e883c50b8a 0x302c1954c618fca) (w 0xba407780f714f2 0xe2410f8d989a67 0x36662968d8c9b0b 0x582274c4e90aa5)) (q (w 0x7743154daf823e 0x1a6c8474dfd83b6 0x1a6c056883e9c57 0x2fec02680a8815b) (w 0x38be34d8f870153 0x36f43328e7d1f91 0x38ac7178bfb09ea 0x2e2c5f04dbd8d36))) (q (q (w 0x364a5c5c69b0c46 0x10e41cb881d0596 0x15cc41f8931128a 0x13432184f51716) (w 0x2a46de869b17f6 0x223a054c69b1f0e 0xcba054c0a913c6 0xe4c17284399396)) (q (w 0xbcc1bb869b040a 0x193c7d2882f1902 0x51c19842af855e 0x349412a457385f6) (w 0x1f6436a86ff02b6 0x214c0adc0f50382 0x3a6c27a807b1e0e 0x20cc4508811120a)))) (q (q (q (w 0x2a434d85731172 0x2f722b9c82f055e 0x1f6623f8ef5023a 0x214c74d807b02b5) (w 0x20cc4508811120a 0x13d478387d91172 0x2a434d882f0ae6 0x39f4204407b855e)) (q (w 0x1f6427a837d111a 0x1a6c00b88791de2 0x2b8c156825882b7 0x1ea204c1e70102) (w 0x38ac05482af02b6 0x2d2c291850480f7 0x15ce486847f1dea 0x1ec34d8e2b13c6))) (q (q (w 0x15ca03dc0a9055e 0x2a4715869b2196 0x3e9a157c9e300f6 0x15ce054807b10f2) (w 0x1a6c1bb888d03f1 0x7e40ad8f8683f3 0x1a6c15785731de2 0x1ee03d80a91c56)) (q (w 0x3be2054c7a118f5 0x56e2b0859d03b2 0x1ec4f181530159 0x110400a83da80f7) (w 0x7e628e84e8815b 0x1cda157c0811951 0x17a433d44e986c2 0x13bc55a45738a26))))) (q (q (q (q (w 0x1f661af89f08cf7 0x20be2e685c503e9 0x860b1802102bd 0xf3611083cd19a9) (w 0x1fe20f7c1ef0ad5 0x178c58887f707fa 0xff62e2855d1e2e 0x126424a84c70a0d)) (q (w 0x191c1b58180898f 0x263427984908303 0x27c61ae90789397 0x275a55ac6291ba1) (w 0x183c128840f051e 0x275c2708362851f 0xfd2147c28f059e 0x18a42564b8b89aa))) (q (q (w 0xe9c1d484ac97f7 0x320635d875898f7 0x134c26f8c9f0035 0x19747bd86549953) (w 0x160623485809a4b 0x16f638987b90b79 0x1a0a3dcc59f0af9 0x2de22c8c6230b22)) (q (w 0xa5c1418a7d068e 0x2de66b78399072a 0x35be31e863b1d81 0x181a50bc2cb142d) (w 0x15746304d939e06 0x36f65a7839498c3 0x16ea715c35d1d6d 0xba44dd45bb806a)))) (q (q (q (w 0x38be04988a09377 0x2cfa72ec0271d29 0x3ade13d81d9204e 0x2baa763c68b20c9) (w 0x39d277cc3c508ca 0x3c1e0ee81d90026 0x197279cc4131f69 0x389a7a0c49909a6)) (q (w 0x31e623f814118f2 0x389e1d685671e81 0x35127a0cdd10779 0x4c2c18f4388fe) (w 0x3400b87891332 0x6a7bdc8270026 0x2cf443e4f8786be 0x34d444b86d71f4b))) (q (q (w 0x4c006801711f2 0x14242564f7b9ef6 0x27da7dac3bf0a8a 0x3b0430349f788ca) (w 0x406e22083da9f93 0x40862f18d231661 0x408e435837719c9 0x177c0ee81d71631)) (q (w 0xf042554b198af6 0x76473c859ca04f 0x171c73cc46503ba 0xf043e3875f110a) (w 0x1e8423d83bf078a 0x42cc25384ab11c6 0x2b9a439c88910e6 0xf642208a9b089a)))))))) (q (q (q (q (q (q (q (w 0xb4c73c87cd077e 0x224c2e2860f0596 0x5c73a876b101e 0x7740ec8013001a) (w 0x1d542b2849b08ca 0x222644787730f96 0x219c3e680692175 0xf145e781c707d2)) (q (w 0x152444487991ef6 0x75c009800d002e 0x1ec43aa846503b2 0x21bc4b0878b0ee6) (w 0x219473a888e9113 0x126c0ee81d90026 0x1e843e38e7895cf 0x2b9c44985c50ad2))) (q (q (w 0xefc1e283b3110a 0x129c25588730c2e 0xf62439c5651112 0x4c75b8b3f210a) (w 0xb8c51b488983b2 0x71c82787cd10ce 0x1e647bd83c51df2 0x4c00680171112)) (q (w 0x126c43781d903ae 0x2c623e6c8731102 0x21ce0ee81d704ee 0x3400b87cd11f1) (w 0x222440747cd8026 0x203e24d888f2162 0x6c51bc35f1061 0x76c5b988ab0f7e)))) (q (q (q (w 0x4c006876b03ae 0x22247838779002e 0x126c009800d002e 0x203c4498827023e) (w 0x1f340948f7b110a 0x3400b88f910de 0x2e9464341db8026 0xb523e6c0eb02b2)) (q (w 0x2047bd47ab8f56 0xeb43cc876b17fe 0x21cc2bf859f0b4a 0x19742e185c51102) (w 0x1e343c7896d145e 0x224c1a984df0a8a 0x21ac8118ce319ca 0x75c009800d002e))) (q (q (w 0x75e447846503ba 0xe1408e865f13c1 0xa04006801704ee 0xdf432c889283bb) (w 0x11fc6fe863703ba 0x7760a9830106a6 0x225c59586931985 0x1e643b58f170436)) (q (w 0x224c439859f0b4a 0x9de009800d002e 0x1e6483b8ec7112d 0x5c54e83bf167e) (w 0x9ec0ec8013001a 0x764732886683b3 0x28bc0ee82770d32 0x1e2c3c78707132a))))) (q (q (q (q (w 0x21bc23285450f2e 0x5c00681db0f12 0x76644781d70026 0x170c31b8d870f31) (w 0x19b433488971d6e 0x3400b86991352 0x265413b41dd8026 0x2ffc3ac874f0e0e)) (q (w 0x11fc0408491075a 0x77443985a50ed6 0x76c3c4886f08ca 0x223c0098017001a) (w 0x32045ff41dd89a6 0x124407583ad0612 0x1dac23f89e10102 0x76c3c488730b4a))) (q (q (w 0xba40098017001a 0x134c0eb886f111e 0xdf408e89e084ef 0x134c0ee835304ee) (w 0x5c00681db0f12 0x54c0eb83010026 0x15144b781d883af 0x22120ebc46503ae)) (q (w 0x223c0eb8f7b170e 0x1a641be888c83af 0xfec264885c83b3 0x37f469a81dd8c9a) (w 0x223c0eb8d0d08fe 0x3400b81db0f12 0x37f20ebc2810026 0x14443c4847f03ba)))) (q (q (q (w 0x4c0068017112e 0x76e0eb8d350502 0x23e20eec71b05a9 0x4c006801703b6) (w 0x9de158860683b7 0x1a4c256858f0d0d 0x1e2447c847f0026 0x1424009800d002e)) (q (w 0x9ee0ed887303ae 0x1e643b5905d1ef5 0x9ec447859f0b4a 0x21bc009800d002e) (w 0x193213dc1db10e6 0xa047108dfd0802 0x3adc47c428188fe 0x225c28887890502))) (q (q (w 0x3400b81db04f6 0x75e0eb85090026 0x23e20edc3871945 0x3400b81d71a1a) (w 0x135467741d78026 0x1e84592887e84f7 0x1c8a140c1f113de 0x3e921c2c71d0d9e)) (q (w 0x406c5ba41d783ae 0x266c76e458f895a 0x18e47e386088cbf 0x1562367c5c50bc6) (w 0x154a38dc4f51992 0x13dc60c480f89ce 0x340eb88f8904f 0x427a006c013002e)))))) (q (q (q (q (q (w 0x138c356847b0a2a 0x1d6c07b80f501de 0x5e34a8e068027 0x163a0ebc3051f19) (w 0x2ef22c7c6950a4a 0x3463d475b829a 0x12c2439c52710df 0x221600683a9074e)) (q (w 0x22261d483a71885 0x361c446c3dd0ad1 0x1de42e28c510aba 0x31924d4c6390b4a) (w 0x2b9e00683a9074e 0x275a58cc50918f5 0x126c4cc4b259a9a 0x167c47c4885910a))) (q (q (w 0x165416285fe96e7 0x27bc86842c58b32 0x20457186ff092a 0x2dd63ca82e90ed6) (w 0x37ac75080930f7e 0x101411b822d0ed6 0x126c1d483f9074a 0x2dcc3bc88850f36)) (q (w 0xe9c1ff866f058a 0x2e9610983ab001a 0xb1411e85a311f1 0x341d383ff0cde) (w 0x3c325decba50756 0xbb41758f5b00da 0x79c7538a6f04aa 0xb145b985ae80db)))) (q (q (q (w 0x341d383ff0cde 0x29be5de82310756 0x2f3e1798aa90631 0x30661d483a518c5) (w 0xa5432686990725 0x333c3158a3d062e 0x1dea621c2f31552 0x3a0c2e28c639a1a)) (q (w 0x310c3df8ae30dfe 0x1dac53780811832 0x84c5d28bbd0462 0x22143cd84050752) (w 0x19bc1628b730ef2 0xeac00683a707fe 0x19325d2cec914df 0x12447cc862b0a06))) (q (q (w 0x37ac1928ea11fb2 0x23e42d18b750ed6 0x2e943ca82ff05d2 0xfe41d284050602) (w 0x1de4442879b0752 0x17fc13e82c516e6 0xeac1d38a6f0b3a 0x29be00683ff0cde)) (q (w 0x168c3b58b3d1d65 0x29bc3df88f90936 0xe9c33782c516e6 0xfe4442879b0756) (w 0x29be006840507fe 0x23e25b9cb3d11f1 0x1f2c74f4b758c62 0x2cec1c887fb0596))))) (q (q (q (q (w 0xd9c2f184ad0a12 0x18dc3f486990c9a 0xea41d383ab0c56 0x3a8453787990cde) (w 0x10141fc83ff16e6 0x1daa1b3cb75001a 0x1e843d789a9107a 0x1ffc3fb87f90e66)) (q (w 0x12b431985091676 0x178c00683a9074e 0x1dec31c8a6f0f32 0x30bc3ca8b750d32) (w 0xd9e47c836705ce 0x177473290770ed5 0xbfc13c836b0cce 0x1a6459d86370c56))) (q (q (w 0xeac2848f170ef6 0xd9c53787990752 0xfe420283ff0fd2 0x17764ca8795001a) (w 0x39942d286991475 0x342ee8c7a8ccf 0x3e641be877a8bbb 0xb2c0e185c50722)) (q (w 0x119474f85490c0e 0x341fc83ff080a 0x21bc28487c50f16 0x199c59e87791d42) (w 0x22143cd83a50756 0x1fa453787990bc6 0x341fc840507fe 0x1ffc79545dd8bba)))) (q (q (q (w 0x199e39787330f62 0x21be17489010655 0x21bc63d85090ccd 0x1e542ee876b0436) (w 0x29bc3cc83a9074e 0x2b9c00683670f7e 0x17760588b4e86cf 0x1daa437c95118c5)) (q (w 0x2e1c2d287991e1e 0x32a43198b09192e 0x1dec31c898f0f7e 0x1fdc399896d1a1a) (w 0x12c408f886f0ffe 0xd9c1d483a7074a 0x21cc7508ae70f2a 0x3420283f907fe))) (q (q (w 0xd9e47c800d1632 0x341b388890f05 0xe6447a839486cf 0x13dc248486f8d0e) (w 0x11ac169860e90e7 0xd740f68222910b 0x337424b42239616 0x2a52444c4d309be)) (q (w 0x2f9432e81df06a6 0x4182480c96d0b8a 0x34924d4c96113ea 0x19742a58ef70386) (w 0x26a43f2878b0f3e 0x4a466a83cd043e 0x11942df83b3075e 0x22241e285c50aba))))))) (q (q (q (q (q (q (w 0x34a47504a6f8602 0x18cc2d2877914de 0x1e6c70c87990736 0xffc1b38cab173a) (w 0xea43b4840507f2 0x29be3bd800d074a 0x325c573c5a51475 0x1f9424884d31612)) (q (w 0x1e0c31c85e31662 0xf141d5877b14de 0x1e6c0948e190f32 0x32ac1d283a9173a) (w 0x10141fc83ff06ce 0x373477c4a6f801a 0x6c36b81c30f06 0x29bc4f187411d42))) (q (q (w 0x1e6c70c87990252 0x32ac1d283a9173a 0x10141fc83ff06ce 0x1f5c64b4a6f801a) (w 0x2abc3c680691202 0x3e623ebc46514ee 0x1f5c480c1c318d2 0x1e0c6aa877b1112)) (q (w 0x1e641e283ab0dae 0xea45ce879b1c32 0xffc1b38cab074a 0xbcc006840507f2) (w 0x3a823ebca6f0f2a 0xfe41ff87d7167a 0x35c23ebc00d080a 0x34a4315864d04fa)))) (q (q (q (w 0x160c82e879505e6 0x18aa326c76b0756 0xbcc5c38d291996 0xca410a84e894df) (w 0x19747ae86390656 0x25b44b385c51612 0x167c36a86d30ef2 0x1e54679812918fa)) (q (w 0x3374326879914de 0x1254269877b01d6 0x1da41d584911c3a 0x1e6c3eb876b074e) (w 0x32ac1d283a9173a 0x10141fc83ff06ce 0x46428344e9801a 0x167c4328491092a))) (q (q (w 0x1f5c1d383ab19e6 0xd9c65583a50752 0x10141fc83ff09d2 0x56c106464d801a) (w 0x341455e827d1782 0xbcc7cc8cdd1c7a 0x29dc57b849694df 0x61c32788890a0e)) (q (w 0x167c1624af78386 0x1dea58cc8651762 0x19345378b1915ee 0x1dac04083a70756) (w 0xea45ce879b0fae 0x3a841b38cab074a 0x10141fc83ff09d2 0x240453b464d801a))))) (q (q (q (q (w 0x2f0c3c8877b1112 0xfa43c187950eaa 0x1e641e286d7209e 0x13a475084650c9a) (w 0xe945ce879b0102 0xffc1b38cab0752 0x1dac006840507f2 0x359c64b44e98fae)) (q (w 0x15fa326c5c30b8a 0x2d723ebc20b0bbe 0x3aac2bf8889853a 0x29be14a8bae9203) (w 0x1d846ce83030cad 0x3fd43d687a112da 0xc0e2ae85c50c72 0x1e641818d350f05))) (q (q (w 0x10141ff83671956 0x2b9c3bc84e90f7e 0x341d283f90c9e 0x1a4c16243038756) (w 0xe9c18185a31f8a 0xc0e1d5800d07fe 0x142443a84d3200d 0x190c34586851cca)) (q (w 0x278c75090090f06 0xd9c6558e190f32 0x3420283f907fe 0x3a82181c3030ef6) (w 0x21cc7c3468b9c3a 0x27d4750849f18c2 0x178c7fa85b10e2a 0x32ac1d483a50736)))) (q (q (q (w 0x10141fc83ff06ce 0x21d627487bf001a 0x28bc5f5806f1351 0x1fac2f2849f0f36) (w 0x26744b8810d0fca 0x125426985070caa 0xe941cd87690922 0x11ec23e86130752)) (q (w 0x11942df83b3075e 0xd9c65583c51d42 0x3420283f907fe 0x34a430b877b0b8a) (w 0x2b9c3bc88750f06 0xe94181877b0756 0x1e62181c00d07f2 0x1e0a181c3031c32))) (q (q (w 0x38643cc86d71c5a 0xffc1b38cab0606 0x1a2c006840507f2 0xffc1d284050606) (w 0xc0e00683a907f2 0x1aec4fa8ec30611 0x178c32c87f10fca 0x1e6469487830c72)) (q (w 0x20c464b8a3b0b3e 0x134c075877b06be 0x124424a8e1d0036 0xea41d283ab10e6) (w 0xfe41ff83671956 0x13a43df800d080a 0x25c200dc3030ed6 0x1dec31c864d1456)))))) (q (q (q (q (q (w 0x1e64162859f10ca 0xeac3c186d70a22 0xc0c1d483a7074a 0x3a8423283671956) (w 0x10141fc83ff0036 0x1614820439b801a 0x31f45718a9b0c0e 0x1d443e380811e6e)) (q (w 0x3a0c3cd86d50dfe 0x32ac3b480eb021a 0x6c750846506ce 0x3420283f907fe) (w 0x1dac27487bf03ce 0xd5c7cc84950606 0xea41d2883106be 0x3420283f907fe))) (q (q (w 0xc0c3b584e90f7e 0x1a4c5f3449f8b8a 0x1e6c8278795065e 0x17f412083c50b82) (w 0x1f5c2cf82750f32 0x193c24f8c971476 0x6c1d483a50756 0x1dac1cd83671956)) (q (w 0xffc1fc84e90606 0x1dea00dc00d080a 0x341cd801b1442 0xc0e7d789d68037) (w 0x16ba00dc01b11f1 0xd9e2ce85950462 0x37821cdc5231bc1 0x184c25443ab8a3a)))) (q (q (q (w 0x127e1798bbe880b 0xd3e3588483069d 0x28ea274c6491f61 0x11ec4a5458598ea) (w 0x369c08387828b7f 0x218c23f8de513c2 0x1e222e0c4d309be 0x1a92326c133027a)) (q (w 0x1a44808468b81de 0x1da677d88c88d63 0x1dae6e88b470929 0x25b430a479b863e) (w 0x184432c461593de 0x395480b88468faf 0x3bc0f3909a90e7 0x18a43cd863290eb))) (q (q (w 0x356a57bcb8915cf 0x2c6657b831116da 0x2d1e2418d530f05 0x2e745aecd510c65) (w 0xa7458c8209168e 0x3d045ce4af795ee 0x2bdc13086329633 0x3c22130c8c90dd2)) (q (w 0x29fc6d28af7997e 0x1e7c3d3896113ea 0x26aa5b6c3c50aba 0x24445b6856b0b8a) (w 0x157447f847908fe 0x1e0c0228ccd0c62 0x24d44958245116e 0x13844eb4b6d9c32))))) (q (q (q (q (w 0xf1457b4b7389b2 0x23fc46f89d91222 0x2766022855d048a 0x32fc5848f391351) (w 0x15741e28129080a 0xd845b949a992c2 0x18dc32b8b0906b2 0x26a4488847f0c56)) (q (w 0x1fb44ec8fe71a9a 0x1e944b089f514fe 0x17142b5879f0f4e 0x77c47f893f1356) (w 0x11470c89350aba 0xc4c43187830c62 0x158c5b681190212 0x24ac0ff81df1c32))) (q (q (w 0x1bc2d543138402 0x4254538456380ee 0xc4c46445ab912e 0xc4e4a282611086) (w 0xb0c05a832f02a1 0xfdc29e81bb0372 0x2aa41ba8349098e 0x11fc24184810cc6)) (q (w 0x2d7444b84950932 0xa7418a8311167a 0xc464a28631128a 0x152a18acacd04b1) (w 0x1e5c729466389b6 0x20471f49a98eaa 0x137c3b4886293b3 0x32e46e183ad09a6)))) (q (q (q (w 0x7a40408465128e 0x417449a8b871256 0x14fc45889450252 0x3794284825283d3) (w 0x8243cd878301d6 0x2444049863308fe 0x2f6c3c1476993ba 0x1da40f488df1576)) (q (w 0x2774458884303be 0x232413083130622 0x18a43cd41e9928a 0x46457383188ed3) (w 0x210c0f481c310c6 0x232413083130622 0x2cf448f41e9928a 0x83a0f4c94503d2))) (q (q (w 0x18c2130c0410aea 0x86c56b43119356 0x29c67da8a9a8627 0x134c3a8878d08ca) (w 0x18aa56bc47f0102 0xb9c2b8827919ea 0xf4185820f0416 0x3434319876b01d6)) (q (w 0x15c64a2830103be 0x22c423f8ad713de 0x251459e891f1086 0x167c13a8d7095af) (w 0xcba573c20f0416 0x286e2cf8d711436 0x24ac57bc5c517c9 0x26dc30a83531436))))))))) (q (q (q (q (q (q (q (q (w 0x15c431886290c66 0x251426981df13de 0x2e1c1d7892a8ae3 0xab428589350b6e) (w 0x9645ff8545078a 0x24fc2328a9b04aa 0x1bfc3a8878d0642 0x77c56b89110ae2)) (q (w 0x210c458808109a6 0x15c64a28b3d123e 0x142c59f8beb1255 0x3bc07b83bf0782) (w 0x31f454d85450426 0x1b543a8878d0656 0x20447f893f0e56 0x417449a812905d2))) (q (q (w 0x34241954a1b88ca 0xd5c07780f714f2 0x27bc30a8e4b0616 0x24d402689471436) (w 0x23fc49f812920ba 0x210c040830103be 0x95250dc2e91162 0x125453c83ad1502)) (q (w 0xd5c07580ef01ee 0x27bc30a8e4b0616 0x29c2540c2e90102 0x119454087510f1a) (w 0x2b1a538c47f0102 0x140c43180f50386 0x23fc49f8a71128e 0x2444232808109a6)))) (q (q (q (w 0x134c2b888df1436 0x247c42188b103be 0xc2a2b8c945167a 0xeb45ff87590d76) (w 0x11fc4f0849101d6 0x25da50dc08103be 0x222471d497785d2 0x3ac07a849910c6)) (q (w 0xba450d891112ee 0x247c2b8830103be 0x210c4588945167a 0xf43148ae69113) (w 0x18cc13084990922 0x251444488df0602 0x10436042618ae2 0x35422380ca8ae3))) (q (q (w 0x295c55b81628d83 0x350c48848898252 0x84c10d8f4711be 0x3c0c2c38589077e) (w 0x311c308863b0b96 0x1aec3f886590cba 0xd7c30a830f0f5a 0x82c431828509be)) (q (w 0x24fc0758111021a 0x22c418081df11fe 0x2d1c3b586328b0f 0x29c6019816e9437) (w 0x2e1c49a85871436 0x247c1078d0d128e 0x29c2107c301167a 0x83e10785878222))))) (q (q (q (q (w 0x2b3a50dc5311c49 0x982538c21b078a 0x5a2107c945041e 0x161c7fc816d1fb6) (w 0x4447fc816c84c3 0x984107458782de 0x2a06202865484c3 0x2baa4f4c55d13d1)) (q (w 0x58a56bc50f08b2 0x88603782211836 0x3122573c25f0c65 0x143c0af80211dc2) (w 0x170448881291112 0x368c2a484d50a12 0x23fc49f846514ee 0x1b6c38e896112ce))) (q (q (w 0x8652b87250f26 0xcbc2e0c6290929 0x16ac1148041007a 0xa745a7802111be) (w 0x225c573839106a6 0x1a7448f884303be 0x974319429d8c62 0xd7c010425d865e)) (q (w 0x10401e85c08043 0x1e0a12ec5ab04ba 0x9740fd909513ca 0x218c01088df0be6) (w 0x247c42181df053a 0x438a010c6310d3a 0x32c05881fb969e 0x97617180330072)))) (q (q (q (w 0xb7c3c181072091 0xa747398210853b 0x71c431882104ba 0x1a7448f80210386) (w 0x210c1808897136e 0x251410782610c62 0x83e0778e948043 0x1252108c14519f9)) (q (w 0xf623f8041007a 0xa0a010c02103d1 0x2b20f4c33105f2 0x154c2ab84e709e6) (w 0x1314224898c815b 0x97623f8cf90962 0x9862ca844f0959 0xa76225844f0965))) (q (q (w 0x58a16fc0811989 0x33ca2cac06f009e 0x2b3457145aba0a6 0x1b0400745c18102) (w 0x3a2f9c50109de 0x2d0a444c50109de 0xd7c1874acd87a2 0xd5c53c4ae781ea)) (q (w 0x2d1e2738d609687 0x2d761b085cd0cb9 0x3fe25b6c4830929 0xed250fc8ab143e) (w 0x79c4f44b73881a 0x1ee62b087b893d3 0x37b25bac5311319 0x13bc2494b898386)))))) (q (q (q (q (q (w 0xba41c28924974b 0x120c0848492870b 0xa24143830e975f 0x2ef64d286309763) (w 0x335c3884bbf8a7e 0xfdc20085069783 0x3b5c5c784aa8a0f 0x124a5c7c12912c2)) (q (w 0x2f0e26984df138e 0x1b3a5f3c3b71bb5 0xb2c1cc46cf9766 0x1a0a367c6cf1767) (w 0x3fc42534b419682 0x3f0c3338df69833 0x34344634c1b8436 0x30be2848e16918f))) (q (q (w 0x33e40a5814518f5 0x47c1df8aec9887 0x318623f8a19095a 0x14244ec8cdb1465) (w 0x2408e4c6198c2 0x1ccc3d78a9298c7 0x1574546858a9527 0x1a5e34b871a8b17)) (q (w 0x27d43d1888d134d 0x22362ae87e50fd6 0x15ec2be84250b75 0x36c445e45bb8406) (w 0x1e2c4b689951612 0x231c31c84030f1a 0x2a362e28d86934f 0x1d5e54e87570b19)))) (q (q (q (w 0x363c5a782371719 0x17841c583391812 0x2e3631c886d0cf2 0x1dc4517909d2165) (w 0x2e343fb87f90f42 0x22d445e8a971626 0x22fc31c886b1182 0x269c26f884b0dae)) (q (w 0x151254bc8b3118e 0x34d44624a5194a2 0x2a2c2358ce6971b 0xbbc53c4c65838e) (w 0x155e707855698eb 0xd8e1c3838906c5 0x31ee12a83250cf1 0x26341df858b1179))) (q (q (w 0x14dc0a585310962 0x162e1d6847f0436 0x37942c58ced117d 0x12446d381070f7e) (w 0x137c425847f13c2 0x1fe22c5c8c709a6 0x2a4e33b87ff1526 0x144c76084651a4d)) (q (w 0xe241c388b50a1a 0x320646386391526 0x162430c847f1079 0x33fc33387f90f5e) (w 0x20f610d88c71902 0x162c4258e1b1055 0x231c41e84d309be 0x20f42d888b8907b))))) (q (q (q (q (w 0x2e3446488c5118e 0x2e34464858311ce 0x11fc5158b08907b 0x144439588b912da) (w 0x275c1778a35064e 0x15ac1d681e31c72 0x230445a85c50ad2 0x22f446385d10c72)) (q (w 0x2c0c51c828e9097 0x1c1c3e387ed1612 0x1ea43d087a50e66 0x18e446088b51096) (w 0x17a446388bd0b8a 0x78c1678a42851f 0x19cc5248e389097 0x134c7794a2b8c72))) (q (q (w 0x22e44b68c431612 0xc9c28485110e56 0xa3c30c8a2b146a 0x18e443588c1116a) (w 0x212c2f585e9117e 0x231c45e85c508ca 0x13542868970851f 0x22f42e28639051e)) (q (w 0x2e344648465118e 0x231441e88bf170e 0x1fac12586b6851f 0xc9e31c8655175a) (w 0x14242888a191171 0x26541948951023e 0x1d643a782ef0e66 0xb3c1f489d71456)))) (q (q (q (w 0x17a446088b50496 0xc9c26a84db0bd6 0xdba125c8c708ca 0x2a7454d882b00d2) (w 0x92c30787c9145e 0x2e34464832709be 0x231c5c388bd0b8a 0x20f445f8465051e)) (q (w 0x2cb2125c3bf118a 0x3afa193c5090a22 0x20ac1d685691572 0x25c42698bc30922) (w 0x1674312855b064e 0xa3c23282130496 0x232431c85e10b8a 0x22fc5c388bd171a))) (q (q (w 0x92e46288c7107a 0x2e1c45e85c5118d 0x1f2c2328606851f 0xc9e462828f0ff6) (w 0xdbe2c58c2f1055 0x22e41b784651339 0xa3c193886d19fe 0x18e441e88bf0496)) (q (w 0x23144638b8d1192 0x239c7df8f168497 0x12c41df8593117e 0xcd431482130c66) (w 0x231c611814d0662 0x92c4598b8d1192 0x239c2d8428f918a 0x269a193c8c7117e))))))) (q (q (q (q (q (q (w 0xc9c11d87bf09f2 0xcc419a862905f6 0xa3c45c8511118a 0x92c4598b8d1192) (w 0x1cfc7eb870e86df 0x2a5c04084db09aa 0x22d41938b87134e 0x47c632880b1182)) (q (w 0x232414788b90a22 0x20ac46288c7171a 0x92c459836f0272 0x369c0a283fe8497) (w 0x11fc6f284af1c42 0x267445c850909a6 0x239c23285b11b0e 0x22f42e28e19117e))) (q (q (w 0x2e34464863910d6 0x92c44c88c5118e 0x92c44c88c51ce6 0xa3e42889508497) (w 0x2e0a193c2cf0c1d 0x4a4147436f8782 0x178467f44f98a22 0x92c59e88ba8b17)) (q (w 0x1334315424b918a 0x38606f80e1095e 0x132412e80e50c55 0x11fc0708493092a) (w 0x3cfc2a540e18ac2 0x13260a684b484bb 0x133603b806f150d 0x164e1c885dd0375)))) (q (q (q (w 0x1a222d8ca790655 0x26044af45dd9f82 0x1ade2208dde8c57 0x1efe200851d1c41) (w 0x202e16d80b120d9 0x38e2415c68f2075 0x358c3ea483d8a1a 0xfac02583ce9097)) (q (w 0xa8c053404b87c6 0xbec0a383328547 0xf3e0888b7e8667 0x1f1a1f1c1111709) (w 0x37c1d340a98152 0x21466ef8de51432 0xe2a435c47f19d9 0x19e467f82bb1ea2))) (q (q (w 0x1cfe387873f0c72 0x318a268c4ef09a1 0x13bc80948998022 0x22d60e38df49167) (w 0x34245dccd91345 0x2d3c54f48bd8156 0x321a45fc2db1812 0x1f457648c1806a)) (q (w 0x231e3248684918b 0x2782464c3bb190d 0x239e23f8da710a2 0x15421e9c14b07a5) (w 0x25f24afc4210856 0x25b4647497d8c72 0x181c3e389818f42 0x2a430449a38b8a))))) (q (q (q (q (w 0x3dc34540a98bc6 0x1a24311832e8d17 0x28ae09d816c934f 0x28d66e38d310961) (w 0x582521cf451811 0x3d44294a49958a 0x22e645c8a979066 0x14254fc35913ad)) (q (w 0x258425584a50c2e 0x42418e405193ea 0x15f456d83a49573 0xe94104801a874b) (w 0x40158f3a874b 0x1b2c37a8745076a 0x41d414140018e12 0xd3c55e800d05e6))) (q (q (w 0x50c2b0810905e6 0x2af627f866a869f 0x52596c2f321b1 0x2ed2274c5f509d2) (w 0x46c24f4b7f827a 0xd3e1a78b2d0036 0x15e224fc2051e9d 0x140444c4b2d931a)) (q (w 0x2ad63148ab50922 0x2e0e11d83d51b71 0x125424884ef1131 0x176c3dc4b858902) (w 0x167c2b0898d165a 0x40c08883fe8bb7 0x2ed608490da971b 0x425a5e1c0f51cb5)))) (q (q (q (w 0x186c7c44c23826e 0xca47d0832a985f 0x254415d8cfe98c7 0x139c27987e89903) (w 0x32fe0be81ba9953 0x2ed20a0c1410c99 0x12141d5464d8226 0x12163498f7c8757)) (q (w 0x16f2268c48109a1 0xf4413045bd8b66 0x18ae29a862a84c3 0x36ca35bc4430d6d) (w 0x4e48434bb5801a 0x2c660898b18998b 0x238a56bc3c115ad 0x111c54148e3873e))) (q (q (w 0x8860928220888f 0x42ca2b1c0810ac5 0x1004870439f873e 0x1cfe642873e9507) (w 0x15522c0c2450b01 0x3c00d4c858d2a 0xea472b87949993 0x12e432c43a7874e)) (q (w 0xa1c2b54ccb8c76 0x1f2c3f587a30c1e 0x2c22143c6170fda 0x31cc1284ccf8c72) (w 0x267e1af899e84a3 0xcf619e833b0651 0x382a639c5251bc1 0x10d428c4cdb820e)))))) (q (q (q (q (q (w 0x25846d28eb5094e 0xcda66ec12912ce 0xdc46e04ce3829e 0xfa45b983e686e3) (w 0x203e290880e96e7 0x3654672cabf02c1 0x17dc53e4ce780fa 0xf9623483e499df)) (q (w 0x33ce0de80e30375 0x33d610d85e31525 0x1ca659587290659 0x2c8a67cc1c7103d) (w 0x18c51242fb85f6 0xd3422580b707b2 0x4a42888c1a869b 0x19240bf85dc9837))) (q (q (w 0x2d0472782e482ff 0xa5e1cc8395052e 0x177632485330d09 0x2802324c6d71265) (w 0x34bc7b74a018bc2 0x4d25a0c16902de 0x4d65c38b190c52 0x36e258cc1131681)) (q (w 0x140c64f4b41877e 0x34161bd8e3099fb 0x34260af90a302c9 0x142c1fa845d0cc5) (w 0x2d42331cee30a1e 0x85c2c44d258c6e 0x9ec22e45e78bce 0xf046484d318b8a)))) (q (q (q (w 0x258456e83289923 0xee424c4add92ce 0x11fc4288ccc9a87 0x1e343098a4e9aa3) (w 0x11641e08a32949f 0x142c23d89be9aab 0x158e2b1878a937f 0x40326b0c5f70591)) (q (w 0x137c6d44d638d2a 0x19526d2c4651ae3 0x104626d85450822 0x1a547c18d73052d) (w 0x15fc10185ac852f 0x173419345798af2 0x275c71c8fa89b53 0x36ce1658d129b63))) (q (q (w 0x181c306828d0f55 0x24f6226893c851b 0x363a59ccb391551 0x289a6dcc1a702fa) (w 0x1c1c1284a278c72 0x92a128c2150e66 0xddc1254dcd9552 0x2a462098a9086ef)) (q (w 0x32626edc4db1759 0x14444dc4c998212 0x37ae5df891d05e6 0x24a46f589b70731) (w 0xafc4999001113e 0x250c1798b91129e 0x2f3c5ed8c98857f 0xbcc1978893057e))))) (q (q (q (q (w 0x10458f42bf91ba 0x53c6378c990636 0xafc4a7890f05e6 0xe6c00a42bf91ba) (w 0xb841cb439b8756 0xe1c1a24c6f86e6 0x3082177c64105de 0x302c56f4345985e)) (q (w 0x1f146b483ea985f 0x26dc85e84650e9e 0x35e46bd859f0bc2 0x35a64a18bbf123a) (w 0x70c63b8a3d1b1d 0x119463289d9103e 0x4a444989b70a22 0x24cc6b48bbf123a))) (q (q (w 0x22bc4a1808120ba 0x28f658c8841057e 0x224c2888c651fb9 0x37ae58c88410252) (w 0x1f2c30585e11741 0x1b642b38213077e 0xc5466f8cb915da 0x207c5ea81c71ee6)) (q (w 0x20409488931666 0x2c64420905d1266 0x159e6f5894708ca 0x182e3d08961073d) (w 0x35a44948a3d0acd 0x22bc040905d1266 0x2efc48e8b191082 0x3f22b3c2bf1286)))) (q (q (q (w 0x58416f82f1004e 0x1b4c37e81c30656 0x47c83b89d90cce 0xf246ef84b10a12) (w 0x178c10d8757077e 0x167c499808108ca 0x11fc69a8633128e 0x24742b3890f0126)) (q (w 0x210415f8943177e 0xc0447d8b19115e 0x2d3c45f8f9081fb 0x159e09b8fde857f) (w 0x1de4240834701d1 0x2c40558c970506 0xd1e44081b70166 0x325c268834b0505))) (q (q (w 0x220405981b50162 0x1de20dac09d0136 0x3b5a268caf50292 0xda460482c90426) (w 0x275a449c881169e 0x195c208847b0522 0xc1c31c8a6d00e6 0x92c494821305d2)) (q (w 0xda460482ab0592 0x248c5a7837506fa 0x1f941a988e91102 0xa46449878b0e3a) (w 0x325a449c7711635 0xa4251ec67b0a76 0x120464b8431089e 0x69444987f90926)))))))) (q (q (q (q (q (q (w 0x234c2b38837023e 0x28f4495850909a2 0x68c1a381b50376 0x2740ce809b0132) (w 0x14842958c96834b 0x24140a58d148523 0x6ec1488913034a 0x27404d8347036a)) (q (w 0x68e0ce81a30132 0x69629b8531192d 0x24820dac4ef160d 0x229411e8c1b0b3a) (w 0x244c1c888d305c6 0x20dc1a8827d120a 0x248460d88a4847b 0x184069859d05c6))) (q (q (w 0x20dc469823d00aa 0xd440db856709a2 0x8f6482891302fa 0x391c2318db714d9) (w 0x151418c824b05d2 0xa3c3f2878b070e 0x24a441b86391dae 0x140c08f856701ca)) (q (w 0x2b9446981b709a6 0x15c3bc8af502f6 0xaac06982c90426 0x241411e82831812) (w 0x110c224892b1226 0x28f414881a5089e 0x26447489230a12 0x6d464b80b30862)))) (q (q (q (w 0x220404d809d0346 0x18422380d281cb 0x30240bd877900aa 0x39465f81bb037a) (w 0x22040da8c970166 0x68c04c809d0136 0x68e0d1839081cb 0x68c17189eb1149)) (q (w 0x24ac489890511a6 0x28f414881a509a2 0x27449181bb036e 0x43441b819901d6) (w 0x1de405581190496 0x39604c80e5020e 0x6660ce8d41169d 0x6a4262841d192d))) (q (q (w 0x6dc06880df0886 0x2d3c05882db0376 0x68e0bd80e51102 0x6964aa8d7d1c71) (w 0x5ec0d18107034d 0x32fc60441a381ca 0x33e04c80ce834f 0x33fa11ec535186d)) (q (w 0x33ac00d4291932a 0xd465b88b3a868f 0x33aa20ec4f31a85 0xbc463a413f827e) (w 0x10c6604839885e3 0x3b341c282cb047d 0xba46fd8168847f 0x111e098801a8887))))) (q (q (q (q (w 0x6a224c52f118d 0x1952268c117020e 0x2adc5e145678e4e 0x37e44674779933e) (w 0x224e0a28a189103 0x134c329901f0931 0x6e422881b6918f 0x25561768ee688a3)) (q (w 0x51e0a781470035 0x27ae02b80550669 0x92a51ec1171731 0x1cec1c54b0798d2) (w 0x2dc658c88409637 0x17fa58dc6c91635 0x3f843dc4b998d26 0x82c2cf85611743))) (q (q (w 0x17fc2298ae897ab 0x418a574c2751a16 0xa964a9857b054a 0x254e1eb85ab19d5) (w 0x312261bc0630379 0x3f541834c4981ee 0x1ffc3fc86bb0ee2 0x10a46b34c6990da)) (q (w 0x15844348a550776 0x111423844298b3e 0x24765df891c90d3 0x1fd44f2c9e50035) (w 0x29ec25547f5801a 0x3f3c572801a94ab 0x31d63498fc494f7 0x3dc140875117fd)))) (q (q (q (w 0x2a3a140c0770766 0x23bc79e4a8f8dba 0x3ac46348ef85a6 0x79c3d08be51d06) (w 0x41040298a9c918f 0x20437f875115c6 0x2c4c4eb4c9783ce 0x34564638c969a17)) (q (w 0x18ae2fa83d10c55 0x25ca6a0c46f0ab1 0xe9a4b9c63b0a16 0xe9e23f8ccd0206) (w 0xe9c0b58111163d 0x4ec23f8b8719d6 0x2e04666416b801a 0x237c3c6827e874f))) (q (q (w 0x213426f8d3517ca 0x17144e7810d03ce 0x203404483a8939f 0xeb45a6816f1aa6) (w 0x18e44b884d30932 0x119469a88df0a22 0x17144e783a70906 0x5ac467886511ba)) (q (w 0x226c5c388d3001a 0x203646884651c32 0x25b44ca873f191d 0x3afc3a8874f0f42) (w 0x18e44b884db09aa 0x1dbc741824a8e7f 0x12646bf80eb0232 0x213439f83ad0766)))))) (q (q (q (q (q (w 0x134c26f84d509b6 0x144431c8fd712e2 0x23742e28d3511be 0x234c46b88cb10ca) (w 0x1cfe44d808108ca 0x14245178b5b1bbd 0x119466789710fd6 0x1e5246bc6390b8a)) (q (w 0x369c4268cdb19da 0x237c46b84d309be 0x11fc44d88d31a6a 0x2034416873f119e) (w 0x1cfe5c38e1911a2 0x18c439f869911b9 0xd6416689d68e7f 0x2ab41d783c106c2))) (q (q (w 0x2a845588a7312e6 0x20423284df0386 0x273443647958b8a 0x1cfe59e873e901b) (w 0x226e11d814913f5 0x25ce3498b790c5d 0xe9e314810d074d 0x2faa1a3c147068d)) (q (w 0x2b5c3af49cf9922 0x27ee0778157099a 0xf445adc5370969 0x2e060408c6096f3) (w 0x2bec2584c6188ca 0x53461483350c52 0xcd42c8862e95f7 0x1cfa2c8c6930662)))) (q (q (q (w 0x24c1254afb95f6 0x2aec5c88aa89acf 0x14c6f94abb85e6 0x2bb42e08315055a) (w 0x35a60f384650102 0x1d543cb8e530001 0x1b6436e850b0e06 0x2b7c65c89d915ae)) (q (w 0x8dc7d14d7d8102 0xe4437e8b4f1b6f 0x134c26a88bf0002 0x36e2000c5110b06) (w 0x1e5c1a986dd172a 0x37ae31c827f0cb2 0x3afc5a78db70e9d 0x136c45f80010722))) (q (q (w 0x3f5c288846509a6 0x25bc6f540018102 0x1a4c495800104fe 0x205442b903f01ca) (w 0x160c6be81c70386 0x20449188e9001a 0xc040a980c31252 0x2e1c57d890508ca)) (q (w 0x1c0459540018e7e 0x20545ec81c7150a 0x274442b83791b1e 0x24ac10985110c72) (w 0x1f542c8833504f2 0x30c4948001023e 0x54c39f800d120a 0x65c3830115f6))))) (q (q (q (q (w 0x29fc636827b139d 0x1bfc38287a112da 0x49c35686f91e76 0x3452072c0810246) (w 0xe742c180e500ca 0xa042328b870c9e 0x20c41ab81e70b8a 0x29ec44d849681cb)) (q (w 0x3e3426980eb075a 0x325c3d08be51d06 0x160c032881110a6 0x17144798afb0e7e) (w 0xd7c1ab835303ce 0x258c1cf41239062 0x150c13d80ef139e 0x1e844b68be51d06))) (q (q (w 0x11940f38c971ad2 0xd742e282810102 0x31b2380c83106ae 0x48c38090c112ae) (w 0x160c327839d01ca 0x39623281e7170e 0x2a74077805320dd 0x5842048ae3213a)) (q (w 0x1e9c36e870714fe 0x26da091c0810f52 0x35cc37e8701a16a 0x319437a881f1e76) (w 0x273c1e3850b0d16 0x24ec04081e7153a 0x218407780f70246 0x35ca44dc46501ea)))) (q (q (w 0x1b74545881f0e02 0x218444d87590e9e 0x48c49d80f701ea 0x1b41738e968247) (w 0x1b644f787030616 0x24ec09181610daa 0xc042c180c3073a 0x20423281e702a6)) (w 0x247 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,616563958719987815330739462169),(1,32039854985043496312889349),(3,1805979735667294212),(5,15302303891),(6,163),(7,119860593524869),(9,551314261484843848226273820464185927213077),(10,119860593524871),(11,140202833838288),(12,119860593524883),(13,9798992004),(16,17047003262),(22,15385039450175134900229),(23,62871669684270893469147278),(27,990895282651873413),(30,14429757573),(31,13221699717),(37,99143944944950097314693188),(38,1139537711398584407),(40,1022627332297918447693611843624),(50,7181353014),(51,7305658333200229924999),(53,180324604715015),(54,51181281693435758141896878924899754004),(57,1720444882952609847),(61,16980385975),(73,8412530502476195242009),(75,24696938593),(81,74961518311344329976946836),(84,4685959440113609506864),(86,1153047963545354439),(91,1040455773099253903),(92,113260906021007),(97,76473081297118850762317849),(103,62870636581019528467644549),(109,1270064574820999191),(110,11437553313092724973609),(112,69823915677937120580886660),(114,5050891957390074323388774230597657),(115,100067639189659),(125,1033125766064871882756),(126,138550613180540),(127,1116979029519540358),(128,1008890439170834528),(130,118209647976595),(133,8117414155484079988869),(135,99516071157893),(145,21102972423031155340914318706244814474610634596374),(151,25994340335139282386731012),(154,9187518979738357145732),(159,1040449725516685447),(160,824242854582845526),(163,118209782145156),(173,71939609694265668510605484),(181,1121523315237920822),(186,1603350193733673028),(188,155039394127890),(191,1148544363716632733),(192,139100771729555),(203,703187724824897537175839735820),(204,6973598929323574829197),(207,66800826171962781559038094),(209,1026907036569444452),(210,63473212927221098099349964316182241324),(211,8191151594932064624782),(218,120409140994196),(230,421967749017621098016838501415330152333316),(231,92919001415813),(232,1153060607928934588),(233,139103322169492),(234,628949710622483078592865738907),(235,107599010086621373790593045),(236,1139547608681324701),(237,1720444884026351671),(238,15089657353967874932752),(244,824254400864469142),(247,13134568224772871004165),(249,10773132750418941878276),(250,51177306242105847302383458256748167174),(251,732948758531360015135107252228),(252,1153060607929049303),(253,783719254767935633),(261,810742502202318980),(262,1026915284316102788),(263,16948995716527066676862577939511820292),(264,1144032512986611838),(272,3800277004653611393031),(273,14020912673430744506413),(274,10847144907794660253702),(275,1153060608129867924),(286,1148554259388358860),(287,4685936921012873895977),(288,1035923583082487942),(289,1035927981732978822),(293,1474612),(295,1616862093402497118),(296,15975128093302922223652),(297,3579091711206761898004),(302,29319845686869884097708052),(304,8560329705974398599375),(307,70126147164342885991891080),(313,37480611392548597035008028),(315,1657384041869353007),(317,1711436585126076507),(319,12987079838376689066064),(320,3984951636813498490885),(321,102266259734690),(323,14056905428457342238765),(326,911157118285149348113598971920),(327,38388006882169101574660118),(328,1860056473481887838),(329,1657368647431487533),(331,1148541612319850653),(334,131406069620886),(337,918838238302544004),(338,70126147164342885186486420),(343,1589793210597842966),(346,1540282755714834454),(347,14093884496541143916583),(348,1396146124410445839),(350,129359121261711106125381646),(351,66497893677733927848083592),(354,9371990951566763475142),(367,10920936392636995239961),(375,15385156547615750807578),(376,262463237633895815541051154436),(381,12282175635),(383,837769598330101906),(385,4259943249667425795935813604264818132923138092),(392,16711139452),(393,11437445226701668032534),(394,14508622630536774728990728),(403,1657384041869320233),(409,118209782268051),(414,1396149423549374486),(415,1720444884831576111),(417,15101255833),(418,12618969110134265290759),(419,8523364151434700537988),(420,981888634763567250),(422,76775608129651959530176711),(423,127008962437301),(424,14094924830806597419078),(433,314468808837270880602240155676),(434,123314344715807602564980802),(435,74962182506742967994728631),(438,9408654724793481052317),(439,103367843486942514576285721),(440,9335178530957926088861),(443,16980090932),(449,936828446482432135),(450,3800484175735572308009),(454,1765480327390117934),(461,1013428127752880263),(462,138553766576195),(463,881516675039932465394288345092),(464,423386195876323335),(465,3689794720588882346055),(466,70126147164347283568476294),(467,125356339339417),(468,950348591616016516),(469,123709756727431),(474,1459221259950268420),(478,125358017388676),(486,463918594066161671),(487,115458989695109),(489,999917328870793351),(492,117661570228358),(493,126457663250566),(497,120956547833989),(498,1477219165248036872),(506,15053020595190753755202),(508,923326993851793540),(510,4686036001307275018281),(511,932334193106534532),(513,1585336894333091927),(514,1540298698364862486),(515,14765416596),(516,10920927384338631565337),(520,114860939934234693262360653),(524,129661279064764051601522700),(526,123708816654469),(532,1135044010799046789),(536,140749971931281),(537,1657385143260405839),(540,1153024870982238383),(542,227057674674255),(543,128452427041132916653998094),(545,11363883482615470546997),(547,84122774061188),(548,140754602909911),(552,13892796566),(558,15053020599039849799746),(559,1585320400316006429),(570,15034097808),(571,118210788761747),(578,1148554809076801686),(579,126458266828947),(591,9335083949869669720237),(607,1270067325613342747),(608,115465033918161135642271766),(609,15495837029652341907482),(611,9298167931629485654164),(612,999917328870719671),(614,1787965337627672585),(616,10537312390),(626,307041169708493860410606764060),(628,77077839584555615481380999),(632,9445872513898667016349),(636,38388006895679900456771609),(638,1540300897656692758),(642,633901773121827541579378098328),(643,1135030266232430748),(652,17614218290707897049534109230584750124),(653,311992929939422362203222278210),(655,1148554259522642124),(683,1153061707440701647),(687,213861857525859),(689,874016801191287238682191536137),(691,309521886043794948979329105940),(694,26296350433634148407255060),(696,14765301893),(697,1720444883154100286),(699,71637304308265030409142420),(700,74962108715263623284949125),(704,111233277801860082050605073),(706,9298203974172413665476),(707,139648245497982),(709,1720506457818898526),(711,9408875429215654789254),(712,1148554809680781462),(713,8191147091332437328017),(714,1261029338288168967),(725,70126220951332925597876375),(728,421967748591690496340042733040795356643332),(731,262470492369517728868474404903),(733,9298203974172413337733),(734,37480722248663321169739820),(735,124826203002631686776643639),(736,30527332484809677464608790),(743,8032745365302281415640391833042985),(744,1603350193599430733),(745,14021128846212858257453),(746,13503584176538181550126),(749,5050891988826462662457761843183748),(750,17181958363),(751,138554371571884),(755,1612345298024521769),(758,14093884496543895789647),(761,66799645494767073151221893),(765,139654017630414),(766,131407076245678),(767,139654017433774),(769,140204713017532),(773,1032566818266047018599832535044),(778,15385147558008749203492),(782,1909593318791725106),(789,1153061707843297487),(794,140212620182001502745039445450184330575897),(804,9298194910891219886167),(806,99515802632216),(815,1715940184887697456),(817,1010265462141159845005101645856),(819,1400689310013571110),(824,37728467801990760517956824236839694725158883442692),(829,17114554525),(830,9482775003198496850098),(832,9445881522747994783951),(837,14499438108649850052614),(838,139103523217565),(843,139104932888801),(848,1751936540138848260),(849,122056328003731),(850,1769950938648330244),(851,1261025489527685127),(852,3449113),(853,124824616366432827151122451),(854,1823994134176776196),(855,1842008532686258180),(856,140204444491996),(857,126033542186047456325828627),(858,15385147558008749203476),(859,14430118095),(860,3514653),(861,3547445),(862,89767428043307229095829545),(863,140204712886453),(864,932341889620869256),(865,3514641),(866,136349710737557),(867,1751958533056086060),(868,1769972931565568044),(869,14352044320389790793794),(870,1612345298024652847),(871,1152991331984662629),(872,7464233776522707283905759834374210),(875,69825901371479),(877,3514649),(878,3547417),(879,3219739),(881,3318043),(882,3350811),(883,2892061),(884,1143998427991883828),(888,262460819671553603842240454660),(891,3252519),(893,123324527485173324740878398),(897,3481897),(899,3547433),(900,14499618272979467206722),(901,14794766178158820032578),(902,1783483730447679532),(903,14942340130748496445506),(904,1819512527466643500),(905,1842030525603495980),(906,69825901346903),(909,140754468765921),(911,13023964316573926596628),(912,3121461),(915,14056905428455328612372),(916,18740379562070184911118358),(918,3137847),(921,3547447),(922,124826092304153396034289690),(923,4649056922774018572332),(924,14905446623357811671084),(927,136904701296694),(928,16980025501),(929,3252549),(931,3252551),(933,14462706768234515324934),(934,218259904036963),(937,3023177),(938,3481929),(939,33249260505569135985737753),(941,67103315912816914985099409),(942,222108194734179),(943,14610298737421724516418),(944,1878068121400131634),(945,1896082519909613618),(946,1544801748974714930),(947,548888),(948,1049442079418507412),(949,128107198849172),(950,15237582613719651172374),(952,3449175),(954,3514711),(956,37780887443024900887027720),(957,1134987379439861884),(960,7268773853901534412840),(961,1143994578694602878),(963,1540287703248683030),(964,963850593599782998),(969,3514721),(970,2535563674273743309080825556082713),(972,1035908187637710950),(973,1049454174516191380),(974,1008886589873487968),(976,3416421),(977,3449189),(978,3481957),(981,32038674262801896899411984),(983,3449191),(984,3481959),(987,13023973324872827199510),(988,1121523316177797284),(991,126458938482903),(997,3481969),(998,99140034744109927093182485),(1001,1860053722890649650),(1002,127005875339414),(1003,1711436584522055740),(1004,37782510923150869070585881),(1005,1031448572636463213),(1006,13134568224770857803817),(1007,15385039458423552778281),(1008,51177427936563469212387987540404125700),(1009,51177427936563469212387987541813526534),(1011,209464347951152),(1012,136354073264332),(1017,572015983326904356),(1018,887309742174683268),(1026,16913375373),(1027,1116993323170717828),(1029,7674764372902751207569),(1030,38388006954238242833752144),(1031,17181712603),(1037,14056914439506230026281),(1042,140204712960173),(1043,123709488013469),(1045,17114833103),(1047,51177813408810595619684113652467777542),(1048,563005482785480745),(1054,21103644608692609047026881622398394412),(1058,14942159953224739758086),(1059,1540282755446136851),(1061,1040434880297746577),(1064,999917325649092740),(1070,1026941675414061188),(1074,139103523110999),(1076,131406673617100),(1077,15503908999),(1078,14093884498193632993367),(1079,1153061709185532066),(1080,1148555359436914895),(1081,465557787682868470582723969438175038078995),(1082,30528586917451534510006291),(1083,8744783632612264747156),(1085,77380587534779238151594132),(1087,11363649242107861958661),(1088,93095184136492409348857876),(1089,10920936384940078211079),(1090,1657384043010138129),(1091,12550856870),(1092,121509860581509),(1093,1116978473051824149),(1094,14056914439506230026321),(1096,15237433991081509568534),(1097,14899929235),(1098,1540287703248216083),(1100,810733705035423879),(1103,125906229543045),(1109,10537345174),(1113,120407060545676),(1114,1261061223655587857),(1115,12148088979),(1116,7896017197252722999317),(1117,8032705751221024314995692940820509),(1118,936845489248239751),(1119,8117364618637226418316),(1120,990910125454729349),(1121,32946955232168386186657838),(1122,2951794321361308139537),(1123,126035128867287808038314025),(1124,1031445275376517253),(1125,1491011),(1126,756688860038086696),(1131,532352604899627218005160960025),(1132,10367565622014466637846),(1137,14648255077280829849604),(1139,122060556394658),(1141,77380587633867778487451858),(1143,3984857030433857282065),(1144,1035941177349038230),(1145,3984933591627522580497),(1146,9408970012502665863330),(1148,136349240836228),(1150,140202833797282),(1152,69219342092158518741409940),(1157,84122707042439),(1164,9932873797),(1166,138555176222816),(1170,11363649245956354228265),(1175,3579082699059235029000),(1180,125908846616709),(1182,15436669071),(1184,13134644787066249322537),(1188,1540287703718486098),(1189,15237573608719084118071),(1190,2892057),(1191,12282405014),(1192,1720444885033271358),(1193,574474002033395903085571014791),(1194,15385134050510213914643),(1196,28412966809682178847457300),(1197,16980582557),(1198,108313439240333),(1199,123709957972109),(1200,3383639),(1201,2810185),(1202,1481735960290443286),(1203,3383607),(1204,2547993),(1205,18740379584583234373206036),(1206,3416445),(1207,3121505),(1208,37783433354953239219109968),(1209,1148554809680781474),(1210,37783433323428041827393568),(1211,26296165957179615255666708),(1212,421971238626495623837783361260723659489286),(1213,131401304367238),(1214,38388006895683748143300637),(1215,1720444885033345086),(1216,15385147566807593812028),(1217,195729983045699),(1218,12655038443398636167190),(1219,8376949633909195151582347344945156),(1220,1540282755446104086),(1221,16846127252),(1222,125908712800453),(1223,1396149973036736534),(1224,1153061709319864540),(1225,17114521753),(1226,3383679),(1227,3137917),(1228,84122774044758),(1229,3121521),(1230,4612235518062315143248),(1231,11363757328498918924313),(1232,981885336094474395),(1233,4612181469917105127484),(1234,141303955292256),(1235,1148548761762848934),(1236,15939900962858166648840),(1237,141303955308668),(1238,140203706269883),(1239,1589822351347433494),(1240,3137889),(1241,38387896242242555669512224),(1242,17114521750),(1243,17248010364),(1244,6752310028342995435607),(1245,26296424243129542303227924),(1246,1603336998251692068),(1247,3579082731498989207584),(1248,1153060609606779061),(1249,9445881522749269713084),(1250,37783433363963737478234150),(1251,84122639171612),(1252,102266461036706),(1253,8449622215535994978509),(1254,210563859578960),(1255,446468079719978971739744572108268592234500),(1257,140204511576175),(1258,1855536379099480096),(1259,262470492037476332793191841836),(1260,29319919473851127208026134),(1261,103366241001619),(1262,12617949331),(1263,896315842521899142),(1264,14765711508),(1265,16980582625),(1266,100615381368964),(1267,8412706209390170570900),(1268,31133566403653505653219348),(1269,12282044551),(1270,139102315061396),(1271,3416373),(1272,11363757328498919055401),(1273,131407076245671),(1274,3383655),(1275,1585335794820972573),(1276,1720444883154198590),(1277,144295842289559089480941568138818778996745),(1278,9335052421375286984858),(1279,4686036005155095838768),(1280,8818115677718464413744),(1281,4686036005155565453360),(1282,140202833264782),(1283,115465033918152339079282710),(1284,10939973686),(1285,1860016886029533206),(1286,37783433305389451108917273),(1287,15906668685),(1288,1391681012522254396),(1289,37783433282875301464145940),(1290,14020097521897922011165),(1291,228710297731152),(1292,14899929238),(1293,14698602646),(1294,2531625),(1295,1144007224621998206),(1296,17114833058),(1297,628941247698870792181978898568),(1298,9371954913422083276942),(1299,38388006895661207953637405),(1300,51177428023221085351112044226535464966),(1301,14429659272),(1302,2150098843603716468584700197396484),(1303,3449161),(1304,2892105),(1305,3579091732649788833800),(1306,1035946125889290377),(1307,563005482315620381),(1308,1396149423549374502),(1309,9298203974172413624516),(1310,990895284665163909),(1311,3449129),(1312,3023145),(1313,6530877071554545590414),(1314,106695821116695312054034440),(1315,1932097572764778528),(1316,10330933365181262250004),(1317,4612235510914549940301),(1318,1148544363716305046),(1319,1589839394113216572),(1320,37783433305411993916276796),(1321,37783433305410893599178784),(1322,29319919527919614054105110),(1323,1387141674270367780),(1324,11990861078954968186946),(1325,114861087508179586625536036),(1326,3579091727149680435208),(1327,229255355867172),(1328,139102919516317),(1329,1396149973036736550),(1330,1148542164491976882),(1331,1724931989905834064),(1332,1044961022798831685),(1333,3121495),(1334,28412966863738020437475350),(1335,1031448572636569773),(1336,3800421122591674408982),(1337,37782916796576829731733536),(1338,17181311037),(1339,193520556802080),(1340,2150098843603716459575852614696964),(1341,990895282651799686),(1342,1148555905367113890),(1343,3514697),(1344,940937797626638517488289628182),(1345,6288118967999384568070849381720086),(1346,1585320401456857105),(1347,1787965337157812228),(1348,122058341326998),(1350,38388007008278689851621456),(1351,1950141653927010324),(1352,1711436586065436741),(1353,38387896273771049448300582),(1354,103366375415972),(1355,7895909108658213396501),(1356,1026913082406707240),(1357,180326417088520),(1358,1477234008789426201),(1359,20771337592410081520240228793716146205),(1360,3579082725450399875080),(1361,180326417088580),(1362,13209264929289064030255),(1363,114861087508179586625798212),(1364,103915996954786),(1365,15101288656),(1366,3984933619668022067232),(1367,3579082725450534092808),(1368,436899746087698440),(1369,436900845599621152),(1370,7564047874715941011591),(1371,2531609),(1372,846776247694688403),(1373,1040432131384557701),(1374,1139548160517578940),(1375,2695449),(1376,74961518230262492978946199),(1377,67707446875808692857569416),(1378,92368640614409),(1379,29319845686869884097691656),(1380,208924121587772),(1381,9335097462319832473764),(1382,1040455223410835663),(1383,31133049903827740552118294),(1384,1932099771653791756),(1385,10330424401798990340103),(1386,30527332525343723378384916),(1387,436896997912608790),(1388,14093623317),(1389,1044961022799282309),(1390,15237402456538739040278),(1391,1261030437799796758),(1392,10330415389651463372805),(1393,10920927384338228887560),(1394,120958896808083),(1395,11363757328497979400217),(1396,9372022446524028133521),(1397,29319919505397767626555414),(1398,2951794321361308139528),(1399,125908846542981),(1400,10920927384338228887577),(1401,9371909852130196578344),(1402,12282208403),(1403,1878069770868981796),(1404,130307430326404),(1405,136904701567030),(1406,188572754296840),(1407,84122572750871),(1408,8265069183311872639112),(1409,1711436586065633340),(1410,1873519987390619665),(1411,12282208308),(1412,1711436586065633372),(1413,1711436586065240109),(1414,1544788004811014224),(1415,37783433354953239219011613),(1416,4686036004056188305456),(1417,4686022493256701829161),(1418,123709823836368),(1419,15101255863),(1420,138550613057660),(1421,3910993502292410744876),(1422,1661854653530554376),(1423,14430011540),(1424,3137895),(1425,12282380441),(1426,59485103001838242485635442527357485100),(1427,138003474448453),(1428,1337586683192967176),(1429,1333091880732508185),(1430,8707908163813708087502),(1431,1612349146651058246),(1432,15237506057473788264470),(1433,140749636386961),(1434,180324604715016),(1435,122059683651738),(1436,77681158607054433896505480),(1437,1720444884832018526),(1438,2040033),(1439,1121523316177813670),(1440,9408879933364500742215),(1441,170158797070203461017491916287379673071620),(1442,123709756727494),(1443,123709756571796),(1444,14430027926),(1445,9150584977888808198276),(1446,59378191638545),(1447,103915527094429),(1448,17114808545),(1449,33249260460539738727956502),(1450,24181099080591836279111688),(1451,16712007905),(1452,1711437685778587708),(1453,968389382498730134),(1454,1711436584051908637),(1455,5571277036715528888328),(1456,103366241173637),(1457,4686036001307274641446),(1458,21104029996760417319555382555177254953),(1459,69824827482160),(1460,11208433799),(1461,4686036001307274739750),(1462,13154549907),(1463,4058770141607484588068),(1464,138550612819992),(1465,12102523333613012975620),(1466,1031446924644434117),(1467,1071983720074371111),(1468,1040449725517127830),(1469,13134568224771730079753),(1470,10268885125),(1471,1040432131183157383),(1472,64987510873690423223910425),(1473,9408879933364500881543),(1474,986396082614501511),(1475,16711999717),(1476,29319919473867070730641433),(1477,1010196854899879905402200621122),(1478,932334193576419462),(1479,1022608598670675382811293573145),(1480,127005875388591),(1481,1126003273486450845),(1482,1261089810957910024),(1483,8412706204990915911837),(1484,1157562009472581806),(1485,1044962122310688903),(1486,115461875736729),(1487,4612235516961729675312),(1488,623997043992432376839687995556),(1489,124807187701924),(1490,120410617389204),(1491,180324470497288),(1492,1153061709118054575),(1493,4442283510990026319052137879928964),(1494,4686036004055449993264),(1495,14765432979),(1496,1387137825576951828),(1497,2097201),(1498,1153061707238965398),(1499,1143993478645424169),(1500,963849490866249769),(1501,1612349146651090982),(1502,16711123040),(1503,16711950460),(1504,2576128492272046993798201285656620),(1505,10330415388002196004872),(1506,4685936913315822444552),(1507,1612349146651205670),(1508,122058073038998),(1509,140749770711190),(1510,8117414159882394960005),(1511,824258249289384084),(1512,7748791668936527646594458492469327),(1513,684626311486185496),(1514,623997043955529854551355359364),(1515,792725353370058887),(1517,12282404999),(1518,139103322128532),(1519,8412706189046654935188),(1520,139100905914530),(1521,1135011022027219100),(1522,15385147566807594008612),(1523,125909182554260),(1524,3468379743010139848712),(1525,446468079719961639672241948649216935002116),(1526,12282175636),(1527,1720444885033402430),(1528,140754602934395),(1529,12282405017),(1530,1130533264211607716),(1531,12282257558),(1532,119687567306487366479626277),(1533,122060220711091),(1534,208915598762076),(1535,180326417072136),(1536,123709823770769),(1537,2150190453584585897409895756611588),(1538,1153061709319962855),(1539,4686022490508124471328),(1540,102266460979345),(1541,14647012062339038109700),(1542,13208440770560342286377),(1543,1139540462862303411),(1544,1076480171736342663),(1545,4612140935322240778272),(1546,1126003273486475421),(1547,13208332681418425950249),(1548,103372566542565188188127254),(1549,38387195238940656766623769),(1550,3023129),(1551,136351925542928),(1552,11437373169107428777991),(1553,84122572824711),(1554,120960373399685),(1555,38388006895683750760792096),(1556,14429905074),(1557,1396163717401862163),(1558,76473265944715673285705885),(1559,983009018435182900563436314628),(1560,136353871732790),(1561,421971238626555051005072979392653101989910),(1562,8818548029330207408160),(1563,122059146510471),(1564,9445881522749135503548),(1565,1459221261091119108),(1566,122055858200711),(1567,120960373399709),(1568,139102315258013),(1569,1040453574143000708),(1570,1711436584052031547),(1571,1711436584052023325),(1572,2150158270771006118239077379776518),(1573,136354408882380),(1574,1387177408666705956),(1575,196821105041475),(1576,1612358492500041798),(1577,1265571975679049776),(1578,14094708658021262041135),(1579,4683695560107697560845517570789834544717832218),(1580,1144034165945630846),(1581,17114833118),(1582,6494033123002691993736),(1583,1157562008867946598),(1584,7933045760945920671769),(1585,767611684168060962188527058950),(1586,3579091711206292111377),(1587,136353871487108),(1588,2576175537922622588514282166984740),(1589,1878069771338743868),(1590,195720251220004),(1591,140749636477073),(1592,1396146124343336982),(1593,1148541614467727495),(1594,140204444541097),(1595,103915996545052),(1596,1035946124077375622),(1597,63476640706446059509822717908278763528),(1598,10330568524684251570196),(1599,4612140935320093065245),(1600,1720444885033271343),(1601,1603336998922854436),(1602,1148541614937571536),(1603,120960709066900),(1604,120960708026389),(1605,1477224662940590105),(1606,14020088513049668231213),(1607,114861087508179586625601596),(1608,1477234009930588168),(1609,10330568516987066195975),(1610,1333088032240377873),(1612,1135006621899997308),(1613,14508622630532926236950536),(1614,14508622630536774728974344),(1615,990910128676315293),(1616,140203706269819),(1617,1720444884026376251),(1618,9298167939327006572692),(1619,995374690807808016),(1620,136354543149262),(1621,981902380337037398),(1622,3579091739247529984008),(1623,3579091732649654616072),(1624,140203706310878),(1626,544758600627463339920993755144),(1627,1117010918779699332),(1628,2951785314162053398536),(1629,940942028867007173638538887204),(1630,15385147562958698979373),(1631,122058341326990),(1632,139104865722574),(1633,17181409329),(1634,8523242539399945330833),(1635,136354073264205),(1636,981897982155833478),(1637,1711436584253612092),(1638,125358419640452),(1639,1711437685778587740),(1640,1026940575633998021),(1641,1026940575902449812),(1642,3800421130838347137049),(1643,122408425186410819356295234),(1644,119688342092277903713206338),(1645,14765236371),(1646,4605248179172709738345306038479912446600773657),(1647,14508622639543973983731720),(1648,1657393389127729200),(1649,968374537145335943),(1650,1481698022776799240),(1651,306258520033099793),(1652,29319919473846178935898120),(1653,1040449725516660871),(1654,127008023134343),(1655,9408970012505484394658),(1656,99516809453716),(1657,14899372174),(1658,4686022490505775341609),(1659,4237626170582651432904893260144566382616428548),(1660,9297807599672186118169),(1661,38387896273767753061204000),(1662,1139528916379541661),(1663,1720444885033402462),(1664,8117490733720443977873),(1665,936845491261546636),(1666,140754603188397),(1667,792713258406576263),(1668,1012719580152844817852717539348),(1669,1416263395848480098731970693015137576550760489),(1670,2072825),(1671,209463475404832),(1672,136903559970902),(1673,936845489248256133),(1675,1121527164670107874),(1676,131407076188294),(1677,68009825913684786888851607),(1678,37783433354953239218618397),(1679,37783433354953239218593817),(1680,1585320401456799761),(1681,12282282007),(1682,17114603643),(1683,4686036004056188289104),(1684,17114800353),(1685,10268885139),(1686,12617949337),(1687,99516071092357),(1688,1010273924621897149609019056194),(1689,540419908405385789073630399235132445892629),(1690,2089209),(1691,1540298698834763798),(1692,29319919527921814218211350),(1693,1603411766250586180),(1694,17114833134),(1695,1116971878934913053),(1696,1153045214430601361),(1697,120960037585029),(1698,1035946125889290374),(1699,756688859971067944),(1700,10268770439),(1701,10268844167),(1702,196819494387791),(1703,4058720595962860273696),(1704,1026942775260889220),(1705,10268868743),(1706,3579091736498683510792),(1707,309514329740872988338164072470),(1708,140204377366732),(1709,8412530547011919970436),(1710,9335178527112722612397),(1711,9335178522162772713645),(1712,9408879905874562564238),(1713,17114603739),(1714,707149264204210309),(1715,8412152194057900466201),(1717,824251100920053800),(1718,1540287703718486038),(1719,4612240021110173220910),(1720,12987070831176628543513),(1721,140748361277585),(1722,17114833053),(1723,202322018680940),(1724,136905171460325),(1725,140754200355045),(1727,56826646987983072070380302455355416580),(1728,17181810861),(1729,33249260510085932839911446),(1730,38387896273771052065546287),(1731,4686022493257306194000),(1732,2251609936497299083896645445173292),(1733,14765711556),(1734,1153061707238883485),(1735,103366576586897),(1736,140204511797470),(1737,7464194160325460987491691713216556),(1738,180324470562833),(1739,226504764604424),(1740,1153061707440210077),(1741,118211594215559),(1742,1603340847884836900),(1743,8228238735114278961292),(1744,4612122917624860639254),(1745,563003284903133216),(1746,1585335794820947993),(1747,14765670533),(1748,1657393387718156329),(1749,1071984270166999175),(1750,84628017354219986402648089),(1751,1261090910469521416),(1752,519972560624343499849060016147181626384428),(1753,936828446616625201),(1754,1153061708313141455),(1756,6936705441176021508236),(1757,1540282755445891091),(1758,140749166624925),(1759,140754603065569),(1760,1139548160517439645),(1761,4612140935322240581664),(1762,2924853),(1763,118211594543254),(1764,1855516035382657044),(1765,36875853429412795251048468),(1766,103915527094324),(1767,122059146576007),(1768,14094540948),(1769,9371914347487110922366),(1770,140752589668509),(1771,1724939137335443526),(1772,38387453493361538668937248),(1773,38388006945224995124125744),(1774,140204444549345),(1775,14899929286),(1776,122060220809351),(1777,122060220784775),(1778,14899929223),(1779,76775349875234927529214087),(1780,1040453574143393927),(1783,4058770140507771895876),(1784,1130540411641463015),(1785,262474118076966323544475885574),(1788,1387141674270367764),(1791,138003609215111),(1792,195719848419405),(1793,123709152272532),(1794,990891434361176212),(1796,7785255666367436234886),(1798,1148538315932745878),(1799,140754602827983),(1800,65894242622850078675615876),(1801,140754468610253),(1802,138554371571901),(1804,16711999657),(1807,463924094242054211),(1808,126458737123534),(1809,487301963791058876397327453678848872620036),(1811,114853413662641073013882917),(1812,118209782161543),(1813,2535563670948496279326199803977774),(1815,68916667739741308687400985),(1817,8301958157414907936913),(1818,139654017433777),(1819,34714098371530974360876913147404806476809793323014),(1820,2576128490155799620174094440783916),(1824,15237433991081979469849),(1825,46246946893726796719923236),(1826,16980582581),(1827,14020088513049064284205),(1828,484580037223544979833145699940831188074540),(1829,15385147558008279416877),(1830,16040902799),(1832,16980385980),(1833,12987985061900783452168),(1834,93702598165064096694992915),(1836,13503584176538181550119),(1838,2068969201561778894193766430818310),(1839,1540353673946349590),(1840,10330613552982870097937),(1841,116010624778388),(1842,140754200338601),(1843,591805464999363113123472277638),(1844,138003474841748),(1845,1585320401456832529),(1846,163284859355184),(1847,140754602025055),(1848,4686022490505305563183),(1849,16711983273),(1850,75264155684703894810968198),(1851,180333127737361),(1853,1148555359436914863),(1854,140752589652175),(1855,11363649245956488470569),(1856,202315508604967),(1857,15385071001762416369684),(1858,7220787912409933663549492291813412),(1859,419245490366227133614272204014627229769734),(1860,2576128491667288936085707345477676),(1861,8302016714654820188293),(1862,8486204919017993150497),(1863,124809335308436),(1864,1153061709319962812),(1865,9150409317159422599300),(1866,252559716987521837668862312452),(1867,12282380327),(1868,1612345298024448007),(1869,8412679160296561352741),(1870,14093884489945752133694),(1871,202317522280496),(1872,1008926177124515936),(1873,262470492037476332790507159556),(1874,1477234009930588228),(1875,11363649242107862130708),(1876,574473093641755076055350427813),(1877,1067474069576982676),(1878,262472305979671133941301526556),(1879,119687567288493311217205314),(1880,130307229204685),(1882,11437373172956055117849),(1884,10920927384338698674184),(1885,10268860552),(1886,11437445230550093045801),(1887,1477224662806372377),(1888,37782953658532082238308398),(1890,140204511797486),(1893,10268770437),(1894,38387195256937462955900969),(1895,86321931665544),(1896,1477237308465479748),(1897,1391638675888308232),(1898,30527590802285351592599560),(1899,15237433991081509568537),(1900,1711436585126060123),(1901,12101424437709265641493),(1903,1062977070778040357),(1906,1747451636101980164),(1908,126045163959114853190877234),(1909,815235105437220888),(1910,1062975421308903557),(1911,9445881522749135691999),(1912,139103322169540),(1913,14765711493),(1914,139103322169477),(1915,1603336999258267693),(1916,3800466180030907809814),(1918,1333091880732491801),(1919,311994441502579288907440308268),(1920,126457663250599),(1921,33551491928950896100589612),(1922,572013784035156000),(1925,15089828501747556081668),(1928,1711436585125765173),(1929,517249969098023311461261407400700556984364),(1930,16624574865262901811396628),(1931,1720444885033345118),(1932,202317522141229),(1933,18135916674775919785852948),(1934,14647106646730057334788),(1935,17614340000011127101951973209923690502),(1936,114861530230045052840542285),(1937,140203706294494),(1938,262474118076930293647676858374),(1939,8117454704923425013893),(1940,1612356293946564646),(1942,15237474527328594223145),(1943,1657368647565705263),(1944,14647106643980540108804),(1945,193520556818524),(1946,8191322758105713942663),(1948,180326148710470),(1949,732949363068065805943653335046),(1950,1333088032106160145),(1953,126458266828934),(1956,7305658334849832984711),(1957,227056332455986),(1958,8781695141208057848015),(1960,1720444882952626235),(1961,111232096363470263503101960),(1962,17114792161),(1963,232759023736076107084845989908),(1964,12618397156832027656231),(1965,1783483730447704105),(1966,1711436585126035507),(1967,1148555358832812182),(1968,18135842811238431282331656),(1969,11363433064927097757716),(1970,1477228511097069575),(1971,13208364209364596613161),(1972,14161469606),(1973,124826092322162295106363431),(1974,911234490275600572310266429481),(1975,1134991228871409788),(1976,1540145),(1977,84628386433217748785111057),(1978,12282282119),(1979,9335178526560819060884),(1980,1035947774888738918),(1983,56825859963046335301714052),(1984,981897982156013608),(1986,1657385141381210181),(1988,1540278906819895303),(1989,9408965503957450809497),(1990,1603350193599184932),(1991,12282380311),(1993,226515435225168),(1994,76472675441733133644497041),(1995,1031427681043259561),(1997,136349105725449),(1998,1896106160080855138),(1999,1657381293090275375),(2000,10847144917140509089798),(2001,1022608294668062850242652594198),(2003,139103321792674),(2004,1720444884831682607),(2005,11363685274753373192237),(2006,8191138089631076294806),(2007,14094969866804146307119),(2009,17181941917),(2011,136351724003460),(2012,9371990951566763212966),(2013,4058720597062371901472),(2014,1477234005500821509),(2018,140754200354985),(2020,7464236252402416874747738850803758),(2021,136349710737540),(2022,1117016417277452433),(2023,990895282651799685),(2024,84628386433217747979804692),(2025,136354543165644),(2027,69824827482120),(2028,250093206342352544623625445398),(2031,8412404431376664789092),(2033,4612140935872332218436),(2034,1657385143259996197),(2035,1612345298024587311),(2036,1013431426018943123),(2037,9150657044827889516646),(2038,2951794321361308123144),(2039,1544778657351016455),(2041,63477573957288180182837350397078986774),(2042,1612358492500041815),(2043,9408915964910768808070),(2044,1143998428126150782),(2045,419274401176599498545831742355587631128601),(2046,1603372184301789285),(2047,1396207697397170198),(2048,1135007721545826428),(2049,4649056922774018555943),(2050,421971072473048145111643598972307040837654),(2051,3800466180031243804754),(2053,1585320401322582033),(2054,140754602959067),(2055,1040455772629491847),(2058,38085775481295445602770983),(2060,180877045629008),(2061,126457864577158),(2062,140201625510042),(2063,13134969048988199067689),(2064,124828343131208804029096006),(2066,37480611392548597034950684),(2067,1540282755446333462),(2068,4685968450060703891535),(2069,4058770138308480204832),(2071,3210102794234831904775),(2072,117661570228367),(2074,180324470693905),(2075,140204712886429),(2076,1477234008789426193),(2078,3579091711206292094993),(2080,6003855716798971411809181540352006),(2082,140754468225169),(2083,51177427936563469212387985891740778502),(2085,1261023840260243473),(2086,1391626030229389320),(2088,2576140874392338483305826174320684),(2090,1148557008704086178),(2091,89467447451495471652306952),(2092,1860056472005361702),(2093,140749770711193),(2094,463918594066292761),(2095,122059683446929),(2099,12282175624),(2100,6641530511650326749316),(2101,9445872501804106162344),(2102,62871669742819887648219278),(2104,140753395024076),(2105,12282282137),(2109,9150274191577006022788),(2110,138000991568022),(2111,11363433067675876753413),(2112,140752723566767),(2113,3578974621465345032200),(2114,1148554809681158351),(2116,123708950888593),(2117,3023159),(2118,66498188942740944655122576),(2120,15235211414),(2124,932341889956454536),(2126,1477236209624621061),(2130,10330415394599735599109),(2133,1139536614974398628),(2134,202315508588581),(2135,14905446626656480772125),(2139,125358352932996),(2140,1387141674538803220),(2142,1022608598670229528097451335705),(2143,1144037465017344135),(2145,1400689311288639550),(2146,12102523333613684621382),(2147,15089733919008555704326),(2148,13208364209366274596947),(2150,1044961022799651021),(2151,8560320698775747829966),(2153,120960373203097),(2155,1143996227424518168),(2156,127005875388551),(2158,124825649622825273462874167),(2161,12617851025),(2162,8781695141208057888974),(2163,21157382547478814623145992),(2164,1033125767164584837124)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743045 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a7417580532081 0x1c0c3aa830b00da 0x58436a86d913de 0x22e2036c08103ce) (w 0x1a6403680eb044e 0x48c03288e1121e 0x39439f800d0b06 0xc0457d81530002)) (q (w 0x1a641134065970e 0x1b6075890f1172 0x415c2888a470e09 0x1f542c88379128e) (w 0x55403680c310c2 0x2040a9830101ea 0x1c0c571406d823e 0xcd475382130e46))) (q (q (w 0x47c0408f8f05ce 0x79c39f806500da 0x2bec00080e508ca 0x18a45914001970e) (w 0x22400d4065892a 0x5a40b78d530266 0x183a061c10d00db 0x214c3e380c31772)) (q (w 0x1714418835f118e 0x3964198d0d121e 0x135438785e92051 0x2c4c4b8871109b6) (w 0x218a091c4650c72 0x4ce5918d35074e 0x4cc42186930729 0x14443f981228267)))) (q (q (q (w 0xd741ab835f0266 0x1d9c2e2883106a6 0x8ec00d413383ce 0xbec5be8335044f) (w 0x4cc42083a78272 0x39623280e510ca 0x3f3c0d7829905c9 0x45c0068b4f0722)) (q (w 0x2bec00080e48267 0x3965c38e190e7e 0x20da2c8c1c512f9 0x2e1c00080e5074e) (w 0x219445040018e7e 0x336c3c0849881cb 0x134c26f8849021a 0x2bcc458863912e2))) (q (q (w 0xe9e23285c51a6a 0x13544b0843d1afd 0x25c43f284db0e03 0x2bcc458863916b2) (w 0x2274454800d12e6 0x20a445084650b8a 0x35ac26981328f03 0x18e4425827d12e2)) (q (w 0x202457988b11b1e 0x20a400681c712e6 0x25c44ba87008267 0x22c42a486390f16) (w 0x171444e88a915e6 0x4cc69a88a108ca 0x1e041a9835f1092 0x11941d388290502))))) (q (q (q (q (w 0x39445785c50e7e 0x2e1c00088a515f6 0x8ec7ba40019c32 0x4ce084801b01cb) (w 0xbcc0068abb1ab6 0x38645c380010496 0x25b452d40018e7e 0x4ca1d3c5c50f42)) (q (w 0xbcc5c88bcf1576 0x134c1f14133801a 0xb4c2348091173e 0x4346a9881302de) (w 0x18e445188550186 0x30e3188693123e 0x186418680eb00c9 0x1e8c7c6856b075a))) (q (q (w 0x2d643f887eb0d76 0x1a4c48f80c306be 0x240c432891d0b8a 0x228c0f3816b0c62) (w 0x1cfc48981330496 0x459e8b871c32 0x1bfc7b88efc80cb 0xd4c2e281e7118e)) (q (w 0x228c03288351062 0x386439f81330496 0x2cf45c380011226 0x369a000c001177a) (w 0x1a747e240659112 0x4ce17b8ab88187 0xad20b5ce630925 0x1f0c7b642b58a16)))) (q (q (q (w 0x1f1c1288ea50e26 0xd741ab87a90ea2 0x17144188f8d118e 0x1c06174846503ce) (w 0x251c3808b871255 0x343449f80010b06 0x2f7a380cb3d123e 0x232c3ca88630232)) (q (w 0x24ac122893f0642 0x1cfc86b816a8e7f 0x92c6868b87128e 0x247c01080010e02) (w 0x9920b5c3ad167a 0x22c2380c22d05ae 0x5ae0b5873f9c32 0x3e323c0c6051d7d))) (q (q (w 0x1f0e0f38ea71b8a 0xefc4318b891085 0x1e0c2588cdb0206 0x38644588ced0422) (w 0x18c434e891f08ca 0x27844738da70a12 0x225c0b5891108fe 0x84617487c282d7)) (q (w 0x1f0e1e885371bbd 0x17143d0896d154d 0x207e2838ac28fe7 0x212e34e869919e2) (w 0xb2c5db85f3103d 0x171423287c70c1e 0x26dc458891f0fe6 0xec70c86990d3a)))))) (q (q (q (q (q (w 0xeb44958ccd006a 0x108c247848909a6 0x5ae3188b8702d6 0x108e2e2835f1975) (w 0x92c244c11919e1 0x374c6758782891f 0x207e23f81030222 0x251c3cb86bb133d)) (q (w 0x31640e184ff0a8e 0x92c6e3886305d2 0x1e0c00580df020e 0x13142a6891f10d6) (w 0x225c0008d510a12 0x11fc31880210f72 0x207c4218d8b09a6 0x1c7a06fc16b163e))) (q (q (w 0x70c4a3854706be 0x153462c891f09fe 0x371c50c8509098a 0x1cfa2a3c4d308fe) (w 0x1ee449582e91fb2 0x42a3811f0042 0x46c125811710c6 0x3ac40f884301be)) (q (w 0x18c40b58d8b163e 0x139c2798c5881bf 0x362c06f891f159a 0x16c206fc16b08fe) (w 0xd5c4bb872b01de 0x79c14088c706ba 0x122412582e91062 0x22c42e2879510c6)))) (q (q (q (w 0x232c09489b71c32 0x1ee4495893f0642 0x4318802102d6 0x37c4888b3d123e) (w 0x354c704816e8913 0x183c0868bb7092a 0x231c1af87c710c6 0x171445888971062)) (q (w 0x398c5ce4547928e 0x11942a3824b0dd2 0x386443288430042 0x24ac59e891f0912) (w 0x2444010816b0f72 0x21cc5f540df81be 0xebc4b389610eaa 0x58c65c86d30db2))) (q (q (w 0xc844658ad71b42 0x37c4344416b8252 0x151430385090bc2 0x273a244c78d0f8e) (w 0x5dc35984cd19ca 0x143c75783f50dca 0x2c3425341778386 0xc141d7861302ee)) (q (w 0x3c4413d8b090cba 0x12244b68be50fe6 0x232c23285c50502 0x417481290642) (w 0x345c5c78f9282ef 0x182c3e244898002 0x409c6bf45478f8e 0x174c78887aa8a9b))))) (q (q (q (q (w 0x15343b787a112da 0x151c30786070562 0x318a2d8c5c50502 0x27ec37c815f12d2) (w 0xba419088cb0e1e 0x182e037812915ae 0x3ad419590150611 0xba409487310e4a)) (q (w 0x3c4448d428d67 0x1c7e1e38aec8dd3 0x5a239fcc7501bd 0xf1c2554447888e) (w 0x18ec52847b9825a 0x14e4621481f89aa 0x225e5858f1290e7 0x26543e982870349))) (q (q (w 0x345c2ad88970fca 0x20342f085eb0bd2 0x11944b884d509b6 0x417483211196) (w 0x6962e285110c72 0x3ae2143c6a50e95 0x4340b780691ee2 0xd7c46388550dfe)) (q (w 0x1714451883106a6 0x44c697816e8e97 0x1d2c125889b826a 0x167c59e88351226) (w 0x1d2e5de8e190c66 0x232c19482f10659 0x17d46da42f18642 0x22e677b8e48913b)))) (q (q (q (w 0x1aec1288c211451 0xba419088cb0e66 0xd745a1425183ce 0xc1c474c3211196) (w 0x25a6081801a92af 0x33b44b9cb7d02d2 0x390a4e8c47f0276 0x2a1c0c8811f1eb6)) (q (w 0x9fc2a48073073e 0x1ffc84e87b9108e 0x1d643bb87970f52 0x26dc232851104a2) (w 0x24a4318824b03ce 0x22bc58c893b10c2 0x232c6868b87121e 0x1d2c70c80010642))) (q (q (w 0x26bc201425193a2 0xf8c1e784d308f2 0x5bc2888f6f135f 0x22ac08689b7023e) (w 0x944686890f0c62 0x48a128c9d10e96 0x722091c5c50a22 0x183c2a48e3905a2)) (q (w 0x26543e5879312a2 0x225c3f287ed0fde 0x1bac2f585110c72 0x20342da85e90e12) (w 0x1262168c3211196 0x92c4e38135007e 0x137c26a84db05a2 0x4288897109a6))))))) (q (q (q (q (q (q (w 0x34d406f86391c32 0x9442e2874b08ca 0x5bc0448810807f 0x43430782d31332) (w 0x231c42987c71156 0xba474d8831144e 0xfc450889b0496 0x274470c80010b8a)) (q (w 0x119469a80df170e 0x26ba01fc2510e96 0x354c0b48fdf023e 0x205209ac51102de) (w 0x215c00d85911a96 0x4d4088810d0206 0x241444d85110496 0x2e1c4e88e19007e))) (q (q (w 0x9443a58d3501be 0x4643b48318807f 0xb44125813586ea 0x137c26a84db1046) (w 0x171431c851112e2 0x34d4420883701be 0x46868b870c66 0x1d2c232803f0e96)) (q (w 0x13a41fd85da84a3 0x13a64378d9085a3 0x134c26f8eeb0925 0x212a2c8c83308fe) (w 0x1dac6e880350076 0x193400d8b1f13c2 0x2eb41658bd319da 0x18cc3188d3501be)))) (q (q (q (w 0x1594232800b0b22 0x3864414847f0b8a 0xfc12888330e96 0x1e8c80f8b1e8b23) (w 0x333c2b387eb01d6 0x159e0f385c50c72 0x29ea326c693072d 0x37c2b384d319da)) (q (w 0x183c1658bd30c9a 0xd7c46388230f8e 0x1644125883106a6 0x94441985c508fe) (w 0xfc414874b08ca 0x343442042519c32 0x1a648354567807e 0x94612885668b23))) (q (q (w 0x20da2b3c27517a9 0xfe01f8251170e 0xe9a128c4811749 0x25b42e289811c4e) (w 0x68e0d1801a874f 0x41908e671a2d 0x352c08784468c9b 0x44e089824a821f)) (q (w 0x3842384c42910e5 0x15c4731400f801e 0x6c2b8cc250236 0x1194587474b975e) (w 0x151a3b4ca991092 0x78c19390830766 0x215c2e28123059e 0x11944ec81c310b6))))) (q (q (q (q (w 0xa3c1c380810a22 0x4a4091c5110ed2 0x3f406f86391c5e 0xc8446585911a6a) (w 0x167c70c803f0002 0x33343148d5a8b23 0xd641b08db08ed3 0x195458184d909c2)) (q (w 0x1b54369896d132a 0x37c7eb863902c2 0x4a448e85c51a6a 0x244c42a808110ca) (w 0x164448b88a31206 0xfc00083211196 0x242cf876901d6 0x1da408c8e190e96))) (q (q (w 0x1d2c0048e1910d6 0x12342bb45918b3e 0x1644319448d8c52 0x164636a8c7c8aef) (w 0x15de1258b3d0aed 0x34c0668299014d 0x1d2e00a8cc8814f 0x6e23b4ce2f1205)) (q (w 0x14f4004834902a2 0x11fc2458d5b0632 0x54c19086290902 0x232c09143498a0e) (w 0xfc09486390642 0x202c55441238002 0x204c6e8879b08e2 0x1b7463e904b01d6)))) (q (q (q (w 0x244c42a8ccf0fe2 0x409481231146 0x343470c80fd007e 0x34d406f800d170e) (w 0x204a091c633026a 0x2fec59c83bf07ca 0x11c426283ad006a 0x3294263879b0636)) (q (w 0x1e7408d803d1ba2 0x48c3b4800d19da 0x141c318800b0692 0x2040008633026a) (w 0x1fac517803f1146 0x343470c80fd199e 0x2e1c59e891309a6 0x343a01ecd3501be))) (q (q (w 0x22944248ccf0386 0xd24091803d0126 0x37c00581350a0e 0x34d407e8b870c66) (w 0x386401f80011a1a 0x377a01ecb3d09a6 0xf42bb40938a12 0x13ac3a5403d8496)) (q (w 0x1d2a07ec4fb1fd2 0x1e9430e41238032 0x17a46ec41358ad2 0xf9666c875f0693) (w 0xa761e885ab0539 0x165a245c46911dd 0x1faa263c599069a 0x78c77e44eb9f3a)))))) (q (q (q (q (q (w 0x2e4c4e441e3859e 0x290419344fb8722 0x18ec4b841e383c6 0x3242193c50b09aa) (w 0x14f628783c112ca 0x92a112c1250449 0x5400741198232 0x142c26b8d38801f)) (q (w 0x16ae2f48ec08aef 0x76c14185f701bd 0x1d2e2f080010672 0x1dc5708ab710fd) (w 0x11642f88dd88ed3 0x116666c875f0e1a 0x17022f8c0f70ed1 0xcaa3b4c1250432))) (q (q (w 0x27bc4b38ea702aa 0xba457186ff0dfa 0xebc3af476b8102 0x15cc84e8ebf150e) (w 0x1c8c4ca875513f2 0x5541928ea70e3a 0xba419088cb0242 0x3a9a0aac76b08ca)) (q (w 0x13fc0914573a09a 0x2e0445244ff89da 0x1a4c6bd484b88ca 0x1c9e3938cce90cb) (w 0x21ae07b80750ae5 0x10363ee840d0c1d 0x1ccc35d89570655 0x5e4506486f85d2)))) (q (q (q (w 0x49400f80070dc2 0x57c0cb81950242 0x1c9436d86b902ca 0x232c4cf835f09be) (w 0x3d400082e90642 0x1e01f81c3007a 0x139c279898d19a1 0x377c50c88e71a36)) (q (w 0x149c23f8acd001a 0x5e62f48e38803f 0x2c2c0cbc5cb09b2 0x195c32c86790cea) (w 0x142429680df0c72 0x24244ca83211196 0x1c7435d87f1003e 0xfc00082e9133e))) (q (q (w 0x35ea273c03d06be 0x2d6448286798d3a 0x267c35d87f1003e 0xd7c01f800105d2) (w 0x134c2a946b9807a 0x167c74d89050846 0x37c6ee86910b46 0x1e9400f84e70d72)) (q (w 0x267c35d87f10e46 0xfc000803d05d2 0xeb42698d8a8847 0xd7c2e2865d191e) (w 0x1aec3f887230f4a 0xba4686891d133e 0x139e01f8001007a 0x343427387091225))))) (q (q (q (q (w 0x14c4596455390fa 0x167c21485c31886 0x139c48986570ac2 0x21f435d87f106be) (w 0x154c06f87c30c72 0xba4686891d133e 0x240c01f803d0002 0x108e686891d0846)) (q (w 0x108c6868007121d 0x38645c088ae89cf 0x11fc01f81c308ca 0x108c2738d0d000e) (w 0x11fc3e18064800f 0x41c676877a80cb 0x19423f8d0d199a 0x17fc70c85668847))) (q (q (w 0x167c6bc826110ca 0x11fc03284230ac2 0x2184686803d0602 0x140400c44239a1a) (w 0x318a00cc0e119b6 0x15ca070c6dd0d4e 0x1d4454e44e78102 0x11dc42483bf1d06)) (q (w 0x3ac676801b020e 0x11fc01e803f199a 0x3bfa23bc4230b8a 0x2a742a28607086a) (w 0x1d443c687c70812 0x78c5f283570dfe 0x235c23281e71062 0x194269885b1092)))) (q (q (q (w 0x160c2e284771b4e 0x108c23f803f007a 0x205467681a28847 0x212c42b81c700ca) (w 0x386423f803f0846 0xa742b38b988347 0x167c6bc8d7b0852 0xc0400083210ac2)) (q (w 0x68c70c8d0d007a 0x55407784e68347 0x1c020aac21911d2 0x9d411682d71d52) (w 0x68e00381a2853b 0x254c13080190f39 0x215423f80651c32 0x15842cf867910fa))) (q (q (w 0x1e7200cc0010642 0x194666810719da 0x7c00c885508fe 0x2c1200cc0070346) (w 0x350407588111d06 0x42dc5c280150932 0x336c18081530f12 0x1ba200ac90509ee)) (q (w 0x546d381170902 0x228474d89050b8a 0x38646bd85591cfa 0x243c01f803d09ee) (w 0x1c00c88531a1a 0x176c65540158d3a 0x31d473385dd0012 0x419090850d26)))))))) (q (q (q (q (q (q (q (w 0x167c2b0803d0602 0x2cfa032c0191af2 0x259c1958213217e 0x22847338adf0da6) (w 0xfc01e82e90642 0x546bc859f0ac2 0x68e00080650032 0x47c130c44f0379)) (q (w 0x3864733805d0346 0x158400c8d790b3e 0x8e42ff80010642 0x167c70c8e6700ca) (w 0xc842b080191af2 0x158403284c70002 0x68e00c80150b3e 0x379c5ea81a715d1))) (q (q (w 0x399c00480ab069a 0x71c40880651c32 0xc0401f80010642 0x214c43c8d0d007a) (w 0x35e42cf8561000e 0x68c00c80151206 0x1dac70c88a080cb 0x1944828001007a)) (q (w 0x20c20d1c019007e 0x68c70c88a102aa 0x1714140890905d2 0x1944828d0d121e) (w 0x54481803d0002 0x55606f8019007e 0x136c388838908b1 0xd5c3568a8709aa)))) (q (q (q (w 0x78c3b48dc301de 0x228474d8ad51062 0x242417483211196 0x24142e2828108ca) (w 0x135426d84588347 0xc143888dc30712 0xc84465835d06ae 0x1f942f48290869b)) (q (w 0x195c26a875f19b2 0x2a1c1a68c131b46 0xc8446580ef0d5a 0xa4631c85c50502) (w 0xd3632b87211bf1 0xe242f589cd1f51 0x3c946058f148847 0xd341ae83570e1a))) (q (q (w 0xba419088cb0522 0x171431c84230502 0x14c505429188ca 0x1bc0b18aed0da6) (w 0x9141488125824a 0x160c06f81550346 0x243c000803d05d2 0x119401f89091a1a)) (q (w 0x19448280151206 0x31d445041558032 0x55401e85c10347 0x6401f8065120a) (w 0x183c15887108523 0x1f2c1118f110c0e 0x1cac39789ef12da 0x88c39b44298b8a))))) (q (q (q (q (w 0x55c35d896d1bf2 0x152451987970f1a 0xaec2ea843b086e 0x232c60587bd08ca) (w 0x55e2e282810642 0x1c4463a84091141 0x1aec4b682231e22 0x181c3e887c70e0e)) (q (w 0x1ab42148a6302ae 0x232c2c182910242 0x171414089090642 0x343448781550cde) (w 0x11940328905024a 0xba400c80151206 0x55e000803f007a 0x55400082150345))) (q (q (w 0x3c920d1c01902ae 0x3c440d1870d185e 0x1b7435d896d0446 0x232c2c187d10f8e) (w 0x171414089090642 0x24140928d0d121e 0x54481846500ca 0xfc01e82e90032)) (q (w 0x3d6a0d1c1570002 0x232c56a81e31a66 0x2ec2148c2e90642 0xa447928e9501de) (w 0xba409283211196 0x39fc1078df88577 0xc8446582bb06ae 0x83e17481250b8a)))) (q (q (q (w 0x3c442e982911e49 0x1c8c35d87a50fe2 0xba409285c5041e 0x152421d8efe841f) (w 0x25b43c98f110ba6 0x83c39587310f42 0x68c303860f1d02 0x1194484858302ae)) (q (w 0x343448785c50502 0xf40008065120a 0x6401f80151206 0x35ca032c1550cde) (w 0x1940e388110d26 0x240c003885310f2 0x55400c803f002a 0x562668162800f))) (q (q (w 0xba42f8860b02d5 0x1cfa00cc1291b42 0x1c2da88a9101a 0x29dc3f9878c80cb) (w 0x620aac4db075e 0xf4000858300ca 0x55423285c5000e 0x12747a54019807e)) (q (w 0x2bb41ab86d314f2 0x170456f89d910ea 0x64040883103c6 0x4a419088cb08ca) (w 0xba400385f10b8a 0x6601f803d0002 0xd5c53c8a5f0da9 0x170443a816306ba)))))) (q (q (q (q (q (w 0x232c04081e71062 0xba42f881290642 0xd4c34e839482ab 0xcac2ca8e9482af) (w 0x1fc407787330dba 0x245c0ab8ac9069a 0x232c2c185b904e2 0x4a468682e90642)) (q (w 0xfc003803d0002 0x10a41f0898082d7 0x1ab437a8c630e56 0x58c0af806f0d16) (w 0x17c42e283211196 0x18ec66e41a385d2 0x88c58183af0c26 0x1b4c4f7896d1302))) (q (q (w 0x171419088cb0daa 0x57c07781a2841f 0x68e0aa8129041e 0x259c19582b31e49) (w 0x3bc4b5815f0da6 0x225a002c2e9000a 0x4942028e0108b6 0x3b6474a83c71f12)) (q (w 0x3ad4195839f0566 0x1e844b6896712c2 0xc8446586d50da6 0xba42f885c50252) (w 0x1e845bd412582aa 0x1bd4631872b0852 0x1bc182868b0d5a 0x14092816302be)))) (q (q (q (w 0x5ac0d1835d06ae 0x160c2f8801902aa 0x4a417483211196 0xf4000803f000e) (w 0x112c16840198b8a 0xbfc13a8b3f1f72 0x34340048bd504f2 0x399c008803d0602)) (q (w 0x1584003849b0b3e 0x2752008c0010642 0x168c39f90bd0a22 0x496003803f0002) (w 0x57c53b84db13f5 0x1cc436d879302c6 0x35e400882130656 0x368409288a51152))) (q (q (w 0xba419088cb08ca 0x640008129007a 0x228a092c03f000e 0x68e45281558cf2) (w 0x37e43a5835d0d91 0x1b5436989ef132a 0x99c37a868b02be 0x165c0228b9b18c6)) (q (w 0xcac10982b31cea 0xc8446585831d6a 0x4a424d803d05d2 0x168c000803f000e) (w 0x438c409420f8ac2 0x2e82133c0c306a6 0x7d452b828503be 0x1f403780ef04ce))))) (q (q (q (q (w 0x27bc36d816302be 0x232c107872b0e62 0x4a468682e90642 0xfc003800d0002) (w 0x6409281a30b46 0xd320fac561007a 0x245c0b5815701ee 0xf400085b30b72)) (q (w 0x30c4894157807e 0x4940d1815703ea 0x12fc35541258032 0x7940e688e308fa) (w 0x1c4469986e312ee 0x258419088cb0e1a 0x4a44b3832b042a 0x19e448b415785d2))) (q (q (w 0x68e491809702d7 0x1d7433185bf09c5 0x2a1c35686af0efe 0x79432c85cb01de) (w 0x313431e8f111e36 0x30840d1815706ae 0x1f2c3cb899f13e2 0x1b744f7896d12ce)) (q (w 0x58c36a86d30db2 0x160c00c81250102 0x4a417483211196 0xf4000803f000e) (w 0x2ffc1e08eac8033 0x252c1da8b7308f6 0x1ab4350875d0e8a 0x79432c85cb01de)))) (q (q (q (w 0x313431e8f111bf2 0x27c4610815706ae 0x27bc4b689670eaa 0x232c36a86d30db2) (w 0x49604082e90642 0x40d430784150769 0xb4c23487550f96 0x19642e584e28347)) (q (w 0x72c0d187ed1e22 0x26720d1c63d06ae 0x17543af84db0b96 0x11ec0d184650a7a) (w 0x1dfc3ae87451296 0x1ab435086eb0f76 0x30841c3868b150e 0xc8446589671d6a))) (q (q (w 0x3bc094808105d2 0x9bc0928c7d01ee 0x1b2c77241a38c7a 0x14f426a8bff03eb) (w 0x129c3ae8764841f 0xf1c23d8ccb0d5a 0x1d143be8b7309c6 0x181412b42678cb2)) (q (w 0x1a841e382191916 0x19642e5820f04ce 0x1f9437e874f1e22 0x232c1ab863d0346) (w 0x4a404082e90642 0x49463e80f701de 0x2a1c1e38b728347 0x1d3c12b8f5b0e86))))))) (q (q (q (q (q (q (w 0x232c0ab8a790dfa 0x3bf2107c0810642 0xb3c0f089f1143a 0x3d4826899e84cf) (w 0x3dc077820e84df 0x99c09281a318fa 0xba4094808104de 0x12242a1899c824b)) (q (w 0x64003803f08ca 0x248c2b0859f02d6 0x4942d985b90b6a 0x1c01f80010b06) (w 0x22a2092c019007a 0x1dc41b7416b9c32 0x1fe458584d513ae 0x1e2c2a28411070e))) (q (q (w 0x13e41c4886d0fca 0x232c31c90bd0a22 0x34a0d1c4650642 0x2ac86780611486) (w 0x212440480111736 0x37c39f864d210a 0x167c6bc85e10346 0x5ac006849b0ac2)) (q (w 0xf40e1853f024a 0x640e380070002 0xa740fd4011807e 0x229442b88150b46) (w 0xc040e181c70022 0xfc00c800d007a 0x2cf44894011824a 0xa947bf416b8022)))) (q (q (q (w 0x21545a781d5020e 0x1cac24189ef133e 0x8cc116832b0036 0x1a742dd84c70426) (w 0xba418083211cca 0x4a424d8d0d007a 0x34000803f000e 0x19bc0aa859f0ac2)) (q (w 0x55443280de82ab 0x46092801102d6 0x119403281a50e7d 0x1962e28007007a) (w 0x12242a1817715e5 0x22a45ab88a308ca 0x126c01f803d1c32 0x442e28019000e))) (q (q (w 0x55626d85b0824b 0x37c6c881770a12 0x11940e381a5064e 0x409483211196) (w 0xfc0038019007a 0x49430f80110b8a 0x2d5c451416b9152 0xf1c79c416b82d6)) (q (w 0x333c1c48f2513ae 0x3ad419582231e22 0x1aec21e8a7f0fda 0x1e9c3d2847b0e66) (w 0x15a409a87a90f3e 0x4a417483211196 0xd3209ac6390b8a 0x30c0b5417786be))))) (q (q (q (q (w 0xd7c27d88548187 0x14620d1c00d06a6 0x3ad452b847b03da 0x1aec21e87d3130e) (w 0x2d643f887e50e66 0x4d41d783b30346 0x160c63a80df0c72 0x417483211196)) (q (w 0x187c01f8007007a 0x245c092855b0c4e 0x440b580650186 0x227407e86b080cb) (w 0x34941a640c38d3a 0x30c42480f506be 0x171401e803f0002 0x30e03285a30022))) (q (q (w 0x48a07ec0f502ed 0x156473e84990836 0x49607584f7101e 0x339c36983b3130d) (w 0x48c23788091492 0x203c2ac8e7d0a12 0x49409484f71baa 0x37c31c80fd1092)) (q (w 0xf42c1869d0186 0x171401f80070002 0x30e03285a30022 0x18e4288815512e1) (w 0x4962e28465064e 0x183c5cf85430a8d 0xd341a983970596 0x171414084650252)))) (q (q (q (w 0x18dc3098c18826b 0x401f80070252 0x1a4c3598775026a 0x640e3812501be) (w 0x4445480c31146 0xfc01e80070252 0x168c00083211196 0x88c801413580ca)) (q (w 0x25b41d38eb50656 0x1d643a887330d76 0x3ac0778159139e 0x71c1938125026a) (w 0x30c45184650502 0x232c03285a31152 0x409482e90642 0xfc0038019007a))) (q (q (w 0x2ff2032c0110b8a 0x1f1c3f6809709c6 0xfcc63687a10f4a 0x2a1c53c877f07de) (w 0x9bc1ab821901de 0x1dac133886b09ce 0x19404081e71062 0xba419088cb0022)) (q (w 0x401f80070252 0x1702008c019007a 0x12e432d88e90ed6 0x12a454383c10ebe) (w 0xebc3088617205e 0x1fc41cf87dd0ad6 0x3bc43787770f52 0x1714273886b03ce)))))) (q (q (q (q (q (w 0x4a417483211196 0x3d6c19d89848033 0x1e7c75c8e7f073e 0x173a032c6fd0e3a) (w 0x25844ca82b500e6 0x1dac10c8a8700ca 0x37c28889d90a8e 0x119449d83211196)) (q (w 0x3bc040853d10d6 0x4a470c88af09ce 0x24745c38929000e 0x41748d0d0022) (w 0x15ba032c03f007a 0x171c1d787510f42 0xad4543875f17d6 0x232c4b389611842))) (q (q (w 0x30e29e84650642 0x3ae473f82cb14e9 0x1a4c06186fd0e3a 0x21ac0f380ef00ca) (w 0x3864457808109ce 0x247449d8b871252 0x343401e82e90022 0x401f80070252)) (q (w 0xd747d586568003 0x267c4f88156800f 0x34cc386401185d2 0xc8446589f11bf2) (w 0x265c5ac403d85d2 0x336a032cf17007f 0x172c71c40c389ee 0x4961ba824a81bf)))) (q (q (q (w 0x22ba09acb330495 0x263424841559a1a 0x40568dde82af 0x5ae5338f16815b) (w 0x5de2e285cb2189 0x362a0d1c3751829 0x69c0cf41a58a02 0x34b4125419f8376)) (q (w 0x2bcc09d88aa83ab 0x11ac0e3816b1052 0x2cf44518001114e 0x22820fdcd351162) (w 0x4453820f8dae 0x14dc0cf42239162 0x202405982230d6e 0x140427781fb1f02))) (q (q (w 0x34d459e88a310ce 0x23346a3419f89a6 0x71441488091a96 0x228c0cf88490386) (w 0x263454c419f967a 0x142429b85311b0e 0x119436b88a111ce 0x18e400088a710ce)) (q (w 0x228c69a88b1033e 0x362c10741fb967a 0x228c00088a703f6 0x67c69a88b1167a) (w 0x239c2838e20833f 0x137c67d850915e6 0x228c32788671092 0x18e400088a70bc6))))) (q (q (q (q (w 0x36cc56241fb9162 0x2abc414801b1a9e 0x24f409d814508ca 0x377c23f8de1077e) (w 0x142457986b71432 0x14042778cfb1f02 0x229c2f188a309a6 0x7ec45886390002)) (q (w 0x7ee59e8d35033e 0x44538f051141 0x83e4588b3d1146 0x83c4738509180d) (w 0x18e400088a710ce 0x67c0fd88a31162 0x362a0cfcb3d1a6a 0x67c0aa41fb931a))) (q (q (w 0x67e09d816882ab 0x14e4107c1450d45 0x99e6388f2e8447 0x3d7a138cb610495) (w 0x2f5c53d42818a76 0x417a148c501013a 0x188424a429d8a76 0x21a401a8689054b)) (q (w 0x5560aa88ac8577 0xb4603b80f702c1 0xbfe2e48fe50ad5 0x23241dc88b313cd) (w 0xc9e4448099190e 0x2552028c3c500a1 0x209c125434d8c7a 0xdd626a89be86df)))) (q (q (q (w 0x356a17bc2f70495 0x15c473186330aea 0xe9e24986290932 0x18321dcc1110839) (w 0xfaa1f0c5eb067e 0x92a1f7ca9108c2 0xc5c125437f86fe 0xc6e18d824a862f)) (q (w 0x92a18cc3190495 0xc74125437386e6 0xc7e18f824a863b 0x92a08ec3010239) (w 0x4241254115822a 0x46e08d824a8213 0x92a0ffc1ff0495 0xbd412542f385e6))) (q (q (w 0x806100824a85eb 0x92a102c2050495 0xc0410542098412 0xe061c0824a8417) (w 0x92a1f9ca950495 0xc040734411929e 0x10565f9824a81cf 0x2f8a20ecba30495)) (q (w 0x30c412544378602 0x1166620824a8897 0x92a082c1050495 0x2e5c1254477993e) (w 0x2e005824a8913 0x92a254c6bf0495 0x2f6c12544bf98ee 0x139e702824a898f))))))))) (q (q (q (q (q (q (q (q (w 0x92a27cc9c10495 0x22dc12544fb9c8a 0x154e4ef824a8a8f 0x92a1b6c36d0495) (w 0x3e5c125455b93b6 0x15a63a0824a8acf 0x92a282c3010a09 0x3bb412545739506)) (q (w 0x136180804c8b3f 0x92a2d1c30120d1 0x1e6c12545b18d1a 0x16e64ee824a8b67) (w 0x2ad21a7c34f0495 0xe9412545bb8602 0xc061808898874b 0x92a2dfc89f0495))) (q (q (w 0x33f4125449f893e 0x174e697824a8b83 0x92a2eacb710495 0x31bc12545db9672) (w 0x4ce099824a8bbb 0x92a302cc990495 0x1234125410f821e 0x15c62b8824a891b)) (q (w 0x92a305cc3f0495 0xe9c12541a38346 0xe9e0f288e88497 0xfa2326cbcb1b79) (w 0x2f0a32dc25716ee 0x1404091467980fa 0x20449744ef89de 0xcac06e8a2c8d1b)))) (q (q (q (w 0xe1c4bc46a785d2 0x1ac607b907e8d57 0xd4c1be8a970611 0x1ae634c8153072a) (w 0x78453183870d4d 0x136c4ce46bf83ca 0x1c4c4eb845d1d82 0x199c1c3850d0a26)) (q (w 0x178c35f8a931ce2 0x243c48189110c72 0x242434c869d0d26 0x241c0f0821b11c2) (w 0x2ecc59546cb8002 0x242435f872f0e06 0x4483821b11c2 0x142469046e18d96))) (q (q (w 0x36646c688111206 0x2cac38287931ae6 0x267c42983990596 0x243a371c2e910f2) (w 0x1b8448886e30d72 0x241c10d82e90d96 0x220c54346b98002 0x39c4397870d0e06)) (q (w 0x1a4c48886390d4e 0x241c10d88e11212 0xc2c07786310002 0x243c4f88c4d0d62) (w 0x1a9e17486b91a1a 0x259c38186bf05bd 0x2f0235cc71d0e46 0x1b2e2f18f1703b6))))) (q (q (q (q (w 0x14a629486950aad 0xcd40818b690f11 0x48a0a0c14102d2 0x74634d81d11cfa) (w 0x1fa4055817b07f1 0x5fc14e81bd0372 0x37320bfc00d1f6e 0x44457743f99016)) (q (w 0x1b866d385a28aaf 0x25844488ff30955 0xac37846e3932a 0x25b45f287f3188e) (w 0x307c62e46f18b8a 0x3412380c279103a 0x448647098d1e 0xb6c1c84737920e))) (q (q (w 0x1cfe4cc816885b7 0x5bc2e180330afd 0x178c4818465133a 0x2444487869d0c72) (w 0x34d46868631120e 0x1254312890d0002 0x1cfc2ab83bb09a6 0xfe01f897e8e7f)) (q (w 0x3ca23a0cb3d1219 0x1d2e3978a930f62 0x214c23284df1a4d 0x24443a08903021a) (w 0x448385c50d26 0x39cc4828631121a 0x39cc4864765921a 0x1dae318890c8ed3)))) (q (q (q (w 0x119469389191bdd 0x1dac34989110bc6 0x1da4482855d0b8a 0x240c00089070eca) (w 0x2434688890d0e82 0x1da60868bec8ecb 0x134c26f89c70495 0x24343b287411206)) (q (w 0x13ee27d890c8497 0x182423182cf0d95 0x233c0ed8ec11a4e 0x3c5c2f6850d082a) (w 0x1f943f689950f96 0x240c47089090cb2 0x243c31c824b0e82 0x228448885e309f6))) (q (q (w 0x243400089070eca 0x3734155876b0d26 0x243443c81d506a6 0x4440a0888083ab) (w 0x2504482873f01d6 0x1d944508001120e 0x1fac35d87a3121a 0x240c1af8a150fe2)) (q (w 0x34d448881d50e82 0x1d2c75e4141921a 0x504688424b8436 0x43439f4141921a) (w 0x8fc482814110a6 0x22843b586931222 0x243400089070eca 0x5043b48852847f)))))) (q (q (q (q (q (w 0x233c11f81d48283 0xa9c02141418282 0x1f820eac2070afe 0x7840f286190bce) (w 0x3e7a103c30f0612 0x137c35a423f859a 0x7142a542a786be 0x33e4420441588d6)) (q (w 0x120c240800e88c7 0x84c10d8fea801f 0x25844ca84c089f7 0x183c60e8e608bcf) (w 0x42ba365c2d308d6 0x85c823473f859a 0x1fc42c686bb043a 0x18e435a86590f5a))) (q (q (w 0x431a3a0c35f0bc6 0x198c3a5cd091926 0x27d459784a48cc7 0x143c2f283cb12c2) (w 0x65637381948ecb 0x26544b085110981 0x14442f185e68983 0x1da6102831c8dcf)) (q (w 0x3f3a3b5c5011a01 0x3ca23bdc50306fa 0xab4794477d9d02 0x43df42ad867e) (w 0x1b363668b24867f 0x18dc3088d3b0cd5 0x1a6c27a8e7c8eff 0x1e6e6b6890c8f13)))) (q (q (q (w 0x1e9e3f480011ef1 0x1c6a3d4c88f1f4d 0x278c48645058a0a 0x41743d481548f77) (w 0x1eec026883f1262 0x7e428247a993c6 0x7e63c4869b0f52 0x30245ee81031755)) (q (w 0x11cc1518123001e 0x1c6c2ac85571c26 0x39441b5837d17c2 0x1e2400681f909ea) (w 0x11147a641f98d36 0x19141bb81d08547 0x7e434d84f509f2 0x7e62eb812283a3))) (q (q (w 0x314227cc12912b1 0x283c0d6424f849e 0x191c2818dc102fa 0x265415b8a62835b) (w 0x23e215bc38912ce 0x14160aa808b010a 0x11ca193c117064d 0xcda200c40107f6)) (q (w 0x196211ac14f046a 0x159c0aa455995b2 0x81c6018e988acf 0x186417582ed03ca) (w 0x1662103c309061e 0x3d8234dc5971fee 0xb7a03ac0f700ea 0x22ea38dc0811652))))) (q (q (q (q (w 0x57c22f80771816 0x1e2636d879302ca 0x5523d4c9cd0ced 0x8040aa426d84da) (w 0x1eee043801a8403 0xe4a3dec6230631 0x5523dfc2831752 0xcc00d47c39ce6)) (q (w 0x2f123f0cd5302de 0x247c48a881305a6 0x174c6a980908fe7 0x1eea087c10f02de) (w 0x43c0b785470ba6 0x151e0438154821f 0x1972087c113021d 0x1a4c27441138fde))) (q (q (w 0xba4538815489d3 0x3c5c5908f668ba7 0x1a4c48f47bb8bc6 0x2cf446848098d3a) (w 0x4ec51a8a2a9017 0x203e23f880d8002 0x34d44a380010c91 0x209e48e880f0282)) (q (w 0x209a332c8eb0cc9 0x2b6418648279a1a 0x21c6a4430d8cb2 0x20a608181110036) (w 0x20a40e78d53088d 0x419c4f58100888f 0x40659e88d117da 0x275c4b687c51e41)))) (q (q (q (w 0x1eb44fa82cf1d82 0x16345b285170a2a 0x1d9c48b83c50f76 0x86c2f1863902a6) (w 0x25b42ac8df88b1b 0x2cf42c6455993de 0x92c1c3880f0282 0x18e408781011ce2)) (q (w 0x111c0aa85e3104e 0x1b5c40681408203 0x1b5c0a044478202 0x406080844708fe) (w 0x502223c3bf1691 0x1e4c201858d901e 0x43c50a84df0fde 0x1f6c4b8480d904e))) (q (q (w 0x18cc2d484d30c4a 0x73c1f18035079e 0x5043cc87e10a22 0x209c31c813b0262) (w 0x354c0b788ab08ca 0x4044068859021a 0x272c3d341cf8002 0x1e9e59e89148f33)) (q (w 0x4060008101039e 0x110a0e7ce2918f1 0x47c455886306be 0x43c174821b0656) (w 0x40808935104e 0x554391872f1a6a 0x2df44f587828887 0x237c09c906705f6))))))) (q (q (q (q (q (q (w 0x110a3f0c1011a6a 0x1972406c7e11ce6 0x218a407c35f09be 0x18c4404880f143e) (w 0x24ac2e287ed021e 0x209c69a8101101a 0x203422187e0901b 0x1e0c4858bb68887)) (q (w 0x5a4034810304ae 0x110c381816d16fa 0x40449a87e10436 0x110e0aa8d350002) (w 0x24d4221811f0ba5 0x34d4080810f0002 0x34d42c344438fc2 0x3fe469545878202))) (q (q (w 0x161c043808d0f06 0x21e0808d350886 0x1632080c2a70f19 0x9a40aa4087810e) (w 0x110e19d8ca284d3 0x161e29b85311d41 0x163626f81c314a5 0x3c4458586cd12fd)) (q (w 0x1f144b689f5132a 0x181c26d84d50f8e 0x18e42e2855d1a4e 0x349a2e9c5e308ca) (w 0x43a2366c5cb09b6 0x430c4c74783804e 0x24ac0ba89348fc3 0x190c4e14175928e)))) (q (q (q (w 0x209e5fa866a901b 0x602414c00118bd 0x14dc6f1418185fa 0x161e29385869093) (w 0x3882243c001090d 0x45c374484b8002 0x219634a8d988dd3 0x7a2433c2f3065d)) (q (w 0x16d477f41e997ee 0x17be2f78d848b6b 0xe921b3c00106cd 0x2642f943a5801a) (w 0x21a62878d548be7 0x16aa156c2b10559 0x4941fc42b18bd6 0x78e2e481e287f3))) (q (q (w 0x10320e6c1e50399 0xb740aa440d8b8e 0xb5e16b815485bb 0x552171c2e302a9) (w 0x16840aa45a58b4a 0xb6616c81548b43 0x55212fc25f02a9 0x2340aa408f811e)) (q (w 0x22e0458154811b 0x552042c08502a9 0x8a40aa41ff83fe 0x8ae11581548453) (w 0x552116c22d02a9 0x8c40aa42338466 0x7f60fe81548463 0x552101c20302a9))))) (q (q (q (q (w 0x8bc0aa425b84b6 0x9961328154845f 0x552131c26302a9 0x914120415584d6) (w 0x836122820c8483 0xb92105c2450415 0x9142d7426b848a 0x16ae12285ac85cb)) (q (w 0x2422d4c2450b51 0x4840024091848a 0x48629c8cb2800b 0x1662122c2010af9) (w 0x13c67b45ad8462 0x2bc42048eb9189a 0xcd2027c08103ce 0x8a45a744098462))) (q (q (w 0x53450483350722 0x11fc2c745af8642 0x2a1c1778c568b1f 0x3cc0c6818901da) (w 0x72a2e3c3211196 0x21ae07a868b0dd6 0x14c1e282d11d29 0x584011830a80a7)) (q (w 0xdf4278402381ee 0xf844eb42d18c8a 0x18e426d85130a82 0x4043883887c3) (w 0x7140c980c489e3 0x140c57b8942818b 0xc543419389a6 0x27e466c821901b2)))) (q (q (q (w 0xcec7a88a39067a 0x3742e485e904e6 0x26dc3078e9f081a 0x304670894310f6) (w 0x217c0c981af012a 0x1f4475380eb018a 0x1e844b389950d86 0x1c14383835313de)) (q (w 0x3ae476a86ff0dfa 0xba447b893705a6 0x79c2b2846700fe 0x7141be885e8007) (w 0x1ff43d98350812b 0x316118832e8183 0x16b41ec80630fa9 0x20747cd8b3481b3))) (q (q (w 0x86645f88bc8327 0x1d7c3a4845b2189 0x1dc03784cd0d5e 0x103616c8d02867b) (w 0x1a12322cfb70669 0x6a361c68719de 0x15fa37fcaf50432 0x82a216c42d0072)) (q (w 0x15fc217829f0072 0x171e0c785c68417 0x15842d08edf0619 0x2d6432b89270b86) (w 0x15943a6430d8c72 0xec23c83bd0fa6 0x6bc249870d084e 0x3b2a382c35306ae)))))) (q (q (q (q (q (w 0x4f400d47d3811a 0x6a09ecebb02da 0x3e8a09ec13d13d6 0x28aa436c2311a46) (w 0x53c19a486f8a8e 0x371c478414f845e 0x2142439c47f1692 0x51400d4851822e)) (q (w 0x21d669a891a828b 0x21e628083b70931 0x27d43f887d7182d 0x2b6a3ebc71d0d76) (w 0x21ee2d085610406 0x142425883bf0f75 0x1eee23f8de50296 0x18ca43ec3bb163d))) (q (q (w 0x24a440c0010b52 0xedc0d24093877e 0xba44cf88550b0e 0x161e2a3816c834b) (w 0x12cc441c93d0379 0x15402c8b488967 0x9b41218268911f 0x226616b82828487)) (q (w 0xe3244dc0871235 0x13bc53d438d8d92 0x227e1ab90b88d93 0x22866d485b50c0d) (w 0x341a451c7430769 0x413418748a5810a 0x37341148866914f 0x26342808c869153)))) (q (q (q (w 0x14bc0fc8990915b 0x7e64158c5b09fe 0x190c41584ff0cc9 0xa0a297c1f908fe) (w 0xe5c32585f705ba 0x2372321c6850d0e 0xe62332c93320ba 0xee409148af85c6)) (q (w 0x358c17d8529027a 0x36ec02984aa8773 0x227480681228a53 0x3143118b509163) (w 0x11ec3588d7e9167 0x15ea30dc9490c36 0x6a0fec5d903fa 0x9b2046c547011a))) (q (q (w 0xa4a150c29b0542 0x8042d342938512 0x12b20aac26302aa 0x1a1c3108dff1a32) (w 0x2bc09148b78d0a 0x2be45e80d3013a 0x34e237846d0245 0x84c5dd40af815e)) (q (w 0x4de09b897a918f 0x226245bc539116d 0x1a141cb864b05ba 0x233600688fc9133) (w 0xb5c74f8a7d13a5 0x235e1c882cb05ba 0x23a63af85cb0cb9 0x20ac224880d0245))))) (q (q (q (q (w 0xb8c1c844498d1e 0xe6416b8dbc91d7 0xaa420f847091e3 0xaa604d80d50d82) (w 0x16b2238c89b1069 0x1a6a2d6c0c50c4e 0x8c419a85ad00c6 0x19a2d6c0c50c4e)) (q (w 0xf5c11980850296 0x1ae1e3806a80cf 0x1a6e37b8e55150d 0xb2244dc10d15fd) (w 0x17dc11680b105b2 0x34f44f9833485b3 0x242e6048e8a91fb 0xc72161c2c30481))) (q (q (w 0x1da208ac115179a 0x2df409e437f86fe 0xd5c285881e827b 0x11947408df30b6e) (w 0x1a822dbc3c7078a 0x1d14363855f069a 0x95416681e5076a 0x2042db8af11656)) (q (w 0xf1c1e284651b52 0x3c447a988a0869b 0x32441e2834d0b96 0x11940408a9d1d7e) (w 0x174161455f92da 0x4e40de8f8b20fa 0xb0e087882c80bb 0x31122dbc10f106d)))) (q (q (q (w 0x22c00d476986ae 0x27445248a1810a 0xc9e19381230036 0xf6c780805902a9) (w 0x16c02a8b0082ab 0x24f461b83da9233 0x248e26683e687b7 0x20d44208c13106d)) (q (w 0x252e08b88c89277 0x3cd24a7c30502c9 0x1a546ea49538296 0x25660868d0092af) (w 0x321a4b2c68f0a5d 0x51c4f24977931a 0x48c29b875a92f3 0x342eb85d914c2))) (q (q (w 0xe443118d5e8eb7 0x2cc29b81bc9333 0x1c410e8254935f 0x17ac1668e9e80e3) (w 0x41442898348843b 0x119c65a43499bb2 0x19c4dfc81d1f36 0x1e5c5478b489383)) (q (w 0x11945598549077e 0x40c09f801a9387 0xc047a1413f88fe 0x434c41f43018b46) (w 0x16842bd45a388fe 0x27262d2862e938f 0x6c57888c9124d 0x3bc09780450b2a)))))))) (q (q (q (q (q (q (w 0x429456f816501d6 0x23dc24d8a3f0d52 0x14dc5ba45958102 0x237c17489e88d53) (w 0x1aa46c549cb9256 0x369c18049cd91ce 0xc06000847f13c2 0x2c444ff845b1d81)) (q (w 0x2c5c46d49cf8bc6 0xe6e1db839a93ab 0x1b0405780990035 0x27409140af9142) (w 0x22847e680af01aa 0x3563708492815f 0x48a35cc21b0d71 0x1a640ec82d10a6e))) (q (q (w 0x134c4738d8b0602 0x29fc54e41d9801a 0x406c06642d18182 0x178c3d440cd927a) (w 0x176421c82828dc3 0x19a433686230c8e 0x234a21cc00d0d32 0xc4a323c8dd07fa)) (q (w 0x366c7ba46678cce 0x134c4f084d10cd3 0x1eec494466d88fe 0x191e32382e913d2) (w 0x24cc490821111a9 0x433686a90c8e 0x362c1d688e70a12 0xc044f084d101d6)))) (q (q (q (w 0x8460ec800d09a6 0x191e0608a7f1545 0x191c40b81c71385 0x174c41b46478002) (w 0x20e441d866d9082 0x191e46580010c8e 0x24744898639049d 0x2d241df8647122a)) (q (w 0x109c0a7814b0706 0x8443e190b7077a 0xeb407584d1111e 0x27846d383010a12) (w 0x134c23f88e71b16 0x76600681d90002 0x846006814d0c99 0x37e444f835d13ad))) (q (q (w 0x76c78c83e08707 0x1c7439189950f96 0x178c11090c70706 0x39c42a1854105d2) (w 0x143426d83f50c72 0x2f41f442218a26 0x116c1e1843f05aa 0x273c36389d70e2e)) (q (w 0x1fe451787fb0bc6 0x2ec43f340bd9e2e 0x2f21c1c5cd1616 0x1ffc35d8383113e) (w 0x2f631c85e31e2e 0x21321c1c07d0519 0xc421f0c8df206e 0x272c49a43118c9e))))) (q (q (q (q (w 0x191e00689cc887f 0x1a4c38bc5a90c59 0x6c3348647087e 0xc0466d83ad01d6) (w 0x11fc6c589e11b4e 0x1a0a21fc00109a6 0xcc419a862313e6 0xf0c1e48c488cd3)) (q (w 0x1e842328a168f53 0x223c6cd82630b8a 0x844a3892b02ea 0x34d41d687c309a2) (w 0x11fc6c589e10602 0x134c21f83018002 0x247a188c1d90622 0x7660ec831110ea))) (q (q (w 0x1e3c27287551ca5 0x165428685130db2 0x24dc269825302ca 0x30b2188c08111ee) (w 0x2ac11a80570e02 0x1d6c53d8c0f19c6 0x2bd418881c7103a 0xdf40c3864f09a6)) (q (w 0x6a11ac00d0642 0x1aa44bb843f87a6 0x23245308af50e03 0x134c11a80eb190e) (w 0x107c55e423588fe 0x274148821920fa 0x29ec05581bd1896 0xc440e3881d183e)))) (q (q (q (w 0x134c0a68af5035a 0xc841be81870c9e 0x110a148c00d046a 0x26542b782730c02) (w 0x1d3c16687a10fbe 0xeb45ff90830ea2 0x78c14880eb190e 0x119411a892703ce)) (q (w 0x193c49b84d30102 0x26a427241e3830e 0x143428986d90dba 0x8d6040825302ca) (w 0x319c0558a430721 0x71c40e877b14f6 0x24dc26982350523 0xdf40c3864f11ee))) (q (q (w 0x2b943804235801a 0x3ac64388c914c2 0xdf423f84d3046a 0x20740d68d8e846b) (w 0xdf439187031e7a 0x6b6006892703ce 0x6b475380eb13c1 0x236c1748235124e)) (q (w 0x20fc48d84d303c6 0xefc86241ad83b2 0x1b6426487430eaa 0x94c0b2850919b2) (w 0x24dc2b2808108ca 0x1cfa0f1c47f11ee 0x94c64e8f6119ae 0x8d607a81c30102)))))) (q (q (q (q (w 0x24dc0f1892703ce 0x217c07a81c311ee 0xed402541e3907e 0x1d0c3a3821b0eaa) (w 0x33640f286bf0db2 0x8d40b287310a26 0x204232878904a6 0x70c47b89370aca)) (q (w 0x24dc11a404b81ea 0x12c49381e711ee 0x217c26e81e311b6 0x20fc48d849b035a) (w 0x232400d404b83b2 0x331c27241ad89a2 0x1424286851307a6 0x78e23f88f7126e))) (q (q (w 0xb8c4509099064d 0x8d61be8ae514c2 0x20740f181c7137d 0x246c269814b046a) (w 0x78e53081870c9e 0x134400d8f27190d 0xdf457281e30623 0xac1da41e389a6)) (q (w 0x298c112898e883f 0x1b4437c85e30ce6 0x1b42112c51319ae 0x89628982250bd6) (w 0x1d7c1c485e90519 0x1b740af8c0b07ca 0x1cc3cb807700fa 0x1194112854919d2)))) (q (q (w 0x1e2439887cf0ffa 0x70c32788f7126e 0x89648d856501ea 0x8a41418be11ab9) (w 0x30a419a862305f2 0x236a1f2c00d029a 0x135c26e83e5044a 0x134c48d81e310be)) (w 0xae474082bc844b 0x275c71c85eb18aa 0xae63fe87cf0e62 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,74957127495289302143016977),(2,17614339893547377029035551396993376275),(3,114859316620756203868667949),(5,15302025268),(6,163),(7,14161658060),(8,68627642574071256218709179482255990809),(9,551314261484843848226273820464185927213077),(10,119996218070688392208891922),(11,140202833838288),(12,309517050082199002694948298777),(13,9798992004),(15,15503990999),(16,17047003262),(17,93097618525725993520513029),(22,15385039450175134900229),(23,62871669684270893469147278),(27,990895282651873413),(30,422001312795365075836505977658005979996185),(31,4686036001307274756156),(37,626465367657085406996437835817),(38,1139537709519003701),(39,284382280405248760023126927619183969521406245439946756),(40,124832438024648248009343016),(41,381130707746119746003516050035947564351506),(46,9408875427564239396905),(50,4686036001307275018300),(51,1040449721154461736),(53,180325745565703),(54,100615582810257),(56,1333122117302255623),(57,1720444882952609847),(58,18135842833758628912242693),(61,16980385975),(66,79723788034088),(67,2039961),(69,79723788017704),(70,84122438541352),(71,84122371432488),(72,648593671881523241),(73,14429184071),(74,9335169497914979655697),(75,24696938593),(81,74961518311344329976946836),(83,62871669594184056575164548),(84,4685959440113609506864),(86,1153058408905818327),(87,614086269606475075234286411816),(91,1040455773099253903),(92,113260906021007),(94,1416267478904515303818492256441183712202522644),(96,1927610466415919174),(97,15100780691),(98,127005875388456),(102,8486398569956229841030),(103,62870636581019528467644549),(105,123709689569425),(106,8117513234126059266101),(108,574474002033391397286987530280),(109,1270064574820999191),(110,11437553313092724973609),(111,21104030004188964360348868416266231852),(112,71950753546775276376320805552011812886),(114,15503646855),(115,100067571884085),(125,1033125766064871882756),(126,37783433354930146722947097),(127,1116979029519540358),(128,13023964319322235707412),(130,118208037281844),(132,10000425012),(133,8117414155484079988869),(135,1253428),(137,1927609367239819324),(138,8117414167029220417588),(140,10537312308),(141,10000310324),(142,5756068780064155664437),(144,140202162569366),(145,14631420108),(146,12684861492),(151,25994340335139282386731012),(153,103365100068916),(154,140748361179188),(155,1076444433715691663),(158,100615582826642),(159,1040449721691447428),(160,14362550358),(162,118207634522244),(163,118209782145156),(167,118209782013992),(170,74961887246231851682398248),(171,1031445275578351822),(173,71939609694265668510605484),(181,38388006922706997926920272),(186,107603770026725006237483076),(187,12102523347359526158406),(188,2576140874392338474293129160089644),(191,631424381922862220846906351748),(192,16980074643),(201,1477317026883616793),(202,106691098052134158999961620),(203,172884213834888247723773663976324854022173),(204,6973598929323574829197),(207,14429659284),(209,137451504115764),(210,51179923064183040486280488901413347353),(211,8191151594932064624782),(214,8449599695885033422982),(218,120409140994196),(230,51509734987502575441508606129801043986),(231,126458267099289),(232,16980385847),(233,139103322169492),(234,69219341984059481622904965),(235,107599010086621373790593045),(236,9187487473231588991029),(237,1720444884026351671),(238,15089657353967874932752),(241,5132063715691136871380900158701593),(244,100616992293014),(247,13134568224772871004165),(249,10773132750418941878276),(250,262473514794756239832709087236),(251,732948758531360015135107252228),(252,1153061709319807191),(253,1031445275578392782),(254,9335097462319832473640),(255,90718635196456),(256,125905154768936),(257,125905155432488),(258,125905692565556),(259,59489200056007330630532099528118837268),(260,125905155432500),(261,4787215711312213236697871264686121),(262,1026915284114505769),(263,122060220375187),(264,140751918260381),(268,66498594654008728811044999),(270,1657394488370651177),(272,172884213733461341705034701735508209737753),(273,140202162233491),(274,42041865971323915866122582315898306585),(275,1040432130444902532),(276,100617059360808),(277,96218475716648),(278,127005338427432),(279,100616522227752),(280,127005875298344),(281,127004801294376),(282,76472675626377969117831208),(286,1148554259388358860),(287,1657381293090267177),(288,1035923583015108649),(289,70126183859667699789512744),(290,8560320698773867495464),(293,38387453520365542569320489),(295,4686022490508392906822),(296,14698127508),(297,3579091711206761898004),(301,91820295004200),(302,29319845686869884097708052),(303,128104984256552),(304,131405532283022),(305,792724804889280552),(306,1044931881714614312),(307,111232612746194192492257302),(308,1044926384022028328),(309,797232803100098601),(310,1044931881580167208),(311,37780887443024900887068680),(312,103366039478324),(313,37480611392548597035008028),(315,1657384041869353007),(317,1711436585126076507),(319,12987079838376689066064),(320,140204511453334),(321,102266259734690),(323,252565762797351157964002607108),(326,911157118285149348113598971920),(327,38388006882169101574660118),(328,42041865949038274079925085646037983257),(329,202315508719661),(331,1148541612319850653),(334,140201625305233),(336,1067480666646577192),(337,1044962122311278799),(338,16845930644),(339,15385147560757058314260),(340,554653963607405377577806864520),(342,14094924830806597050415),(343,1589793210597842966),(344,38388006958742391747002426),(346,1540284404982276118),(347,15237582629110666403887),(348,4772532353542045748136530214306621423415083052),(349,631417128072738092641617518725),(351,66497893677733927848083592),(353,100059182432280),(354,9371990951566763475142),(360,38387195238944506063953945),(363,11879702568),(364,1148544910317723688),(365,12617900177),(366,11879686184),(367,10920936392636995239961),(369,11879456808),(370,136355080077353),(375,15385156547615750807578),(376,767554863178799545422083964932),(377,12282388532),(378,12550823988),(379,12013690932),(381,12282175635),(383,13578406980197492211757),(384,5111783780758637929584325906833448),(385,4259943249667425795935813604264818132923138092),(390,517280378028273757202491876439726414512168),(392,8117535769716717666438),(393,11437445226701668032534),(394,14508622630536774728990728),(395,103366039732276),(396,103366039601204),(397,97867541938228),(398,846774597487591476),(399,103365100077108),(403,539806844492081364398372954152),(409,118209782268051),(414,54500498010214749358358799479715545097),(415,136904298946775),(417,15101255833),(418,12618969110134265290759),(419,8523364151434700537988),(420,1416241615949065265644263189088346606219395104),(422,2556477959495976186638413486167296655176507740193837883417),(423,127008962437172),(424,14094924830806597419078),(433,314468808837270880602240155676),(434,123314344715807602564980802),(435,8781690635959162945719),(438,9408623198495906701364),(439,123709487816756),(440,9335178530957926088861),(441,12684992564),(442,4612122917624860950560),(443,16980090932),(447,8449410521610939695156),(448,139100905775156),(449,7464199112991943459746602778042377),(450,3800484175735572308009),(454,4649056922773817245740),(461,8449622213886727463047),(462,138553766576195),(463,881516675039932465394288345092),(464,423386195876323335),(465,3689794720588882346055),(466,8560320698770512724020),(467,2535563662182935433296210846588946),(468,950348591616016516),(469,123709756727431),(474,1459221259950268420),(476,140202833535129),(478,125358017388676),(486,463918594066161671),(487,115458989695109),(489,999917328870793351),(492,117661570228358),(493,126458737049799),(496,9335043393279068913692),(497,120956547833989),(503,14021002745424701399048),(505,103366375276596),(506,15053020595190753755202),(508,7674764372901878702132),(510,4686036001307275018281),(511,932334193106534532),(512,14698553488),(513,1585336894333091927),(514,1540298698364862486),(515,14765416596),(516,127005875159080),(518,936844939492425768),(520,12282150964),(522,1585320401322614801),(524,129661279064764051601522700),(526,124807187562548),(527,1459221259950268453),(529,4686022493255762370607),(532,122112982218899628302663733),(534,8449626711987856711813),(536,140749971931281),(537,1657385143260405839),(539,1135011021691519029),(540,9335174023513095241911),(542,227057674674255),(543,8191322758109539221636),(547,14429634631),(548,140204712845500),(549,136353870692404),(552,13892796566),(556,139102315061300),(558,15053020599039849799746),(559,1585320400316006429),(561,9297843639466133823521),(568,15033171992),(570,15034097808),(571,990910128676118580),(578,1148554809076801686),(579,136903627292819),(580,8412706204990915715124),(581,486411302160506897),(582,8744788131264694026292),(583,11007139892),(591,9335083949869669654580),(596,140204712886324),(601,126458737123478),(607,103912170749980),(608,15237582622516415488022),(609,15495837029652341907482),(611,12282028084),(612,999917328870719671),(614,1787965337627672585),(616,10537312390),(626,307041169708493860410606764060),(627,990878240020267060),(628,140204444467362),(629,1715962174986035298),(631,14832746653),(632,16710942744),(636,28412966809694823700963348),(637,74962182511230063470780455),(638,1540300897656692758),(639,16980353230),(642,1116972981668618280),(643,1135030266232430748),(652,17614218290707897049534109230584750124),(653,311992929939422362203222278210),(655,1148554259522642124),(660,465552802834458214332772357933413098004502),(663,140754603188439),(670,436896997912526856),(675,84121834545192),(678,56826646987983072070371289755791048708),(681,896305396288897076),(683,125908846583941),(684,126038264890353077132386357),(685,103364630306868),(687,312070063772080835234611294913497643282566541813817369),(689,874016801191287238682191536137),(691,1031427681042202664),(692,16979828788),(694,26296350433634148407255060),(696,14765039668),(697,6288118967999384559050998965239830),(699,3579078225696647258134),(700,74962108715263623284949125),(704,111233277801860082050605073),(706,9298203974172413665476),(707,84122706960424),(709,1720506457818898526),(710,37783433305404295186980889),(711,1148544363917926534),(712,15348082912733249609748),(713,8191147091332437328017),(714,69955653860521505860892085782204121113),(719,1062975421308510260),(720,128108608659496),(721,1117013668296630296),(722,136904835899432),(724,128108541542441),(725,136355080093737),(726,9408884439713377083432),(727,968374537011044392),(728,139103523020852),(729,1049454174515920948),(730,38085258954455229361668140),(731,125351036878872),(732,12617670708),(733,7564047874164373119029),(734,37480722248663321169739820),(735,125906027847732),(736,1139528916379344948),(739,314319406581570297773892271666197107763885143610269702),(743,8032745365302281415640391833042985),(744,1603350193599430733),(745,314474552821523216905978527797),(746,138546787024920),(749,77681158607043987395117108),(750,140749099376692),(751,138554371571884),(755,15237582622516214161430),(758,14093884496543895789647),(759,4686022490508392587311),(760,3726481021159518445573),(761,8154253600435433701509),(765,139654017630414),(766,131407076245678),(767,139654017433774),(769,140204713017532),(770,1134989028707237940),(773,120960373202996),(778,15385147558008749203492),(781,3813846674439143418487930540430831094952435737),(782,1909593318791725106),(789,1153061707843297487),(794,140212620182001502745039445450184330575897),(801,77380661335267431383580712),(802,136351724126340),(803,15369732311),(804,9298194910891219886167),(806,1153022120793710742),(813,6653363282440614524867427883622408),(815,1715940184887697456),(817,479164098140097501676431540513022643798041),(818,76170812957718852141391897),(819,314467903286577279502337228822),(820,9445881510101933023382),(822,41875306632986641826028618136542421016),(824,37728467801990760517956824236839694725158883442692),(828,1261037034668236817),(829,17114554525),(830,9482775003198496850098),(832,9445881522747994783951),(837,14499438108649850052614),(838,3579082704007507157012),(843,139104932888801),(845,8052884166304888524987180295176196),(848,1751936540138848260),(849,122056328003731),(850,1769950938648330244),(851,762646327727659063359754805273),(852,125909048418501),(853,421971238626495625348940635779010127872006),(854,1823994134176776196),(855,1842008532686258180),(856,11363433067675876794373),(857,8681183309035657821822893972201492),(858,15385147558008749203476),(859,14430118095),(860,6267579036338679193924197855600665),(861,3547445),(862,89767428043307229095829545),(864,932341889620869256),(865,9445881510652762488994),(866,136349710737557),(867,1751958533056086060),(868,927844887868612742),(869,3984933591626784342033),(870,4686036001307006468173),(871,1152991331984662629),(872,7464233776522707283905759834374210),(875,69825901371479),(877,3514649),(878,3547417),(879,3219739),(880,4686022493257306079294),(881,1022608598670229526448183894038),(882,3350811),(883,15237582618668124790806),(884,119860593139845),(888,69288544843963013433794946123700699165),(891,3252519),(893,123324527485173324740878398),(895,544756488180425282111424004228),(897,3481897),(898,309063388067793831361749934760437430991754424201101356),(899,3547433),(900,17114833069),(901,14794766178158820032578),(902,1783483730447679532),(903,14942340130748496445506),(904,1819512527466643500),(905,1842030525603495980),(906,69825901346903),(907,1153058409241411625),(909,31131869181592187378540564),(911,26297088199798911525781511),(912,3121461),(915,314474552895301181050806632468),(916,18740379562070184911118358),(918,3137847),(921,3547447),(922,124826092304153396034289690),(923,14362132566),(924,14905446623357811671084),(928,172884213733461340192954968409198559469588),(929,3252549),(933,1012719580152844824450391343129),(934,218259904036963),(937,3023177),(938,3481929),(939,33249260505569135985737753),(942,222108194734179),(943,14610298737421724516418),(944,1878068121400131634),(945,1896082519909613618),(946,1860043277463117903),(947,548888),(948,1711436584052023349),(949,923341288241266833),(950,15237582613719651172374),(952,3449175),(954,3514711),(956,37780887443024900887027720),(957,139098758193285),(958,111234383827305894330892335),(959,107603732989098573951705156),(960,12101555042099533258777),(961,1365185175439756402694),(963,1540287703248683030),(964,71282427402458384661454701247846359060),(969,3514721),(970,2535563674273743309080825556082713),(972,8449622215535994978406),(973,12618689956779578343446),(974,1008886589873487968),(976,3416421),(977,3449189),(978,3481957),(979,136904633532512),(980,2150190460838805019495259122638869),(981,32038674262801896899411984),(983,3449191),(984,3481959),(987,13023973324872827199510),(988,1540282755446136839),(989,64984743997212098784845865),(990,138001326964788),(991,77380661420817132471812258),(993,16711983144),(997,3481969),(998,99140034744109927093182485),(1001,10268745768),(1002,127005875339414),(1003,765084727010671615886188011561),(1004,37782510923150869070585881),(1005,1031448572636463213),(1006,13134568224770857803817),(1008,38387896201690914952224790),(1009,51177427936563469212387987541813526534),(1012,136354073264332),(1017,628943061456390936976918126600),(1018,887309742174683268),(1026,16913375373),(1027,1116993323170717828),(1028,141303955308640),(1029,136901412257846),(1030,1153061709319610556),(1031,14020088505352818434077),(1037,14056914439506230026281),(1039,4612122919274396909628),(1042,140204712960173),(1043,76473265985273360310304932),(1044,141303955308646),(1045,17114833103),(1047,51177813408810595619684113652467777542),(1048,563005482785480745),(1054,21103644608692609047026881622398394412),(1058,14942159953224739758086),(1059,1540282755446136851),(1060,14430101639),(1061,136904097587406),(1064,999917325649158293),(1070,1026941675414061188),(1074,140202833363101),(1075,12282282036),(1076,436896997912608776),(1077,237704436774320158508234964998),(1078,124830114095201073207369768),(1079,118207768748072),(1080,1148555359436914895),(1081,126458267099286),(1082,17114595424),(1083,8744783632612264747156),(1084,125907839983764),(1085,127008962027560),(1086,125908510998661),(1087,11363649242107861958661),(1088,16711974953),(1089,126458736992406),(1090,1657384043010138129),(1091,12550856870),(1092,121509860581509),(1093,1116978473051824149),(1094,14056914439506230026321),(1096,15237433991081509568534),(1097,14899929235),(1098,1540287703248216083),(1099,517249969381982002508687944186045084901422),(1100,9445881505702678380584),(1101,86321931550743),(1102,1153061707843379407),(1103,1387177408666705940),(1104,80274080735272),(1105,1787984032748314628),(1106,792713258406567976),(1107,18135842811234582790307848),(1108,851280945759027240),(1109,10537345174),(1110,69219046921740840957354132),(1111,17181057064),(1112,1153061707843379404),(1113,1148544913673478184),(1114,1261061223655587857),(1115,140754603000023),(1116,484580037223544979833145699940831389499438),(1117,8032705751221024314995692940820509),(1118,936845489248239751),(1119,8117364618637226418316),(1120,990910125454729349),(1121,32946955232168386186657838),(1122,2951794321361308139537),(1123,1612380483202375767),(1124,1031445275376517253),(1125,1491011),(1126,17114603735),(1131,111230584243925958185984040),(1132,10367565622014466637846),(1137,14648255077280829849604),(1139,122060556394658),(1140,8032775075258761363973471954550844),(1141,12617654312),(1143,3984857030433857282065),(1144,140748361277480),(1145,3984933591627522580497),(1146,9408970012502665863330),(1148,136349240836228),(1150,9408979014755259179158),(1152,69219342092158518741409940),(1157,68010120971497629306437765),(1164,8265069183312275316871),(1166,138555176222816),(1169,119997988976153660796117010),(1170,11363649245956354228265),(1175,3579082699059235029000),(1180,125908846616709),(1181,623990696836375635158917971992),(1182,15436669071),(1184,13134644787066249322537),(1188,1540287703718486098),(1189,1031445275376590981),(1190,2892057),(1191,84627058114512158158168072),(1192,1720444885033271358),(1193,999917328870219911),(1194,15385134050510213914643),(1195,140202833854621),(1196,8117490733720444018833),(1197,16980582557),(1198,108313439240333),(1199,123709957972109),(1200,3383639),(1201,2810185),(1202,17114833111),(1203,3383607),(1204,84122639843460),(1205,18740379584583234373206036),(1206,3416445),(1207,3121505),(1208,37783433354953239219109968),(1209,10268885126),(1210,37783433323428041827393568),(1211,8449599697538193670292),(1212,118209782005892),(1213,131401304367238),(1214,38388006895683748143300637),(1215,1720444885033345086),(1216,15385147566807593812028),(1217,195729983045699),(1218,12655038443398636167190),(1219,8376949633909195151582347344945156),(1220,1540282755446104086),(1221,16846127252),(1222,125908712800453),(1223,1396149973036736534),(1224,1153061709319864540),(1225,17114521753),(1226,3383679),(1227,3137917),(1228,1139531664621723821),(1229,3121521),(1230,4612235518062315143248),(1231,11363757328498918924313),(1232,981885336094474395),(1233,4612181469917105127484),(1234,141303955292256),(1235,1148548761762848934),(1237,141303955308668),(1238,140203706269883),(1239,118211392749713),(1240,3137889),(1241,38387896242242555669512224),(1242,17114521750),(1243,17248010364),(1244,6752310028342995435607),(1245,26296424243129542303227924),(1246,1603336998251692068),(1248,41210753650709437625315358702657863705),(1250,37783433363963737478234150),(1251,8707903660214080274472),(1252,140754200338472),(1256,15503909017),(1257,140204511576175),(1258,136354543099958),(1259,262470492037476332793191841836),(1260,29319919473851127208026134),(1264,14765711508),(1265,16980582625),(1268,31133566403653505653219348),(1269,12282044551),(1270,139102315061396),(1271,3416373),(1274,3383655),(1275,1585335794820972573),(1278,9335052421375286984858),(1279,4686036005155095838768),(1280,8818115677718464413744),(1281,4686036005155565453360),(1282,140202833264782),(1283,115465033918152339079282710),(1288,1391681012522254396),(1289,37783433282875301464145940),(1290,14020097521897922011165),(1292,14899929238),(1293,14698602646),(1294,2531625),(1296,17114833058),(1297,628941247698870792181978898568),(1298,9371954913422083276942),(1303,3449161),(1304,2892105),(1305,3579091732649788833800),(1307,563005482315620381),(1309,9298203974172413624516),(1310,990895284665163909),(1313,6530877071554545590414),(1314,106695821116695312054034440),(1317,4612235510914549940301),(1318,1148544363716305046),(1319,1589839394113216572),(1321,37783433305410893599178784),(1322,29319919527919614054105110),(1323,1387141674270367780),(1324,11990861078954968186946),(1326,3579091727149680435208),(1328,139102919516317),(1330,1148542164491976882),(1332,1044961022798831685),(1333,3121495),(1334,28412966863738020437475350),(1335,1031448572636569773),(1336,3800421122591674408982),(1337,37782916796576829731733536),(1339,193520556802080),(1340,2150098843603716459575852614696964),(1341,990895282651799686),(1342,1148555905367113890),(1343,3514697),(1344,940937797626638517488289628182),(1346,1585320401456857105),(1347,1787965337157812228),(1348,122058341326998),(1350,38388007008278689851621456),(1352,1711436586065436741),(1353,38387896273771049448300582),(1355,7895909108658213396501),(1357,180326417088520),(1358,1477234008789426201),(1359,20771337592410081520240228793716146205),(1360,3579082725450399875080),(1361,180326417088580),(1362,13209264929289064030255),(1365,15101288656),(1366,3984933619668022067232),(1367,3579082725450534092808),(1368,436899746087698440),(1369,436900845599621152),(1375,2695449),(1376,74961518230262492978946199),(1379,29319845686869884097691656),(1381,9335097462319832473764),(1382,1040455223410835663),(1383,31133049903827740552118294),(1384,1932099771653791756),(1385,10330424401798990340103),(1387,436896997912608790),(1389,1044961022799282309),(1390,15237402456538739040278),(1391,1261030437799796758),(1392,10330415389651463372805),(1394,120958896808083),(1395,11363757328497979400217),(1397,29319919505397767626555414),(1398,2951794321361308139528),(1402,12282208403),(1404,130307430326404),(1406,188572754296840),(1408,8265069183311872639112),(1409,1711436586065633340),(1411,12282208308),(1412,1711436586065633372),(1413,1711436586065240109),(1416,4686036004056188305456),(1418,123709823836368),(1421,3910993502292410744876),(1422,1661854653530554376),(1427,138003474448453),(1429,1333091880732508185),(1430,8707908163813708087502),(1432,15237506057473788264470),(1435,122059683651738),(1437,1720444884832018526),(1438,2040033),(1440,9408879933364500742215),(1442,123709756727494),(1443,123709756571796),(1444,14430027926),(1445,9150584977888808198276),(1446,59378191638545),(1447,103915527094429),(1448,17114808545),(1449,33249260460539738727956502),(1450,24181099080591836279111688),(1451,16712007905),(1452,1711437685778587708),(1453,968389382498730134),(1454,1711436584051908637),(1455,5571277036715528888328),(1457,4686036001307274641446),(1459,69824827482160),(1461,4686036001307274739750),(1462,13154549907),(1463,4058770141607484588068),(1465,12102523333613012975620),(1468,1040449725517127830),(1471,1040432131183157383),(1472,64987510873690423223910425),(1473,9408879933364500881543),(1477,1010196854899879905402200621122),(1478,932334193576419462),(1480,127005875388591),(1481,1126003273486450845),(1482,1261089810957910024),(1485,1044962122310688903),(1487,4612235516961729675312),(1491,180324470497288),(1494,4686036004055449993264),(1498,1153061707238965398),(1501,1612349146651090982),(1502,16711123040),(1503,16711950460),(1506,4685936913315822444552),(1507,1612349146651205670),(1508,122058073038998),(1512,7748791668936527646594458492469327),(1515,792725353370058887),(1520,139100905914530),(1523,125909182554260),(1524,3468379743010139848712),(1527,1720444885033402430),(1528,140754602934395),(1532,119687567306487366479626277),(1535,180326417072136),(1536,123709823770769),(1538,1153061709319962855),(1540,102266460979345),(1541,14647012062339038109700),(1542,13208440770560342286377),(1543,1139540462862303411),(1544,1076480171736342663),(1545,4612140935322240778272),(1549,38387195238940656766623769),(1550,3023129),(1551,136351925542928),(1553,84122572824711),(1555,38388006895683750760792096),(1556,14429905074),(1557,1396163717401862163),(1561,421971238626555051005072979392653101989910),(1562,8818548029330207408160),(1563,122059146510471),(1564,9445881522749135503548),(1565,1459221261091119108),(1566,122055858200711),(1573,136354408882380),(1575,196821105041475),(1576,1612358492500041798),(1577,1265571975679049776),(1581,17114833118),(1584,7933045760945920671769),(1585,767611684168060962188527058950),(1586,3579091711206292111377),(1587,136353871487108),(1588,2576175537922622588514282166984740),(1589,1878069771338743868),(1593,1148541614467727495),(1596,1035946124077375622),(1597,63476640706446059509822717908278763528),(1598,10330568524684251570196),(1599,4612140935320093065245),(1600,1720444885033271343),(1601,1603336998922854436),(1602,1148541614937571536),(1603,120960709066900),(1604,120960708026389),(1605,1477224662940590105),(1606,14020088513049668231213),(1608,1477234009930588168),(1610,1333088032240377873),(1613,14508622630532926236950536),(1616,140203706269819),(1618,9298167939327006572692),(1619,995374690807808016),(1620,136354543149262),(1622,3579091739247529984008),(1623,3579091732649654616072),(1624,140203706310878),(1627,1117010918779699332),(1628,2951785314162053398536),(1630,15385147562958698979373),(1631,122058341326990),(1632,139104865722574),(1633,17181409329),(1634,8523242539399945330833),(1637,1711436584253612092),(1638,125358419640452),(1639,1711437685778587740),(1641,1026940575902449812),(1642,3800421130838347137049),(1643,122408425186410819356295234),(1644,119688342092277903713206338),(1645,14765236371),(1647,14508622639543973983731720),(1651,306258520033099793),(1657,14899372174),(1658,4686022490505775341609),(1661,38387896273767753061204000),(1663,1720444885033402462),(1669,1416263395848480098731970693015137576550760489),(1670,2072825),(1672,136903559970902),(1673,936845489248256133),(1678,37783433354953239218618397),(1679,37783433354953239218593817),(1680,1585320401456799761),(1683,4686036004056188289104),(1684,17114800353),(1688,1010273924621897149609019056194),(1690,2089209),(1691,1540298698834763798),(1694,17114833134),(1695,1116971878934913053),(1698,1035946125889290374),(1702,196819494387791),(1703,4058720595962860273696),(1705,10268868743),(1707,309514329740872988338164072470),(1708,140204377366732),(1710,9335178527112722612397),(1712,9408879905874562564238),(1713,17114603739),(1714,707149264204210309),(1715,8412152194057900466201),(1719,4612240021110173220910),(1720,12987070831176628543513),(1721,140748361277585),(1722,17114833053),(1723,202322018680940),(1727,56826646987983072070380302455355416580),(1728,17181810861),(1729,33249260510085932839911446),(1731,4686022493257306194000),(1732,2251609936497299083896645445173292),(1733,14765711556),(1734,1153061707238883485),(1735,103366576586897),(1737,7464194160325460987491691713216556),(1738,180324470562833),(1739,226504764604424),(1742,1603340847884836900),(1743,8228238735114278961292),(1744,4612122917624860639254),(1745,563003284903133216),(1746,1585335794820947993),(1747,14765670533),(1748,1657393387718156329),(1749,1071984270166999175),(1750,84628017354219986402648089),(1751,1261090910469521416),(1756,6936705441176021508236),(1757,1540282755445891091),(1759,140754603065569),(1760,1139548160517439645),(1761,4612140935322240581664),(1762,2924853),(1763,118211594543254),(1764,1855516035382657044),(1765,36875853429412795251048468),(1766,103915527094324),(1767,122059146576007),(1770,140752589668509),(1771,1724939137335443526),(1773,38388006945224995124125744),(1775,14899929286),(1776,122060220809351),(1778,14899929223),(1780,1040453574143393927),(1783,4058770140507771895876),(1788,1387141674270367764),(1793,123709152272532),(1798,1148538315932745878),(1799,140754602827983),(1802,138554371571901),(1807,463924094242054211),(1809,487301963791058876397327453678848872620036),(1812,118209782161543),(1813,2535563670948496279326199803977774),(1817,8301958157414907936913),(1818,139654017433777),(1819,34714098371530974360876913147404806476809793323014),(1820,2576128490155799620174094440783916),(1824,15237433991081979469849),(1825,46246946893726796719923236),(1827,14020088513049064284205),(1829,15385147558008279416877),(1830,16040902799),(1833,12987985061900783452168),(1834,93702598165064096694992915),(1836,13503584176538181550119),(1838,2068969201561778894193766430818310),(1839,1540353673946349590),(1844,138003474841748),(1845,1585320401456832529),(1846,163284859355184),(1847,140754602025055),(1848,4686022490505305563183),(1851,180333127737361),(1853,1148555359436914863),(1855,11363649245956488470569),(1856,202315508604967),(1858,7220787912409933663549492291813412),(1859,419245490366227133614272204014627229769734),(1860,2576128491667288936085707345477676),(1862,8486204919017993150497),(1863,124809335308436),(1864,1153061709319962812),(1865,9150409317159422599300),(1866,252559716987521837668862312452),(1867,12282380327),(1870,14093884489945752133694),(1871,202317522280496),(1873,262470492037476332790507159556),(1877,1067474069576982676),(1878,262472305979671133941301526556),(1879,119687567288493311217205314),(1880,130307229204685),(1882,11437373172956055117849),(1887,1477224662806372377),(1888,37782953658532082238308398),(1890,140204511797486),(1894,38387195256937462955900969),(1895,86321931665544),(1896,1477237308465479748),(1897,1391638675888308232),(1899,15237433991081509568537),(1900,1711436585126060123),(1901,12101424437709265641493),(1903,1062977070778040357),(1908,126045163959114853190877234),(1911,9445881522749135691999),(1912,139103322169540),(1913,14765711493),(1914,139103322169477),(1916,3800466180030907809814),(1918,1333091880732491801),(1921,33551491928950896100589612),(1925,15089828501747556081668),(1928,1711436585125765173),(1931,1720444885033345118),(1932,202317522141229),(1933,18135916674775919785852948),(1934,14647106646730057334788),(1935,17614340000011127101951973209923690502),(1937,140203706294494),(1938,262474118076930293647676858374),(1942,15237474527328594223145),(1944,14647106643980540108804),(1945,193520556818524),(1948,180326148710470),(1949,732949363068065805943653335046),(1953,126458266828934),(1956,7305658334849832984711),(1960,1720444882952626235),(1962,17114792161),(1963,232759023736076107084845989908),(1964,12618397156832027656231),(1965,1783483730447704105),(1966,1711436585126035507),(1968,18135842811238431282331656),(1969,11363433064927097757716),(1970,1477228511097069575),(1972,14161469606),(1973,124826092322162295106363431),(1976,1540145),(1977,84628386433217748785111057),(1978,12282282119),(1979,9335178526560819060884),(1986,1657385141381210181),(1989,9408965503957450809497),(1991,12282380311),(1994,76472675441733133644497041),(1997,136349105725449),(2000,10847144917140509089798),(2001,1022608294668062850242652594198),(2006,8191138089631076294806),(2007,14094969866804146307119),(2009,17181941917),(2011,136351724003460),(2012,9371990951566763212966),(2013,4058720597062371901472),(2014,1477234005500821509),(2020,7464236252402416874747738850803758),(2021,136349710737540),(2022,1117016417277452433),(2023,990895282651799685),(2024,84628386433217747979804692),(2025,136354543165644),(2027,69824827482120),(2033,4612140935872332218436),(2035,1612345298024587311),(2038,2951794321361308123144),(2039,1544778657351016455),(2042,1612358492500041815),(2045,419274401176599498545831742355587631128601),(2046,1603372184301789285),(2047,1396207697397170198),(2048,1135007721545826428),(2050,421971072473048145111643598972307040837654),(2051,3800466180031243804754),(2053,1585320401322582033),(2054,140754602959067),(2055,1040455772629491847),(2060,180877045629008),(2062,140201625510042),(2064,124828343131208804029096006),(2066,37480611392548597034950684),(2069,4058770138308480204832),(2072,117661570228367),(2076,1477234008789426193),(2078,3579091711206292094993),(2082,140754468225169),(2085,1261023840260243473),(2090,1148557008704086178),(2092,1860056472005361702),(2093,140749770711193),(2094,463918594066292761),(2099,12282175624),(2102,62871669742819887648219278),(2104,140753395024076),(2105,12282282137),(2109,9150274191577006022788),(2112,140752723566767),(2113,3578974621465345032200),(2116,123708950888593),(2117,3023159),(2118,66498188942740944655122576),(2120,15235211414),(2133,1139536614974398628),(2134,202315508588581),(2135,14905446626656480772125),(2139,125358352932996),(2142,1022608598670229528097451335705),(2146,12102523333613684621382),(2147,15089733919008555704326),(2148,13208364209366274596947),(2150,1044961022799651021),(2156,127005875388551),(2158,124825649622825273462874167),(2162,8781695141208057888974),(2163,21157382547478814623145992)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743045 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd5415c851317a1 0xc2c18481ed06a6 0x1e243e787fd0e4a 0x70c47b893708ca) (w 0xae6174892701ea 0x303c15080311181 0x8a42d38be103d2 0x53c19a89790462)) (q (w 0xae446d814d1852 0x135c26e84d3001a 0x12c11281e310be 0x12e0ec891b107e) (w 0x84c11890591261 0x12c4b28944829f 0x319c351404b83b2 0x11fc6f4887b035a))) (q (q (w 0x302c07087f083c7 0x10a42f88423112e 0x24c40f189270b8a 0x135426982e90442) (w 0x144c2a185410c72 0x136c66b86f919b2 0x137c42f893711ee 0x84446d40e18a12)) (q (w 0x137c42f80e10423 0x33fc0bc895081c3 0x1e2c4b689951616 0x2f20bcc6390f1a) (w 0x25da05ec6391ce2 0x19c29b853109a2 0x28bc3e641e383c6 0x24c478b80bd0ff2)))) (q (q (q (w 0x134c232854903c6 0x348440e84df10be 0x23dc26d84d502f2 0x26542c540bd926e) (w 0x2c411687e50592 0x29ec1a98b4f16b2 0x78e00682e300ce 0x249c0f185d31261)) (q (w 0x5e4690881d017a 0x136c47b893709a6 0x84426f885f09aa 0x2f626f885f01c2) (w 0x250a070c5e106cd 0xc49340bd817a 0x35cc6f4881d035a 0x23dc49b82211262))) (q (q (w 0x19bc34f80bd08fe 0x217c284820f107e 0x246c025894309be 0x78e00684d303b2) (w 0x6b444b85c5124d 0x1f240de805f043a 0x16540a684c90fd6 0x144c10781e311b6)) (q (w 0x24dc26985090a86 0x217c26a84db11ee 0x250c31c847f09be 0x12c337869f017a) (w 0x17e0ec891b107e 0x34840f1cd731039 0x20fc47b893702f2 0x1ebc103420f801a))))) (q (q (q (q (w 0x1ea432985cd0d76 0xb446c387ff0ff2 0x18e426a84db1e2e 0x66c0db421188ca) (w 0x38d41cb80b50337 0x1aa42ce8c870bfe 0x158411d83d70a6e 0x6b410889311bd2)) (q (w 0x11fc47b893709a6 0x137c42f8af50cde 0x2ac52140b5829a 0xd4c40e839714f6) (w 0x17140f3883111e6 0x134c0a680b5124e 0x236c00684df10be 0x135426d805f041e))) (q (q (w 0x2f44a184df10be 0x20fc025866f0d3e 0x6a02fc1d91236 0x2d623f8de910f6) (w 0x3c6c4b5835d1c71 0x259c0038c32817b 0x1b5436989ef12da 0x2f407784cd02c6)) (q (w 0xba431c85f11816 0x302c0b140bd8ebe 0xafa112c4cd0443 0x347e780990116) (w 0x2b940cc81a88543 0xae6006810702f6 0xaf640e8f9b14b9 0x10ec21a90190325)))) (q (q (q (w 0x24dc24d82a10a36 0x39a434442d191ee 0x40ac65785e1075a 0xb4440e8f9b038e) (w 0x45c4a285390542 0x135426d883f08ca 0x252c49385c500be 0x12c4a184df10be)) (q (w 0xb4626981d91236 0x319c00d8dcf1965 0xb441ebc5390446 0x137c42f805f128a) (w 0x76448d804b1286 0xd4c53d881c85a3 0x17140f3883111de 0xf5c004894b124e))) (q (q (w 0x134c4a1846507cb 0xb444a184df10be 0x12c02f8945107e 0x236a025c1d91236) (w 0x7ea02fc1d100f6 0x134203dc51d0a46 0x76623f84931bc2 0x7ee23f8da71695)) (q (w 0x196a14bc00d052d 0x239a168c7030eaa 0x12c293800d09a6 0x10a600688e68097) (w 0x124c6d3886f12d1 0x12c269843588fe 0x1aa41ed8cb68877 0x27a449383b71092)))))) (q (q (q (q (q (w 0x24c471488db05d2 0x40c09f83ad0036 0x124c6d3849101d6 0x10ec02584d308fe) (w 0x2aca025c04b010e 0x12c41d68509077e 0x11fc24880d5095e 0x246c41f885f0386)) (q (w 0x10ee3c68a7687b7 0x19e41464443854e 0x1ecc55286dd03b6 0x1e5c39887cf0ffa) (w 0x132653b87891a9e 0x3534781877d13ad 0x18f42e689f50f96 0x1e2c3c886110c76))) (q (q (w 0x29dc6d18a5314e6 0x146e47b893708ca 0x3d40e185e30991 0x14d462d44c988ca) (w 0x23dc49b84c88a83 0x24c40258541128a 0x268449e81be8993 0x5346148537096a)) (q (w 0x13b427f84c911b6 0x246c41f885f08fe 0x47c5ad41bf87b6 0x70c025846504ba) (w 0x13fc1e8847f01ea 0x20fc42f891b037e 0x1ad421d41bf87b6 0xf461af80f50386)))) (q (q (q (w 0x12c42f81bf1286 0x2a820dfc91b107e 0x3e6c0e3900b148a 0xc440a58235103a) (w 0xdf4025846515ca 0x1b0211ac91b0a06 0x6f463380990116 0x7a2188c2e30166)) (q (w 0x16bc0a682dd05ae 0x6fc11a883e87b7 0x25fc4cb8768846b 0x14342898e3913ae) (w 0x1b34693816b0b9a 0x23dc49b804b08ca 0x10ee49886391ce2 0x1c342668ae10441))) (q (q (w 0xd7436e82b7000a 0x294c3cb878b06ae 0x88631c846514ee 0xa8463382b90035) (w 0x13bc62583108573 0x207403382b90a02 0x19c0e3822080cf 0x20fc47b89370096)) (q (w 0x250c0df843b0b06 0x235a110c91b046a 0x29dc1a987910f96 0x12c00685390a36) (w 0xa8418884ee8573 0x71c40e853907ae 0x9ee13d8d928623 0x6fc49883110571))))) (q (q (q (q (w 0x20fc48d82351286 0x253a15cc221128a 0x1e5c6098dc30dba 0x2d403e900b124e) (w 0x12c29c822300ce 0xae41888945107e 0x6fc41f8221128a 0x19e48d82351286)) (q (w 0x6fc03383db11b5 0x2d65088df880cf 0x6fe1ab835d0e19 0x217c0e180f50d19) (w 0x19c48d883f0096 0x1a346448aa08443 0x140c14884650102 0x246c41f804b06fa))) (q (q (w 0x3d6a111c00d00ce 0x370c77e83ef1146 0xc14383896d145e 0x1e5c3c6878f06ae) (w 0x29dc5508a5301ee 0x119404089370d1a 0x2cc27788be846b 0xa460068a43018e)) (q (w 0x18e411a81c703c5 0x251411189430d3e 0x246c11080670096 0x22b20f1c00d107e) (w 0x3834493823d0a6a 0x2b7c08f804f1966 0x1c1c35d87a112da 0x1e5c3c683bf0dba)))) (q (q (q (w 0x2ac407580f701de 0x24dc025868d14ee 0xe42027c08111ee 0x2cc0dd81a70342) (w 0x207429c83e509de 0x35d44a1804f038e 0x246c41f846503c6 0x13e006822100ce)) (q (w 0x48c0de844d0969 0x2752033c5011896 0x251431c81a1816a 0xd7c41f80f50096) (w 0x78e027805f1286 0x354654862b0b1d 0x78c34a89b518e6 0x356027847f10be))) (q (q (w 0x3e820ecc07b03b1 0x263c1958d27008a 0x1bdc605845709a2 0x21fc0df8b150926) (w 0x24dc17480b5056e 0x171431c847f11ee 0x1fc435d87330fca 0x20fc0ec8927199e)) (q (w 0x78e025804f09ee 0x1ba419983471261 0x148c28e814f1e2e 0x17c4a181fb0a12) (w 0x53e4ca84f708fe 0x2c5424c8ef3216d 0x53c46d81e301d6 0x7644938ccf0fca))))))) (q (q (q (q (q (q (w 0x13dc02f89430096 0x255a0a7c0d5009e 0x13c0a789450a4a 0xd7c0d040d581aa) (w 0x53e31c804f0096 0x249c0f385c50e4d 0x53c42f84f703b2 0x13c02f89430096)) (q (w 0x3d4701885e829f 0x11fc41f814f01d6 0x23344a2414f809e 0x13e06a804f029e) (w 0x29f206ac00d0505 0x346e6414f801a 0x7660068b4e8343 0x30220f1c00d17c1))) (q (q (w 0x341d441fb801a 0x88e00683fe8443 0x363a11ec00d1441 0x346b94283801a) (w 0xc460068d8c8573 0xdb2199c00d0aa5 0x348224347801a 0xea60068fac86db)) (q (w 0x3e521edc00d20a9 0x3466243e5801a 0x10ee006886487ff 0x290a264c00d0b25) (w 0x345c6451d801a 0x150600688f48a6b 0x176a1b8c00d06e1 0x346dc4553801a)))) (q (q (q (w 0xafe00682be8adf 0x6620d3c00d034d 0x3409a4199801a 0xfe600683f8826b) (w 0x13a22c5c00d0c99 0x3421844e9801a 0x163e00687be8863 0x21422c9c00d11e1)) (q (w 0x3444c4595801a 0x176e00686428b5f 0x22a22f8c00d0dfd 0x3410c4601801a) (w 0x18ae006890a8433 0x67a006c00d0d85 0x10d443784ff0a6a 0x2c7474f4435809e))) (q (q (w 0x55a29ac5e30436 0x11fc6e38a1b09fe 0x190e027813b02af 0x13fc6698da7027d) (w 0x4ec23f8dc71436 0xb3435d8e86827f 0x3b3435e80710f6a 0xba40f38385181a)) (q (w 0x1c409f893080e3 0x249c02788f7126e 0x38a409f8c7880e3 0x13c321807111b6) (w 0x374845821c80e3 0x25144db852e81bb 0x217c327843500e2 0x67c081808c80e3))))) (q (q (q (q (w 0x4fe027813b02da 0x25fc2f6883d11b5 0x24c40e786cd1676 0x18e423288f7126e) (w 0x28543f2899513a2 0x13c48d894310be 0x28543f687cb1b52 0x217c48d84651286)) (q (w 0x25144c9804e833f 0x1c6038813f033e 0x13a09fc2e304c5 0x14d2038c0710686) (w 0x23e20cfc07f05a6 0xb420e7cc231aca 0xd0e6a787910bc2 0x286c23f80670b45))) (q (q (w 0x13c09d807102a6 0x19e0ed8710809f 0x2c72038c35f0b19 0x4ee11f82cd042e) (w 0x333210bc6931391 0x205c35b893d1a26 0x402c25685951096 0x21643c982cb0a12)) (q (w 0x1c43f78bad12e2 0x11fc31c8ccf0b8a 0x24d4499892108ca 0x13bc08e423f8002) (w 0x241a88ccd0602 0x121c7a183bf0a12 0x26545a48dc71432 0x9743c5811f13ea)))) (q (q (q (w 0x1f0c686800114ee 0x33a08ec46508fe 0x1adc49e8ccd1142 0x12b42ca884b1126) (w 0xb8c23f87c30002 0x216c2e98856819f 0x20642e9435190c6 0xc021c2c8151042)) (q (w 0x142429b816b09de 0x34341a88385019e 0xc9a180c4650f86 0x14dc29884ef19b6) (w 0x118c43082e3019e 0xe7418040cf9a1a 0x11943e18d0d019e 0x21ca067c1c3038e))) (q (q (w 0x33c08e4301829a 0x3c6415682d4823b 0x1a942f187191a9e 0x26543e5898302ea) (w 0x1bc03e87a113ea 0x2a843c6878b0f22 0x3bc23280cf0a96 0x3ac24a83ad01ee)) (q (w 0x11fc3e1823f023a 0x13c02580011a1a 0x20e43368842819f 0x1f0c06787671076) (w 0x33e02780011a1a 0x33e0678d35009d 0x25b43e585d104f5 0x1e441ab835d0f42)))))) (q (q (q (q (q (w 0x119453b8c130f1a 0x151208ec5c50aba 0x1d543cb8a9d0126 0x24e23286d90dba) (w 0x15120bac8490445 0xefc2848a9d1462 0x88e2328b491432 0x32b42848de50289)) (q (w 0x3ac43e8495075a 0x24c111811f02c2 0x8fe23f84650102 0x2040498daf0445) (w 0x205c34983848127 0x377c4c180cd194e 0x32b43a885090f42 0xd401d80091d7e))) (q (q (w 0x12544f08ccd075a 0x2e0407580f5038e 0x8fc2d4862d0126 0x204000846508fe) (w 0x1a4c45b40cd9a1a 0x5340ab42238002 0x335c08f8666829b 0xe1c3dd87111e86)) (q (w 0x1d9c10d80dd0496 0x20e436685e31076 0xc020abc4650002 0x55c416823f8002) (w 0x20e44218d270b9a 0x343442084650002 0x12c0678223019a 0x343402740cd809e)))) (q (q (q (w 0x333c4468d26819f 0x244c0abc5e30b8a 0x459e8915123e 0x33c69a891d0f86) (w 0x33e027804b019a 0x88e29286910159 0x224c3ce84d110f9 0x6944cf8de510aa)) (q (w 0x245c47282e90d72 0x23420d2c001122a 0x247448f81a5047e 0x1a7405641a59a1a) (w 0x1ec2798122815b 0x13c056807b8a46 0x313c35d8206815b 0x284c3d687f103c2))) (q (q (w 0x81e31c86b50cb2 0x3340d2833f0159 0x2692056c0cf009e 0x245448f891302ae) (w 0x16a4316869d0002 0x33c066804b015a 0x20b2056c04f0002 0x1fc40a387330626)) (q (w 0x18e4075865910fa 0x208c48e835f0e82 0x13dc27a811f077e 0x1ec2148a191bbe) (w 0x20e441a883b0ece 0x55c48e407b8002 0xcfc03d88370d2e 0x2b441c88351086))))) (q (q (q (q (w 0x406780cd0096 0x33443a804b809e 0x21c027804b0446 0xacc1c6404b809e) (w 0x335c22e86cc809f 0x34344a3407b8a1a 0x14246eb8f16815b 0x178c25884af077e)) (q (w 0x2284241830c819b 0x179c58087e50e3a 0x2c416485e10bf2 0xe5c1a981d9045a) (w 0x5e4690881d05c6 0x24dc47b82e90252 0x1b5c49885110a7e 0x3482067c04b121a))) (q (q (w 0xae4436881d0f16 0x137c42f80cf11b6 0x250c34f84d509b6 0x1b5c2888931009a) (w 0x12c48689450a7e 0x3ce475640cf907e 0x1c743a7899f028f 0x1c5459884b90a2e)) (q (w 0x23dc49885e3078a 0x243409482e9126e 0x10f471c41a58096 0x3f44dd871d0b9a) (w 0x3d426c84e1133e 0xf62111c2e90c72 0xb142ff82c7186e 0x88a11fc2a321ca)))) (q (q (q (w 0x75c4c0422386be 0x2e9c67387510f42 0x2434094881d1f36 0x3c920ebc5c50096) (w 0x1c743a7800700d6 0x261c53683870fca 0x3ab428a84bb051e 0x11a420983b30846)) (q (w 0xba431c881d03ae 0x12c48682230252 0x6942c188f7126e 0x24347cd8fd70b8a) (w 0x67426440078096 0x3044220859a83af 0x1614866840108e6 0x1b4c5ca424b8ac2))) (q (q (w 0x14247e986e310f2 0x4a47cd824b0aa2 0x92e49c80c30036 0x2bc290823f1555) (w 0x6c119824b05c6 0x69406185610b42 0x88c42f84d31272 0x251448d805f1286)) (q (w 0x23dc49b804b121a 0x41c0bd8e328187 0x2172057c0af0fd2 0x300405783fb0902) (w 0x134c00382e30542 0x17c4a1822310be 0x24dc025890d1236 0x20fc061892711ee)))))))) (q (q (q (q (q (q (q (w 0x19e2003c945019e 0xf1440e8193157e 0x2be025890d1262 0x178c4fa88c72041) (w 0x107c49140c3878a 0x1d0c4cf8ae705da 0x51c083c4e10ebe 0x145c061871d0e9e)) (q (w 0x24c41e287150972 0x12c486893711ee 0x8c43224147928a 0x17c4a1814710f6) (w 0x3620a3c5651236 0x3ee42cb82750bf2 0x3662b085a10462 0x51e0678147107d))) (q (q (w 0x2c0c7888faf1171 0x1f943cf87c50ff6 0x30c25c85170f62 0x18e438a8ff50aba) (w 0x1c845ac41a58b8a 0x98a125c35f133e 0xec01a81af071e 0x164c26884970082)) (q (w 0xb9c7db824b10be 0x3dd41978f69066a 0x251441f805f1286 0x572020c231124e) (w 0x92e40e8f9b0382 0x249c0d280411261 0x250c00388db028e 0x23dc067891b00be)))) (q (q (q (w 0x134c4868945126e 0x1b5c48d40078096 0x2434026805f1262 0x60c47c40cf8096) (w 0x6e400e80ab0fd2 0x47c78581bd2112 0x23640b0414791ee 0x138405783f5028e)) (q (w 0xf1449b88f701ea 0x51e025890d1262 0x105c20790191e71 0x257c758842e834b) (w 0x2bc0a383b708de 0x134c49b88f71d5a 0x142425c81a51236 0x1b5c2f183c50e2a))) (q (q (w 0x33c4a18fd71262 0x20fc040804b121a 0x2ac0cd8396815f 0xbe440e8493183e) (w 0x431c19b903d0c52 0x236c022823b0292 0x336c49c820f11f2 0x137c34f83f510be)) (q (w 0x14fc28884d509b6 0x3f5c269893711ee 0x24344a280cf1286 0x51e41f80810096) (w 0x1aec4b68f110021 0x3afc3ac87510e9e 0x66e20b8413081e 0x1d8401e874d037d))))) (q (q (q (q (w 0xe241c387330d76 0x13f414787770ede 0x66c75685150976 0x18e417481290446) (w 0x3d9201ec0811fae 0x79420f8a870eaa 0x58445382ed0db2 0xd7c07a808104de)) (q (w 0x287479d41a58e86 0x49c78581e515ce 0x1d7c1fa86f7034a 0x83e04084d909c2) (w 0x3f4c53d8fb71879 0x195c1a982759f9e 0x2d343a8881d12da 0x105c209840f07d6))) (q (q (w 0x251431c84d30816 0x4c3ae427b91b6 0x2c6c175889f0c3a 0x1fec3918b0b12a2) (w 0x17ac16887ed0ee6 0xb4c23489ff0bc2 0x160c01e86390102 0xda43158fb68027)) (q (w 0x1fa413a80b32112 0x27410c84d08547 0x20747e682a310f2 0x145425b84d30026) (w 0x217c13d8ead0976 0x83c48d856111b6 0x3f5c2b28583007a 0x12c4868081128a)))) (q (q (q (w 0x2bc0a388f7126e 0x1c4a280cf1286 0x136c6854013907e 0xf631c851109aa) (w 0x3f3c13a809d0be1 0x20740a3cfcd015f 0x9ec75684b70916 0xd7442f803d1236)) (q (w 0x28dc46d835306ae 0x79c00c85c51062 0x250c7eb8013124e 0x23dc0038081019e) (w 0x24344a2883f126e 0x3eda003c4d30096 0xb741d480d5147a 0x37ba009c1d90722))) (q (q (w 0x93a00cc413081e 0x79e31c83cb0a2e 0x3ad4107c72d17dd 0x6620b80188433) (w 0x33e4a280cf1285 0x29fc3e28f851da1 0x93e23087b313ea 0x1d2c2c08ffb0395)) (q (w 0x19cc75a88db01b2 0x251449b88f70bd6 0x29a213ac04b121a 0x16046ca86070b42) (w 0x28bc3f8870708d2 0x15843f687cb0fd6 0x6940f28f0a84f7 0x6963a581cb15ce)))))) (q (q (q (q (q (w 0x8c266805316e5 0x4a41c4832b1caa 0x69406c88db05d2 0x23dc13a8bef04f6) (w 0x12c4988945121a 0x1aec38386dd0e66 0x28bc3f289950fe2 0x1bdc3f687cb0fd6)) (q (w 0xe2a029c9270e86 0x35fc07b8df9113e 0x1c2c39e8c8112a2 0x1fc435d805304eb) (w 0x1d7c1fa899512c2 0x24dc47b870b0dda 0x24344a287e5087a 0x128c0b040538096))) (q (q (w 0x1ac0c990c704f7 0x243447b80bb00fa 0x28bc3f886dd0096 0x2cc83640bb8fd6) (w 0x32a42a784f309ee 0xb8c02083910732 0x2f407e81ca8083 0x2ec40e804111b6)) (q (w 0x1fc435d82751062 0x100c48d899512c2 0x1bb41fa87ef0f26 0x10f449b88f70e16) (w 0x18e400386590fca 0x12c486883f128a 0x14c06785c50aca 0x1e4c201883f1262)))) (q (q (q (w 0x33c31c86590fde 0x12c4868007128a 0x1f8c435816280a7 0x322c6d483c70946) (w 0x236c06c80810b02 0x3ebc30386731d6a 0x172c31c893711ee 0x12c486894508c2)) (q (w 0x236c09486e28177 0x251448685a101b2 0x1cc0ad88da817b 0x1c4427b89010672) (w 0x3ac07a86ad10be 0xf1c3f183ad0762 0x322c6d48ebf077e 0x2ec2f08dbb017a))) (q (q (w 0x24dc47b8faf0c0e 0x1aec38386dd0e66 0x1f944ca89610fe2 0x1fb43e587eb145e) (w 0x1fbc3c984031236 0x24344a286390cb2 0x158423085cb0096 0x1a2c05a40bb924e)) (q (w 0xb54020871911b6 0xfac145881d00de 0x3ebc5d687dd1b2a 0x2ec2b283af15a2) (w 0x23dc02985cb08c2 0x1f944ca883f1262 0x1f2c3f587a3145e 0x1e4c201891b0fda))))) (q (q (q (q (w 0x33c31c86590fde 0x12c4868007128a 0xe241078c628083 0x236c02282e90252) (w 0x243443d80d90036 0x25142f589310096 0xe2410a872880a7 0xfaa037c2cd0252)) (q (w 0x1c1c5178259083e 0x2ee30687d10f92 0x11a4057c0af1039 0x1bc46d80bb08ae) (w 0x2b940298081059a 0x17ac37b874309ee 0x1444744875f1236 0x243449b88f70a2e))) (q (q (w 0x14e493804b128a 0xac422d83831fad 0x1f8432a8e390712 0x236c3f287c50252) (w 0x24dc47b80d9017a 0x12c4a28639121a 0x11a423281a48177 0x1ffc4ff86dd0d76)) (q (w 0x17ac64082cd0dda 0x275c3af870b07ea 0x14c05d80811fae 0x2514486893711ee) (w 0x14e493804b1262 0x3a2471c85eb0431 0x2ee1ae83570a2e 0xd741ab835300a5)))) (q (q (q (w 0x1c41f835f10be 0xc0a029c041019e 0x1fb44ca843d0f96 0x14c2e28b090fca) (w 0x1c486893711ee 0xd5c02589450c72 0x14e067804106ba 0x1c14792804509a1)) (q (w 0xba409482b70656 0x168406c8a3b11b6 0x193c025890d126e 0xd741ab89450c72) (w 0x15841af885f09ee 0x35c11340bd9262 0x17845438fcf0b3a 0xefc1e383b1103a))) (q (q (w 0x3afc2c0899d11b6 0x2f400885cf1916 0xd5c1a9893711ee 0x1f94230840b07da) (w 0x1fc435d87070e66 0x1fb43e587eb145e 0x1e4c201891b09ee 0x18e42e586550fde)) (q (w 0x217c025890d128a 0x20fc498856106be 0x1eaa05ec0cf000e 0x2eb47d78d950fba) (w 0x1f2c05e8927075e 0x1fb44ca8a2f0f46 0x118432a87e50fd6 0x1c49b80530b96))))))) (q (q (q (q (q (q (w 0xd5c41f89450c72 0x106067804106ba 0x1a940b981eb15cd 0xe2c58d873b0dbe) (w 0x32041a08129024e 0x1cd427e8dbb12a2 0x1f9435d8961132a 0x18e449b88f70fe2)) (q (w 0x12c486847b0a2a 0x1dbc77481be80a7 0x4a43f084fd0712 0x11ec28a863905d2) (w 0x25446408b1a817b 0x51a06bc515132a 0x12dc2c0881d09ee 0x1e2c3e284031236))) (q (q (w 0x36406b86fd0e9e 0xd7c42f80bd11b6 0x1964723892706a6 0x24dc0298ccf0ed2) (w 0x33c31c8007107e 0x243402089451262 0xcd446d40418096 0x2eec08f81290426)) (q (w 0x19643f289f51662 0x24341e285e30c72 0x118469340538096 0x18e473880bb1d82) (w 0x2f61ab85170a2a 0xb345e28457015d 0xaac00980810276 0x246c27b87150a12)))) (q (q (q (w 0x118437040af8dae 0x18e44eb8b1b1d82 0x2434057883e81af 0x2f446d80d70096) (w 0xd7c1ab835d10be 0x145428b805306a6 0x243449b88f70e2a 0x1c020883f0096)) (q (w 0x34f2003c945019e 0x26442e18c5b186a 0x35d442f81c309a6 0x10602f891b08ca) (w 0x104557836d1f35 0x246c1e281c308ca 0x35d402f893110be 0x24344a189b7009a))) (q (q (w 0x20fc02580070cde 0x431c266871e8083 0x3abc2b683f501de 0x4a4232854315ae) (w 0x1a1c2fb81d8809b 0x132029c6950bb6 0x12c486893711ee 0x2f6029885e815f)) (q (w 0x249c2e2883101fa 0x1a145f886210f32 0x246c34a889d201a 0x142446d8931015e) (w 0x150c00a8eae815f 0x66c05e891a802b 0x142405784db09c2 0x243446d8931126e))))) (q (q (q (q (w 0x99c29440af8096 0x258476b87cb0db6 0x1c74391872512ce 0x2f60948df91376) (w 0xf1c3dc89631545 0x2b5c0ac853c819f 0xeb406790c707ea 0x4a405e80eb0932)) (q (w 0x134c49b88f708ca 0x12c486883f11b6 0x2f422b8016819f 0x243446d88f701ea) (w 0x3fbc86340d78096 0x116c3c284ab017a 0x35c75684e30782 0x4a4269893711ee))) (q (q (w 0x246c025890d11b6 0x20fc00380cf017b 0x31f436d86b2819f 0x24e400d8045218e) (w 0x4a429e83f519b6 0x116c5f440d78102 0x217c06b8ead0782 0x204418826f124e)) (q (w 0x19bc49b88f7019e 0xba42698041000e 0x243441f88db0252 0x1a5445840cf8096) (w 0x102c26d891b01af 0x10400380af019e 0x4012057c83f1262 0x12067c12905d2)))) (q (q (q (w 0x1cc436d80150e96 0x150c28783f5019e 0xd741ab812909b6 0x1421d891a800b) (w 0x19bc486893711ee 0x12c46d883f000e 0x104057835f10be 0x1dd4011854c800b)) (q (w 0x1cac39889ef0db6 0x136c011c0cf002b 0x3f61ae812905d2 0x8e09482e90045) (w 0x1a54011840b1161 0xd7400280fd1236 0x24dc47b88db015e 0x12c003866f121a))) (q (q (w 0x164988041107e 0x8c400985f7134d 0x1d543e5855e8047 0x1d2c36a86d90e06) (w 0x143c42f83f50046 0x23dc26d84df0a86 0x20fc025890d126e 0xc8426980070cde)) (q (w 0x18c07040af8a12 0x249c26883ad1346 0x168419a84930922 0x3142d686270c52) (w 0x26342dd40638462 0x6c5c190d90fd2 0x158449c867b15ea 0x217c0318831124e)))))) (q (q (q (q (q (w 0x134c025846509be 0x3d5448d4063800e 0x1c020806301c3 0xeb40e38cae80c7) (w 0x23ac248881d1f36 0x167207ec0c50c52 0xe5c580867f00b2 0x14740de829d0c4e)) (q (w 0x2ac7db823b21b2 0x1b2a0a3cfcf14f6 0x51c40e88f3060a 0x14fc23280af01fa) (w 0xd4c269883f000e 0x2be1af885f0ca6 0x217c05782971235 0x104002806306be))) (q (q (w 0x249a002c0071262 0x37e458180eb10f2 0xe5c2da8d7680c7 0x18c1a983570ca6) (w 0x3ad458582b31162 0x1ccc35d896d0f96 0x129c3bb876f0ee6 0x236c174812914da)) (q (w 0x24c4337804b121a 0x134473440638d2a 0x5c311841b21b2 0x2be34a88b116a2) (w 0x12ec48d885f00c6 0x135426c863b0972 0x10441f800507e2 0x1626980071262)))) (q (q (q (w 0x3e6c2aa900d01a5 0x243409482e904de 0x375442f40638096 0x1784146406380c6) (w 0x18f419586891d02 0x71c39587c70c6e 0xba478d86b5016a 0x1fa2069c4650252)) (q (w 0x7642fa81af084e 0x12644c58e7b0d12 0x1d4476d415b8cf6 0xa942ac8a53075a) (w 0x17d434486210c6e 0x1194075815b09de 0x142446d83d110be 0x1ad42c880d282e7))) (q (q (w 0x243449b850902e6 0x13a069c8db0096 0x392c7208ed70ed2 0x15143c6878b12da) (w 0x24dc48d846501a6 0x24c402080070cde 0x20fc46d82e9000a 0x32a2027c04b121a)) (q (w 0x1dbc69b40d3913a 0x5ce09486b5016a 0x1fac4b087a3073d 0x249c2e2865d0fca) (w 0x5cc07580f717ce 0x34c03185090a3e 0x1c49b804f0d2a 0x4a400289310082))))) (q (q (q (q (w 0x12c486883f11b6 0x17d448c86c8809f 0x53c06a86891512 0xb8c16c80690552) (w 0xc2c63e816103be 0xa0a031c12905d2 0x34e27785f5135a 0x207403180eb02b6)) (q (w 0x1cc44f786db116a 0x24dc48d80cf0e56 0x236c09480070cde 0xd4c025890d107e) (w 0x1041af885f06ba 0x27bc00840638a12 0x14c63e86d50da6 0x236c025890d126e))) (q (q (w 0x6bc21088b080a7 0x14e642805301d6 0x1424031869509ee 0xd5c1a9883f000e) (w 0x18e020835f10be 0xd743cb8733019d 0x14c296800682e7 0x3ccc48d869509ee)) (q (w 0x19bc49b806302e6 0x236c0028931000e 0xd4c025890d107e 0x13c1af885f06ae) (w 0x764475404f8082 0x9ec54e405385b2 0x217c40e80530102 0x1d443c68d712016)))) (q (q (q (w 0x243423286b50daa 0xeec49340538096 0x2e0c06288f91062 0x1a246588623054a) (w 0x2bd40ad84ef0bea 0x14c07580f510be 0x1424003883f1236 0x18843cc892680a7)) (q (w 0x227445986851062 0x24c402986951ac6 0x13ba029c509000e 0x8c401189a70bea) (w 0x18e06981468047 0xb4c11a86511559 0x8c031881d038e 0x20fc003891b08ca))) (q (q (w 0xd7c42f83530a12 0x14c1af885f12ae 0x8e00389310a12 0x129c08f855f0811) (w 0x28bc3e586590c26 0x1e44383896d12c2 0x1e5c3c6878b0f1e 0x24dc47b84650a8a)) (q (w 0x19bc41f804b121a 0x1c0708321000e 0x13bc5a0819280a7 0x31407e862711d6) (w 0x1f2c2af84650462 0x1e3c3c88707145e 0x11942a287970f1a 0x243449b88f71236))))))))) (q (q (q (q (q (q (q (w 0x20fc02580070cde 0xd7c42f83530642 0x13dc057406380a6 0x14c1af885f00c6) (w 0x13c00389310046 0x132002c0050082 0x143c28584db1c56 0x1acc3ba84048047)) (q (w 0x1d42026c129016a 0xfd41f485cb18d6 0x146c02690c702b2 0xf341e2893711ee) (w 0x13e232804b121a 0x1cc44b687751501 0xd740678ec10e56 0x143c011804f06ae))) (q (q (w 0x4a449b88f70a16 0x24341e28cd5043e 0x67421b404f8096 0x5441cb8193114a) (w 0x6ec16b874f01c6 0x39342fe8b31140a 0x5c6df8e0f0bc2 0xf142c180410c9e)) (q (w 0x20fc46d905d0252 0x1a54025890d000a 0x134c00bc0071236 0x1446d804f0a12) (w 0x20fc003866f0082 0x13427b888a80a7 0x24341e28937002e 0x13c48d85090096)))) (q (q (q (w 0x19bc020800511b6 0x136029883f000e 0xd7c42f84f7002d 0x1424027891b009a) (w 0x20fc02080070cde 0x1aca00bc8db000a 0x119477c83e902b2 0x2f2026c129078a)) (q (w 0x197432b8f39097a 0xd4c6fc80ef105e 0x13448d8695072e 0x25b43aa819305c6) (w 0x1dbc3b987750d76 0x23dc00b879b0eee 0x104003866f126e 0x417409482e9078a))) (q (q (w 0x236c025890d079a 0x146a00bc005107e 0x5fa027c4df0386 0x14e7cd80810542) (w 0x3ac598898b13a5 0x14c1f48b550e9e 0xf142c184d30a86 0x344a029c50908ca)) (q (w 0x2cc0d380cb0576 0x1ba408b809907ee 0x4a031c67b02fe 0x14c331811f1792) (w 0x2abc36e879109a6 0x64c0e387590eaa 0x23dc031881d1f36 0x11941e28583126e))))) (q (q (q (q (w 0x12c486891b0a12 0x13e1af804e8027 0x3564475809d057d 0x3ccc03188a109a6) (w 0x1d543c5881d153a 0x3be43b98961038e 0x246c1e285830f36 0xaf2029caf5121a)) (q (w 0xcda04cc81d038e 0x17c45eb841b0b76 0x13bc374809d0036 0x47c29d8d590522) (w 0x2bd433d805300c6 0x246c04c8583000e 0x20fc025890d078a 0x246c027885f0026))) (q (q (w 0x612009c007107e 0x358c50281bb0286 0x375434a86850c96 0x1a542c186871c9a) (w 0x1c02080050026 0x104009852d002e 0x160038017000a 0x1e1a003c561138d)) (q (w 0x4e23d8ccb14d6 0x5e45a894d1a41 0x2da020c1d90721 0x27d4711404f8c4e) (w 0x1b4c30c81e503c2 0x70433c87791ec2 0x14e1af80f50102 0xc1c23e8e5d1121)))) (q (q (q (w 0x129c46d85eb0612 0x258443685e71312 0xf1c3cb878b0d76 0x14444988aeb0a92) (w 0x243447b89450dae 0xe52031c4650096 0x2661cc82d703c6 0x250c031809d8d1e)) (q (w 0x307c0f1839080c7 0x1c347d18339046e 0x78454388db0b02 0x11f43558927004e) (w 0x17ac4928309060e 0x1f2c4c484a7140e 0x25844ca85e7145e 0x1e4439987070d76))) (q (q (w 0xf1c3cb878b0f1e 0x14444988aeb0a92 0x24dc47b89450dae 0x1194025890d1286) (w 0x2de2848c5a815f 0x2dc77c8c051261 0x250c03180af0d1e 0x6a031c04b121a)) (q (w 0x8b411980d50302 0x21ec2b0859b1596 0x7c41cf40af8b42 0x24dc0ef80af124e) (w 0x59a05bc04b121a 0x2bc2cd8fcb04b6 0x249a057c5a110f6 0x39dc53740bd9d0a)))))) (q (q (q (q (q (w 0x42441c8881d06ce 0x78c09c83ff0faa 0x179c7d185e1046e 0x2512062c943128a) (w 0x3722065c511013a 0x33e17485a10dc6 0x17ac30b80b71d09 0x13f425380730bc2)) (q (w 0x25844ca85e70f4a 0x249c184871d0e46 0x1b5c49888f7019e 0xf041df82e9128a) (w 0x4232067c04b121a 0x207424b885f012a 0x23c269818f0906 0x1e2c0b38403011a))) (q (q (w 0x15843718fcb03fa 0x250c00285a110f6 0x12c48686d71262 0x371452b409581d6) (w 0x3a5479281f103de 0x1cc2f588c30c2e 0x224427e84a7108e 0x34e4b089950bce)) (q (w 0xe241c38f2514d9 0xe7c07d898508fa 0x100c01381ed031e 0x1c743c5879f060e) (w 0x33c04a892701a6 0x24dc47b83c1078e 0x144a180cb02a6 0x12c48689450dae)))) (q (q (q (w 0x12478f402785d2 0x25449383e9060e 0xe241c3832b0612 0x261439986bb0eaa) (w 0x9c25587770ee6 0x32c232893705d2 0x24344a286d71286 0x8c483940278096)) (q (w 0x24c4002802711b6 0x12c48689450dae 0x40c119801a804f 0x21ec2d080af0b36) (w 0x250c04e80268093 0x28942269030804f 0x9e0138062812b 0x2244423807314f1))) (q (q (w 0x7946e48961132a 0x2be28882e903c2 0x2ffc16784131c71 0x173c471807904b2) (w 0xca427e80730806 0x1c0c3aa87cb0f26 0x1c944b38961132a 0x2bc187871d0e46)) (q (w 0x33e28882e90782 0x1ddc35d80af061d 0x2be28880cf0956 0xf947e582391e91) (w 0x217c1be810b14f6 0x100c40e84d3031e 0x1d3c3c587c50b02 0x3ef2067c0eb0dfa))))) (q (q (q (q (w 0x1f2c2e788e300f2 0x1aac52b87230eaa 0xca427e884700e6 0x33c4b38961132a) (w 0x34e1df83c1078e 0xb9473f86e30e39 0x34c00240e3924e 0x14441748a711262)) (q (w 0x12c4868943015e 0x217a069c8f7126e 0x20740c78fcb0ef6 0x33c2c08403012a) (w 0x1c1c3aa87cb0f16 0x12ac3bb877312c2 0x29c4498800501a6 0x2bc288866f05d2))) (q (q (w 0x12c48689430a7e 0x144407188f7126e 0x24341748a711262 0xf6c1ca40af8096) (w 0x24c40578945136e 0x24344a182e914e2 0x9e01380630096 0x307c1b881c510bd)) (q (w 0xdec31183910536 0x1f5411b833104f2 0x251419a86d71262 0x9c46d823d0272) (w 0x12c4a18005121a 0x1b140b7402780c6 0x90419a406382da 0xba410d8ace815f)))) (q (q (q (w 0x28544b78f32819f 0x164c42f40d389be 0x38e288869f01a6 0x12c486864f0cde) (w 0x132c0dd40fb8a7e 0x141c2158e4d0fd2 0x20142bc8e8f1962 0x10e10183bb0086)) (q (w 0x157412184eb101d 0x10c49385a70b8a 0x14fc00280090222 0x10e42f89310c9e) (w 0x20740e281950829 0x40c0b8801b0156 0x59c0dc81bd01d6 0x217c26f80431f96))) (q (q (w 0x8b46b04043800a 0xb7406a40fd85ae 0x5f407e8041022f 0x18c00240fd8362) (w 0x71431b8a52828f 0x25ec42f868909be 0x20740dc81bd02f6 0x2342a3808f0262)) (q (w 0x14242328147000a 0x9c098c0fb128a 0x5dc2f28a5882b3 0x3f2a0b6c60f0c1a) (w 0x5b405f881d0542 0x137c42f810d02ce 0x151403484d309b6 0x1d543e5878b07d2))))))) (q (q (q (q (q (q (w 0xf143cd877312c2 0x24dc47b89311df2 0x2434232881f000a 0x34dc32c40bf8096) (w 0x1e343c5896d12c2 0x40743f4416d9e66 0xdc0d481d90142 0x3a201bc0fd1f96)) (q (w 0x5ec0ec81b7009e 0x59c046848315ca 0x434025867b006e 0x137c42f8037800a) (w 0x243405f816d09a6 0x56407d89450096 0xde44ae404f804e 0x120c57284970352))) (q (q (w 0x266c6d440bf82f6 0x93463440e99616 0x17a41e08fd716ce 0x207c26d80e91c72) (w 0x144431c828f02da 0xd0c20a40fb88ca 0x119403f82d3038a 0x566086815a81fb)) (q (w 0x295c123824905a1 0x1fb439986bb0656 0x1a2431b86590fe2 0x3ec46d415b85d2) (w 0x24344a2893711ee 0x416c0ec41738096 0x217c0b9817f872a 0x251434f851101a6)))) (q (q (q (w 0x12c486864f000a 0x33c46d41738a7e 0x2434498805d078a 0xe6202ec0050096) (w 0x120c06480e70cfa 0x3f2c47c81bd0372 0x3f440e80830112 0x20c4493856102b6)) (q (w 0x137c00284650642 0x132c24b40c990be 0xc401a86291342 0x27ac00d83310372) (w 0x32446d82fb0272 0x14284805d028e 0xc6027802702e6 0x39ec0ec8b9301a9))) (q (q (w 0x32624b8e690c52 0x134c27785f502b5 0x3f2c1dd81d50192 0x249c2b0810d02ce) (w 0x1194002805d1062 0x4e476740cf82e6 0x33e00280cf11b6 0x28bc1f583ad0549)) (q (w 0x1a2431b86590fd6 0x56426984ef0bea 0x51e0348465021a 0x142402e8031019e) (w 0x9c0278173000a 0x367c0508fca8063 0x5cc06781671ab2 0x51c02e40a1800a))))) (q (q (q (q (w 0x1e6a067c173000a 0x56e48683c515fa 0x1d843e58d6f0c0d 0x1dbc3b982151cb2) (w 0x125c23c84a714da 0x20c4493875d076e 0x12c48688f705d2 0xde405141818f82)) (q (w 0x60446d81390faa 0x356429d815b1262 0x1a429e870f019e 0x137c42f810d0142) (w 0x207c0b684d309b6 0x1449b88f70062 0x19bc232804b121a 0x9e013804f02e6))) (q (q (w 0x2cb2018c09d1285 0x17e40de81b7099e 0x15840f18661058e 0x38d42298260809f) (w 0x12404c804f0722 0x2fe2027c5a1012a 0x265452b869b00e6 0x1e2c39986bb005a)) (q (w 0x1b5c73587970f1a 0x2660478a22812b 0xaac04c80951039 0x24dc47b839103c6) (w 0x250c065853f023e 0x24340968031128a 0x1c4204ac0050096 0x17ac356860f0b92)))) (q (q (q (w 0x1e447dd802d0f96 0x39ac0e283390f1a 0xb5c16e881d01aa 0x24dc47b82cb05c6) (w 0x217c04a802d88ca 0x249c096812b0196 0x251436b8931009e 0x47c4a1890d0062)) (q (w 0x25602580050a7e 0x2b9404cc08d02cd 0x2541be8503021a 0x2564a1811f000a) (w 0x24c404a840911b5 0xc44a2811f0dae 0x256013804b121a 0x193c29f80e31289))) (q (q (w 0x2aba04ec04b121a 0x10c034808f1a7e 0x1194002885f09be 0x142449883c5013a) (w 0x3b3a021c04b121a 0x6e4021817b011a 0x401a021c0050a12 0x2862328545149e)) (q (w 0x59c046808f017d 0x134c26f885f021a 0x10c050408f800a 0x12c486808f1262) (w 0x28e09880948087 0x6c29981830371 0x3cc4119801d165a 0x15842d0875f0b32)))))) (q (q (q (q (q (w 0x129449383bf0782 0x170c2e285cb0502 0x196432e86370c26 0x1e343c5896d12c2) (w 0x10c051881f0a8a 0x24dc47b8465013a 0xc8408f8095011e 0x10e025890d004e)) (q (w 0x28419885091499 0x23c025890d013a 0x10c46d84091262 0x10e04a8027023e) (w 0x1d142e18c3b1699 0xe41dd86a1104e 0x17640524039803a 0xbbc2de40958bae))) (q (q (w 0x2d341428751082e 0x39a41d6895d17fe 0x249c01c80951b82 0x23dc40e807f0006) (w 0x10c06e812d0256 0x4340d58171035e 0xdf4002890d004e 0x28e4a1804b0a06)) (q (w 0x125426983ad1959 0x22411040bf8926 0x3bbc5da40838106 0x1fda065c68f104a) (w 0x1b944a880db05de 0x33e1fa8e3913ae 0x3f5c06785cb1bb5 0x144440f807f05a6)))) (q (q (q (w 0x1e47eb40db88ca 0x136c37580cf0d4a 0x4ac2a4827f0392 0x33e2888465025a) (w 0x5e44b684db0cb1 0x3a406d80cf0f1a 0x18e406e80d3103e 0x732067c4650a22)) (q (w 0x96471b82150c7a 0x1c1c35d896d04ae 0x40e43ac87510e66 0x4ac174850f0946) (w 0x36e169807f025a 0x15f400d81831319 0x32c452b81df15b6 0x24c42d58e4d0fae))) (q (q (w 0x1292071c831124e 0x184c2e586af06ca 0x258432c865d01f2 0x1e343c5896d054e) (w 0x119440f84df1e66 0xf147968d968263 0x7320adc46700fe 0x31ea0b8ca5700e6)) (q (w 0x1c7439189950e06 0x1e40f280f9061e 0x137426b875f1e62 0x2b940e741738a22) (w 0x47c1be810d0146 0x134c00280271286 0x1c741268a568147 0x5e621e8fd716ce))))) (q (q (q (q (w 0x3e41678ed31ec5 0x3cc4388807903ca 0x5cc3af870f0c82 0x217c26e84d702f2) (w 0x9c49b88f70146 0x10c06e804b121a 0x1aec4ca81708147 0x3ccc3cb878b0e66)) (q (w 0x24dc28880dd0146 0x2434013812b0086 0xc60f40a38096 0xe641ca892706d6) (w 0x28c4a289b70196 0x250c0218027023e 0xdec4cc83308147 0x251436b89310faa))) (q (q (w 0x5c608f804b121a 0x5ce19889a108a1 0x5c466084ed0a06 0x1f5447e4179823e) (w 0x236c0bc87091056 0x9c08f89430146 0x9543c18df88147 0xfa43ac87070d76)) (q (w 0x5e609683c50436 0x1c1c51785f70cb5 0x6bc3e887c903b2 0x82c2e188050c1e) (w 0x20c40e847505a6 0x35641db84970906 0x5e4498856102b2 0x217c086816700d2)))) (q (q (q (w 0x47c0a984d309be 0x1432784650a7e 0x12c4868831124e 0x2ac14e80e28107) (w 0x36c0dc81bd103a 0x24c41e280a10a12 0x243408f893711ee 0x18543a840db8096)) (q (w 0x1d0c79890c503ca 0x1fa2071c4a31d5e 0x38c205800f14ca 0x20740dc829d01ce) (w 0x23dc09880fd0a12 0xc84232811f126e 0x249c2b0812d0256 0x3e025890d1062))) (q (w 0x1e3435a87830c29 0x59c0a385091e66 0x36c007885f021a 0x14096811f02a6) (w 0x2514041804b121a 0x54c49b88f7019e 0x24340218027000a 0x7c0a30096))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,74957127495289302143016977),(2,16644243509),(3,1062976521021718568),(5,15302025268),(6,1153061707843354796),(7,1116946037928812597),(8,68627642574071256218709179482255990809),(9,37782732320128344095424534),(10,423328878627360956931023154373296054804502),(11,436900842579345425),(12,495451490925387853),(13,9798992004),(15,15503990999),(16,17047003262),(17,170158797699042350139414869311316335902745),(19,1116946037928796182),(22,337589519731093809890972750213740616630278),(23,62871669684270893469147278),(24,140204376555560),(27,77078171625945640563286056),(28,23112548375099856758921342019763660444816027820038),(30,1416267479236883157422079515637819905071743017),(31,4686036001307274756156),(32,11812585629),(36,626472622060909162614827982888),(37,1761333),(38,4772805943888830120840010862317085924935507993),(39,42208120929888886238562203736799887400),(40,124832438024648248009343016),(41,20771337624594104321027447417139830801),(46,77078171621443133468123158),(47,16980574433),(49,16644251784),(50,4686036001307275018300),(51,1000371008844328908163721314348),(53,180325745565703),(54,100615582810257),(55,4685864838129531559961),(56,37783433305404294717218841),(57,1720444882952609847),(58,18135842833758628912242693),(61,8276225888109709627214242360582210),(66,79723788034088),(67,2039961),(69,79723788017704),(70,84122438541352),(71,74958935402332407674085416),(72,648593671881523241),(73,7932536851439248678932),(74,9335119980312466137220),(75,24696938593),(76,689133216293077032),(78,9372062950878026833960),(80,37782732329137192953372732),(81,1116960883818856501),(83,62871669594184056575164548),(84,4685959440113609506864),(86,139654687867004),(87,8486326528305781588009),(90,37783433282875301598502932),(91,3969998193658264756620327315100188587183087638),(92,113260906021007),(93,1416267478904353034637236034430043361768808473),(94,59155676414540741875963767196005810212),(95,7748299097035485347848),(96,1927610466415919174),(97,1860087259941625943),(98,37728668681584586143597535886228777020252578193430),(100,631419243692971953442138595476),(101,1148557009845264534),(102,64987511112407047635525730),(105,4686035998008270037021),(106,12483674284),(107,140203236532428),(108,9371986446866818981928),(110,4685909874126207967273),(111,21104030004188964360348868416266231852),(112,17114792032),(113,766327098185272600725209554629662001361950120807007330327),(114,15503646855),(116,4612235501565949354025),(125,172884213733446483401178668354526177992726),(127,1116979029519540358),(128,13023964319322235707412),(130,118208037281844),(131,29964218050202881299023961854484140728824201715737),(132,10000425012),(133,8117414155484079988869),(135,1253428),(137,1927609367239819324),(138,8117414167029220417588),(139,102266461077544),(140,10537312308),(141,10000310324),(142,309516143387879348061178601504),(144,140202162569366),(145,14631420108),(146,12684861492),(151,25994340335139282386731012),(153,103365100068916),(154,17181057076),(155,1076444433715691663),(157,463914745238724616),(158,100615582826642),(159,747687707828879400),(160,14362550358),(162,118207634522244),(166,139103590604983),(167,140204578291884),(170,74961887246231851682398248),(171,572025879065829468),(173,31133418946813198321655825),(181,38388006922706997926920272),(182,37782510954696409709248534),(184,628950013665639758033838317591),(185,981898530502443158),(186,118211392716932),(187,12102523347359526158406),(191,140749770563737),(201,1477317026883616793),(203,172884213834888247723773663976324854022173),(204,851266651303321741),(207,4685936918813850542097),(208,12685000756),(209,137451504115764),(211,999896434592587918),(214,8449599695885033422982),(218,120409140994196),(223,14610384314609596538926),(230,51509734987502575441508606129801043986),(231,74959193782879369924067473),(232,16980385847),(233,139103322169492),(235,8191205645824174465165),(236,12685000861),(237,1720444884026351671),(238,15089657353967874932752),(241,16980091054),(243,4686036001307274960975),(244,100616992293014),(249,10773132750418941878276),(250,262473514794756239832709087236),(251,732948758531360015135107252228),(252,1153061709319807191),(253,12483698833),(255,90718635196456),(256,125905154768936),(258,125905692565556),(259,2576175536713918152341037615751188),(260,125905155432500),(262,1026915284114505769),(264,172884213733461341704997808247360656318489),(267,140204444524584),(270,1657394488370651177),(273,21104029996757395004988325536282681369),(274,983009018435182895615164170244),(276,100617059360808),(277,96218475716648),(278,127005338427432),(279,100616522227752),(280,127005875298344),(281,127004801294376),(287,76775349875234927462236369),(288,1035923583015108649),(290,8560320698773867495464),(293,84633957606618893104889876),(295,1616852746278461517),(296,14698127508),(297,3579091711206761898004),(302,29319845686869884097708052),(303,128104984256552),(305,792724804889280552),(306,1044931881714614312),(308,1044926384022028328),(309,797232803100098601),(310,1044931881580167208),(312,103366039478324),(313,37480611392548597035008028),(314,2341909129361104152094928903687781046836346973939994894361),(315,1657384041869353007),(320,140204511453334),(321,12617990289),(323,252565762797351157964002607108),(328,97317316378769),(329,202315508719661),(334,140201625305233),(336,990878239416164392),(338,16845930644),(343,1589793210597842966),(346,1540284404982276118),(348,17181155473),(351,8117418659083170447496),(353,100059182432280),(360,1052320973002253923653435858952),(363,11879702568),(365,12617900177),(366,11879686184),(367,10920936392636995239961),(369,11879456808),(370,136355080077353),(376,767554863178799545422083964932),(377,12282388532),(378,12550823988),(379,12013690932),(381,12282175635),(383,13578406980197492211757),(392,140754602934429),(394,14508622630536774728990728),(395,103366039732276),(396,103366039601204),(397,97867541938228),(398,846774597487591476),(399,103365100077108),(409,109411407282228),(414,54500498010214749358358799479715545097),(418,12618969110134265290759),(419,1148513574035103796),(420,1416241615949065265644263189088346606219395104),(422,2556477959495976186638413486167296655176507740193837883417),(423,127008962437172),(433,314468808837270880602240155676),(439,123709487816756),(441,12684992564),(442,4612122917624860950560),(443,16980090932),(447,8449410521610939695156),(448,139100905775156),(461,8449622213886727463047),(462,138553766576195),(463,881516675039932465394288345092),(464,423386195876323335),(465,3689794720588882346055),(466,8560320698770512724020),(467,2535563662182935433296210846588946),(469,123709756727431),(474,1459221259950268420),(476,140202833535129),(478,125358017388676),(487,115458989695109),(489,999917328870793351),(491,1148554258851012740),(496,9335043393279068913692),(497,120956547833989),(503,14021002745424701399048),(505,103366375276596),(506,15053020595190753755202),(508,936860885363859508),(510,4686036001307275018281),(513,1585336894333091927),(514,1540298698364862486),(515,14765416596),(518,936844939492425768),(520,12282150964),(524,129661279064764051601522700),(526,124807187562548),(532,14899970263),(534,8449626711987856711813),(536,17181393041),(537,1657385143260405839),(539,1135011021691519029),(540,9335174023513095241911),(542,227057674674255),(543,8191322758109539221636),(545,37782510945667766286524436),(547,14429634631),(548,140204712845500),(549,136353870692404),(556,139102315061300),(559,1585320400316006429),(561,9297843639466133823521),(568,15033171992),(571,990910128676118580),(578,1148554809076801686),(580,8412706204990915715124),(582,8744788131264694026292),(583,11007139892),(591,9335083949869669654580),(596,140204712886324),(601,126458737123478),(607,103912170749980),(608,15237582622516415488022),(609,15495837029652341907482),(611,12282028084),(614,1787965337627672585),(616,10537312390),(626,307041169708493860410606764060),(627,990878240020267060),(628,17114800350),(631,14832746653),(632,16710942744),(636,28412966809694823700963348),(637,74962182511230063470780455),(638,1540300897656692758),(639,16980353230),(642,1116972981668618280),(643,1135030266232430748),(652,17614218290707897049534109230584750124),(666,38387195238923064110817288),(672,1148555909729329329),(681,9482563306522783318068),(683,125908846583941),(685,103364630306868),(689,874016801191287238682191536137),(691,1031427681042202664),(692,16979828788),(694,26296350433634148407255060),(695,846763051541733516),(696,14765039668),(697,6288118967999384559050998965239830),(699,3579078225696647258134),(704,111233277801860082050605073),(707,84122706960424),(709,140749770563734),(711,9445881521095841366188),(713,17181155368),(719,1062975421308510260),(720,128108608659496),(722,136904835899432),(724,128108541542441),(725,136355080093737),(727,1153061707239096360),(728,139103523020852),(729,1049454174515920948),(731,125351036878872),(732,12617670708),(735,125906027847732),(736,1139528916379344948),(739,314319406581570297773892271666197107763885143610269702),(743,8032745365302281415640391833042985),(745,314474552821523216905978527797),(746,138546787024920),(750,140749099376692),(751,138554371571884),(755,15237582622516214161430),(758,14093884496543895789647),(759,4686022490508392587311),(761,8154253600435433701509),(765,139654017630414),(766,131407076245678),(768,103916130172968),(769,140204713017532),(770,1134989028707237940),(773,120960373202996),(781,3813846674439143418487930540430831094952435737),(794,140212620182001502745039445450184330575897),(803,15369732311),(804,9298194910891219886167),(815,1715940184887697456),(817,479164098140097501676431540513022643798041),(818,76170812957718852141391897),(820,9445881510101933023382),(824,37728467801990760517956824236839694725158883442692),(829,17114554525),(832,9445881522747994783951),(837,14499438108649850052614),(848,1751936540138848260),(850,1769950938648330244),(851,762646327727659063359754805273),(852,125909048418501),(854,1823994134176776196),(855,1842008532686258180),(856,11363433067675876794373),(861,3547445),(867,1751958533056086060),(870,4686036001307006468173),(871,1152991331984662629),(872,7464233776522707283905759834374210),(875,69825901371479),(877,3514649),(878,3547417),(881,1022608598670229526448183894038),(883,15237582618668124790806),(888,69288544843963013433794946123700699165),(893,123324527485173324740878398),(897,3481897),(899,3547433),(902,1783483730447679532),(903,14942340130748496445506),(904,1819512527466643500),(905,1842030525603495980),(906,69825901346903),(907,1153058409241411625),(909,31131869181592187378540564),(921,3547447),(923,14362132566),(924,14905446623357811671084),(937,3023177),(938,3481929),(939,33249260505569135985737753),(943,14610298737421724516418),(945,1896082519909613618),(946,1860043277463117903),(947,548888),(948,1711436584052023349),(949,923341288241266833),(950,15237582613719651172374),(952,3449175),(954,3514711),(958,111234383827305894330892335),(959,107603732989098573951705156),(960,12101555042099533258777),(964,71282427402458384661454701247846359060),(969,3514721),(970,2535563674273743309080825556082713),(972,8449622215535994978406),(973,12618689956779578343446),(976,3416421),(977,3449189),(979,136904633532512),(980,2150190460838805019495259122638869),(987,13023973324872827199510),(988,1540282755446136839),(989,64984743997212098784845865),(990,138001326964788),(993,16711983144),(997,3481969),(1001,10268745768),(1002,127005875339414),(1004,37782510923150869070585881),(1005,1031448572636463213),(1009,51177427936563469212387987541813526534),(1017,628943061456390936976918126600),(1018,887309742174683268),(1026,16913375373),(1027,1116993323170717828),(1028,141303955308640),(1029,136901412257846),(1030,1153061709319610556),(1037,14056914439506230026281),(1039,4612122919274396909628),(1044,141303955308646),(1048,563005482785480745),(1058,14942159953224739758086),(1059,1540282755446136851),(1060,14430101639),(1061,136904097587406),(1075,12282282036),(1076,436896997912608776),(1078,124830114095201073207369768),(1080,1148555359436914895),(1083,8744783632612264747156),(1084,125907839983764),(1085,127008962027560),(1086,125908510998661),(1088,16711974953),(1089,126458736992406),(1090,1657384043010138129),(1091,12550856870),(1092,121509860581509),(1096,15237433991081509568534),(1098,1540287703248216083),(1101,86321931550743),(1104,80274080735272),(1107,18135842811234582790307848),(1109,10537345174),(1111,17181057064),(1112,1153061707843379404),(1117,8032705751221024314995692940820509),(1118,936845489248239751),(1121,32946955232168386186657838),(1122,2951794321361308139537),(1124,1031445275376517253),(1125,1491011),(1126,17114603735),(1132,10367565622014466637846),(1137,14648255077280829849604),(1140,8032775075258761363973471954550844),(1141,12617654312),(1148,136349240836228),(1152,69219342092158518741409940),(1166,138555176222816),(1175,3579082699059235029000),(1181,623990696836375635158917971992),(1184,13134644787066249322537),(1188,1540287703718486098),(1192,1720444885033271358),(1193,999917328870219911),(1194,15385134050510213914643),(1196,8117490733720444018833),(1197,16980582557),(1198,108313439240333),(1200,3383639),(1203,3383607),(1206,3416445),(1209,10268885126),(1210,37783433323428041827393568),(1211,8449599697538193670292),(1214,38388006895683748143300637),(1215,1720444885033345086),(1218,12655038443398636167190),(1221,16846127252),(1222,125908712800453),(1226,3383679),(1229,3121521),(1230,4612235518062315143248),(1232,981885336094474395),(1234,141303955292256),(1237,141303955308668),(1239,118211392749713),(1240,3137889),(1241,38387896242242555669512224),(1243,17248010364),(1244,6752310028342995435607),(1246,1603336998251692068),(1248,41210753650709437625315358702657863705),(1250,37783433363963737478234150),(1259,262470492037476332793191841836),(1260,29319919473851127208026134),(1264,14765711508),(1265,16980582625),(1269,12282044551),(1270,139102315061396),(1274,3383655),(1275,1585335794820972573),(1278,9335052421375286984858),(1280,8818115677718464413744),(1281,4686036005155565453360),(1283,115465033918152339079282710),(1303,3449161),(1305,3579091732649788833800),(1307,563005482315620381),(1309,9298203974172413624516),(1317,4612235510914549940301),(1321,37783433305410893599178784),(1322,29319919527919614054105110),(1323,1387141674270367780),(1324,11990861078954968186946),(1328,139102919516317),(1335,1031448572636569773),(1336,3800421122591674408982),(1337,37782916796576829731733536),(1339,193520556802080),(1340,2150098843603716459575852614696964),(1341,990895282651799686),(1343,3514697),(1346,1585320401456857105),(1347,1787965337157812228),(1348,122058341326998),(1350,38388007008278689851621456),(1352,1711436586065436741),(1353,38387896273771049448300582),(1355,7895909108658213396501),(1357,180326417088520),(1358,1477234008789426201),(1359,20771337592410081520240228793716146205),(1360,3579082725450399875080),(1366,3984933619668022067232),(1368,436899746087698440),(1369,436900845599621152),(1376,74961518230262492978946199),(1379,29319845686869884097691656),(1382,1040455223410835663),(1383,31133049903827740552118294),(1385,10330424401798990340103),(1387,436896997912608790),(1389,1044961022799282309),(1390,15237402456538739040278),(1394,120958896808083),(1398,2951794321361308139528),(1402,12282208403),(1404,130307430326404),(1411,12282208308),(1412,1711436586065633372),(1413,1711436586065240109),(1416,4686036004056188305456),(1421,3910993502292410744876),(1427,138003474448453),(1429,1333091880732508185),(1432,15237506057473788264470),(1435,122059683651738),(1438,2040033),(1442,123709756727494),(1443,123709756571796),(1444,14430027926),(1446,59378191638545),(1448,17114808545),(1449,33249260460539738727956502),(1451,16712007905),(1452,1711437685778587708),(1454,1711436584051908637),(1455,5571277036715528888328),(1457,4686036001307274641446),(1461,4686036001307274739750),(1462,13154549907),(1463,4058770141607484588068),(1468,1040449725517127830),(1471,1040432131183157383),(1477,1010196854899879905402200621122),(1480,127005875388591),(1481,1126003273486450845),(1485,1044962122310688903),(1487,4612235516961729675312),(1491,180324470497288),(1494,4686036004055449993264),(1501,1612349146651090982),(1502,16711123040),(1503,16711950460),(1507,1612349146651205670),(1508,122058073038998),(1523,125909182554260),(1527,1720444885033402430),(1535,180326417072136),(1541,14647012062339038109700),(1542,13208440770560342286377),(1543,1139540462862303411),(1545,4612140935322240778272),(1549,38387195238940656766623769),(1550,3023129),(1551,136351925542928),(1555,38388006895683750760792096),(1557,1396163717401862163),(1564,9445881522749135503548),(1573,136354408882380),(1576,1612358492500041798),(1577,1265571975679049776),(1584,7933045760945920671769),(1586,3579091711206292111377),(1587,136353871487108),(1598,10330568524684251570196),(1599,4612140935320093065245),(1600,1720444885033271343),(1601,1603336998922854436),(1603,120960709066900),(1605,1477224662940590105),(1606,14020088513049668231213),(1608,1477234009930588168),(1610,1333088032240377873),(1613,14508622630532926236950536),(1616,140203706269819),(1618,9298167939327006572692),(1620,136354543149262),(1622,3579091739247529984008),(1623,3579091732649654616072),(1624,140203706310878),(1628,2951785314162053398536),(1630,15385147562958698979373),(1631,122058341326990),(1632,139104865722574),(1633,17181409329),(1638,125358419640452),(1639,1711437685778587740),(1642,3800421130838347137049),(1644,119688342092277903713206338),(1645,14765236371),(1647,14508622639543973983731720),(1657,14899372174),(1658,4686022490505775341609),(1661,38387896273767753061204000),(1670,2072825),(1672,136903559970902),(1678,37783433354953239218618397),(1679,37783433354953239218593817),(1684,17114800353),(1688,1010273924621897149609019056194),(1690,2089209),(1698,1035946125889290374),(1702,196819494387791),(1705,10268868743),(1707,309514329740872988338164072470),(1708,140204377366732),(1710,9335178527112722612397),(1715,8412152194057900466201),(1720,12987070831176628543513),(1722,17114833053),(1727,56826646987983072070380302455355416580),(1728,17181810861),(1729,33249260510085932839911446),(1731,4686022493257306194000),(1732,2251609936497299083896645445173292),(1733,14765711556),(1742,1603340847884836900),(1744,4612122917624860639254),(1745,563003284903133216),(1746,1585335794820947993),(1748,1657393387718156329),(1749,1071984270166999175),(1750,84628017354219986402648089),(1759,140754603065569),(1760,1139548160517439645),(1765,36875853429412795251048468),(1780,1040453574143393927),(1783,4058770140507771895876),(1788,1387141674270367764),(1802,138554371571901),(1807,463924094242054211),(1820,2576128490155799620174094440783916),(1825,46246946893726796719923236),(1833,12987985061900783452168),(1839,1540353673946349590),(1844,138003474841748),(1846,163284859355184),(1847,140754602025055),(1856,202315508604967),(1858,7220787912409933663549492291813412),(1860,2576128491667288936085707345477676),(1862,8486204919017993150497),(1864,1153061709319962812),(1865,9150409317159422599300),(1867,12282380327),(1870,14093884489945752133694),(1873,262470492037476332790507159556),(1877,1067474069576982676),(1878,262472305979671133941301526556),(1887,1477224662806372377),(1888,37782953658532082238308398),(1890,140204511797486),(1896,1477237308465479748),(1900,1711436585126060123),(1903,1062977070778040357),(1912,139103322169540),(1914,139103322169477),(1916,3800466180030907809814),(1918,1333091880732491801),(1921,33551491928950896100589612),(1934,14647106646730057334788),(1937,140203706294494),(1942,15237474527328594223145),(1945,193520556818524),(1949,732949363068065805943653335046),(1960,1720444882952626235),(1962,17114792161),(1963,232759023736076107084845989908),(1964,12618397156832027656231),(1966,1711436585126035507),(1973,124826092322162295106363431),(1976,1540145),(1977,84628386433217748785111057),(1978,12282282119),(1979,9335178526560819060884),(1989,9408965503957450809497),(1991,12282380311),(1997,136349105725449),(2009,17181941917),(2011,136351724003460),(2020,7464236252402416874747738850803758),(2021,136349710737540),(2022,1117016417277452433),(2024,84628386433217747979804692),(2025,136354543165644),(2027,69824827482120),(2033,4612140935872332218436),(2035,1612345298024587311),(2038,2951794321361308123144),(2046,1603372184301789285),(2047,1396207697397170198),(2048,1135007721545826428),(2051,3800466180031243804754),(2053,1585320401322582033),(2055,1040455772629491847),(2062,140201625510042),(2066,37480611392548597034950684),(2069,4058770138308480204832),(2076,1477234008789426193),(2085,1261023840260243473),(2094,463918594066292761),(2099,12282175624),(2104,140753395024076),(2109,9150274191577006022788),(2112,140752723566767),(2113,3578974621465345032200),(2133,1139536614974398628),(2134,202315508588581),(2135,14905446626656480772125),(2142,1022608598670229528097451335705),(2147,15089733919008555704326),(2148,13208364209366274596947),(2158,124825649622825273462874167),(2163,21157382547478814623145992)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743045 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1444069817f10bd 0x14fc00289450d3e 0x10e327804b121a 0x125c4f580350fe9) (w 0x137c42f810d02ce 0x20e198862909a6 0x24c47c585090141 0x131444489a0819f)) (q (w 0x2e424b81b7037a 0x4440b38089006a 0xa04067823b0036 0x18a4311833505f6) (w 0x236c02180830662 0x12c48680a3001e 0x3e013811f000a 0x1f2c1c3829304e5))) (q (q (w 0x9ca013c773130a 0x29e40e6830b01f2 0x1f2c1c388470526 0x1ccc35d89611122) (w 0x1e5c3c587910f6e 0xf201ac2e90a22 0x10f43c5403d8ca6 0x137426b85490e1e)) (q (w 0x11942888191215e 0x42c01c881c8087 0xe649384d311ee 0xb4c6e08b272105) (w 0x25640e809500fe 0x42c01c80031039 0xd4c002810d035e 0x1bea01cc4d3001e)))) (q (q (q (w 0x95454d83b1064a 0x7343568079195a 0x1cc14987130e22 0x1c1c4ca8a2f0f96) (w 0x1e2c3c787910e66 0x119428884030f2e 0x1e6096812b01ba 0x137426b83890691)) (q (w 0xd541ad80430322 0x3dda051c4650a22 0x6bc43d803b1cd2 0x2b947e58098819f) (w 0x4340678005021a 0x134c051885f0133 0xd4c002893711ee 0x243436b8931001e))) (q (q (w 0x2f206dc9450096 0x185c1df80b70092 0x129c25583890bc2 0x23dc3b684c1056a) (w 0x10f436b8931000a 0x24344ca851100e6 0xe42024c9610096 0x211c1a9885f005a)) (q (w 0x13c49385110f72 0x1e343d08049023e 0x1b5c498878b12c2 0x100c00780050a7e) (w 0x12c486894501b6 0xb42818098805b 0x24c40078353000a 0x2514025890d0dae))))) (q (q (q (q (w 0xb404e8942805b 0x33c3118e92805b 0x126118810d1eee 0x124027c69f0729) (w 0x1524269819110be 0x364436878b0806 0xd4c23286d71262 0x24344a285110a7e)) (q (w 0x3c002802d11b6 0x2d3440e402d8096 0x13940e783ad082e 0x11e41e08fcb092e) (w 0xad425384ab0072 0x144401388470f72 0x4344a180dd08ca 0x24dc051885f15ca))) (q (q (w 0x134c016800511ee 0x12c486800f06a6 0x28042ce4027928a 0x158404a90250676) (w 0x15c1698003124e 0xe440e809100b2 0x4ac09681cf02ce 0x2b940d78027023e)) (q (w 0x134c051885f021a 0x3c1a9893711ee 0xb406e80050a22 0x12c48686d71262) (w 0xd2013c943128a 0x23dc013840300f2 0x12c486800f126e 0xb44a280dd08ca)))) (q (q (q (w 0xd6327804e804f 0x14fc0078353004e 0x17ac2f3878a804f 0x14440c880430a92) (w 0x303c5bf403988ca 0x3aac04f809b0122 0x10e0d787d502ce 0xe443148b9104d5)) (q (w 0x42c04f803b092e 0x4340d78043100e 0x134c0b8803910be 0xd4c002893711ee) (w 0x9c46d802d001e 0x250c4a286d71262 0x31201cc04b121a 0xee4b084ab077e))) (q (q (w 0x5c466084ed02e5 0x9cc0c3803b023e 0x1f2c7a8821d0526 0x1e3c3c88995145e) (w 0x250c01c84030f16 0x14440078005126e 0x1b5c498802d08ca 0x236c4a2804b121a)) (q (w 0x3c1a98035004e 0x47c02e40278a7e 0x356483886810196 0x30e4301880d0062) (w 0x3c1a9866f136e 0x23a016c0271286 0x217c1a984d31582 0xc6002800f06be)))))) (q (q (q (q (q (w 0x2a243448137197d 0x24c42778036806b 0x258444d804b0f36 0x142429d8f330f16) (w 0xbf40468031006a 0x53c06a817d1726 0xe4447582d705ba 0xd7c42f802706a6)) (q (w 0xc6002800f005a 0x1cbc76082150655 0x1fc16982d1173e 0x95c1d38258806b) (w 0xb4c81c87590e0e 0x8540e6403780fe 0x1fc169825904ae 0xee27789588073))) (q (q (w 0xaac1d68a6f04d5 0x136c32989d7169a 0x158440e893711ee 0xa644ae80c88087) (w 0x328401a4049835e 0x43402484ef0bea 0xc49385610086 0xd741ab88f7103a)) (q (w 0xe44287850b08ca 0x217c02e82e906a6 0x14007802d06be 0x1424018804b121a) (w 0x3fc2b74035804e 0x69c544805b018e 0xda024c3910506 0x24dc01a812b0946)))) (q (q (q (w 0x2434024881d0062 0xd7c42f85090096 0x140078353005a 0x2e43118280806b) (w 0x4e419a8331037a 0x1424024803511b6 0xd7c42f802706a6 0xd6002800f005a)) (q (w 0xe201bc4d50085 0x1ccc3838961108e 0x324201cc7970f16 0x194c01b860f0ea6) (w 0x249c49880391e66 0x207403f800302b6 0xb41ae8357126e 0x1194025890d001e))) (q (q (w 0xe16580350062 0x1246ac853b0075 0x9c1a983910006 0x3c016835f10be) (w 0x13bc24b4003800a 0x18a41d68281021a 0x20c1988cad0c46 0xde03f84650272)) (q (w 0x7a403080ff00d9 0x307c16d82e1110e 0x236c1c88037103a 0xd4c01880350006) (w 0xb41af885f004e 0x41ea001c005001e 0x161c4b9400f8112 0x9e00287d31f96))))) (q (q (q (q (w 0x183c32c81971855 0x1fc40f286710c1a 0x390c07489670f96 0x11a438e87230d76) (w 0xd7c40e8df905a6 0x40c42f800f146e 0x18c0b488ab01d6 0x12c486893711ee)) (q (w 0x250c31c8005004e 0x236c001891b00be 0xc48d8f55128a 0xc600180e0805b) (w 0x295c6fc80f10ce1 0x1fc43f287330d76 0x249c2ab84d30cb2 0x24dc47b835f146e))) (q (q (w 0x18e4013804b121a 0x18a01ac005003a 0xd442f84f707c6 0x246c02f8943000a) (w 0x1446d8fcb0006 0xd40188944806b 0x1409e802d805a 0x18943ed8bac8063)) (q (w 0x155c01983cf09a6 0x249c01888070776 0x207451b82d308d2 0xbec8338943001e) (w 0x246c013802d00be 0x3e4a280050006 0x5bc6a983e311f1 0xb408684f705f6)))) (q (q (q (w 0x217c00280031236 0x246c00283b9001e 0x250a001c02d0006 0xb742ef400580be) (w 0x294a007c26d0af6 0x2352013c35f09be 0xb600084f10252 0xc642c86d710c5)) (q (w 0x205c41086d71025 0x34c42940339022 0x28449a40359222 0xc41af84df12fa) (w 0xc000804b006a 0x214c2328026806f 0xa01cc5110c72 0xe401a403b9a1a))) (q (q (w 0x192201ac911121e 0xc0008511006e 0x1f0a01bc04b006a 0x474558892b0102) (w 0x23fc4a383c509be 0xc401b8843126a 0xc000804b006a 0x36b409488d8806f)) (q (w 0x20cc0e180348073 0x18442b1403590a6 0xec01b40439562 0x3a3436b8842806f) (w 0xd401880370386 0xec00180010096 0x3d411180b4806b 0x41a01bc63906be))))))) (q (q (q (q (q (q (w 0x1c743a7865916b2 0xdc46880c30fca 0xd7c31c85150a2e 0x215448e8715078a) (w 0x245447289171206 0xec01a8471123e 0xd600180010096 0xd601a80870005)) (q (w 0x243c23281011ae1 0x12c0a08a971066 0x20e43ec8932806f 0xe473784f88093) (w 0x172c071403981ea 0x85c5388a730142 0xd7c26f8c131276 0x1a4c01c883b1082))) (q (q (w 0x1241e2846505d2 0xe600180870002 0x284024c50909d1 0x15e420835f09be) (w 0xe40e1808709e2 0xec01b88cb006a 0x10c03840398006 0xf1423281c31ae2)) (q (w 0x21c416404389be 0xe446a88dd0086 0xc00088cb006e 0x3c0c3be40378076) (w 0x27d43e58d4d1d82 0x184431d863d0b9a 0x29cc6d1878b0f22 0xd7c26f854b004e)))) (q (q (q (w 0x20cc48784650386 0x12c0a088e1120e 0x110a01cc0030002 0x20e449980f509be) (w 0x12431a40598002 0x23ec49480498aba 0x10a02dc2170642 0xc8410b805b073a)) (q (w 0x2047f6404388ca 0x360c08f866880b7 0x1a1476285e1089e 0x10a02ec9b90c46) (w 0x11941e280f500b6 0x1f2c74085888087 0x143c7608f0313ea 0x17342e5878b0f22))) (q (q (w 0x152c05086110c7a 0x137c013837514e6 0x10c3b3884106be 0x9e2328059078a) (w 0x9c0e180571d19 0xdc00180350002 0xc043803b0072 0x47410b8856804f)) (q (w 0x216c4278ef90046 0x335410f905d0252 0x8e0008859078a 0x71c34988af1005) (w 0x442c905d0046 0x85c02488568047 0x442c8465109e 0x47c24240378046))))) (q (q (q (q (w 0x2045198aed0a12 0x21641e28465006e 0x214c011884d0002 0x1a0a011c0030096) (w 0x10dc29d834b0bfa 0xde1ca84e90862 0x8c0e386931006 0x8e43080030002)) (q (w 0x9c01180871045 0x8e01d80350006 0x7044098693115d 0x448a905d0ada) (w 0xcf2013c35f01ea 0x2eec0ae847d049e 0x1b4c3a78b53138a 0x4c1978b310426))) (q (q (w 0x47c31186370bc2 0x1a4c24286850d0e 0x14241af83c501ea 0x448a891711ca) (w 0xec48e802711a2 0x12c238890310aa 0x4e0118003006a 0xf14000855d00b9)) (q (w 0xbe421840398d26 0x14c7ab88131f1e 0x1a4c01c8913042e 0xf1407a891711ca) (w 0x23441af8001122a 0xec48e8013004e 0x12c238890310aa 0x4e0118003006a)))) (q (q (q (w 0x7044098693006d 0x8c23888550026 0xc00080350076 0x8e04388428027) (w 0x2102013c1e500e9 0x21c41b4035810e 0xee6868034806f 0xc34e86310005)) (q (w 0x1264f1891c8087 0x20ca009c0430025 0x43744bf40438282 0x2412029c5e3132a) (w 0x1a642c940578f86 0x3eca02cc0011266 0x344436b891d134a 0x1744d5859280bb))) (q (q (w 0x12c001801300b2 0x44ad893280b3 0xf8202ec0030026 0x18682e88d10dae) (w 0x1a6403084390e2d 0x61c000837d0a06 0x118c5af858a80c3 0x199404089ab0572)) (q (w 0x247436b8465078a 0x12c688801300c2 0xc043800100b2 0x35d4011405980ba) (w 0x16423880350dae 0xc688801300ba 0x9435240358096 0x252437a8ed108fa)))))) (q (q (q (q (q (w 0x1e3c4b08051145e 0x28cc2a480470f16 0xd2012c465078a 0x164a01ac003177e) (w 0x14648880478d26 0x2f2402082dd03d1 0xd42e9805680b3 0x4483890911c2)) (q (w 0x4c028804b0006 0x12c48180030096 0x113c0eb840c80a3 0x84c16485fb088a) (w 0x5b426d80150656 0x1041a980b1103e 0x5c40b82e311d6 0x23b433782e90252))) (q (q (w 0x562328511125a 0x2bd400d822f1ee9 0x35fc26a87688083 0x2a4464089511636) (w 0x25b44b089951616 0x21a4657878d0f16 0x18e40e3807d150a 0x17ca02bc4650a22)) (q (w 0x17617182a11142 0x7402e80570065 0x5446a8af50082 0x12c476892d122a) (w 0x19bc00980030002 0x10200ac03500a2 0x296200ecaf500ba 0x3b4430381771522)))) (q (q (q (w 0x14541e285e30c72 0x1d3c3f287150a2e 0x3ab432c40418f8a 0x10423080bb00af) (w 0xf1431c80530fca 0x17638a85170a2a 0x30c01984690081 0x245c02e88d1003a)) (q (w 0x12c00a86d711ca 0x4c0c380030002 0x5601a80510cde 0x2312020c8290b25) (w 0x336c450405d838e 0x8401982e304c6 0x2db2030c0010d26 0x22c45083bd09a2))) (q (q (w 0x99413185a5010a 0x84019850105c6 0x1742c9869300c2 0x41e28acf0426) (w 0x12c17484650252 0xc00980150082 0x47c02e406180a2 0x237c00e80590066)) (q (w 0x4c000804b09d2 0x5402083c50006 0x14428480030026 0x13202cc46500c2) (w 0x1dd43aa87cb012e 0xf1409484ab0ee6 0x960128ef8809b 0x1a4c46f801d0065))))) (q (q (q (q (w 0x940e380010b26 0x16470f804b009a 0xd402880150082 0x164a00ec0030026) (w 0x4c00a801d1012 0x13543d440158006 0x2a74729816514ee 0x1c943aa86db0f26)) (q (w 0x1f8a00ec0810e46 0x18e428680e90f52 0xf2423280810276 0xce3498310804b) (w 0x4c6d180251222 0x24240008907003a 0x12c001803511c2 0xeb453740258a12))) (q (q (w 0x187c160826b1972 0xae41c9811f0b52 0x121431786850d0e 0x1c4403d89110d26) (w 0xd4c1ab835d0e26 0x1194040813b0026 0x241c00e86a7119e 0xd447089090002)) (q (w 0x10628480030096 0x4bc0228bc9015d 0x16c57680ef023e 0x14240208027004a) (w 0x1a9c467808108ca 0x24240008907003a 0x12c001803511c2 0x25046d183b4803b)))) (q (q (q (w 0x2a1c3d08749037e 0x3bc1e4878d218e 0x32bc519854901ee 0x2424470801d04a6) (w 0x241c23280810276 0xd402580030002 0x1ea45178a9c803b 0xd5c3b482070fd6)) (q (w 0x150c286851313ae 0x3a436680810276 0x5aa012c4650c72 0x1a4c48880250422) (w 0x740e388110572 0x242447080350026 0x11940018001120e 0x20a4188401d8096))) (q (q (w 0x42848511126a 0xd341828da2804b 0x1bd438387cb1e76 0x4a43cb878d0f22) (w 0x27642a48caf0d16 0x9412983a11466 0x1194000892d11da 0x3ec46a40278102)) (q (w 0x449688ed005a 0x1b544aa86ae805b 0x431c453816103ca 0xcc41738dca8083) (w 0x431c020811f0942 0xf1c04083f50746 0x25844ca82748083 0x2a743ac874f0d76)))))))) (q (q (q (q (q (q (q (w 0x20c440f802d0082 0x292c000892d11da 0x2a72016c4650c72 0x28bc3e58011069a) (w 0x1e3c3c887070d76 0x32b43cb878d0f16 0xb41ab803d0806 0x18e47eb80e91496)) (q (w 0x1194000892d11da 0x20a415c40118102 0x71c40b80250022 0x401a8013004e) (w 0x49c54340118006 0x19547ae84050d62 0x150c3b4870d1d82 0x23fa012c50b0cc6))) (q (q (w 0x96284802509d2 0x387c79984db0c35 0x225404b8da9004a 0x25843b287cf0f22) (w 0x1d5436e86bb12da 0x1d643a8874f14fe 0x11940408a9d0276 0xca012c3c50dae)) (q (w 0x52412040278a12 0x9f417c8291065e 0xb600082830722 0xd400180250021) (w 0x15a008c015003a 0x1d3c01683ef06a6 0x145c06187f30fca 0x61c33786390a2a)))) (q (q (q (w 0x448a891711ca 0x74274891e803b 0x245482e88d10102 0x2caa00ec5090002) (w 0x1d3c38389611eb2 0x11a41698c8b0eb2 0xf1440482b91026 0x448a905d11a2)) (q (w 0x448a801d0e2a 0x9669a891e803b 0x12c008801d1205 0x5400180350026) (w 0xc01980228023 0x12c02184710a22 0x5600980110a12 0x20e436b80471085))) (q (q (w 0x11e4803401d8002 0xeb424c849509a6 0x1f0c01b855d1fc6 0x13c41e2801d021a) (w 0xd402180130006 0x54025801108e2 0x1a40cc82be802b 0xa7454d839709de)) (q (w 0x47c3a788010522 0xba45388f2d02b6 0x7636b8843078a 0x6c0d490810859) (w 0x13bc091898d09a2 0x14ec0a481b303b2 0x2bd4274858b072a 0x1a4c33d801d105a))))) (q (q (q (q (w 0x20e436b8843004e 0xe441b402d8002 0x9c00e802d105a 0x20e436b88430d26) (w 0x11c402180130002 0xc00a804b0022 0x8a008c003010e 0x2cf400840139a6a)) (q (w 0x12446840038006 0x232c0e187888023 0x144c33a40158642 0xac5ff401d8bd2) (w 0x14246f4402780ee 0xce29b83d2805b 0xf9a01ac2d7022d 0xde0fa875f1e3a))) (q (q (w 0x6a01cc6951b7d 0x185c742403d9bd2 0x2324354843e8083 0x2e2a022c47f131a) (w 0x1dac091404789b6 0xe046e04049836a 0xc087404b8006 0xcc42df9000809b)) (q (w 0x6a028c00305e6 0x385400785b91736 0x1c43d8245084a 0xc10085610b42) (w 0x8cc5cd826880af 0x18a418e40598b42 0xc08c838108b2 0xeec354803c80b7)))) (q (q (q (w 0x52c4d7403d88fe 0x46408281ad0092 0x13fa02ec0030a06 0x46c00d80619092) (w 0x12a031c0030212 0x254a036c5031316 0x8ac81582630a12 0x303c06a85c305ae)) (q (w 0xc5c17a86231aba 0x1c6001820106ee 0x218425f81190b65 0x11fc3198c610386) (w 0x1f0c48e804d1082 0x20fa03ac0031286 0x21f203bc04d0f86 0x18c03840798236))) (q (q (w 0x24c422489450bc6 0x46c47c846508fe 0xddc09987c3063e 0x23e402c80030402) (w 0xc7c42f811b0386 0xddc0998569083a 0x1f0c03b820100ea 0xe6c47c40598006)) (q (w 0x74c77a8ef10212 0x11fc3e180591236 0x15a202cc00300ea 0x265403340638006) (w 0xb7c38d86fd108a 0x52c62584b480cf 0x11fc31383a52156 0x1f3c36840718006)))))) (q (q (q (q (q (w 0x24bc00a850d09ba 0x1c418e80eb04a6 0xf2403381df0266 0xb3c3ab83bf0786) (w 0xddc2b285350436 0x178c2d588f7126e 0x217c04084650276 0x17c48d893100c6)) (q (w 0x1d402c804d107e 0x17442f40678006 0x19c0cf81c3103a 0x17c48d83771262) (w 0x13441f814d11b6 0x176001807500b2 0xc2e081050079 0x3540c28b3680cf))) (q (q (w 0x125c24f84ed09fe 0xc7401e8c4b05ea 0xddc23f81332156 0x25da038c0030ac2) (w 0x60c01e40779982 0x1dc643853113fa 0x8246338b791982 0x1c6001847f00e2)) (q (w 0x46c129802d11f1 0x19c03880eb0212 0xc02f891b08fe 0x4145308044805b) (w 0x217c28181190b82 0x246c02e802d0386 0x164026883f00be 0x2512016c00300ea)))) (q (q (q (w 0x1d401689b703f2 0x1b2016c0751a1a 0x1262022c0030232 0xe044f6804b091a) (w 0x12e00185030232 0x12a42a485111289 0x97436e84d30f2e 0x119409481c31fa2)) (q (w 0xc7c46d885f01d6 0xddc100856700b6 0x166001805f1236 0x140c08c898b0095) (w 0xd3c46d404b8006 0x1b5c4ec89310252 0x16e00184650a22 0x16c4db8e911289))) (q (q (w 0x164025885f0386 0x24341bb805f1236 0xb4026883f1286 0x1663e1804b8006) (w 0xb468880510cc9 0x12c000804d1082 0x3434025402d80b2 0x43c41f402d805a)) (q (w 0xc09280488097 0x12e001804a80a3 0x166001820915b5 0x17600186950269) (w 0xcb419482150e71 0xbdc084831a80bf 0x1b6001848e80cf 0x1e2038c0ed1d45))))) (q (q (q (q (w 0x143406f40758006 0x26cc2f6897f0c0e 0xc8446586390bc6 0x14e4441812080ef) (w 0xb9c7ff4079823e 0x3ac171831b04c6 0x58c0af80691f36 0x2d7403b894500f2)) (q (w 0x1b744b689950f96 0x1e343c587910e66 0x70c26f8d710f2e 0x1b402b885f1262) (w 0xb4327891b08ca 0xc49b82010096 0x149c63384b280ef 0x1dc03a805700f3))) (q (q (w 0x15e016864f121a 0x23a2033c00300cd 0xc7c0b18353099a 0x3ac07686dd12da) (w 0x2b5c12e87970f1a 0x137c2328a771b42 0x246c036885f0386 0x80419088cb005a)) (q (w 0x12c02b8129126e 0x11a465c40778006 0x64c034813e80f7 0x1a6369874f02c6) (w 0x17844a285091e45 0x258459880530f36 0xf1466a821300d2 0x1a6094849b1262)))) (q (q (q (w 0xe942128b9b001d 0x15842d08007048a 0x804033802d0c9e 0x141413140078006) (w 0x335440e821305c6 0x24c403483c50382 0x1b4033885f000e 0xb4100805700ee)) (q (w 0x352003c0030096 0xf5404d84550bf2 0x14ac23680b302fa 0x1442738a7b035e) (w 0xc08c812509ee 0x14d434f8cc2801f 0x494040864f0cde 0x189c18e40578006))) (q (q (w 0x25141eb820915b6 0xb42c185ab00ae 0xdbc48d8119000e 0xc42f81250096) (w 0x167c6c085de80af 0x13bc2808b7918ce 0x1a7c082803d08ee 0xb423f864f0cde)) (q (w 0x24c42b0885f06de 0x21c201ec00300ae 0x232418e84ef0c46 0x25141eb85390412) (w 0x49402b8931007a 0xf6001885f0232 0x211438386f303ed 0x2a843cb83c90052))))))) (q (q (q (q (q (q (w 0x119453b8ab1158e 0xc8446585650436 0x12c0e180070102 0xc01e802d09be) (w 0x2b4c00e82868053 0x3b407986dd132a 0x2ac449787970f16 0xc84465863914ee)) (q (w 0x12c0e180070102 0xa401e802d09be 0x47c090401d921a 0x1e5c1df86dd02c6) (w 0x744a28a771562 0x20401681c309be 0x243401e804b000e 0x1d42c18078803b))) (q (q (w 0xa6486801d1236 0x124c1d583331689 0x24c45668ca90f32 0x11fc00e891b0052) (w 0x307a00ec003121a 0x49431083970346 0x144434f8017017e 0x4a4040864f0cde)) (q (w 0xb4232853f0232 0xc003801d0096 0x40740bd83a4802f 0xc741a38575201e) (w 0x1a2431182a506fe 0x25142fa8d59024a 0x21e41288123002e 0x7482e89310ac2)))) (q (q (q (w 0xc08c80070096 0xca427e8e38802f 0x1d3c2e5873312c2 0xeb475f8b4d0eb2) (w 0xa141bf890105ce 0x3c40e80a508d2 0x24dc19088cb1fae 0x20142cf81290102)) (q (w 0x2f9c27b8125035e 0x193c00b891b0232 0x41744988561005a 0xc003804b003a) (w 0x3c06b8944801f 0x46400b891b17ce 0x12c00e905d1262 0x16a007c003000e))) (q (q (w 0x70403d40178386 0x1c3c28c805e8053 0xc5201ec3211196 0xa1416785df1dbe) (w 0x258437184fd007a 0x32e4369846112ce 0x2047eb812902c6 0x15e2b08a3b075a)) (q (w 0x172c23084190225 0xd1427e8ea280b7 0xc84465896712c2 0x19743c08efc80bf) (w 0x17c3f286fd0e9e 0x62c0c7818d00b6 0x3f5c09480ed01e6 0x118401e405b8102))))) (q (q (q (q (w 0x1b8c3aa84fd1d7e 0x1b64167896712c2 0x16c63e8c9b0da6 0x16e0408fd70252) (w 0xa6c47c823f1179 0x201470a85df0266 0x15c02d81df0af6 0x28ec1d68029103a)) (q (w 0x126c49b864f00b2 0x19bc82e89310ac2 0x2045f38fd30252 0x217c01680171236) (w 0x12c003801d001e 0xa1401740298006 0xca40fd80ab1c72 0x4cc17382f511f2))) (q (q (w 0x232c1dd8575063a 0xa47eb89370642 0x1b4c4b084fd12ce 0x20422b83f908c2) (w 0x1f2c2c0881d0252 0x2f9c36c87030eaa 0x3c42f80171236 0xc0258007003a)) (q (w 0xbe165802e8053 0xc740ef8205062a 0x2d1c09180b30ae6 0x115c1df83f90052) (w 0x41744988cb907ce 0x217c00b891b17ce 0x20743698967001e 0x1c0c3aa87cb0b02)))) (q (q (q (w 0x1c04081630db2 0xc025801d0252 0x19dc06f860680af 0x36a41df84550bc2) (w 0x18e419088cb15da 0x1b643e586d3132a 0x326a02cc08102c6 0x3cc015803d059e)) (q (w 0x11841ee81f50956 0x3f3409180b300b2 0x207402b83ad168e 0x1d543e584fd0b02) (w 0x1b644b389610e06 0x232c2b281630da6 0x3f5c09489370642 0x246c0408be71fa6))) (q (q (w 0x3c42f802d002e 0x15e0258007003a 0x1f3c1a285c702c1 0x28bc39986dd12c2) (w 0x1d643a8874f14fe 0x1660408fd70252 0x172c32e899b0c0d 0x6343508745076a)) (q (w 0x16e07680f3031e 0x1f2c27e81db1f91 0x1b4c36c8961132a 0x11542f0805b18fa) (w 0x2d1c7e681230166 0x322c1d683bf078e 0x4a419088cb1d7e 0x3f4c0408fd700de)))))) (q (q (q (q (q (w 0x130a02dc1c1103a 0x63c01b84fd0ee2 0xde07680f30312 0x77c102802f04b1) (w 0xa6c068402f8006 0xbc2bf88050bbe 0x1c0c5a381230166 0xdc63e86d90052)) (q (w 0x16402d845708c2 0x2f9c02b81c1103a 0xc84465864f0aca 0x41744988561126e) (w 0x20400b891b1fae 0x3c42f8007005a 0xa6025801d0252 0x281c17883b10079))) (q (q (w 0x11e472f402f89fa 0x13cc23787990aa2 0x238a01bc3f707f6 0x173c1d886070ce6) (w 0xbc1c38e391d82 0xc844658ebf1b52 0x13f40408fd700de 0x1540de402f8252)) (q (w 0x3f4c0178457014e 0x160440e80ab006e 0x265438187550f96 0x1b4c36c896712c2) (w 0x42408d8c7d11f2 0x5c48d802901d6 0x1c016905d126e 0x74094800f10be)))) (q (q (q (w 0x22c200bc0030096 0x27dc48d8695006e 0x1f2c3cb8581103a 0x1b744b087030eaa) (w 0x2040b186d30db2 0x1c016905d1262 0x74094800f10be 0x1e00b89450096)) (q (w 0x251400381c301c1 0x12c007885f002e 0x16fc7db8410800f 0xc00388db05e6) (w 0x1eec0a28d44800f 0x13c4007c47f0002 0xb41618d350046 0xc00387c300ea))) (q (q (w 0x5d427740178086 0xc23f860b020a 0xa63e18006803b 0xb40038075001d) (w 0x318400e8e8c801f 0x11fc0a9800f122a 0x2cf400380750002 0x3ac049400f800e)) (q (w 0x141c42584c5194a 0x14fc32384d3003a 0x1c03a847f0c9e 0x2cf4003402f805a) (w 0xdc0178024806f 0x1c0148017001e 0x70c00e884c801f 0x1d4007880b18c2))))) (q (q (q (q (w 0xa400b800708fe 0x70c4228ac6801f 0x1c4c092804710a6 0xb2c16783910e22) (w 0x1d5c29a83c30792 0xe1c040890908ca 0x86c2f18a930712 0x3252012c0030c72)) (q (w 0x204416584691cda 0x240c34e81350732 0x34d448885e3004a 0x4483821b005a) (w 0x163a012c003000e 0x81418c87bd05ea 0x1a4c08c848f024a 0x233a017c003000e))) (q (q (w 0x5c014800f004a 0x1b5c009400f9196 0x4e003800f09e2 0x5e014800f20ba) (w 0x49418c82f50505 0x276440b8e8d0232 0x4a40a9851118ca 0x96001800108ca)) (q (w 0x216474682af13ed 0x5c0128935005e 0x4c0a981290052 0x3c0038001005a) (w 0x1c59e84708027 0x4c014800f20ba 0x1c00080130f4e 0x70c3c889f68027)))) (q (q (q (w 0xbc54e884d0eaa 0xf1436b88df042e 0x446a800f005a 0xc00380130586) (w 0x1e00380131016 0x10440a184c70035 0xc00382f30b7e 0x3e85689d6800f)) (q (w 0xc6a009c003062d 0xc18c40178006 0xa60018372804b 0xc7a016c0030639) (w 0xc08c402f8006 0xf60018108806f 0x7ca021c0030235 0xc17940478006))) (q (q (w 0x15e00182f480ab 0xfca02cc00306ed 0xc208405b8006 0x19e00181a080bf) (w 0x1162034c0030895 0xc24440758006 0x2e001800a80ef 0x9c203dc0031acd)) (q (w 0xc2ad407d8006 0x20e00185b080ff 0x16e2042c00306c5 0xc26340878006) (w 0x22e00188668113 0x154a046c0030ba9 0xc2ee408f8006 0x24e00186048123))))))))) (q (q (q (q (q (q (q (w 0x4d204ac003160d 0xc2b840978006 0x26e00181248133 0x7fa04ec0030de1) (w 0xc300409f8006 0x28e00185b68143 0x452052c00302a9 0x417448640038006)) (q (w 0x2ae04d8024814f 0x1c42057c91d1285 0x24c2059c2cf059a 0x178427d40b5967a) (w 0x2b741968bef077e 0x16a05bc967132a 0x22ea05cc35303be 0x5422f80f3044a))) (q (q (w 0x5600a80ed0f26 0x2ee043807d0035 0xf601e80430035 0x5e021809f002d) (w 0x1ce2a489b100e5 0x6c017c09f005d 0x5636e8014817b 0x6e00d8043005d)) (q (w 0x13a017c4d10179 0xdc05540438136 0x6e043801a809f 0x1c4a03ac47f00e9) (w 0x402a043c36106b2 0x2c2440e87ef0f26 0x164c42f84df012e 0x20fc493866f0d3e)))) (q (q (q (w 0x246c4a18639009a 0x20fc48d807b000e 0x243204bc007009a 0x3a03ac09700ea) (w 0x40ac2b585eb0bd2 0x1dfc33583af0b86 0x1e8431b86110c7e 0x15243c887cb0f1a)) (q (w 0x2704498400f88ca 0x23dc039800f1366 0x11940e18927126e 0x3e003801b00c2) (w 0x302c62883df02b9 0x3ac66c86dd13ea 0xebc1d987d10f8a 0x2be46f78607190e))) (q (q (w 0x119431b866b0b86 0x2ae00385e30aba 0xd401980a50969 0x37a40a588c30672) (w 0x1f4400a87ce8067 0x2ac2f780330c0e 0x144c6f489310bc6 0x18400785090a1a)) (q (w 0x11fc00d800908ca 0x164493893711ee 0x1a4026883f0386 0x25c486891b000e) (w 0x20fc03d807510be 0x3e003804d1236 0x5621485071095 0x1fc01780090039))))) (q (q (q (q (w 0x18e454640098136 0x7600380a3011a 0x24a442b84df02d5 0x70c559402f800e) (w 0x2d2406683bf10c2 0x362c01e83ad0296 0xbc2ae847f13c2 0xbe00a850908ca)) (q (w 0x1e4c0a584470181 0x5ac7998ca50126 0x7401784d3098a 0x119400a850908fe) (w 0x18e42e28d1c803b 0x248449988591d1a 0x400a8509003a 0x1c004800f009a))) (q (q (w 0x3340a5803c8013 0x55c269847f13c2 0x244c48a891d0aba 0x1c00780010012) (w 0x1b2004c00f1a1a 0x1f1c42987a11ffa 0x11940ab860709be 0x241448185e30b8a)) (q (w 0x3c0048d110e6e 0x22040074009800e 0x832004c0070012 0xb3c042400f852a) (w 0x18e410d8cf516c6 0x178c2e2881b16b2 0x760038926802b 0x8a411781e30035)))) (q (q (q (w 0xcec1b08d88805f 0x25d46138cfb14aa 0x70c26f85771aae 0x3332019c6390a22) (w 0xdc027809f0c52 0x22a01ec00700da 0x1b5c4904061805e 0x26f2034c0070002)) (q (w 0xe7c25380270766 0x1e3c3d08961145e 0x11942a4878d0f16 0x70c49b85110252) (w 0x3dd2031c06310be 0x6c03188db005e 0x20fc00e894300b2 0x102017c04d0012))) (q (q (w 0xe7c2538389004e 0x1e844b0876d145e 0x1cc3c6878b0f1e 0x15dc2328ad70a92) (w 0x24b404188591d1a 0x4a436b89331242 0x13428883211196 0x9e003803b0002)) (q (w 0x1b5c499806111a9 0x240178001004e 0x134c43b8044804f 0x31f4201885f01d6) (w 0x2764369878b0386 0x24c41728465217a 0x306c094894300b2 0x13441f80270a22)))))) (q (q (q (q (q (w 0x24c2017c0070012 0x16405d80e50dae 0xbc46d80551286 0x1c440402f8012) (w 0x217a013c027005e 0x24dc49380330086 0x12c094864f0cde 0xc844658009004e)) (q (w 0x347c42f402f800e 0x742e288db012a 0x24288804b005e 0x13c200ec0270c72) (w 0xa240ee402f8dae 0x2c443f2846b1a62 0x1942f786e71b0e 0x18e4288885b10b2))) (q (q (w 0xf42e283211196 0x144403485c51a3e 0xbc09480010c72 0x13c02b82828077) (w 0xcc40b88590136 0x306c490892d18ca 0xc8446581290076 0x1c01780010a22)) (q (w 0x25436b88d48067 0x171468f80310002 0x18e4288866f00d2 0x74019802f0002) (w 0x246a00ec009004e 0x3daa013c01d177a 0x179c5e3897f093a 0x18e44fa899500a6)))) (q (q (q (w 0x24542f1855d004e 0x4a4489891b0002 0x1c004801d08e2 0x215426c8a9e805f) (w 0xbfc00c81df00da 0x1f146678b591b3a 0x17bc01787e50f3e 0x171431c891711ca)) (q (w 0x1574013800903ce 0x246c00089150bc6 0x26003801d1226 0x178c4fa8e97178d) (w 0x1544898001122a 0x7448d800911a2 0x2e46ce4019800e 0x643f2879f16b2))) (q (q (w 0x448a800911a2 0x244c01385c51236 0x249a004c007003a 0x18a403b4019967a) (w 0xb414f820c803b 0x1c01b81af0006 0x13dc00e804e8007 0x2200ec0070136)) (q (w 0x7c0044027967a 0x1b1c3778046803f 0xbe0028008805b 0x62018c009177e) (w 0x26403c4019800e 0x642c1815709a6 0x660048b3d0012 0x2400c801f0169))))) (q (q (q (q (w 0x10cc28c40198062 0x333c64687c509c2 0x206c5b18ed913ea 0x86c1fe8c0d002a) (w 0x2429f85e319ea 0x1b3a00ac5c50c72 0x1cdc48280310d3a 0x1c00c8009121a)) (q (w 0x7e015802c8033 0xae00c85e91d39 0xe01b84070005 0x1f4009800f0721) (w 0x2dba007c00700aa 0x3dc42f180a9003e 0x24dc1a9835906c2 0x18e449385ef0b8a))) (q (q (w 0x7e00388db0062 0xc8c4fa90c90ec5 0x1945b587e50fd6 0x157400f8b59007e) (w 0x236c31c80190bc6 0x7e0038031124e 0x166c1df8f9b21cd 0x19d2016c81d0466)) (q (w 0x2744ca8c831d12 0xe243e387c50f42 0xb42f08a030c12 0x4c07581df04be) (w 0x207402b81c1004a 0xe4416582e3006a 0x6409489370c72 0x6c00389270b8a)))) (q (q (q (w 0x232c1a9835906c2 0x24c446d804b0062 0x2400e885f003e 0xebc1d980708027) (w 0x3e6c5d3824b00d6 0x145416480b1103a 0x2fbc4a8802b0bc2 0x8b449389370032)) (q (w 0x3cc125401b800e 0x19cc164839f0162 0x6449389370bc2 0x33cc2824025800e) (w 0x11a440e808f0162 0x19d4303850908ae 0x8b41cc801b004a 0x171431c839100ce))) (q (q (w 0x2400e885f124e 0x11a440e401b800e 0x6c16582e30c1e 0x1f2c00389270b8a) (w 0x25844ca8a2f0f46 0x1f943f587ed0dba 0x24c40098b590fe2 0x2400e885f003e)) (q (w 0x4a449380311196 0x1c00c88db0096 0x7440574013804e 0xa00dc0090a7e) (w 0x58a001c09b09ee 0x1b4c5ac8ccf0322 0x11844ce401d8fca 0x197c5ac401f89c2))))))) (q (q (q (q (q (w 0xfd438780870166 0x13f41c38673003e 0x744b080b70dc6 0xb9403780811fae) (w 0x24c42e281290c72 0x4c00c8937002a 0x12c00d88cb124e 0x4c001885f000e)) (q (w 0x16a45ab40158012 0x2400a80010026 0x1b3c0084013800e 0x234c000869d11aa) (w 0x2429f801311b6 0x3edc02f4009800e 0x460048055002e 0x206c5ac8353001d))) (q (q (w 0xbc2e280090bc6 0x4e0038011124e 0x1545c88067001d 0x4c49880110012) (w 0x3e4a28009804e 0x26dc4a180591d21 0x272008c009001e 0x1e4465e87cb04ee)) (q (w 0x369426f8aad0f1a 0x217c0e180110b8a 0x24dc493804b007a 0x272009c00708ca) (w 0x16ba00ac96d16ba 0xe45a883990a82 0x3c48d86950a5a 0x24056800f8026)))) (q (q (q (w 0x544fa8fe68027 0x137c4fb878d0f16 0x157449f88df0026 0x70c00089351256) (w 0x8c010806d10c6 0x60038009001e 0x8400080a100b5 0x6004891f0012)) (q (w 0x2cf40008d35001d 0x7640244001801e 0x24c2007c5f50bee 0x469488db014e) (w 0x1c03d891a8027 0x220400040158002 0x30744424017800e 0x54200cc0011ee6))) (q (q (w 0x356414e8cb11b56 0x26c3b58051001e 0x6442f881d006e 0x24c400885c50f2a) (w 0x24dc49388db014e 0x126c00589451236 0x12c0a988cb002a 0x24003800105ca)) (q (w 0xd4c0e18c7e8017 0x22405d885f0022 0x15448d8927012a 0x2e003804b0016) (w 0xb2c2348c532095 0xa40488397103a 0x14b401c800d0bc2 0x1a5446d80130252))))) (q (q (w 0x217c00289270b8a 0x2514466890d0006 0x4004804b0016 0x70466f4005800e) (w 0x3e3c40e821305a6 0x1402a805d065e 0x2514001885f0102 0x24000804b0016)) (w 0x2e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h44 h52 h56 h58 h59 h64 h79 h80 h92 h95 h96 h106 h108 h122 h123 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743045 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3895,(R u1 Z3 1),(R u1 Z3 1)⟩,Z924,(R u101 Z1895 101),(R u56 Z2863 56)⟩,⟨⟨(R u36 Z161 36),Z4002,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u85 Z1069 85),(R u121 (R u106 Z2096 106) 121),(R Z3258 u123 123)⟩,⟨⟨Z488,Z4102,Z488,Z488⟩,Z1288,(R u106 Z2373 106),Z3510⟩,⟨(R u79 Z656 79),Z1545,(R Z2593 u122 122),Z3746⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3917,(R u1 Z37 1),(R u1 Z37 1)⟩,Z956,(R u101 Z1935 101),(R u121 Z2940 121)⟩,⟨⟨Z291,Z4024,Z291,Z291⟩,(R u85 Z1109 85),Z2185,Z3317⟩,⟨⟨Z515,Z4141,Z515,Z515⟩,Z1341,(R u79 Z2412 79),Z3566⟩,⟨Z707,(R u37 (R u1 Z1677 1) 37),Z2677,Z3776⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3938,(R u65 Z71 65),(R u65 Z71 65)⟩,Z985,(R u101 Z1985 101),(R u57 Z3118 57)⟩,⟨⟨Z376,Z4044,Z376,Z376⟩,(R u85 Z1159 85),(R u37 Z2296 37),Z3388⟩,⟨⟨Z548,Z4161,Z548,Z548⟩,(R u21 Z1461 21),Z2437,Z3613⟩,⟨Z788,(R u36 Z1770 36),(R u101 (R u85 Z2746 85) 101),Z3824⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3959,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1031,(R u56 (R u36 Z2023 36) 56),Z3199⟩,⟨⟨(R u65 Z440 65),Z4083,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u96 Z1222 96),Z2349,Z3446⟩,⟨(R (R Z589 u28 28) u44 44),Z1520,(R u121 Z2516 121),Z3666⟩,⟨Z894,(R u36 Z1831 36),Z2806,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3900,(R u65 Z19 65),(R u65 Z19 65)⟩,Z929,(R u101 (R Z1904 u69 69) 101),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨Z178,Z4007,Z178,Z178⟩,(R u21 Z1078 21),(R u106 Z2148 106),(R (R Z3263 u95 95) u123 123)⟩,⟨⟨(R u106 Z495 106),Z4127,(R u106 Z495 106),(R u106 Z495 106)⟩,(R (R Z1311 u28 28) u58 58),Z2382,Z3517⟩,⟨Z672,Z1571,(R (R Z2616 u52 52) u59 59),Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3922,(R u1 Z44 1),(R u1 Z44 1)⟩,Z967,(R u101 Z1939 101),(R u121 Z2944 121)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4028,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1128,(R (R Z2194 u44 44) u59 59),Z3322⟩,⟨⟨Z522,Z4146,Z522,Z522⟩,(R (R Z1364 u28 28) u59 59),Z2416,Z3572⟩,⟨(R Z719 u80 80),(R u101 (R u65 Z1703 65) 101),(R (R Z2696 u100 100) u120 120),Z3783⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3943,(R u1 Z91 1),(R u1 Z91 1)⟩,Z992,(R u101 Z1995 101),(R u121 Z3143 121)⟩,⟨⟨Z385,Z4049,Z385,Z385⟩,(R Z1180 u95 95),(R u101 Z2310 101),Z3403⟩,⟨(R u79 Z555 79),(R u85 Z1481 85),(R (R Z2460 u44 44) u64 64),Z3641⟩,⟨(R (R Z798 u15 15) u32 32),(R u36 Z1775 36),(R u56 Z2766 56),Z3828⟩⟩,⟨⟨⟨Z141,Z3983,Z141,Z141⟩,(R Z1039 u92 92),(R u56 (R u36 Z2030 36) 56),(R Z3207 u122 122)⟩,⟨⟨Z455,Z4087,Z455,Z455⟩,(R u57 Z1239 57),Z2358,Z3456⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R u96 Z1529 96),(R (R Z2562 u52 52) u58 58),Z3680⟩,⟨Z899,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u56 Z2814 56),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3908,(R u65 Z25 65),(R u65 Z25 65)⟩,Z934,(R u37 Z1908 37),(R u57 Z2923 57)⟩,⟨⟨(R Z190 u100 100),Z4013,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u21 Z1083 21),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3296⟩,⟨⟨(R u106 Z500 106),Z4132,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1319,Z2388,Z3524⟩,⟨Z687,(R u96 (R (R (R Z1653 u80 80) u92 92) u95 95) 96),Z2627,Z3761⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3927,(R u65 Z63 65),(R u65 Z63 65)⟩,Z971,Z1958,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨(R u79 Z334 79),Z4033,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u21 Z1133 21),(R (R Z2220 u108 108) u123 123),Z3328⟩,⟨⟨(R u79 Z539 79),(R Z4151 u60 60),(R u79 Z539 79),(R u79 Z539 79)⟩,(R (R (R Z1390 u92 92) u95 95) u123 123),(R u79 Z2421 79),Z3578⟩,⟨(R u79 Z761 79),(R u36 Z1725 36),Z2700,Z3789⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3948,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1011 u28 28) u52 52),(R u101 Z1999 101),Z3167⟩,⟨⟨(R Z403 u80 80),Z4056,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u56 Z1198 56),Z2325,Z3427⟩,⟨Z562,(R Z1496 u95 95),(R (R Z2483 u80 80) u108 108),Z3653⟩,⟨(R u21 (R u1 Z842 1) 21),Z1808,Z2770,Z3832⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3990,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1052 21),(R (R Z2058 u100 100) u120 120),Z3225⟩,⟨⟨Z465,Z4092,Z465,Z465⟩,(R u57 Z1251 57),Z2365,Z3491⟩,⟨Z618,Z1536,Z2571,Z3719⟩,⟨Z903,(R u37 Z1879 37),Z2826,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3912,(R u65 Z32 65),(R u65 Z32 65)⟩,Z944,Z1931,(R u57 Z2927 57)⟩,⟨⟨Z284,Z4017,Z284,Z284⟩,(R u85 Z1105 85),(R (R (R u106 Z2169 106) u108 108) u122 122),(R u96 Z3303 96)⟩,⟨⟨(R u106 Z504 106),Z4136,(R u106 Z504 106),(R u106 Z504 106)⟩,(R (R Z1337 u92 92) u122 122),(R Z2406 u15 15),Z3546⟩,⟨Z702,(R u96 (R (R (R Z1657 u80 80) u92 92) u95 95) 96),(R Z2644 u123 123),Z3765⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3933,(R u65 Z67 65),(R u65 Z67 65)⟩,Z981,(R u37 Z1971 37),(R u57 Z3106 57)⟩,⟨⟨(R Z349 u69 69),Z4040,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1143 21),(R u37 Z2278 37),Z3337⟩,⟨⟨(R u79 Z544 79),(R Z4157 u60 60),(R u79 Z544 79),(R u79 Z544 79)⟩,Z1447,(R u79 Z2427 79),Z3602⟩,⟨(R (R (R u79 Z773 79) u80 80) u95 95),(R u106 Z1756 106),(R u37 (R u21 Z2720 21) 37),Z3817⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3954,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1015 u28 28) u52 52),(R u36 Z2016 36),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4060,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1214,Z2339,Z3436⟩,⟨Z576,Z1510,(R (R Z2487 u80 80) u108 108),Z3660⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1813 u100 100),Z2797,Z3839⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3998,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1062 85),Z2064,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z476,(R Z4098 u60 60),Z476,Z476⟩,(R u121 Z1274 121),Z2369,Z3505⟩,⟨(R (R Z644 u5 5) u15 15),(R u96 Z1540 96),(R Z2588 u122 122),Z3733⟩,⟨Z920,(R u101 Z1890 101),Z2851,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3896,(R u1 Z7 1),(R u1 Z7 1)⟩,Z925,(R u101 Z1896 101),(R u56 Z2869 56)⟩,⟨⟨Z172,Z4003,Z172,Z172⟩,(R u85 (R Z1075 u69 69) 85),(R u121 (R u106 Z2100 106) 121),(R (R Z3259 u95 95) u123 123)⟩,⟨⟨(R u106 Z489 106),Z4124,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1293,(R u106 Z2374 106),Z3512⟩,⟨(R u79 Z657 79),Z1546,Z2594,Z3747⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3918,(R u1 Z38 1),(R u1 Z38 1)⟩,Z957,(R u101 Z1936 101),(R u121 Z2941 121)⟩,⟨⟨Z293,Z4025,Z293,Z293⟩,(R u85 Z1110 85),Z2188,Z3318⟩,⟨⟨Z516,Z4142,Z516,Z516⟩,Z1352,Z2413,Z3568⟩,⟨Z714,(R u37 (R u1 Z1678 1) 37),Z2682,Z3778⟩⟩,⟨⟨⟨Z87,Z3939,Z87,Z87⟩,Z988,(R u101 Z1986 101),(R u121 Z3132 121)⟩,⟨⟨Z378,Z4045,Z378,Z378⟩,(R u85 Z1167 85),Z2299,Z3397⟩,⟨⟨(R u79 Z550 79),(R Z4165 u60 60),(R u79 Z550 79),(R u79 Z550 79)⟩,(R u21 Z1467 21),Z2439,Z3620⟩,⟨Z790,(R u36 Z1771 36),Z2753,Z3825⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3960,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1036 u92 92),(R u56 Z2025 56),Z3200⟩,⟨⟨(R u65 Z443 65),Z4084,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u96 Z1225 96),(R Z2351 u42 42),Z3447⟩,⟨(R (R Z590 u28 28) u44 44),(R Z1521 u32 32),Z2537,Z3668⟩,⟨Z896,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u56 Z2811 56),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3901,(R u65 Z21 65),(R u65 Z21 65)⟩,Z930,Z1905,(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨Z179,Z4008,Z179,Z179⟩,(R u21 Z1079 21),(R u106 Z2150 106),Z3291⟩,⟨⟨Z496,Z4128,Z496,Z496⟩,(R (R Z1312 u28 28) u58 58),Z2383,Z3519⟩,⟨Z682,(R (R Z1574 u15 15) u32 32),(R (R Z2618 u52 52) u59 59),Z3758⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3923,(R u1 Z45 1),(R u1 Z45 1)⟩,Z968,(R u101 Z1940 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u79 Z331 79),Z4029,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1129,(R (R Z2195 u44 44) u59 59),Z3323⟩,⟨⟨Z528,Z4147,Z528,Z528⟩,(R (R Z1365 u28 28) u59 59),(R u79 Z2417 79),Z3574⟩,⟨(R Z720 u80 80),(R u101 (R u65 Z1704 65) 101),(R Z2697 u100 100),Z3784⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3944,(R u1 Z92 1),(R u1 Z92 1)⟩,Z995,(R u101 Z1996 101),(R u121 Z3144 121)⟩,⟨⟨(R Z400 u80 80),Z4051,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1182,(R u101 Z2311 101),Z3408⟩,⟨(R u79 Z556 79),(R u85 Z1482 85),(R (R Z2461 u44 44) u64 64),Z3644⟩,⟨(R (R Z801 u15 15) u32 32),Z1782,(R u56 Z2767 56),Z3829⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3984,(R u36 Z148 36),(R u36 Z148 36)⟩,(R Z1040 u92 92),(R u56 Z2031 56),(R Z3209 u122 122)⟩,⟨⟨Z459,Z4088,Z459,Z459⟩,(R u57 Z1242 57),Z2359,Z3470⟩,⟨(R (R Z615 u92 92) u108 108),(R u96 Z1530 96),(R (R Z2563 u52 52) u58 58),Z3684⟩,⟨Z900,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u56 Z2815 56),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3909,(R u65 Z26 65),(R u65 Z26 65)⟩,Z936,(R u37 Z1910 37),(R u57 Z2924 57)⟩,⟨⟨(R Z191 u100 100),Z4014,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u21 Z1085 21),(R (R (R u106 Z2166 106) u108 108) u122 122),(R u96 Z3297 96)⟩,⟨⟨(R u106 Z501 106),Z4133,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1322,Z2390,Z3525⟩,⟨Z688,(R u96 (R (R Z1654 u92 92) u95 95) 96),Z2630,Z3762⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3930,(R u65 Z64 65),(R u65 Z64 65)⟩,Z972,(R u37 Z1960 37),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨(R u79 Z335 79),Z4034,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u21 Z1140 21),(R (R Z2221 u108 108) u123 123),Z3330⟩,⟨⟨Z541,Z4152,Z541,Z541⟩,(R (R Z1391 u92 92) u123 123),(R u79 Z2424 79),Z3579⟩,⟨(R u79 Z763 79),(R u36 Z1728 36),(R u37 (R u21 Z2710 21) 37),Z3791⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3951,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1012 u52 52),(R u101 Z2000 101),Z3178⟩,⟨⟨(R Z404 u80 80),Z4057,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u56 Z1201 56),Z2329,Z3432⟩,⟨Z565,Z1500,(R (R Z2484 u80 80) u108 108),Z3654⟩,⟨(R u21 (R u1 Z847 1) 21),Z1809,Z2771,Z3833⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3991,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u21 (R Z1059 u5 5) 21),(R (R Z2060 u100 100) u120 120),Z3231⟩,⟨⟨Z470,Z4093,Z470,Z470⟩,(R u121 Z1265 121),(R u106 Z2366 106),Z3495⟩,⟨(R (R Z639 u5 5) u15 15),(R u96 Z1537 96),Z2579,Z3721⟩,⟨Z904,(R u37 Z1885 37),Z2832,Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3913,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z945,(R u101 Z1932 101),(R u57 Z2928 57)⟩,⟨⟨Z287,Z4018,Z287,Z287⟩,(R u85 Z1106 85),Z2170,(R u96 Z3306 96)⟩,⟨⟨(R u106 Z505 106),(R Z4138 u60 60),(R u106 Z505 106),(R u106 Z505 106)⟩,(R (R Z1338 u92 92) u122 122),(R Z2408 u15 15),Z3551⟩,⟨Z703,Z1659,(R Z2645 u123 123),Z3769⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3934,(R u65 Z68 65),(R u65 Z68 65)⟩,Z982,(R u37 Z1972 37),(R u57 Z3111 57)⟩,⟨⟨Z353,Z4041,Z353,Z353⟩,(R u21 Z1144 21),(R u37 Z2281 37),Z3339⟩,⟨⟨(R u79 Z545 79),Z4158,(R u79 Z545 79),(R u79 Z545 79)⟩,(R u21 Z1449 21),(R u79 Z2428 79),Z3608⟩,⟨(R (R (R u79 Z774 79) u80 80) u95 95),(R u106 Z1758 106),(R u101 (R u85 Z2736 85) 101),Z3820⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3955,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1018,(R u56 (R u36 Z2017 36) 56),(R Z3183 u58 58)⟩,⟨⟨(R u1 Z417 1),(R Z4062 u60 60),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u96 Z1216 96),Z2343,Z3437⟩,⟨(R Z586 u28 28),Z1517,Z2488,Z3661⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1814 u100 100),Z2798,Z3840⟩⟩,⟨⟨⟨Z158,Z3999,Z158,Z158⟩,(R u85 Z1065 85),(R u57 Z2076 57),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z481 u42 42),Z4099,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u121 Z1277 121),Z2370,Z3506⟩,⟨(R u79 Z645 79),(R u96 Z1541 96),(R Z2589 u122 122),Z3737⟩,⟨Z921,(R u101 Z1891 101),(R Z2853 u120 120),Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3898,(R u1 Z9 1),(R u1 Z9 1)⟩,Z927,(R u101 Z1898 101),(R u56 Z2875 56)⟩,⟨⟨Z173,Z4004,Z173,Z173⟩,Z1076,(R u121 Z2102 121),(R (R Z3260 u95 95) u123 123)⟩,⟨⟨Z491,Z4125,Z491,Z491⟩,Z1305,Z2375,Z3514⟩,⟨(R Z669 u69 69),Z1551,Z2613,Z3749⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3920,(R u1 Z39 1),(R u1 Z39 1)⟩,Z959,(R u101 Z1937 101),(R u121 Z2942 121)⟩,⟨⟨(R Z296 u69 69),Z4026,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1111 85),(R (R Z2191 u44 44) u59 59),Z3319⟩,⟨⟨Z520,Z4143,Z520,Z520⟩,Z1358,Z2414,Z3569⟩,⟨Z717,(R u101 (R u65 Z1692 65) 101),Z2688,Z3780⟩⟩,⟨⟨⟨Z88,Z3941,Z88,Z88⟩,Z989,(R u101 Z1987 101),(R u121 Z3137 121)⟩,⟨⟨Z379,(R Z4047 u60 60),Z379,Z379⟩,(R u85 Z1168 85),(R u101 Z2304 101),Z3399⟩,⟨⟨(R u79 Z551 79),(R Z4166 u60 60),(R u79 Z551 79),(R u79 Z551 79)⟩,Z1470,(R (R Z2456 u44 44) u64 64),Z3632⟩,⟨Z792,(R u36 Z1773 36),(R u56 Z2764 56),Z3826⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3981,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1037 u92 92),(R u56 (R u36 Z2028 36) 56),(R Z3205 u122 122)⟩,⟨⟨(R u65 Z446 65),Z4085,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1231 u120 120),(R Z2354 u42 42),Z3449⟩,⟨(R (R Z591 u28 28) u44 44),(R Z1524 u32 32),Z2541,Z3670⟩,⟨Z897,(R (R u36 Z1841 36) u52 52),(R u56 Z2812 56),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3902,(R u65 Z22 65),(R u65 Z22 65)⟩,Z932,(R u37 Z1906 37),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨Z181,(R Z4011 u60 60),Z181,Z181⟩,(R u21 Z1080 21),(R u106 Z2152 106),Z3293⟩,⟨⟨(R u106 Z498 106),(R Z4130 u60 60),(R u106 Z498 106),(R u106 Z498 106)⟩,(R Z1313 u58 58),Z2385,Z3521⟩,⟨Z683,(R (R Z1577 u15 15) u32 32),(R (R Z2619 u52 52) u59 59),Z3759⟩⟩,⟨⟨⟨Z61,Z3924,Z61,Z61⟩,Z969,(R u101 Z1941 101),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z332,(R Z4031 u60 60),Z332,Z332⟩,(R u21 Z1130 21),(R (R Z2217 u108 108) u123 123),Z3325⟩,⟨⟨Z532,Z4148,Z532,Z532⟩,(R (R Z1366 u28 28) u59 59),(R u79 Z2418 79),Z3575⟩,⟨(R Z721 u80 80),Z1712,(R (R Z2698 u100 100) u120 120),Z3786⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3945,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1001,(R u101 Z1997 101),Z3155⟩,⟨⟨(R Z401 u80 80),Z4052,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u56 Z1189 56),(R u101 Z2316 101),Z3412⟩,⟨(R u79 Z557 79),(R u85 Z1490 85),Z2464,Z3645⟩,⟨Z830,Z1785,(R u56 Z2768 56),Z3830⟩⟩,⟨⟨⟨Z149,Z3985,Z149,Z149⟩,(R Z1041 u92 92),Z2046,(R Z3210 u122 122)⟩,⟨⟨Z460,Z4089,Z460,Z460⟩,(R u57 Z1245 57),(R u106 Z2361 106),Z3472⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z1532,(R (R Z2565 u52 52) u58 58),Z3716⟩,⟨Z901,(R u37 Z1873 37),Z2823,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3910,(R u65 Z27 65),(R u65 Z27 65)⟩,Z941,(R u37 Z1911 37),(R u57 Z2925 57)⟩,⟨⟨Z247,Z4015,Z247,Z247⟩,(R u85 Z1103 85),(R (R (R u106 Z2167 106) u108 108) u122 122),(R u96 Z3300 96)⟩,⟨⟨Z502,Z4134,Z502,Z502⟩,Z1331,Z2394,Z3542⟩,⟨Z694,(R u96 (R (R (R Z1655 u80 80) u92 92) u95 95) 96),(R Z2641 u123 123),Z3763⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3931,(R u65 Z65 65),(R u65 Z65 65)⟩,Z979,(R u37 Z1969 37),(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨(R u79 Z343 79),Z4036,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u21 Z1141 21),(R Z2222 u123 123),Z3331⟩,⟨⟨Z542,Z4153,Z542,Z542⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2425,Z3591⟩,⟨(R u79 Z768 79),(R Z1737 u42 42),(R u37 (R u21 Z2716 21) 37),Z3792⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3952,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1013 u28 28) u52 52),Z2009,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z405 u80 80),Z4058,(R Z405 u80 80),(R Z405 u80 80)⟩,(R Z1203 u32 32),Z2332,Z3433⟩,⟨Z566,Z1506,(R Z2485 u80 80),Z3656⟩,⟨(R u21 (R u1 Z849 1) 21),Z1810,Z2778,Z3835⟩⟩,⟨⟨⟨Z155,Z3992,Z155,Z155⟩,(R u85 Z1060 85),(R (R Z2062 u100 100) u120 120),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z471,Z4094,Z471,Z471⟩,(R u121 Z1268 121),(R u106 Z2367 106),Z3500⟩,⟨(R (R Z640 u5 5) u15 15),(R u96 Z1538 96),Z2583,Z3722⟩,⟨Z906,(R u37 (R Z1888 u5 5) 37),Z2849,Z3881⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3915 u60 60),Z35,Z35⟩,Z946,(R u101 Z1933 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z288,Z4020,Z288,Z288⟩,(R u85 Z1107 85),Z2181,(R u96 Z3309 96)⟩,⟨⟨Z506,Z4139,Z506,Z506⟩,(R Z1339 u122 122),Z2409,Z3563⟩,⟨Z705,(R u37 (R u1 Z1666 1) 37),(R Z2646 u123 123),Z3773⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3935,(R u65 Z69 65),(R u65 Z69 65)⟩,Z983,(R u37 Z1974 37),(R u57 Z3112 57)⟩,⟨⟨Z359,Z4042,Z359,Z359⟩,Z1154,(R u37 Z2284 37),Z3341⟩,⟨⟨Z546,Z4159,Z546,Z546⟩,(R u21 Z1452 21),Z2429,Z3610⟩,⟨(R (R (R u79 Z775 79) u80 80) u95 95),(R Z1761 u100 100),(R u101 (R u85 Z2742 85) 101),Z3821⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3956,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1019,(R u56 Z2019 56),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z429,Z4063,Z429,Z429⟩,(R u96 Z1219 96),Z2344,Z3439⟩,⟨(R Z587 u44 44),Z1518,(R u57 Z2490 57),Z3663⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1819 36),(R Z2802 u120 120),Z3854⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4000,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1066 85),(R u57 Z2080 57),Z3239⟩,⟨⟨(R Z484 u42 42),Z4100,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u121 Z1280 121),Z2371,Z3508⟩,⟨(R u79 Z647 79),(R u96 Z1542 96),(R Z2591 u122 122),Z3742⟩,⟨Z922,(R u101 Z1892 101),(R Z2855 u120 120),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3899,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z928,(R u101 Z1901 101),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z175,Z4006,Z175,Z175⟩,(R u21 Z1077 21),(R u121 Z2106 121),(R (R Z3262 u95 95) u123 123)⟩,⟨⟨(R u106 Z492 106),Z4126,(R u106 Z492 106),(R u106 Z492 106)⟩,(R (R Z1310 u28 28) u58 58),Z2379,Z3515⟩,⟨Z671,Z1566,(R (R Z2615 u52 52) u59 59),Z3752⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3921,(R u1 Z43 1),(R u1 Z43 1)⟩,Z962,(R u101 Z1938 101),(R u121 Z2943 121)⟩,⟨⟨(R Z298 u69 69),Z4027,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1112 85),(R (R Z2193 u44 44) u59 59),Z3321⟩,⟨⟨Z521,(R Z4145 u60 60),Z521,Z521⟩,(R (R Z1363 u28 28) u59 59),(R u79 Z2415 79),Z3570⟩,⟨(R Z718 u80 80),(R u101 (R u65 Z1698 65) 101),(R (R Z2694 u100 100) u120 120),Z3782⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3942,(R u1 Z90 1),(R u1 Z90 1)⟩,Z990,(R u101 Z1988 101),(R u121 Z3138 121)⟩,⟨⟨Z382,Z4048,Z382,Z382⟩,(R u85 Z1171 85),(R u101 Z2307 101),Z3401⟩,⟨⟨Z554,Z4167,Z554,Z554⟩,(R u85 Z1478 85),(R (R Z2458 u44 44) u64 64),Z3635⟩,⟨Z795,(R u36 Z1774 36),(R u56 Z2765 56),Z3827⟩⟩,⟨⟨⟨Z139,Z3982,Z139,Z139⟩,Z1038,(R u36 Z2029 36),(R Z3206 u122 122)⟩,⟨⟨(R u65 Z449 65),Z4086,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1235,(R u106 Z2356 106),Z3452⟩,⟨(R (R Z612 u80 80) u92 92),(R u96 Z1527 96),Z2560,Z3677⟩,⟨Z898,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u56 Z2813 56),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3905,(R u65 Z23 65),(R u65 Z23 65)⟩,Z933,(R u37 Z1907 37),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨Z184,(R Z4012 u60 60),Z184,Z184⟩,(R u21 Z1081 21),(R u106 Z2161 106),(R u96 Z3294 96)⟩,⟨⟨Z499,Z4131,Z499,Z499⟩,(R (R Z1314 u28 28) u58 58),Z2387,Z3522⟩,⟨Z684,(R u96 Z1647 96),Z2626,Z3760⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3926,(R u65 Z62 65),(R u65 Z62 65)⟩,Z970,Z1957,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z333,Z4032,Z333,Z333⟩,(R u21 Z1131 21),(R (R Z2219 u108 108) u123 123),Z3327⟩,⟨⟨(R Z538 u15 15),Z4149,(R Z538 u15 15),(R Z538 u15 15)⟩,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2420,Z3577⟩,⟨(R Z723 u80 80),(R u36 Z1724 36),(R (R Z2699 u100 100) u120 120),Z3787⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3947,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1010 u28 28),(R u101 Z1998 101),Z3158⟩,⟨⟨Z402,Z4055,Z402,Z402⟩,(R u56 Z1195 56),(R u101 Z2317 101),Z3417⟩,⟨Z558,(R u85 Z1493 85),Z2475,Z3652⟩,⟨(R u21 (R u1 Z836 1) 21),Z1791,(R u56 Z2769 56),Z3831⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3986,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1050 21),Z2052,Z3211⟩,⟨⟨Z462,Z4090,Z462,Z462⟩,(R u57 Z1248 57),(R u106 Z2362 106),Z3488⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z1533,(R (R Z2567 u52 52) u58 58),Z3718⟩,⟨Z902,(R u37 Z1876 37),Z2824,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3911,(R u65 Z31 65),(R u65 Z31 65)⟩,Z943,(R u37 Z1913 37),(R u57 Z2926 57)⟩,⟨⟨Z258,Z4016,Z258,Z258⟩,(R u85 Z1104 85),(R (R u106 Z2168 106) u122 122),Z3302⟩,⟨⟨(R u106 Z503 106),Z4135,(R u106 Z503 106),(R u106 Z503 106)⟩,(R (R Z1336 u92 92) u122 122),Z2399,Z3545⟩,⟨Z697,(R u96 (R (R Z1656 u80 80) u95 95) 96),(R Z2642 u123 123),Z3764⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3932,(R u65 Z66 65),(R u65 Z66 65)⟩,Z980,(R u37 Z1970 37),Z3105⟩,⟨⟨(R u79 Z346 79),Z4037,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u21 Z1142 21),Z2276,Z3333⟩,⟨⟨(R u79 Z543 79),(R Z4156 u60 60),(R u79 Z543 79),(R u79 Z543 79)⟩,(R (R Z1393 u95 95) u123 123),(R u79 Z2426 79),Z3598⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u106 Z1755 106),(R u37 (R u21 Z2719 21) 37),Z3816⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3953,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1014 u28 28) u52 52),Z2011,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z406,Z4059,Z406,Z406⟩,(R u96 Z1213 96),Z2333,Z3434⟩,⟨Z567,Z1507,(R (R Z2486 u80 80) u108 108),Z3658⟩,⟨(R u85 (R u65 Z862 65) 85),Z1811,Z2796,Z3837⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3997,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1061 85),(R (R Z2063 u100 100) u120 120),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z473,(R Z4097 u60 60),Z473,Z473⟩,(R u121 Z1271 121),(R u106 Z2368 106),Z3501⟩,⟨(R (R Z642 u5 5) u15 15),(R u96 Z1539 96),Z2586,Z3724⟩,⟨Z908,(R u101 Z1889 101),Z2850,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3916,(R u1 Z36 1),(R u1 Z36 1)⟩,Z954,(R u101 Z1934 101),(R u121 Z2939 121)⟩,⟨⟨Z290,Z4021,Z290,Z290⟩,(R u85 Z1108 85),Z2183,(R Z3311 u120 120)⟩,⟨⟨Z512,Z4140,Z512,Z512⟩,(R (R Z1340 u92 92) u122 122),Z2411,Z3564⟩,⟨Z706,(R u37 (R u1 Z1672 1) 37),Z2675,Z3775⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3937 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,Z984,Z1983,(R u57 Z3117 57)⟩,⟨⟨Z370,Z4043,Z370,Z370⟩,(R u85 Z1156 85),(R u37 Z2291 37),Z3384⟩,⟨⟨Z547,Z4160,Z547,Z547⟩,(R u21 Z1456 21),Z2435,Z3611⟩,⟨(R (R u79 Z776 79) u95 95),Z1765,(R u101 (R u85 Z2745 85) 101),Z3823⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3958 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1028,(R u36 Z2022 36),Z3194⟩,⟨⟨(R u65 Z434 65),Z4064,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1220,Z2345,Z3443⟩,⟨(R (R Z588 u28 28) u44 44),Z1519,Z2511,Z3665⟩,⟨Z883,(R u36 Z1822 36),(R Z2803 u120 120),Z3861⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4001,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1068 85),(R u121 (R u106 Z2093 106) 121),Z3245⟩,⟨⟨Z486,Z4101,Z486,Z486⟩,Z1282,(R u106 Z2372 106),Z3509⟩,⟨(R u79 Z648 79),Z1543,(R Z2592 u122 122),Z3745⟩,⟨Z923,(R u101 Z1894 101),(R Z2856 u120 120),Z3886⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
